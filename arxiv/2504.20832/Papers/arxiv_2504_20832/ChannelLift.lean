module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Bäumer, David Sutter, Stefan Woerner,
   "Approximate Quantum Fourier Transform in Logarithmic Depth on a Line", arXiv:2504.20832,
   https://arxiv.org/abs/2504.20832. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20832.ClassicalAdder
public import Papers.arxiv_2504_20832.UniformQFT
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `4n`-Qubit Circuit Lifting, Dynamic-Channel Trace-Norm Contractivity, and Exact Decoding

This module provides the infrastructure bridging the `2n`-qubit uniform AQFT (`UniformQFT.lean`)
and the `4n`-qubit logarithmic-depth classical-constant adders (`ClassicalAdder.lean`) to prove
**Theorem 1.2 (`thm_QFT_1D`)** in `MainResults.lean` for `arXiv:2504.20832`.

## Main definitions

* `lift2nEmb`, `split4nEquiv`, `lift2nUnitary`: canonical embedding of `2n`-qubit registers
  `(A, B)` into wires `(4k, 4k + 1)` of the `4n`-qubit meshed line `(A_k, B_k, X_k, w_k)`.
* `LineGate.lift2nTo4n`, `LineLayer.lift2nTo4n`, `LineCircuit.lift2nTo4n`: depth-`≤ 9 * C.depth`
  1D nearest-neighbor compilation of any `2n`-qubit `LineCircuit` onto wires `(4k, 4k + 1)`.
* `classicalPhaseLSBOn4n`, `classicalPhaseMSBOn4n`: depth-1 classically controlled single-qubit
  phase-rotation circuits implementing `QFS_{A, C_1}` and `QFS†_{A, C_2}` (`main.tex:854`).
* `qftOn4n`: the target exact QFT unitary lifted onto the `4n`-qubit line.

## Main results

* `LineCircuit.depth_lift2nTo4n_le`, `LineCircuit.matrix_lift2nTo4n`: depth and exact unitary
  semantics of `4n`-qubit lifting.
* `DynamicLineCircuit.traceNorm_applyChannelExt_le`: trace-norm contractivity
  `‖Φ(Δ)‖₁ ≤ ‖Δ‖₁` of every `DynamicLineCircuit W` (ensuring error stability even when register `B`
  is reused as an ancilla of the second classical adder, Remark 2, L879).
* `exact_five_step_cancellation_on_ancZero`: exact algebraic cancellation of
  `ADD(+c₁) · QFS†(c₂) · QFT · ADD(+c₂) · QFS(c₁) = QFT` on all ancilla-zero basis states
  (`eq:constr_generalinputs2`, with the sign-repaired decoding gate `ADD(+c₁)`).
-/

public section

namespace Papers.arxiv_2504_20832

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder MatrixOrder

/-! ### Embedding `2n` Qubits into Wires `(4k, 4k + 1)` of the `4n`-Qubit Line -/

/-- Wire embedding `q ↦ 4 * (q / 2) + (q % 2)` placing `2n` meshed `(A, B)` wires onto positions
`(4k, 4k + 1)` of the `4n`-qubit line. -/
@[expose] def lift2nEmb (n : ℕ) : Fin (2 * n) ↪ Fin (4 * n) where
  toFun q := ⟨4 * (q.val / 2) + q.val % 2, by omega⟩
  inj' a b h := Fin.ext (by simp only [Fin.mk.injEq] at h; omega)

@[simp] theorem lift2nEmb_val (n : ℕ) (q : Fin (2 * n)) :
    (lift2nEmb n q : ℕ) = 4 * (q.val / 2) + q.val % 2 := by
  rfl

/-- Splitting a `4n`-bit string into its `2n` `(A, B)` bits on `(4k, 4k + 1)` and its `2n`
`(X, w)` ancilla bits on `(4k + 2, 4k + 3)`. -/
@[expose] def split4nEquiv (n : ℕ) :
    (Fin (4 * n) → Bool) ≃ (Fin (2 * n) → Bool) × (Fin (2 * n) → Bool) where
  toFun x :=
    (fun q => x (lift2nEmb n q),
     fun q => x ⟨4 * (q.val / 2) + q.val % 2 + 2, by omega⟩)
  invFun p r :=
    if h : r.val % 4 < 2 then
      p.1 ⟨2 * (r.val / 4) + r.val % 4, by omega⟩
    else
      p.2 ⟨2 * (r.val / 4) + (r.val % 4 - 2), by omega⟩
  left_inv x := by
    funext r
    by_cases h : r.val % 4 < 2
    · simp only [h, ↓reduceDIte]
      congr 1; apply Fin.ext; simp only [lift2nEmb_val]; omega
    · simp only [h, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp only; omega
  right_inv p := by
    apply Prod.ext <;> funext q
    · have hlt : (lift2nEmb n q : ℕ) % 4 < 2 := by simp only [lift2nEmb_val]; omega
      simp only [hlt, ↓reduceDIte]
      exact congrArg p.1 (Fin.ext (by simp only [lift2nEmb_val]; omega))
    · have hge : ¬((4 * (q.val / 2) + q.val % 2 + 2) % 4 < 2) := by omega
      simp only [hge, ↓reduceDIte]
      exact congrArg p.2 (Fin.ext (by dsimp only; omega))

theorem split4nEquiv_symm_mod2 (n : ℕ) (p : (Fin (2 * n) → Bool) × (Fin (2 * n) → Bool))
    (k : Fin n) :
    (split4nEquiv n).symm p ⟨4 * k.val + 2, by omega⟩ = p.2 ⟨2 * k.val, by omega⟩ := by
  simp only [split4nEquiv, Equiv.coe_fn_symm_mk]
  rw [dite_eq_right (by omega)]
  exact congrArg p.2 (Fin.ext (by dsimp only; omega))

theorem split4nEquiv_symm_mod3 (n : ℕ) (p : (Fin (2 * n) → Bool) × (Fin (2 * n) → Bool))
    (k : Fin n) :
    (split4nEquiv n).symm p ⟨4 * k.val + 3, by omega⟩ = p.2 ⟨2 * k.val + 1, by omega⟩ := by
  simp only [split4nEquiv, Equiv.coe_fn_symm_mk]
  rw [dite_eq_right (by omega)]
  exact congrArg p.2 (Fin.ext (by dsimp only; omega))

/-- Lift any `2n`-qubit unitary onto wires `(4k, 4k + 1)` of a `4n`-qubit register, acting as the
identity on wires `(4k + 2, 4k + 3)`. -/
noncomputable def lift2nUnitary {n : ℕ} (U : unitaryGroup (Fin (2 * n) → Bool) ℂ) :
    unitaryGroup (Fin (4 * n) → Bool) ℂ :=
  reindexUnitary (split4nEquiv n) (onFirst U)

theorem lift2nUnitary_apply {n : ℕ} (U : unitaryGroup (Fin (2 * n) → Bool) ℂ)
    (y x : Fin (4 * n) → Bool) :
    (lift2nUnitary U : Matrix _ _ ℂ) y x =
      if (split4nEquiv n y).2 = (split4nEquiv n x).2 then
        (U : Matrix _ _ ℂ) (y ∘ lift2nEmb n) (x ∘ lift2nEmb n)
      else 0 := by
  rw [lift2nUnitary, reindexUnitary_apply, Cslib.Quantum.coe_onFirst, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  split_ifs <;> simp [split4nEquiv, Function.comp_def]

theorem lift2nUnitary_mul {n : ℕ} (U V : unitaryGroup (Fin (2 * n) → Bool) ℂ) :
    lift2nUnitary (U * V) = lift2nUnitary U * lift2nUnitary V := by
  rw [lift2nUnitary, lift2nUnitary, lift2nUnitary, ← reindexUnitary_mul]
  congr 1; apply Subtype.ext; simp [Cslib.Quantum.coe_onFirst, ← Matrix.mul_kronecker_mul]

theorem lift2nUnitary_one (n : ℕ) :
    lift2nUnitary (1 : unitaryGroup (Fin (2 * n) → Bool) ℂ) = 1 := by
  rw [lift2nUnitary, ← reindexUnitary_one (split4nEquiv n)]
  congr 1; apply Subtype.ext; simp [Cslib.Quantum.coe_onFirst]

private theorem lift2nUnitary_place {n k : ℕ} (A : Fin k ↪ Fin (2 * n)) (U : Gate k) :
    lift2nUnitary (place A U) = place (A.trans (lift2nEmb n)) U := by
  apply Subtype.ext; ext y x
  rw [lift2nUnitary_apply, place_apply, place_apply]
  have hiff :
      ((split4nEquiv n y).2 = (split4nEquiv n x).2 ∧
        ∀ j : Fin (2 * n), (¬∃ i, A i = j) → y (lift2nEmb n j) = x (lift2nEmb n j)) ↔
      ∀ r : Fin (4 * n), (¬∃ i, (A.trans (lift2nEmb n)) i = r) → y r = x r := by
    constructor
    · rintro ⟨h2, h1⟩ r hr
      by_cases hlt : r.val % 4 < 2
      · let j : Fin (2 * n) := ⟨2 * (r.val / 4) + r.val % 4, by omega⟩
        have hrj : lift2nEmb n j = r := Fin.ext (by simp only [lift2nEmb_val, j]; omega)
        rw [← hrj]
        exact h1 j fun ⟨i, hi⟩ => hr ⟨i, by simp [Function.Embedding.trans_apply, hi, hrj]⟩
      · let q : Fin (2 * n) := ⟨2 * (r.val / 4) + (r.val % 4 - 2), by omega⟩
        have hrq : (⟨4 * (q.val / 2) + q.val % 2 + 2, by omega⟩ : Fin (4 * n)) = r :=
          Fin.ext (by dsimp only [q]; omega)
        have hstep := congrFun h2 q
        change y ⟨4 * (q.val / 2) + q.val % 2 + 2, _⟩ =
          x ⟨4 * (q.val / 2) + q.val % 2 + 2, _⟩ at hstep
        rwa [hrq] at hstep
    · intro h
      refine ⟨funext fun q => ?_, fun j hj => ?_⟩
      · refine h ⟨4 * (q.val / 2) + q.val % 2 + 2, by omega⟩ fun ⟨i, hi⟩ => ?_
        have hv := congrArg Fin.val hi
        simp only [Function.Embedding.trans_apply, lift2nEmb_val] at hv
        omega
      · exact h (lift2nEmb n j) fun ⟨i, hi⟩ =>
          hj ⟨i, (lift2nEmb n).injective hi⟩
  have hf1 : (y ∘ lift2nEmb n) ∘ A = y ∘ A.trans (lift2nEmb n) := rfl
  have hf2 : (x ∘ lift2nEmb n) ∘ A = x ∘ A.trans (lift2nEmb n) := rfl
  dsimp only [Function.comp_apply]
  by_cases hc : ∀ r : Fin (4 * n), (¬∃ i, (A.trans (lift2nEmb n)) i = r) → y r = x r
  · obtain ⟨h1, h2⟩ := hiff.mpr hc
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hc, hf1, hf2]
  · rw [ite_eq_right hc]
    by_cases h1 : (split4nEquiv n y).2 = (split4nEquiv n x).2
    · rw [ite_eq_left h1, ite_eq_right fun h2 => hc (hiff.mp ⟨h1, h2⟩)]
    · rw [ite_eq_right h1]

/-! ### Lifting `LineGate`, `LineLayer`, and `LineCircuit` from `2n` to `4n` Qubits -/

/-- Lift a single `LineGate (2 * n)` onto wires `(4k, 4k + 1)` of a `4n`-qubit line in depth `≤ 9`.
Adjacent pairs `(2k, 2k + 1)` map to adjacent wires `(4k, 4k + 1)` (depth 1); cross-block pairs
`(2k + 1, 2k + 2)` map to `(4k + 1, 4k + 4)` routed locally inside `[4k + 1, 4k + 4]` (depth `≤ 9`).
-/
noncomputable def LineGate.lift2nTo4n {n : ℕ} : LineGate (2 * n) → LineCircuit (4 * n)
  | .single q U => [LineLayer.singleton (.single (lift2nEmb n q) U)]
  | .adj q hq U =>
    if h0 : q.val % 2 = 0 then
      [LineLayer.singleton (.adj (lift2nEmb n q) (by simp only [lift2nEmb_val]; omega) U)]
    else
      swapPairCircuit (W := 4 * n) (4 * (q.val / 2) + 1) (4 * (q.val / 2) + 3) (by omega) ++
        [LineLayer.singleton
          (.adj ⟨4 * (q.val / 2) + 3, by omega⟩ (by dsimp only; omega) U)] ++
        swapPairCircuit (W := 4 * n) (4 * (q.val / 2) + 1) (4 * (q.val / 2) + 3) (by omega)

private theorem LineGate.depth_lift2nTo4n_le {n : ℕ} (g : LineGate (2 * n)) :
    g.lift2nTo4n.depth ≤ 9 := by
  cases g with
  | single q U => simp [lift2nTo4n, LineCircuit.depth_cons, LineCircuit.depth_nil]
  | adj q hq U =>
    dsimp only [lift2nTo4n]
    split_ifs with h0
    · simp [LineCircuit.depth_cons, LineCircuit.depth_nil]
    · rw [LineCircuit.depth_append, LineCircuit.depth_append, LineCircuit.depth_cons,
        LineCircuit.depth_nil]
      have h1 := depth_swapPairCircuit_le (W := 4 * n) (4 * (q.val / 2) + 1) (4 * (q.val / 2) + 3)
        (by omega)
      omega

private theorem LineGate.support_lift2nTo4n_mem {n : ℕ} (g : LineGate (2 * n)) (r : Fin (4 * n))
    (hr : r ∈ g.lift2nTo4n.support) :
    (if r.val % 4 = 0 then (⟨2 * (r.val / 4), by omega⟩ : Fin (2 * n))
     else ⟨2 * (r.val / 4) + 1, by omega⟩) ∈ g.support := by
  cases g with
  | single q U =>
    simp only [lift2nTo4n, LineCircuit.support_cons, LineCircuit.support_nil, Finset.union_empty,
      LineLayer.support_singleton, LineGate.support_single, Finset.mem_singleton] at hr ⊢
    subst hr
    apply Fin.ext
    split_ifs with h <;> (simp only [lift2nEmb_val] at h ⊢; omega)
  | adj q hq U =>
    dsimp only [lift2nTo4n] at hr
    split_ifs at hr with h0
    · simp only [LineCircuit.support_cons, LineCircuit.support_nil, Finset.union_empty,
        LineLayer.support_singleton, LineGate.support_adj, Finset.mem_insert,
        Finset.mem_singleton] at hr ⊢
      rcases hr with rfl | rfl
      · left; apply Fin.ext
        split_ifs with h <;> (simp only [lift2nEmb_val] at h ⊢; omega)
      · right; apply Fin.ext
        split_ifs with h <;> (simp only [lift2nEmb_val] at h ⊢; omega)
    · rw [LineCircuit.support_append, LineCircuit.support_append, Finset.mem_union,
        Finset.mem_union] at hr
      have hspan : 4 * (q.val / 2) + 1 ≤ r.val ∧ r.val ≤ 4 * (q.val / 2) + 4 := by
        rcases hr with (hr | hr) | hr
        · have := support_swapPairCircuit (W := 4 * n) (4 * (q.val / 2) + 1) (4 * (q.val / 2) + 3)
            (by omega) r hr; omega
        · simp only [LineCircuit.support_cons, LineCircuit.support_nil, Finset.union_empty,
            LineLayer.support_singleton, LineGate.support_adj, Finset.mem_insert,
            Finset.mem_singleton] at hr
          rcases hr with rfl | rfl <;> dsimp only <;> omega
        · have := support_swapPairCircuit (W := 4 * n) (4 * (q.val / 2) + 1) (4 * (q.val / 2) + 3)
            (by omega) r hr; omega
      simp only [LineGate.support_adj, Finset.mem_insert, Finset.mem_singleton]
      split_ifs with h
      · right; apply Fin.ext; dsimp only; omega
      · left; apply Fin.ext; dsimp only; omega

private theorem LineGate.matrix_lift2nTo4n {n : ℕ} (g : LineGate (2 * n)) :
    g.lift2nTo4n.matrix = lift2nUnitary g.toPlacedGate.matrix := by
  cases g with
  | single q U =>
    rw [lift2nTo4n, LineCircuit.matrix_cons, LineCircuit.matrix_nil, one_mul,
      LineLayer.matrix_singleton]
    change place (LineGate.singleEmb (lift2nEmb n q)) U =
      lift2nUnitary (place (LineGate.singleEmb q) U)
    rw [lift2nUnitary_place]
    congr 1
  | adj q hq U =>
    dsimp only [lift2nTo4n]
    split_ifs with h0
    · rw [LineCircuit.matrix_cons, LineCircuit.matrix_nil, one_mul, LineLayer.matrix_singleton]
      change place (LineGate.adjEmb (lift2nEmb n q) _) U =
        lift2nUnitary (place (LineGate.adjEmb q hq) U)
      rw [lift2nUnitary_place]
      congr 2; apply Function.Embedding.ext; intro i
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · rfl
      · apply Fin.ext; simp only [Function.Embedding.trans_apply, LineGate.adjEmb_one,
          lift2nEmb_val]; omega
    · rw [LineCircuit.matrix_append, LineCircuit.matrix_append, LineCircuit.matrix_cons,
        LineCircuit.matrix_nil, one_mul, LineLayer.matrix_singleton,
        matrix_swapPairCircuit (4 * (q.val / 2) + 1) (4 * (q.val / 2) + 3) (by omega) (by omega)]
      let a : Fin (4 * n) := ⟨4 * (q.val / 2) + 1, by omega⟩
      let b : Fin (4 * n) := ⟨4 * (q.val / 2) + 3, by omega⟩
      have hb : b.val + 1 < 4 * n := by dsimp only [b]; omega
      have hswap : swapUnitary a b = permUnitary (wirePerm (Equiv.swap a b)) := by
        apply Subtype.ext; ext y x; rw [swapUnitary_apply, permUnitary_apply]; rfl
      have hstar : permUnitary (wirePerm (Equiv.swap a b)) =
          star (permUnitary (wirePerm (Equiv.swap a b))) := by
        rw [permUnitary_wirePerm_symm, Equiv.symm_swap]
      rw [← mul_assoc]
      change swapUnitary a b * place (LineGate.adjEmb b hb) U * swapUnitary a b =
        lift2nUnitary (place (LineGate.adjEmb q hq) U)
      rw [hswap, lift2nUnitary_place]
      have hconj : permUnitary (wirePerm (Equiv.swap a b)) * place (LineGate.adjEmb b hb) U *
            permUnitary (wirePerm (Equiv.swap a b)) =
          star (permUnitary (wirePerm (Equiv.swap a b))) * place (LineGate.adjEmb b hb) U *
            permUnitary (wirePerm (Equiv.swap a b)) := by
        rw [← hstar]
      rw [hconj, conj_permUnitary_place]
      congr 2; apply Function.Embedding.ext; intro i
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · apply Fin.ext
        simp only [Function.Embedding.trans_apply, LineGate.adjEmb_zero, Equiv.coe_toEmbedding,
          Equiv.swap_apply_right, lift2nEmb_val, a, b]
        omega
      · apply Fin.ext
        have hne1 : (⟨b.val + 1, by dsimp only [b]; omega⟩ : Fin (4 * n)) ≠ a := fun h => by
          have := congrArg Fin.val h; dsimp only [a, b] at this; omega
        have hne2 : (⟨b.val + 1, by dsimp only [b]; omega⟩ : Fin (4 * n)) ≠ b := fun h => by
          have := congrArg Fin.val h; dsimp only [b] at this; omega
        simp only [Function.Embedding.trans_apply, LineGate.adjEmb_one, Equiv.coe_toEmbedding,
          Equiv.swap_apply_of_ne_of_ne hne1 hne2, lift2nEmb_val, b]
        omega

/-- Lift an entire parallel `LineLayer (2 * n)` onto wires `(4k, 4k + 1)` of a `4n`-qubit line
in depth `≤ 9`. -/
noncomputable def LineLayer.lift2nTo4n {n : ℕ} (L : LineLayer (2 * n)) : LineCircuit (4 * n) :=
  LineCircuit.mergeList (L.gates.map LineGate.lift2nTo4n) (by
    rw [List.pairwise_map]
    refine L.pairwise_disjoint.imp fun {g₁ g₂} hdisj => ?_
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    exact Finset.disjoint_left.mp hdisj
      (LineGate.support_lift2nTo4n_mem g₁ r hr1)
      (LineGate.support_lift2nTo4n_mem g₂ r hr2))

theorem LineLayer.depth_lift2nTo4n_le {n : ℕ} (L : LineLayer (2 * n)) :
    L.lift2nTo4n.depth ≤ 9 := by
  refine LineCircuit.depth_mergeList_le _ _ 9 fun C hC => ?_
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp hC
  exact LineGate.depth_lift2nTo4n_le g

theorem LineLayer.matrix_lift2nTo4n {n : ℕ} (L : LineLayer (2 * n)) :
    L.lift2nTo4n.matrix = lift2nUnitary L.matrix := by
  rcases L with ⟨gs, hpd⟩
  rw [LineLayer.lift2nTo4n, LineCircuit.matrix_mergeList]
  induction gs with
  | nil =>
    rw [List.map_nil, List.foldr_nil, LineLayer.matrix_mk_nil, lift2nUnitary_one]
  | cons g rest ih =>
    have hcons := List.pairwise_cons.mp hpd
    rw [List.map_cons, List.foldr_cons, LineLayer.matrix_mk_cons, lift2nUnitary_mul,
      LineGate.matrix_lift2nTo4n, ih hcons.2]

/-- Lift any `2n`-qubit 1D nearest-neighbor circuit onto wires `(4k, 4k + 1)` of a `4n`-qubit line,
multiplying depth by at most `9`. -/
noncomputable def LineCircuit.lift2nTo4n {n : ℕ} (C : LineCircuit (2 * n)) : LineCircuit (4 * n) :=
  (C.map LineLayer.lift2nTo4n).flatten

theorem LineCircuit.depth_lift2nTo4n_le {n : ℕ} (C : LineCircuit (2 * n)) :
    C.lift2nTo4n.depth ≤ 9 * C.depth := by
  induction C with
  | nil => simp [lift2nTo4n, depth]
  | cons L rest ih =>
    rw [lift2nTo4n, List.map_cons, List.flatten_cons, depth_append, depth_cons]
    have hL := LineLayer.depth_lift2nTo4n_le L
    change L.lift2nTo4n.depth + (LineCircuit.lift2nTo4n rest).depth ≤ _
    omega

theorem LineCircuit.matrix_lift2nTo4n {n : ℕ} (C : LineCircuit (2 * n)) :
    C.lift2nTo4n.matrix = lift2nUnitary C.matrix := by
  induction C with
  | nil =>
    rw [lift2nTo4n, List.map_nil, List.flatten_nil, matrix_nil, matrix_nil, lift2nUnitary_one]
  | cons L rest ih =>
    rw [lift2nTo4n, List.map_cons, List.flatten_cons, matrix_append, matrix_cons, lift2nUnitary_mul,
      LineLayer.matrix_lift2nTo4n]
    change (LineCircuit.lift2nTo4n rest).matrix * _ = _
    rw [ih]

/-! ### Linearity and Trace-Norm Contractivity of `DynamicLineCircuit` -/

theorem DynamicLineCircuit.applyChannelExt_sub {W : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (C : DynamicLineCircuit W) (ρ σ : Matrix ((Fin W → Bool) × E) ((Fin W → Bool) × E) ℂ) :
    C.applyChannelExt (ρ - σ) = C.applyChannelExt ρ - C.applyChannelExt σ := by
  induction C generalizing ρ σ with
  | nil => rw [applyChannelExt_nil, applyChannelExt_nil, applyChannelExt_nil]
  | unitary L rest ih =>
    rw [applyChannelExt_unitary, applyChannelExt_unitary, applyChannelExt_unitary,
      Matrix.mul_sub, Matrix.sub_mul, ih]
  | measure M branch ih =>
    rw [applyChannelExt_measure, applyChannelExt_measure, applyChannelExt_measure,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by
      rw [Matrix.mul_sub, Matrix.sub_mul, ih m]

theorem DynamicLineCircuit.applyChannelExt_smul {W : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (C : DynamicLineCircuit W) (c : ℂ)
    (ρ : Matrix ((Fin W → Bool) × E) ((Fin W → Bool) × E) ℂ) :
    C.applyChannelExt (c • ρ) = c • C.applyChannelExt ρ := by
  induction C generalizing ρ with
  | nil => rw [applyChannelExt_nil, applyChannelExt_nil]
  | unitary L rest ih =>
    rw [applyChannelExt_unitary, applyChannelExt_unitary, Matrix.mul_smul, Matrix.smul_mul, ih]
  | measure M branch ih =>
    rw [applyChannelExt_measure, applyChannelExt_measure, Finset.smul_sum]
    exact Finset.sum_congr rfl fun m _ => by
      rw [Matrix.mul_smul, Matrix.smul_mul, ih m]

private theorem re_trace_mul_le_trace_of_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U H : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) (hH : H.PosSemidef) :
    (U * H).trace.re ≤ H.trace.re := by
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  have hconj := hH.isHermitian.re_trace_conjTranspose_mul U
  have h := (Complex.nonneg_iff.mp
    ((Matrix.posSemidef_conjTranspose_mul_self (1 - U)).trace_mul_nonneg hH)).1
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_sub, hUU, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, Matrix.sub_mul,
    Matrix.sub_mul, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
    Complex.sub_re, Complex.sub_re, Complex.sub_re, hconj] at h
  simp only [Matrix.one_mul] at h
  linarith

private theorem traceNorm_unitary_conj_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) (Δ : Matrix ι ι ℂ) :
    (U.val * Δ * U.valᴴ).traceNorm ≤ Δ.traceNorm := by
  obtain ⟨V, hV, hVeq, _⟩ := (U.val * Δ * U.valᴴ).traceNorm_eq_max_re_trace
  rw [← hVeq]
  have hW : U.valᴴ * V * U.val ∈ unitaryGroup ι ℂ := by
    have hUadj : U.valᴴ ∈ unitaryGroup ι ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      exact (Matrix.mem_unitaryGroup_iff').mp U.2
    exact (unitaryGroup ι ℂ).mul_mem ((unitaryGroup ι ℂ).mul_mem hUadj hV) U.2
  have htr : (Vᴴ * (U.val * Δ * U.valᴴ)).trace = ((U.valᴴ * V * U.val)ᴴ * Δ).trace := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc (Vᴴ * (U.val * Δ * U.valᴴ)).trace
        = ((Vᴴ * U.val * Δ) * U.valᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (U.valᴴ * (Vᴴ * U.val * Δ)).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [htr]
  exact Δ.re_trace_conjTranspose_mul_le_traceNorm _ hW

private theorem sum_dite_subtype {α : Type*} [Fintype α]
    (P : α → Prop) [DecidablePred P] (f : { x : α // P x } → ℂ) :
    ∑ x : α, (if h : P x then f ⟨x, h⟩ else 0) = ∑ x : { x : α // P x }, f x := by
  rw [← Finset.sum_subset (Finset.filter_subset P Finset.univ)
    (fun x _ hx => dite_eq_right fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩))]
  symm
  refine Finset.sum_bij (fun x _ => x.1)
    (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
    (fun x _ => by rw [dite_eq_left x.2])

private theorem sum_traceNorm_proj_le {W : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (M : Finset (Fin W)) (Δ : Matrix ((Fin W → Bool) × E) ((Fin W → Bool) × E) ℂ) :
    ∑ m : M → Bool,
        ((projMatrix M m ⊗ₖ (1 : Matrix E E ℂ)) * Δ *
          (projMatrix M m ⊗ₖ (1 : Matrix E E ℂ))ᴴ).traceNorm ≤
      Δ.traceNorm := by
  let S (m : M → Bool) := { p : (Fin W → Bool) × E // ∀ q : M, p.1 q.1 = m q }
  let Δm (m : M → Bool) : Matrix (S m) (S m) ℂ := Δ.submatrix Subtype.val Subtype.val
  have hP_entry : ∀ (m : M → Bool) (p q : (Fin W → Bool) × E),
      ((projMatrix M m ⊗ₖ (1 : Matrix E E ℂ)) * Δ *
        (projMatrix M m ⊗ₖ (1 : Matrix E E ℂ))ᴴ) p q =
        if (∀ i : M, p.1 i.1 = m i) ∧ (∀ i : M, q.1 i.1 = m i) then Δ p q else 0 := by
    intro m p q
    rw [Matrix.conjTranspose_kronecker, projMatrix_conjTranspose, Matrix.conjTranspose_one]
    rw [Matrix.mul_apply, Finset.sum_eq_single q]
    · rw [Matrix.mul_apply, Finset.sum_eq_single p]
      · simp only [Matrix.kroneckerMap_apply, projMatrix_apply, Matrix.one_apply, ↓reduceIte,
          true_and, mul_one]
        by_cases hp : ∀ i : M, p.1 i.1 = m i <;> by_cases hq : ∀ i : M, q.1 i.1 = m i
        · rw [ite_eq_left hp, ite_eq_left hq, ite_eq_left ⟨hp, hq⟩, one_mul, mul_one]
        · rw [ite_eq_left hp, ite_eq_right hq, ite_eq_right (fun h => hq h.2), mul_zero]
        · rw [ite_eq_right hp, ite_eq_left hq, ite_eq_right (fun h => hp h.1), zero_mul, zero_mul]
        · rw [ite_eq_right hp, ite_eq_right hq, ite_eq_right (fun h => hp h.1), zero_mul, zero_mul]
      · intro r _ hr
        simp only [Matrix.kroneckerMap_apply, projMatrix_apply, Matrix.one_apply]
        by_cases h1 : p.1 = r.1
        · have h2 : p.2 ≠ r.2 := fun h2 => hr (Prod.ext h1.symm h2.symm)
          simp [h2]
        · simp [h1]
      · simp
    · intro r _ hr
      simp only [Matrix.kroneckerMap_apply, projMatrix_apply, Matrix.one_apply]
      by_cases h1 : r.1 = q.1
      · have h2 : r.2 ≠ q.2 := fun h2 => hr (Prod.ext h1 h2)
        simp [h2]
      · simp [h1]
    · simp
  -- Step 1: Each projected block has trace norm `≤ (Δm m).traceNorm`
  have hblock : ∀ m : M → Bool,
      ((projMatrix M m ⊗ₖ (1 : Matrix E E ℂ)) * Δ *
        (projMatrix M m ⊗ₖ (1 : Matrix E E ℂ))ᴴ).traceNorm ≤ (Δm m).traceNorm := by
    intro m
    obtain ⟨Wm, hWm, hWm_eq⟩ := Matrix.exists_unitary_polar (Δm m)
    let Hm : Matrix (S m) (S m) ℂ := CFC.sqrt ((Δm m)ᴴ * Δm m)
    have hHm_psd : Hm.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    let Wbig : Matrix ((Fin W → Bool) × E) ((Fin W → Bool) × E) ℂ :=
      Matrix.of fun p q =>
        if hp : ∀ i : M, p.1 i.1 = m i then
          if hq : ∀ i : M, q.1 i.1 = m i then Wm ⟨p, hp⟩ ⟨q, hq⟩ else 0
        else if p = q then 1 else 0
    let Hbig : Matrix ((Fin W → Bool) × E) ((Fin W → Bool) × E) ℂ :=
      Matrix.of fun p q =>
        if hp : ∀ i : M, p.1 i.1 = m i then
          if hq : ∀ i : M, q.1 i.1 = m i then Hm ⟨p, hp⟩ ⟨q, hq⟩ else 0
        else 0
    have hWbig : Wbig ∈ unitaryGroup ((Fin W → Bool) × E) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]
      ext p q
      rw [Matrix.mul_apply, Matrix.one_apply]
      by_cases hp : ∀ i : M, p.1 i.1 = m i
      · by_cases hq : ∀ i : M, q.1 i.1 = m i
        · have hsum : ∑ r : (Fin W → Bool) × E, Wbig p r * (Wbigᴴ) r q =
              ∑ r : S m, Wm ⟨p, hp⟩ r * (Wmᴴ) r ⟨q, hq⟩ := by
            rw [← sum_dite_subtype (fun r : (Fin W → Bool) × E => ∀ i : M, r.1 i.1 = m i)]
            refine Finset.sum_congr rfl fun r _ => ?_
            by_cases hr : ∀ i : M, r.1 i.1 = m i
            · rw [dite_eq_left hr]
              simp only [Wbig, Matrix.conjTranspose_apply, Matrix.of_apply, dite_eq_left hp,
                dite_eq_left hq, dite_eq_left hr]
            · rw [dite_eq_right hr]
              simp only [Wbig, Matrix.of_apply, dite_eq_left hp, dite_eq_right hr, zero_mul]
          rw [hsum]
          have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hWm) ⟨p, hp⟩) ⟨q, hq⟩
          rw [star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply] at h1
          have hiff : (⟨p, hp⟩ : S m) = ⟨q, hq⟩ ↔ p = q := Subtype.ext_iff
          rwa [if_congr hiff rfl rfl] at h1
        · have hne : p ≠ q := fun h => hq (h ▸ hp)
          rw [ite_eq_right hne]
          refine Finset.sum_eq_zero fun r _ => ?_
          by_cases hr : ∀ i : M, r.1 i.1 = m i
          · simp only [Wbig, Matrix.conjTranspose_apply, Matrix.of_apply, dite_eq_left hp,
              dite_eq_right hq, dite_eq_left hr]
            have hqr : q ≠ r := fun h => hq (h ▸ hr)
            rw [ite_eq_right hqr, star_zero, mul_zero]
          · simp only [Wbig, Matrix.of_apply, dite_eq_left hp, dite_eq_right hr, zero_mul]
      · by_cases hq : ∀ i : M, q.1 i.1 = m i
        · have hne : p ≠ q := fun h => hp (h ▸ hq)
          rw [ite_eq_right hne]
          refine Finset.sum_eq_zero fun r _ => ?_
          by_cases hr : ∀ i : M, r.1 i.1 = m i
          · simp only [Wbig, Matrix.of_apply, dite_eq_right hp]
            have hpr : p ≠ r := fun h => hp (h ▸ hr)
            rw [ite_eq_right hpr, zero_mul]
          · simp only [Wbig, Matrix.conjTranspose_apply, Matrix.of_apply, dite_eq_left hq,
              dite_eq_right hr, star_zero, mul_zero]
        · rw [Finset.sum_eq_single p]
          · simp only [Wbig, Matrix.conjTranspose_apply, Matrix.of_apply, dite_eq_right hp,
              dite_eq_right hq]
            by_cases hpq : p = q
            · subst hpq; simp
            · simp [hpq, Ne.symm hpq]
          · intro r _ hr
            simp only [Wbig, Matrix.of_apply, dite_eq_right hp, ite_eq_right (Ne.symm hr), zero_mul]
          · simp
    have hHbig_psd : Hbig.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x => ?_⟩
      · ext p q
        simp only [Matrix.conjTranspose_apply, Hbig, Matrix.of_apply]
        by_cases hp : ∀ i : M, p.1 i.1 = m i
        · by_cases hq : ∀ i : M, q.1 i.1 = m i
          · rw [dite_eq_left hq, dite_eq_left hp, dite_eq_left hp, dite_eq_left hq]
            exact congrFun (congrFun hHm_psd.isHermitian.eq ⟨p, hp⟩) ⟨q, hq⟩
          · rw [dite_eq_right hq, dite_eq_left hp, dite_eq_right hq, star_zero]
        · by_cases hq : ∀ i : M, q.1 i.1 = m i
          · rw [dite_eq_left hq, dite_eq_right hp, dite_eq_right hp, star_zero]
          · rw [dite_eq_right hq, dite_eq_right hp, star_zero]
      · have hquad : star x ⬝ᵥ Hbig *ᵥ x =
            star (fun r : S m => x r.1) ⬝ᵥ Hm *ᵥ (fun r : S m => x r.1) := by
          simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
          rw [← sum_dite_subtype (fun p : (Fin W → Bool) × E => ∀ i : M, p.1 i.1 = m i)]
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases hp : ∀ i : M, p.1 i.1 = m i
          · rw [dite_eq_left hp,
              ← sum_dite_subtype (fun q : (Fin W → Bool) × E => ∀ i : M, q.1 i.1 = m i)]
            refine Finset.sum_congr rfl fun q _ => ?_
            by_cases hq : ∀ i : M, q.1 i.1 = m i
            · rw [dite_eq_left hq]
              simp only [Hbig, Matrix.of_apply, dite_eq_left hp, dite_eq_left hq]
            · rw [dite_eq_right hq]
              simp only [Hbig, Matrix.of_apply, dite_eq_left hp, dite_eq_right hq, zero_mul,
                mul_zero]
          · rw [dite_eq_right hp]
            exact Finset.sum_eq_zero fun q _ => by
              simp only [Hbig, Matrix.of_apply, dite_eq_right hp, zero_mul, mul_zero]
        rw [hquad]
        exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hHm_psd).2 (fun r : S m => x r.1)
    have hfact : (projMatrix M m ⊗ₖ (1 : Matrix E E ℂ)) * Δ *
        (projMatrix M m ⊗ₖ (1 : Matrix E E ℂ))ᴴ = Wbig * Hbig := by
      ext p q
      rw [hP_entry, Matrix.mul_apply]
      by_cases hp : ∀ i : M, p.1 i.1 = m i
      · by_cases hq : ∀ i : M, q.1 i.1 = m i
        · rw [ite_eq_left ⟨hp, hq⟩]
          have hsum : ∑ r : (Fin W → Bool) × E, Wbig p r * Hbig r q =
              ∑ r : S m, Wm ⟨p, hp⟩ r * Hm r ⟨q, hq⟩ := by
            rw [← sum_dite_subtype (fun r : (Fin W → Bool) × E => ∀ i : M, r.1 i.1 = m i)]
            refine Finset.sum_congr rfl fun r _ => ?_
            by_cases hr : ∀ i : M, r.1 i.1 = m i
            · rw [dite_eq_left hr]
              simp only [Wbig, Hbig, Matrix.of_apply, dite_eq_left hp, dite_eq_left hq,
                dite_eq_left hr]
            · rw [dite_eq_right hr]
              simp only [Wbig, Matrix.of_apply, dite_eq_left hp, dite_eq_right hr, zero_mul]
          rw [hsum]
          exact (congrFun (congrFun hWm_eq ⟨p, hp⟩) ⟨q, hq⟩).symm
        · rw [ite_eq_right fun h => hq h.2]
          symm
          refine Finset.sum_eq_zero fun r _ => ?_
          by_cases hr : ∀ i : M, r.1 i.1 = m i
          · simp only [Hbig, Matrix.of_apply, dite_eq_left hr, dite_eq_right hq, mul_zero]
          · simp only [Hbig, Matrix.of_apply, dite_eq_right hr, mul_zero]
      · rw [ite_eq_right fun h => hp h.1]
        symm
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hr : ∀ i : M, r.1 i.1 = m i
        · simp only [Wbig, Matrix.of_apply, dite_eq_right hp]
          have hpr : p ≠ r := fun h => hp (h ▸ hr)
          rw [ite_eq_right hpr, zero_mul]
        · simp only [Hbig, Matrix.of_apply, dite_eq_right hr, mul_zero]
    have htrH : Hbig.trace.re = (Δm m).traceNorm := by
      change (∑ p : (Fin W → Bool) × E, Hbig p p).re = (Hm.trace).re
      congr 1
      rw [Matrix.trace, ← sum_dite_subtype (fun p : (Fin W → Bool) × E => ∀ i : M, p.1 i.1 = m i)]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : ∀ i : M, p.1 i.1 = m i
      · rw [dite_eq_left hp]; simp only [Hbig, Matrix.of_apply, Matrix.diag_apply, dite_eq_left hp]
      · rw [dite_eq_right hp]; simp only [Hbig, Matrix.of_apply, dite_eq_right hp]
    obtain ⟨V, hV, hVeq, _⟩ := ((projMatrix M m ⊗ₖ (1 : Matrix E E ℂ)) * Δ *
      (projMatrix M m ⊗ₖ (1 : Matrix E E ℂ))ᴴ).traceNorm_eq_max_re_trace
    rw [← hVeq, hfact, ← Matrix.mul_assoc, ← htrH]
    have hVadj : Vᴴ ∈ unitaryGroup ((Fin W → Bool) × E) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      exact (Matrix.mem_unitaryGroup_iff').mp hV
    exact re_trace_mul_le_trace_of_unitary (Vᴴ * Wbig) Hbig
      ((unitaryGroup _ ℂ).mul_mem hVadj hWbig) hHbig_psd
  -- Step 2: Glue optimal block unitaries `Um` into one block-diagonal unitary `U`
  have hsum_le : ∑ m : M → Bool, (Δm m).traceNorm ≤ Δ.traceNorm := by
    choose Um hUm hUm_eq _ using fun m => (Δm m).traceNorm_eq_max_re_trace
    have hUm_congr : ∀ {m₁ m₂ : M → Bool} (h : m₁ = m₂) (a b : S m₁),
        Um m₂ ⟨a.1, fun i => (a.2 i).trans (congrFun h i)⟩
          ⟨b.1, fun i => (b.2 i).trans (congrFun h i)⟩ = Um m₁ a b := by
      rintro m₁ _ rfl a b; rfl
    let tag : (Fin W → Bool) × E → (M → Bool) := fun p i => p.1 i.1
    let U : Matrix ((Fin W → Bool) × E) ((Fin W → Bool) × E) ℂ :=
      Matrix.of fun p q =>
        if h : tag p = tag q then
          Um (tag p) ⟨p, fun _ => rfl⟩ ⟨q, fun i => (congrFun h i).symm⟩
        else 0
    have hU : U ∈ unitaryGroup ((Fin W → Bool) × E) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]
      ext p q
      rw [Matrix.mul_apply, Matrix.one_apply]
      by_cases hpq : tag p = tag q
      · have hsum : ∑ r : (Fin W → Bool) × E, U p r * (Uᴴ) r q =
            ∑ r : S (tag p), Um (tag p) ⟨p, fun _ => rfl⟩ r *
              (Um (tag p))ᴴ r ⟨q, fun i => (congrFun hpq i).symm⟩ := by
          rw [← sum_dite_subtype (fun r : (Fin W → Bool) × E => ∀ i : M, r.1 i.1 = tag p i)]
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hr : ∀ i : M, r.1 i.1 = tag p i
          · rw [dite_eq_left hr]
            have hpr : tag p = tag r := funext fun i => (hr i).symm
            have hqr : tag q = tag r := hpq.symm.trans hpr
            simp only [U, Matrix.conjTranspose_apply, Matrix.of_apply, dite_eq_left hpr,
              dite_eq_left hqr]
            congr 2
            exact hUm_congr hpq ⟨q, fun i => (congrFun hpq i).symm⟩ ⟨r, hr⟩
          · rw [dite_eq_right hr]
            have hpr : tag p ≠ tag r := fun h => hr fun i => (congrFun h i).symm
            simp only [U, Matrix.of_apply, dite_eq_right hpr, zero_mul]
        rw [hsum]
        have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp (hUm (tag p)))
          ⟨p, fun _ => rfl⟩) ⟨q, fun i => (congrFun hpq i).symm⟩
        rw [star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply] at h1
        have hiff : (⟨p, fun _ => rfl⟩ : S (tag p)) = ⟨q, fun i => (congrFun hpq i).symm⟩ ↔
            p = q := Subtype.ext_iff
        rwa [if_congr hiff rfl rfl] at h1
      · have hne : p ≠ q := fun h => hpq (congrArg tag h)
        rw [ite_eq_right hne]
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hpr : tag p = tag r
        · have hqr : tag q ≠ tag r := fun h => hpq (hpr.trans h.symm)
          simp only [U, Matrix.conjTranspose_apply, Matrix.of_apply, dite_eq_right hqr, star_zero,
            mul_zero]
        · simp only [U, Matrix.of_apply, dite_eq_right hpr, zero_mul]
    have htr : (Uᴴ * Δ).trace.re = ∑ m : M → Bool, (Δm m).traceNorm := by
      simp_rw [← hUm_eq]
      rw [← Complex.re_sum]
      congr 1
      rw [Matrix.trace]
      simp only [Matrix.diag_apply]
      have hfib := (Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset ((Fin W → Bool) × E)))
        (t := (Finset.univ : Finset (M → Bool))) (g := tag) (fun _ _ => Finset.mem_univ _)
        (fun p => (Uᴴ * Δ) p p)).symm
      rw [hfib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Matrix.trace, ← sum_dite_subtype (fun p : (Fin W → Bool) × E => ∀ i : M, p.1 i.1 = m i)]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : ∀ i : M, p.1 i.1 = m i
      · have hpm : tag p = m := funext hp
        rw [ite_eq_left hpm, dite_eq_left hp]
        simp only [Matrix.diag_apply, Matrix.mul_apply]
        rw [← sum_dite_subtype (fun r : (Fin W → Bool) × E => ∀ i : M, r.1 i.1 = m i)]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hr : ∀ i : M, r.1 i.1 = m i
        · rw [dite_eq_left hr]
          have hrm : tag r = m := funext hr
          have hrp : tag r = tag p := hrm.trans hpm.symm
          simp only [Matrix.conjTranspose_apply, U, Matrix.of_apply, dite_eq_left hrp, Δm,
            Matrix.submatrix_apply]
          congr 2
          exact hUm_congr hrm.symm ⟨r, hr⟩ ⟨p, hp⟩
        · rw [dite_eq_right hr]
          have hrp : tag r ≠ tag p := fun h => hr fun i => congrFun (h.trans hpm) i
          simp only [Matrix.conjTranspose_apply, U, Matrix.of_apply, dite_eq_right hrp, star_zero,
            zero_mul]
      · have hpm : tag p ≠ m := fun h => hp fun i => congrFun h i
        rw [ite_eq_right hpm, dite_eq_right hp]
    rw [← htr]
    exact Δ.re_trace_conjTranspose_mul_le_traceNorm U hU
  exact (Finset.sum_le_sum fun m _ => hblock m).trans hsum_le

/-- **Trace-norm contractivity of dynamic 1D quantum circuits**: every `DynamicLineCircuit W`
induces a CPTP channel contracting matrix trace norm (`‖Φ(Δ)‖₁ ≤ ‖Δ‖₁`) with arbitrary finite
reference system `E`. -/
theorem DynamicLineCircuit.traceNorm_applyChannelExt_le {W : ℕ} {E : Type*} [Fintype E]
    [DecidableEq E] (C : DynamicLineCircuit W)
    (Δ : Matrix ((Fin W → Bool) × E) ((Fin W → Bool) × E) ℂ) :
    (C.applyChannelExt Δ).traceNorm ≤ Δ.traceNorm := by
  induction C generalizing Δ with
  | nil => rw [applyChannelExt_nil]
  | unitary L rest ih =>
    rw [applyChannelExt_unitary]
    have hstep := traceNorm_unitary_conj_le (onFirst (κ := E) L.matrix) Δ
    rw [Cslib.Quantum.coe_onFirst] at hstep
    exact (ih _).trans hstep
  | measure M branch ih =>
    rw [applyChannelExt_measure]
    calc (∑ m : M → Bool, (branch m).applyChannelExt
            ((projMatrix M m ⊗ₖ (1 : Matrix E E ℂ)) * Δ *
              (projMatrix M m ⊗ₖ (1 : Matrix E E ℂ))ᴴ)).traceNorm
        ≤ ∑ m : M → Bool, ((branch m).applyChannelExt
            ((projMatrix M m ⊗ₖ (1 : Matrix E E ℂ)) * Δ *
              (projMatrix M m ⊗ₖ (1 : Matrix E E ℂ))ᴴ)).traceNorm :=
          traceNorm_sum_le _ _
      _ ≤ ∑ m : M → Bool, ((projMatrix M m ⊗ₖ (1 : Matrix E E ℂ)) * Δ *
            (projMatrix M m ⊗ₖ (1 : Matrix E E ℂ))ᴴ).traceNorm :=
          Finset.sum_le_sum fun m _ => ih m _
      _ ≤ Δ.traceNorm := sum_traceNorm_proj_le M Δ

/-! ### Depth-1 Classically Controlled Phase Circuits (`QFS_{A, C_1}`, `QFS†_{A, C_2}`) -/

private theorem stdAddChar_bitsEquivZMod_eq_prod (n : ℕ) (a : Fin n → Bool) (c : ZMod (2 ^ n)) :
    ZMod.stdAddChar (bitsEquivZMod n a * c) =
      ∏ k : Fin n,
        if a k then
          Complex.exp (Complex.I * ((2 * Real.pi * ((2 ^ k.val : ℕ) * (c.val : ℝ)) /
            (2 ^ n : ℝ) : ℝ) : ℂ))
        else 1 := by
  have h1 := Cslib.Quantum.qft_apply_eq_exp (N := 2 ^ n) (bitsEquivZMod n a) c
  rw [Cslib.Quantum.qft_apply, div_eq_inv_mul, ← Complex.ofReal_inv] at h1
  have hne : ((((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) : ℂ)) ≠ 0 := by positivity
  have hchar : ZMod.stdAddChar (bitsEquivZMod n a * c) =
      Complex.exp (2 * Real.pi * Complex.I * (bitsEquivZMod n a).val * c.val / (2 ^ n : ℕ)) :=
    mul_left_cancel₀ hne h1
  rw [hchar, val_bitsEquivZMod_eq_sum]
  have hprod : ∏ k : Fin n,
        (if a k then
          Complex.exp (Complex.I * ((2 * Real.pi * ((2 ^ k.val : ℕ) * (c.val : ℝ)) /
            (2 ^ n : ℝ) : ℝ) : ℂ))
        else 1) =
      ∏ k : Fin n,
        Complex.exp (2 * Real.pi * Complex.I * (((a k).toNat * 2 ^ k.val : ℕ) : ℂ) * c.val /
          (2 ^ n : ℕ)) := by
    refine Finset.prod_congr rfl fun k _ => ?_
    cases a k <;> simp only [↓reduceIte, Bool.toNat_true, Bool.toNat_false, one_mul, zero_mul,
      Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, Bool.false_eq_true]
    congr 1; push_cast; ring
  rw [hprod, ← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]

/-- Depth-1 `4n`-qubit circuit applying phase `ω_N^{k * c}` to register `A` in LSB-first physical
order (`A_k` on wire `4k`). -/
noncomputable def classicalPhaseLSBOn4n (n : ℕ) (c : ZMod (2 ^ n)) : LineCircuit (4 * n) :=
  [singleQubitLayer ((List.finRange n).map fun k => ⟨4 * k.val, by omega⟩)
    ((List.nodup_finRange n).map fun a b h => Fin.ext (by simp only [Fin.mk.injEq] at h; omega))
    (fun q => phaseGate (2 * Real.pi * ((2 ^ (q.val / 4) : ℕ) * (c.val : ℝ)) / (2 ^ n : ℝ)))]

theorem classicalPhaseLSBOn4n_depth (n : ℕ) (c : ZMod (2 ^ n)) :
    (classicalPhaseLSBOn4n n c).depth = 1 := by
  rfl

theorem classicalPhaseLSBOn4n_matrix_apply (n : ℕ) (c : ZMod (2 ^ n))
    (y x : Fin (4 * n) → Bool) :
    ((classicalPhaseLSBOn4n n c).matrix : Matrix _ _ ℂ) y x =
      if y = x then ZMod.stdAddChar (bitsEquivZMod n (layout4nEquiv n x).1 * c) else 0 := by
  rw [classicalPhaseLSBOn4n, LineCircuit.matrix_cons, LineCircuit.matrix_nil, one_mul,
    matrix_singleQubitLayer_apply, List.map_map]
  dsimp only [Function.comp_def]
  have hprod : ((List.finRange n).map fun k : Fin n =>
        (phaseGate (2 * Real.pi * ((2 ^ ((4 * k.val) / 4) : ℕ) * (c.val : ℝ)) / (2 ^ n : ℝ)) :
          Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
          (fun _ => y ⟨4 * k.val, by omega⟩) (fun _ => x ⟨4 * k.val, by omega⟩)).prod =
      ∏ k : Fin n,
        (phaseGate (2 * Real.pi * ((2 ^ k.val : ℕ) * (c.val : ℝ)) / (2 ^ n : ℝ)) :
          Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
          (fun _ => y ⟨4 * k.val, by omega⟩) (fun _ => x ⟨4 * k.val, by omega⟩) := by
    rw [← Fin.prod_univ_def]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hd : (4 * k.val) / 4 = k.val := by omega
    simp only [hd]
  rw [hprod]
  by_cases hyx : y = x
  · subst hyx
    rw [ite_eq_left (fun _ _ => rfl), ite_eq_left rfl, stdAddChar_bitsEquivZMod_eq_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [phaseGate_apply, ite_eq_left rfl]
    rfl
  · rw [ite_eq_right hyx]
    by_cases hoff : ∀ q : Fin (4 * n), q ∉ (List.finRange n).map (fun k => ⟨4 * k.val, by omega⟩) →
        y q = x q
    · rw [ite_eq_left hoff]
      have hex : ∃ k : Fin n, y ⟨4 * k.val, by omega⟩ ≠ x ⟨4 * k.val, by omega⟩ := by
        by_contra hall
        push Not at hall
        apply hyx; funext q
        by_cases h0 : q.val % 4 = 0
        · have hq : q = ⟨4 * (q.val / 4), by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hq]; exact hall ⟨q.val / 4, by omega⟩
        · exact hoff q fun hmem => by
            obtain ⟨k, _, hk⟩ := List.mem_map.mp hmem
            have := congrArg Fin.val hk; dsimp only at this; omega
      obtain ⟨k₀, hk₀⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
      rw [phaseGate_apply, ite_eq_right fun h => hk₀ (congrFun h 0)]
    · rw [ite_eq_right hoff]

theorem preservesAncZero_classicalPhaseLSBOn4n (n : ℕ) (c : ZMod (2 ^ n)) :
    DynamicLineCircuit.PreservesAncZero (classicalAddAncSet n)
      (classicalPhaseLSBOn4n n c).matrix := by
  rw [DynamicLineCircuit.preservesAncZero_iff]
  intro y x hx ⟨a, ha, hya⟩
  rw [classicalPhaseLSBOn4n_matrix_apply, ite_eq_right]
  intro hyx; subst hyx; rw [hx a ha] at hya; exact Bool.false_ne_true hya

/-- Depth-1 `4n`-qubit circuit applying phase `ω_N^{j * c}` to register `A` in MSB-first physical
order (`A_{n-1-k}` on wire `4k`, matching `meshedEquiv n`). -/
noncomputable def classicalPhaseMSBOn4n (n : ℕ) (c : ZMod (2 ^ n)) : LineCircuit (4 * n) :=
  [singleQubitLayer ((List.finRange n).map fun k => ⟨4 * k.val, by omega⟩)
    ((List.nodup_finRange n).map fun a b h => Fin.ext (by simp only [Fin.mk.injEq] at h; omega))
    (fun q => phaseGate (2 * Real.pi * ((2 ^ (n - 1 - q.val / 4) : ℕ) * (c.val : ℝ)) /
      (2 ^ n : ℝ)))]

theorem classicalPhaseMSBOn4n_depth (n : ℕ) (c : ZMod (2 ^ n)) :
    (classicalPhaseMSBOn4n n c).depth = 1 := by
  rfl

theorem classicalPhaseMSBOn4n_matrix_apply (n : ℕ) (c : ZMod (2 ^ n))
    (y x : Fin (4 * n) → Bool) :
    ((classicalPhaseMSBOn4n n c).matrix : Matrix _ _ ℂ) y x =
      if y = x then
        ZMod.stdAddChar (bitsEquivZMod n (bitRev n (layout4nEquiv n x).1) * c)
      else 0 := by
  rw [classicalPhaseMSBOn4n, LineCircuit.matrix_cons, LineCircuit.matrix_nil, one_mul,
    matrix_singleQubitLayer_apply, List.map_map]
  dsimp only [Function.comp_def]
  have hprod : ((List.finRange n).map fun k : Fin n =>
        (phaseGate (2 * Real.pi * ((2 ^ (n - 1 - (4 * k.val) / 4) : ℕ) * (c.val : ℝ)) /
          (2 ^ n : ℝ)) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
          (fun _ => y ⟨4 * k.val, by omega⟩) (fun _ => x ⟨4 * k.val, by omega⟩)).prod =
      ∏ k : Fin n,
        (phaseGate (2 * Real.pi * ((2 ^ (n - 1 - k.val) : ℕ) * (c.val : ℝ)) / (2 ^ n : ℝ)) :
          Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
          (fun _ => y ⟨4 * k.val, by omega⟩) (fun _ => x ⟨4 * k.val, by omega⟩) := by
    rw [← Fin.prod_univ_def]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hd : (4 * k.val) / 4 = k.val := by omega
    simp only [hd]
  rw [hprod]
  by_cases hyx : y = x
  · subst hyx
    rw [ite_eq_left (fun _ _ => rfl), ite_eq_left rfl, stdAddChar_bitsEquivZMod_eq_prod]
    exact Fintype.prod_equiv (Fin.revPerm (n := n)) _ _ fun k => by
      rw [phaseGate_apply, ite_eq_left rfl, bitRev_apply]
      have hval : (Fin.revPerm k).val = n - 1 - k.val := by simp [Fin.val_rev]; omega
      have hrev : (Fin.revPerm k).rev = k := Fin.rev_rev k
      simp only [hval, hrev]
      rfl
  · rw [ite_eq_right hyx]
    by_cases hoff : ∀ q : Fin (4 * n), q ∉ (List.finRange n).map (fun k => ⟨4 * k.val, by omega⟩) →
        y q = x q
    · rw [ite_eq_left hoff]
      have hex : ∃ k : Fin n, y ⟨4 * k.val, by omega⟩ ≠ x ⟨4 * k.val, by omega⟩ := by
        by_contra hall
        push Not at hall
        apply hyx; funext q
        by_cases h0 : q.val % 4 = 0
        · have hq : q = ⟨4 * (q.val / 4), by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hq]; exact hall ⟨q.val / 4, by omega⟩
        · exact hoff q fun hmem => by
            obtain ⟨k, _, hk⟩ := List.mem_map.mp hmem
            have := congrArg Fin.val hk; dsimp only at this; omega
      obtain ⟨k₀, hk₀⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
      rw [phaseGate_apply, ite_eq_right fun h => hk₀ (congrFun h 0)]
    · rw [ite_eq_right hoff]

theorem preservesAncZero_classicalPhaseMSBOn4n (n : ℕ) (c : ZMod (2 ^ n)) :
    DynamicLineCircuit.PreservesAncZero (classicalAddAncSet n)
      (classicalPhaseMSBOn4n n c).matrix := by
  rw [DynamicLineCircuit.preservesAncZero_iff]
  intro y x hx ⟨a, ha, hya⟩
  rw [classicalPhaseMSBOn4n_matrix_apply, ite_eq_right]
  intro hyx; subst hyx; rw [hx a ha] at hya; exact Bool.false_ne_true hya

/-! ### Exact `4n`-Qubit QFT and Five-Step Cancellation Identity (`eq:constr_generalinputs2`) -/

/-- Exact `2n`-qubit QFT unitary `qftAB n` lifted onto wires `(4k, 4k + 1)` of the `4n`-qubit line.
-/
noncomputable def qftOn4n (n : ℕ) : unitaryGroup (Fin (4 * n) → Bool) ℂ :=
  lift2nUnitary (qftAB n)

theorem qftOn4n_eq (n : ℕ) : qftOn4n n = lift2nUnitary (qftAB n) := by rfl

theorem meshedEquiv_lift2n_fst (n : ℕ) (x : Fin (4 * n) → Bool) :
    (meshedEquiv n (x ∘ lift2nEmb n)).1 = bitRev n (layout4nEquiv n x).1 := by
  funext ℓ
  change x (lift2nEmb n (aWire n ℓ)) = x ⟨4 * ℓ.rev.val, by omega⟩
  congr 1; apply Fin.ext
  simp only [lift2nEmb_val, aWire_val, Fin.val_rev]; omega

theorem qftOn4n_apply_of_ancZero (n : ℕ) (y x : Fin (4 * n) → Bool)
    (hx : ∀ a ∈ classicalAddAncSet n, x a = false) :
    (qftOn4n n : Matrix _ _ ℂ) y x =
      if ∀ a ∈ classicalAddAncSet n, y a = false then
        (((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) : ℂ) *
          ZMod.stdAddChar (bitsEquivZMod n (layout4nEquiv n y).1 *
            bitsEquivZMod n (bitRev n (layout4nEquiv n x).1))
      else 0 := by
  rw [qftOn4n, lift2nUnitary_apply, qftAB_eq_reindex, reindexUnitary_apply,
    Cslib.Quantum.onFirst_apply]
  have hiff :
      ((split4nEquiv n y).2 = (split4nEquiv n x).2 ∧
        (meshedEquiv n (y ∘ lift2nEmb n)).2 = (meshedEquiv n (x ∘ lift2nEmb n)).2) ↔
      ∀ a ∈ classicalAddAncSet n, y a = false := by
    constructor
    · rintro ⟨h2, hb⟩ a ha
      have hmod : 1 ≤ a.val % 4 := (mem_classicalAddAncSet_iff n a).mp ha
      rcases (show a.val % 4 = 1 ∨ a.val % 4 = 2 ∨ a.val % 4 = 3 by omega) with h | h | h
      · have hstep := congrFun hb ⟨a.val / 4, by omega⟩
        change y (lift2nEmb n (bWire n ⟨a.val / 4, by omega⟩)) =
          x (lift2nEmb n (bWire n ⟨a.val / 4, by omega⟩)) at hstep
        have haeq : lift2nEmb n (bWire n ⟨a.val / 4, by omega⟩) = a :=
          Fin.ext (by simp only [lift2nEmb_val, bWire_val]; omega)
        rw [haeq] at hstep; rw [hstep, hx a ha]
      · have hstep := congrFun h2 ⟨2 * (a.val / 4), by omega⟩
        change y ⟨4 * ((2 * (a.val / 4)) / 2) + (2 * (a.val / 4)) % 2 + 2, _⟩ =
          x ⟨4 * ((2 * (a.val / 4)) / 2) + (2 * (a.val / 4)) % 2 + 2, _⟩ at hstep
        have haeq : (⟨4 * ((2 * (a.val / 4)) / 2) + (2 * (a.val / 4)) % 2 + 2, by omega⟩ :
            Fin (4 * n)) = a := Fin.ext (by dsimp only; omega)
        rw [haeq] at hstep; rw [hstep, hx a ha]
      · have hstep := congrFun h2 ⟨2 * (a.val / 4) + 1, by omega⟩
        change y ⟨4 * ((2 * (a.val / 4) + 1) / 2) + (2 * (a.val / 4) + 1) % 2 + 2, _⟩ =
          x ⟨4 * ((2 * (a.val / 4) + 1) / 2) + (2 * (a.val / 4) + 1) % 2 + 2, _⟩ at hstep
        have haeq : (⟨4 * ((2 * (a.val / 4) + 1) / 2) + (2 * (a.val / 4) + 1) % 2 + 2, by omega⟩ :
            Fin (4 * n)) = a := Fin.ext (by dsimp only; omega)
        rw [haeq] at hstep; rw [hstep, hx a ha]
    · intro hy
      refine ⟨funext fun q => ?_, funext fun m => ?_⟩
      · have ha : (⟨4 * (q.val / 2) + q.val % 2 + 2, by omega⟩ : Fin (4 * n)) ∈
            classicalAddAncSet n := by
          rw [mem_classicalAddAncSet_iff]; dsimp only; omega
        change y _ = x _
        rw [hy _ ha, hx _ ha]
      · have ha : lift2nEmb n (bWire n m) ∈ classicalAddAncSet n := by
          rw [mem_classicalAddAncSet_iff]; simp only [lift2nEmb_val, bWire_val]; omega
        change y _ = x _
        rw [hy _ ha, hx _ ha]
  by_cases hy : ∀ a ∈ classicalAddAncSet n, y a = false
  · obtain ⟨h1, h2⟩ := hiff.mpr hy
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hy, mul_one, qftReversedOnQubits_eq_mul,
      Submonoid.coe_mul, Matrix.mul_apply, meshedEquiv_lift2n_fst, meshedEquiv_lift2n_fst]
    rw [Finset.sum_eq_single (layout4nEquiv n y).1]
    · rw [bitRevUnitary_apply, ite_eq_left rfl, one_mul, qftOnQubits_apply]
    · intro k _ hk
      rw [bitRevUnitary_apply, ite_eq_right fun h => hk ((bitRev n).injective h).symm, zero_mul]
    · simp
  · rw [ite_eq_right hy]
    by_cases h1 : (split4nEquiv n y).2 = (split4nEquiv n x).2
    · rw [ite_eq_left h1, ite_eq_right fun h2 => hy (hiff.mp ⟨h1, h2⟩), mul_zero]
    · rw [ite_eq_right h1]

theorem preservesAncZero_qftOn4n (n : ℕ) :
    DynamicLineCircuit.PreservesAncZero (classicalAddAncSet n) (qftOn4n n) := by
  rw [DynamicLineCircuit.preservesAncZero_iff]
  intro y x hx ⟨a, ha, hya⟩
  rw [qftOn4n_apply_of_ancZero n y x hx, ite_eq_right]
  intro hy; rw [hy a ha] at hya; exact Bool.false_ne_true hya

/-- **Exact five-step decoding identity (`eq:constr_generalinputs2`, L822–829, with sign-repaired
`ADD(+c₁)`)**: on every ancilla-zero basis state `|j⟩_A |0⟩_{BXw}`,
`ADD(+c₁) · QFS†(c₂) · QFT · ADD(+c₂) · QFS(c₁) = QFT`. -/
theorem exact_five_step_cancellation_on_ancZero (n : ℕ) (c₁ c₂ : ZMod (2 ^ n))
    (y x : Fin (4 * n) → Bool) (hx : ∀ a ∈ classicalAddAncSet n, x a = false) :
    ((addConstLSBOn4n n c₁ * (classicalPhaseLSBOn4n n (-c₂)).matrix * qftOn4n n *
        addConstMSBOn4n n c₂ * (classicalPhaseMSBOn4n n c₁).matrix :
        unitaryGroup _ ℂ) : Matrix _ _ ℂ) y x =
      (qftOn4n n : Matrix _ _ ℂ) y x := by
  let x' : Fin (4 * n) → Bool :=
    (layout4nEquiv n).symm (bitRev n (addConstPerm n c₂ (bitRev n (layout4nEquiv n x).1)),
      (layout4nEquiv n x).2)
  let y' : Fin (4 * n) → Bool :=
    (layout4nEquiv n).symm ((addConstPerm n c₁).symm (layout4nEquiv n y).1,
      (layout4nEquiv n y).2)
  have hx'_anc : ∀ a ∈ classicalAddAncSet n, x' a = false := by
    intro a ha
    have hmod : 1 ≤ a.val % 4 := (mem_classicalAddAncSet_iff n a).mp ha
    have h2 : (layout4nEquiv n x').2 = (layout4nEquiv n x).2 := by simp [x']
    have h2k := congrFun h2 ⟨a.val / 4, by omega⟩
    have haeq : x' a = x a := by
      rcases (show a.val % 4 = 1 ∨ a.val % 4 = 2 ∨ a.val % 4 = 3 by omega) with h | h | h
      · have hf : (⟨4 * (a.val / 4) + 1, by omega⟩ : Fin (4 * n)) = a :=
          Fin.ext (by dsimp only; omega)
        rw [← hf]; exact congrArg Prod.fst h2k
      · have hf : (⟨4 * (a.val / 4) + 2, by omega⟩ : Fin (4 * n)) = a :=
          Fin.ext (by dsimp only; omega)
        rw [← hf]; exact congrArg (fun t => t.2.1) h2k
      · have hf : (⟨4 * (a.val / 4) + 3, by omega⟩ : Fin (4 * n)) = a :=
          Fin.ext (by dsimp only; omega)
        rw [← hf]; exact congrArg (fun t => t.2.2) h2k
    rw [haeq, hx a ha]
  have hy'_anc_iff : (∀ a ∈ classicalAddAncSet n, y' a = false) ↔
      (∀ a ∈ classicalAddAncSet n, y a = false) := by
    have h2 : (layout4nEquiv n y').2 = (layout4nEquiv n y).2 := by simp [y']
    refine forall_congr' fun a => imp_congr_right fun ha => ?_
    have hmod : 1 ≤ a.val % 4 := (mem_classicalAddAncSet_iff n a).mp ha
    have h2k := congrFun h2 ⟨a.val / 4, by omega⟩
    have haeq : y' a = y a := by
      rcases (show a.val % 4 = 1 ∨ a.val % 4 = 2 ∨ a.val % 4 = 3 by omega) with h | h | h
      · have hf : (⟨4 * (a.val / 4) + 1, by omega⟩ : Fin (4 * n)) = a :=
          Fin.ext (by dsimp only; omega)
        rw [← hf]; exact congrArg Prod.fst h2k
      · have hf : (⟨4 * (a.val / 4) + 2, by omega⟩ : Fin (4 * n)) = a :=
          Fin.ext (by dsimp only; omega)
        rw [← hf]; exact congrArg (fun t => t.2.1) h2k
      · have hf : (⟨4 * (a.val / 4) + 3, by omega⟩ : Fin (4 * n)) = a :=
          Fin.ext (by dsimp only; omega)
        rw [← hf]; exact congrArg (fun t => t.2.2) h2k
    rw [haeq]
  -- Evaluate the 5-factor matrix product step by step
  have h1 : ∀ z, (addConstLSBOn4n n c₁ : Matrix _ _ ℂ) y z = if z = y' then 1 else 0 := by
    intro z
    rw [addConstLSBOn4n_apply]
    have hiff : (y = fun q => if h : q.val % 4 = 0 then
        addConstPerm n c₁ (fun k => z ⟨4 * k.val, by omega⟩) ⟨q.val / 4, by omega⟩ else z q) ↔
        z = y' := by
      constructor
      · intro hy
        apply (layout4nEquiv n).injective
        simp only [y', Equiv.apply_symm_apply]
        apply Prod.ext
        · refine (Equiv.eq_symm_apply (addConstPerm n c₁)).mpr ?_
          funext k
          have hk := congrFun hy ⟨4 * k.val, by omega⟩
          have hm : (4 * k.val) % 4 = 0 := by omega
          have hd : (4 * k.val) / 4 = k.val := by omega
          simp only [hm, ↓reduceDIte] at hk
          change (addConstPerm n c₁ (layout4nEquiv n z).1) k = y ⟨4 * k.val, by omega⟩
          rw [hk]
          exact congrArg (addConstPerm n c₁ (layout4nEquiv n z).1) (Fin.ext hd.symm)
        · funext k
          have h1k := congrFun hy ⟨4 * k.val + 1, by omega⟩
          have h2k := congrFun hy ⟨4 * k.val + 2, by omega⟩
          have h3k := congrFun hy ⟨4 * k.val + 3, by omega⟩
          simp only [show (4 * k.val + 1) % 4 ≠ 0 by omega,
            show (4 * k.val + 2) % 4 ≠ 0 by omega,
            show (4 * k.val + 3) % 4 ≠ 0 by omega, ↓reduceDIte] at h1k h2k h3k
          exact Prod.ext h1k.symm (Prod.ext h2k.symm h3k.symm)
      · intro hz; subst hz
        funext q
        by_cases h0 : q.val % 4 = 0
        · rw [dite_eq_left h0]
          have h1' : (fun k : Fin n => y' ⟨4 * k.val, by omega⟩) =
              (addConstPerm n c₁).symm (layout4nEquiv n y).1 := by
            funext k; exact congrFun (congrArg Prod.fst ((layout4nEquiv n).apply_symm_apply _)) k
          rw [h1', Equiv.apply_symm_apply]
          change y q = y ⟨4 * (q.val / 4), by omega⟩
          congr 1; exact Fin.ext (by dsimp only; omega)
        · rw [dite_eq_right h0]
          have h2k := congrFun (congrArg Prod.snd ((layout4nEquiv n).apply_symm_apply
            ((addConstPerm n c₁).symm (layout4nEquiv n y).1, (layout4nEquiv n y).2)))
            ⟨q.val / 4, by omega⟩
          rcases (show q.val % 4 = 1 ∨ q.val % 4 = 2 ∨ q.val % 4 = 3 by omega) with h | h | h
          · have hf : (⟨4 * (q.val / 4) + 1, by omega⟩ : Fin (4 * n)) = q :=
              Fin.ext (by dsimp only; omega)
            rw [← hf]; exact (congrArg Prod.fst h2k).symm
          · have hf : (⟨4 * (q.val / 4) + 2, by omega⟩ : Fin (4 * n)) = q :=
              Fin.ext (by dsimp only; omega)
            rw [← hf]; exact (congrArg (fun t => t.2.1) h2k).symm
          · have hf : (⟨4 * (q.val / 4) + 3, by omega⟩ : Fin (4 * n)) = q :=
              Fin.ext (by dsimp only; omega)
            rw [← hf]; exact (congrArg (fun t => t.2.2) h2k).symm
    exact if_congr hiff rfl rfl
  have h4 : ∀ z, (addConstMSBOn4n n c₂ : Matrix _ _ ℂ) z x = if z = x' then 1 else 0 := by
    intro z
    rw [addConstMSBOn4n_apply]
    have hiff : (z = fun q => if h : q.val % 4 = 0 then
        bitRev n (addConstPerm n c₂ (bitRev n (fun k => x ⟨4 * k.val, by omega⟩)))
          ⟨q.val / 4, by omega⟩ else x q) ↔ z = x' := by
      have hx'eq : (fun q : Fin (4 * n) => if h : q.val % 4 = 0 then
          bitRev n (addConstPerm n c₂ (bitRev n (fun k => x ⟨4 * k.val, by omega⟩)))
            ⟨q.val / 4, by omega⟩ else x q) = x' := by
        apply (layout4nEquiv n).injective
        simp only [x', Equiv.apply_symm_apply]
        apply Prod.ext
        · funext k
          change (if h : (4 * k.val) % 4 = 0 then _ else _) = _
          rw [dite_eq_left (by omega)]
          exact congrArg
            (bitRev n (addConstPerm n c₂ (bitRev n (fun k => x ⟨4 * k.val, by omega⟩))))
            (Fin.ext (by dsimp only; omega))
        · funext k
          rw [layout4nEquiv_snd, layout4nEquiv_snd]
          refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (dsimp only; exact dite_eq_right (by omega))
      rw [hx'eq]
    exact if_congr hiff rfl rfl
  -- Collapse the 4 matrix multiplications
  have hmul :
      ((addConstLSBOn4n n c₁ * (classicalPhaseLSBOn4n n (-c₂)).matrix * qftOn4n n *
          addConstMSBOn4n n c₂ * (classicalPhaseMSBOn4n n c₁).matrix :
          unitaryGroup _ ℂ) : Matrix _ _ ℂ) y x =
        ZMod.stdAddChar (bitsEquivZMod n (layout4nEquiv n y').1 * (-c₂)) *
          (qftOn4n n : Matrix _ _ ℂ) y' x' *
          ZMod.stdAddChar (bitsEquivZMod n (bitRev n (layout4nEquiv n x).1) * c₁) := by
    simp only [Submonoid.coe_mul]
    rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · rw [classicalPhaseMSBOn4n_matrix_apply, ite_eq_left rfl]
      rw [Matrix.mul_apply, Finset.sum_eq_single x']
      · rw [h4 x', ite_eq_left rfl, mul_one]
        rw [Matrix.mul_apply, Finset.sum_eq_single y']
        · rw [Matrix.mul_apply, Finset.sum_eq_single y']
          · rw [h1 y', ite_eq_left rfl, one_mul, classicalPhaseLSBOn4n_matrix_apply,
              ite_eq_left rfl]
          · intro w _ hw; rw [classicalPhaseLSBOn4n_matrix_apply, ite_eq_right hw, mul_zero]
          · simp
        · intro w _ hw
          rw [Matrix.mul_apply, Finset.sum_eq_single w]
          · rw [h1 w, ite_eq_right hw, zero_mul, zero_mul]
          · intro u _ hu; rw [classicalPhaseLSBOn4n_matrix_apply, ite_eq_right hu, mul_zero]
          · simp
        · simp
      · intro w _ hw; rw [h4 w, ite_eq_right hw, mul_zero]
      · simp
    · intro w _ hw; rw [classicalPhaseMSBOn4n_matrix_apply, ite_eq_right hw, mul_zero]
    · simp
  rw [hmul, qftOn4n_apply_of_ancZero n y' x' hx'_anc, qftOn4n_apply_of_ancZero n y x hx,
    if_congr hy'_anc_iff rfl rfl]
  split_ifs
  · have hx'_bits : bitsEquivZMod n (bitRev n (layout4nEquiv n x').1) =
        bitsEquivZMod n (bitRev n (layout4nEquiv n x).1) + c₂ := by
      have h1' : (layout4nEquiv n x').1 =
          bitRev n (addConstPerm n c₂ (bitRev n (layout4nEquiv n x).1)) := by simp [x']
      rw [h1', bitRev_involutive, addConstPerm_apply, Equiv.apply_symm_apply]
    have hy'_bits : bitsEquivZMod n (layout4nEquiv n y').1 =
        bitsEquivZMod n (layout4nEquiv n y).1 - c₁ := by
      simp only [y', Equiv.apply_symm_apply, addConstPerm_symm_apply]
    rw [hx'_bits, hy'_bits]
    set j : ZMod (2 ^ n) := bitsEquivZMod n (bitRev n (layout4nEquiv n x).1)
    set k : ZMod (2 ^ n) := bitsEquivZMod n (layout4nEquiv n y).1
    have hrearr :
        ZMod.stdAddChar ((k - c₁) * -c₂) *
            ((((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) : ℂ) * ZMod.stdAddChar ((k - c₁) * (j + c₂))) *
            ZMod.stdAddChar (j * c₁) =
          (((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) : ℂ) *
            (ZMod.stdAddChar ((k - c₁) * -c₂) * ZMod.stdAddChar ((k - c₁) * (j + c₂)) *
              ZMod.stdAddChar (j * c₁)) := by ring
    rw [hrearr, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  · ring

end Papers.arxiv_2504_20832
