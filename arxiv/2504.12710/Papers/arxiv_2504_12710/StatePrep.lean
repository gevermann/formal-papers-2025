module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Yang, Lihao Xu, Guojing Tian,
   Xiaoming Sun, "Quantum circuit synthesis with qudit phase gadget method", arXiv:2504.12710,
   https://arxiv.org/abs/2504.12710. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12710.Connectivity
public import Papers.arxiv_2504_12710.LowDepthDiag
public import Papers.arxiv_2504_12710.StatePrepAux

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Qudit Quantum State Preparation (Section 4.1, Algorithms 2–3, Corollary 1)

This module formalizes the qudit-by-qudit quantum state preparation framework of Section 4.1 of
arXiv:2504.12710 (Algorithms 2 and 3, the 2-qutrit amplitude-tree example, Corollary 1, and the
connectivity-restricted variant).

## Main definitions

* `treeAmp` — amplitude-tree node weight `‖ψ_p‖₂` at level `ℓ` along vertex ordering `e`.
* `statePrepStageDiag`, `statePrepStageUnitary`, `statePrepLevelUnitary`, `statePrepUnitary` —
  exact level-by-level state-preparation unitary decomposition `S_ψ`.
* `twoQutritExampleState` — the 2-qutrit state of Section 4.1 (Fig. 10).

## Main results

* `statePrepUnitary_ket_zero` — exact correctness `S_ψ |0⟩ = ψ`.
* `example_twoQutrit_tree` — verification of the 2-qutrit amplitude-tree example in Section 4.1.
* `corollary1_statePrep_unitary` — clean-ancilla state-preparation unitary `S_ψ` (used by both
  Corollary 1 and Lemma 5) with uniform depth `O(d^(n-1) log d / (n+m) + n^2 (log d)^2)` and
  size `O(d^(n-1) log d)`.
* `corollary1_statePrep_uniform` / `corollary1_statePrep_fixed_d` — Corollary 1 in both the
  uniform-in-`(n, d, m)` bound and the fixed-prime-`d` `O(d^(n-1) log d / (n+m) + n^2 log d)` form.
* `connectivity_statePrep_unitary` / `connectivity_statePrep` — connectivity-restricted state
  preparation on any connected hardware graph `G` with `O(d^(n-1) log d)` nearest-neighbor gates.
-/

namespace Papers.arxiv_2504_12710

open scoped BigOperators Matrix ComplexConjugate

public section

/-! ### 3. Level-by-Level Amplitude Tree and Exact State-Preparation Decomposition -/

/-- Combine a prefix `p : Fin ℓ → ZMod d` and suffix `y : Fin (n - ℓ) → ZMod d` into a full
`n`-qudit basis string ordered by a wire permutation `e : Fin n ≃ Fin n`. -/
def combinePrefix {d n ℓ : ℕ} (hℓ : ℓ ≤ n) (e : Fin n ≃ Fin n)
    (p : Fin ℓ → ZMod d) (y : Fin (n - ℓ) → ZMod d) : Fin n → ZMod d :=
  fun w ↦
    let idx := (e.symm w).1
    if h : idx < ℓ then p ⟨idx, h⟩ else y ⟨idx - ℓ, by have := (e.symm w).2; omega⟩

/-- Amplitude-tree node norm `‖ψ_p‖₂` at level `ℓ ≤ n` for prefix `p : Fin ℓ → ZMod d` along
wire ordering `e : Fin n ≃ Fin n`. -/
noncomputable def treeAmp {d n : ℕ} [NeZero d] (e : Fin n ≃ Fin n) (ψ : QuditState d n)
    (ℓ : ℕ) (hℓ : ℓ ≤ n) (p : Fin ℓ → ZMod d) : ℝ :=
  Real.sqrt (∑ y : Fin (n - ℓ) → ZMod d, ‖ψ.ofLp (combinePrefix hℓ e p y)‖ ^ 2)

theorem treeAmp_nonneg {d n : ℕ} [NeZero d] (e : Fin n ≃ Fin n) (ψ : QuditState d n)
    (ℓ : ℕ) (hℓ : ℓ ≤ n) (p : Fin ℓ → ZMod d) :
    0 ≤ treeAmp e ψ ℓ hℓ p :=
  Real.sqrt_nonneg _

theorem treeAmp_zero {d n : ℕ} [NeZero d] (e : Fin n ≃ Fin n) (ψ : QuditState d n)
    (hψ : ‖ψ‖ = 1) (p : Fin 0 → ZMod d) :
    treeAmp e ψ 0 (Nat.zero_le n) p = 1 := by
  rw [treeAmp]
  have hbij : (∑ y : Fin (n - 0) → ZMod d, ‖ψ.ofLp (combinePrefix (Nat.zero_le n) e p y)‖ ^ 2) =
      ∑ x : Fin n → ZMod d, ‖ψ.ofLp x‖ ^ 2 := by
    let eqv : (Fin (n - 0) → ZMod d) ≃ (Fin n → ZMod d) :=
      { toFun := combinePrefix (Nat.zero_le n) e p
        invFun := fun x i ↦ x (e ⟨i.1, by omega⟩)
        left_inv := fun y ↦ funext fun i ↦ by
          simp [combinePrefix]
        right_inv := fun x ↦ funext fun w ↦ by
          simp [combinePrefix] }
    exact Equiv.sum_comp eqv fun x ↦ ‖ψ.ofLp x‖ ^ 2
  rw [hbij]
  have hnorm : ∑ x : Fin n → ZMod d, ‖ψ.ofLp x‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  rw [hnorm, hψ, one_pow, Real.sqrt_one]

theorem treeAmp_full {d n : ℕ} [NeZero d] (e : Fin n ≃ Fin n) (ψ : QuditState d n)
    (p : Fin n → ZMod d) :
    treeAmp e ψ n le_rfl p = ‖ψ.ofLp (p ∘ e.symm)‖ := by
  rw [treeAmp]
  have : Unique (Fin (n - n) → ZMod d) :=
    { default := fun i ↦ Fin.elim0 ⟨i.1, by omega⟩
      uniq := fun f ↦ funext fun i ↦ by have := i.2; omega }
  have hsum : (∑ y : Fin (n - n) → ZMod d, ‖ψ.ofLp (combinePrefix le_rfl e p y)‖ ^ 2) =
      ‖ψ.ofLp (p ∘ e.symm)‖ ^ 2 := by
    rw [Fintype.sum_unique]
    have hcomb : ∀ y : Fin (n - n) → ZMod d, combinePrefix le_rfl e p y = p ∘ e.symm := fun _ ↦
      funext fun w ↦ by simp [combinePrefix, (e.symm w).2]
    rw [hcomb]
  rw [hsum, Real.sqrt_sq (norm_nonneg _)]

theorem treeAmp_sq_split {d n ℓ : ℕ} [NeZero d] (hℓ : ℓ < n) (e : Fin n ≃ Fin n)
    (ψ : QuditState d n) (p : Fin ℓ → ZMod d) :
    (treeAmp e ψ ℓ (le_of_lt hℓ) p) ^ 2 =
      ∑ a : ZMod d, (treeAmp e ψ (ℓ + 1) hℓ (Fin.snoc p a)) ^ 2 := by
  rw [treeAmp, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  have hrhs : (∑ a : ZMod d, (treeAmp e ψ (ℓ + 1) hℓ (Fin.snoc p a)) ^ 2) =
      ∑ a : ZMod d, ∑ y : Fin (n - (ℓ + 1)) → ZMod d,
        ‖ψ.ofLp (combinePrefix hℓ e (Fin.snoc p a) y)‖ ^ 2 :=
    Finset.sum_congr rfl fun a _ ↦ by
      rw [treeAmp, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  rw [hrhs, ← Fintype.sum_prod_type']
  let splitEquiv : (ZMod d × (Fin (n - (ℓ + 1)) → ZMod d)) ≃ (Fin (n - ℓ) → ZMod d) :=
    { toFun := fun ⟨a, y⟩ i ↦ if h : i.1 = 0 then a else y ⟨i.1 - 1, by omega⟩
      invFun := fun z ↦ (z ⟨0, by omega⟩, fun j ↦ z ⟨j.1 + 1, by omega⟩)
      left_inv := fun ⟨a, y⟩ ↦ Prod.ext (by simp) (funext fun j ↦ by simp)
      right_inv := fun z ↦ funext fun i ↦ by
        by_cases hi : i.1 = 0
        · simp only [hi, ↓reduceDIte]
          exact congrArg z (Fin.ext hi.symm)
        · simp only [hi, ↓reduceDIte]
          exact congrArg z (Fin.ext (by dsimp only; omega)) }
  symm
  refine (Finset.sum_congr rfl fun ⟨a, y⟩ _ ↦ ?_).trans
    (Equiv.sum_comp splitEquiv fun z ↦ ‖ψ.ofLp (combinePrefix (le_of_lt hℓ) e p z)‖ ^ 2)
  have hcomb : combinePrefix hℓ e (Fin.snoc p a) y =
      combinePrefix (le_of_lt hℓ) e p (splitEquiv (a, y)) := by
    ext w
    simp only [combinePrefix, splitEquiv, Equiv.coe_fn_mk]
    by_cases h1 : (e.symm w).1 < ℓ
    · have h2 : (e.symm w).1 < ℓ + 1 := by omega
      simp only [h1, h2, ↓reduceDIte]
      have hcast : (⟨(e.symm w).1, h2⟩ : Fin (ℓ + 1)) =
          (⟨(e.symm w).1, h1⟩ : Fin ℓ).castSucc := rfl
      rw [hcast, Fin.snoc_castSucc]
    · by_cases h2 : (e.symm w).1 = ℓ
      · have h3 : (e.symm w).1 < ℓ + 1 := by omega
        simp only [h1, h3, ↓reduceDIte]
        have hlast : (⟨(e.symm w).1, h3⟩ : Fin (ℓ + 1)) = Fin.last ℓ := Fin.ext h2
        have hsub0 : (e.symm w).1 - ℓ = 0 := by omega
        rw [hlast, Fin.snoc_last]; simp only [hsub0, ↓reduceDIte]
      · have h3 : ¬ ((e.symm w).1 < ℓ + 1) := by omega
        have hsub_nz : (e.symm w).1 - ℓ ≠ 0 := by omega
        simp only [h1, h3, ↓reduceDIte, hsub_nz]
        exact congrArg y (Fin.ext (by dsimp only; omega))
  rw [hcomb]

/-- Wire embedding of the first `ℓ + 1` wires under a wire permutation `e : Fin n ≃ Fin n`. -/
def prefixEmb {n : ℕ} (e : Fin n ≃ Fin n) (ℓ : Fin n) : Fin (ℓ.1 + 1) ↪ Fin n where
  toFun i := e ⟨i.1, by omega⟩
  inj' a b h := Fin.ext (by simpa using congrArg Fin.val (e.injective h))

private theorem prefixEmb_apply {n : ℕ} (e : Fin n ≃ Fin n) (ℓ : Fin n) (i : Fin (ℓ.1 + 1)) :
    prefixEmb e ℓ i = e ⟨i.1, by omega⟩ := rfl

/-- Diagonal unitary at level `ℓ` and bit stage `b` (`0 ≤ b < Nat.clog 2 d`) in Algorithms 2–3. -/
noncomputable def statePrepStageDiag {d n : ℕ} [NeZero d] (e : Fin n ≃ Fin n)
    (ψ : QuditState d n) (ℓ : Fin n) (b : ℕ) :
    Matrix.unitaryGroup (Fin (ℓ.1 + 1) → ZMod d) ℂ :=
  diagUnitary fun u : Fin (ℓ.1 + 1) → ZMod d ↦
    let p : Fin ℓ.1 → ZMod d := fun i ↦ u i.castSucc
    let v : ZMod d → ℝ := fun a ↦ treeAmp e ψ (ℓ.1 + 1) ℓ.2 (Fin.snoc p a)
    stageDiagAngle d b (splitAngle v b) (u (Fin.last ℓ.1))

/-- Single-stage lifted unitary `S_b · H_b · lift(D_{ℓ,b}) · H_b · S_b⁻¹` acting on wire `e ℓ`
controlled by prefix wires `e 0, ..., e (ℓ - 1)`. -/
noncomputable def statePrepStageUnitary {d n : ℕ} [NeZero d] (e : Fin n ≃ Fin n)
    (ψ : QuditState d n) (ℓ : Fin n) (b : ℕ) :
    Matrix.unitaryGroup (Fin n → ZMod d) ℂ :=
  placeSingle (e ℓ) (stagePhaseGate d b) *
  placeSingle (e ℓ) (stageHadamardGate d b) *
  liftUnitary (prefixEmb e ℓ) (statePrepStageDiag e ψ ℓ b) *
  placeSingle (e ℓ) (stageHadamardGate d b) *
  placeSingle (e ℓ) (stagePhaseGate d b)⁻¹

/-- Full level-`ℓ` unitary (product of the `B = Nat.clog 2 d` splitting stages `b = B - 1`
down to `0`). -/
noncomputable def statePrepLevelUnitary {d n : ℕ} [NeZero d] (e : Fin n ≃ Fin n)
    (ψ : QuditState d n) (ℓ : Fin n) :
    Matrix.unitaryGroup (Fin n → ZMod d) ℂ :=
  let B := Nat.clog 2 d
  (List.range B).foldl (fun acc t ↦ statePrepStageUnitary e ψ ℓ (B - 1 - t) * acc) 1

/-- Complete state-preparation unitary `S_ψ` (Algorithms 2–3 + final phase diagonal) along wire
ordering `e : Fin n ≃ Fin n`. -/
noncomputable def statePrepUnitary {d n : ℕ} [NeZero d] (e : Fin n ≃ Fin n)
    (ψ : QuditState d n) : Matrix.unitaryGroup (Fin n → ZMod d) ℂ :=
  diagUnitary (fun x : Fin n → ZMod d ↦ (ψ.ofLp x).arg) *
    (List.finRange n).foldl (fun acc ℓ ↦ statePrepLevelUnitary e ψ ℓ * acc) 1

/-- Action of `statePrepStageUnitary` on a ket with fixed prefix `p`: it acts on wire `e ℓ` as
the single-qudit splitting stage for `v(a) = treeAmp e ψ (ℓ+1) (Fin.snoc p a)`. -/
private theorem statePrepStageUnitary_ket {d n : ℕ} [NeZero d] (e : Fin n ≃ Fin n)
    (ψ : QuditState d n) (ℓ : Fin n) (b : ℕ) (x : Fin n → ZMod d) :
    let p : Fin ℓ.1 → ZMod d := fun i ↦ x (e ⟨i.1, by omega⟩)
    let v : ZMod d → ℝ := fun a ↦ treeAmp e ψ (ℓ.1 + 1) ℓ.2 (Fin.snoc p a)
    let G : Matrix.unitaryGroup (ZMod d) ℂ :=
      stagePhaseGate d b * stageHadamardGate d b *
        diagUnitary (stageDiagAngle d b (splitAngle v b)) *
        stageHadamardGate d b * (stagePhaseGate d b)⁻¹
    Cslib.Quantum.unitaryEquiv (statePrepStageUnitary e ψ ℓ b) (Cslib.Quantum.ket x) =
      ∑ a : ZMod d,
        (Cslib.Quantum.unitaryEquiv G (Cslib.Quantum.ket (x (e ℓ)))).ofLp a •
          Cslib.Quantum.ket (Function.update x (e ℓ) a) := by
  intro p v G
  have hlin : ∀ (U : Matrix.unitaryGroup (ZMod d) ℂ) (c : ZMod d → ℂ),
      Cslib.Quantum.unitaryEquiv (placeSingle (e ℓ) U)
        (∑ a : ZMod d, c a • Cslib.Quantum.ket (Function.update x (e ℓ) a)) =
      ∑ a : ZMod d, (∑ a' : ZMod d, (U : Matrix _ _ ℂ) a a' * c a') •
        Cslib.Quantum.ket (Function.update x (e ℓ) a) := by
    intro U c
    rw [map_sum]
    have h1 : (∑ a' : ZMod d,
          Cslib.Quantum.unitaryEquiv (placeSingle (e ℓ) U)
            (c a' • Cslib.Quantum.ket (Function.update x (e ℓ) a'))) =
        ∑ a' : ZMod d, ∑ a : ZMod d, ((U : Matrix _ _ ℂ) a a' * c a') •
          Cslib.Quantum.ket (Function.update x (e ℓ) a) := by
      refine Finset.sum_congr rfl fun a' _ ↦ ?_
      rw [map_smul, unitaryEquiv_placeSingle_ket, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Function.update_self, Function.update_idem, smul_smul, mul_comm]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ by rw [← Finset.sum_smul]
  have hD : ∀ (c : ZMod d → ℂ),
      Cslib.Quantum.unitaryEquiv (liftUnitary (prefixEmb e ℓ) (statePrepStageDiag e ψ ℓ b))
        (∑ a : ZMod d, c a • Cslib.Quantum.ket (Function.update x (e ℓ) a)) =
      ∑ a : ZMod d, (∑ a' : ZMod d,
        (diagUnitary (stageDiagAngle d b (splitAngle v b)) : Matrix _ _ ℂ) a a' * c a') •
        Cslib.Quantum.ket (Function.update x (e ℓ) a) := by
    intro c
    rw [statePrepStageDiag, liftUnitary_diagUnitary, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smul, unitaryEquiv_diagUnitary_ket, smul_smul]
    have hdiag : ∑ a' : ZMod d,
        (diagUnitary (stageDiagAngle d b (splitAngle v b)) : Matrix _ _ ℂ) a a' * c a' =
        c a * Complex.exp (Complex.I * (stageDiagAngle d b (splitAngle v b) a : ℂ)) := by
      simp [diagUnitary_apply, mul_comm]
    rw [hdiag]
    congr 2
    have hpref : (fun i : Fin ℓ.1 ↦
        (Function.update x (e ℓ) a ∘ prefixEmb e ℓ) i.castSucc) = p := by
      ext i
      simp only [Function.comp_apply, prefixEmb_apply, Fin.val_castSucc]
      have hne : e ⟨i.1, by omega⟩ ≠ e ℓ := fun h ↦ by
        have hv := congrArg Fin.val (e.injective h); dsimp only at hv; omega
      rw [Function.update_of_ne hne]
    have hlast : (Function.update x (e ℓ) a ∘ prefixEmb e ℓ) (Fin.last ℓ.1) = a := by
      simp only [Function.comp_apply, prefixEmb_apply]
      have hl : (⟨(Fin.last ℓ.1).1, by omega⟩ : Fin n) = ℓ := Fin.ext rfl
      rw [hl, Function.update_self]
    dsimp only
    rw [hpref, hlast]
  have hinit : Cslib.Quantum.ket x =
      ∑ a : ZMod d, (if a = x (e ℓ) then (1 : ℂ) else 0) •
        Cslib.Quantum.ket (Function.update x (e ℓ) a) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (x (e ℓ)))]
    have hrest : ∑ a ∈ Finset.univ.erase (x (e ℓ)),
        (if a = x (e ℓ) then (1 : ℂ) else 0) • Cslib.Quantum.ket (Function.update x (e ℓ) a) = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by simp [(Finset.mem_erase.mp ha).1]
    rw [hrest, add_zero]
    simp [Function.update_eq_self]
  rw [statePrepStageUnitary]
  conv_lhs => rw [hinit]
  simp only [Cslib.Quantum.unitaryEquiv_mul, hlin, hD]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  simp only [G, Cslib.Quantum.unitaryEquiv_mul, Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec,
    dotProduct, Cslib.Quantum.ket_apply]

/-- **Exact Level-`ℓ` Action**: `statePrepLevelUnitary e ψ ℓ` distributes the level-`ℓ` tree
amplitude `treeAmp e ψ ℓ p` on wire `e ℓ` into `∑ a, treeAmp e ψ (ℓ+1) (Fin.snoc p a) |a⟩`. -/
theorem statePrepLevelUnitary_step {d n : ℕ} [NeZero d] (e : Fin n ≃ Fin n)
    (ψ : QuditState d n) (ℓ : Fin n) :
    let zeroTail : (k : ℕ) → (k ≤ n) → (Fin k → ZMod d) → (Fin n → ZMod d) :=
      fun _ hk p ↦ combinePrefix hk e p 0
    Cslib.Quantum.unitaryEquiv (statePrepLevelUnitary e ψ ℓ)
        (∑ p : Fin ℓ.1 → ZMod d,
          (treeAmp e ψ ℓ.1 (le_of_lt ℓ.2) p : ℂ) •
            Cslib.Quantum.ket (zeroTail ℓ.1 (le_of_lt ℓ.2) p)) =
      ∑ p' : Fin (ℓ.1 + 1) → ZMod d,
        (treeAmp e ψ (ℓ.1 + 1) ℓ.2 p' : ℂ) • Cslib.Quantum.ket (zeroTail (ℓ.1 + 1) ℓ.2 p') := by
  intro zeroTail
  rw [map_sum]
  let B := Nat.clog 2 d
  have hsingle : ∀ p : Fin ℓ.1 → ZMod d,
      Cslib.Quantum.unitaryEquiv (statePrepLevelUnitary e ψ ℓ)
        ((treeAmp e ψ ℓ.1 (le_of_lt ℓ.2) p : ℂ) •
          Cslib.Quantum.ket (zeroTail ℓ.1 (le_of_lt ℓ.2) p)) =
      ∑ a : ZMod d,
        (treeAmp e ψ (ℓ.1 + 1) ℓ.2 (Fin.snoc p a) : ℂ) •
          Cslib.Quantum.ket (zeroTail (ℓ.1 + 1) ℓ.2 (Fin.snoc p a)) := by
    intro p
    let x0 := zeroTail ℓ.1 (le_of_lt ℓ.2) p
    let v : ZMod d → ℝ := fun a ↦ treeAmp e ψ (ℓ.1 + 1) ℓ.2 (Fin.snoc p a)
    let stageU : ℕ → Matrix.unitaryGroup (ZMod d) ℂ := fun w ↦
      stagePhaseGate d w * stageHadamardGate d w *
        diagUnitary (stageDiagAngle d w (splitAngle v w)) *
        stageHadamardGate d w * (stagePhaseGate d w)⁻¹
    have hx0_pref : ∀ (a : ZMod d) (i : Fin ℓ.1),
        Function.update x0 (e ℓ) a (e ⟨i.1, by omega⟩) = p i := fun a i ↦ by
      have hne : e ⟨i.1, by omega⟩ ≠ e ℓ := fun h ↦ by
        have hv := congrArg Fin.val (e.injective h); dsimp only at hv; omega
      simp [x0, zeroTail, combinePrefix, Function.update_of_ne hne, i.2]
    have hx0_el : x0 (e ℓ) = 0 := by
      simp [x0, zeroTail, combinePrefix]
    have hupd_eq : ∀ a : ZMod d,
        Function.update x0 (e ℓ) a = zeroTail (ℓ.1 + 1) ℓ.2 (Fin.snoc p a) := by
      intro a; ext w
      by_cases hw : w = e ℓ
      · subst hw
        rw [Function.update_self]
        simp only [zeroTail, combinePrefix, Equiv.symm_apply_apply, lt_add_iff_pos_right,
          zero_lt_one, ↓reduceDIte]
        have hlast : (⟨ℓ.1, by omega⟩ : Fin (ℓ.1 + 1)) = Fin.last ℓ.1 := rfl
        rw [hlast, Fin.snoc_last]
      · rw [Function.update_of_ne hw]
        have hne : (e.symm w).1 ≠ ℓ.1 := fun h ↦ hw (by
          rw [← e.apply_symm_apply w]; exact congrArg e (Fin.ext h))
        simp only [x0, zeroTail, combinePrefix]
        by_cases hlt : (e.symm w).1 < ℓ.1
        · have hlt' : (e.symm w).1 < ℓ.1 + 1 := by omega
          simp only [hlt, hlt', ↓reduceDIte]
          have hcast : (⟨(e.symm w).1, hlt'⟩ : Fin (ℓ.1 + 1)) =
              (⟨(e.symm w).1, hlt⟩ : Fin ℓ.1).castSucc := rfl
          rw [hcast, Fin.snoc_castSucc]
        · have hlt' : ¬ ((e.symm w).1 < ℓ.1 + 1) := by omega
          simp only [hlt, hlt', ↓reduceDIte, Pi.zero_apply]
    have hlift_fold : ∀ t : ℕ,
        Cslib.Quantum.unitaryEquiv
          ((List.range t).foldl (fun acc r ↦ statePrepStageUnitary e ψ ℓ (B - 1 - r) * acc) 1)
          (Cslib.Quantum.ket x0) =
        ∑ a : ZMod d,
          (Cslib.Quantum.unitaryEquiv
            ((List.range t).foldl (fun acc r ↦ stageU (B - 1 - r) * acc) 1)
            (Cslib.Quantum.ket (0 : ZMod d))).ofLp a •
            Cslib.Quantum.ket (Function.update x0 (e ℓ) a) := by
      intro t
      induction t with
      | zero =>
        simp only [List.range_zero, List.foldl_nil, Cslib.Quantum.unitaryEquiv_one,
          Cslib.Quantum.ket_apply]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod d))]
        have hrest : ∑ a ∈ Finset.univ.erase (0 : ZMod d),
            (if a = 0 then (1 : ℂ) else 0) • Cslib.Quantum.ket (Function.update x0 (e ℓ) a) = 0 :=
          Finset.sum_eq_zero fun a ha ↦ by simp [(Finset.mem_erase.mp ha).1]
        rw [hrest, add_zero]
        simp [← hx0_el, Function.update_eq_self]
      | succ t ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil,
          Cslib.Quantum.unitaryEquiv_mul, ih, map_sum]
        have hstep1 : (∑ a' : ZMod d,
              Cslib.Quantum.unitaryEquiv (statePrepStageUnitary e ψ ℓ (B - 1 - t))
                ((Cslib.Quantum.unitaryEquiv
                    ((List.range t).foldl (fun acc r ↦ stageU (B - 1 - r) * acc) 1)
                    (Cslib.Quantum.ket (0 : ZMod d))).ofLp a' •
                  Cslib.Quantum.ket (Function.update x0 (e ℓ) a'))) =
            ∑ a' : ZMod d, ∑ a : ZMod d,
              ((Cslib.Quantum.unitaryEquiv (stageU (B - 1 - t)) (Cslib.Quantum.ket a')).ofLp a *
                (Cslib.Quantum.unitaryEquiv
                  ((List.range t).foldl (fun acc r ↦ stageU (B - 1 - r) * acc) 1)
                  (Cslib.Quantum.ket (0 : ZMod d))).ofLp a') •
                Cslib.Quantum.ket (Function.update x0 (e ℓ) a) := by
          refine Finset.sum_congr rfl fun a' _ ↦ ?_
          rw [map_smul, statePrepStageUnitary_ket, Finset.smul_sum]
          have hp_eq : (fun i : Fin ℓ.1 ↦ Function.update x0 (e ℓ) a' (e ⟨i.1, by omega⟩)) = p :=
            funext (hx0_pref a')
          simp only [hp_eq, Function.update_self, Function.update_idem, smul_smul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [mul_comm]
        rw [hstep1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.sum_smul]
        congr 1
        simp only [Cslib.Quantum.unitaryEquiv_mul, Cslib.Quantum.unitaryEquiv_apply,
          Matrix.mulVec, dotProduct, Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [map_smul, statePrepLevelUnitary, hlift_fold B, Finset.smul_sum]
    have hnorm_eq : treeAmp e ψ ℓ.1 (le_of_lt ℓ.2) p = Real.sqrt (∑ a : ZMod d, (v a) ^ 2) := by
      have hsq := treeAmp_sq_split ℓ.2 e ψ p
      have hnn := treeAmp_nonneg e ψ ℓ.1 (le_of_lt ℓ.2) p
      rw [← Real.sqrt_sq hnn, hsq]
    have htp := stageGivens_tree_prod v (fun a ↦ treeAmp_nonneg _ _ _ _ _)
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [smul_smul, hupd_eq a]
    congr 1
    have ha := congrArg (fun w : EuclideanSpace ℂ (ZMod d) ↦ w.ofLp a) htp
    rw [map_smul] at ha
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte] at ha
    rw [hnorm_eq]
    exact ha
  simp_rw [hsingle, ← Fintype.sum_prod_type']
  let snocEquiv : ((Fin ℓ.1 → ZMod d) × ZMod d) ≃ (Fin (ℓ.1 + 1) → ZMod d) :=
    { toFun := fun q ↦ Fin.snoc q.1 q.2
      invFun := fun f ↦ (fun i ↦ f i.castSucc, f (Fin.last ℓ.1))
      left_inv := fun ⟨p, a⟩ ↦ Prod.ext (funext fun i ↦ by simp) (by simp)
      right_inv := fun f ↦ funext fun i ↦ Fin.lastCases (by simp)
        (fun j ↦ by simp) i }
  exact Equiv.sum_comp snocEquiv fun p' ↦
    (treeAmp e ψ (ℓ.1 + 1) ℓ.2 p' : ℂ) • Cslib.Quantum.ket (zeroTail (ℓ.1 + 1) ℓ.2 p')

/-- **Exact State Preparation Correctness**: `statePrepUnitary e ψ` maps `|0⟩` exactly to `ψ` for
every unit vector `ψ : QuditState d n` and every wire ordering `e : Fin n ≃ Fin n`. -/
theorem statePrepUnitary_ket_zero {d n : ℕ} [NeZero d] (e : Fin n ≃ Fin n)
    (ψ : QuditState d n) (hψ : ‖ψ‖ = 1) :
    Cslib.Quantum.unitaryEquiv (statePrepUnitary e ψ) (Cslib.Quantum.ket 0) = ψ := by
  let zeroTail : (k : ℕ) → (k ≤ n) → (Fin k → ZMod d) → (Fin n → ZMod d) :=
    fun _ hk p ↦ combinePrefix hk e p 0
  have hind : ∀ (k : ℕ) (hk : k ≤ n),
      Cslib.Quantum.unitaryEquiv
        (((List.finRange n).take k).foldl (fun acc ℓ ↦ statePrepLevelUnitary e ψ ℓ * acc) 1)
        (Cslib.Quantum.ket 0) =
      ∑ p : Fin k → ZMod d,
        (treeAmp e ψ k hk p : ℂ) • Cslib.Quantum.ket (zeroTail k hk p) := by
    intro k hk
    induction k with
    | zero =>
      simp only [List.take_zero, List.foldl_nil, Cslib.Quantum.unitaryEquiv_one]
      rw [Fintype.sum_unique]
      have h0 : ∀ p : Fin 0 → ZMod d, treeAmp e ψ 0 hk p = 1 :=
        fun p ↦ treeAmp_zero e ψ hψ p
      have hz : ∀ p : Fin 0 → ZMod d, zeroTail 0 hk p = 0 := fun p ↦ by
        ext w; simp [zeroTail, combinePrefix]
      rw [h0, hz, Complex.ofReal_one, one_smul]
    | succ k ih =>
      have hlen : k < (List.finRange n).length := by simp; omega
      have htake : (List.finRange n).take (k + 1) =
          (List.finRange n).take k ++ [⟨k, hk⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlen]
        simp [List.getElem_finRange]
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Cslib.Quantum.unitaryEquiv_mul, ih (by omega)]
      exact statePrepLevelUnitary_step e ψ ⟨k, hk⟩
  have hfull := hind n le_rfl
  rw [show (List.finRange n).take n = List.finRange n by rw [List.take_of_length_le]; simp] at hfull
  rw [statePrepUnitary, Cslib.Quantum.unitaryEquiv_mul, hfull, map_sum]
  have hrew : (∑ p : Fin n → ZMod d,
        Cslib.Quantum.unitaryEquiv (diagUnitary (fun x : Fin n → ZMod d ↦ (ψ.ofLp x).arg))
          ((treeAmp e ψ n le_rfl p : ℂ) • Cslib.Quantum.ket (zeroTail n le_rfl p))) =
      ∑ x : Fin n → ZMod d, ψ.ofLp x • Cslib.Quantum.ket x := by
    let eqv : (Fin n → ZMod d) ≃ (Fin n → ZMod d) :=
      { toFun := fun p ↦ p ∘ e.symm
        invFun := fun x ↦ x ∘ e
        left_inv := fun p ↦ funext fun i ↦ by simp
        right_inv := fun x ↦ funext fun w ↦ by simp }
    have hzt : ∀ p : Fin n → ZMod d, zeroTail n le_rfl p = p ∘ e.symm := fun p ↦ by
      ext w; simp [zeroTail, combinePrefix, (e.symm w).2]
    refine (Finset.sum_congr rfl fun p _ ↦ ?_).trans
      (Equiv.sum_comp eqv fun x ↦ ψ.ofLp x • Cslib.Quantum.ket x)
    rw [map_smul, unitaryEquiv_diagUnitary_ket, smul_smul, hzt p, treeAmp_full e ψ p]
    congr 1
    rw [show Complex.I * ((ψ.ofLp (p ∘ e.symm)).arg : ℂ) =
      ((ψ.ofLp (p ∘ e.symm)).arg : ℂ) * Complex.I by ring]
    exact Complex.norm_mul_exp_arg_mul_I (ψ.ofLp (p ∘ e.symm))
  rw [hrew]
  ext y
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

/-! ### 4. Verification of the 2-Qutrit Amplitude-Tree Example (Section 4.1, Fig. 10) -/

/-- The 2-qutrit state `|ψ⟩ = (0.7, 0.1, 0.1, 0.3, 0.6, 0.1, 0.1, 0.1, 0.1)ᵀ` from Section 4.1
(`main.tex:484-566`, Fig. 10). -/
noncomputable def twoQutritExampleState : QuditState 3 2 :=
  WithLp.toLp 2 fun x : Fin 2 → ZMod 3 ↦
    match (x 0).val, (x 1).val with
    | 0, 0 => (7 / 10 : ℂ)
    | 1, 0 => (3 / 10 : ℂ)
    | 1, 1 => (6 / 10 : ℂ)
    | _, _ => (1 / 10 : ℂ)

theorem twoQutritExampleState_apply (a b : ZMod 3) :
    twoQutritExampleState.ofLp ![a, b] =
      match a.val, b.val with
      | 0, 0 => (7 / 10 : ℂ)
      | 1, 0 => (3 / 10 : ℂ)
      | 1, 1 => (6 / 10 : ℂ)
      | _, _ => (1 / 10 : ℂ) := by
  rw [twoQutritExampleState]; rfl

/-- **Section 4.1 2-Qutrit Example (`main.tex:484-566`, Fig. 10)**: verifies unit norm, exact
level-1 tree amplitudes `(√0.51, √0.46, √0.03)`, exact level-2 splitting angles
`θ₃ = arccos(√0.5 / √0.51)`, `θ₄ = arccos(√0.45 / √0.46)`, `θ₅ = arccos(√0.02 / √0.03)`,
`θ₆ = arccos(0.7 / √0.5)`, `θ₇ = arccos(0.3 / √0.45)`, `θ₈ = arccos(0.1 / √0.02)`, and that
`statePrepUnitary (Equiv.refl _) twoQutritExampleState` maps `|0⟩` to `twoQutritExampleState`. -/
theorem example_twoQutrit_tree :
    ‖twoQutritExampleState‖ = 1 ∧
    treeAmp (Equiv.refl (Fin 2)) twoQutritExampleState 1 (by omega) ![0] = Real.sqrt (51 / 100) ∧
    treeAmp (Equiv.refl (Fin 2)) twoQutritExampleState 1 (by omega) ![1] = Real.sqrt (46 / 100) ∧
    treeAmp (Equiv.refl (Fin 2)) twoQutritExampleState 1 (by omega) ![2] = Real.sqrt (3 / 100) ∧
    splitAngle (fun a : ZMod 3 ↦
        treeAmp (Equiv.refl (Fin 2)) twoQutritExampleState 2 le_rfl (Fin.snoc ![0] a)) 1 0 =
      Real.arccos (Real.sqrt (1 / 2) / Real.sqrt (51 / 100)) ∧
    splitAngle (fun a : ZMod 3 ↦
        treeAmp (Equiv.refl (Fin 2)) twoQutritExampleState 2 le_rfl (Fin.snoc ![1] a)) 1 0 =
      Real.arccos (Real.sqrt (45 / 100) / Real.sqrt (46 / 100)) ∧
    splitAngle (fun a : ZMod 3 ↦
        treeAmp (Equiv.refl (Fin 2)) twoQutritExampleState 2 le_rfl (Fin.snoc ![2] a)) 1 0 =
      Real.arccos (Real.sqrt (2 / 100) / Real.sqrt (3 / 100)) ∧
    splitAngle (fun a : ZMod 3 ↦
        treeAmp (Equiv.refl (Fin 2)) twoQutritExampleState 2 le_rfl (Fin.snoc ![0] a)) 0 0 =
      Real.arccos ((7 / 10 : ℝ) / Real.sqrt (1 / 2)) ∧
    splitAngle (fun a : ZMod 3 ↦
        treeAmp (Equiv.refl (Fin 2)) twoQutritExampleState 2 le_rfl (Fin.snoc ![1] a)) 0 0 =
      Real.arccos ((3 / 10 : ℝ) / Real.sqrt (45 / 100)) ∧
    splitAngle (fun a : ZMod 3 ↦
        treeAmp (Equiv.refl (Fin 2)) twoQutritExampleState 2 le_rfl (Fin.snoc ![2] a)) 0 0 =
      Real.arccos ((1 / 10 : ℝ) / Real.sqrt (2 / 100)) ∧
    Cslib.Quantum.unitaryEquiv
        (statePrepUnitary (Equiv.refl (Fin 2)) twoQutritExampleState)
        (Cslib.Quantum.ket 0) = twoQutritExampleState := by
  have hv0 : (0 : ZMod 3).val = 0 := rfl
  have hv1 : (1 : ZMod 3).val = 1 := rfl
  have hv2 : (2 : ZMod 3).val = 2 := rfl
  have hsum3 : ∀ f : ZMod 3 → ℝ, ∑ a : ZMod 3, f a = f 0 + f 1 + f 2 := fun f ↦
    Fin.sum_univ_three f
  have hleaf : ∀ a b : ZMod 3,
      ‖twoQutritExampleState.ofLp ![a, b]‖ =
        match a.val, b.val with
        | 0, 0 => (7 / 10 : ℝ)
        | 1, 0 => (3 / 10 : ℝ)
        | 1, 1 => (6 / 10 : ℝ)
        | _, _ => (1 / 10 : ℝ) := by
    intro a b
    rw [twoQutritExampleState_apply]
    generalize a.val = av
    generalize b.val = bv
    rcases av with _ | _ | _ <;> rcases bv with _ | _ | _ <;> norm_num
  have hnorm_sq : ∑ x : Fin 2 → ZMod 3, ‖twoQutritExampleState.ofLp x‖ ^ 2 = 1 := by
    let eqv : (ZMod 3 × ZMod 3) ≃ (Fin 2 → ZMod 3) :=
      { toFun := fun p ↦ ![p.1, p.2]
        invFun := fun x ↦ (x 0, x 1)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun x ↦ funext fun i ↦ by fin_cases i <;> rfl }
    rw [← Equiv.sum_comp eqv fun x ↦ ‖twoQutritExampleState.ofLp x‖ ^ 2, Fintype.sum_prod_type]
    simp only [eqv, Equiv.coe_fn_mk, hleaf, hsum3, hv0, hv1, hv2]
    norm_num
  have hnorm : ‖twoQutritExampleState‖ = 1 := by
    have hsq : ‖twoQutritExampleState‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact hnorm_sq
    nlinarith [norm_nonneg twoQutritExampleState]
  have hcomb1 : ∀ (a b : ZMod 3),
      combinePrefix (by omega : 1 ≤ 2) (Equiv.refl (Fin 2)) ![a] ![b] = ![a, b] := by
    intro a b; ext i; fin_cases i <;> simp [combinePrefix]
  have hamp1 : ∀ a : ZMod 3,
      treeAmp (Equiv.refl (Fin 2)) twoQutritExampleState 1 (by omega) ![a] =
        Real.sqrt (∑ b : ZMod 3, ‖twoQutritExampleState.ofLp ![a, b]‖ ^ 2) := by
    intro a
    rw [treeAmp]
    apply congrArg Real.sqrt
    let e1 : ZMod 3 ≃ (Fin (2 - 1) → ZMod 3) :=
      { toFun := fun b ↦ ![b]
        invFun := fun y ↦ y 0
        left_inv := fun _ ↦ rfl
        right_inv := fun y ↦ funext fun i ↦ by fin_cases i; rfl }
    rw [← Equiv.sum_comp e1]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    change ‖twoQutritExampleState.ofLp
      (combinePrefix (by omega : 1 ≤ 2) (Equiv.refl (Fin 2)) ![a] ![b])‖ ^ 2 = _
    rw [hcomb1]
  have ha0 : treeAmp (Equiv.refl (Fin 2)) twoQutritExampleState 1 (by omega) ![0] =
      Real.sqrt (51 / 100) := by
    rw [hamp1, hsum3]; simp only [hleaf, hv0, hv1, hv2]; congr 1; norm_num
  have ha1 : treeAmp (Equiv.refl (Fin 2)) twoQutritExampleState 1 (by omega) ![1] =
      Real.sqrt (46 / 100) := by
    rw [hamp1, hsum3]; simp only [hleaf, hv0, hv1, hv2]; congr 1; norm_num
  have ha2 : treeAmp (Equiv.refl (Fin 2)) twoQutritExampleState 1 (by omega) ![2] =
      Real.sqrt (3 / 100) := by
    rw [hamp1, hsum3]; simp only [hleaf, hv0, hv1, hv2]; congr 1; norm_num
  have hamp2 : ∀ a b : ZMod 3,
      treeAmp (Equiv.refl (Fin 2)) twoQutritExampleState 2 le_rfl (Fin.snoc ![a] b) =
        ‖twoQutritExampleState.ofLp ![a, b]‖ := by
    intro a b
    rw [treeAmp_full]
    have hsn : (Fin.snoc ![a] b ∘ (Equiv.refl (Fin 2)).symm) = ![a, b] := by
      ext i; fin_cases i <;> simp
    rw [hsn]
  have hblk : ∀ (a : ZMod 3) (w : ℕ),
      blkNorm (fun b : ZMod 3 ↦
        treeAmp (Equiv.refl (Fin 2)) twoQutritExampleState 2 le_rfl (Fin.snoc ![a] b)) w 0 =
      Real.sqrt (∑ b : ZMod 3,
        if b.val < 2 ^ w then ‖twoQutritExampleState.ofLp ![a, b]‖ ^ 2 else 0) := by
    intro a w
    rw [← Real.sqrt_sq (blkNorm_nonneg _ _ _), blkNorm_sq]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ by
      simp only [Nat.zero_le, true_and, zero_add, hamp2]
  have hsq49 : Real.sqrt 49 = 7 := by
    rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq100 : Real.sqrt 100 = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hnorm, ha0, ha1, ha2, ?_, ?_, ?_, ?_, ?_, ?_,
    statePrepUnitary_ket_zero (Equiv.refl (Fin 2)) twoQutritExampleState hnorm⟩
  · rw [splitAngle_of_ne_zero _ 1 0 (by
      rw [hblk, hsum3]; simp only [hleaf, hv0, hv1, hv2]; norm_num)]
    simp only [hblk, hsum3, hleaf, hv0, hv1, hv2]; norm_num
  · rw [splitAngle_of_ne_zero _ 1 0 (by
      rw [hblk, hsum3]; simp only [hleaf, hv0, hv1, hv2]; norm_num)]
    simp only [hblk, hsum3, hleaf, hv0, hv1, hv2]; norm_num
  · rw [splitAngle_of_ne_zero _ 1 0 (by
      rw [hblk, hsum3]; simp only [hleaf, hv0, hv1, hv2]; norm_num)]
    simp only [hblk, hsum3, hleaf, hv0, hv1, hv2]; norm_num
  · rw [splitAngle_of_ne_zero _ 0 0 (by
      rw [hblk, hsum3]; simp only [hleaf, hv0, hv1, hv2]; norm_num)]
    simp only [hblk, hsum3, hleaf, hv0, hv1, hv2]; norm_num [hsq49, hsq100]
  · rw [splitAngle_of_ne_zero _ 0 0 (by
      rw [hblk, hsum3]; simp only [hleaf, hv0, hv1, hv2]; norm_num)]
    simp only [hblk, hsum3, hleaf, hv0, hv1, hv2]; norm_num [hsq9, hsq100]
  · rw [splitAngle_of_ne_zero _ 0 0 (by
      rw [hblk, hsum3]; simp only [hleaf, hv0, hv1, hv2]; norm_num)]
    simp only [hblk, hsum3, hleaf, hv0, hv1, hv2]; norm_num [hsq100]

/-- Witness for the missing square root in `θ₁` in the Section 4.1 2-qutrit example
(`main.tex:562`): using the unrooted ratio `0.54` instead of `√0.54` gives a strictly different
angle whose squared cosine is `0.54^2 = 0.2916 ≠ 0.54`. -/
theorem twoQutrit_theta1_ne_unrooted :
    Real.arccos (54 / 100 : ℝ) ≠ Real.arccos (Real.sqrt (54 / 100)) ∧
    (Real.cos (Real.arccos (54 / 100 : ℝ))) ^ 2 ≠ (54 / 100 : ℝ) ∧
    (Real.cos (Real.arccos (Real.sqrt (54 / 100)))) ^ 2 = (54 / 100 : ℝ) := by
  have hcos1 : Real.cos (Real.arccos (54 / 100 : ℝ)) = 54 / 100 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  have hsq_le : Real.sqrt (54 / 100) ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hcos2 : Real.cos (Real.arccos (Real.sqrt (54 / 100))) = Real.sqrt (54 / 100) :=
    Real.cos_arccos (by linarith [Real.sqrt_nonneg (54 / 100)]) hsq_le
  have hsq2 : (Real.cos (Real.arccos (Real.sqrt (54 / 100)))) ^ 2 = 54 / 100 := by
    rw [hcos2, Real.sq_sqrt (by norm_num)]
  have hne2 : (Real.cos (Real.arccos (54 / 100 : ℝ))) ^ 2 ≠ 54 / 100 := by
    rw [hcos1]; norm_num
  refine ⟨fun h ↦ hne2 (by rw [h, hsq2]), hne2, hsq2⟩

/-- Witness for the missing square root in `θ₂` in the Section 4.1 2-qutrit example
(`main.tex:562`): using the unrooted ratio `0.51 / 0.54` instead of `√(0.51 / 0.54)` gives a
strictly different angle whose squared cosine is `(51 / 54)^2 ≠ 51 / 54`. -/
theorem twoQutrit_theta2_ne_unrooted :
    Real.arccos (51 / 54 : ℝ) ≠ Real.arccos (Real.sqrt (51 / 54)) ∧
    (Real.cos (Real.arccos (51 / 54 : ℝ))) ^ 2 ≠ (51 / 54 : ℝ) ∧
    (Real.cos (Real.arccos (Real.sqrt (51 / 54)))) ^ 2 = (51 / 54 : ℝ) := by
  have hcos1 : Real.cos (Real.arccos (51 / 54 : ℝ)) = 51 / 54 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  have hsq_le : Real.sqrt (51 / 54) ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hcos2 : Real.cos (Real.arccos (Real.sqrt (51 / 54))) = Real.sqrt (51 / 54) :=
    Real.cos_arccos (by linarith [Real.sqrt_nonneg (51 / 54)]) hsq_le
  have hsq2 : (Real.cos (Real.arccos (Real.sqrt (51 / 54)))) ^ 2 = 51 / 54 := by
    rw [hcos2, Real.sq_sqrt (by norm_num)]
  have hne2 : (Real.cos (Real.arccos (51 / 54 : ℝ))) ^ 2 ≠ 51 / 54 := by
    rw [hcos1]; norm_num
  refine ⟨fun h ↦ hne2 (by rw [h, hsq2]), hne2, hsq2⟩

/-! ### 5. Depth and Size Aggregation & Corollary 1 (Uniform, Fixed-`d`, and Connectivity) -/

private theorem sum_nat_div_le_div_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) (c : ℕ) :
    ∑ i ∈ s, f i / c ≤ (∑ i ∈ s, f i) / c := by
  by_cases hc : c = 0
  · subst hc; simp
  · refine (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hc)).mpr ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ Nat.div_mul_le_self (f i) c

private theorem sum_pow_le_two_mul {d t : ℕ} (hd : 2 ≤ d) (ht : 1 ≤ t) :
    ∑ ℓ ∈ Finset.range t, d ^ ℓ ≤ 2 * d ^ (t - 1) := by
  have hd_pos : 0 < d := by omega
  have hmul : (d - 1) * ∑ ℓ ∈ Finset.range t, d ^ ℓ = d ^ t - 1 := by
    clear ht
    induction t with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have h1 : (d - 1) * d ^ k = d ^ (k + 1) - d ^ k := by
        rw [Nat.sub_mul, one_mul, ← pow_succ']
      rw [h1]
      have hle1 : 1 ≤ d ^ k := Nat.one_le_pow k d hd_pos
      have hle2 : d ^ k ≤ d ^ (k + 1) := Nat.pow_le_pow_right hd_pos (by omega)
      omega
  have hpow : d ^ t = d * d ^ (t - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel ht, pow_succ']
  have hle2 : d ^ t ≤ (d - 1) * (2 * d ^ (t - 1)) := by
    rw [hpow]
    have : d ≤ (d - 1) * 2 := by omega
    calc d * d ^ (t - 1) ≤ ((d - 1) * 2) * d ^ (t - 1) := Nat.mul_le_mul_right _ this
      _ = (d - 1) * (2 * d ^ (t - 1)) := by ring
  exact Nat.le_of_mul_le_mul_left (by omega) (by omega : 0 < d - 1)

private theorem depth_flatMap {d N : ℕ} [NeZero d] {α : Type*}
    (L : List α) (f : α → QuditCircuit d N) :
    QuditCircuit.depth (L.flatMap f) = (L.map fun a ↦ QuditCircuit.depth (f a)).sum := by
  induction L with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, QuditCircuit.depth_append, ih, List.map_cons, List.sum_cons]

private theorem size_flatMap {d N : ℕ} [NeZero d] {α : Type*}
    (L : List α) (f : α → QuditCircuit d N) :
    QuditCircuit.size (L.flatMap f) = (L.map fun a ↦ QuditCircuit.size (f a)).sum := by
  induction L with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, QuditCircuit.size_append, ih, List.map_cons, List.sum_cons]

private theorem sumCount_flatMap {d N : ℕ} [NeZero d] {α : Type*}
    (L : List α) (f : α → QuditCircuit d N) :
    QuditCircuit.sumCount (L.flatMap f) = (L.map fun a ↦ QuditCircuit.sumCount (f a)).sum := by
  induction L with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, QuditCircuit.sumCount_append, ih, List.map_cons, List.sum_cons]

private theorem sum_pow_div_add_le {d n m : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    ∑ ℓ ∈ Finset.range n, d ^ ℓ / (ℓ + 1 + m) ≤ 16 * (d ^ (n - 1) / (n + m)) + 16 := by
  have hmul_div : ∀ (k a c : ℕ), 0 < c → (k * a) / c ≤ k * (a / c) + k := by
    intro k a c hc
    have hdm := Nat.div_add_mod a c
    have hmod := Nat.mod_lt a hc
    have hlt : k * a < c * (k * (a / c) + k) + c := by
      have : k * a = c * (k * (a / c)) + k * (a % c) := by
        calc k * a = k * (c * (a / c) + a % c) := by rw [hdm]
          _ = c * (k * (a / c)) + k * (a % c) := by ring
      have hkm : k * (a % c) ≤ k * c := Nat.mul_le_mul_left k (le_of_lt hmod)
      rw [this, mul_add]; nlinarith
    have hle : k * a / c * c ≤ k * a := Nat.div_mul_le_self _ _
    nlinarith
  have hscale_div : ∀ (k a b c : ℕ), 0 < c → c ≤ k * b → a / b ≤ (k * a) / c := by
    intro k a b c hc hcb
    refine (Nat.le_div_iff_mul_le hc).mpr ?_
    calc a / b * c ≤ a / b * (k * b) := Nat.mul_le_mul_left _ hcb
      _ = k * (a / b * b) := by ring
      _ ≤ k * a := Nat.mul_le_mul_left k (Nat.div_mul_le_self a b)
  by_cases hnm : n ≤ m
  · have h1 : ∑ ℓ ∈ Finset.range n, d ^ ℓ / (ℓ + 1 + m) ≤
        ∑ ℓ ∈ Finset.range n, (2 * d ^ ℓ) / (n + m) :=
      Finset.sum_le_sum fun ℓ _ ↦ hscale_div 2 (d ^ ℓ) (ℓ + 1 + m) (n + m) (by omega) (by omega)
    have h2 : ∑ ℓ ∈ Finset.range n, (2 * d ^ ℓ) / (n + m) ≤
        (∑ ℓ ∈ Finset.range n, 2 * d ^ ℓ) / (n + m) :=
      sum_nat_div_le_div_sum _ _ _
    have h3 : (∑ ℓ ∈ Finset.range n, 2 * d ^ ℓ) / (n + m) ≤ (4 * d ^ (n - 1)) / (n + m) := by
      refine Nat.div_le_div_right ?_
      rw [← Finset.mul_sum]
      have hg := sum_pow_le_two_mul hd hn
      omega
    have h4 := hmul_div 4 (d ^ (n - 1)) (n + m) (by omega)
    omega
  · let Slo := (Finset.range n).filter fun ℓ ↦ ℓ < n / 2
    let Shi := (Finset.range n).filter fun ℓ ↦ ¬ (ℓ < n / 2)
    have hsplit : ∑ ℓ ∈ Finset.range n, d ^ ℓ / (ℓ + 1 + m) =
        (∑ ℓ ∈ Slo, d ^ ℓ / (ℓ + 1 + m)) + ∑ ℓ ∈ Shi, d ^ ℓ / (ℓ + 1 + m) :=
      (Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun ℓ ↦ ℓ < n / 2) _).symm
    rw [hsplit]
    have hhi : ∑ ℓ ∈ Shi, d ^ ℓ / (ℓ + 1 + m) ≤ 8 * (d ^ (n - 1) / (n + m)) + 8 := by
      have h1 : ∑ ℓ ∈ Shi, d ^ ℓ / (ℓ + 1 + m) ≤ ∑ ℓ ∈ Shi, (4 * d ^ ℓ) / (n + m) := by
        refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
        have hge : n / 2 ≤ ℓ := by have := (Finset.mem_filter.mp hℓ).2; omega
        exact hscale_div 4 (d ^ ℓ) (ℓ + 1 + m) (n + m) (by omega) (by omega)
      have h2 := sum_nat_div_le_div_sum Shi (fun ℓ ↦ 4 * d ^ ℓ) (n + m)
      have h3 : (∑ ℓ ∈ Shi, 4 * d ^ ℓ) / (n + m) ≤ (8 * d ^ (n - 1)) / (n + m) := by
        refine Nat.div_le_div_right ?_
        calc ∑ ℓ ∈ Shi, 4 * d ^ ℓ
            ≤ ∑ ℓ ∈ Finset.range n, 4 * d ^ ℓ :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ = 4 * ∑ ℓ ∈ Finset.range n, d ^ ℓ := by rw [← Finset.mul_sum]
          _ ≤ 4 * (2 * d ^ (n - 1)) := Nat.mul_le_mul_left 4 (sum_pow_le_two_mul hd hn)
          _ = 8 * d ^ (n - 1) := by ring
      have h4 := hmul_div 8 (d ^ (n - 1)) (n + m) (by omega)
      omega
    have hlo : ∑ ℓ ∈ Slo, d ^ ℓ / (ℓ + 1 + m) ≤ 8 * (d ^ (n - 1) / (n + m)) + 8 := by
      by_cases hhalf : n / 2 = 0
      · have hemp : Slo = ∅ := by
          ext ℓ; simp [Slo, hhalf]
        rw [hemp, Finset.sum_empty]; omega
      · have hSlo_eq : Slo = Finset.range (n / 2) := by
          ext ℓ; simp only [Slo, Finset.mem_filter, Finset.mem_range]; omega
        rw [hSlo_eq]
        have h1 : ∑ ℓ ∈ Finset.range (n / 2), d ^ ℓ / (ℓ + 1 + m) ≤
            ∑ ℓ ∈ Finset.range (n / 2), d ^ ℓ :=
          Finset.sum_le_sum fun ℓ _ ↦ Nat.div_le_self _ _
        have h2 : ∑ ℓ ∈ Finset.range (n / 2), d ^ ℓ ≤ 2 * d ^ (n / 2 - 1) :=
          sum_pow_le_two_mul hd (by omega)
        let k := n - n / 2
        have hk_ge : n ≤ 2 * k := by dsimp [k]; omega
        have hk_pow : k ≤ d ^ k :=
          le_trans (le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left hd k)
        have hnm_le : n + m ≤ 4 * d ^ k := by omega
        have hmul : (2 * d ^ (n / 2 - 1)) * (n + m) ≤ 8 * d ^ (n - 1) := by
          calc (2 * d ^ (n / 2 - 1)) * (n + m)
              ≤ (2 * d ^ (n / 2 - 1)) * (4 * d ^ k) := Nat.mul_le_mul_left _ hnm_le
            _ = 8 * (d ^ (n / 2 - 1) * d ^ k) := by ring
            _ = 8 * d ^ (n - 1) := by rw [← pow_add]; congr 2; dsimp [k]; omega
        have h3 : 2 * d ^ (n / 2 - 1) ≤ (8 * d ^ (n - 1)) / (n + m) :=
          (Nat.le_div_iff_mul_le (by omega)).mpr hmul
        have h4 := hmul_div 8 (d ^ (n - 1)) (n + m) (by omega)
        omega
    omega

/-- **Clean-Ancilla State-Preparation Unitary Synthesis (Section 4.1, Corollary 1 / Lemma 5)**:
For prime `d`, `1 ≤ n`, `m : ℕ`, any unit vector `ψ : QuditState d n`, and any wire ordering
`e : Fin n ≃ Fin n`, there exists a circuit `C` of `SUM_d` and single-qudit gates on `n + m`
wires that cleanly implements `statePrepUnitary e ψ` on data wires (hence maps `|0⟩ ↦ |ψ⟩` with
clean ancillas) in:
* depth `≤ 1260000 * B * (d^(n - 1) / (n + m)) + 1340000 * n^2 * B^2`, and
* size `≤ 3400 * B * d^(n - 1)`,
where `B = max 1 (Nat.clog 2 d)`. -/
theorem corollary1_statePrep_unitary {d n m : ℕ} [Fact (Nat.Prime d)]
    (hn : 1 ≤ n) (e : Fin n ≃ Fin n) (ψ : QuditState d n) :
    ∃ C : QuditCircuit d (n + m),
      ImplementsUnitaryOnData C (statePrepUnitary e ψ) ∧
      QuditCircuit.depth C ≤
        1260000 * max 1 (Nat.clog 2 d) * (d ^ (n - 1) / (n + m)) +
        1340000 * n ^ 2 * (max 1 (Nat.clog 2 d)) ^ 2 ∧
      QuditCircuit.size C ≤ 3400 * max 1 (Nat.clog 2 d) * d ^ (n - 1) := by
  have hd : 2 ≤ d := (Fact.out : Nat.Prime d).two_le
  have hd_pos : 0 < d := by omega
  let B := Nat.clog 2 d
  have hB1 : 1 ≤ B := by
    by_contra h0
    have hz : B = 0 := by omega
    have hle := Nat.le_pow_clog (by omega : 1 < 2) d
    change d ≤ 2 ^ B at hle
    rw [hz, pow_zero] at hle; omega
  have hBmax : max 1 (Nat.clog 2 d) = B := max_eq_right hB1
  -- Synthesize each splitting stage `(ℓ, b)`.
  have hstage : ∀ (ℓ : Fin n) (b : ℕ),
      ∃ C : QuditCircuit d (n + m),
        ImplementsUnitaryOnData C (statePrepStageUnitary e ψ ℓ b) ∧
        QuditCircuit.depth C ≤ 74000 * (d ^ ℓ.1 / (ℓ.1 + 1 + m) + (ℓ.1 + 1) * B) + 4 ∧
        QuditCircuit.size C ≤ 1130 * d ^ ℓ.1 + 4 := by
    intro ℓ b
    have hdiag : IsDiagonalMatrix
        (statePrepStageDiag e ψ ℓ b : Matrix (Fin (ℓ.1 + 1) → ZMod d) _ ℂ) :=
      isDiagonalMatrix_diagUnitary _
    rcases lowDepth_diagUnitary_synthesis (m := m) (by omega : 1 ≤ ℓ.1 + 1)
        (statePrepStageDiag e ψ ℓ b) hdiag with ⟨Cd, hCd_impl, hCd_D, hCd_Z⟩
    let Clift := liftCircuit (embedDataWithAncilla (prefixEmb e ℓ)) Cd
    let gSinv := QuditCircuit.ofGate
      (QuditGate.single (⟨(e ℓ).1, by omega⟩ : Fin (n + m)) (stagePhaseGate d b)⁻¹)
    let gH := QuditCircuit.ofGate
      (QuditGate.single (⟨(e ℓ).1, by omega⟩ : Fin (n + m)) (stageHadamardGate d b))
    let gS := QuditCircuit.ofGate
      (QuditGate.single (⟨(e ℓ).1, by omega⟩ : Fin (n + m)) (stagePhaseGate d b))
    let C := gSinv ++ gH ++ Clift ++ gH ++ gS
    refine ⟨C, ?_, ?_, ?_⟩
    · have h1 := implementsUnitaryOnData_single (m := m) (e ℓ) (stagePhaseGate d b)⁻¹
      have h2 := implementsUnitaryOnData_single (m := m) (e ℓ) (stageHadamardGate d b)
      have h3 := implementsUnitaryOnData_liftCircuit (prefixEmb e ℓ) Cd _ hCd_impl
      have h4 := implementsUnitaryOnData_single (m := m) (e ℓ) (stagePhaseGate d b)
      have hall := implementsUnitaryOnData_append
        (implementsUnitaryOnData_append
          (implementsUnitaryOnData_append (implementsUnitaryOnData_append h1 h2) h3) h2) h4
      simpa only [statePrepStageUnitary, mul_assoc] using hall
    · simp only [C, gSinv, gH, gS, Clift, QuditCircuit.depth_append, QuditCircuit.depth_ofGate,
        depth_liftCircuit]
      simp only [Nat.add_sub_cancel, hBmax] at hCd_D
      omega
    · simp only [C, gSinv, gH, gS, Clift, QuditCircuit.size_append, QuditCircuit.size_ofGate,
        size_liftCircuit]
      simp only [Nat.add_sub_cancel] at hCd_Z
      omega
  choose Cst hCst_impl hCst_D hCst_Z using hstage
  let Clev : Fin n → QuditCircuit d (n + m) := fun ℓ ↦
    (List.range B).flatMap fun t ↦ Cst ℓ (B - 1 - t)
  have hClev_impl : ∀ ℓ : Fin n,
      ImplementsUnitaryOnData (Clev ℓ) (statePrepLevelUnitary e ψ ℓ) := by
    intro ℓ
    have hind : ∀ t : ℕ,
        ImplementsUnitaryOnData ((List.range t).flatMap fun r ↦ Cst ℓ (B - 1 - r))
          ((List.range t).foldl (fun acc r ↦ statePrepStageUnitary e ψ ℓ (B - 1 - r) * acc) 1) := by
      intro t; induction t with
      | zero => exact implementsUnitaryOnData_nil
      | succ t ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact implementsUnitaryOnData_append ih (hCst_impl ℓ (B - 1 - t))
    exact hind B
  have hClev_D : ∀ ℓ : Fin n, QuditCircuit.depth (Clev ℓ) ≤
      B * (74000 * (d ^ ℓ.1 / (ℓ.1 + 1 + m) + (ℓ.1 + 1) * B) + 4) := by
    intro ℓ
    dsimp only [Clev]; rw [depth_flatMap]
    have hle : ((List.range B).map fun t ↦ QuditCircuit.depth (Cst ℓ (B - 1 - t))).sum ≤
        ((List.range B).map fun _ ↦
          74000 * (d ^ ℓ.1 / (ℓ.1 + 1 + m) + (ℓ.1 + 1) * B) + 4).sum := by
      have : ∀ L : List ℕ, (L.map fun t ↦ QuditCircuit.depth (Cst ℓ (B - 1 - t))).sum ≤
          (L.map fun _ ↦ 74000 * (d ^ ℓ.1 / (ℓ.1 + 1 + m) + (ℓ.1 + 1) * B) + 4).sum := by
        intro L; induction L with
        | nil => simp
        | cons a l ih =>
          simp only [List.map_cons, List.sum_cons]; have := hCst_D ℓ (B - 1 - a); omega
      exact this _
    simpa [List.map_const', List.sum_replicate, smul_eq_mul] using hle
  have hClev_Z : ∀ ℓ : Fin n, QuditCircuit.size (Clev ℓ) ≤ B * (1130 * d ^ ℓ.1 + 4) := by
    intro ℓ
    dsimp only [Clev]; rw [size_flatMap]
    have hle : ((List.range B).map fun t ↦ QuditCircuit.size (Cst ℓ (B - 1 - t))).sum ≤
        ((List.range B).map fun _ ↦ 1130 * d ^ ℓ.1 + 4).sum := by
      have : ∀ L : List ℕ, (L.map fun t ↦ QuditCircuit.size (Cst ℓ (B - 1 - t))).sum ≤
          (L.map fun _ ↦ 1130 * d ^ ℓ.1 + 4).sum := by
        intro L; induction L with
        | nil => simp
        | cons a l ih =>
          simp only [List.map_cons, List.sum_cons]; have := hCst_Z ℓ (B - 1 - a); omega
      exact this _
    simpa [List.map_const', List.sum_replicate, smul_eq_mul] using hle
  let Dph := diagUnitary (fun x : Fin n → ZMod d ↦ (ψ.ofLp x).arg)
  rcases lowDepth_diagUnitary_synthesis (m := m) hn Dph (isDiagonalMatrix_diagUnitary _) with
    ⟨Cph, hCph_impl, hCph_D, hCph_Z⟩
  let Cmain : QuditCircuit d (n + m) := (List.finRange n).flatMap Clev
  let Cfull : QuditCircuit d (n + m) := Cmain ++ Cph
  refine ⟨Cfull, ?_, ?_, ?_⟩
  · have hmain_impl : ImplementsUnitaryOnData Cmain
        ((List.finRange n).foldl (fun acc ℓ ↦ statePrepLevelUnitary e ψ ℓ * acc) 1) := by
      have hind : ∀ L : List (Fin n),
          ImplementsUnitaryOnData (L.flatMap Clev)
            (L.foldl (fun acc ℓ ↦ statePrepLevelUnitary e ψ ℓ * acc) 1) := by
        intro L; induction L using List.reverseRecOn with
        | nil => exact implementsUnitaryOnData_nil
        | append_singleton l a ih =>
          rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.foldl_append, List.foldl_cons, List.foldl_nil]
          exact implementsUnitaryOnData_append ih (hClev_impl a)
      exact hind (List.finRange n)
    exact implementsUnitaryOnData_append hmain_impl hCph_impl
  · rw [hBmax] at hCph_D ⊢
    dsimp only [Cfull, Cmain]
    rw [QuditCircuit.depth_append, depth_flatMap]
    have hto : (List.finRange n).toFinset = Finset.univ := by ext ℓ; simp
    rw [← List.sum_toFinset _ (List.nodup_finRange n), hto]
    have hsum_lev : ∑ ℓ : Fin n, QuditCircuit.depth (Clev ℓ) ≤
        B * (74000 * (∑ ℓ ∈ Finset.range n, d ^ ℓ / (ℓ + 1 + m)) +
          74000 * (n ^ 2 * B) + 4 * n) := by
      calc ∑ ℓ : Fin n, QuditCircuit.depth (Clev ℓ)
          ≤ ∑ ℓ : Fin n, B * (74000 * (d ^ ℓ.1 / (ℓ.1 + 1 + m) + (ℓ.1 + 1) * B) + 4) :=
            Finset.sum_le_sum fun ℓ _ ↦ hClev_D ℓ
        _ = B * ∑ ℓ : Fin n, (74000 * (d ^ ℓ.1 / (ℓ.1 + 1 + m) + (ℓ.1 + 1) * B) + 4) := by
            rw [Finset.mul_sum]
        _ ≤ B * (74000 * (∑ ℓ ∈ Finset.range n, d ^ ℓ / (ℓ + 1 + m)) +
              74000 * (n ^ 2 * B) + 4 * n) := by
            refine Nat.mul_le_mul_left B ?_
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            rw [Fin.sum_univ_eq_sum_range (fun ℓ ↦ d ^ ℓ / (ℓ + 1 + m)) n,
              Fin.sum_univ_eq_sum_range (fun ℓ ↦ (ℓ + 1) * B) n]
            have hlin : ∑ ℓ ∈ Finset.range n, (ℓ + 1) * B ≤ n ^ 2 * B := by
              rw [← Finset.sum_mul]
              refine Nat.mul_le_mul_right B ?_
              calc ∑ ℓ ∈ Finset.range n, (ℓ + 1)
                  ≤ ∑ _ℓ ∈ Finset.range n, n := Finset.sum_le_sum fun ℓ hℓ ↦ by
                    have := Finset.mem_range.mp hℓ; omega
                _ = n ^ 2 := by simp [sq]
            have : n * 4 = 4 * n := by ring
            omega
    have hdiv_sum := sum_pow_div_add_le (m := m) hd hn
    have hn_le_sq : n ≤ n ^ 2 := by nlinarith
    have hB_le_sq : B ≤ n ^ 2 * B ^ 2 := by nlinarith
    have hnB_le : n * B ≤ n ^ 2 * B ^ 2 := by nlinarith
    have hdiv0 : 0 ≤ d ^ (n - 1) / (n + m) := Nat.zero_le _
    nlinarith
  · rw [hBmax]
    dsimp only [Cfull, Cmain]
    rw [QuditCircuit.size_append, size_flatMap]
    have hto : (List.finRange n).toFinset = Finset.univ := by ext ℓ; simp
    rw [← List.sum_toFinset _ (List.nodup_finRange n), hto]
    have hgeom : ∑ ℓ ∈ Finset.range n, d ^ ℓ ≤ 2 * d ^ (n - 1) := sum_pow_le_two_mul hd hn
    have hn_le_2pow : n ≤ 2 * d ^ (n - 1) := by
      have h1 : n ≤ 2 ^ n := le_of_lt Nat.lt_two_pow_self
      have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
      have h3 : 2 ^ (n - 1) ≤ d ^ (n - 1) := Nat.pow_le_pow_left hd (n - 1)
      omega
    have hsum_z : ∑ ℓ : Fin n, QuditCircuit.size (Clev ℓ) ≤ B * (2268 * d ^ (n - 1)) := by
      calc ∑ ℓ : Fin n, QuditCircuit.size (Clev ℓ)
          ≤ ∑ ℓ : Fin n, B * (1130 * d ^ ℓ.1 + 4) := Finset.sum_le_sum fun ℓ _ ↦ hClev_Z ℓ
        _ = B * ∑ ℓ : Fin n, (1130 * d ^ ℓ.1 + 4) := by rw [Finset.mul_sum]
        _ ≤ B * (2268 * d ^ (n - 1)) := by
            refine Nat.mul_le_mul_left B ?_
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            rw [Fin.sum_univ_eq_sum_range (fun ℓ ↦ d ^ ℓ) n]
            omega
    nlinarith

/-- **Corollary 1 (Uniform-in-`(d, n, m)` Real Form, Section 4.1)**:
For every prime qudit dimension `d`, `1 ≤ n`, `m : ℕ`, and unit state `ψ : QuditState d n`,
there exists a circuit of `SUM_d` and single-qudit gates with `m` clean ancillas preparing `ψ` in
depth `≤ 5400000 * (d^(n - 1) * log₂ d / (n + m) + n^2 * (log₂ d)^2)` and size
`≤ 6800 * d^(n - 1) * log₂ d`. -/
theorem corollary1_statePrep_uniform {d n m : ℕ} [Fact (Nat.Prime d)]
    (hn : 1 ≤ n) (ψ : QuditState d n) (hψ : ‖ψ‖ = 1) :
    ∃ C : QuditCircuit d (n + m),
      PreparesStateOnData C ψ ∧
      (QuditCircuit.depth C : ℝ) ≤
        5400000 * ((d : ℝ) ^ (n - 1) * Real.logb 2 (d : ℝ) / (n + m : ℝ) +
          (n : ℝ) ^ 2 * (Real.logb 2 (d : ℝ)) ^ 2) ∧
      (QuditCircuit.size C : ℝ) ≤ 6800 * (d : ℝ) ^ (n - 1) * Real.logb 2 (d : ℝ) := by
  have hd2 : 2 ≤ d := (Fact.out : Nat.Prime d).two_le
  rcases corollary1_statePrep_unitary (m := m) hn (Equiv.refl (Fin n)) ψ with
    ⟨C, hImpl, hD, hZ⟩
  refine ⟨C, preparesStateOnData_of_implementsUnitary hImpl (statePrepUnitary_ket_zero _ ψ hψ),
    ?_, ?_⟩
  · have hlog := max_one_clog_le_two_mul_logb hd2
    have hB0 : (0 : ℝ) ≤ (max 1 (Nat.clog 2 d) : ℝ) := by positivity
    have hdiv : ((d ^ (n - 1) / (n + m) : ℕ) : ℝ) ≤ (d : ℝ) ^ (n - 1) / (n + m : ℝ) := by
      have hnm_pos : (0 : ℝ) < (n + m : ℝ) := by positivity
      rw [le_div_iff₀ hnm_pos]
      have hnat : ((d ^ (n - 1) / (n + m) * (n + m) : ℕ) : ℝ) ≤ ((d ^ (n - 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (d ^ (n - 1)) (n + m)
      simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_pow] using hnat
    have hdiv0 : 0 ≤ (d : ℝ) ^ (n - 1) / (n + m : ℝ) := by positivity
    have hterm1 : (max 1 (Nat.clog 2 d) : ℝ) * ((d ^ (n - 1) / (n + m) : ℕ) : ℝ) ≤
        2 * ((d : ℝ) ^ (n - 1) * Real.logb 2 (d : ℝ) / (n + m : ℝ)) := by
      calc (max 1 (Nat.clog 2 d) : ℝ) * ((d ^ (n - 1) / (n + m) : ℕ) : ℝ)
          ≤ (2 * Real.logb 2 (d : ℝ)) * ((d : ℝ) ^ (n - 1) / (n + m : ℝ)) :=
            mul_le_mul hlog hdiv (Nat.cast_nonneg _) (by linarith)
        _ = 2 * ((d : ℝ) ^ (n - 1) * Real.logb 2 (d : ℝ) / (n + m : ℝ)) := by ring
    have hterm2 : (max 1 (Nat.clog 2 d) : ℝ) ^ 2 ≤ 4 * (Real.logb 2 (d : ℝ)) ^ 2 := by
      nlinarith
    have hDr : (QuditCircuit.depth C : ℝ) ≤
        1260000 * (max 1 (Nat.clog 2 d) : ℝ) * ((d ^ (n - 1) / (n + m) : ℕ) : ℝ) +
        1340000 * (n : ℝ) ^ 2 * (max 1 (Nat.clog 2 d) : ℝ) ^ 2 := by
      exact_mod_cast hD
    have hn20 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
    have hmul2 : (n : ℝ) ^ 2 * (max 1 (Nat.clog 2 d) : ℝ) ^ 2 ≤
        (n : ℝ) ^ 2 * (4 * (Real.logb 2 (d : ℝ)) ^ 2) := mul_le_mul_of_nonneg_left hterm2 hn20
    nlinarith
  · have hlog := max_one_clog_le_two_mul_logb hd2
    have hZr : (QuditCircuit.size C : ℝ) ≤
        3400 * (max 1 (Nat.clog 2 d) : ℝ) * (d : ℝ) ^ (n - 1) := by
      exact_mod_cast hZ
    have hd0 : (0 : ℝ) ≤ (d : ℝ) ^ (n - 1) := by positivity
    nlinarith

/-- **Corollary 1 (Fixed-Prime-`d` Form, `main.tex:620-622`)**:
For each fixed prime qudit dimension `d`, there is a constant `C_d > 0` (independent of `n`, `m`,
and `ψ`) such that every `n`-qudit state `ψ` (`1 ≤ n`) is prepared with `m` clean ancillas in
depth `≤ C_d * (d^(n - 1) * log₂ d / (n + m) + n^2 * log₂ d)`. -/
theorem corollary1_statePrep_fixed_d {d : ℕ} [Fact (Nat.Prime d)] :
    ∃ C_d : ℝ, 0 < C_d ∧
      ∀ (n m : ℕ) (_hn : 1 ≤ n) (ψ : QuditState d n), ‖ψ‖ = 1 →
        ∃ C : QuditCircuit d (n + m),
          PreparesStateOnData C ψ ∧
          (QuditCircuit.depth C : ℝ) ≤
            C_d * ((d : ℝ) ^ (n - 1) * Real.logb 2 (d : ℝ) / (n + m : ℝ) +
              (n : ℝ) ^ 2 * Real.logb 2 (d : ℝ)) := by
  have hd2 : 2 ≤ d := (Fact.out : Nat.Prime d).two_le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1_le_logb : (1 : ℝ) ≤ Real.logb 2 (d : ℝ) := by
    rw [Real.logb, one_le_div hlog2_pos]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hd2)
  refine ⟨5400000 * Real.logb 2 (d : ℝ), by positivity, fun n m hn ψ hψ ↦ ?_⟩
  rcases corollary1_statePrep_uniform (m := m) hn ψ hψ with ⟨C, hPrep, hD, _⟩
  refine ⟨C, hPrep, ?_⟩
  have hterm0 : 0 ≤ (d : ℝ) ^ (n - 1) * Real.logb 2 (d : ℝ) / (n + m : ℝ) := by positivity
  have hle1 : 5400000 * ((d : ℝ) ^ (n - 1) * Real.logb 2 (d : ℝ) / (n + m : ℝ)) ≤
      5400000 * Real.logb 2 (d : ℝ) * ((d : ℝ) ^ (n - 1) * Real.logb 2 (d : ℝ) / (n + m : ℝ)) := by
    nlinarith
  nlinarith

/-- **Connectivity-Restricted State-Preparation Unitary Synthesis (`main.tex:638`)**:
For prime `d`, `1 ≤ n`, any connected hardware graph `G : SimpleGraph (Fin n)`, and any
`ψ : QuditState d n`, there exists a wire ordering `e : Fin n ≃ Fin n` and an ancilla-free
circuit `C : QuditCircuit d n` using ONLY `G`-nearest-neighbor `SUM_d` gates and single-qudit
gates such that `C.eval = statePrepUnitary e ψ`, `sumCount C ≤ 72 * max 1 (Nat.clog 2 d) * d^(n-1)`,
and `size C ≤ 160 * max 1 (Nat.clog 2 d) * d^(n-1)`. -/
theorem connectivity_statePrep_unitary {d n : ℕ} [Fact (Nat.Prime d)]
    (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (ψ : QuditState d n) :
    ∃ (e : Fin n ≃ Fin n) (C : QuditCircuit d n),
      QuditCircuit.AllGates (QuditGate.IsNearestNeighbor G) C ∧
      QuditCircuit.sumCount C ≤ 72 * max 1 (Nat.clog 2 d) * d ^ (n - 1) ∧
      QuditCircuit.size C ≤ 160 * max 1 (Nat.clog 2 d) * d ^ (n - 1) ∧
      QuditCircuit.eval C = statePrepUnitary e ψ := by
  have hd : 2 ≤ d := (Fact.out : Nat.Prime d).two_le
  have hd_pos : 0 < d := by omega
  let B := Nat.clog 2 d
  have hB1 : 1 ≤ B := by
    by_contra h0
    have hz : B = 0 := by omega
    have hle := Nat.le_pow_clog (by omega : 1 < 2) d
    change d ≤ 2 ^ B at hle
    rw [hz, pow_zero] at hle; omega
  have hBmax : max 1 (Nat.clog 2 d) = B := max_eq_right hB1
  rcases exists_connected_prefix_order hn G hG with ⟨e, he⟩
  -- Every prefix graph `G.comap (prefixEmb e ℓ)` is connected.
  have hGpref_conn : ∀ ℓ : Fin n, (G.comap (prefixEmb e ℓ)).Connected := by
    intro ℓ
    have hreach : ∀ k : Fin (ℓ.1 + 1),
        (G.comap (prefixEmb e ℓ)).Reachable ⟨0, Nat.zero_lt_succ _⟩ k := by
      intro k
      suffices h : ∀ t : ℕ, (ht : t < ℓ.1 + 1) →
          (G.comap (prefixEmb e ℓ)).Reachable ⟨0, Nat.zero_lt_succ _⟩ ⟨t, ht⟩ from h k.1 k.2
      intro t
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        intro ht
        cases t with
        | zero => exact SimpleGraph.Reachable.refl _
        | succ t' =>
          rcases he ⟨t' + 1, by omega⟩ (by dsimp only; omega) with ⟨j, hjlt, hjadj⟩
          have hjlt' : j.1 < t' + 1 := hjlt
          have hr := ih j.1 hjlt' (by omega)
          have hadj : (G.comap (prefixEmb e ℓ)).Adj ⟨j.1, by omega⟩ ⟨t' + 1, ht⟩ := by
            rw [SimpleGraph.comap_adj, prefixEmb_apply, prefixEmb_apply]
            exact hjadj
          exact hr.trans (SimpleGraph.Adj.reachable hadj)
    refine ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩
  -- Synthesize each stage `(ℓ, b)` on `G` using `connectivity_diagUnitary_synthesis`.
  have hstage : ∀ (ℓ : Fin n) (b : ℕ),
      ∃ C : QuditCircuit d n,
        QuditCircuit.AllGates (QuditGate.IsNearestNeighbor G) C ∧
        QuditCircuit.sumCount C ≤ 24 * d ^ ℓ.1 ∧
        QuditCircuit.size C ≤ 50 * d ^ ℓ.1 + 4 ∧
        QuditCircuit.eval C = statePrepStageUnitary e ψ ℓ b := by
    intro ℓ b
    rcases connectivity_diagUnitary_synthesis (by omega : 1 ≤ ℓ.1 + 1)
        (G.comap (prefixEmb e ℓ)) (hGpref_conn ℓ) (statePrepStageDiag e ψ ℓ b)
        (isDiagonalMatrix_diagUnitary _) with ⟨Cd, hCd_nn, hCd_sum, hCd_size, hCd_eval⟩
    let Clift := liftCircuit (prefixEmb e ℓ) Cd
    let gSinv := QuditCircuit.ofGate (QuditGate.single (e ℓ) (stagePhaseGate d b)⁻¹)
    let gH := QuditCircuit.ofGate (QuditGate.single (e ℓ) (stageHadamardGate d b))
    let gS := QuditCircuit.ofGate (QuditGate.single (e ℓ) (stagePhaseGate d b))
    let C := gSinv ++ gH ++ Clift ++ gH ++ gS
    refine ⟨C, ?_, ?_, ?_, ?_⟩
    · have hnn_s : ∀ u : Matrix.unitaryGroup (ZMod d) ℂ,
          QuditCircuit.AllGates (QuditGate.IsNearestNeighbor G)
            (QuditCircuit.ofGate (QuditGate.single (e ℓ) u)) := fun u ↦ by
        rw [QuditCircuit.allGates_ofGate]; exact QuditGate.isNearestNeighbor_single G (e ℓ) u
      exact QuditCircuit.allGates_append
        (QuditCircuit.allGates_append
          (QuditCircuit.allGates_append
            (QuditCircuit.allGates_append (hnn_s _) (hnn_s _))
            (allGates_liftCircuit_nearestNeighbor G (prefixEmb e ℓ) Cd hCd_nn))
          (hnn_s _))
        (hnn_s _)
    · simp only [C, gSinv, gH, gS, Clift, QuditCircuit.sumCount_append,
        QuditCircuit.sumCount_ofGate_single, sumCount_liftCircuit, zero_add, add_zero]
      simpa only [Nat.add_sub_cancel] using hCd_sum
    · simp only [C, gSinv, gH, gS, Clift, QuditCircuit.size_append, QuditCircuit.size_ofGate,
        size_liftCircuit]
      simp only [Nat.add_sub_cancel] at hCd_size
      omega
    · simp only [C, gSinv, gH, gS, Clift, QuditCircuit.eval_append, QuditCircuit.eval_ofGate,
        QuditGate.eval_single, eval_liftCircuit, hCd_eval, statePrepStageUnitary, mul_assoc]
  choose Cst hCst_nn hCst_sum hCst_size hCst_eval using hstage
  let Clev : Fin n → QuditCircuit d n := fun ℓ ↦ (List.range B).flatMap fun t ↦ Cst ℓ (B - 1 - t)
  have hClev_nn : ∀ ℓ : Fin n, QuditCircuit.AllGates (QuditGate.IsNearestNeighbor G) (Clev ℓ) := by
    intro ℓ; rw [QuditCircuit.allGates_iff]
    intro L hL g hg
    rcases List.mem_flatMap.mp hL with ⟨t, _, ht⟩
    exact (QuditCircuit.allGates_iff _ _).mp (hCst_nn ℓ (B - 1 - t)) L ht g hg
  have hClev_sum : ∀ ℓ : Fin n, QuditCircuit.sumCount (Clev ℓ) ≤ B * (24 * d ^ ℓ.1) := by
    intro ℓ; dsimp only [Clev]; rw [sumCount_flatMap]
    have hle : ∀ L : List ℕ, (L.map fun t ↦ QuditCircuit.sumCount (Cst ℓ (B - 1 - t))).sum ≤
        (L.map fun _ ↦ 24 * d ^ ℓ.1).sum := by
      intro L; induction L with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons]; have := hCst_sum ℓ (B - 1 - a); omega
    simpa [List.map_const', List.sum_replicate, smul_eq_mul] using hle (List.range B)
  have hClev_size : ∀ ℓ : Fin n, QuditCircuit.size (Clev ℓ) ≤ B * (50 * d ^ ℓ.1 + 4) := by
    intro ℓ; dsimp only [Clev]; rw [size_flatMap]
    have hle : ∀ L : List ℕ, (L.map fun t ↦ QuditCircuit.size (Cst ℓ (B - 1 - t))).sum ≤
        (L.map fun _ ↦ 50 * d ^ ℓ.1 + 4).sum := by
      intro L; induction L with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons]; have := hCst_size ℓ (B - 1 - a); omega
    simpa [List.map_const', List.sum_replicate, smul_eq_mul] using hle (List.range B)
  have hClev_eval : ∀ ℓ : Fin n, QuditCircuit.eval (Clev ℓ) = statePrepLevelUnitary e ψ ℓ := by
    intro ℓ
    have hind : ∀ t : ℕ,
        QuditCircuit.eval ((List.range t).flatMap fun r ↦ Cst ℓ (B - 1 - r)) =
        (List.range t).foldl (fun acc r ↦ statePrepStageUnitary e ψ ℓ (B - 1 - r) * acc) 1 := by
      intro t; induction t with
      | zero => simp
      | succ t ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.foldl_append, List.foldl_cons, List.foldl_nil,
          QuditCircuit.eval_append, ih, hCst_eval ℓ (B - 1 - t)]
    exact hind B
  let Dph := diagUnitary (fun x : Fin n → ZMod d ↦ (ψ.ofLp x).arg)
  rcases connectivity_diagUnitary_synthesis hn G hG Dph (isDiagonalMatrix_diagUnitary _) with
    ⟨Cph, hCph_nn, hCph_sum, hCph_size, hCph_eval⟩
  let Cmain : QuditCircuit d n := (List.finRange n).flatMap Clev
  let Cfull : QuditCircuit d n := Cmain ++ Cph
  have hgeom : ∑ ℓ ∈ Finset.range n, d ^ ℓ ≤ 2 * d ^ (n - 1) := sum_pow_le_two_mul hd hn
  have hn_le_2pow : n ≤ 2 * d ^ (n - 1) := by
    have h1 : n ≤ 2 ^ n := le_of_lt Nat.lt_two_pow_self
    have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    have h3 : 2 ^ (n - 1) ≤ d ^ (n - 1) := Nat.pow_le_pow_left hd (n - 1)
    omega
  refine ⟨e, Cfull, ?_, ?_, ?_, ?_⟩
  · refine QuditCircuit.allGates_append ?_ hCph_nn
    rw [QuditCircuit.allGates_iff]
    intro L hL g hg
    rcases List.mem_flatMap.mp hL with ⟨ℓ, _, hℓ⟩
    exact (QuditCircuit.allGates_iff _ _).mp (hClev_nn ℓ) L hℓ g hg
  · rw [hBmax]
    dsimp only [Cfull, Cmain]
    rw [QuditCircuit.sumCount_append, sumCount_flatMap]
    have hto : (List.finRange n).toFinset = Finset.univ := by ext ℓ; simp
    rw [← List.sum_toFinset _ (List.nodup_finRange n), hto]
    have hsum : ∑ ℓ : Fin n, QuditCircuit.sumCount (Clev ℓ) ≤ B * (48 * d ^ (n - 1)) := by
      calc ∑ ℓ : Fin n, QuditCircuit.sumCount (Clev ℓ)
          ≤ ∑ ℓ : Fin n, B * (24 * d ^ ℓ.1) := Finset.sum_le_sum fun ℓ _ ↦ hClev_sum ℓ
        _ = B * (24 * ∑ ℓ ∈ Finset.range n, d ^ ℓ) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
        _ ≤ B * (48 * d ^ (n - 1)) := Nat.mul_le_mul_left B (by omega)
    nlinarith
  · rw [hBmax]
    dsimp only [Cfull, Cmain]
    rw [QuditCircuit.size_append, size_flatMap]
    have hto : (List.finRange n).toFinset = Finset.univ := by ext ℓ; simp
    rw [← List.sum_toFinset _ (List.nodup_finRange n), hto]
    have hsum : ∑ ℓ : Fin n, QuditCircuit.size (Clev ℓ) ≤ B * (108 * d ^ (n - 1)) := by
      calc ∑ ℓ : Fin n, QuditCircuit.size (Clev ℓ)
          ≤ ∑ ℓ : Fin n, B * (50 * d ^ ℓ.1 + 4) := Finset.sum_le_sum fun ℓ _ ↦ hClev_size ℓ
        _ = B * ∑ ℓ : Fin n, (50 * d ^ ℓ.1 + 4) := by rw [Finset.mul_sum]
        _ ≤ B * (108 * d ^ (n - 1)) := by
            refine Nat.mul_le_mul_left B ?_
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            rw [Fin.sum_univ_eq_sum_range (fun ℓ ↦ d ^ ℓ) n]
            omega
    nlinarith
  · simp only [Cfull, Cmain, QuditCircuit.eval_append, hCph_eval, statePrepUnitary]
    congr 1
    have hind : ∀ L : List (Fin n),
        QuditCircuit.eval (L.flatMap Clev) =
        L.foldl (fun acc ℓ ↦ statePrepLevelUnitary e ψ ℓ * acc) 1 := by
      intro L; induction L using List.reverseRecOn with
      | nil => simp
      | append_singleton l a ih =>
        rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil, QuditCircuit.eval_append,
          ih, hClev_eval a]
    exact hind (List.finRange n)

/-- **Connectivity-Restricted State Preparation (`main.tex:638`)**:
On any connected interaction graph `G : SimpleGraph (Fin n)` (`1 ≤ n`, prime `d`), any unit state
`ψ : QuditState d n` can be prepared without ancillas using ONLY `G`-nearest-neighbor `SUM_d`
gates and single-qudit gates with `sumCount ≤ 72 * max 1 (Nat.clog 2 d) * d^(n-1)` and
`size ≤ 160 * max 1 (Nat.clog 2 d) * d^(n-1)`. -/
theorem connectivity_statePrep {d n : ℕ} [Fact (Nat.Prime d)]
    (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (ψ : QuditState d n) (hψ : ‖ψ‖ = 1) :
    ∃ C : QuditCircuit d n,
      QuditCircuit.AllGates (QuditGate.IsNearestNeighbor G) C ∧
      QuditCircuit.sumCount C ≤ 72 * max 1 (Nat.clog 2 d) * d ^ (n - 1) ∧
      QuditCircuit.size C ≤ 160 * max 1 (Nat.clog 2 d) * d ^ (n - 1) ∧
      Cslib.Quantum.unitaryEquiv C.eval (Cslib.Quantum.ket 0) = ψ := by
  rcases connectivity_statePrep_unitary hn G hG ψ with ⟨e, C, hnn, hsum, hsize, heval⟩
  exact ⟨C, hnn, hsum, hsize, by rw [heval, statePrepUnitary_ket_zero e ψ hψ]⟩

end

end Papers.arxiv_2504_12710
