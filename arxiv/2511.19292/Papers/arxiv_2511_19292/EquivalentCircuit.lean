module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilnar Zinnatullin, Alexander Vasiliev,
   "Efficient Equivalent of Shallow Quantum Hashing", arXiv:2511.19292,
   https://arxiv.org/abs/2511.19292. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19292.ShallowHash
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Efficient Depth-1 Equivalent of Shallow Quantum Hashing (`arXiv:2511.19292`, Section 5)

This module formalizes Section 5 (Efficient Algorithm for Shallow Quantum Hashing) of Ilnar
Zinnatullin and Alexander Vasiliev, *Efficient Equivalent of Shallow Quantum Hashing*
(`arXiv:2511.19292`), together with non-degenerate intended-domain non-vacuity witnesses.

## Main definitions

* `Papers.arxiv_2511_19292.equivSingleQubitAngles`: the `n + 1` single-qubit rotation angles
  `γ_k / 2 = 2π s_k x / q` (`0 ≤ k < n`) and `γ' = 2π (∑_{l=0}^{n-1} s_l) x / q`
  (`main.tex`, L460, L479).
* `Papers.arxiv_2511_19292.equivSingleQubitHash`: the `(n + 1)`-qubit separable quantum hash
  function `(⨂_{k=0}^{n-1} R_y(2π s_k x / q) |0⟩) ⊗ R_y((2π x / q) ∑_{l=0}^{n-1} s_l) |0⟩`
  (`main.tex`, L460).
* `Papers.arxiv_2511_19292.equivSingleQubitCircuit`: the depth-`1` single-qubit circuit
  (`fig:single-qubit_qh`, `main.tex`, L483, L497–503).

## Main results

* `Papers.arxiv_2511_19292.shallowHash_inner_eq_equivSingleQubitHash` and
  `Papers.arxiv_2511_19292.shallowHash_collisionResistanceEquiv`: **Lemma 5**
  (`main.tex`, L453–476), showing that `shallowHash q s` and `equivSingleQubitHash q s` have
  identical pairwise inner products and therefore identical collision resistance.
* `Papers.arxiv_2511_19292.shallowHash_collisionResistanceEquiv_modSum`: collision-resistance
  equivalence also holds when the `(n + 1)`-th parameter is reduced modulo `q` as `∑ l, s l`.
* `Papers.arxiv_2511_19292.shallowHashCircuit_collisionResistanceEquiv_singleQubit`:
  **Corollary 1** (`main.tex`, L478–507), proving that `fig:qh_shallow_form`
  (`shallowHashCircuit`) and `fig:single-qubit_qh` (`equivSingleQubitCircuit`) have the same
  collision resistance, while `equivSingleQubitCircuit` has circuit depth `1` and uses only
  single-qubit `R_y` rotations on `n + 1` qubits.
* `Papers.arxiv_2511_19292.nonvacuity_witness_mod5`: concrete non-degenerate intended-domain
  witness (`q = 5`, `n = 2`, `s = ![1, 2]`, `3` qubits, `ε = 1 / 4`, plus `1/2`-biased proper
  subset `{0, 1} ⊂ ZMod 3`).
-/

public section

namespace Papers.arxiv_2511_19292

open Matrix Finset Real Cslib.Quantum

/-! ### Depth-1 single-qubit equivalent hash and circuit (`main.tex`, Section 5) -/

/-- The `n + 1` single-qubit `R_y` rotation angles of `fig:single-qubit_qh` (`main.tex`, L460,
L479): `2π s_k x / q` on wire `k < n` (i.e. `γ_k / 2`) and `2π (∑_l s_l) x / q` on wire `n`
(i.e. `γ'`). -/
noncomputable def equivSingleQubitAngles (q : ℕ) {n : ℕ} (s : Fin n → ZMod q) (x : ZMod q) :
    Fin (n + 1) → ℝ :=
  Fin.snoc
    (fun k : Fin n => 2 * Real.pi * ((s k).val : ℝ) * (x.val : ℝ) / (q : ℝ))
    (2 * Real.pi * (x.val : ℝ) / (q : ℝ) * ∑ l : Fin n, ((s l).val : ℝ))

/-- The `(n + 1)`-qubit single-qubit quantum hash function equivalent to shallow quantum hashing
(`main.tex`, L460):
`(⨂_{k=0}^{n-1} R_y(2π s_k x / q) |0⟩) ⊗ R_y((2π x / q) ∑_{l=0}^{n-1} s_l) |0⟩`. -/
noncomputable def equivSingleQubitHash (q : ℕ) {n : ℕ} (s : Fin n → ZMod q) (x : ZMod q) :
    Qubits (n + 1) :=
  productQubitState (equivSingleQubitAngles q s x)

/-- The depth-`1` single-qubit quantum hashing circuit (`fig:single-qubit_qh`, `main.tex`,
L483, L497–503) on `n + 1` qubits. -/
noncomputable def equivSingleQubitCircuit (q : ℕ) {n : ℕ} (s : Fin n → ZMod q) (x : ZMod q) :
    Circuit (n + 1) :=
  singleQubitRyCircuit (equivSingleQubitAngles q s x)

theorem equivSingleQubitCircuit_run (q : ℕ) {n : ℕ} (s : Fin n → ZMod q) (x : ZMod q) :
    Circuit.run (equivSingleQubitCircuit q s x) (fun _ => false) = equivSingleQubitHash q s x :=
  singleQubitRyCircuit_run _

theorem norm_equivSingleQubitHash (q : ℕ) {n : ℕ} (s : Fin n → ZMod q) (x : ZMod q) :
    ‖equivSingleQubitHash q s x‖ = 1 :=
  norm_productQubitState _

/-- The equivalent single-qubit circuit has circuit depth `1` (`main.tex`, Abstract L52,
Section 1 L65). -/
theorem equivSingleQubitCircuit_depth (q : ℕ) {n : ℕ} (s : Fin n → ZMod q) (x : ZMod q) :
    circuitDepth (equivSingleQubitCircuit q s x) = 1 :=
  singleQubitRyCircuit_depth (Nat.succ_pos n) (equivSingleQubitAngles q s x)

/-- Every gate in `equivSingleQubitCircuit` is a single-qubit `R_y` rotation (no entangling
multi-qubit gates; `main.tex`, Section 1 L65, Section 6 L512). -/
theorem equivSingleQubitCircuit_isOver_ry (q : ℕ) {n : ℕ} (s : Fin n → ZMod q) (x : ZMod q) :
    Circuit.IsOver { p : Σ k, Gate k | ∃ θ : ℝ, p = ⟨1, ryGate θ⟩ }
      (equivSingleQubitCircuit q s x) :=
  singleQubitRyCircuit_isOver_ry _

/-! ### Lemma 5 and Corollary 1 (`main.tex`, L453–507) -/

/-- Inner product of `equivSingleQubitHash` (`eq:collision_resistance_single-qubit_qh`,
`main.tex`, L473). -/
theorem scalar_product_equivSingleQubitHash (q : ℕ) {n : ℕ} (s : Fin n → ZMod q)
    (x₁ x₂ : ZMod q) :
    inner ℂ (equivSingleQubitHash q s x₁) (equivSingleQubitHash q s x₂) =
      (∏ k : Fin n,
        ((Real.cos (Real.pi * ((s k).val : ℝ) * ((x₁.val : ℝ) - (x₂.val : ℝ)) / (q : ℝ)) : ℝ) :
          ℂ)) *
        ((Real.cos (Real.pi * ((x₁.val : ℝ) - (x₂.val : ℝ)) / (q : ℝ) *
          ∑ l : Fin n, ((s l).val : ℝ)) : ℝ) : ℂ) := by
  unfold equivSingleQubitHash
  rw [inner_productQubitState, Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun k _ => ?_
    unfold equivSingleQubitAngles
    simp only [Fin.snoc_castSucc]
    congr 2
    ring
  · unfold equivSingleQubitAngles
    simp only [Fin.snoc_last]
    congr 2
    ring

/-- Exact inner-product equality between `shallowHash` and `equivSingleQubitHash`
(`main.tex`, Eqs. `eq:collision_resistance_shallow_qh` and
`eq:collision_resistance_single-qubit_qh`, L467–476). -/
theorem shallowHash_inner_eq_equivSingleQubitHash (q : ℕ) {n : ℕ} (s : Fin n → ZMod q)
    (x₁ x₂ : ZMod q) :
    inner ℂ (shallowHash q s x₁) (shallowHash q s x₂) =
      inner ℂ (equivSingleQubitHash q s x₁) (equivSingleQubitHash q s x₂) := by
  rw [scalar_product_shallowHash, scalar_product_equivSingleQubitHash, mul_comm]

/-- **Lemma 5** (`main.tex`, L453–476):
for any parameter family `S = (s_0, …, s_{n-1})` in `ZMod q`, the shallow quantum hash function
`shallowHash q s` and the `(n + 1)`-qubit single-qubit hash function `equivSingleQubitHash q s`
are equivalent in collision resistance. -/
theorem shallowHash_collisionResistanceEquiv (q : ℕ) {n : ℕ} (s : Fin n → ZMod q) :
    CollisionResistanceEquiv (shallowHash q s) (equivSingleQubitHash q s) :=
  collisionResistanceEquiv_of_norm_inner_eq
    (norm_shallowHash q s)
    (norm_equivSingleQubitHash q s)
    fun x₁ x₂ => by rw [shallowHash_inner_eq_equivSingleQubitHash]

/-- Modular-sum companion to Lemma 5: reducing the `(n + 1)`-th parameter `∑ l, s l` modulo `q`
preserves `|⟨· | ·⟩|` and therefore also yields a `singleQubitHash` equivalent in collision
resistance to `shallowHash q s`. -/
theorem shallowHash_collisionResistanceEquiv_modSum {q : ℕ} [NeZero q] {n : ℕ}
    (s : Fin n → ZMod q) :
    CollisionResistanceEquiv (shallowHash q s)
      (singleQubitHash q (Fin.snoc s (∑ l : Fin n, s l))) := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  refine collisionResistanceEquiv_of_norm_inner_eq
    (norm_shallowHash q s)
    (norm_singleQubitHash q _)
    fun x₁ x₂ => ?_
  rw [scalar_product_shallowHash, scalar_product_singleQubitHash, Fin.prod_univ_castSucc,
    norm_mul, norm_mul, mul_comm]
  congr 1
  · refine congrArg (‖·‖) (Finset.prod_congr rfl fun k _ => ?_)
    simp only [Fin.snoc_castSucc]
  · simp only [Fin.snoc_last, Complex.norm_real, Real.norm_eq_abs]
    have hsum_cong : ((∑ l : Fin n, (s l).val : ℕ) : ℤ) ≡
        ((∑ l : Fin n, s l : ZMod q).val : ℤ) [ZMOD (q : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      push_cast
      simp
    obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hsum_cong.symm
    have hsumR : (∑ l : Fin n, ((s l).val : ℝ)) =
        ((∑ l : Fin n, s l : ZMod q).val : ℝ) + (m : ℝ) * (q : ℝ) := by
      have hZ : ((∑ l : Fin n, (s l).val : ℕ) : ℤ) =
          ((∑ l : Fin n, s l : ZMod q).val : ℤ) + (q : ℤ) * m := by
        linarith
      have hR : ((∑ l : Fin n, (s l).val : ℕ) : ℝ) =
          ((∑ l : Fin n, s l : ZMod q).val : ℝ) + (q : ℝ) * (m : ℝ) := by
        exact_mod_cast hZ
      push_cast at hR
      linarith
    have hangle :
        Real.pi * ((x₁.val : ℝ) - (x₂.val : ℝ)) / (q : ℝ) * ∑ l : Fin n, ((s l).val : ℝ) =
          Real.pi * ((∑ l : Fin n, s l : ZMod q).val : ℝ) * ((x₁.val : ℝ) - (x₂.val : ℝ)) /
              (q : ℝ) +
            (m * ((x₁.val : ℤ) - (x₂.val : ℤ)) : ℤ) * Real.pi := by
      rw [hsumR]
      push_cast
      field_simp [hq]
    rw [hangle, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, _root_.one_zpow,
      one_mul]

/-- **Corollary 1** (`main.tex`, L478–507):
the shallow quantum hashing circuit (`fig:qh_shallow_form`, `shallowHashCircuit q s`) and the
depth-`1` single-qubit circuit (`fig:single-qubit_qh`, `equivSingleQubitCircuit q s`) implement
quantum hash functions with identical collision resistance on the same `n + 1` qubits, while
`equivSingleQubitCircuit` has depth `1` and uses only single-qubit `R_y` rotations. -/
theorem shallowHashCircuit_collisionResistanceEquiv_singleQubit (q : ℕ) {n : ℕ}
    (s : Fin n → ZMod q) :
    CollisionResistanceEquiv
        (fun x => Circuit.run (shallowHashCircuit q s x) (fun _ => false))
        (fun x => Circuit.run (equivSingleQubitCircuit q s x) (fun _ => false)) ∧
      (∀ x, circuitDepth (equivSingleQubitCircuit q s x) = 1) ∧
      (∀ x, Circuit.IsOver { p : Σ k, Gate k | ∃ θ : ℝ, p = ⟨1, ryGate θ⟩ }
        (equivSingleQubitCircuit q s x)) := by
  refine ⟨?_, equivSingleQubitCircuit_depth q s, equivSingleQubitCircuit_isOver_ry q s⟩
  have h1 : (fun x => Circuit.run (shallowHashCircuit q s x) (fun _ => false)) =
      shallowHash q s := funext (shallowHashCircuit_run q s)
  have h2 : (fun x => Circuit.run (equivSingleQubitCircuit q s x) (fun _ => false)) =
      equivSingleQubitHash q s := funext (equivSingleQubitCircuit_run q s)
  rw [h1, h2]
  exact shallowHash_collisionResistanceEquiv q s

/-! ### Non-degenerate intended-domain non-vacuity witnesses -/

/-- Exact trigonometric identity `cos(π / 5) * cos(2π / 5) = 1 / 4`. -/
private theorem cos_pi_div_five_mul_cos_two_pi_div_five :
    Real.cos (Real.pi / 5) * Real.cos (2 * Real.pi / 5) = 1 / 4 := by
  have hsin_pos : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hmul : 4 * Real.sin (Real.pi / 5) * (Real.cos (Real.pi / 5) * Real.cos (2 * Real.pi / 5)) =
      Real.sin (Real.pi / 5) := by
    have h1 : 2 * Real.sin (Real.pi / 5) * Real.cos (Real.pi / 5) =
        Real.sin (2 * Real.pi / 5) := by
      have : 2 * (Real.pi / 5) = 2 * Real.pi / 5 := by ring
      rw [← this, Real.sin_two_mul]
    have h2 : 2 * Real.sin (2 * Real.pi / 5) * Real.cos (2 * Real.pi / 5) =
        Real.sin (4 * Real.pi / 5) := by
      have : 2 * (2 * Real.pi / 5) = 4 * Real.pi / 5 := by ring
      rw [← this, Real.sin_two_mul]
    have h3 : Real.sin (4 * Real.pi / 5) = Real.sin (Real.pi / 5) := by
      rw [show (4 * Real.pi / 5 : ℝ) = Real.pi - Real.pi / 5 by ring, Real.sin_pi_sub]
    calc 4 * Real.sin (Real.pi / 5) * (Real.cos (Real.pi / 5) * Real.cos (2 * Real.pi / 5))
        = 2 * (2 * Real.sin (Real.pi / 5) * Real.cos (Real.pi / 5)) *
            Real.cos (2 * Real.pi / 5) := by ring
      _ = 2 * Real.sin (2 * Real.pi / 5) * Real.cos (2 * Real.pi / 5) := by rw [h1]
      _ = Real.sin (4 * Real.pi / 5) := h2
      _ = Real.sin (Real.pi / 5) := h3
  nlinarith

/-- Exact trigonometric identity `cos(2π / 5) * cos(4π / 5) = -1 / 4`. -/
private theorem cos_two_pi_div_five_mul_cos_four_pi_div_five :
    Real.cos (2 * Real.pi / 5) * Real.cos (4 * Real.pi / 5) = -(1 / 4) := by
  have hcos4 : Real.cos (4 * Real.pi / 5) = -Real.cos (Real.pi / 5) := by
    rw [show (4 * Real.pi / 5 : ℝ) = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub]
  rw [hcos4]
  linarith [cos_pi_div_five_mul_cos_two_pi_div_five]

/-- Concrete non-degenerate intended-domain witness:
* On `ZMod 5` with `n = 2` distinct nonzero parameters `s = ![1, 2]`, the `2`-qubit single-qubit
  hash, the `3`-qubit shallow hash (`shallowHashCircuit`), and its depth-`1` single-qubit
  equivalent (`equivSingleQubitCircuit`) are all `(1 / 4)`-collision-resistant with matching
  pairwise inner products.
* On `ZMod 3`, the proper subset `B = {0, 1}` is `(1 / 2)`-biased (`0 < 1 / 2 < 1`). -/
theorem nonvacuity_witness_mod5 :
    let s : Fin 2 → ZMod 5 := ![1, 2]
    IsEpsResistant (singleQubitHash 5 s) (1 / 4) ∧
      IsEpsResistant (shallowHash 5 s) (1 / 4) ∧
      IsEpsResistant (equivSingleQubitHash 5 s) (1 / 4) ∧
      (∀ x : ZMod 5, circuitDepth (equivSingleQubitCircuit 5 s x) = 1) ∧
      IsEpsBiased ({(0 : ZMod 3), (1 : ZMod 3)} : Finset (ZMod 3)) (1 / 2) := by
  intro s
  have hprod_eq : ∀ d : ZMod 5, d ≠ 0 →
      |Real.cos (Real.pi * (1 : ℝ) * (d.val : ℝ) / 5)| *
        |Real.cos (Real.pi * (2 : ℝ) * (d.val : ℝ) / 5)| = 1 / 4 := by
    intro d hd
    have hval : d.val = 1 ∨ d.val = 2 ∨ d.val = 3 ∨ d.val = 4 := by
      have hlt := ZMod.val_lt d
      have hne : d.val ≠ 0 := fun h0 => hd ((ZMod.val_eq_zero d).mp h0)
      omega
    rcases hval with h | h | h | h
    · rw [h, ← abs_mul]
      have h1 : Real.pi * 1 * (1 : ℕ) / 5 = Real.pi / 5 := by push_cast; ring
      have h2 : Real.pi * 2 * (1 : ℕ) / 5 = 2 * Real.pi / 5 := by push_cast; ring
      rw [h1, h2, cos_pi_div_five_mul_cos_two_pi_div_five]
      norm_num
    · rw [h, ← abs_mul]
      have h1 : Real.pi * 1 * (2 : ℕ) / 5 = 2 * Real.pi / 5 := by push_cast; ring
      have h2 : Real.pi * 2 * (2 : ℕ) / 5 = 4 * Real.pi / 5 := by push_cast; ring
      rw [h1, h2, cos_two_pi_div_five_mul_cos_four_pi_div_five]
      norm_num
    · rw [h, ← abs_mul]
      have h1 : Real.pi * 1 * (3 : ℕ) / 5 = Real.pi - 2 * Real.pi / 5 := by push_cast; ring
      have h2 : Real.pi * 2 * (3 : ℕ) / 5 = Real.pi / 5 + Real.pi := by push_cast; ring
      rw [h1, h2, Real.cos_pi_sub, Real.cos_add_pi]
      have hmul : (-Real.cos (2 * Real.pi / 5)) * (-Real.cos (Real.pi / 5)) =
          Real.cos (Real.pi / 5) * Real.cos (2 * Real.pi / 5) := by ring
      rw [hmul, cos_pi_div_five_mul_cos_two_pi_div_five]
      norm_num
    · rw [h, ← abs_mul]
      have h1 : Real.pi * 1 * (4 : ℕ) / 5 = Real.pi - Real.pi / 5 := by push_cast; ring
      have h2 : Real.pi * 2 * (4 : ℕ) / 5 = 2 * Real.pi - 2 * Real.pi / 5 := by push_cast; ring
      rw [h1, h2, Real.cos_pi_sub, Real.cos_two_pi_sub]
      have hmul : (-Real.cos (Real.pi / 5)) * Real.cos (2 * Real.pi / 5) =
          -(Real.cos (Real.pi / 5) * Real.cos (2 * Real.pi / 5)) := by ring
      rw [hmul, cos_pi_div_five_mul_cos_two_pi_div_five]
      norm_num
  have hsingle : IsEpsResistant (singleQubitHash 5 s) (1 / 4) := by
    rw [isEpsResistant_iff]
    refine ⟨norm_singleQubitHash 5 s, fun x₁ x₂ hne => ?_⟩
    rw [norm_inner_singleQubitHash, Fin.prod_univ_two]
    have hs0 : (s 0).val = 1 := rfl
    have hs1 : (s 1).val = 2 := rfl
    rw [hs0, hs1]
    push_cast
    exact le_of_eq (hprod_eq (x₁ - x₂) (sub_ne_zero.mpr hne))
  have hshallow : IsEpsResistant (shallowHash 5 s) (1 / 4) := by
    rw [isEpsResistant_iff]
    refine ⟨norm_shallowHash 5 s, fun x₁ x₂ hne => ?_⟩
    rw [scalar_product_shallowHash, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hprod_eq' :
        ‖∏ k : Fin 2,
          ((Real.cos (Real.pi * ((s k).val : ℝ) * ((x₁.val : ℝ) - (x₂.val : ℝ)) /
            ((5 : ℕ) : ℝ)) : ℝ) : ℂ)‖ =
        ‖inner ℂ (singleQubitHash 5 s x₁) (singleQubitHash 5 s x₂)‖ := by
      rw [scalar_product_singleQubitHash]
    rw [hprod_eq']
    have h1 : ‖inner ℂ (singleQubitHash 5 s x₁) (singleQubitHash 5 s x₂)‖ ≤ 1 / 4 :=
      (isEpsResistant_iff.mp hsingle).2 x₁ x₂ hne
    have hcos_le : |Real.cos (Real.pi * ((x₁.val : ℝ) - (x₂.val : ℝ)) / ((5 : ℕ) : ℝ) *
        ∑ l : Fin 2, ((s l).val : ℝ))| ≤ 1 := Real.abs_cos_le_one _
    have hnn : 0 ≤ ‖inner ℂ (singleQubitHash 5 s x₁) (singleQubitHash 5 s x₂)‖ := norm_nonneg _
    nlinarith
  have hequiv : IsEpsResistant (equivSingleQubitHash 5 s) (1 / 4) :=
    (collisionResistanceEquiv_iff.mp (shallowHash_collisionResistanceEquiv 5 s) (1 / 4)).mp hshallow
  have hbiased : IsEpsBiased ({(0 : ZMod 3), (1 : ZMod 3)} : Finset (ZMod 3)) (1 / 2) := by
    rw [isEpsBiased_iff]
    refine ⟨⟨0, Finset.mem_insert_self _ _⟩, fun x hx => ?_⟩
    have hne01 : (0 : ZMod 3) ≠ (1 : ZMod 3) := by decide
    have hval : x = 1 ∨ x = 2 := by
      fin_cases x
      · exact False.elim (hx rfl)
      · left; rfl
      · right; rfl
    have hcard : (({(0 : ZMod 3), (1 : ZMod 3)} : Finset (ZMod 3)).card : ℝ) = 2 := by
      rw [Finset.card_pair hne01]
      norm_num
    have hnorm_sum : ∀ θ : ℝ, Real.cos θ = -(1 / 2) →
        ‖(1 : ℂ) + Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
      intro θ hcos
      have hsq : ‖(1 : ℂ) + Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hexp : Complex.exp (Complex.I * (θ : ℂ)) =
            (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
          rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
        rw [hexp]
        simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
          Complex.add_im, Complex.one_im, zero_add, Complex.mul_im]
        have hcs := Real.cos_sq_add_sin_sq θ
        nlinarith
      nlinarith [norm_nonneg ((1 : ℂ) + Complex.exp (Complex.I * (θ : ℂ)))]
    have hbias_eq : bias ({(0 : ZMod 3), (1 : ZMod 3)} : Finset (ZMod 3)) x =
        (1 / 2) * ‖(1 : ℂ) + zmodChar 3 x‖ := by
      rw [bias_eq, hcard, Finset.sum_pair hne01, zero_mul, one_mul, zmodChar_zero]
    rw [hbias_eq]
    rcases hval with rfl | rfl
    · rw [zmodChar_eq_exp]
      have hv : (1 : ZMod 3).val = 1 := rfl
      have hcos : Real.cos (2 * Real.pi * ((1 : ZMod 3).val : ℝ) / (3 : ℕ)) = -(1 / 2) := by
        rw [hv, show 2 * Real.pi * ((1 : ℕ) : ℝ) / (3 : ℕ) = Real.pi - Real.pi / 3 by
            push_cast; ring,
          Real.cos_pi_sub, Real.cos_pi_div_three]
      rw [hnorm_sum _ hcos]
      norm_num
    · rw [zmodChar_eq_exp]
      have hv : (2 : ZMod 3).val = 2 := rfl
      have hcos : Real.cos (2 * Real.pi * ((2 : ZMod 3).val : ℝ) / (3 : ℕ)) = -(1 / 2) := by
        rw [hv, show 2 * Real.pi * ((2 : ℕ) : ℝ) / (3 : ℕ) = Real.pi / 3 + Real.pi by
            push_cast; ring,
          Real.cos_add_pi, Real.cos_pi_div_three]
      rw [hnorm_sum _ hcos]
      norm_num
  exact ⟨hsingle, hshallow, hequiv, equivSingleQubitCircuit_depth 5 s, hbiased⟩

end Papers.arxiv_2511_19292
