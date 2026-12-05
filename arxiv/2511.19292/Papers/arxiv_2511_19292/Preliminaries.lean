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

public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries for Shallow Quantum Hashing (`arXiv:2511.19292`, Section 2)

This module formalizes Section 2 (Preliminaries) of Ilnar Zinnatullin and Alexander Vasiliev,
*Efficient Equivalent of Shallow Quantum Hashing* (`arXiv:2511.19292`), building directly on the
quantum circuit framework of `CslibFrontier.Computability.Circuit.Quantum.Basic` and
`CslibFrontier.Computability.Circuit.Quantum.PhaseGates`.

## Main definitions

* `Papers.arxiv_2511_19292.zmodChar`: additive character `a ↦ exp(2π i a / q)` on `ZMod q`.
* `Papers.arxiv_2511_19292.bias` and `Papers.arxiv_2511_19292.IsEpsBiased`: the bias of a
  subset `B ⊆ ZMod q` and the `ε`-biased property (`main.tex`, L79–89).
* `Papers.arxiv_2511_19292.ryMatrix` and `Papers.arxiv_2511_19292.ryGate`: single-qubit
  `y`-axis Bloch-sphere rotation `R_y(θ)` as a `Cslib.Quantum.Gate 1` (`main.tex`, L104–108).
* `Papers.arxiv_2511_19292.multiControlled`: multi-qubit controlled single-qubit gate with
  arbitrary `|0⟩`/`|1⟩` control pattern `c : Fin n → Bool` (`main.tex`, L108, Fig. 1).
* `Papers.arxiv_2511_19292.circuitDepth`: ASAP parallel-layer depth of a
  `Cslib.Quantum.Circuit n` (`main.tex`, L97).
* `Papers.arxiv_2511_19292.IsEpsOrthogonal`, `Papers.arxiv_2511_19292.IsEpsResistant`, and
  `Papers.arxiv_2511_19292.CollisionResistanceEquiv`: `ε`-orthogonality, `ε`-collision
  resistance, and collision-resistance equivalence (`main.tex`, L139–141).

## Main results

* `Papers.arxiv_2511_19292.bias_shift`: translation invariance `bias(B, x) = bias(B - b₀, x)`
  (`main.tex`, L85).
* `Papers.arxiv_2511_19292.abs_sum_cos_div_card_le_bias` and
  `Papers.arxiv_2511_19292.abs_sum_cos_div_card_le_of_isEpsBiased`: cosine-sum bound from
  `ε`-biased sets (`main.tex`, L86–89).
* `Papers.arxiv_2511_19292.ryGate_zero` and `Papers.arxiv_2511_19292.ryGate_mul`: additivity
  of `y`-axis rotations `R_y(θ₁) R_y(θ₂) = R_y(θ₁ + θ₂)`.
* `Papers.arxiv_2511_19292.circuitDepth_singleQubitLayer`: a layer of single-qubit gates on
  pairwise distinct wires has depth `1` (for `n ≥ 1`).
-/

public section

namespace Papers.arxiv_2511_19292

open Matrix Finset Real Cslib.Quantum

/-! ### Additive characters and `ε`-biased sets on `ZMod q` -/

/-- The standard additive character `a ↦ exp(i · 2π · a.val / q)` on `ZMod q`. -/
noncomputable def zmodChar (q : ℕ) (a : ZMod q) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * (a.val : ℝ) / (q : ℝ) : ℝ) : ℂ))

theorem zmodChar_eq_exp (q : ℕ) (a : ZMod q) :
    zmodChar q a = Complex.exp (Complex.I * ((2 * Real.pi * (a.val : ℝ) / (q : ℝ) : ℝ) : ℂ)) := by
  rfl

theorem zmodChar_zero (q : ℕ) : zmodChar q 0 = 1 := by
  simp [zmodChar]

theorem norm_zmodChar (q : ℕ) (a : ZMod q) : ‖zmodChar q a‖ = 1 := by
  unfold zmodChar
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem exp_two_pi_i_nat_div_eq_of_modEq {q : ℕ} [NeZero q] {m k : ℕ}
    (h : m % q = k % q) :
    Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) / (q : ℝ) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) / (q : ℝ) : ℝ) : ℂ)) := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hdiv : ((m : ℤ) - (k : ℤ)) = ((m / q : ℤ) - (k / q : ℤ)) * (q : ℤ) := by
    have hm : (m : ℤ) = (m / q : ℤ) * q + (m % q : ℤ) := by
      exact_mod_cast (Nat.div_add_mod' m q).symm
    have hk : (k : ℤ) = (k / q : ℤ) * q + (k % q : ℤ) := by
      exact_mod_cast (Nat.div_add_mod' k q).symm
    have hmod : (m % q : ℤ) = (k % q : ℤ) := by exact_mod_cast h
    linarith
  have hdiff : Complex.I * ((2 * Real.pi * (m : ℝ) / (q : ℝ) : ℝ) : ℂ) -
      Complex.I * ((2 * Real.pi * (k : ℝ) / (q : ℝ) : ℝ) : ℂ) =
      (((m / q : ℤ) - (k / q : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hR : (m : ℝ) - (k : ℝ) = (((m / q : ℤ) - (k / q : ℤ) : ℤ) : ℝ) * (q : ℝ) := by
      exact_mod_cast hdiv
    have hR' : 2 * Real.pi * (m : ℝ) / (q : ℝ) - 2 * Real.pi * (k : ℝ) / (q : ℝ) =
        (((m / q : ℤ) - (k / q : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [← sub_div, ← mul_sub, hR]
      field_simp [hq]
    calc Complex.I * ((2 * Real.pi * (m : ℝ) / (q : ℝ) : ℝ) : ℂ) -
          Complex.I * ((2 * Real.pi * (k : ℝ) / (q : ℝ) : ℝ) : ℂ)
        = Complex.I * ((2 * Real.pi * (m : ℝ) / (q : ℝ) -
            2 * Real.pi * (k : ℝ) / (q : ℝ) : ℝ) : ℂ) := by
          push_cast; ring
      _ = Complex.I * (((((m / q : ℤ) - (k / q : ℤ) : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
          rw [hR']
      _ = (((m / q : ℤ) - (k / q : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; ring
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨(m / q : ℤ) - (k / q : ℤ), by linear_combination hdiff⟩

theorem zmodChar_natCast {q : ℕ} [NeZero q] (m : ℕ) :
    zmodChar q (m : ZMod q) =
      Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) / (q : ℝ) : ℝ) : ℂ)) := by
  unfold zmodChar
  rw [ZMod.val_natCast]
  exact exp_two_pi_i_nat_div_eq_of_modEq (Nat.mod_mod m q)

theorem zmodChar_add {q : ℕ} [NeZero q] (a b : ZMod q) :
    zmodChar q (a + b) = zmodChar q a * zmodChar q b := by
  unfold zmodChar
  rw [← Complex.exp_add]
  have h1 : Complex.I * ((2 * Real.pi * (a.val : ℝ) / (q : ℝ) : ℝ) : ℂ) +
      Complex.I * ((2 * Real.pi * (b.val : ℝ) / (q : ℝ) : ℝ) : ℂ) =
      Complex.I * ((2 * Real.pi * ((a.val + b.val : ℕ) : ℝ) / (q : ℝ) : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1]
  exact exp_two_pi_i_nat_div_eq_of_modEq (by rw [ZMod.val_add, Nat.mod_mod])

theorem zmodChar_mul_val {q : ℕ} [NeZero q] (b x : ZMod q) :
    zmodChar q (b * x) =
      Complex.exp (Complex.I * ((2 * Real.pi * (b.val : ℝ) * (x.val : ℝ) / (q : ℝ) : ℝ) : ℂ)) := by
  have h : zmodChar q (b * x) =
      Complex.exp (Complex.I * ((2 * Real.pi * ((b.val * x.val : ℕ) : ℝ) / (q : ℝ) : ℝ) : ℂ)) := by
    unfold zmodChar
    exact exp_two_pi_i_nat_div_eq_of_modEq (by rw [ZMod.val_mul, Nat.mod_mod])
  rw [h]
  congr 2
  push_cast
  ring

theorem zmodChar_sub {q : ℕ} [NeZero q] (a b : ZMod q) :
    zmodChar q (a - b) = zmodChar q a * (zmodChar q b)⁻¹ := by
  have h := zmodChar_add (a - b) b
  rw [sub_add_cancel] at h
  have hne : zmodChar q b ≠ 0 := Complex.exp_ne_zero _
  rw [h, mul_inv_cancel_right₀ hne]

theorem re_zmodChar (q : ℕ) (a : ZMod q) :
    (zmodChar q a).re = Real.cos (2 * Real.pi * (a.val : ℝ) / (q : ℝ)) := by
  unfold zmodChar
  rw [mul_comm, Complex.exp_ofReal_mul_I_re]

theorem re_zmodChar_mul {q : ℕ} [NeZero q] (b x : ZMod q) :
    (zmodChar q (b * x)).re = Real.cos (2 * Real.pi * (b.val : ℝ) * (x.val : ℝ) / (q : ℝ)) := by
  rw [zmodChar_mul_val, mul_comm, Complex.exp_ofReal_mul_I_re]

/-- The bias of a subset `B ⊆ ZMod q` at frequency `x ∈ ZMod q` (`main.tex`, L79–82):
`bias B x = (1 / |B|) * |∑_{b ∈ B} exp(i · 2π b x / q)|`. -/
noncomputable def bias {q : ℕ} (B : Finset (ZMod q)) (x : ZMod q) : ℝ :=
  (1 / (B.card : ℝ)) * ‖∑ b ∈ B, zmodChar q (b * x)‖

theorem bias_eq {q : ℕ} (B : Finset (ZMod q)) (x : ZMod q) :
    bias B x = (1 / (B.card : ℝ)) * ‖∑ b ∈ B, zmodChar q (b * x)‖ := by
  rfl

theorem bias_nonneg {q : ℕ} (B : Finset (ZMod q)) (x : ZMod q) : 0 ≤ bias B x := by
  unfold bias
  positivity

/-- A subset `B ⊆ ZMod q` is `ε`-biased if it is nonempty and `bias B x ≤ ε` for every nonzero
`x ∈ ZMod q` (`main.tex`, L85). -/
def IsEpsBiased {q : ℕ} (B : Finset (ZMod q)) (ε : ℝ) : Prop :=
  B.Nonempty ∧ ∀ x : ZMod q, x ≠ 0 → bias B x ≤ ε

theorem isEpsBiased_iff {q : ℕ} {B : Finset (ZMod q)} {ε : ℝ} :
    IsEpsBiased B ε ↔ B.Nonempty ∧ ∀ x : ZMod q, x ≠ 0 → bias B x ≤ ε :=
  Iff.rfl

/-- Translation invariance of bias (`main.tex`, L85): shifting `B` by any `b₀ ∈ ZMod q` leaves
`bias B x` unchanged for every `x ∈ ZMod q`. -/
theorem bias_shift {q : ℕ} [NeZero q] (B : Finset (ZMod q)) (b₀ x : ZMod q) :
    bias (B.image (fun b => b - b₀)) x = bias B x := by
  have hinj : Function.Injective (fun b : ZMod q => b - b₀) := sub_left_injective
  unfold bias
  rw [Finset.card_image_of_injective B hinj, Finset.sum_image (fun a _ c _ h => hinj h)]
  have hsum : ∑ b ∈ B, zmodChar q ((b - b₀) * x) =
      (zmodChar q (b₀ * x))⁻¹ * ∑ b ∈ B, zmodChar q (b * x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [sub_mul, zmodChar_sub, mul_comm]
  rw [hsum, norm_mul, norm_inv, norm_zmodChar, inv_one, one_mul]

/-- The cosine average over `B` is bounded by `bias B x` (`main.tex`, L86–88). -/
theorem abs_sum_cos_div_card_le_bias {q : ℕ} [NeZero q] (B : Finset (ZMod q)) (x : ZMod q) :
    (1 / (B.card : ℝ)) * |∑ b ∈ B, Real.cos (2 * Real.pi * (b.val : ℝ) * (x.val : ℝ) / (q : ℝ))| ≤
      bias B x := by
  unfold bias
  gcongr
  have hre : (∑ b ∈ B, zmodChar q (b * x)).re =
      ∑ b ∈ B, Real.cos (2 * Real.pi * (b.val : ℝ) * (x.val : ℝ) / (q : ℝ)) := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun b _ => re_zmodChar_mul b x
  rw [← hre]
  exact Complex.abs_re_le_norm _

/-- For an `ε`-biased set `B ⊆ ZMod q` and any nonzero `x ∈ ZMod q`, the normalized cosine sum is
at most `ε` (`main.tex`, L86–89). -/
theorem abs_sum_cos_div_card_le_of_isEpsBiased {q : ℕ} [NeZero q] {B : Finset (ZMod q)} {ε : ℝ}
    (hB : IsEpsBiased B ε) {x : ZMod q} (hx : x ≠ 0) :
    (1 / (B.card : ℝ)) * |∑ b ∈ B, Real.cos (2 * Real.pi * (b.val : ℝ) * (x.val : ℝ) / (q : ℝ))| ≤
      ε :=
  (abs_sum_cos_div_card_le_bias B x).trans (hB.2 x hx)

/-! ### Elementary quantum gates: `R_y(θ)` and multi-qubit controlled gates -/

/-- The `2 × 2` matrix of rotation by angle `θ` about the `y`-axis on the Bloch sphere
(`main.tex`, L104–108):
`R_y(θ) = [[cos(θ/2), -sin(θ/2)], [sin(θ/2), cos(θ/2)]]`. -/
noncomputable def ryMatrix (θ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun y x =>
    match y, x with
    | false, false => (Real.cos (θ / 2) : ℂ)
    | false, true  => -(Real.sin (θ / 2) : ℂ)
    | true,  false => (Real.sin (θ / 2) : ℂ)
    | true,  true  => (Real.cos (θ / 2) : ℂ)

@[simp]
theorem ryMatrix_false_false (θ : ℝ) : ryMatrix θ false false = (Real.cos (θ / 2) : ℂ) := by rfl

@[simp]
theorem ryMatrix_false_true (θ : ℝ) : ryMatrix θ false true = -(Real.sin (θ / 2) : ℂ) := by rfl

@[simp]
theorem ryMatrix_true_false (θ : ℝ) : ryMatrix θ true false = (Real.sin (θ / 2) : ℂ) := by rfl

@[simp]
theorem ryMatrix_true_true (θ : ℝ) : ryMatrix θ true true = (Real.cos (θ / 2) : ℂ) := by rfl

theorem ryMatrix_zero : ryMatrix 0 = 1 := by
  ext y x
  cases y <;> cases x <;> simp

theorem ryMatrix_mul (θ₁ θ₂ : ℝ) : ryMatrix θ₁ * ryMatrix θ₂ = ryMatrix (θ₁ + θ₂) := by
  have hhalf : (θ₁ + θ₂) / 2 = θ₁ / 2 + θ₂ / 2 := by ring
  ext y x
  cases y <;> cases x <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, ryMatrix_false_false, ryMatrix_false_true,
      ryMatrix_true_false, ryMatrix_true_true, hhalf, Real.cos_add, Real.sin_add] <;>
    push_cast <;> ring

theorem ryMatrix_mem_unitaryGroup (θ : ℝ) : ryMatrix θ ∈ unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext y x
  have hcs : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  cases y <;> cases x <;>
    simp only [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_bool, Matrix.star_apply,
      ryMatrix_false_false, ryMatrix_false_true, ryMatrix_true_false, ryMatrix_true_true,
      Complex.star_def, map_neg, Complex.conj_ofReal, ↓reduceIte, Bool.false_eq_true,
      Bool.true_eq_false]
  · linear_combination hcs
  · ring
  · ring
  · linear_combination hcs

/-- The single-qubit `y`-axis rotation gate `R_y(θ) : Cslib.Quantum.Gate 1` (`main.tex`, L104). -/
noncomputable def ryGate (θ : ℝ) : Gate 1 :=
  ⟨(ryMatrix θ).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    submatrix_equiv_mem_unitary.mpr (ryMatrix_mem_unitaryGroup θ)⟩

theorem ryGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (ryGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x = ryMatrix θ (y 0) (x 0) := by
  rfl

@[simp]
theorem ryGate_zero : ryGate 0 = 1 := by
  apply Subtype.ext
  change (ryMatrix 0).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool) = 1
  rw [ryMatrix_zero, submatrix_one_equiv]

theorem ryGate_mul (θ₁ θ₂ : ℝ) : ryGate θ₁ * ryGate θ₂ = ryGate (θ₁ + θ₂) := by
  apply Subtype.ext
  change (ryMatrix θ₁).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool) *
      (ryMatrix θ₂).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool) =
    (ryMatrix (θ₁ + θ₂)).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool)
  rw [submatrix_mul_equiv, ryMatrix_mul]

/-- The single-qubit state `R_y(θ) |0⟩ = cos(θ/2)|0⟩ + sin(θ/2)|1⟩` (`main.tex`, L157). -/
theorem ryGate_eval_ket_false (θ : ℝ) (y : Fin 1 → Bool) :
    ((unitaryEquiv (ryGate θ)) (ket (fun _ : Fin 1 => false))).ofLp y =
      if y 0 then (Real.sin (θ / 2) : ℂ) else (Real.cos (θ / 2) : ℂ) := by
  simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ryGate_apply]
  cases y 0 <;> simp

/-- Multi-qubit controlled single-qubit gate on `n + 1` qubits (`main.tex`, L108, Fig. 1b):
wires `0, …, n - 1` are controls matching pattern `c : Fin n → Bool` (`false` = `|0⟩` open dot,
`true` = `|1⟩` filled dot), and wire `n` (`Fin.last n`) is the target on which `V` acts. -/
noncomputable def multiControlled {n : ℕ} (c : Fin n → Bool) (V : Gate 1) : Gate (n + 1) :=
  ⟨Matrix.of fun y x =>
      if (fun k : Fin n => y (Fin.castSucc k)) = (fun k : Fin n => x (Fin.castSucc k)) then
        if (fun k : Fin n => x (Fin.castSucc k)) = c then
          (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
            (fun _ => y (Fin.last n)) (fun _ => x (Fin.last n))
        else if y (Fin.last n) = x (Fin.last n) then 1 else 0
      else 0, by
    let vMat : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ := V
    rw [Matrix.mem_unitaryGroup_iff]
    have hV : vMat * star vMat = 1 := Matrix.mem_unitaryGroup_iff.mp V.2
    have hunit (a b : Bool) :
        vMat (fun _ => a) (fun _ => true) * star (vMat (fun _ => b) (fun _ => true)) +
          vMat (fun _ => a) (fun _ => false) * star (vMat (fun _ => b) (fun _ => false)) =
          if a = b then 1 else 0 := by
      have h1 := congrFun (congrFun hV (fun _ => a)) (fun _ => b)
      rw [Matrix.mul_apply, Matrix.one_apply] at h1
      simp only [Matrix.star_apply] at h1
      have heq1 : ((fun _ : Fin 1 => a) = fun _ => b) ↔ a = b :=
        ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
      let eqv1 : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
      have hsum1 : (∑ z : Fin 1 → Bool,
          vMat (fun _ => a) z * star (vMat (fun _ => b) z)) =
          vMat (fun _ => a) (fun _ => true) * star (vMat (fun _ => b) (fun _ => true)) +
            vMat (fun _ => a) (fun _ => false) * star (vMat (fun _ => b) (fun _ => false)) := by
        rw [← Fintype.sum_equiv eqv1
          (fun t => vMat (fun _ => a) (fun _ => t) * star (vMat (fun _ => b) (fun _ => t))) _
          (fun _ => rfl), Fintype.sum_bool]
      rw [← hsum1]
      exact h1.trans (if_congr heq1 rfl rfl)
    let splitLast : (Fin (n + 1) → Bool) ≃ (Fin n → Bool) × Bool :=
      { toFun := fun z => (fun k => z (Fin.castSucc k), z (Fin.last n))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun z => by
          funext i
          refine Fin.lastCases ?_ (fun k => ?_) i
          · simp
          · simp
        right_inv := fun p => by
          ext k
          · simp
          · simp }
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    set yCtrl : Fin n → Bool := fun k => y (Fin.castSucc k)
    set xCtrl : Fin n → Bool := fun k => x (Fin.castSucc k)
    have hsum : (∑ z : Fin (n + 1) → Bool,
        (if yCtrl = (fun k => z (Fin.castSucc k)) then
          if (fun k => z (Fin.castSucc k)) = c then
            vMat (fun _ => y (Fin.last n)) (fun _ => z (Fin.last n))
          else if y (Fin.last n) = z (Fin.last n) then 1 else 0
        else 0) *
        star (if xCtrl = (fun k => z (Fin.castSucc k)) then
          if (fun k => z (Fin.castSucc k)) = c then
            vMat (fun _ => x (Fin.last n)) (fun _ => z (Fin.last n))
          else if x (Fin.last n) = z (Fin.last n) then 1 else 0
        else 0)) =
        ∑ p : (Fin n → Bool) × Bool,
          (if yCtrl = p.1 then
            if p.1 = c then vMat (fun _ => y (Fin.last n)) (fun _ => p.2)
            else if y (Fin.last n) = p.2 then 1 else 0
          else 0) *
          star (if xCtrl = p.1 then
            if p.1 = c then vMat (fun _ => x (Fin.last n)) (fun _ => p.2)
            else if x (Fin.last n) = p.2 then 1 else 0
          else 0) :=
      Fintype.sum_equiv splitLast _ _ (fun _ => rfl)
    change (∑ z : Fin (n + 1) → Bool,
        (if yCtrl = (fun k => z (Fin.castSucc k)) then
          if (fun k => z (Fin.castSucc k)) = c then
            vMat (fun _ => y (Fin.last n)) (fun _ => z (Fin.last n))
          else if y (Fin.last n) = z (Fin.last n) then 1 else 0
        else 0) *
        star (if xCtrl = (fun k => z (Fin.castSucc k)) then
          if (fun k => z (Fin.castSucc k)) = c then
            vMat (fun _ => x (Fin.last n)) (fun _ => z (Fin.last n))
          else if x (Fin.last n) = z (Fin.last n) then 1 else 0
        else 0)) = _
    rw [hsum, Fintype.sum_prod_type]
    have hcollapse : ∀ zCtrl : Fin n → Bool,
        (∑ b : Bool,
          (if yCtrl = zCtrl then
            if zCtrl = c then vMat (fun _ => y (Fin.last n)) (fun _ => b)
            else if y (Fin.last n) = b then 1 else 0
          else 0) *
          star (if xCtrl = zCtrl then
            if zCtrl = c then vMat (fun _ => x (Fin.last n)) (fun _ => b)
            else if x (Fin.last n) = b then 1 else 0
          else 0)) =
        if zCtrl = yCtrl then
          if xCtrl = yCtrl then if y (Fin.last n) = x (Fin.last n) then 1 else 0 else 0
        else 0 := by
      intro zCtrl
      by_cases hzy : zCtrl = yCtrl
      · rw [hzy]
        simp only [↓reduceIte]
        by_cases hxy : xCtrl = yCtrl
        · rw [hxy]
          simp only [↓reduceIte]
          by_cases hzc : yCtrl = c
          · simp only [hzc, ↓reduceIte, Fintype.sum_bool]
            exact hunit (y (Fin.last n)) (x (Fin.last n))
          · simp only [hzc, ↓reduceIte, Fintype.sum_bool]
            cases y (Fin.last n) <;> cases x (Fin.last n) <;> simp
        · simp [hxy]
      · simp [hzy, Ne.symm hzy]
    simp_rw [hcollapse]
    rw [Finset.sum_ite_eq' Finset.univ yCtrl]
    simp only [Finset.mem_univ, ↓reduceIte]
    have hyx : (y = x) ↔ (xCtrl = yCtrl ∧ y (Fin.last n) = x (Fin.last n)) := by
      constructor
      · intro h; subst h; exact ⟨rfl, rfl⟩
      · rintro ⟨hctrl, hlast⟩
        funext i
        refine Fin.lastCases hlast (fun k => ?_) i
        exact (congrFun hctrl k).symm
    rw [if_congr hyx rfl rfl]
    by_cases hxy : xCtrl = yCtrl <;> simp [hxy]⟩

theorem multiControlled_apply {n : ℕ} (c : Fin n → Bool) (V : Gate 1) (y x : Fin (n + 1) → Bool) :
    (multiControlled c V : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ) y x =
      if (fun k : Fin n => y (Fin.castSucc k)) = (fun k : Fin n => x (Fin.castSucc k)) then
        if (fun k : Fin n => x (Fin.castSucc k)) = c then
          (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
            (fun _ => y (Fin.last n)) (fun _ => x (Fin.last n))
        else if y (Fin.last n) = x (Fin.last n) then 1 else 0
      else 0 := by
  rfl

/-! ### Wire embeddings and circuit depth -/

/-- Embedding of a single-qubit wire into wire `k` of an `n`-qubit register. -/
def singleWireEmb {n : ℕ} (k : Fin n) : Fin 1 ↪ Fin n where
  toFun _ := k
  inj' a b _ := Subsingleton.elim a b

@[simp]
theorem singleWireEmb_apply {n : ℕ} (k : Fin n) (i : Fin 1) : singleWireEmb k i = k := by rfl

/-- Embedding of a two-qubit gate with control wire `Fin.castSucc k` and target wire `Fin.last n`
into an `(n + 1)`-qubit register. -/
def ctrlTargetEmb {n : ℕ} (k : Fin n) : Fin 2 ↪ Fin (n + 1) where
  toFun i := if i = 0 then Fin.castSucc k else Fin.last n
  inj' a b h := by
    fin_cases a <;> fin_cases b
    · rfl
    · exfalso; exact (Fin.castSucc_ne_last k) h
    · exfalso; exact (Fin.castSucc_ne_last k) h.symm
    · rfl

@[simp]
theorem ctrlTargetEmb_zero {n : ℕ} (k : Fin n) : ctrlTargetEmb k 0 = Fin.castSucc k := by rfl

@[simp]
theorem ctrlTargetEmb_one {n : ℕ} (k : Fin n) : ctrlTargetEmb k 1 = Fin.last n := by rfl

/-- Placing a single-qubit gate `V` on wire `k` of an `n`-qubit register. -/
def placeSingle {n : ℕ} (k : Fin n) (V : Gate 1) : PlacedGate n :=
  ⟨1, V, singleWireEmb k⟩

theorem placeSingle_sigma {n : ℕ} (k : Fin n) (V : Gate 1) :
    (⟨(placeSingle k V).arity, (placeSingle k V).gate⟩ : Σ m, Gate m) = ⟨1, V⟩ := by
  rfl

/-- Placing a two-qubit controlled gate `controlled V` with control wire `k` and target wire
`Fin.last n` on an `(n + 1)`-qubit register. -/
noncomputable def placeControlled {n : ℕ} (k : Fin n) (V : Gate 1) : PlacedGate (n + 1) :=
  ⟨2, Gate.controlled V, ctrlTargetEmb k⟩

/-- Placing a full-width gate `U : Gate n` on all `n` wires in order. -/
def placeAll {n : ℕ} (U : Gate n) : PlacedGate n :=
  ⟨n, U, Function.Embedding.refl (Fin n)⟩

theorem placeAll_matrix {n : ℕ} (U : Gate n) : (placeAll U).matrix = U := by
  apply Subtype.ext
  ext y x
  unfold placeAll PlacedGate.matrix
  rw [place_apply]
  have hall : ∀ j : Fin n, (¬∃ i : Fin n, Function.Embedding.refl (Fin n) i = j) → y j = x j :=
    fun j hj => False.elim (hj ⟨j, rfl⟩)
  split_ifs with h
  · rfl
  · exact False.elim (h hall)

theorem placeSingle_matrix_apply {n : ℕ} (k : Fin n) (V : Gate 1) (y x : Fin n → Bool) :
    ((placeSingle k V).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if ∀ j : Fin n, j ≠ k → y j = x j then
        (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y k) (fun _ => x k)
      else 0 := by
  unfold placeSingle PlacedGate.matrix
  rw [place_apply]
  have hcond : (∀ j : Fin n, (¬∃ i : Fin 1, singleWireEmb k i = j) → y j = x j) ↔
      (∀ j : Fin n, j ≠ k → y j = x j) := by
    refine forall_congr' fun j => imp_congr_left ?_
    constructor
    · intro h hne
      exact h ⟨0, hne.symm⟩
    · intro h ⟨i, hi⟩
      rw [singleWireEmb_apply] at hi
      exact h hi.symm
  by_cases h : ∀ j : Fin n, j ≠ k → y j = x j
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hcond.mpr h)),
      ite_eq_left_of_eq_true _ _ (eq_true h)]
    rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hcond.mp h)),
      ite_eq_right_of_eq_false _ _ (eq_false h)]

theorem placeControlled_matrix_apply {n : ℕ} (k : Fin n) (V : Gate 1)
    (y x : Fin (n + 1) → Bool) :
    ((placeControlled k V).matrix : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ) y x =
      if (fun j : Fin n => y (Fin.castSucc j)) = (fun j : Fin n => x (Fin.castSucc j)) then
        if x (Fin.castSucc k) then
          (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
            (fun _ => y (Fin.last n)) (fun _ => x (Fin.last n))
        else if y (Fin.last n) = x (Fin.last n) then 1 else 0
      else 0 := by
  unfold placeControlled PlacedGate.matrix
  rw [place_apply, Gate.controlled_apply]
  simp only [Function.comp_apply, ctrlTargetEmb_zero, ctrlTargetEmb_one]
  by_cases hctrl : (fun j : Fin n => y (Fin.castSucc j)) = (fun j : Fin n => x (Fin.castSucc j))
  · have h1 : ∀ j : Fin (n + 1), (¬∃ i : Fin 2, ctrlTargetEmb k i = j) → y j = x j := by
      intro j
      refine Fin.lastCases ?_ (fun m _ => congrFun hctrl m) j
      intro hj
      exact False.elim (hj ⟨1, ctrlTargetEmb_one k⟩)
    have hk : y (Fin.castSucc k) = x (Fin.castSucc k) := congrFun hctrl k
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true hk),
      ite_eq_left_of_eq_true _ _ (eq_true hctrl)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hctrl)]
    by_cases h1 : ∀ j : Fin (n + 1), (¬∃ i : Fin 2, ctrlTargetEmb k i = j) → y j = x j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
      have hnk : y (Fin.castSucc k) ≠ x (Fin.castSucc k) := by
        intro hk
        apply hctrl
        funext m
        by_cases hmk : m = k
        · subst hmk; exact hk
        · apply h1 (Fin.castSucc m)
          rintro ⟨i, hi⟩
          fin_cases i
          · exact hmk (Fin.castSucc_injective n (by simpa using hi.symm))
          · exact Fin.castSucc_ne_last m (by simpa using hi.symm)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnk)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]

/-- Execution-order per-wire ASAP depth: starting from layer assignment `d`, executing gate `g`
places `g` at layer `1 + max_{i} d (g.wires i)` on every wire touched by `g`. -/
def wireDepthStep {n : ℕ} (d : Fin n → ℕ) (g : PlacedGate n) : Fin n → ℕ :=
  let layer := (Finset.univ.sup fun i : Fin g.arity => d (g.wires i)) + 1
  fun w => if ∃ i : Fin g.arity, g.wires i = w then layer else d w

/-- Execution-order per-wire depth of a circuit `C : Circuit n`. -/
def circuitWireDepth {n : ℕ} (C : Circuit n) : Fin n → ℕ :=
  C.foldl wireDepthStep (fun _ => 0)

/-- The **depth** of a quantum circuit `C : Circuit n`: the maximum per-wire ASAP layer depth,
which equals the minimum number of parallel disjoint-wire layers needed to execute `C`
(`main.tex`, L97). -/
def circuitDepth {n : ℕ} (C : Circuit n) : ℕ :=
  Finset.univ.sup (circuitWireDepth C)

theorem circuitDepth_nil (n : ℕ) : circuitDepth ([] : Circuit n) = 0 := by
  simp [circuitDepth, circuitWireDepth]

/-- Helper: folding single-qubit gates over a list of distinct wires sets each visited wire's depth
to `1` and leaves unvisited wires unchanged. -/
private theorem foldl_wireDepthStep_single {n : ℕ} (gs : List (Fin n × Gate 1))
    (hnd : (gs.map Prod.fst).Nodup) (d : Fin n → ℕ)
    (h0 : ∀ p ∈ gs, d p.1 = 0) :
    (gs.map fun p => placeSingle p.1 p.2).foldl wireDepthStep d =
      fun w => if w ∈ gs.map Prod.fst then 1 else d w := by
  induction gs generalizing d with
  | nil =>
      simp
  | cons p rest ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases hnd with ⟨hp_not_mem, hnd_rest⟩
      simp only [List.map_cons, List.foldl_cons]
      have hd_step : wireDepthStep d (placeSingle p.1 p.2) =
          fun w => if p.1 = w then 1 else d w := by
        funext w
        unfold wireDepthStep placeSingle
        simp only [singleWireEmb_apply, Finset.sup_const Finset.univ_nonempty,
          h0 p (List.mem_cons_self ..), zero_add, exists_const]
      rw [hd_step]
      have h0_rest : ∀ q ∈ rest, (fun w => if p.1 = w then 1 else d w) q.1 = 0 := by
        intro q hq
        have hne : p.1 ≠ q.1 := by
          intro heq
          exact hp_not_mem (heq ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
        simp [hne, h0 q (List.mem_cons_of_mem p hq)]
      rw [ih hnd_rest _ h0_rest]
      funext w
      by_cases hw : w ∈ rest.map Prod.fst
      · simp [hw]
      · by_cases hpw : w = p.1
        · simp [hpw]
        · simp [hw, hpw, Ne.symm hpw]

/-- A parallel layer applying one single-qubit gate to every wire of an `n`-qubit register
(`n ≥ 1`) has circuit depth `1`. -/
theorem circuitDepth_ofFn_single {n : ℕ} (hn : 0 < n) (G : Fin n → Gate 1) :
    circuitDepth (List.ofFn fun k : Fin n => placeSingle k (G k)) = 1 := by
  let gs : List (Fin n × Gate 1) := List.ofFn fun k : Fin n => (k, G k)
  have hmap : gs.map (fun p => placeSingle p.1 p.2) =
      List.ofFn fun k : Fin n => placeSingle k (G k) := by
    rw [List.map_ofFn]
    rfl
  have hfst : gs.map Prod.fst = List.finRange n := by
    rw [List.map_ofFn]
    exact List.ofFn_id n
  have hnd : (gs.map Prod.fst).Nodup := by
    rw [hfst]
    exact List.nodup_finRange n
  have hwd : circuitWireDepth (List.ofFn fun k : Fin n => placeSingle k (G k)) = fun _ => 1 := by
    unfold circuitWireDepth
    rw [← hmap, foldl_wireDepthStep_single gs hnd (fun _ => 0) (fun _ _ => rfl), hfst]
    funext w
    simp [List.mem_finRange]
  unfold circuitDepth
  rw [hwd]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Finset.sup_const Finset.univ_nonempty 1

/-! ### Quantum hashing collision resistance -/

/-- Two quantum states `ψ, ψ' ∈ Qubits n` are `ε`-orthogonal if `|⟨ψ | ψ'⟩| ≤ ε`
(`main.tex`, L140). -/
def IsEpsOrthogonal {n : ℕ} (ψ ψ' : Qubits n) (ε : ℝ) : Prop :=
  ‖inner ℂ ψ ψ'‖ ≤ ε

theorem isEpsOrthogonal_iff {n : ℕ} {ψ ψ' : Qubits n} {ε : ℝ} :
    IsEpsOrthogonal ψ ψ' ε ↔ ‖inner ℂ ψ ψ'‖ ≤ ε :=
  Iff.rfl

/-- A classical-quantum function `ψ : X → Qubits n` is `ε`-resistant (to collisions) if it outputs
unit quantum states and every pair of distinct inputs maps to `ε`-orthogonal states
(`main.tex`, L135–141). -/
def IsEpsResistant {X : Type*} {n : ℕ} (ψ : X → Qubits n) (ε : ℝ) : Prop :=
  (∀ x, ‖ψ x‖ = 1) ∧ ∀ x₁ x₂ : X, x₁ ≠ x₂ → IsEpsOrthogonal (ψ x₁) (ψ x₂) ε

theorem isEpsResistant_iff {X : Type*} {n : ℕ} {ψ : X → Qubits n} {ε : ℝ} :
    IsEpsResistant ψ ε ↔
      (∀ x, ‖ψ x‖ = 1) ∧ ∀ x₁ x₂ : X, x₁ ≠ x₂ → ‖inner ℂ (ψ x₁) (ψ x₂)‖ ≤ ε :=
  Iff.rfl

/-- Two quantum hash functions on the same input domain `X` are **equivalent in collision
resistance** if they have the exact same set of achievable collision-resistance parameters `ε`
(`main.tex`, L462, L479). -/
def CollisionResistanceEquiv {X : Type*} {n m : ℕ}
    (ψ₁ : X → Qubits n) (ψ₂ : X → Qubits m) : Prop :=
  ∀ ε : ℝ, IsEpsResistant ψ₁ ε ↔ IsEpsResistant ψ₂ ε

theorem collisionResistanceEquiv_iff {X : Type*} {n m : ℕ}
    {ψ₁ : X → Qubits n} {ψ₂ : X → Qubits m} :
    CollisionResistanceEquiv ψ₁ ψ₂ ↔ ∀ ε : ℝ, IsEpsResistant ψ₁ ε ↔ IsEpsResistant ψ₂ ε := by
  rfl

/-- If two unit-state quantum hash functions have identical pairwise inner-product moduli
`|⟨ψ₁(x₁) | ψ₁(x₂)⟩| = |⟨ψ₂(x₁) | ψ₂(x₂)⟩|`, then they are equivalent in collision resistance. -/
theorem collisionResistanceEquiv_of_norm_inner_eq {X : Type*} {n m : ℕ}
    {ψ₁ : X → Qubits n} {ψ₂ : X → Qubits m}
    (h₁ : ∀ x, ‖ψ₁ x‖ = 1) (h₂ : ∀ x, ‖ψ₂ x‖ = 1)
    (hinner : ∀ x₁ x₂ : X, ‖inner ℂ (ψ₁ x₁) (ψ₁ x₂)‖ = ‖inner ℂ (ψ₂ x₁) (ψ₂ x₂)‖) :
    CollisionResistanceEquiv ψ₁ ψ₂ := by
  intro ε
  simp only [IsEpsResistant, IsEpsOrthogonal, h₁, h₂, hinner]

end Papers.arxiv_2511_19292
