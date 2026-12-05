module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory D. Kahanamoku-Meyer, John Blue,
   Thiago Bergamaschi, Craig Gidney, Isaac L. Chuang, "A log-depth in-place quantum Fourier
   transform that rarely needs ancillas", arXiv:2505.00701, https://arxiv.org/abs/2505.00701.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00701.DraperAdders
public import Papers.arxiv_2505_00701.OptimisticCircuits
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2505_00701.CommutationLemma

/-!
# Weyl-Heisenberg Unitary 1-Design and Approximate Controlled Phase Gradients (Lemma 3)

This module formalizes the Weyl-Heisenberg 1-design `V(r₁, r₂) = X_{2^n}^{r₁} Z_{2^n}^{r₂}`
(Section 4, Equations 7–8 of `arXiv:2505.00701`), its QFT conjugation identity
`QFT · V(r₁, r₂)⁻¹ · QFT⁻¹ = V(r₂, -r₁)`, and **Lemma 3** (`lem:approxpg`, Appendix D):
the `0`-ancilla depth-`O(log(n / δ))` approximate controlled phase gradient circuit
approximating `|x⟩|z⟩ ↦ exp(2πi · x · z / 2^n) |x⟩|z⟩` to error `δ` in the operator norm.

## Main definitions

* `Papers.arxiv_2505_00701.weylXBig`, `weylZBig`, `weylOpBig`: big-endian Weyl-Heisenberg
  operators `X_{2^n}^{r₁}`, `Z_{2^n}^{r₂}`, and `V(r₁, r₂) = X_{2^n}^{r₁} Z_{2^n}^{r₂}`
  (Equation 7, `eq:weyl-pauli`).
* `Papers.arxiv_2505_00701.weylXLittle`, `weylZLittle`, `weylOpLittle`: little-endian
  Weyl-Heisenberg operators matching the output encoding of `qftBitRev n`.
* `Papers.arxiv_2505_00701.ctrlPhaseGradUnitary`: exact `2n`-qubit controlled phase gradient
  unitary `|x⟩|z⟩ ↦ exp(2πi · little(x) · big(z) / 2^n) |x⟩|z⟩`.
* `Papers.arxiv_2505_00701.approxCtrlPhaseGradCircuit`: depth-`m`, `ArityBounded 2`,
  `0`-ancilla truncated controlled phase gradient circuit (`≤ n * m` gates).

## Main results

* `Papers.arxiv_2505_00701.weylOpBig_ket`: Equation 7 (`eq:weyl-pauli`).
* `Papers.arxiv_2505_00701.qftBitRev_conj_weylOpBig_inv`: Equation 8 (`eq:weyl-conj`).
* `Papers.arxiv_2505_00701.weylOpBig_isUniformUnitaryOneDesign`: the uniform Weyl-Heisenberg
  family forms a unitary 1-design on `Qubits n`.
* `Papers.arxiv_2505_00701.approxCtrlPhaseGrad_norm_sub_le` and
  `Papers.arxiv_2505_00701.exists_approxCtrlPhaseGrad`: **Lemma 3** (`lem:approxpg`),
  operator-norm error `≤ 2π n / 2^m` and depth `≤ 4 + log₂(max 1 (n / δ))`.
-/

public section

namespace Papers.arxiv_2505_00701

open Matrix Finset Cslib.Quantum
open scoped Real

/-! ### Weyl-Heisenberg Operators, Equations 7–8, and Unitary 1-Design -/

section WeylHeisenberg

/-- Helper: modular phase equality `exp(2πi * a.val * b.val / 2^n)` depends only on `a * b` in
`ZMod (2^n)`. -/
private theorem exp_two_pi_I_zmod_mul {n : ℕ} (a b : ZMod (2 ^ n)) :
    Complex.exp (2 * π * Complex.I * (a.val : ℂ) * (b.val : ℂ) / ((2 ^ n : ℕ) : ℂ)) =
      Complex.exp (2 * π * Complex.I * ((a * b).val : ℂ) / ((2 ^ n : ℕ) : ℂ)) := by
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  have hval : (a * b).val = (a.val * b.val) % 2 ^ n := ZMod.val_mul a b
  have hdiv : a.val * b.val = (a * b).val + 2 ^ n * ((a.val * b.val) / 2 ^ n) := by
    rw [hval, Nat.mod_add_div]
  have hpow : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have heq : 2 * (π : ℂ) * Complex.I * (a.val : ℂ) * (b.val : ℂ) / ((2 ^ n : ℕ) : ℂ) =
      2 * (π : ℂ) * Complex.I * ((a * b).val : ℂ) / ((2 ^ n : ℕ) : ℂ) +
        2 * (π : ℂ) * Complex.I * (((a.val * b.val) / 2 ^ n : ℕ) : ℂ) := by
    have hcast : ((a.val : ℂ) * (b.val : ℂ)) =
        ((a * b).val : ℂ) + ((2 ^ n : ℕ) : ℂ) * (((a.val * b.val) / 2 ^ n : ℕ) : ℂ) := by
      exact_mod_cast hdiv
    field_simp [hpow]
    linear_combination hcast
  rw [heq, Complex.exp_add, exp_two_pi_I_nat, mul_one]

/-- Helper: modular phase equality `exp(2πi * (a + b).val * c.val / 2^n) = exp(2πi * a * c / 2^n)
* exp(2πi * b * c / 2^n)`. -/
private theorem exp_two_pi_I_zmod_add {n : ℕ} (a b c : ZMod (2 ^ n)) :
    Complex.exp (2 * π * Complex.I * ((a + b).val : ℂ) * (c.val : ℂ) / ((2 ^ n : ℕ) : ℂ)) =
      Complex.exp (2 * π * Complex.I * (a.val : ℂ) * (c.val : ℂ) / ((2 ^ n : ℕ) : ℂ)) *
        Complex.exp (2 * π * Complex.I * (b.val : ℂ) * (c.val : ℂ) / ((2 ^ n : ℕ) : ℂ)) := by
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  rw [← Complex.exp_add]
  have hval : (a + b).val = (a.val + b.val) % 2 ^ n := ZMod.val_add a b
  have hdiv : a.val + b.val = (a + b).val + 2 ^ n * ((a.val + b.val) / 2 ^ n) := by
    rw [hval, Nat.mod_add_div]
  have hpow : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have heq : 2 * (π : ℂ) * Complex.I * (a.val : ℂ) * (c.val : ℂ) / ((2 ^ n : ℕ) : ℂ) +
      2 * (π : ℂ) * Complex.I * (b.val : ℂ) * (c.val : ℂ) / ((2 ^ n : ℕ) : ℂ) =
    2 * (π : ℂ) * Complex.I * ((a + b).val : ℂ) * (c.val : ℂ) / ((2 ^ n : ℕ) : ℂ) +
      2 * (π : ℂ) * Complex.I * ((((a.val + b.val) / 2 ^ n) * c.val : ℕ) : ℂ) := by
    have hcast : ((a.val : ℂ) + (b.val : ℂ)) =
        ((a + b).val : ℂ) + ((2 ^ n : ℕ) : ℂ) * (((a.val + b.val) / 2 ^ n : ℕ) : ℂ) := by
      exact_mod_cast hdiv
    field_simp [hpow]
    push_cast at hcast ⊢
    linear_combination (c.val : ℂ) * hcast
  rw [heq, Complex.exp_add, exp_two_pi_I_nat, mul_one]

/-- Helper: `exp(2πi * (-a).val * c.val / 2^n) * exp(2πi * a.val * c.val / 2^n) = 1`. -/
private theorem exp_two_pi_I_zmod_neg_mul {n : ℕ} (a c : ZMod (2 ^ n)) :
    Complex.exp (2 * π * Complex.I * ((-a).val : ℂ) * (c.val : ℂ) / ((2 ^ n : ℕ) : ℂ)) *
      Complex.exp (2 * π * Complex.I * (a.val : ℂ) * (c.val : ℂ) / ((2 ^ n : ℕ) : ℂ)) = 1 := by
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  rw [← exp_two_pi_I_zmod_add (-a) a c, neg_add_cancel]
  simp

/-- Character orthogonality on `ZMod (2^n)`:
`∑ r : ZMod (2^n), exp(2πi · r.val · k.val / 2^n) = if k = 0 then 2^n else 0`. -/
private theorem sum_exp_two_pi_I_zmod {n : ℕ} (k : ZMod (2 ^ n)) :
    (∑ r : ZMod (2 ^ n),
        Complex.exp (2 * π * Complex.I * (r.val : ℂ) * (k.val : ℂ) / ((2 ^ n : ℕ) : ℂ))) =
      if k = 0 then ((2 ^ n : ℕ) : ℂ) else 0 := by
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  by_cases hk : k = 0
  · subst hk
    simp [ZMod.card]
  · rw [ite_eq_right hk]
    set S : ℂ := ∑ r : ZMod (2 ^ n),
      Complex.exp (2 * π * Complex.I * (r.val : ℂ) * (k.val : ℂ) / ((2 ^ n : ℕ) : ℂ))
    set ζ : ℂ := Complex.exp (2 * π * Complex.I * ((1 : ZMod (2 ^ n)).val : ℂ) *
      (k.val : ℂ) / ((2 ^ n : ℕ) : ℂ))
    have hshift : ζ * S = S := by
      simp only [S, Finset.mul_sum]
      have hterm : ∀ r : ZMod (2 ^ n),
          ζ * Complex.exp (2 * π * Complex.I * (r.val : ℂ) * (k.val : ℂ) / ((2 ^ n : ℕ) : ℂ)) =
            Complex.exp (2 * π * Complex.I * (((1 : ZMod (2 ^ n)) + r).val : ℂ) *
              (k.val : ℂ) / ((2 ^ n : ℕ) : ℂ)) :=
        fun r => (exp_two_pi_I_zmod_add 1 r k).symm
      simp_rw [hterm]
      exact Fintype.sum_equiv (Equiv.addLeft (1 : ZMod (2 ^ n))) _ _ fun _ => rfl
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      have hgt : 1 < 2 ^ n := by
        by_contra hle
        have h1eq : 2 ^ n = 1 := by
          have : 0 < 2 ^ n := by positivity
          omega
        have hkval := k.val_lt
        have hk0 : k.val = 0 := by omega
        exact hk ((ZMod.val_eq_zero k).mp hk0)
      have hone : (1 : ZMod (2 ^ n)).val = 1 := ZMod.val_one'' (by omega)
      have hkpos : 0 < k.val := Nat.pos_of_ne_zero fun h0 => hk ((ZMod.val_eq_zero k).mp h0)
      have hklt : k.val < 2 ^ n := k.val_lt
      simp only [ζ, hone, Nat.cast_one, mul_one] at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
      have hpow_ne : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
      have hrat : (k.val : ℂ) = (m : ℂ) * ((2 ^ n : ℕ) : ℂ) := by
        have h2 : (2 * (π : ℂ) * Complex.I) * ((k.val : ℂ) / ((2 ^ n : ℕ) : ℂ)) =
            (2 * (π : ℂ) * Complex.I) * (m : ℂ) := by
          calc (2 * (π : ℂ) * Complex.I) * ((k.val : ℂ) / ((2 ^ n : ℕ) : ℂ))
              = 2 * (π : ℂ) * Complex.I * (k.val : ℂ) / ((2 ^ n : ℕ) : ℂ) := by ring
            _ = (m : ℂ) * (2 * (π : ℂ) * Complex.I) := hm
            _ = (2 * (π : ℂ) * Complex.I) * (m : ℂ) := by ring
        have hmul_ne : 2 * (π : ℂ) * Complex.I ≠ 0 := by
          exact mul_ne_zero (mul_ne_zero two_ne_zero hpi_ne) hI_ne
        have hdiv := mul_left_cancel₀ hmul_ne h2
        rw [div_eq_iff hpow_ne] at hdiv
        exact hdiv
      have hre := congrArg Complex.re hrat
      simp only [Complex.natCast_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
        Complex.natCast_im, mul_zero, sub_zero] at hre
      have hm_int : (k.val : ℤ) = m * (2 ^ n : ℤ) := by exact_mod_cast hre
      have hm_gt : 0 < m := by nlinarith
      have hm_lt : m < 1 := by nlinarith
      omega
    have hmul0 : (ζ - 1) * S = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hζ_ne)

/-- Big-endian Weyl-Heisenberg shift operator `X_{2^n}^{r₁}`:
maps `|x⟩ ↦ |natToBitsBig n ((big(x) + r₁.val) % 2^n)⟩`. -/
noncomputable def weylXBig (n : ℕ) (r₁ : ZMod (2 ^ n)) : Gate n :=
  Gate.ofPerm ((bitsEquivZModBig n).trans ((Equiv.addRight r₁).trans (bitsEquivZModBig n).symm))

/-- Big-endian Weyl-Heisenberg phase operator `Z_{2^n}^{r₂}`:
diagonal unitary `diag(exp(2πi · r₂.val · big(x) / 2^n))`, implemented in depth 1 by
`draperConstPhaseLayer n r₂.val`. -/
noncomputable def weylZBig (n : ℕ) (r₂ : ZMod (2 ^ n)) : Gate n :=
  (draperConstPhaseLayer n r₂.val).matrix

/-- Big-endian Weyl-Heisenberg operator `V(r₁, r₂) = X_{2^n}^{r₁} Z_{2^n}^{r₂}`
(Section 4, Equation 7 of `arXiv:2505.00701`). -/
noncomputable def weylOpBig (n : ℕ) (r₁ r₂ : ZMod (2 ^ n)) : Gate n :=
  weylXBig n r₁ * weylZBig n r₂

/-- Little-endian Weyl-Heisenberg shift operator `X_{2^n}^{s₁}` matching the output register of
`qftBitRev n`. -/
noncomputable def weylXLittle (n : ℕ) (s₁ : ZMod (2 ^ n)) : Gate n :=
  Gate.ofPerm ((bitsEquivZModLittle n).trans
    ((Equiv.addRight s₁).trans (bitsEquivZModLittle n).symm))

/-- Little-endian Weyl-Heisenberg phase operator `Z_{2^n}^{s₂}` matching the output register of
`qftBitRev n`. -/
noncomputable def weylZLittle (n : ℕ) (s₂ : ZMod (2 ^ n)) : Gate n :=
  ((draperConstPhaseLayer n s₂.val).mapWires Fin.revPerm.toEmbedding).matrix

/-- Little-endian Weyl-Heisenberg operator `V_little(s₁, s₂) = X_{2^n}^{s₁} Z_{2^n}^{s₂}`. -/
noncomputable def weylOpLittle (n : ℕ) (s₁ s₂ : ZMod (2 ^ n)) : Gate n :=
  weylXLittle n s₁ * weylZLittle n s₂

theorem weylXBig_apply (n : ℕ) (r₁ : ZMod (2 ^ n)) (y x : Fin n → Bool) :
    (weylXBig n r₁ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if bitsEquivZModBig n y = bitsEquivZModBig n x + r₁ then 1 else 0 := by
  unfold weylXBig
  rw [Gate.ofPerm_apply]
  have hiff : y = (bitsEquivZModBig n).symm (bitsEquivZModBig n x + r₁) ↔
      bitsEquivZModBig n y = bitsEquivZModBig n x + r₁ :=
    (bitsEquivZModBig n).eq_symm_apply
  simp only [Equiv.trans_apply, Equiv.coe_addRight, hiff]

theorem weylZBig_apply (n : ℕ) (r₂ : ZMod (2 ^ n)) (y x : Fin n → Bool) :
    (weylZBig n r₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = x then
        Complex.exp (2 * π * Complex.I * (r₂.val : ℂ) * (bitsToNatBig x : ℂ) / ((2 ^ n : ℕ) : ℂ))
      else 0 :=
  matrix_draperConstPhaseLayer_apply n r₂.val y x

theorem weylOpBig_apply (n : ℕ) (r₁ r₂ : ZMod (2 ^ n)) (y x : Fin n → Bool) :
    (weylOpBig n r₁ r₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if bitsEquivZModBig n y = bitsEquivZModBig n x + r₁ then
        Complex.exp (2 * π * Complex.I * (r₂.val : ℂ) * (bitsToNatBig x : ℂ) / ((2 ^ n : ℕ) : ℂ))
      else 0 := by
  unfold weylOpBig
  rw [Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_eq_single x]
  · rw [weylXBig_apply, weylZBig_apply, ite_eq_left rfl]; split_ifs <;> simp
  · intro z _ hzx; rw [weylZBig_apply, ite_eq_right hzx, mul_zero]
  · intro h; exact absurd (Finset.mem_univ x) h

theorem weylXLittle_apply (n : ℕ) (s₁ : ZMod (2 ^ n)) (y x : Fin n → Bool) :
    (weylXLittle n s₁ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if bitsEquivZModLittle n y = bitsEquivZModLittle n x + s₁ then 1 else 0 := by
  unfold weylXLittle
  rw [Gate.ofPerm_apply]
  have hiff : y = (bitsEquivZModLittle n).symm (bitsEquivZModLittle n x + s₁) ↔
      bitsEquivZModLittle n y = bitsEquivZModLittle n x + s₁ :=
    (bitsEquivZModLittle n).eq_symm_apply
  simp only [Equiv.trans_apply, Equiv.coe_addRight, hiff]

theorem weylZLittle_apply (n : ℕ) (s₂ : ZMod (2 ^ n)) (y x : Fin n → Bool) :
    (weylZLittle n s₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = x then
        Complex.exp (2 * π * Complex.I * (s₂.val : ℂ) * (bitsToNatLittle x : ℂ) /
          ((2 ^ n : ℕ) : ℂ))
      else 0 := by
  unfold weylZLittle
  rw [LayeredCircuit.matrix_mapWires, place_apply, matrix_draperConstPhaseLayer_apply]
  have hsurj : ∀ j : Fin n, (¬∃ i : Fin n, Fin.revPerm.toEmbedding i = j) → y j = x j :=
    fun j hj => absurd ⟨j.rev, by simp⟩ hj
  rw [ite_eq_left hsurj]
  have hiff : y ∘ Fin.revPerm.toEmbedding = x ∘ Fin.revPerm.toEmbedding ↔ y = x := by
    constructor
    · intro h; funext i; simpa using congrFun h i.rev
    · rintro rfl; rfl
  have hbig : bitsToNatBig (x ∘ Fin.revPerm.toEmbedding) = bitsToNatLittle x :=
    bitsToNatBig_comp_rev x
  rw [hbig]
  by_cases hyx : y = x
  · subst hyx; simp
  · rw [ite_eq_right (fun h => hyx (hiff.mp h)), ite_eq_right hyx]

theorem weylOpLittle_apply (n : ℕ) (s₁ s₂ : ZMod (2 ^ n)) (y x : Fin n → Bool) :
    (weylOpLittle n s₁ s₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if bitsEquivZModLittle n y = bitsEquivZModLittle n x + s₁ then
        Complex.exp (2 * π * Complex.I * (s₂.val : ℂ) * (bitsToNatLittle x : ℂ) /
          ((2 ^ n : ℕ) : ℂ))
      else 0 := by
  unfold weylOpLittle
  rw [Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_eq_single x]
  · rw [weylXLittle_apply, weylZLittle_apply, ite_eq_left rfl]; split_ifs <;> simp
  · intro z _ hzx; rw [weylZLittle_apply, ite_eq_right hzx, mul_zero]
  · intro h; exact absurd (Finset.mem_univ x) h

/-- **Equation 7 (`eq:weyl-pauli`)**: explicit action of `V(r₁, r₂) = X_{2^n}^{r₁} Z_{2^n}^{r₂}`
on computational basis state `|x⟩`:
`V(r₁, r₂) |x⟩ = exp(2πi · r₂ · x / 2^n) |(x + r₁) mod 2^n⟩`. -/
theorem weylOpBig_ket (n : ℕ) (r₁ r₂ : ZMod (2 ^ n)) (x : Fin n → Bool) :
    unitaryEquiv (weylOpBig n r₁ r₂) (ket x) =
      Complex.exp (2 * π * Complex.I * (r₂.val : ℂ) * (bitsToNatBig x : ℂ) / ((2 ^ n : ℕ) : ℂ)) •
        ket ((bitsEquivZModBig n).symm (bitsEquivZModBig n x + r₁)) := by
  ext y
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  simp only [ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    weylOpBig_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  have hiff : bitsEquivZModBig n y = bitsEquivZModBig n x + r₁ ↔
      y = (bitsEquivZModBig n).symm (bitsEquivZModBig n x + r₁) :=
    (bitsEquivZModBig n).eq_symm_apply.symm
  by_cases h : y = (bitsEquivZModBig n).symm (bitsEquivZModBig n x + r₁)
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]

/-- **Equation 8 (`eq:weyl-conj`)**: conjugating `V(r₁, r₂)⁻¹` by the bit-reversed QFT exchanges
its arguments with a sign flip:
`qftBitRev n * (weylOpBig n r₁ r₂)⁻¹ * (qftBitRev n)⁻¹ = weylOpLittle n r₂ (-r₁)`. -/
theorem qftBitRev_conj_weylOpBig_inv (n : ℕ) (r₁ r₂ : ZMod (2 ^ n)) :
    qftBitRev n * (weylOpBig n r₁ r₂)⁻¹ * (qftBitRev n)⁻¹ = weylOpLittle n r₂ (-r₁) := by
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  suffices h : weylOpLittle n r₂ (-r₁) * qftBitRev n * weylOpBig n r₁ r₂ = qftBitRev n by
    calc qftBitRev n * (weylOpBig n r₁ r₂)⁻¹ * (qftBitRev n)⁻¹
        = (weylOpLittle n r₂ (-r₁) * qftBitRev n * weylOpBig n r₁ r₂) *
            (weylOpBig n r₁ r₂)⁻¹ * (qftBitRev n)⁻¹ := by rw [h]
      _ = weylOpLittle n r₂ (-r₁) := by group
  apply Subtype.ext; ext y x
  let x' : Fin n → Bool := (bitsEquivZModBig n).symm (bitsEquivZModBig n x + r₁)
  let y' : Fin n → Bool := (bitsEquivZModLittle n).symm (bitsEquivZModLittle n y - r₂)
  have hx' : bitsEquivZModBig n x' = bitsEquivZModBig n x + r₁ :=
    (bitsEquivZModBig n).apply_symm_apply _
  have hy' : bitsEquivZModLittle n y' = bitsEquivZModLittle n y - r₂ :=
    (bitsEquivZModLittle n).apply_symm_apply _
  have hLHS : ((weylOpLittle n r₂ (-r₁) * qftBitRev n * weylOpBig n r₁ r₂ :
        unitaryGroup _ ℂ) : Matrix _ _ ℂ) y x =
      Complex.exp (2 * π * Complex.I * ((-r₁).val : ℂ) * (bitsToNatLittle y' : ℂ) /
          ((2 ^ n : ℕ) : ℂ)) *
        (qftBitRev n : Matrix _ _ ℂ) y' x' *
        Complex.exp (2 * π * Complex.I * (r₂.val : ℂ) * (bitsToNatBig x : ℂ) /
          ((2 ^ n : ℕ) : ℂ)) := by
    simp only [Submonoid.coe_mul, Matrix.mul_apply]
    rw [Finset.sum_eq_single x']
    · rw [Finset.sum_eq_single y']
      · rw [weylOpLittle_apply, weylOpBig_apply, hy', hx', sub_add_cancel,
          ite_eq_left rfl, ite_eq_left rfl]
      · intro w _ hwy'
        rw [weylOpLittle_apply]
        have hne : bitsEquivZModLittle n y ≠ bitsEquivZModLittle n w + r₂ := by
          intro heq
          apply hwy'
          apply (bitsEquivZModLittle n).injective
          rw [hy', heq, add_sub_cancel_right]
        rw [ite_eq_right hne, zero_mul]
      · intro h; exact absurd (Finset.mem_univ y') h
    · intro z _ hzx'
      rw [weylOpBig_apply]
      have hne : bitsEquivZModBig n z ≠ bitsEquivZModBig n x + r₁ := by
        intro heq
        apply hzx'
        apply (bitsEquivZModBig n).injective
        rw [hx', heq]
      rw [ite_eq_right hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ x') h
  rw [hLHS, qftBitRev_apply, qftBitRev_apply]
  rw [← bitsEquivZModLittle_val y', ← bitsEquivZModBig_val x', ← bitsEquivZModBig_val x,
    ← bitsEquivZModLittle_val y, hx', hy']
  set X : ZMod (2 ^ n) := bitsEquivZModBig n x
  set Y : ZMod (2 ^ n) := bitsEquivZModLittle n y
  have h1 : Complex.exp (2 * π * Complex.I * ((-r₁).val : ℂ) * ((Y - r₂).val : ℂ) /
        ((2 ^ n : ℕ) : ℂ)) *
      (Complex.exp (2 * π * Complex.I * ((X + r₁).val : ℂ) * ((Y - r₂).val : ℂ) /
          ((2 ^ n : ℕ) : ℂ)) / (Real.sqrt ((2 ^ n : ℕ) : ℝ) : ℂ)) *
      Complex.exp (2 * π * Complex.I * (r₂.val : ℂ) * (X.val : ℂ) / ((2 ^ n : ℕ) : ℂ)) =
    (Complex.exp (2 * π * Complex.I * ((-r₁).val : ℂ) * ((Y - r₂).val : ℂ) / ((2 ^ n : ℕ) : ℂ)) *
      Complex.exp (2 * π * Complex.I * ((X + r₁).val : ℂ) * ((Y - r₂).val : ℂ) /
        ((2 ^ n : ℕ) : ℂ)) *
      Complex.exp (2 * π * Complex.I * (r₂.val : ℂ) * (X.val : ℂ) / ((2 ^ n : ℕ) : ℂ))) /
      (Real.sqrt ((2 ^ n : ℕ) : ℝ) : ℂ) := by ring
  rw [h1]
  congr 1
  rw [← exp_two_pi_I_zmod_add (-r₁) (X + r₁) (Y - r₂), show -r₁ + (X + r₁) = X by ring]
  rw [show 2 * (π : ℂ) * Complex.I * (r₂.val : ℂ) * (X.val : ℂ) / ((2 ^ n : ℕ) : ℂ) =
      2 * (π : ℂ) * Complex.I * (X.val : ℂ) * (r₂.val : ℂ) / ((2 ^ n : ℕ) : ℂ) by ring]
  rw [show 2 * (π : ℂ) * Complex.I * (X.val : ℂ) * ((Y - r₂).val : ℂ) / ((2 ^ n : ℕ) : ℂ) =
      2 * (π : ℂ) * Complex.I * ((Y - r₂).val : ℂ) * (X.val : ℂ) / ((2 ^ n : ℕ) : ℂ) by ring]
  rw [show 2 * (π : ℂ) * Complex.I * (X.val : ℂ) * (r₂.val : ℂ) / ((2 ^ n : ℕ) : ℂ) =
      2 * (π : ℂ) * Complex.I * (r₂.val : ℂ) * (X.val : ℂ) / ((2 ^ n : ℕ) : ℂ) by ring]
  rw [← exp_two_pi_I_zmod_add (Y - r₂) r₂ X, sub_add_cancel]
  congr 1; ring

/-- Action of `(weylOpBig n r₁ r₂)⁻¹` on computational basis state `|v⟩`. -/
private theorem weylOpBig_symm_ket (n : ℕ) (r₁ r₂ : ZMod (2 ^ n)) (v : Fin n → Bool) :
    (unitaryEquiv (weylOpBig n r₁ r₂)).symm (ket v) =
      Complex.exp (2 * π * Complex.I * ((-r₂).val : ℂ) *
          (bitsToNatBig ((bitsEquivZModBig n).symm (bitsEquivZModBig n v - r₁)) : ℂ) /
          ((2 ^ n : ℕ) : ℂ)) •
        ket ((bitsEquivZModBig n).symm (bitsEquivZModBig n v - r₁)) := by
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  apply (unitaryEquiv (weylOpBig n r₁ r₂)).injective
  rw [LinearIsometryEquiv.apply_symm_apply, map_smul, weylOpBig_ket, smul_smul]
  set w : Fin n → Bool := (bitsEquivZModBig n).symm (bitsEquivZModBig n v - r₁)
  have hw : bitsEquivZModBig n w = bitsEquivZModBig n v - r₁ :=
    (bitsEquivZModBig n).apply_symm_apply _
  rw [hw, sub_add_cancel, (bitsEquivZModBig n).symm_apply_apply]
  rw [← bitsEquivZModBig_val w]
  rw [exp_two_pi_I_zmod_neg_mul r₂ (bitsEquivZModBig n w), one_smul]

/-- Coordinate formula for `weylOpBig n r₁ r₂` applied to an arbitrary state `φ`. -/
private theorem weylOpBig_eval_ofLp (n : ℕ) (r₁ r₂ : ZMod (2 ^ n)) (φ : Qubits n)
    (u : Fin n → Bool) :
    (unitaryEquiv (weylOpBig n r₁ r₂) φ).ofLp u =
      Complex.exp (2 * π * Complex.I * (r₂.val : ℂ) *
          (bitsToNatBig ((bitsEquivZModBig n).symm (bitsEquivZModBig n u - r₁)) : ℂ) /
          ((2 ^ n : ℕ) : ℂ)) *
        φ.ofLp ((bitsEquivZModBig n).symm (bitsEquivZModBig n u - r₁)) := by
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  set w : Fin n → Bool := (bitsEquivZModBig n).symm (bitsEquivZModBig n u - r₁)
  have hw : bitsEquivZModBig n w = bitsEquivZModBig n u - r₁ :=
    (bitsEquivZModBig n).apply_symm_apply _
  rw [Finset.sum_eq_single w]
  · rw [weylOpBig_apply, hw, sub_add_cancel, ite_eq_left rfl]
  · intro z _ hzw
    rw [weylOpBig_apply]
    have hne : bitsEquivZModBig n u ≠ bitsEquivZModBig n z + r₁ := by
      intro heq
      apply hzw
      apply (bitsEquivZModBig n).injective
      rw [hw, heq, add_sub_cancel_right]
    rw [ite_eq_right hne, zero_mul]
  · intro h; exact absurd (Finset.mem_univ w) h

/-- Basis expansion of a state `ψ : Qubits n` in computational basis states `ket v`. -/
private theorem qubits_eq_sum_ket (n : ℕ) (ψ : Qubits n) :
    ψ = ∑ v : Fin n → Bool, ψ.ofLp v • ket v := by
  ext u
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single u]
  · simp [ket_apply]
  · intro v _ hvu; simp [ket_apply, Ne.symm hvu]
  · intro h; exact absurd (Finset.mem_univ u) h

/-- Trace of a linear operator on `Qubits n` as the sum of diagonal computational-basis entries. -/
private theorem trace_qubits_eq_sum_ket (n : ℕ) (A : Qubits n →ₗ[ℂ] Qubits n) :
    LinearMap.trace ℂ (Qubits n) A = ∑ w : Fin n → Bool, (A (ket w)).ofLp w := by
  let b : OrthonormalBasis (Fin n → Bool) ℂ (Qubits n) :=
    EuclideanSpace.basisFun (Fin n → Bool) ℂ
  have hb : ∀ w : Fin n → Bool, b w = ket w := fun w => by
    ext j
    simp [b, EuclideanSpace.basisFun_apply, ket_apply, eq_comm]
  rw [LinearMap.trace_eq_sum_inner A b]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [hb w, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single w]
  · simp [ket_apply]
  · intro j _ hjw; simp [ket_apply, hjw]
  · intro h; exact absurd (Finset.mem_univ w) h

/-- Dimension of `Qubits n` over `ℂ` is `2^n`. -/
private theorem finrank_qubits (n : ℕ) : Module.finrank ℂ (Qubits n) = 2 ^ n := by
  rw [finrank_euclideanSpace]
  simp [Fintype.card_bool, Fintype.card_fin]

/-- The uniform Weyl-Heisenberg family `{V(r₁, r₂)}_{(r₁, r₂) ∈ ZMod(2^n)²}` forms a unitary
1-design on `Qubits n` (Section 4 of `arXiv:2505.00701`). -/
theorem weylOpBig_isUniformUnitaryOneDesign (n : ℕ) :
    IsUniformUnitaryOneDesign
      (fun p : ZMod (2 ^ n) × ZMod (2 ^ n) => unitaryEquiv (weylOpBig n p.1 p.2)) := by
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  rw [isUniformUnitaryOneDesign_iff]
  intro A
  have hket : ∀ v : Fin n → Bool,
      (((Fintype.card (ZMod (2 ^ n) × ZMod (2 ^ n)) : ℂ)⁻¹) •
          ∑ p : ZMod (2 ^ n) × ZMod (2 ^ n),
            ((unitaryEquiv (weylOpBig n p.1 p.2)).toLinearMap ∘ₗ A ∘ₗ
              (unitaryEquiv (weylOpBig n p.1 p.2)).symm.toLinearMap)) (ket v) =
        ((LinearMap.trace ℂ (Qubits n) A / (Module.finrank ℂ (Qubits n) : ℂ)) •
          (LinearMap.id : Qubits n →ₗ[ℂ] Qubits n)) (ket v) := by
    intro v
    ext u
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.id_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
      Finset.sum_apply]
    rw [Fintype.sum_prod_type]
    have hterm : ∀ r₁ r₂ : ZMod (2 ^ n),
        ((unitaryEquiv (weylOpBig n r₁ r₂)).toLinearMap
          (A ((unitaryEquiv (weylOpBig n r₁ r₂)).symm.toLinearMap (ket v)))).ofLp u =
        Complex.exp (2 * π * Complex.I * (r₂.val : ℂ) *
            ((bitsEquivZModBig n u - bitsEquivZModBig n v).val : ℂ) / ((2 ^ n : ℕ) : ℂ)) *
          (A (ket ((bitsEquivZModBig n).symm (bitsEquivZModBig n v - r₁)))).ofLp
            ((bitsEquivZModBig n).symm (bitsEquivZModBig n u - r₁)) := fun r₁ r₂ => by
      change (unitaryEquiv (weylOpBig n r₁ r₂)
        (A ((unitaryEquiv (weylOpBig n r₁ r₂)).symm (ket v)))).ofLp u = _
      rw [weylOpBig_eval_ofLp, weylOpBig_symm_ket, map_smul, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, ← mul_assoc]
      congr 1
      set a : ZMod (2 ^ n) := bitsEquivZModBig n u - r₁
      set b : ZMod (2 ^ n) := bitsEquivZModBig n v - r₁
      have ha : (bitsToNatBig ((bitsEquivZModBig n).symm a) : ℂ) = (a.val : ℂ) := by
        rw [← bitsEquivZModBig_val, (bitsEquivZModBig n).apply_symm_apply]
      have hb : (bitsToNatBig ((bitsEquivZModBig n).symm b) : ℂ) = (b.val : ℂ) := by
        rw [← bitsEquivZModBig_val, (bitsEquivZModBig n).apply_symm_apply]
      rw [ha, hb]
      have hneg : Complex.exp (2 * π * Complex.I * ((-r₂).val : ℂ) * (b.val : ℂ) /
            ((2 ^ n : ℕ) : ℂ)) =
          Complex.exp (2 * π * Complex.I * ((-b).val : ℂ) * (r₂.val : ℂ) /
            ((2 ^ n : ℕ) : ℂ)) := by
        rw [exp_two_pi_I_zmod_mul (-r₂) b, exp_two_pi_I_zmod_mul (-b) r₂]
        have hmul : (-r₂) * b = (-b) * r₂ := by ring
        rw [hmul]
      have hcomm1 : 2 * (π : ℂ) * Complex.I * (r₂.val : ℂ) * (a.val : ℂ) / ((2 ^ n : ℕ) : ℂ) =
          2 * (π : ℂ) * Complex.I * (a.val : ℂ) * (r₂.val : ℂ) / ((2 ^ n : ℕ) : ℂ) := by ring
      rw [hneg, hcomm1, ← exp_two_pi_I_zmod_add a (-b) r₂]
      have hab : a + -b = bitsEquivZModBig n u - bitsEquivZModBig n v := by
        simp only [a, b]; ring
      rw [hab]
      congr 1; ring
    simp_rw [hterm, ← Finset.sum_mul, sum_exp_two_pi_I_zmod]
    have hcard : (Fintype.card (ZMod (2 ^ n) × ZMod (2 ^ n)) : ℂ) =
        ((2 ^ n : ℕ) : ℂ) * ((2 ^ n : ℕ) : ℂ) := by
      rw [Fintype.card_prod, ZMod.card, Nat.cast_mul]
    rw [hcard, finrank_qubits, trace_qubits_eq_sum_ket, ket_apply]
    by_cases huv : u = v
    · subst huv
      rw [sub_self, ite_eq_left rfl, ite_eq_left rfl, mul_one, ← Finset.mul_sum]
      let e : ZMod (2 ^ n) ≃ (Fin n → Bool) :=
        (Equiv.subLeft (bitsEquivZModBig n u)).trans (bitsEquivZModBig n).symm
      have hsum : (∑ r₁ : ZMod (2 ^ n),
            (A (ket ((bitsEquivZModBig n).symm (bitsEquivZModBig n u - r₁)))).ofLp
              ((bitsEquivZModBig n).symm (bitsEquivZModBig n u - r₁))) =
          ∑ w : Fin n → Bool, (A (ket w)).ofLp w :=
        Fintype.sum_equiv e _ _ fun _ => rfl
      rw [hsum]
      have hpow : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
      field_simp [hpow]
    · have hsub_ne : bitsEquivZModBig n u - bitsEquivZModBig n v ≠ 0 := by
        intro h0
        exact huv ((bitsEquivZModBig n).injective (sub_eq_zero.mp h0))
      rw [ite_eq_right hsub_ne, ite_eq_right huv]
      simp
  apply LinearMap.ext
  intro ψ
  rw [qubits_eq_sum_ket n ψ, map_sum, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_smul, map_smul, hket v]

end WeylHeisenberg

/-! ### Lemma 3: Approximate Controlled Phase Gradients (`lem:approxpg`) -/

section ApproxCtrlPhaseGrad

/-- Exact `2n`-qubit controlled phase gradient unitary
`|x⟩|z⟩ ↦ exp(2πi · little(x) · big(z) / 2^n) |x⟩|z⟩`, implemented by
`draperQuantPhaseCircuit n n`. -/
noncomputable def ctrlPhaseGradUnitary (n : ℕ) : Gate (n + n) :=
  (draperQuantPhaseCircuit n n).matrix

/-- Exact diagonal matrix entries of `ctrlPhaseGradUnitary n`. -/
theorem ctrlPhaseGradUnitary_apply (n : ℕ) (y x : Fin (n + n) → Bool) :
    (ctrlPhaseGradUnitary n : Matrix (Fin (n + n) → Bool) (Fin (n + n) → Bool) ℂ) y x =
      if y = x then
        Complex.exp (2 * π * Complex.I *
          (bitsToNatLittle (fun i : Fin n => x (Fin.castAdd n i)) : ℂ) *
          (bitsToNatBig (fun j : Fin n => x (Fin.natAdd n j)) : ℂ) / ((2 ^ n : ℕ) : ℂ))
      else 0 :=
  matrix_draperQuantPhaseCircuit_apply n n y x

private theorem castAdd_ne_natAdd_pg {n : ℕ} (a b : Fin n) :
    Fin.castAdd n a ≠ Fin.natAdd n b := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

/-- Parallel layer `d` of `approxCtrlPhaseGradCircuit n m`: controlled-phase gates of angle
`π / 2^d` between qubit `a` of the first `n`-qubit register and qubit `a + d` of the second
`n`-qubit register (for all `a` with `a + d < n`). -/
noncomputable def approxCtrlPhaseGradLayer (n d : ℕ) : List (PlacedGate (n + n)) :=
  (List.finRange n).filterMap fun a =>
    if h : a.val + d < n then
      let b : Fin n := ⟨a.val + d, h⟩
      some
        { arity := 2
          gate := ctrlPhaseGate (π / ((2 ^ d : ℕ) : ℝ))
          wires := wirePair (Fin.castAdd n a) (Fin.natAdd n b) (castAdd_ne_natAdd_pg a b) }
    else none

private theorem approxCtrlPhaseGradLayer_valid (n d : ℕ) :
    IsParallelLayer (approxCtrlPhaseGradLayer n d) := by
  rw [isParallelLayer_iff]; unfold approxCtrlPhaseGradLayer
  refine List.pairwise_filterMap.mpr ?_
  refine (List.nodup_finRange n).imp fun {a₁ a₂} hne g₁ hg₁ g₂ hg₂ => ?_
  split_ifs at hg₁ with h₁
  · injection hg₁ with hg₁; subst hg₁
    split_ifs at hg₂ with h₂
    · injection hg₂ with hg₂; subst hg₂
      intro i j heq
      have hv := congrArg Fin.val heq
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, wirePair_zero, wirePair_one, Fin.val_castAdd,
          Fin.val_natAdd] at hv
      · exact hne (Fin.ext hv)
      · omega
      · omega
      · exact hne (Fin.ext (by omega))

/-- Depth-`m`, `ArityBounded 2`, `0`-ancilla truncated controlled phase gradient circuit of
**Lemma 3** (`lem:approxpg`, Appendix D of `arXiv:2505.00701`), keeping only controlled-phase
rotations of offset `d = b - a < m` (angles `π / 2^d` for `0 ≤ d < m`). -/
noncomputable def approxCtrlPhaseGradCircuit (n m : ℕ) : LayeredCircuit (n + n) where
  layers := (List.finRange m).map fun d => approxCtrlPhaseGradLayer n d.val
  valid := by
    intro L hL
    rw [List.mem_map] at hL
    obtain ⟨d, _, rfl⟩ := hL
    exact approxCtrlPhaseGradLayer_valid n d.val

/-- Depth of `approxCtrlPhaseGradCircuit n m` is `m`. -/
@[simp] theorem depth_approxCtrlPhaseGradCircuit (n m : ℕ) :
    (approxCtrlPhaseGradCircuit n m).depth = m := by
  simp [LayeredCircuit.depth_eq_length, approxCtrlPhaseGradCircuit]

/-- Gate count of `approxCtrlPhaseGradCircuit n m` is at most `n * m`. -/
theorem gateCount_approxCtrlPhaseGradCircuit_le (n m : ℕ) :
    (approxCtrlPhaseGradCircuit n m).gateCount ≤ n * m := by
  rw [LayeredCircuit.gateCount_eq_length, LayeredCircuit.toCircuit_eq_flatten]
  unfold approxCtrlPhaseGradCircuit
  rw [List.length_flatten, List.map_map]
  have hle : ∀ d : Fin m, (approxCtrlPhaseGradLayer n d.val).length ≤ n := fun d => by
    unfold approxCtrlPhaseGradLayer
    calc ((List.finRange n).filterMap _).length
        ≤ (List.finRange n).length := List.length_filterMap_le _ _
      _ = n := List.length_finRange
  calc ((List.finRange m).map (fun d : Fin m => (approxCtrlPhaseGradLayer n d.val).length)).sum
      ≤ ((List.finRange m).map fun _ : Fin m => n).sum :=
        List.sum_le_sum fun d _ => hle d
    _ = m * n := by
        rw [List.map_const', List.sum_replicate, smul_eq_mul, List.length_finRange]
    _ = n * m := mul_comm m n

/-- All gates in `approxCtrlPhaseGradCircuit n m` have arity at most `2`. -/
theorem arityBounded_approxCtrlPhaseGradCircuit (n m : ℕ) :
    (approxCtrlPhaseGradCircuit n m).ArityBounded 2 := by
  intro L hL g hg
  simp only [approxCtrlPhaseGradCircuit, List.mem_map] at hL
  obtain ⟨d, _, rfl⟩ := hL
  simp only [approxCtrlPhaseGradLayer, List.mem_filterMap] at hg
  obtain ⟨a, _, hg⟩ := hg
  split_ifs at hg with h
  · injection hg with hg; subst hg; exact le_rfl

/-- Exact diagonal phase angle of `approxCtrlPhaseGradCircuit n m` on basis state `x`. -/
noncomputable def approxCtrlPhaseGradAngle (n m : ℕ) (x : Fin (n + n) → Bool) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    if i.val ≤ j.val ∧ j.val < i.val + m ∧ x (Fin.castAdd n i) && x (Fin.natAdd n j) then
      π / ((2 ^ (j.val - i.val) : ℕ) : ℝ)
    else 0

/-- Tail angle dropped by `approxCtrlPhaseGradCircuit n m` on basis state `x`. -/
private noncomputable def approxCtrlPhaseGradTailAngle (n m : ℕ) (x : Fin (n + n) → Bool) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    if i.val + m ≤ j.val ∧ x (Fin.castAdd n i) && x (Fin.natAdd n j) then
      π / ((2 ^ (j.val - i.val) : ℕ) : ℝ)
    else 0

private theorem list_prod_exp {α : Type*} (l : List α) (f : α → ℂ) :
    (l.map fun z => Complex.exp (f z)).prod = Complex.exp (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, Complex.exp_add]

/-- Exact diagonal matrix entries of `approxCtrlPhaseGradCircuit n m`. -/
theorem matrix_approxCtrlPhaseGradCircuit_apply (n m : ℕ) (y x : Fin (n + n) → Bool) :
    ((approxCtrlPhaseGradCircuit n m).matrix : Matrix _ _ ℂ) y x =
      if y = x then
        Complex.exp (Complex.I * (approxCtrlPhaseGradAngle n m x : ℂ))
      else 0 := by
  let φ : PlacedGate (n + n) → (Fin (n + n) → Bool) → ℂ := fun g z =>
    (g.matrix : Matrix _ _ ℂ) z z
  have hdiag : ∀ g ∈ (approxCtrlPhaseGradCircuit n m).toCircuit, ∀ u v,
      (g.matrix : Matrix _ _ ℂ) u v = if u = v then φ g v else 0 := by
    intro g hg u v
    simp only [LayeredCircuit.toCircuit_eq_flatten, approxCtrlPhaseGradCircuit, List.mem_flatten,
      List.mem_map] at hg
    obtain ⟨L, ⟨d, _, rfl⟩, hg⟩ := hg
    simp only [approxCtrlPhaseGradLayer, List.mem_filterMap] at hg
    obtain ⟨a, _, hg⟩ := hg
    split_ifs at hg with h
    · injection hg with hg; subst hg
      change (place (wirePair (Fin.castAdd n a) (Fin.natAdd n ⟨a.val + d.val, h⟩) _)
        (ctrlPhaseGate (π / ((2 ^ d.val : ℕ) : ℝ))) : Matrix _ _ ℂ) u v = _
      rw [place_ctrlPhaseGate_apply]
      by_cases huv : u = v
      · subst huv
        rw [ite_eq_left rfl, ite_eq_left rfl]
        simp only [φ, PlacedGate.matrix, place_ctrlPhaseGate_apply, ↓reduceIte]
      · rw [ite_eq_right huv, ite_eq_right huv]
  rw [LayeredCircuit.matrix_eq_toCircuit, circuit_matrix_of_diagonal _ φ hdiag y x]
  by_cases hyx : y = x
  · subst hyx
    rw [ite_eq_left rfl, ite_eq_left rfl]
    -- Evaluate product of diagonal entries over all layers and gates.
    have hlayer : ∀ d : Fin m,
        ((approxCtrlPhaseGradLayer n d.val).map fun g => φ g y).prod =
          Complex.exp (Complex.I *
            ((∑ i : Fin n, if h : i.val + d.val < n then
                if y (Fin.castAdd n i) && y (Fin.natAdd n ⟨i.val + d.val, h⟩) then
                  π / ((2 ^ d.val : ℕ) : ℝ)
                else 0
              else 0 : ℝ) : ℂ)) := fun d => by
      have hgate : ∀ a : Fin n, ∀ h : a.val + d.val < n,
          φ { arity := 2
              gate := ctrlPhaseGate (π / ((2 ^ d.val : ℕ) : ℝ))
              wires := wirePair (Fin.castAdd n a) (Fin.natAdd n ⟨a.val + d.val, h⟩)
                (castAdd_ne_natAdd_pg a ⟨a.val + d.val, h⟩) } y =
            Complex.exp (Complex.I *
              ((if y (Fin.castAdd n a) && y (Fin.natAdd n ⟨a.val + d.val, h⟩) then
                  π / ((2 ^ d.val : ℕ) : ℝ)
                else 0 : ℝ) : ℂ)) := fun a h => by
        simp only [φ, PlacedGate.matrix, place_ctrlPhaseGate_apply, ↓reduceIte]
        cases hy1 : y (Fin.castAdd n a) <;> cases hy2 : y (Fin.natAdd n ⟨a.val + d.val, h⟩) <;>
          simp
      have hfm : ((approxCtrlPhaseGradLayer n d.val).map fun g => φ g y).prod =
          ((List.finRange n).map fun a =>
            Complex.exp (Complex.I *
              ((if h : a.val + d.val < n then
                  if y (Fin.castAdd n a) && y (Fin.natAdd n ⟨a.val + d.val, h⟩) then
                    π / ((2 ^ d.val : ℕ) : ℝ)
                  else 0
                else 0 : ℝ) : ℂ))).prod := by
        unfold approxCtrlPhaseGradLayer
        rw [List.map_filterMap]
        induction (List.finRange n) with
        | nil => simp
        | cons a t ih =>
          simp only [List.filterMap_cons, List.map_cons, List.prod_cons]
          by_cases h : a.val + d.val < n
          · rw [dite_eq_left h, dite_eq_left h]
            simp only [Option.map_some, List.prod_cons, hgate a h, ih]
          · rw [dite_eq_right h, dite_eq_right h]
            simp only [Option.map_none, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
            exact ih
      rw [hfm, list_prod_exp]
      congr 1
      have hsum : ((List.finRange n).map fun a : Fin n =>
            Complex.I *
              ((if h : a.val + d.val < n then
                  if y (Fin.castAdd n a) && y (Fin.natAdd n ⟨a.val + d.val, h⟩) then
                    π / ((2 ^ d.val : ℕ) : ℝ)
                  else 0
                else 0 : ℝ) : ℂ)).sum =
          ∑ a : Fin n, Complex.I *
            ((if h : a.val + d.val < n then
                if y (Fin.castAdd n a) && y (Fin.natAdd n ⟨a.val + d.val, h⟩) then
                  π / ((2 ^ d.val : ℕ) : ℝ)
                else 0
              else 0 : ℝ) : ℂ) := by
        rw [← Fin.sum_univ_def]
      rw [hsum, ← Finset.mul_sum, ← Complex.ofReal_sum]
    change ((approxCtrlPhaseGradCircuit n m).toCircuit.map fun g => φ g y).prod = _
    simp only [LayeredCircuit.toCircuit_eq_flatten, approxCtrlPhaseGradCircuit, List.map_flatten,
      List.prod_flatten, List.map_map, Function.comp_def, hlayer]
    rw [list_prod_exp]
    have hsum2 : ((List.finRange m).map fun d : Fin m =>
          Complex.I *
            ((∑ i : Fin n, if h : i.val + d.val < n then
                if y (Fin.castAdd n i) && y (Fin.natAdd n ⟨i.val + d.val, h⟩) then
                  π / ((2 ^ d.val : ℕ) : ℝ)
                else 0
              else 0 : ℝ) : ℂ)).sum =
        Complex.I * (approxCtrlPhaseGradAngle n m y : ℂ) := by
      rw [← Fin.sum_univ_def, ← Finset.mul_sum, ← Complex.ofReal_sum]
      congr 2
      rw [Finset.sum_comm]
      unfold approxCtrlPhaseGradAngle
      refine Finset.sum_congr rfl fun i _ => ?_
      symm
      have hfilt1 : (∑ j : Fin n,
            if i.val ≤ j.val ∧ j.val < i.val + m ∧
                y (Fin.castAdd n i) && y (Fin.natAdd n j) then
              π / ((2 ^ (j.val - i.val) : ℕ) : ℝ)
            else 0) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => i.val ≤ j.val ∧ j.val < i.val + m),
            (if y (Fin.castAdd n i) && y (Fin.natAdd n j) then
                π / ((2 ^ (j.val - i.val) : ℕ) : ℝ)
              else 0) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h1 : i.val ≤ j.val ∧ j.val < i.val + m
        · rw [ite_eq_left h1]
          by_cases h2 : y (Fin.castAdd n i) && y (Fin.natAdd n j)
          · rw [ite_eq_left ⟨h1.1, h1.2, h2⟩, ite_eq_left h2]
          · rw [ite_eq_right (fun hc => h2 hc.2.2), ite_eq_right h2]
        · rw [ite_eq_right h1, ite_eq_right (fun hc => h1 ⟨hc.1, hc.2.1⟩)]
      have hfilt2 : (∑ d : Fin m, if h : i.val + d.val < n then
              if y (Fin.castAdd n i) && y (Fin.natAdd n ⟨i.val + d.val, h⟩) then
                π / ((2 ^ d.val : ℕ) : ℝ)
              else 0
            else 0) =
          ∑ d ∈ Finset.univ.filter (fun d : Fin m => i.val + d.val < n),
            (if h : i.val + d.val < n then
              if y (Fin.castAdd n i) && y (Fin.natAdd n ⟨i.val + d.val, h⟩) then
                π / ((2 ^ d.val : ℕ) : ℝ)
              else 0
            else 0) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ => ?_
        by_cases h : i.val + d.val < n
        · rw [ite_eq_left h]
        · rw [dite_eq_right h, ite_eq_right h]
      have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin n => i.val ≤ j.val ∧ j.val < i.val + m),
            (if y (Fin.castAdd n i) && y (Fin.natAdd n j) then
                π / ((2 ^ (j.val - i.val) : ℕ) : ℝ)
              else 0) =
          ∑ d ∈ Finset.univ.filter (fun d : Fin m => i.val + d.val < n),
            (if h : i.val + d.val < n then
              if y (Fin.castAdd n i) && y (Fin.natAdd n ⟨i.val + d.val, h⟩) then
                π / ((2 ^ d.val : ℕ) : ℝ)
              else 0
            else 0) := by
        refine Finset.sum_bij (fun j hj => (⟨j.val - i.val, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega⟩ : Fin m))
          ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          have := j.isLt; omega
        · intro j₁ hj₁ j₂ hj₂ h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
          have hv := congrArg Fin.val h; dsimp at hv
          exact Fin.ext (by omega)
        · intro d hd
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
          refine ⟨⟨i.val + d.val, hd⟩, ?_, Fin.ext (by dsimp; omega)⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have := d.isLt; omega
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hcond : i.val + (j.val - i.val) < n := by have := j.isLt; omega
          rw [dite_eq_left hcond]
          have hjeq : (⟨i.val + (j.val - i.val), hcond⟩ : Fin n) = j :=
            Fin.ext (by dsimp; omega)
          rw [hjeq]
      rw [hfilt1, hfilt2, hbij]
    rw [hsum2]
  · rw [ite_eq_right hyx, ite_eq_right hyx]

/-- Exact factorization of the diagonal entry of `ctrlPhaseGradUnitary n` into the truncated
circuit's diagonal entry times `exp(I * tailAngle)`. -/
private theorem ctrlPhaseGrad_diag_eq_mul_tail (n m : ℕ) (x : Fin (n + n) → Bool) :
    (ctrlPhaseGradUnitary n : Matrix _ _ ℂ) x x =
      ((approxCtrlPhaseGradCircuit n m).matrix : Matrix _ _ ℂ) x x *
        Complex.exp (Complex.I * (approxCtrlPhaseGradTailAngle n m x : ℂ)) := by
  rw [ctrlPhaseGradUnitary_apply, matrix_approxCtrlPhaseGradCircuit_apply, ite_eq_left rfl,
    ite_eq_left rfl, ← Complex.exp_add]
  have hbitsL : (bitsToNatLittle (fun i : Fin n => x (Fin.castAdd n i)) : ℂ) =
      ∑ i : Fin n, if x (Fin.castAdd n i) then ((2 ^ i.val : ℕ) : ℂ) else 0 := by
    rw [bitsToNatLittle_eq_sum]; push_cast
    refine Finset.sum_congr rfl fun i _ => by cases x (Fin.castAdd n i) <;> simp
  have hbitsB : (bitsToNatBig (fun j : Fin n => x (Fin.natAdd n j)) : ℂ) =
      ∑ j : Fin n, if x (Fin.natAdd n j) then ((2 ^ (n - 1 - j.val) : ℕ) : ℂ) else 0 := by
    rw [bitsToNatBig_eq_sum]; push_cast
    refine Finset.sum_congr rfl fun j _ => by cases x (Fin.natAdd n j) <;> simp
  have hexpand : 2 * (π : ℂ) * Complex.I *
        (bitsToNatLittle (fun i : Fin n => x (Fin.castAdd n i)) : ℂ) *
        (bitsToNatBig (fun j : Fin n => x (Fin.natAdd n j)) : ℂ) / ((2 ^ n : ℕ) : ℂ) =
      ∑ i : Fin n, ∑ j : Fin n,
        if x (Fin.castAdd n i) && x (Fin.natAdd n j) then
          2 * (π : ℂ) * Complex.I * ((2 ^ i.val : ℕ) : ℂ) *
            ((2 ^ (n - 1 - j.val) : ℕ) : ℂ) / ((2 ^ n : ℕ) : ℂ)
        else 0 := by
    rw [hbitsL, hbitsB]
    have hmul : 2 * (π : ℂ) * Complex.I *
          (∑ i : Fin n, if x (Fin.castAdd n i) then ((2 ^ i.val : ℕ) : ℂ) else 0) *
          (∑ j : Fin n, if x (Fin.natAdd n j) then ((2 ^ (n - 1 - j.val) : ℕ) : ℂ) else 0) =
        ∑ i : Fin n, ∑ j : Fin n,
          2 * (π : ℂ) * Complex.I *
            (if x (Fin.castAdd n i) then ((2 ^ i.val : ℕ) : ℂ) else 0) *
            (if x (Fin.natAdd n j) then ((2 ^ (n - 1 - j.val) : ℕ) : ℂ) else 0) := by
      calc 2 * (π : ℂ) * Complex.I *
            (∑ i : Fin n, if x (Fin.castAdd n i) then ((2 ^ i.val : ℕ) : ℂ) else 0) *
            (∑ j : Fin n, if x (Fin.natAdd n j) then ((2 ^ (n - 1 - j.val) : ℕ) : ℂ) else 0)
          = (∑ i : Fin n, 2 * (π : ℂ) * Complex.I *
              (if x (Fin.castAdd n i) then ((2 ^ i.val : ℕ) : ℂ) else 0)) *
            (∑ j : Fin n, if x (Fin.natAdd n j) then ((2 ^ (n - 1 - j.val) : ℕ) : ℂ) else 0) := by
            conv_lhs => arg 1; rw [Finset.mul_sum]
        _ = ∑ i : Fin n, (2 * (π : ℂ) * Complex.I *
              (if x (Fin.castAdd n i) then ((2 ^ i.val : ℕ) : ℂ) else 0)) *
            (∑ j : Fin n, if x (Fin.natAdd n j) then ((2 ^ (n - 1 - j.val) : ℕ) : ℂ) else 0) :=
            Finset.sum_mul _ _ _
        _ = ∑ i : Fin n, ∑ j : Fin n,
            2 * (π : ℂ) * Complex.I *
              (if x (Fin.castAdd n i) then ((2 ^ i.val : ℕ) : ℂ) else 0) *
              (if x (Fin.natAdd n j) then ((2 ^ (n - 1 - j.val) : ℕ) : ℂ) else 0) :=
            Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    rw [hmul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases hx1 : x (Fin.castAdd n i) <;> cases hx2 : x (Fin.natAdd n j) <;> simp
  rw [hexpand, Complex.exp_sum]
  have hinner : ∀ i : Fin n,
      Complex.exp (∑ j : Fin n,
          if x (Fin.castAdd n i) && x (Fin.natAdd n j) then
            2 * (π : ℂ) * Complex.I * ((2 ^ i.val : ℕ) : ℂ) *
              ((2 ^ (n - 1 - j.val) : ℕ) : ℂ) / ((2 ^ n : ℕ) : ℂ)
          else 0) =
        Complex.exp (∑ j : Fin n,
          ((if i.val ≤ j.val ∧ j.val < i.val + m ∧ x (Fin.castAdd n i) && x (Fin.natAdd n j) then
              Complex.I * ((π / ((2 ^ (j.val - i.val) : ℕ) : ℝ) : ℝ) : ℂ)
            else 0) +
          (if i.val + m ≤ j.val ∧ x (Fin.castAdd n i) && x (Fin.natAdd n j) then
              Complex.I * ((π / ((2 ^ (j.val - i.val) : ℕ) : ℝ) : ℝ) : ℂ)
            else 0))) := fun i => by
    rw [Complex.exp_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hxb : x (Fin.castAdd n i) && x (Fin.natAdd n j)
    · rw [ite_eq_left hxb]
      by_cases hlt : j.val < i.val
      · have h1 : ¬(i.val ≤ j.val ∧ j.val < i.val + m ∧ true = true) := by omega
        have h2 : ¬(i.val + m ≤ j.val ∧ true = true) := by omega
        rw [hxb, ite_eq_right h1, ite_eq_right h2, add_zero, Complex.exp_zero]
        have hpow : ((2 ^ i.val : ℕ) : ℂ) * ((2 ^ (n - 1 - j.val) : ℕ) : ℂ) /
            ((2 ^ n : ℕ) : ℂ) = ((2 ^ (i.val - 1 - j.val) : ℕ) : ℂ) := by
          have hexp : i.val + (n - 1 - j.val) = n + (i.val - 1 - j.val) := by
            have := i.isLt; have := j.isLt; omega
          have hnat : 2 ^ i.val * 2 ^ (n - 1 - j.val) = 2 ^ n * 2 ^ (i.val - 1 - j.val) := by
            rw [← pow_add, ← pow_add, hexp]
          have hcast : ((2 ^ i.val : ℕ) : ℂ) * ((2 ^ (n - 1 - j.val) : ℕ) : ℂ) =
              ((2 ^ n : ℕ) : ℂ) * ((2 ^ (i.val - 1 - j.val) : ℕ) : ℂ) := by
            exact_mod_cast hnat
          have hne : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
          rw [hcast, mul_div_cancel_left₀ _ hne]
        have hang : 2 * (π : ℂ) * Complex.I * ((2 ^ i.val : ℕ) : ℂ) *
              ((2 ^ (n - 1 - j.val) : ℕ) : ℂ) / ((2 ^ n : ℕ) : ℂ) =
            2 * (π : ℂ) * Complex.I * ((2 ^ (i.val - 1 - j.val) : ℕ) : ℂ) := by
          calc 2 * (π : ℂ) * Complex.I * ((2 ^ i.val : ℕ) : ℂ) *
                ((2 ^ (n - 1 - j.val) : ℕ) : ℂ) / ((2 ^ n : ℕ) : ℂ)
              = 2 * (π : ℂ) * Complex.I *
                (((2 ^ i.val : ℕ) : ℂ) * ((2 ^ (n - 1 - j.val) : ℕ) : ℂ) /
                  ((2 ^ n : ℕ) : ℂ)) := by ring
            _ = 2 * (π : ℂ) * Complex.I * ((2 ^ (i.val - 1 - j.val) : ℕ) : ℂ) := by rw [hpow]
        rw [hang, exp_two_pi_I_nat]
      · have hle : i.val ≤ j.val := by omega
        have hang : 2 * (π : ℂ) * Complex.I * ((2 ^ i.val : ℕ) : ℂ) *
              ((2 ^ (n - 1 - j.val) : ℕ) : ℂ) / ((2 ^ n : ℕ) : ℂ) =
            Complex.I * ((π / ((2 ^ (j.val - i.val) : ℕ) : ℝ) : ℝ) : ℂ) := by
          push_cast
          have hne1 : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
          have hne2 : ((2 ^ (j.val - i.val) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
          have hnat : 2 * 2 ^ i.val * 2 ^ (n - 1 - j.val) * 2 ^ (j.val - i.val) = 2 ^ n := by
            have h1 : 1 + i.val + (n - 1 - j.val) + (j.val - i.val) = n := by
              have := j.isLt; omega
            calc 2 * 2 ^ i.val * 2 ^ (n - 1 - j.val) * 2 ^ (j.val - i.val)
                = 2 ^ 1 * 2 ^ i.val * 2 ^ (n - 1 - j.val) * 2 ^ (j.val - i.val) := by ring
              _ = 2 ^ (1 + i.val + (n - 1 - j.val) + (j.val - i.val)) := by
                  simp only [pow_add]
              _ = 2 ^ n := by rw [h1]
          have hcast : (2 : ℂ) * ((2 ^ i.val : ℕ) : ℂ) * ((2 ^ (n - 1 - j.val) : ℕ) : ℂ) *
              ((2 ^ (j.val - i.val) : ℕ) : ℂ) = ((2 ^ n : ℕ) : ℂ) := by
            exact_mod_cast hnat
          field_simp [hne1, hne2]
          push_cast at hcast ⊢
          exact hcast
        by_cases hm : j.val < i.val + m
        · have h1 : i.val ≤ j.val ∧ j.val < i.val + m ∧ true = true := ⟨hle, hm, rfl⟩
          have h2 : ¬(i.val + m ≤ j.val ∧ true = true) := by omega
          rw [hxb, ite_eq_left h1, ite_eq_right h2, add_zero, hang]
        · have h1 : ¬(i.val ≤ j.val ∧ j.val < i.val + m ∧ true = true) := by omega
          have h2 : i.val + m ≤ j.val ∧ true = true := ⟨by omega, rfl⟩
          rw [hxb, ite_eq_right h1, ite_eq_left h2, zero_add, hang]
    · rw [ite_eq_right hxb, ite_eq_right (fun hc => hxb hc.2.2), ite_eq_right (fun hc => hxb hc.2),
        add_zero]
  simp_rw [hinner, ← Complex.exp_sum, Finset.sum_add_distrib]
  congr 1
  unfold approxCtrlPhaseGradAngle approxCtrlPhaseGradTailAngle
  push_cast
  simp only [Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp

private theorem geom_sum_half_le_two (k : ℕ) :
    ∑ t ∈ Finset.range k, ((2 ^ t : ℕ) : ℝ)⁻¹ ≤ 2 := by
  have hid : ∀ k : ℕ, ∑ t ∈ Finset.range k, ((2 ^ t : ℕ) : ℝ)⁻¹ =
      2 - 2 * ((2 ^ k : ℕ) : ℝ)⁻¹ := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ, Nat.cast_mul, Nat.cast_ofNat, mul_inv]
      ring
  rw [hid k]
  have hnn : 0 ≤ 2 * ((2 ^ k : ℕ) : ℝ)⁻¹ := by positivity
  linarith

private theorem approxCtrlPhaseGradTailAngle_nonneg (n m : ℕ) (x : Fin (n + n) → Bool) :
    0 ≤ approxCtrlPhaseGradTailAngle n m x := by
  unfold approxCtrlPhaseGradTailAngle
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs <;> positivity

private theorem approxCtrlPhaseGradTailAngle_le (n m : ℕ) (x : Fin (n + n) → Bool) :
    approxCtrlPhaseGradTailAngle n m x ≤ 2 * π * (n : ℝ) / ((2 ^ m : ℕ) : ℝ) := by
  unfold approxCtrlPhaseGradTailAngle
  have hrow : ∀ i : Fin n,
      (∑ j : Fin n,
        if i.val + m ≤ j.val ∧ x (Fin.castAdd n i) && x (Fin.natAdd n j) then
          π / ((2 ^ (j.val - i.val) : ℕ) : ℝ)
        else 0) ≤ 2 * π / ((2 ^ m : ℕ) : ℝ) := fun i => by
    have hle1 : (∑ j : Fin n,
          if i.val + m ≤ j.val ∧ x (Fin.castAdd n i) && x (Fin.natAdd n j) then
            π / ((2 ^ (j.val - i.val) : ℕ) : ℝ)
          else 0) ≤
        ∑ j : Fin n, if i.val + m ≤ j.val then π / ((2 ^ (j.val - i.val) : ℕ) : ℝ) else 0 := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hA : i.val + m ≤ j.val
      · by_cases hB : x (Fin.castAdd n i) && x (Fin.natAdd n j)
        · rw [ite_eq_left ⟨hA, hB⟩, ite_eq_left hA]
        · rw [ite_eq_right (fun hc => hB hc.2), ite_eq_left hA]; positivity
      · rw [ite_eq_right (fun hc => hA hc.1), ite_eq_right hA]
    refine hle1.trans ?_
    rw [← Finset.sum_filter]
    have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin n => i.val + m ≤ j.val),
          π / ((2 ^ (j.val - i.val) : ℕ) : ℝ) =
        ∑ t ∈ Finset.range (n - (i.val + m)),
          (π / ((2 ^ m : ℕ) : ℝ)) * ((2 ^ t : ℕ) : ℝ)⁻¹ := by
      refine Finset.sum_bij (fun j _ => j.val - (i.val + m)) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
        have := j.isLt; omega
      · intro j₁ hj₁ j₂ hj₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        exact Fin.ext (by omega)
      · intro t ht
        simp only [Finset.mem_range] at ht
        refine ⟨⟨i.val + m + t, by omega⟩, ?_, by dsimp; omega⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hsub : j.val - i.val = m + (j.val - (i.val + m)) := by omega
        rw [hsub, pow_add, Nat.cast_mul]
        ring
    rw [hbij, ← Finset.mul_sum]
    have hgeom := geom_sum_half_le_two (n - (i.val + m))
    calc (π / ((2 ^ m : ℕ) : ℝ)) * ∑ t ∈ Finset.range (n - (i.val + m)), ((2 ^ t : ℕ) : ℝ)⁻¹
        ≤ (π / ((2 ^ m : ℕ) : ℝ)) * 2 := by gcongr
      _ = 2 * π / ((2 ^ m : ℕ) : ℝ) := by ring
  calc ∑ i : Fin n, ∑ j : Fin n,
        (if i.val + m ≤ j.val ∧ x (Fin.castAdd n i) && x (Fin.natAdd n j) then
          π / ((2 ^ (j.val - i.val) : ℕ) : ℝ)
        else 0)
      ≤ ∑ _i : Fin n, (2 * π / ((2 ^ m : ℕ) : ℝ)) := Finset.sum_le_sum fun i _ => hrow i
    _ = (n : ℝ) * (2 * π / ((2 ^ m : ℕ) : ℝ)) := by simp
    _ = 2 * π * (n : ℝ) / ((2 ^ m : ℕ) : ℝ) := by ring

/-- **Lemma 3 (`lem:approxpg`, quantitative operator-norm bound)**:
For every `n, m : ℕ` and every state `ψ : Qubits (n + n)`, the depth-`m` circuit
`approxCtrlPhaseGradCircuit n m` approximates `ctrlPhaseGradUnitary n` with error at most
`(2π n / 2^m) * ‖ψ‖`. -/
theorem approxCtrlPhaseGrad_norm_sub_le (n m : ℕ) (ψ : Qubits (n + n)) :
    ‖unitaryEquiv (ctrlPhaseGradUnitary n) ψ - (approxCtrlPhaseGradCircuit n m).eval ψ‖ ≤
      (2 * π * (n : ℝ) / ((2 ^ m : ℕ) : ℝ)) * ‖ψ‖ := by
  set C : ℝ := 2 * π * (n : ℝ) / ((2 ^ m : ℕ) : ℝ)
  have hC_nn : 0 ≤ C := by positivity
  have hcoord : ∀ x : Fin (n + n) → Bool,
      ‖(unitaryEquiv (ctrlPhaseGradUnitary n) ψ -
          (approxCtrlPhaseGradCircuit n m).eval ψ).ofLp x‖ ≤ C * ‖ψ.ofLp x‖ := fun x => by
    have hval1 : (unitaryEquiv (ctrlPhaseGradUnitary n) ψ).ofLp x =
        (ctrlPhaseGradUnitary n : Matrix _ _ ℂ) x x * ψ.ofLp x := by
      rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single x]
      · intro z _ hzx; rw [ctrlPhaseGradUnitary_apply, ite_eq_right (Ne.symm hzx), zero_mul]
      · intro h; exact absurd (Finset.mem_univ x) h
    have hval2 : ((approxCtrlPhaseGradCircuit n m).eval ψ).ofLp x =
        ((approxCtrlPhaseGradCircuit n m).matrix : Matrix _ _ ℂ) x x * ψ.ofLp x := by
      change (unitaryEquiv (approxCtrlPhaseGradCircuit n m).matrix ψ).ofLp x = _
      rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single x]
      · intro z _ hzx
        rw [matrix_approxCtrlPhaseGradCircuit_apply, ite_eq_right (Ne.symm hzx), zero_mul]
      · intro h; exact absurd (Finset.mem_univ x) h
    rw [WithLp.ofLp_sub, Pi.sub_apply, hval1, hval2, ← sub_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [ctrlPhaseGrad_diag_eq_mul_tail n m x]
    have hfac : ((approxCtrlPhaseGradCircuit n m).matrix : Matrix _ _ ℂ) x x *
          Complex.exp (Complex.I * (approxCtrlPhaseGradTailAngle n m x : ℂ)) -
        ((approxCtrlPhaseGradCircuit n m).matrix : Matrix _ _ ℂ) x x =
        ((approxCtrlPhaseGradCircuit n m).matrix : Matrix _ _ ℂ) x x *
          (Complex.exp (Complex.I * (approxCtrlPhaseGradTailAngle n m x : ℂ)) - 1) := by ring
    rw [hfac, norm_mul, matrix_approxCtrlPhaseGradCircuit_apply, ite_eq_left rfl,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, norm_sub_rev]
    refine (norm_one_sub_exp_I_mul_le _).trans ?_
    rw [abs_of_nonneg (approxCtrlPhaseGradTailAngle_nonneg n m x)]
    exact approxCtrlPhaseGradTailAngle_le n m x
  have hsq : ‖unitaryEquiv (ctrlPhaseGradUnitary n) ψ -
        (approxCtrlPhaseGradCircuit n m).eval ψ‖ ^ 2 ≤ (C * ‖ψ‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hx := hcoord x
    calc ‖(unitaryEquiv (ctrlPhaseGradUnitary n) ψ -
            (approxCtrlPhaseGradCircuit n m).eval ψ).ofLp x‖ ^ 2
        ≤ (C * ‖ψ.ofLp x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hx 2
      _ = C ^ 2 * ‖ψ.ofLp x‖ ^ 2 := by ring
  nlinarith [norm_nonneg (unitaryEquiv (ctrlPhaseGradUnitary n) ψ -
    (approxCtrlPhaseGradCircuit n m).eval ψ), mul_nonneg hC_nn (norm_nonneg ψ)]

/-- Depth parameter `m = ⌈log₂ ⌈2π n / δ⌉⌉` for **Lemma 3** (`lem:approxpg`). -/
noncomputable def approxCtrlPhaseGradDepth (n : ℕ) (δ : ℝ) : ℕ :=
  Nat.clog 2 (Nat.ceil (2 * π * (n : ℝ) / δ))

/-- Explicit logarithmic upper bound on `approxCtrlPhaseGradDepth n δ`:
for all `n` and `δ > 0`, `approxCtrlPhaseGradDepth n δ ≤ 4 + log₂(max 1 (n / δ))`. -/
theorem approxCtrlPhaseGradDepth_le_log {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ((approxCtrlPhaseGradDepth n δ : ℕ) : ℝ) ≤ 4 + Real.logb 2 (max 1 ((n : ℝ) / δ)) := by
  unfold approxCtrlPhaseGradDepth
  set M := max 1 ((n : ℝ) / δ)
  have hM1 : 1 ≤ M := le_max_left 1 _
  have hlog_nn : 0 ≤ Real.logb 2 M := Real.logb_nonneg (by norm_num) hM1
  set c := Nat.ceil (2 * π * (n : ℝ) / δ)
  by_cases hc : c ≤ 1
  · have h0 : Nat.clog 2 c = 0 := Nat.clog_of_right_le_one hc 2
    rw [h0]; norm_num; linarith
  · push Not at hc
    have hpow_lt : 2 ^ (Nat.clog 2 c - 1) < c := Nat.pow_pred_clog_lt_self 2 hc
    have hpi : π < 3.5 := by linarith [Real.pi_lt_d2]
    have hnd : (n : ℝ) / δ ≤ M := le_max_right 1 _
    have hc_lt : (c : ℝ) < 8 * M := by
      have hceil : (c : ℝ) < 2 * π * (n : ℝ) / δ + 1 := Nat.ceil_lt_add_one (by positivity)
      have hmul : 2 * π * (n : ℝ) / δ = 2 * π * ((n : ℝ) / δ) := by ring
      rw [hmul] at hceil
      have h1 : 2 * π * ((n : ℝ) / δ) ≤ 7 * M := by nlinarith [Real.pi_pos]
      linarith
    have hpowR : (2 : ℝ) ^ (Nat.clog 2 c - 1) < (2 : ℝ) ^ (3 : ℕ) * M := by
      have h1 : ((2 ^ (Nat.clog 2 c - 1) : ℕ) : ℝ) < (c : ℝ) := by exact_mod_cast hpow_lt
      have h2 : ((2 ^ (Nat.clog 2 c - 1) : ℕ) : ℝ) = (2 : ℝ) ^ (Nat.clog 2 c - 1) := by
        push_cast; rfl
      rw [h2] at h1
      have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      linarith [h8]
    have hlog_lt : Real.logb 2 ((2 : ℝ) ^ (Nat.clog 2 c - 1)) <
        Real.logb 2 ((2 : ℝ) ^ (3 : ℕ) * M) :=
      Real.logb_lt_logb (by norm_num) (by positivity) hpowR
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
      Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one] at hlog_lt
    have hclog_pos : 1 ≤ Nat.clog 2 c := by
      have := Nat.clog_pos (by norm_num : 1 < 2) hc; omega
    have hsub : ((Nat.clog 2 c - 1 : ℕ) : ℝ) = (Nat.clog 2 c : ℝ) - 1 := by
      rw [Nat.cast_sub hclog_pos, Nat.cast_one]
    rw [hsub] at hlog_lt
    norm_num at hlog_lt
    linarith

/-- Error bound of `approxCtrlPhaseGradCircuit n (approxCtrlPhaseGradDepth n δ)` is at most
`δ * ‖ψ‖`. -/
theorem approxCtrlPhaseGrad_error_le {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (ψ : Qubits (n + n)) :
    ‖unitaryEquiv (ctrlPhaseGradUnitary n) ψ -
        (approxCtrlPhaseGradCircuit n (approxCtrlPhaseGradDepth n δ)).eval ψ‖ ≤
      δ * ‖ψ‖ := by
  refine (approxCtrlPhaseGrad_norm_sub_le n (approxCtrlPhaseGradDepth n δ) ψ).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg ψ)
  have h1 : 2 * π * (n : ℝ) / δ ≤ (Nat.ceil (2 * π * (n : ℝ) / δ) : ℝ) := Nat.le_ceil _
  have h2 : Nat.ceil (2 * π * (n : ℝ) / δ) ≤ 2 ^ approxCtrlPhaseGradDepth n δ :=
    Nat.le_pow_clog (by norm_num : 1 < 2) _
  have h2R : (Nat.ceil (2 * π * (n : ℝ) / δ) : ℝ) ≤
      ((2 ^ approxCtrlPhaseGradDepth n δ : ℕ) : ℝ) := by
    exact_mod_cast h2
  have hle : 2 * π * (n : ℝ) / δ ≤ ((2 ^ approxCtrlPhaseGradDepth n δ : ℕ) : ℝ) := h1.trans h2R
  have hpow_pos : (0 : ℝ) < ((2 ^ approxCtrlPhaseGradDepth n δ : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hpow_pos]
  have hle' := (div_le_iff₀ hδ).mp hle
  linarith

/-- **Lemma 3 (`lem:approxpg`, Cost of approximate controlled phase gradients)**:
For any `n` and `δ > 0`, there exists a `0`-ancilla, `ArityBounded 2` layered circuit
`C : LayeredCircuit (n + n)` of depth `≤ 4 + log₂(max 1 (n / δ))` and gate count
`≤ n * (4 + log₂(max 1 (n / δ)))` approximating `ctrlPhaseGradUnitary n` to error `δ` in
the operator norm: `∀ ψ, ‖U ψ - C.eval ψ‖ ≤ δ * ‖ψ‖`. -/
theorem exists_approxCtrlPhaseGrad {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : LayeredCircuit (n + n),
      C.ArityBounded 2 ∧
      (C.depth : ℝ) ≤ 4 + Real.logb 2 (max 1 ((n : ℝ) / δ)) ∧
      (C.gateCount : ℝ) ≤ (n : ℝ) * (4 + Real.logb 2 (max 1 ((n : ℝ) / δ))) ∧
      ∀ ψ : Qubits (n + n), ‖unitaryEquiv (ctrlPhaseGradUnitary n) ψ - C.eval ψ‖ ≤ δ * ‖ψ‖ := by
  let m := approxCtrlPhaseGradDepth n δ
  refine ⟨approxCtrlPhaseGradCircuit n m, arityBounded_approxCtrlPhaseGradCircuit n m, ?_, ?_,
    approxCtrlPhaseGrad_error_le hδ⟩
  · rw [depth_approxCtrlPhaseGradCircuit]
    exact approxCtrlPhaseGradDepth_le_log hδ
  · have hg : ((approxCtrlPhaseGradCircuit n m).gateCount : ℝ) ≤ (n : ℝ) * (m : ℝ) := by
      exact_mod_cast gateCount_approxCtrlPhaseGradCircuit_le n m
    have hlog := approxCtrlPhaseGradDepth_le_log (n := n) hδ
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith

end ApproxCtrlPhaseGrad

end Papers.arxiv_2505_00701
