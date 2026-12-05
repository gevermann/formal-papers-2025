module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamie Gilchrist, William J. Buchanan, Keir
   Finlow-Bates, "Breaking ECDSA with Two Affinely Related Nonces", arXiv:2504.13737,
   https://arxiv.org/abs/2504.13737. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Primitives.ByteString
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2504_13737.Background
public import Papers.arxiv_2504_13737.ECDSA

import Mathlib.Tactic.Field
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Closed-Form ECDSA Key Recovery from Affinely Related Nonces

This module formalizes the core algebraic derivation of Section 4 (*Affine relationships between
nonces*, Equations (7)–(15), `main.tex:194-243`), the brute-force search over candidate affine
parameters in Section 4.1 (`main.tex:267-271`), and the integer-modular recovery algorithm of
Appendix 6.1 (`recover_key.py`, `main.tex:367-392`) from Jamie Gilchrist, William J. Buchanan, and
Keir Finlow-Bates, *Breaking ECDSA with Two Affinely Related Nonces* (`arXiv:2504.13737`).

## Main definitions

- `Papers.arxiv_2504_13737.affineRecoveryNum`: the numerator
  `a * s₂ * h₁ - h₂ * s₁ + b * s₁ * s₂` of Equation (15) (`main.tex:240`).
- `Papers.arxiv_2504_13737.affineRecoveryDen`: the denominator
  `r₂ * s₁ - a * r₁ * s₂` of Equation (15) (`main.tex:240`), which equals the determinant of the
  `3 × 3` linear system in `(k₁, k₂, priv)`.
- `Papers.arxiv_2504_13737.recoverPrivKey`: the closed-form private-key recovery formula of
  Equation (15) (`\label{eq:privkey_linear}`, `main.tex:240`).
- `Papers.arxiv_2504_13737.ECDSAParams.testAffineCandidate` and
  `Papers.arxiv_2504_13737.ECDSAParams.bruteForceAffine`: public-key verification of candidate
  affine parameters `(a, b)` over a finite search space (`main.tex:267-271`).
- `Papers.arxiv_2504_13737.secp256k1N`: the subgroup order of `secp256k1` (`main.tex:383`).

## Main results

- Step-by-step verification of every intermediate algebraic identity in Section 4
  (`nonce_eq_div_s`, `affine_substitution_eq`, `affine_mul_s2_eq`, `affine_collect_priv_eq`,
  `affine_factor_priv_eq`, `affine_cleared_denom_eq`).
- `Papers.arxiv_2504_13737.privKey_eq_recoverPrivKey`: main closed-form recovery theorem
  (Equation (15), `main.tex:240`) over an arbitrary field `K`, together with its specializations to
  identical messages (`privKey_eq_recoverPrivKey_same_message`), counter nonces `a = 1, b = 1`
  (`privKey_eq_recoverPrivKey_counter`), revealed nonces `a = 0`, and nonce reuse `a = 1, b = 0`.
- `Papers.arxiv_2504_13737.affine_system_det_eq_den` and
  `Papers.arxiv_2504_13737.affineRecoveryDen_ne_zero_iff`: exact determinant interpretation and
  characterization of when the denominator of Equation (15) vanishes (including the universal
  vanishing under `a = -1, b = 0, h₁ = h₂`).
- `Papers.arxiv_2504_13737.ecdsa_affine_nonce_key_recovery` and
  `Papers.arxiv_2504_13737.ecdsa_affine_nonce_key_recovery_same_message_sha256`: end-to-end
  key recovery on genuine `ECDSAParams` curves and `Cslib.Crypto.SHA2.sha256` message digests.
- `Papers.arxiv_2504_13737.ECDSAParams.bruteForceAffine_eq_singleton`: soundness, completeness,
  and uniqueness of brute-forcing candidate `(a, b)` pairs (`main.tex:267-271`).
- `Papers.arxiv_2504_13737.recover_key_int_mod`: correctness of the integer-modular formula in
  `recover_key.py` (`main.tex:386-388`) for any modulus `n`, including `secp256k1N`.
-/

public section

namespace Papers.arxiv_2504_13737

/-! ### Core closed-form recovery definitions (`main.tex:238-241`) -/

section CoreDefs

variable {R : Type*} [CommRing R]

/-- Numerator `a * s₂ * h₁ - h₂ * s₁ + b * s₁ * s₂` of Equation (15) (`main.tex:240`). -/
@[expose]
def affineRecoveryNum (h₁ s₁ h₂ s₂ a b : R) : R :=
  a * s₂ * h₁ - h₂ * s₁ + b * s₁ * s₂

/-- Denominator `r₂ * s₁ - a * r₁ * s₂` of Equation (15) (`main.tex:240`). -/
@[expose]
def affineRecoveryDen (r₁ s₁ r₂ s₂ a : R) : R :=
  r₂ * s₁ - a * r₁ * s₂

/-- The `3 × 3` coefficient matrix of the linear system
`s₁ * k₁ - r₁ * priv = h₁`, `s₂ * k₂ - r₂ * priv = h₂`, `-a * k₁ + k₂ = b`. -/
@[expose]
def affineSystemMatrix (r₁ s₁ r₂ s₂ a : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => s₁
    | 0, 1 => 0
    | 0, 2 => -r₁
    | 1, 0 => 0
    | 1, 1 => s₂
    | 1, 2 => -r₂
    | 2, 0 => -a
    | 2, 1 => 1
    | 2, 2 => 0

/-- The denominator `r₂ * s₁ - a * r₁ * s₂` of Equation (15) equals the determinant of the
`3 × 3` linear system in `(k₁, k₂, priv)`. -/
theorem affine_system_det_eq_den (r₁ s₁ r₂ s₂ a : R) :
    (affineSystemMatrix r₁ s₁ r₂ s₂ a).det = affineRecoveryDen r₁ s₁ r₂ s₂ a := by
  rw [Matrix.det_fin_three]
  simp only [affineSystemMatrix, Matrix.of_apply, affineRecoveryDen]
  ring

/-- Cleared-denominator key-recovery identity over any commutative ring `R` (requiring no
divisions or non-vanishing hypotheses):
`priv * (r₂ * s₁ - a * r₁ * s₂) = a * s₂ * h₁ - h₂ * s₁ + b * s₁ * s₂`. -/
theorem affine_cleared_denom_eq {priv k₁ k₂ h₁ r₁ s₁ h₂ r₂ s₂ a b : R}
    (hrel : k₂ = a * k₁ + b)
    (hs₁ : k₁ * s₁ = h₁ + r₁ * priv)
    (hs₂ : k₂ * s₂ = h₂ + r₂ * priv) :
    priv * affineRecoveryDen r₁ s₁ r₂ s₂ a = affineRecoveryNum h₁ s₁ h₂ s₂ a b := by
  simp only [affineRecoveryDen, affineRecoveryNum]
  linear_combination -s₁ * hs₂ + a * s₂ * hs₁ + s₁ * s₂ * hrel

/-- Unique recovery over any commutative ring `R` when the denominator `r₂ * s₁ - a * r₁ * s₂`
is a unit (`u : Rˣ`). -/
theorem privKey_eq_of_isUnit_den {priv k₁ k₂ h₁ r₁ s₁ h₂ r₂ s₂ a b : R}
    (hrel : k₂ = a * k₁ + b)
    (hs₁ : k₁ * s₁ = h₁ + r₁ * priv)
    (hs₂ : k₂ * s₂ = h₂ + r₂ * priv)
    {u : Rˣ} (hu : (u : R) = affineRecoveryDen r₁ s₁ r₂ s₂ a) :
    (↑u⁻¹ : R) * affineRecoveryNum h₁ s₁ h₂ s₂ a b = priv := by
  have hclr := affine_cleared_denom_eq hrel hs₁ hs₂
  rw [← hu] at hclr
  rw [← hclr, mul_left_comm, Units.inv_mul, mul_one]

/-- Exact factorization of `k₂ * affineRecoveryDen` over any commutative ring `R`:
`k₂ * (r₂ * s₁ - a * r₁ * s₂) = a * (r₂ * h₁ - r₁ * h₂) + b * r₂ * s₁`. -/
theorem k2_mul_affineRecoveryDen {priv k₁ k₂ h₁ r₁ s₁ h₂ r₂ s₂ a b : R}
    (hrel : k₂ = a * k₁ + b)
    (hs₁ : k₁ * s₁ = h₁ + r₁ * priv)
    (hs₂ : k₂ * s₂ = h₂ + r₂ * priv) :
    k₂ * affineRecoveryDen r₁ s₁ r₂ s₂ a = a * (r₂ * h₁ - r₁ * h₂) + b * r₂ * s₁ := by
  simp only [affineRecoveryDen]
  linear_combination a * r₂ * hs₁ - a * r₁ * hs₂ + r₂ * s₁ * hrel

end CoreDefs

/-! ### Section 4: Step-by-step algebraic derivation over a field (`main.tex:205-243`) -/

section FieldDerivation

variable {K : Type*} [Field K]

/-- Closed-form ECDSA private-key recovery formula (Equation (15),
`main.tex:240`):
`priv = (a * s₂ * h₁ - h₂ * s₁ + b * s₁ * s₂) / (r₂ * s₁ - a * r₁ * s₂)`. -/
@[expose]
def recoverPrivKey (h₁ r₁ s₁ h₂ r₂ s₂ a b : K) : K :=
  affineRecoveryNum h₁ s₁ h₂ s₂ a b / affineRecoveryDen r₁ s₁ r₂ s₂ a

/-- When `affineRecoveryDen r₁ s₁ r₂ s₂ a = 0`, `recoverPrivKey` returns `0` under totalized field
division (`x / 0 = 0`). -/
theorem recoverPrivKey_eq_zero_of_den_eq_zero {h₁ r₁ s₁ h₂ r₂ s₂ a b : K}
    (hden : affineRecoveryDen r₁ s₁ r₂ s₂ a = 0) :
    recoverPrivKey h₁ r₁ s₁ h₂ r₂ s₂ a b = 0 := by
  rw [recoverPrivKey, hden, div_zero]

/-- Equations (9)–(10) (`\label{eq:k1}`, `main.tex:213-214`):
rearranging `s = k⁻¹ * (h + r * priv)` yields `k = (h + r * priv) / s`. -/
theorem nonce_eq_div_s {priv k h r s : K} (hk : k ≠ 0) (hs0 : s ≠ 0)
    (hs : s = k⁻¹ * (h + r * priv)) :
    k = (h + r * priv) / s := by
  have hks : k * s = h + r * priv := by
    rw [hs, ← mul_assoc, mul_inv_cancel₀ hk, one_mul]
  field_simp [hs0]
  exact hks

/-- Substitution step (`main.tex:219`): substituting `k₂ = a * k₁ + b` into Equations (9)–(10). -/
theorem affine_substitution_eq {priv k₁ k₂ h₁ r₁ s₁ h₂ r₂ s₂ a b : K}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hs₁0 : s₁ ≠ 0) (hs₂0 : s₂ ≠ 0)
    (hrel : k₂ = a * k₁ + b)
    (hs₁ : s₁ = k₁⁻¹ * (h₁ + r₁ * priv))
    (hs₂ : s₂ = k₂⁻¹ * (h₂ + r₂ * priv)) :
    (h₂ + r₂ * priv) / s₂ = a * ((h₁ + r₁ * priv) / s₁) + b := by
  rw [← nonce_eq_div_s hk₁ hs₁0 hs₁, ← nonce_eq_div_s hk₂ hs₂0 hs₂, hrel]

/-- Multiplication-by-`s₂` step (`main.tex:224`). -/
theorem affine_mul_s2_eq {priv k₁ k₂ h₁ r₁ s₁ h₂ r₂ s₂ a b : K}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hs₁0 : s₁ ≠ 0) (hs₂0 : s₂ ≠ 0)
    (hrel : k₂ = a * k₁ + b)
    (hs₁ : s₁ = k₁⁻¹ * (h₁ + r₁ * priv))
    (hs₂ : s₂ = k₂⁻¹ * (h₂ + r₂ * priv)) :
    h₂ + r₂ * priv = a * s₂ / s₁ * (h₁ + r₁ * priv) + b * s₂ := by
  have hsub := affine_substitution_eq hk₁ hk₂ hs₁0 hs₂0 hrel hs₁ hs₂
  have hmul := congrArg (· * s₂) hsub
  rw [div_mul_cancel₀ _ hs₂0] at hmul
  rw [hmul]
  field_simp [hs₁0]

/-- Collecting `priv` terms on one side (`main.tex:228`). -/
theorem affine_collect_priv_eq {priv k₁ k₂ h₁ r₁ s₁ h₂ r₂ s₂ a b : K}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hs₁0 : s₁ ≠ 0) (hs₂0 : s₂ ≠ 0)
    (hrel : k₂ = a * k₁ + b)
    (hs₁ : s₁ = k₁⁻¹ * (h₁ + r₁ * priv))
    (hs₂ : s₂ = k₂⁻¹ * (h₂ + r₂ * priv)) :
    r₂ * priv - a * s₂ * r₁ * priv / s₁ = a * s₂ * h₁ / s₁ + b * s₂ - h₂ := by
  have h := affine_mul_s2_eq hk₁ hk₂ hs₁0 hs₂0 hrel hs₁ hs₂
  field_simp [hs₁0] at h ⊢
  linear_combination h

/-- Factoring out `priv` (`main.tex:233`). -/
theorem affine_factor_priv_eq {priv k₁ k₂ h₁ r₁ s₁ h₂ r₂ s₂ a b : K}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hs₁0 : s₁ ≠ 0) (hs₂0 : s₂ ≠ 0)
    (hrel : k₂ = a * k₁ + b)
    (hs₁ : s₁ = k₁⁻¹ * (h₁ + r₁ * priv))
    (hs₂ : s₂ = k₂⁻¹ * (h₂ + r₂ * priv)) :
    priv * (r₂ - a * s₂ * r₁ / s₁) = a * s₂ * h₁ / s₁ + b * s₂ - h₂ := by
  have h := affine_collect_priv_eq hk₁ hk₂ hs₁0 hs₂0 hrel hs₁ hs₂
  linear_combination h

/-- **Main Algebraic Key-Recovery Theorem (Equation (15),
`main.tex:240`)**: given two ECDSA signature equations `s₁ = k₁⁻¹ * (h₁ + r₁ * priv)` and
`s₂ = k₂⁻¹ * (h₂ + r₂ * priv)` with nonzero nonces linked by `k₂ = a * k₁ + b`, if the
denominator `r₂ * s₁ - a * r₁ * s₂` is nonzero, then Equation (15) recovers `priv` exactly. -/
theorem privKey_eq_recoverPrivKey {priv k₁ k₂ h₁ r₁ s₁ h₂ r₂ s₂ a b : K}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hrel : k₂ = a * k₁ + b)
    (hs₁ : s₁ = k₁⁻¹ * (h₁ + r₁ * priv))
    (hs₂ : s₂ = k₂⁻¹ * (h₂ + r₂ * priv))
    (hden : affineRecoveryDen r₁ s₁ r₂ s₂ a ≠ 0) :
    recoverPrivKey h₁ r₁ s₁ h₂ r₂ s₂ a b = priv := by
  have hks₁ : k₁ * s₁ = h₁ + r₁ * priv := by
    rw [hs₁, ← mul_assoc, mul_inv_cancel₀ hk₁, one_mul]
  have hks₂ : k₂ * s₂ = h₂ + r₂ * priv := by
    rw [hs₂, ← mul_assoc, mul_inv_cancel₀ hk₂, one_mul]
  have hclr := affine_cleared_denom_eq hrel hks₁ hks₂
  rw [recoverPrivKey, div_eq_iff hden, hclr]

/-- Same-message specialization (`main.tex:38, 188, 243, 280`): when both signatures sign the same
message hash `h₁ = h₂ = h`, Equation (15) simplifies to
`priv = (h * (a * s₂ - s₁) + b * s₁ * s₂) / (r₂ * s₁ - a * r₁ * s₂)`. -/
theorem privKey_eq_recoverPrivKey_same_message {priv k₁ k₂ h r₁ s₁ r₂ s₂ a b : K}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hrel : k₂ = a * k₁ + b)
    (hs₁ : s₁ = k₁⁻¹ * (h + r₁ * priv))
    (hs₂ : s₂ = k₂⁻¹ * (h + r₂ * priv))
    (hden : affineRecoveryDen r₁ s₁ r₂ s₂ a ≠ 0) :
    (h * (a * s₂ - s₁) + b * s₁ * s₂) / (r₂ * s₁ - a * r₁ * s₂) = priv := by
  have hmain := privKey_eq_recoverPrivKey hk₁ hk₂ hrel hs₁ hs₂ hden
  simpa only [recoverPrivKey, affineRecoveryNum, affineRecoveryDen,
    show h * (a * s₂ - s₁) + b * s₁ * s₂ = a * s₂ * h - h * s₁ + b * s₁ * s₂ by ring] using hmain

/-- Counter-nonce specialization (`main.tex:203`): for a simple unit counter `k₂ = k₁ + 1`
(`a = 1, b = 1`), `priv = (s₂ * h₁ - h₂ * s₁ + s₁ * s₂) / (r₂ * s₁ - r₁ * s₂)`. -/
theorem privKey_eq_recoverPrivKey_counter {priv k₁ k₂ h₁ r₁ s₁ h₂ r₂ s₂ : K}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hrel : k₂ = k₁ + 1)
    (hs₁ : s₁ = k₁⁻¹ * (h₁ + r₁ * priv))
    (hs₂ : s₂ = k₂⁻¹ * (h₂ + r₂ * priv))
    (hden : r₂ * s₁ - r₁ * s₂ ≠ 0) :
    (s₂ * h₁ - h₂ * s₁ + s₁ * s₂) / (r₂ * s₁ - r₁ * s₂) = priv := by
  have hrel' : k₂ = 1 * k₁ + 1 := by simpa using hrel
  have hden' : affineRecoveryDen r₁ s₁ r₂ s₂ 1 ≠ 0 := by
    simpa [affineRecoveryDen] using hden
  simpa [recoverPrivKey, affineRecoveryNum, affineRecoveryDen] using
    privKey_eq_recoverPrivKey hk₁ hk₂ hrel' hs₁ hs₂ hden'

/-- Specializing Equation (15) to `a = 0` (`k₂ = b`) recovers the revealed-nonce formula
`(b * s₂ - h₂) / r₂` (`main.tex:181`). -/
theorem recoverPrivKey_zero_a {h₁ r₁ s₁ h₂ r₂ s₂ b : K} (hs₁ : s₁ ≠ 0) :
    recoverPrivKey h₁ r₁ s₁ h₂ r₂ s₂ 0 b = (b * s₂ - h₂) / r₂ := by
  simp only [recoverPrivKey, affineRecoveryNum, affineRecoveryDen, zero_mul, zero_sub, sub_zero]
  by_cases hr₂ : r₂ = 0
  · simp [hr₂]
  · field_simp [hs₁, hr₂]
    ring

/-- Specializing Equation (15) to `a = 1, b = 0, r₁ = r₂` recovers the classic nonce-reuse formula
`(s₂ * h₁ - h₂ * s₁) / (r₁ * (s₁ - s₂))` (`main.tex:181`). -/
theorem recoverPrivKey_nonce_reuse (h₁ r s₁ h₂ s₂ : K) :
    recoverPrivKey h₁ r s₁ h₂ r s₂ 1 0 = (s₂ * h₁ - h₂ * s₁) / (r * (s₁ - s₂)) := by
  simp only [recoverPrivKey, affineRecoveryNum, affineRecoveryDen]
  congr 1 <;> ring

/-- Exact non-degeneracy criterion for the denominator of Equation (15):
when `k₁, k₂ ≠ 0`, `r₂ * s₁ - a * r₁ * s₂ ≠ 0 ↔ a * (r₂ * h₁ - r₁ * h₂) + b * r₂ * s₁ ≠ 0`. -/
theorem affineRecoveryDen_ne_zero_iff {priv k₁ k₂ h₁ r₁ s₁ h₂ r₂ s₂ a b : K}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hrel : k₂ = a * k₁ + b)
    (hs₁ : s₁ = k₁⁻¹ * (h₁ + r₁ * priv))
    (hs₂ : s₂ = k₂⁻¹ * (h₂ + r₂ * priv)) :
    affineRecoveryDen r₁ s₁ r₂ s₂ a ≠ 0 ↔ a * (r₂ * h₁ - r₁ * h₂) + b * r₂ * s₁ ≠ 0 := by
  have hks₁ : k₁ * s₁ = h₁ + r₁ * priv := by
    rw [hs₁, ← mul_assoc, mul_inv_cancel₀ hk₁, one_mul]
  have hks₂ : k₂ * s₂ = h₂ + r₂ * priv := by
    rw [hs₂, ← mul_assoc, mul_inv_cancel₀ hk₂, one_mul]
  have hfac := k2_mul_affineRecoveryDen hrel hks₁ hks₂
  rw [← hfac, mul_ne_zero_iff]
  exact ⟨fun h ↦ ⟨hk₂, h⟩, fun h ↦ h.2⟩

/-- **Degenerate affine relation `k₂ = -k₁` over the same message**: when `a = -1`, `b = 0`,
`h₁ = h₂`, `r₁ = r₂`, and `s₂ = -s₁` (which happens identically for `k₂ = -k₁`), both the
denominator and numerator of Equation (15) vanish identically for every private key. -/
theorem affineRecoveryDen_eq_zero_of_neg_nonce_same_message (h r s : K) :
    affineRecoveryDen r s r (-s) (-1) = 0 ∧ affineRecoveryNum h s h (-s) (-1) 0 = 0 := by
  simp only [affineRecoveryDen, affineRecoveryNum]
  constructor <;> ring

/-- Whenever `affineRecoveryDen r₁ s₁ r₂ s₂ a = 0` and `affineRecoveryNum h₁ s₁ h₂ s₂ a b = 0`
with `s₁ ≠ 0` and `s₂ ≠ 0`, every candidate private key `priv'` solves the `3 × 3` linear system
with `k₁' = (h₁ + r₁ * priv') / s₁` and `k₂' = (h₂ + r₂ * priv') / s₂`. -/
theorem linear_system_underdetermined_of_den_eq_zero {h₁ r₁ s₁ h₂ r₂ s₂ a b : K}
    (hs₁0 : s₁ ≠ 0) (hs₂0 : s₂ ≠ 0)
    (hden : affineRecoveryDen r₁ s₁ r₂ s₂ a = 0)
    (hnum : affineRecoveryNum h₁ s₁ h₂ s₂ a b = 0) (priv' : K) :
    let k₁' := (h₁ + r₁ * priv') / s₁
    let k₂' := (h₂ + r₂ * priv') / s₂
    k₁' * s₁ = h₁ + r₁ * priv' ∧ k₂' * s₂ = h₂ + r₂ * priv' ∧ k₂' = a * k₁' + b := by
  dsimp only
  refine ⟨div_mul_cancel₀ _ hs₁0, div_mul_cancel₀ _ hs₂0, ?_⟩
  simp only [affineRecoveryDen] at hden
  simp only [affineRecoveryNum] at hnum
  field_simp [hs₁0, hs₂0]
  linear_combination priv' * hden - hnum

end FieldDerivation

/-! ### End-to-end ECDSA key recovery on elliptic curves (`main.tex:194-243, 321-392`) -/

section EndToEndECDSA

variable {p n : ℕ} [Fact p.Prime] [Fact n.Prime]

/-- **End-to-End ECDSA Affine-Nonce Key-Recovery Theorem**: on any prime-order short Weierstrass
curve `params : ECDSAParams p n`, given two valid ECDSA signatures `sig₁` and `sig₂` produced
with affinely related nonces `k₂ = a * k₁ + b` and non-vanishing denominator
`r₂ * s₁ - a * r₁ * s₂ ≠ 0`, Equation (15) recovers the exact private key `priv`. -/
theorem ecdsa_affine_nonce_key_recovery (params : ECDSAParams p n)
    {priv k₁ k₂ h₁ h₂ a b : ZMod n} {sig₁ sig₂ : ECDSASignature n}
    (hsig₁ : params.IsValidSignature priv k₁ h₁ sig₁)
    (hsig₂ : params.IsValidSignature priv k₂ h₂ sig₂)
    (hrel : k₂ = a * k₁ + b)
    (hden : affineRecoveryDen sig₁.r sig₁.s sig₂.r sig₂.s a ≠ 0) :
    recoverPrivKey h₁ sig₁.r sig₁.s h₂ sig₂.r sig₂.s a b = priv :=
  privKey_eq_recoverPrivKey hsig₁.nonce_ne_zero hsig₂.nonce_ne_zero hrel hsig₁.s_eq hsig₂.s_eq hden

/-- End-to-end ECDSA affine-nonce key recovery for SHA-256 hashed byte messages
(`main.tex:174`, `sign_with_offset.py:344-353`). -/
theorem ecdsa_affine_nonce_key_recovery_sha256 (params : ECDSAParams p n)
    {priv k₁ k₂ a b : ZMod n} {m₁ m₂ : List Cslib.Crypto.Byte}
    {sig₁ sig₂ : ECDSASignature n}
    (hsig₁ : params.IsValidSignature priv k₁ (sha256Scalar n m₁) sig₁)
    (hsig₂ : params.IsValidSignature priv k₂ (sha256Scalar n m₂) sig₂)
    (hrel : k₂ = a * k₁ + b)
    (hden : affineRecoveryDen sig₁.r sig₁.s sig₂.r sig₂.s a ≠ 0) :
    recoverPrivKey (sha256Scalar n m₁) sig₁.r sig₁.s (sha256Scalar n m₂) sig₂.r sig₂.s a b =
      priv :=
  ecdsa_affine_nonce_key_recovery params hsig₁ hsig₂ hrel hden

/-- End-to-end ECDSA affine-nonce key recovery for two signatures over the **same** byte message
hashed with SHA-256 (`main.tex:38, 188, 243, 340-341`). -/
theorem ecdsa_affine_nonce_key_recovery_same_message_sha256 (params : ECDSAParams p n)
    {priv k₁ k₂ a b : ZMod n} {msg : List Cslib.Crypto.Byte}
    {sig₁ sig₂ : ECDSASignature n}
    (hsig₁ : params.IsValidSignature priv k₁ (sha256Scalar n msg) sig₁)
    (hsig₂ : params.IsValidSignature priv k₂ (sha256Scalar n msg) sig₂)
    (hrel : k₂ = a * k₁ + b)
    (hden : affineRecoveryDen sig₁.r sig₁.s sig₂.r sig₂.s a ≠ 0) :
    recoverPrivKey (sha256Scalar n msg) sig₁.r sig₁.s (sha256Scalar n msg) sig₂.r sig₂.s a b =
      priv :=
  ecdsa_affine_nonce_key_recovery_sha256 params hsig₁ hsig₂ hrel hden

/-! ### Section 4.1: Brute-forcing unknown affine parameters (`main.tex:267-271`) -/

/-- Test a single candidate pair `(a', b')` against the public key `pub` (`main.tex:270`):
if the denominator is nonzero and the candidate key `d'` satisfies `params.pubKey d' = pub`,
returns `some d'`, otherwise `none`. -/
noncomputable def ECDSAParams.testAffineCandidate (params : ECDSAParams p n)
    (pub : (WeierstrassCurve.shortCurve params.a params.b).toAffine.Point)
    (h₁ : ZMod n) (sig₁ : ECDSASignature n) (h₂ : ZMod n) (sig₂ : ECDSASignature n)
    (a' b' : ZMod n) : Option (ZMod n) := by
  classical
  exact if affineRecoveryDen sig₁.r sig₁.s sig₂.r sig₂.s a' ≠ 0 ∧
      params.pubKey (recoverPrivKey h₁ sig₁.r sig₁.s h₂ sig₂.r sig₂.s a' b') = pub
    then some (recoverPrivKey h₁ sig₁.r sig₁.s h₂ sig₂.r sig₂.s a' b')
    else none

/-- **Soundness of candidate verification (`main.tex:270`)**: no false positives are possible;
any candidate `(a', b')` passing the public-key check recovers the exact true private key `priv`. -/
theorem ECDSAParams.testAffineCandidate_sound (params : ECDSAParams p n)
    {priv h₁ h₂ a' b' d' : ZMod n} {sig₁ sig₂ : ECDSASignature n}
    (htest : params.testAffineCandidate (params.pubKey priv) h₁ sig₁ h₂ sig₂ a' b' = some d') :
    d' = priv := by
  classical
  simp only [ECDSAParams.testAffineCandidate] at htest
  split_ifs at htest with hcond
  cases htest
  exact params.pubKey_injective hcond.2

/-- **Completeness of candidate verification (`main.tex:270`)**: when `(a, b)` is the true affine
relation with non-vanishing denominator, `testAffineCandidate` succeeds and returns `some priv`. -/
theorem ECDSAParams.testAffineCandidate_complete (params : ECDSAParams p n)
    {priv k₁ k₂ h₁ h₂ a b : ZMod n} {sig₁ sig₂ : ECDSASignature n}
    (hsig₁ : params.IsValidSignature priv k₁ h₁ sig₁)
    (hsig₂ : params.IsValidSignature priv k₂ h₂ sig₂)
    (hrel : k₂ = a * k₁ + b)
    (hden : affineRecoveryDen sig₁.r sig₁.s sig₂.r sig₂.s a ≠ 0) :
    params.testAffineCandidate (params.pubKey priv) h₁ sig₁ h₂ sig₂ a b = some priv := by
  classical
  have hrec := ecdsa_affine_nonce_key_recovery params hsig₁ hsig₂ hrel hden
  rw [ECDSAParams.testAffineCandidate, hrec, ite_eq_left ⟨hden, rfl⟩]

/-- Set of candidate private keys produced by brute-forcing all `(a', b')` in a finite candidate
set `S : Finset (ZMod n × ZMod n)` (`main.tex:270`). -/
noncomputable def ECDSAParams.bruteForceAffine (params : ECDSAParams p n)
    (pub : (WeierstrassCurve.shortCurve params.a params.b).toAffine.Point)
    (h₁ : ZMod n) (sig₁ : ECDSASignature n) (h₂ : ZMod n) (sig₂ : ECDSASignature n)
    (S : Finset (ZMod n × ZMod n)) : Finset (ZMod n) := by
  classical
  exact S.biUnion fun ab ↦
    (params.testAffineCandidate pub h₁ sig₁ h₂ sig₂ ab.1 ab.2).toFinset

/-- **Brute-force affine recovery theorem (`main.tex:267-271`)**: iterating over any finite set `S`
of candidate `(a', b')` pairs that contains the true affine relation `(a, b)` (with non-vanishing
denominator) produces the exact singleton `{priv}`. -/
theorem ECDSAParams.bruteForceAffine_eq_singleton (params : ECDSAParams p n)
    {priv k₁ k₂ h₁ h₂ a b : ZMod n} {sig₁ sig₂ : ECDSASignature n}
    (hsig₁ : params.IsValidSignature priv k₁ h₁ sig₁)
    (hsig₂ : params.IsValidSignature priv k₂ h₂ sig₂)
    (hrel : k₂ = a * k₁ + b)
    (hden : affineRecoveryDen sig₁.r sig₁.s sig₂.r sig₂.s a ≠ 0)
    {S : Finset (ZMod n × ZMod n)} (hmem : (a, b) ∈ S) :
    params.bruteForceAffine (params.pubKey priv) h₁ sig₁ h₂ sig₂ S = {priv} := by
  classical
  ext d'
  simp only [ECDSAParams.bruteForceAffine, Finset.mem_biUnion, Option.mem_toFinset,
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨a', b'⟩, -, htest⟩
    exact params.testAffineCandidate_sound htest
  · rintro rfl
    exact ⟨(a, b), hmem, params.testAffineCandidate_complete hsig₁ hsig₂ hrel hden⟩

end EndToEndECDSA

/-! ### Appendix 6.1: Integer-modular recovery (`recover_key.py`, `main.tex:367-392`) -/

section RecoverKeyInt

/-- The subgroup order `n` of the `secp256k1` curve as written in `recover_key.py`
(`main.tex:383`). -/
@[expose]
def secp256k1N : ℕ :=
  0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

/-- `secp256k1N` is positive (`0 < secp256k1N`). -/
theorem secp256k1N_pos : 0 < secp256k1N := by
  norm_num [secp256k1N]

/-- Integer-modular recovery matching `recover_key.py` (`main.tex:386-388`):
for any modulus `n` and integer inputs `z₁, r₁, s₁, z₂, r₂, s₂, a, b : ℤ`
satisfying the ECDSA signing congruences modulo `n` with `k₂ ≡ a * k₁ + b [ZMOD n]`, if the
denominator `r₂ * s₁ - a * r₁ * s₂` is a unit `u` in `ZMod n`, then
`(↑u⁻¹ : ZMod n) * ((a * s₂ * z₁ - s₁ * z₂ + b * s₁ * s₂ : ℤ) : ZMod n)` equals
`(priv : ZMod n)`. -/
theorem recover_key_int_mod {n : ℕ}
    {priv k₁ k₂ z₁ r₁ s₁ z₂ r₂ s₂ a b : ℤ}
    (hrel : (k₂ : ZMod n) = (a : ZMod n) * (k₁ : ZMod n) + (b : ZMod n))
    (hs₁ : (k₁ : ZMod n) * (s₁ : ZMod n) = (z₁ : ZMod n) + (r₁ : ZMod n) * (priv : ZMod n))
    (hs₂ : (k₂ : ZMod n) * (s₂ : ZMod n) = (z₂ : ZMod n) + (r₂ : ZMod n) * (priv : ZMod n))
    {u : (ZMod n)ˣ}
    (hu : (u : ZMod n) = ((r₂ * s₁ - a * r₁ * s₂ : ℤ) : ZMod n)) :
    (↑u⁻¹ : ZMod n) * ((a * s₂ * z₁ - s₁ * z₂ + b * s₁ * s₂ : ℤ) : ZMod n) = (priv : ZMod n) := by
  have hu' : (u : ZMod n) = affineRecoveryDen (r₁ : ZMod n) (s₁ : ZMod n) (r₂ : ZMod n)
      (s₂ : ZMod n) (a : ZMod n) := by
    simpa [affineRecoveryDen] using hu
  have hnum : ((a * s₂ * z₁ - s₁ * z₂ + b * s₁ * s₂ : ℤ) : ZMod n) =
      affineRecoveryNum (z₁ : ZMod n) (s₁ : ZMod n) (z₂ : ZMod n) (s₂ : ZMod n)
        (a : ZMod n) (b : ZMod n) := by
    simp only [affineRecoveryNum, Int.cast_add, Int.cast_sub, Int.cast_mul]
    ring
  rw [hnum]
  exact privKey_eq_of_isUnit_den hrel hs₁ hs₂ hu'

/-- Integer recovery of the canonical representative `priv ∈ {0, ..., n - 1}` matching
`recover_key.py` (`main.tex:386-390`). -/
theorem recover_key_nat_val {n : ℕ}
    {priv : ℕ} (hpriv : priv < n)
    {k₁ k₂ z₁ r₁ s₁ z₂ r₂ s₂ a b : ℤ}
    (hrel : (k₂ : ZMod n) = (a : ZMod n) * (k₁ : ZMod n) + (b : ZMod n))
    (hs₁ : (k₁ : ZMod n) * (s₁ : ZMod n) = (z₁ : ZMod n) + (r₁ : ZMod n) * (priv : ZMod n))
    (hs₂ : (k₂ : ZMod n) * (s₂ : ZMod n) = (z₂ : ZMod n) + (r₂ : ZMod n) * (priv : ZMod n))
    {u : (ZMod n)ˣ}
    (hu : (u : ZMod n) = ((r₂ * s₁ - a * r₁ * s₂ : ℤ) : ZMod n)) :
    ((↑u⁻¹ : ZMod n) * ((a * s₂ * z₁ - s₁ * z₂ + b * s₁ * s₂ : ℤ) : ZMod n)).val = priv := by
  have h := recover_key_int_mod (priv := (priv : ℤ)) hrel (by simpa using hs₁) (by simpa using hs₂)
    hu
  rw [show ((priv : ℤ) : ZMod n) = (priv : ZMod n) by simp] at h
  rw [h, ZMod.val_natCast_of_lt hpriv]

end RecoverKeyInt

end Papers.arxiv_2504_13737
