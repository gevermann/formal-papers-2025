module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jules Anitchéou, Sylvain Attan,
   "Representations of weighted Rota-Baxter Jacobi-Jordan algebras", arXiv:2508.09394,
   https://arxiv.org/abs/2508.09394. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2508_09394.Representations
public import Papers.arxiv_2508_09394.PairedOperators

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Low-Dimensional Classifications, Non-Degenerate Witnesses, and Counterexamples

This module formalizes the explicit low-dimensional classifications of weighted Rota–Baxter
operators from Section 2 of `arXiv:2508.09394v1` (Examples 2.5, 2.6, and 2.7), non-degenerate
intended-domain witnesses for the Section 2–3 constructions, and concrete counterexamples
documenting the Section 2–3 algebraic divergences recorded in
`Papers/arxiv_2508_09394/README.md` (`## Formalization Notes`).

## Source correspondence

- Source file: `Art3_Corrig__.tex` (`arXiv:2508.09394v1`).
- Example 2.5 (`\label{F}`, 2D Jacobi–Jordan algebra `e₁ * e₁ = e₂`):
  `twoDimOp`, `ex25_isWeightedRotaBaxterOp_iff`, `ex25_weight_zero_family1`,
  `ex25_weight_zero_family2`, `ex25_nonzero_weight_family`, `ex25_weight_zero_iff`,
  `ex25_nonzero_weight_iff`, `ex25_erratum_counterexample`.
- Example 2.6 (`\label{G}`, 4D Jacobi–Jordan algebra `e₁ * e₁ = e₂`):
  `FourDimOneProdAlg`, `fourDimOneProdOp`, `ex26_isWeightedRotaBaxterOp_iff`,
  `ex26_weight_zero_family1`, `ex26_weight_zero_family2`, `ex26_nonzero_weight_family`,
  `ex26_erratum_counterexample`, `ex26_weight_zero_erratum_counterexample`.
- Example 2.7 (`\label{H}`, 4D Jacobi–Jordan algebra `e₁ * e₁ = e₂, e₃ * e₃ = e₂`):
  `FourDimTwoProdAlg`, `fourDimTwoProdOp`, `ex27_isZeroWeightedRotaBaxterOp_iff`,
  `ex27_explicit_family`.
- Non-degenerate witnesses for Sections 2–3:
  `nondegenerate_witness_rep_and_paired`, `nondegenerate_witness_quasiIdempotent_and_idempotent`.
- Counterexamples for Proposition 2.13 and Proposition 3.4:
  `prop213_erratum_counterexample`, `prop33_erratum_counterexample`.
-/

public section

namespace Papers.arxiv_2508_09394

/-! ### 1. Example 2.5: 2-dimensional nilpotent Jacobi–Jordan algebra -/

section Example25

/-- The `ℝ`-linear endomorphism of `JacobiJordan.NilpotentTwoDim ℝ` with matrix
`[[a₁, b₁], [a₂, b₂]]` in the basis `{e₁, e₂}`. -/
@[expose] def twoDimOp (a₁ a₂ b₁ b₂ : ℝ) :
    JacobiJordan.NilpotentTwoDim ℝ →ₗ[ℝ] JacobiJordan.NilpotentTwoDim ℝ where
  toFun x :=
    let v := (JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm x
    JacobiJordan.NilpotentTwoDim.ofProd ℝ (a₁ * v.1 + b₁ * v.2, a₂ * v.1 + b₂ * v.2)
  map_add' x y := (JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm.injective <| by
    ext <;> (simp; ring)
  map_smul' r x := (JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm.injective <| by
    ext <;> (simp; ring)

@[simp, grind =]
theorem symm_twoDimOp (a₁ a₂ b₁ b₂ : ℝ) (x : JacobiJordan.NilpotentTwoDim ℝ) :
    (JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm (twoDimOp a₁ a₂ b₁ b₂ x) =
      (a₁ * ((JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm x).1 +
          b₁ * ((JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm x).2,
        a₂ * ((JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm x).1 +
          b₂ * ((JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm x).2) :=
  rfl

/-- Example 2.5: necessary and sufficient conditions for `twoDimOp a₁ a₂ b₁ b₂` to
be a `w`-weighted Rota–Baxter operator on `NilpotentTwoDim ℝ`. -/
theorem ex25_isWeightedRotaBaxterOp_iff (w a₁ a₂ b₁ b₂ : ℝ) :
    IsWeightedRotaBaxterOp w (twoDimOp a₁ a₂ b₁ b₂) ↔
      b₁ = 0 ∧ a₁ ^ 2 = (2 * a₁ + w) * b₂ := by
  constructor
  · intro hI
    let e₁ := JacobiJordan.NilpotentTwoDim.ofProd ℝ (1, 0)
    let e₂ := JacobiJordan.NilpotentTwoDim.ofProd ℝ (0, 1)
    have h11 := congrArg (JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm (hI e₁ e₁)
    have h12 := congrArg (JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm (hI e₁ e₂)
    simp only [e₁, e₂, JacobiJordan.NilpotentTwoDim.symm_mul,
      JacobiJordan.NilpotentTwoDim.symm_add, JacobiJordan.NilpotentTwoDim.symm_smul,
      symm_twoDimOp, Equiv.symm_apply_apply, Prod.mk_add_mk, Prod.smul_mk,
      smul_eq_mul, Prod.mk.injEq] at h11 h12
    have hb₁ : b₁ = 0 := by nlinarith [h12.1]
    have ha₁ : a₁ ^ 2 = (2 * a₁ + w) * b₂ := by linarith [h11.2]
    exact ⟨hb₁, ha₁⟩
  · rintro ⟨hb₁, ha₁⟩ x y
    apply (JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm.injective
    ext
    · simp [hb₁]
    · simp only [JacobiJordan.NilpotentTwoDim.symm_mul, JacobiJordan.NilpotentTwoDim.symm_add,
        JacobiJordan.NilpotentTwoDim.symm_smul, symm_twoDimOp, Prod.mk_add_mk, Prod.smul_mk,
        smul_eq_mul, hb₁, zero_mul, add_zero]
      linear_combination
        (((JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm x).1 *
          ((JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm y).1) * ha₁

/-- Example 2.5 (`w = 0`, first branch): `[[0, 0], [a₂, b₂]]` is `0`-weighted Rota–Baxter. -/
theorem ex25_weight_zero_family1 (a₂ b₂ : ℝ) :
    IsWeightedRotaBaxterOp (0 : ℝ) (twoDimOp 0 a₂ 0 b₂) :=
  (ex25_isWeightedRotaBaxterOp_iff 0 0 a₂ 0 b₂).mpr ⟨rfl, by ring⟩

/-- Example 2.5 (`w = 0`, second branch): `[[2 a₁, 0], [a₂, a₁]]` is `0`-weighted Rota–Baxter. -/
theorem ex25_weight_zero_family2 (a₁ a₂ : ℝ) :
    IsWeightedRotaBaxterOp (0 : ℝ) (twoDimOp (2 * a₁) a₂ 0 a₁) :=
  (ex25_isWeightedRotaBaxterOp_iff 0 (2 * a₁) a₂ 0 a₁).mpr ⟨rfl, by ring⟩

/-- Example 2.5 (`2 a₁ + w ≠ 0`): `[[a₁, 0], [a₂, a₁² / (2 a₁ + w)]]` is `w`-weighted
Rota–Baxter. -/
theorem ex25_nonzero_weight_family {w a₁ : ℝ} (h : 2 * a₁ + w ≠ 0) (a₂ : ℝ) :
    IsWeightedRotaBaxterOp w (twoDimOp a₁ a₂ 0 (a₁ ^ 2 / (2 * a₁ + w))) :=
  (ex25_isWeightedRotaBaxterOp_iff w a₁ a₂ 0 (a₁ ^ 2 / (2 * a₁ + w))).mpr
    ⟨rfl, (mul_div_cancel₀ (a₁ ^ 2) h).symm⟩

/-- Example 2.5 (`w = 0`, complete classification): `twoDimOp a₁ a₂ b₁ b₂` is a `0`-weighted
Rota–Baxter operator if and only if either `a₁ = 0 ∧ b₁ = 0` or
`b₁ = 0 ∧ a₁ ≠ 0 ∧ a₁ = 2 * b₂`. -/
theorem ex25_weight_zero_iff (a₁ a₂ b₁ b₂ : ℝ) :
    IsWeightedRotaBaxterOp (0 : ℝ) (twoDimOp a₁ a₂ b₁ b₂) ↔
      (a₁ = 0 ∧ b₁ = 0) ∨ (b₁ = 0 ∧ a₁ ≠ 0 ∧ a₁ = 2 * b₂) := by
  rw [ex25_isWeightedRotaBaxterOp_iff]
  constructor
  · rintro ⟨hb₁, h⟩
    by_cases ha₁ : a₁ = 0
    · exact Or.inl ⟨ha₁, hb₁⟩
    · refine Or.inr ⟨hb₁, ha₁, mul_left_cancel₀ ha₁ ?_⟩
      linarith
  · rintro (⟨rfl, hb₁⟩ | ⟨hb₁, _, h⟩)
    · exact ⟨hb₁, by ring⟩
    · exact ⟨hb₁, by rw [h]; ring⟩

/-- Example 2.5 (`w ≠ 0`, complete classification): `twoDimOp a₁ a₂ b₁ b₂` is a `w`-weighted
Rota–Baxter operator if and only if `b₁ = 0`, `2 * a₁ + w ≠ 0`, and
`b₂ = a₁ ^ 2 / (2 * a₁ + w)`. -/
theorem ex25_nonzero_weight_iff {w : ℝ} (hw : w ≠ 0) (a₁ a₂ b₁ b₂ : ℝ) :
    IsWeightedRotaBaxterOp w (twoDimOp a₁ a₂ b₁ b₂) ↔
      b₁ = 0 ∧ 2 * a₁ + w ≠ 0 ∧ b₂ = a₁ ^ 2 / (2 * a₁ + w) := by
  rw [ex25_isWeightedRotaBaxterOp_iff]
  constructor
  · rintro ⟨hb₁, h⟩
    have hden : 2 * a₁ + w ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at h
      have ha₁ : a₁ = 0 := sq_eq_zero_iff.mp h
      exact hw (by linarith)
    refine ⟨hb₁, hden, ?_⟩
    exact (eq_div_iff hden).mpr (by linarith)
  · rintro ⟨hb₁, hden, rfl⟩
    exact ⟨hb₁, (mul_div_cancel₀ (a₁ ^ 2) hden).symm⟩

/-- Counterexample for Example 2.5 (`Art3_Corrig__.tex:114, 119`): at `w = 2, a₁ = -1`, we have
`a₁ ≠ w / 2` (`-1 ≠ 1`), yet `2 * a₁ + w = 0`, so no choice of `(a₂, b₂)` gives a `2`-weighted
Rota–Baxter operator `[[a₁, 0], [a₂, b₂]]`. -/
theorem ex25_erratum_counterexample :
    (-1 : ℝ) ≠ (2 : ℝ) / 2 ∧
      ∀ a₂ b₂ : ℝ, ¬IsWeightedRotaBaxterOp (2 : ℝ) (twoDimOp (-1) a₂ 0 b₂) := by
  refine ⟨by norm_num, fun a₂ b₂ h ↦ ?_⟩
  have hcond := (ex25_isWeightedRotaBaxterOp_iff 2 (-1) a₂ 0 b₂).mp h
  norm_num at hcond

end Example25

/-! ### 2. Example 2.6: 4-dimensional Jacobi–Jordan algebra with `e₁ * e₁ = e₂` -/

section Example26

/-- The 4-dimensional Jacobi–Jordan algebra `ℝ × ℝ × ℝ × ℝ` with basis `{e₁, e₂, e₃, e₄}` and
sole nonzero product `e₁ * e₁ = e₂` (Example 2.6). -/
@[expose] def FourDimOneProdAlg : Type := ℝ × ℝ × ℝ × ℝ

namespace FourDimOneProdAlg

/-- Canonical equivalence between `ℝ × ℝ × ℝ × ℝ` and `FourDimOneProdAlg`. -/
@[expose] def ofProd : ℝ × ℝ × ℝ × ℝ ≃ FourDimOneProdAlg := Equiv.refl _

instance instAddCommGroup : AddCommGroup FourDimOneProdAlg :=
  inferInstanceAs (AddCommGroup (ℝ × ℝ × ℝ × ℝ))

instance instModule : Module ℝ FourDimOneProdAlg :=
  inferInstanceAs (Module ℝ (ℝ × ℝ × ℝ × ℝ))

instance instMul : Mul FourDimOneProdAlg where
  mul x y := ofProd (0, (ofProd.symm x).1 * (ofProd.symm y).1, 0, 0)

@[simp, grind =] theorem symm_zero : ofProd.symm (0 : FourDimOneProdAlg) = 0 := rfl

@[simp, grind =] theorem symm_add (x y : FourDimOneProdAlg) :
    ofProd.symm (x + y) = ofProd.symm x + ofProd.symm y := rfl

@[simp, grind =] theorem symm_smul (r : ℝ) (x : FourDimOneProdAlg) :
    ofProd.symm (r • x) = r • ofProd.symm x := rfl

@[simp, grind =] theorem symm_mul (x y : FourDimOneProdAlg) :
    ofProd.symm (x * y) = (0, (ofProd.symm x).1 * (ofProd.symm y).1, 0, 0) := rfl

instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing FourDimOneProdAlg where
  left_distrib x y z := ofProd.symm.injective <| by ext <;> simp [mul_add]
  right_distrib x y z := ofProd.symm.injective <| by ext <;> simp [add_mul]
  zero_mul x := ofProd.symm.injective <| by ext <;> simp
  mul_zero x := ofProd.symm.injective <| by ext <;> simp
  mul_comm x y := ofProd.symm.injective <| by ext <;> simp [mul_comm]

instance instIsScalarTower : IsScalarTower ℝ FourDimOneProdAlg FourDimOneProdAlg where
  smul_assoc r x y := ofProd.symm.injective <| by ext <;> simp [mul_assoc]

instance instSMulCommClass : SMulCommClass ℝ FourDimOneProdAlg FourDimOneProdAlg where
  smul_comm r x y := ofProd.symm.injective <| by ext <;> simp [mul_left_comm]

instance instIsJacobiJordan : IsJacobiJordan FourDimOneProdAlg where
  jacobi x y z := ofProd.symm.injective <| by ext <;> simp

end FourDimOneProdAlg

/-- The `ℝ`-linear endomorphism of `FourDimOneProdAlg` with columns `a, b, c, d : Fin 4 → ℝ`
in the basis `{e₁, e₂, e₃, e₄}`. -/
@[expose] def fourDimOneProdOp (a b c d : Fin 4 → ℝ) :
    FourDimOneProdAlg →ₗ[ℝ] FourDimOneProdAlg where
  toFun x :=
    let v := FourDimOneProdAlg.ofProd.symm x
    FourDimOneProdAlg.ofProd
      (a 0 * v.1 + b 0 * v.2.1 + c 0 * v.2.2.1 + d 0 * v.2.2.2,
        a 1 * v.1 + b 1 * v.2.1 + c 1 * v.2.2.1 + d 1 * v.2.2.2,
        a 2 * v.1 + b 2 * v.2.1 + c 2 * v.2.2.1 + d 2 * v.2.2.2,
        a 3 * v.1 + b 3 * v.2.1 + c 3 * v.2.2.1 + d 3 * v.2.2.2)
  map_add' x y := FourDimOneProdAlg.ofProd.symm.injective <| by
    ext <;> (simp; ring)
  map_smul' r x := FourDimOneProdAlg.ofProd.symm.injective <| by
    ext <;> (simp; ring)

@[simp, grind =]
theorem symm_fourDimOneProdOp (a b c d : Fin 4 → ℝ) (x : FourDimOneProdAlg) :
    FourDimOneProdAlg.ofProd.symm (fourDimOneProdOp a b c d x) =
      let v := FourDimOneProdAlg.ofProd.symm x
      (a 0 * v.1 + b 0 * v.2.1 + c 0 * v.2.2.1 + d 0 * v.2.2.2,
        a 1 * v.1 + b 1 * v.2.1 + c 1 * v.2.2.1 + d 1 * v.2.2.2,
        a 2 * v.1 + b 2 * v.2.1 + c 2 * v.2.2.1 + d 2 * v.2.2.2,
        a 3 * v.1 + b 3 * v.2.1 + c 3 * v.2.2.1 + d 3 * v.2.2.2) :=
  rfl

/-- Example 2.6 (`\label{G}`, corrected): exact necessary and sufficient conditions for
`fourDimOneProdOp a b c d` to be a `w`-weighted Rota–Baxter operator. -/
theorem ex26_isWeightedRotaBaxterOp_iff (w : ℝ) (a b c d : Fin 4 → ℝ) :
    IsWeightedRotaBaxterOp w (fourDimOneProdOp a b c d) ↔
      b 0 = 0 ∧ c 0 = 0 ∧ d 0 = 0 ∧
        a 0 ^ 2 = (2 * a 0 + w) * b 1 ∧
        (2 * a 0 + w) * b 2 = 0 ∧ (2 * a 0 + w) * b 3 = 0 := by
  constructor
  · intro hI
    let e₁ := FourDimOneProdAlg.ofProd (1, 0, 0, 0)
    let e₂ := FourDimOneProdAlg.ofProd (0, 1, 0, 0)
    let e₃ := FourDimOneProdAlg.ofProd (0, 0, 1, 0)
    let e₄ := FourDimOneProdAlg.ofProd (0, 0, 0, 1)
    have h11_2 := congrArg (fun z ↦ (FourDimOneProdAlg.ofProd.symm z).2.1) (hI e₁ e₁)
    have h11_3 := congrArg (fun z ↦ (FourDimOneProdAlg.ofProd.symm z).2.2.1) (hI e₁ e₁)
    have h11_4 := congrArg (fun z ↦ (FourDimOneProdAlg.ofProd.symm z).2.2.2) (hI e₁ e₁)
    have h22_2 := congrArg (fun z ↦ (FourDimOneProdAlg.ofProd.symm z).2.1) (hI e₂ e₂)
    have h33_2 := congrArg (fun z ↦ (FourDimOneProdAlg.ofProd.symm z).2.1) (hI e₃ e₃)
    have h44_2 := congrArg (fun z ↦ (FourDimOneProdAlg.ofProd.symm z).2.1) (hI e₄ e₄)
    simp only [e₁, e₂, e₃, e₄, FourDimOneProdAlg.symm_mul, FourDimOneProdAlg.symm_add,
      FourDimOneProdAlg.symm_smul, symm_fourDimOneProdOp, Equiv.symm_apply_apply,
      Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, one_mul, mul_one, mul_zero,
      zero_mul, add_zero, zero_add] at h11_2 h11_3 h11_4 h22_2 h33_2 h44_2
    have hb₀ : b 0 = 0 := by nlinarith [h22_2]
    have hc₀ : c 0 = 0 := by nlinarith [h33_2]
    have hd₀ : d 0 = 0 := by nlinarith [h44_2]
    refine ⟨hb₀, hc₀, hd₀, ?_, ?_, ?_⟩
    · linarith [h11_2]
    · linarith [h11_3]
    · linarith [h11_4]
  · rintro ⟨hb₀, hc₀, hd₀, ha₀, hb₂, hb₃⟩ x y
    apply FourDimOneProdAlg.ofProd.symm.injective
    let vx := FourDimOneProdAlg.ofProd.symm x
    let vy := FourDimOneProdAlg.ofProd.symm y
    simp only [FourDimOneProdAlg.symm_mul, FourDimOneProdAlg.symm_add,
      FourDimOneProdAlg.symm_smul, symm_fourDimOneProdOp, Prod.mk_add_mk, Prod.smul_mk,
      smul_eq_mul, hb₀, hc₀, hd₀, zero_mul, add_zero]
    refine Prod.ext (by simp) (Prod.ext ?_ (Prod.ext ?_ ?_))
    · linear_combination (vx.1 * vy.1) * ha₀
    · linear_combination -(vx.1 * vy.1) * hb₂
    · linear_combination -(vx.1 * vy.1) * hb₃

/-- Example 2.6 (`w = 0`, first branch): operators with `a₁ = b₁ = c₁ = d₁ = 0` are `0`-weighted
Rota–Baxter operators on `FourDimOneProdAlg`. -/
theorem ex26_weight_zero_family1 (a₂ a₃ a₄ b₂ b₃ b₄ c₂ c₃ c₄ d₂ d₃ d₄ : ℝ) :
    IsWeightedRotaBaxterOp (0 : ℝ)
      (fourDimOneProdOp ![0, a₂, a₃, a₄] ![0, b₂, b₃, b₄] ![0, c₂, c₃, c₄] ![0, d₂, d₃, d₄]) :=
  (ex26_isWeightedRotaBaxterOp_iff 0
    ![0, a₂, a₃, a₄] ![0, b₂, b₃, b₄] ![0, c₂, c₃, c₄] ![0, d₂, d₃, d₄]).mpr
    ⟨rfl, rfl, rfl, by norm_num, by norm_num, by norm_num⟩

/-- Example 2.6 (`w = 0`, second branch, repaired): operators with `b = ![0, a₁ / 2, 0, 0]` and
`c₁ = d₁ = 0` are `0`-weighted Rota–Baxter operators on `FourDimOneProdAlg`. -/
theorem ex26_weight_zero_family2 (a₁ a₂ a₃ a₄ c₂ c₃ c₄ d₂ d₃ d₄ : ℝ) :
    IsWeightedRotaBaxterOp (0 : ℝ)
      (fourDimOneProdOp ![a₁, a₂, a₃, a₄] ![0, a₁ / 2, 0, 0] ![0, c₂, c₃, c₄] ![0, d₂, d₃, d₄]) :=
  (ex26_isWeightedRotaBaxterOp_iff 0
    ![a₁, a₂, a₃, a₄] ![0, a₁ / 2, 0, 0] ![0, c₂, c₃, c₄] ![0, d₂, d₃, d₄]).mpr
    ⟨rfl, rfl, rfl, by dsimp; ring, by dsimp; ring, by dsimp; ring⟩

/-- Example 2.6 (`2 a₁ + w ≠ 0`): operators with `b = ![0, a₁² / (2 a₁ + w), 0, 0]` and
`c₁ = d₁ = 0` are `w`-weighted Rota–Baxter operators on `FourDimOneProdAlg`. -/
theorem ex26_nonzero_weight_family {w a₁ : ℝ} (h : 2 * a₁ + w ≠ 0)
    (a₂ a₃ a₄ c₂ c₃ c₄ d₂ d₃ d₄ : ℝ) :
    IsWeightedRotaBaxterOp w
      (fourDimOneProdOp ![a₁, a₂, a₃, a₄] ![0, a₁ ^ 2 / (2 * a₁ + w), 0, 0]
        ![0, c₂, c₃, c₄] ![0, d₂, d₃, d₄]) :=
  (ex26_isWeightedRotaBaxterOp_iff w
    ![a₁, a₂, a₃, a₄] ![0, a₁ ^ 2 / (2 * a₁ + w), 0, 0] ![0, c₂, c₃, c₄] ![0, d₂, d₃, d₄]).mpr
    ⟨rfl, rfl, rfl, by dsimp; exact (mul_div_cancel₀ (a₁ ^ 2) h).symm, by dsimp; ring,
      by dsimp; ring⟩

/-- Counterexample for Example 2.6 (`Art3_Corrig__.tex:145, 178–179`): for `w = 1`,
`a = ![1, 0, 0, 0]`, `b = ![0, 1 / 3, 1, 1]`, `c = 0`, `d = 0`, the source condition
`(2 a₁ + λ)(b₃ - b₄) = 0` holds since `b₃ = b₄ = 1`, yet `fourDimOneProdOp a b c d` fails to be
a `1`-weighted Rota–Baxter operator because `(2 a₁ + λ) b₃ = 3 ≠ 0`. -/
theorem ex26_erratum_counterexample :
    ¬IsWeightedRotaBaxterOp (1 : ℝ)
      (fourDimOneProdOp ![1, 0, 0, 0] ![0, 1 / 3, 1, 1] 0 0) := by
  intro h
  have hcond := (ex26_isWeightedRotaBaxterOp_iff 1 ![1, 0, 0, 0] ![0, 1 / 3, 1, 1] 0 0).mp h
  norm_num at hcond

/-- Counterexample for Example 2.6 (`w = 0`, `Art3_Corrig__.tex:164`): at `a₁ = 2`, the printed
entry `b₂ = a₁² / 2 = 2` fails the `0`-weighted Rota–Baxter identity (`2² ≠ 4 · 2`), whereas the
corrected entry `b₂ = a₁ / 2 = 1` satisfies it. -/
theorem ex26_weight_zero_erratum_counterexample :
    ¬IsWeightedRotaBaxterOp (0 : ℝ)
        (fourDimOneProdOp ![2, 0, 0, 0] ![0, (2 : ℝ) ^ 2 / 2, 0, 0] 0 0) ∧
      IsWeightedRotaBaxterOp (0 : ℝ)
        (fourDimOneProdOp ![2, 0, 0, 0] ![0, (2 : ℝ) / 2, 0, 0] 0 0) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hcond :=
      (ex26_isWeightedRotaBaxterOp_iff 0 ![2, 0, 0, 0] ![0, (2 : ℝ) ^ 2 / 2, 0, 0] 0 0).mp h
    norm_num at hcond
  · exact (ex26_isWeightedRotaBaxterOp_iff 0 ![2, 0, 0, 0] ![0, (2 : ℝ) / 2, 0, 0] 0 0).mpr
      ⟨rfl, rfl, rfl, by norm_num, by norm_num, by norm_num⟩

end Example26

/-! ### 3. Example 2.7: 4-dimensional Jacobi–Jordan algebra with `e₁ * e₁ = e₃ * e₃ = e₂` -/

section Example27

/-- The 4-dimensional Jacobi–Jordan algebra `ℝ × ℝ × ℝ × ℝ` with basis `{e₁, e₂, e₃, e₄}` and
nonzero products `e₁ * e₁ = e₂` and `e₃ * e₃ = e₂` (Example 2.7). -/
@[expose] def FourDimTwoProdAlg : Type := ℝ × ℝ × ℝ × ℝ

namespace FourDimTwoProdAlg

/-- Canonical equivalence between `ℝ × ℝ × ℝ × ℝ` and `FourDimTwoProdAlg`. -/
@[expose] def ofProd : ℝ × ℝ × ℝ × ℝ ≃ FourDimTwoProdAlg := Equiv.refl _

instance instAddCommGroup : AddCommGroup FourDimTwoProdAlg :=
  inferInstanceAs (AddCommGroup (ℝ × ℝ × ℝ × ℝ))

instance instModule : Module ℝ FourDimTwoProdAlg :=
  inferInstanceAs (Module ℝ (ℝ × ℝ × ℝ × ℝ))

instance instMul : Mul FourDimTwoProdAlg where
  mul x y :=
    let vx := ofProd.symm x
    let vy := ofProd.symm y
    ofProd (0, vx.1 * vy.1 + vx.2.2.1 * vy.2.2.1, 0, 0)

@[simp, grind =] theorem symm_zero : ofProd.symm (0 : FourDimTwoProdAlg) = 0 := rfl

@[simp, grind =] theorem symm_add (x y : FourDimTwoProdAlg) :
    ofProd.symm (x + y) = ofProd.symm x + ofProd.symm y := rfl

@[simp, grind =] theorem symm_smul (r : ℝ) (x : FourDimTwoProdAlg) :
    ofProd.symm (r • x) = r • ofProd.symm x := rfl

@[simp, grind =] theorem symm_mul (x y : FourDimTwoProdAlg) :
    ofProd.symm (x * y) =
      (0, (ofProd.symm x).1 * (ofProd.symm y).1 +
        (ofProd.symm x).2.2.1 * (ofProd.symm y).2.2.1, 0, 0) := rfl

instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing FourDimTwoProdAlg where
  left_distrib x y z := ofProd.symm.injective <| by
    refine Prod.ext (by simp) (Prod.ext ?_ (Prod.ext (by simp) (by simp)))
    simp [mul_add]; ring
  right_distrib x y z := ofProd.symm.injective <| by
    refine Prod.ext (by simp) (Prod.ext ?_ (Prod.ext (by simp) (by simp)))
    simp [add_mul]; ring
  zero_mul x := ofProd.symm.injective <| by ext <;> simp
  mul_zero x := ofProd.symm.injective <| by ext <;> simp
  mul_comm x y := ofProd.symm.injective <| by ext <;> simp [mul_comm]

instance instIsScalarTower : IsScalarTower ℝ FourDimTwoProdAlg FourDimTwoProdAlg where
  smul_assoc r x y := ofProd.symm.injective <| by
    refine Prod.ext (by simp) (Prod.ext (by simp; ring) (Prod.ext (by simp) (by simp)))

instance instSMulCommClass : SMulCommClass ℝ FourDimTwoProdAlg FourDimTwoProdAlg where
  smul_comm r x y := ofProd.symm.injective <| by
    refine Prod.ext (by simp) (Prod.ext (by simp; ring) (Prod.ext (by simp) (by simp)))

instance instIsJacobiJordan : IsJacobiJordan FourDimTwoProdAlg where
  jacobi x y z := ofProd.symm.injective <| by ext <;> simp

end FourDimTwoProdAlg

/-- The `ℝ`-linear endomorphism of `FourDimTwoProdAlg` with columns `a, b, c, d : Fin 4 → ℝ`
in the basis `{e₁, e₂, e₃, e₄}`. -/
@[expose] def fourDimTwoProdOp (a b c d : Fin 4 → ℝ) :
    FourDimTwoProdAlg →ₗ[ℝ] FourDimTwoProdAlg where
  toFun x :=
    let v := FourDimTwoProdAlg.ofProd.symm x
    FourDimTwoProdAlg.ofProd
      (a 0 * v.1 + b 0 * v.2.1 + c 0 * v.2.2.1 + d 0 * v.2.2.2,
        a 1 * v.1 + b 1 * v.2.1 + c 1 * v.2.2.1 + d 1 * v.2.2.2,
        a 2 * v.1 + b 2 * v.2.1 + c 2 * v.2.2.1 + d 2 * v.2.2.2,
        a 3 * v.1 + b 3 * v.2.1 + c 3 * v.2.2.1 + d 3 * v.2.2.2)
  map_add' x y := FourDimTwoProdAlg.ofProd.symm.injective <| by
    ext <;> (simp; ring)
  map_smul' r x := FourDimTwoProdAlg.ofProd.symm.injective <| by
    ext <;> (simp; ring)

@[simp, grind =]
theorem symm_fourDimTwoProdOp (a b c d : Fin 4 → ℝ) (x : FourDimTwoProdAlg) :
    FourDimTwoProdAlg.ofProd.symm (fourDimTwoProdOp a b c d x) =
      let v := FourDimTwoProdAlg.ofProd.symm x
      (a 0 * v.1 + b 0 * v.2.1 + c 0 * v.2.2.1 + d 0 * v.2.2.2,
        a 1 * v.1 + b 1 * v.2.1 + c 1 * v.2.2.1 + d 1 * v.2.2.2,
        a 2 * v.1 + b 2 * v.2.1 + c 2 * v.2.2.1 + d 2 * v.2.2.2,
        a 3 * v.1 + b 3 * v.2.1 + c 3 * v.2.2.1 + d 3 * v.2.2.2) :=
  rfl

/-- Example 2.7: necessary and sufficient polynomial system for
`fourDimTwoProdOp a b c d` to be a `0`-weighted Rota–Baxter operator. -/
theorem ex27_isZeroWeightedRotaBaxterOp_iff (a b c d : Fin 4 → ℝ) :
    IsWeightedRotaBaxterOp (0 : ℝ) (fourDimTwoProdOp a b c d) ↔
      b 0 = 0 ∧ b 2 = 0 ∧ d 0 = 0 ∧ d 2 = 0 ∧
        a 0 * b 3 = 0 ∧ c 2 * b 3 = 0 ∧ (c 0 + a 2) * b 3 = 0 ∧
        a 0 ^ 2 + a 2 ^ 2 - 2 * a 0 * b 1 = 0 ∧
        c 0 ^ 2 + c 2 ^ 2 - 2 * c 2 * b 1 = 0 ∧
        a 0 * c 0 + a 2 * c 2 - b 1 * (c 0 + a 2) = 0 := by
  constructor
  · intro hI
    let e₁ := FourDimTwoProdAlg.ofProd (1, 0, 0, 0)
    let e₂ := FourDimTwoProdAlg.ofProd (0, 1, 0, 0)
    let e₃ := FourDimTwoProdAlg.ofProd (0, 0, 1, 0)
    let e₄ := FourDimTwoProdAlg.ofProd (0, 0, 0, 1)
    have h11_2 := congrArg (fun z ↦ (FourDimTwoProdAlg.ofProd.symm z).2.1) (hI e₁ e₁)
    have h11_4 := congrArg (fun z ↦ (FourDimTwoProdAlg.ofProd.symm z).2.2.2) (hI e₁ e₁)
    have h13_2 := congrArg (fun z ↦ (FourDimTwoProdAlg.ofProd.symm z).2.1) (hI e₁ e₃)
    have h13_4 := congrArg (fun z ↦ (FourDimTwoProdAlg.ofProd.symm z).2.2.2) (hI e₁ e₃)
    have h22_2 := congrArg (fun z ↦ (FourDimTwoProdAlg.ofProd.symm z).2.1) (hI e₂ e₂)
    have h33_2 := congrArg (fun z ↦ (FourDimTwoProdAlg.ofProd.symm z).2.1) (hI e₃ e₃)
    have h33_4 := congrArg (fun z ↦ (FourDimTwoProdAlg.ofProd.symm z).2.2.2) (hI e₃ e₃)
    have h44_2 := congrArg (fun z ↦ (FourDimTwoProdAlg.ofProd.symm z).2.1) (hI e₄ e₄)
    simp only [e₁, e₂, e₃, e₄, FourDimTwoProdAlg.symm_mul, FourDimTwoProdAlg.symm_add,
      symm_fourDimTwoProdOp, Equiv.symm_apply_apply, Prod.mk_add_mk,
      zero_smul, one_mul, mul_one, mul_zero, zero_mul, add_zero,
      zero_add] at h11_2 h11_4 h13_2 h13_4 h22_2 h33_2 h33_4 h44_2
    have hb₀ : b 0 = 0 := by nlinarith [h22_2]
    have hb₂ : b 2 = 0 := by nlinarith [h22_2]
    have hd₀ : d 0 = 0 := by nlinarith [h44_2]
    have hd₂ : d 2 = 0 := by nlinarith [h44_2]
    exact ⟨hb₀, hb₂, hd₀, hd₂, by linarith [h11_4], by linarith [h33_4], by linarith [h13_4],
      by linarith [h11_2], by linarith [h33_2], by linarith [h13_2]⟩
  · rintro ⟨hb₀, hb₂, hd₀, hd₂, ha₀b₃, hc₂b₃, hca_b₃, heq1, heq2, heq3⟩ x y
    apply FourDimTwoProdAlg.ofProd.symm.injective
    let vx := FourDimTwoProdAlg.ofProd.symm x
    let vy := FourDimTwoProdAlg.ofProd.symm y
    simp only [FourDimTwoProdAlg.symm_mul, FourDimTwoProdAlg.symm_add, symm_fourDimTwoProdOp,
      Prod.mk_add_mk, zero_smul, add_zero, hb₀, hb₂, hd₀, hd₂, zero_mul]
    refine Prod.ext (by simp) (Prod.ext ?_ (Prod.ext (by simp) ?_))
    · linear_combination (vx.1 * vy.1) * heq1 + (vx.2.2.1 * vy.2.2.1) * heq2 +
        (vx.1 * vy.2.2.1 + vx.2.2.1 * vy.1) * heq3
    · linear_combination -(2 * vx.1 * vy.1) * ha₀b₃ - (2 * vx.2.2.1 * vy.2.2.1) * hc₂b₃ -
        (vx.1 * vy.2.2.1 + vx.2.2.1 * vy.1) * hca_b₃

/-- Example 2.7: the explicit 8-parameter family of `0`-weighted Rota–Baxter
operators on `FourDimTwoProdAlg` (covering both `b₂ = 0` and `b₂ * b₄ ≠ 0`). -/
theorem ex27_explicit_family (a₂ a₄ b₂ b₄ c₂ c₄ d₂ d₄ : ℝ) :
    IsWeightedRotaBaxterOp (0 : ℝ)
      (fourDimTwoProdOp ![0, a₂, 0, a₄] ![0, b₂, 0, b₄] ![0, c₂, 0, c₄] ![0, d₂, 0, d₄]) :=
  (ex27_isZeroWeightedRotaBaxterOp_iff
    ![0, a₂, 0, a₄] ![0, b₂, 0, b₄] ![0, c₂, 0, c₄] ![0, d₂, 0, d₄]).mpr
    ⟨rfl, rfl, rfl, rfl, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩

end Example27

/-! ### 4. Non-degenerate intended-domain witnesses for Sections 2–3 -/

section NonDegenerateWitnesses

/-- Non-degenerate witness for Sections 2–3: on the non-abelian Jacobi–Jordan algebra
`NilpotentTwoDim ℝ`, the operator `I = twoDimOp 1 0 0 (1 / 3)` is a nonzero `1`-weighted
Rota–Baxter operator, giving a representation `(A, adjointRep, I)` and a `1`-weighted
Rota–Baxter paired operator `(I, I)`. -/
theorem nondegenerate_witness_rep_and_paired :
    let A := JacobiJordan.NilpotentTwoDim ℝ
    let I := twoDimOp 1 0 0 (1 / 3)
    let ρ := JacobiJordan.adjointRep ℝ A
    I ≠ 0 ∧ (∃ x y : A, x * y ≠ 0) ∧ IsWeightedRotaBaxterOp (1 : ℝ) I ∧
      IsRBJacobiJordanRep (1 : ℝ) I ρ I ∧ IsPairedRotaBaxterOp (1 : ℝ) ρ I I := by
  intro A I ρ
  let e₁ : A := JacobiJordan.NilpotentTwoDim.ofProd ℝ (1, 0)
  have hI_ne : I ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun z ↦ ((JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm z).1)
      (LinearMap.congr_fun h0 e₁)
    simp only [I, e₁, symm_twoDimOp, Equiv.symm_apply_apply, LinearMap.zero_apply,
      JacobiJordan.NilpotentTwoDim.symm_zero, Prod.fst_zero] at h1
    norm_num at h1
  have hmul : ∃ x y : A, x * y ≠ 0 := ⟨e₁, e₁, fun h0 ↦ by
    have h2 := congrArg (fun z ↦ ((JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm z).2) h0
    simp only [A, e₁, JacobiJordan.NilpotentTwoDim.symm_mul, Equiv.symm_apply_apply,
      JacobiJordan.NilpotentTwoDim.symm_zero, Prod.snd_zero] at h2
    norm_num at h2⟩
  have hI : IsWeightedRotaBaxterOp (1 : ℝ) I :=
    (ex25_isWeightedRotaBaxterOp_iff 1 1 0 0 (1 / 3)).mpr ⟨rfl, by norm_num⟩
  have hrep : IsRBJacobiJordanRep (1 : ℝ) I ρ I := example_adjoint_isRBJacobiJordanRep hI
  have hpaired : IsPairedRotaBaxterOp (1 : ℝ) ρ I I :=
    (prop_isPairedRotaBaxterOp_iff 1 JacobiJordan.isRep_adjointRep I I).mpr
      ⟨⟨inferInstance, hI⟩, hrep⟩
  exact ⟨hI_ne, hmul, hI, hrep, hpaired⟩

/-- Non-degenerate witness for Proposition 2.20: on `NilpotentTwoDim ℝ`, `I₁ = -id` is a nonzero
quasi-idempotent `1`-weighted Rota–Baxter operator with nontrivial range products, and `I₂ = id` is
a nonzero idempotent `(-1)`-weighted Rota–Baxter operator with nontrivial range products. -/
theorem nondegenerate_witness_quasiIdempotent_and_idempotent :
    let A := JacobiJordan.NilpotentTwoDim ℝ
    let I₁ : A →ₗ[ℝ] A := -(LinearMap.id : A →ₗ[ℝ] A)
    let I₂ : A →ₗ[ℝ] A := (LinearMap.id : A →ₗ[ℝ] A)
    (I₁ ≠ 0 ∧ I₁.comp I₁ = -I₁ ∧ IsWeightedRotaBaxterOp (1 : ℝ) I₁ ∧
      ∃ x ∈ LinearMap.range I₁, ∃ y ∈ LinearMap.range I₁, I₁ x * I₁ y ≠ 0) ∧
    (I₂ ≠ 0 ∧ I₂.comp I₂ = I₂ ∧ IsWeightedRotaBaxterOp (-1 : ℝ) I₂ ∧
      ∃ x ∈ LinearMap.range I₂, ∃ y ∈ LinearMap.range I₂, I₂ (x * y) ≠ 0) := by
  intro A I₁ I₂
  let e₁ : A := JacobiJordan.NilpotentTwoDim.ofProd ℝ (1, 0)
  have he₁_ne : e₁ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun z ↦ ((JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm z).1) h0
    simp only [e₁, Equiv.symm_apply_apply, JacobiJordan.NilpotentTwoDim.symm_zero,
      Prod.fst_zero] at h1
    norm_num at h1
  have he₁_sq_ne : e₁ * e₁ ≠ 0 := fun h0 ↦ by
    have h2 := congrArg (fun z ↦ ((JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm z).2) h0
    simp only [A, e₁, JacobiJordan.NilpotentTwoDim.symm_mul, Equiv.symm_apply_apply,
      JacobiJordan.NilpotentTwoDim.symm_zero, Prod.snd_zero] at h2
    norm_num at h2
  refine ⟨⟨fun h0 ↦ ?_, by ext x; simp [I₁], fun x y ↦ ?_, ?_⟩,
    ⟨fun h0 ↦ ?_, rfl, example_id_isWeightedRotaBaxterOp, ?_⟩⟩
  · have h1 := LinearMap.congr_fun h0 e₁
    simp only [I₁, LinearMap.neg_apply, LinearMap.id_coe, id_eq, LinearMap.zero_apply,
      neg_eq_zero] at h1
    exact he₁_ne h1
  · simp only [I₁, LinearMap.neg_apply, LinearMap.id_coe, id_eq, neg_mul, mul_neg, one_smul]
    abel
  · exact ⟨e₁, ⟨-e₁, by simp [I₁]⟩, e₁, ⟨-e₁, by simp [I₁]⟩, by simpa [I₁] using he₁_sq_ne⟩
  · have h1 := LinearMap.congr_fun h0 e₁
    simp only [I₂, LinearMap.id_coe, id_eq, LinearMap.zero_apply] at h1
    exact he₁_ne h1
  · exact ⟨e₁, ⟨e₁, rfl⟩, e₁, ⟨e₁, rfl⟩, by simpa [I₂] using he₁_sq_ne⟩

end NonDegenerateWitnesses

/-! ### 5. Counterexamples for Proposition 2.13 and Proposition 3.4 -/

section Counterexamples

/-- Counterexample for Proposition 2.13 (`Art3_Corrig__.tex:286`): on the 3-dimensional
representation `ρ(x₁, x₂)(u₁, u₂, u₃) = (0, x₁ u₁, x₁ u₂ - 2 x₂ u₁)` of `NilpotentTwoDim ℝ`
(which yields a `(-1)`-weighted Rota–Baxter representation with `I = id, T = id`), the printed
sign-flipped endomorphism map `(\hat{ρ}(x) f) u = -f (ρ x u)` on `Module.End ℝ (ℝ × ℝ × ℝ)` fails
to be a representation, whereas `JacobiJordan.endRep ρ` (`+f (ρ x u)`) is a representation. -/
theorem prop213_erratum_counterexample :
    let A := JacobiJordan.NilpotentTwoDim ℝ
    let ρ : A →ₗ[ℝ] Module.End ℝ (ℝ × ℝ × ℝ) :=
      { toFun := fun x ↦
          let v := (JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm x
          { toFun := fun u ↦ (0, v.1 * u.1, v.1 * u.2.1 - 2 * v.2 * u.1)
            map_add' := fun u₁ u₂ ↦ by
              refine Prod.ext (by simp) (Prod.ext ?_ ?_) <;> (simp; ring)
            map_smul' := fun r u ↦ by
              refine Prod.ext (by simp) (Prod.ext ?_ ?_) <;> (simp; ring) }
        map_add' := fun x y ↦ LinearMap.ext fun u ↦ by
          simp only [A, JacobiJordan.NilpotentTwoDim.symm_add, Prod.fst_add, Prod.snd_add]
          refine Prod.ext (by simp) (Prod.ext ?_ ?_) <;> (simp; ring)
        map_smul' := fun r x ↦ LinearMap.ext fun u ↦ by
          simp only [A, JacobiJordan.NilpotentTwoDim.symm_smul, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul, RingHom.id_apply]
          refine Prod.ext (by simp) (Prod.ext ?_ ?_) <;> (simp; ring) }
    let negEnd : A →ₗ[ℝ] Module.End ℝ (Module.End ℝ (ℝ × ℝ × ℝ)) :=
      { toFun := fun x ↦
          { toFun := fun f ↦ -f.comp (ρ x)
            map_add' := fun f g ↦ LinearMap.ext fun u ↦ by simp; abel
            map_smul' := fun r f ↦ LinearMap.ext fun u ↦ by simp }
        map_add' := fun x y ↦ LinearMap.ext fun f ↦ LinearMap.ext fun u ↦ by
          simp [map_add]; abel
        map_smul' := fun r x ↦ LinearMap.ext fun f ↦ LinearMap.ext fun u ↦ by
          simp [map_smul] }
    JacobiJordan.IsRep ρ ∧
      IsRBJacobiJordanRep (-1 : ℝ) (LinearMap.id : A →ₗ[ℝ] A) ρ
        (LinearMap.id : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ)) ∧
      ¬JacobiJordan.IsRep negEnd ∧ JacobiJordan.IsRep (JacobiJordan.endRep ρ) := by
  intro A ρ negEnd
  have hρ : JacobiJordan.IsRep ρ := by
    rw [JacobiJordan.isRep_iff]
    intro x y u
    simp only [ρ, A, LinearMap.coe_mk, AddHom.coe_mk, JacobiJordan.NilpotentTwoDim.symm_mul]
    refine Prod.ext (by simp) (Prod.ext (by simp) (by simp; ring))
  refine ⟨hρ, example_id_isRBJacobiJordanRep hρ, fun h ↦ ?_, JacobiJordan.isRep_endRep hρ⟩
  let e₁ : A := JacobiJordan.NilpotentTwoDim.ofProd ℝ (1, 0)
  have h11 := congrArg (fun u : ℝ × ℝ × ℝ ↦ u.2.2)
    (LinearMap.congr_fun ((JacobiJordan.isRep_iff negEnd).mp h e₁ e₁ LinearMap.id) (1, 0, 0))
  simp only [negEnd, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply, LinearMap.neg_apply,
    LinearMap.comp_apply, LinearMap.id_coe, id_eq, e₁, ρ] at h11
  rw [JacobiJordan.NilpotentTwoDim.symm_mul] at h11
  simp only [Equiv.symm_apply_apply] at h11
  norm_num at h11

/-- Counterexample for Proposition 3.4 (`\label{ds}`, `Art3_Corrig__.tex:556`; declaration name
`prop33_erratum_counterexample` retained for stability): replacing
`x * y' + x' * y + w • (x' * y')` with the printed `x * y' + x * y' + w • (x' * y')` on `A × A`
violates commutativity on `NilpotentTwoDim ℝ` for every weight `w : ℝ`. -/
theorem prop33_erratum_counterexample (w : ℝ) :
    let A := JacobiJordan.NilpotentTwoDim ℝ
    let misprintedMul (p q : A × A) : A × A :=
      (p.1 * q.1, p.1 * q.2 + p.1 * q.2 + w • (p.2 * q.2))
    let e₁ := JacobiJordan.NilpotentTwoDim.ofProd ℝ (1, 0)
    misprintedMul (e₁, 0) (0, e₁) ≠ misprintedMul (0, e₁) (e₁, 0) := by
  intro A misprintedMul e₁ h
  have h2 := congrArg (fun p ↦ ((JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm p.2).2) h
  simp only [misprintedMul, e₁, A, mul_zero, zero_mul, smul_zero, add_zero,
    JacobiJordan.NilpotentTwoDim.symm_add, JacobiJordan.NilpotentTwoDim.symm_mul,
    JacobiJordan.NilpotentTwoDim.symm_zero, Prod.snd_add, Prod.snd_zero] at h2
  norm_num at h2

end Counterexamples

end Papers.arxiv_2508_09394
