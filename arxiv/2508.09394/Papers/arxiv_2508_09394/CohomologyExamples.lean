module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jules Anitchéou, Sylvain Attan,
   "Representations of weighted Rota-Baxter Jacobi-Jordan algebras", arXiv:2508.09394,
   https://arxiv.org/abs/2508.09394. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2508_09394.Examples
public import Papers.arxiv_2508_09394.ZigzagCohomology

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Low-Dimensional Cohomology Examples (Section 4)

Formalizes Examples 4.6, 4.7, and 4.8 from Section 4 of Jules Anitchéou and Sylvain Attan,
*Representations of weighted Rota-Baxter Jacobi-Jordan algebras* (`arXiv:2508.09394v1`).
-/

public section

namespace Papers.arxiv_2508_09394

/-! ### 1. Examples 4.6 and 4.7: Antiderivations and `H¹_{RB}(A)` on `NilpotentTwoDim ℝ` -/

section Examples46And47

private lemma twoDim_symm_neg (z : JacobiJordan.NilpotentTwoDim ℝ) :
    (JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm (-z) =
      -(JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm z := rfl

private lemma twoDim_symm_sub (u v : JacobiJordan.NilpotentTwoDim ℝ) :
    (JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm (u - v) =
      (JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm u -
        (JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm v := rfl

private lemma twoDimOp_eq_zero : twoDimOp 0 0 0 0 = 0 := by
  apply LinearMap.ext; intro x
  apply (JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm.injective; ext <;> simp [symm_twoDimOp]

private lemma eq_twoDimOp
    (f : JacobiJordan.NilpotentTwoDim ℝ →ₗ[ℝ] JacobiJordan.NilpotentTwoDim ℝ) :
    let e₁ := JacobiJordan.NilpotentTwoDim.ofProd ℝ (1, 0)
    let e₂ := JacobiJordan.NilpotentTwoDim.ofProd ℝ (0, 1)
    let c₁ := (JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm (f e₁)
    let c₂ := (JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm (f e₂)
    f = twoDimOp c₁.1 c₁.2 c₂.1 c₂.2 := by
  intro e₁ e₂ c₁ c₂
  apply LinearMap.ext; intro x
  let v := (JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm x
  have hx : x = v.1 • e₁ + v.2 • e₂ := (JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm.injective <|
    by ext <;> simp [v, e₁, e₂]
  apply (JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm.injective
  conv_lhs => rw [hx]
  simp only [map_add, map_smul, JacobiJordan.NilpotentTwoDim.symm_add,
    JacobiJordan.NilpotentTwoDim.symm_smul, symm_twoDimOp]
  ext <;> (simp [c₁, c₂, v]; ring)

/-- Example 4.6 (`\label{cant}`, corrected): classification of adjoint antiderivations on
`NilpotentTwoDim ℝ` with `I = [[0, 0], [b, d]]` (`d ≠ 0`). -/
theorem ex46_isRBAntiderivation_iff (b d : ℝ) (hd : d ≠ 0)
    (a₁₁ a₁₂ a₂₁ a₂₂ x₁ x₂ : ℝ) :
    IsRBAntiderivation (twoDimOp 0 b 0 d)
      (JacobiJordan.adjointRep ℝ (JacobiJordan.NilpotentTwoDim ℝ))
      (twoDimOp 0 b 0 d)
      (twoDimOp a₁₁ a₂₁ a₁₂ a₂₂, JacobiJordan.NilpotentTwoDim.ofProd ℝ (x₁, x₂)) ↔
      a₁₂ = 0 ∧ a₂₂ = -2 * a₁₁ ∧ x₁ = -a₂₁ - 3 * a₁₁ * b / d := by
  constructor
  · rintro ⟨hder, hrb⟩
    let e₁ := JacobiJordan.NilpotentTwoDim.ofProd ℝ (1, 0)
    have hd11 := congrArg (JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm (hder e₁ e₁)
    have hr1 := congrArg (JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm (hrb e₁)
    simp only [sub_eq_add_neg, e₁, JacobiJordan.NilpotentTwoDim.symm_mul,
      JacobiJordan.NilpotentTwoDim.symm_add, twoDim_symm_neg, JacobiJordan.adjointRep_apply,
      symm_twoDimOp, Equiv.symm_apply_apply, Prod.neg_mk, Prod.mk_add_mk,
      Prod.mk.injEq] at hd11 hr1
    simp only [one_mul, mul_one, mul_zero, add_zero, zero_add, zero_mul, neg_zero] at hd11 hr1
    have ha₁₂ : a₁₂ = 0 := by linarith [hd11.1]
    have ha₂₂ : a₂₂ = -2 * a₁₁ := by linarith [hd11.2]
    rw [ha₂₂] at hr1
    have hx₁ : x₁ = -a₂₁ - 3 * a₁₁ * b / d := by
      have hlin : d * (x₁ + a₂₁) + 3 * a₁₁ * b = 0 := by
        linarith [hr1.2, mul_comm a₂₁ d, mul_comm b a₁₁]
      refine mul_left_cancel₀ hd ?_
      calc d * x₁ = -d * a₂₁ - 3 * a₁₁ * b := by linarith
        _ = d * (-a₂₁ - 3 * a₁₁ * b / d) := by field_simp [hd]
    exact ⟨ha₁₂, ha₂₂, hx₁⟩
  · rintro ⟨ha₁₂, ha₂₂, hx₁⟩
    refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
    · apply (JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm.injective
      simp only [sub_eq_add_neg, JacobiJordan.NilpotentTwoDim.symm_mul,
        JacobiJordan.NilpotentTwoDim.symm_add, twoDim_symm_neg, JacobiJordan.adjointRep_apply,
        symm_twoDimOp, Prod.neg_mk, Prod.mk_add_mk, ha₁₂, ha₂₂]
      exact Prod.ext (by ring) (by ring)
    · apply (JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm.injective
      simp only [sub_eq_add_neg, JacobiJordan.NilpotentTwoDim.symm_mul,
        JacobiJordan.NilpotentTwoDim.symm_add, twoDim_symm_neg, JacobiJordan.adjointRep_apply,
        symm_twoDimOp, Equiv.symm_apply_apply, Prod.neg_mk, Prod.mk_add_mk, ha₁₂, ha₂₂, hx₁]
      refine Prod.ext (by ring) ?_; field_simp [hd]; ring

/-- Example 4.6: inner adjoint antiderivation induced by `x = x₁ e₁ + x₂ e₂`. -/
theorem ex46_innerRBAntiderivation (x₁ x₂ : ℝ) :
    innerRBAntiderivation
      (JacobiJordan.adjointRep ℝ (JacobiJordan.NilpotentTwoDim ℝ))
      (JacobiJordan.NilpotentTwoDim.ofProd ℝ (x₁, x₂)) =
      (twoDimOp 0 x₁ 0 0, JacobiJordan.NilpotentTwoDim.ofProd ℝ (-x₁, -x₂)) := by
  ext y
  · apply (JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm.injective
    ext <;> simp [innerRBAntiderivation_fst, mul_comm]
  · rfl

private lemma ex46_antideriv_eq (b d : ℝ) (hd : d ≠ 0)
    (p : rbAdjointAntiderivationSubmodule (twoDimOp 0 b 0 d)) :
    let e₁ := JacobiJordan.NilpotentTwoDim.ofProd ℝ (1, 0)
    let a₁₁ := ((JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm (p.1.1 e₁)).1
    let a₂₁ := ((JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm (p.1.1 e₁)).2
    let x₂ := ((JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm p.1.2).2
    p.1 = (twoDimOp a₁₁ a₂₁ 0 (-2 * a₁₁),
      JacobiJordan.NilpotentTwoDim.ofProd ℝ (-a₂₁ - 3 * a₁₁ * b / d, x₂)) := by
  intro e₁ a₁₁ a₂₁ x₂
  let c₂ := (JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm
    (p.1.1 (JacobiJordan.NilpotentTwoDim.ofProd ℝ (0, 1)))
  let vx := (JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm p.1.2
  have hf : p.1.1 = twoDimOp a₁₁ a₂₁ c₂.1 c₂.2 := eq_twoDimOp p.1.1
  have hx : p.1.2 = JacobiJordan.NilpotentTwoDim.ofProd ℝ (vx.1, x₂) :=
    (JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm.injective (by simp [vx, x₂])
  have hp : IsRBAntiderivation (twoDimOp 0 b 0 d)
      (JacobiJordan.adjointRep ℝ (JacobiJordan.NilpotentTwoDim ℝ)) (twoDimOp 0 b 0 d)
      (twoDimOp a₁₁ a₂₁ c₂.1 c₂.2, JacobiJordan.NilpotentTwoDim.ofProd ℝ (vx.1, x₂)) := by
    rw [← hf, ← hx]; exact p.2
  obtain ⟨h12, h22, hx1⟩ := (ex46_isRBAntiderivation_iff b d hd a₁₁ c₂.1 a₂₁ c₂.2 vx.1 x₂).mp hp
  exact Prod.ext (by rw [hf, h12, h22]) (by rw [hx, hx1])

/-- Example 4.6: explicit `ℝ`-linear equivalence `ADer(A) ≃ₗ[ℝ] ℝ × ℝ × ℝ`. -/
noncomputable def ex46_antiderivationEquiv (b d : ℝ) (hd : d ≠ 0) :
    rbAdjointAntiderivationSubmodule (twoDimOp 0 b 0 d) ≃ₗ[ℝ] ℝ × ℝ × ℝ where
  toFun p :=
    let e₁ := JacobiJordan.NilpotentTwoDim.ofProd ℝ (1, 0)
    (((JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm (p.1.1 e₁)).1,
      ((JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm (p.1.1 e₁)).2,
      ((JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm p.1.2).2)
  map_add' p q := by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  map_smul' r p := by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  invFun v :=
    ⟨(twoDimOp v.1 v.2.1 0 (-2 * v.1),
      JacobiJordan.NilpotentTwoDim.ofProd ℝ (-v.2.1 - 3 * v.1 * b / d, v.2.2)),
      (ex46_isRBAntiderivation_iff b d hd v.1 0 v.2.1 (-2 * v.1)
        (-v.2.1 - 3 * v.1 * b / d) v.2.2).mpr ⟨rfl, rfl, rfl⟩⟩
  left_inv p := Subtype.ext (ex46_antideriv_eq b d hd p).symm
  right_inv v := by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [symm_twoDimOp]

/-- Example 4.6 (corrected): `dim_ℝ ADer(A) = 3` for `NilpotentTwoDim ℝ` (`d ≠ 0`). -/
theorem ex46_finrank_antiderivation (b d : ℝ) (hd : d ≠ 0) :
    Module.finrank ℝ (rbAdjointAntiderivationSubmodule (twoDimOp 0 b 0 d)) = 3 :=
  (ex46_antiderivationEquiv b d hd).finrank_eq.trans <|
    by rw [Module.finrank_prod, Module.finrank_prod, CommSemiring.finrank_self ℝ]

/-- Example 4.6: explicit `ℝ`-linear equivalence `InnADer(A) ≃ₗ[ℝ] ℝ × ℝ`. -/
def ex46_innerAntiderivationEquiv :
    rbAdjointInnerAntiderivationSubmodule
      (R := ℝ) (A := JacobiJordan.NilpotentTwoDim ℝ) ≃ₗ[ℝ] ℝ × ℝ where
  toFun p :=
    (-((JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm p.1.2).1,
      -((JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm p.1.2).2)
  map_add' p q := by simp [add_comm]
  map_smul' r p := by simp
  invFun v :=
    ⟨innerRBAntiderivation (JacobiJordan.adjointRep ℝ (JacobiJordan.NilpotentTwoDim ℝ))
        (JacobiJordan.NilpotentTwoDim.ofProd ℝ (v.1, v.2)),
      ⟨JacobiJordan.NilpotentTwoDim.ofProd ℝ (v.1, v.2), rfl⟩⟩
  left_inv p := by
    rcases p with ⟨p, y, rfl⟩; apply Subtype.ext
    change innerRBAntiderivation (JacobiJordan.adjointRep ℝ (JacobiJordan.NilpotentTwoDim ℝ))
        (JacobiJordan.NilpotentTwoDim.ofProd ℝ
          (-(-((JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm y).1),
            -(-((JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm y).2))) =
      innerRBAntiderivation (JacobiJordan.adjointRep ℝ (JacobiJordan.NilpotentTwoDim ℝ)) y
    simp
  right_inv v := by ext <;> simp [twoDim_symm_neg]

/-- Example 4.6: `dim_ℝ InnADer(A) = 2` for `NilpotentTwoDim ℝ`. -/
theorem ex46_finrank_innerAntiderivation :
    Module.finrank ℝ (rbAdjointInnerAntiderivationSubmodule
      (R := ℝ) (A := JacobiJordan.NilpotentTwoDim ℝ)) = 2 :=
  ex46_innerAntiderivationEquiv.finrank_eq.trans <|
    by rw [Module.finrank_prod, CommSemiring.finrank_self ℝ]

/-- Example 4.7: explicit 1-dimensional family of cohomology representatives for
`NilpotentTwoDim ℝ`. -/
theorem ex47_cohomology_representative (b d a₁₁ : ℝ) (hd : d ≠ 0) :
    let I := twoDimOp 0 b 0 d
    let δ := twoDimOp a₁₁ 0 0 (-2 * a₁₁)
    let x := JacobiJordan.NilpotentTwoDim.ofProd ℝ (-3 * a₁₁ * b / d, 0)
    (δ, x) ∈ rbAdjointAntiderivationSubmodule I ∧
      ((δ, x) ∈ rbAdjointInnerAntiderivationSubmodule ↔ a₁₁ = 0) := by
  intro I δ x
  refine ⟨(ex46_isRBAntiderivation_iff b d hd a₁₁ 0 0 (-2 * a₁₁) (-3 * a₁₁ * b / d) 0).mpr
    ⟨rfl, rfl, by ring⟩, ?_⟩
  constructor
  · rintro ⟨y, hy⟩
    let vy := (JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm y
    have hy' : innerRBAntiderivation
        (JacobiJordan.adjointRep ℝ (JacobiJordan.NilpotentTwoDim ℝ))
        (JacobiJordan.NilpotentTwoDim.ofProd ℝ (vy.1, vy.2)) = (δ, x) := hy
    rw [ex46_innerRBAntiderivation] at hy'
    have h1 := congrArg (JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm
      (LinearMap.congr_fun (Prod.mk.inj hy').1 (JacobiJordan.NilpotentTwoDim.ofProd ℝ (1, 0)))
    simp only [δ, symm_twoDimOp, Equiv.symm_apply_apply, Prod.mk.injEq] at h1; linarith [h1.1]
  · rintro rfl; refine ⟨0, ?_⟩; ext y
    · apply (JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm.injective; ext <;> simp [δ]
    · apply (JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm.injective; ext <;> simp [x]

private lemma ex46_sub_rep_mem_inner (b d : ℝ) (hd : d ≠ 0)
    (p : rbAdjointAntiderivationSubmodule (twoDimOp 0 b 0 d)) (a' : ℝ) :
    p.1 - (twoDimOp a' 0 0 (-2 * a'),
      JacobiJordan.NilpotentTwoDim.ofProd ℝ (-3 * a' * b / d, 0)) ∈
        rbAdjointInnerAntiderivationSubmodule ↔
      a' = ((JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm
        (p.1.1 (JacobiJordan.NilpotentTwoDim.ofProd ℝ (1, 0)))).1 := by
  let e₁ := JacobiJordan.NilpotentTwoDim.ofProd ℝ (1, 0)
  constructor
  · rintro ⟨y, hy⟩
    let vy := (JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm y
    have hy' : innerRBAntiderivation
        (JacobiJordan.adjointRep ℝ (JacobiJordan.NilpotentTwoDim ℝ))
        (JacobiJordan.NilpotentTwoDim.ofProd ℝ (vy.1, vy.2)) = _ := hy
    rw [ex46_innerRBAntiderivation] at hy'
    have h1 := congrArg (fun q ↦ ((JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm (q.1 e₁)).1) hy'
    simp only [e₁, Prod.fst_sub, LinearMap.sub_apply, twoDim_symm_sub,
      symm_twoDimOp, Equiv.symm_apply_apply] at h1
    linarith
  · rintro rfl
    let a₂₁ := ((JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm (p.1.1 e₁)).2
    let x₂ := ((JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm p.1.2).2
    refine ⟨JacobiJordan.NilpotentTwoDim.ofProd ℝ (a₂₁, -x₂), ?_⟩
    have hinn := ex46_innerRBAntiderivation a₂₁ (-x₂)
    change innerRBAntiderivation (JacobiJordan.adjointRep ℝ (JacobiJordan.NilpotentTwoDim ℝ))
      (JacobiJordan.NilpotentTwoDim.ofProd ℝ (a₂₁, -x₂)) = _
    rw [hinn, ex46_antideriv_eq b d hd p]
    refine Prod.ext ?_ ?_
    · apply LinearMap.ext; intro z; apply (JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm.injective
      ext
      · simp [twoDim_symm_sub, symm_twoDimOp]
      · simp [twoDim_symm_sub, symm_twoDimOp, a₂₁, e₁]
    · apply (JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm.injective
      ext
      · simp [twoDim_symm_sub, a₂₁, e₁]; ring
      · simp [twoDim_symm_sub, x₂]

/-- Example 4.7: existence and uniqueness of the cohomology representative modulo `InnADer(A)`. -/
theorem ex47_exists_unique_representative (b d : ℝ) (hd : d ≠ 0)
    (p : rbAdjointAntiderivationSubmodule (twoDimOp 0 b 0 d)) :
    ∃! a₁₁ : ℝ, p.1 - (twoDimOp a₁₁ 0 0 (-2 * a₁₁),
      JacobiJordan.NilpotentTwoDim.ofProd ℝ (-3 * a₁₁ * b / d, 0)) ∈
        rbAdjointInnerAntiderivationSubmodule := by
  simp only [ex46_sub_rep_mem_inner b d hd p]; exact ⟨_, rfl, fun _ h ↦ h⟩

/-- Example 4.7: explicit `ℝ`-linear equivalence `H¹_{RB}(A) ≃ₗ[ℝ] ℝ` for `NilpotentTwoDim ℝ`. -/
noncomputable def ex47_cohomologyEquiv (b d : ℝ) (hd : d ≠ 0) :
    RBZigzagHOne (0 : ℝ) (twoDimOp 0 b 0 d)
      (JacobiJordan.adjointRep ℝ (JacobiJordan.NilpotentTwoDim ℝ)) (twoDimOp 0 b 0 d) ≃ₗ[ℝ] ℝ := by
  let I := twoDimOp 0 b 0 d
  let e₁ := JacobiJordan.NilpotentTwoDim.ofProd ℝ (1, 0)
  let φ : rbAdjointAntiderivationSubmodule I →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ ((JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm (p.1.1 e₁)).1
      map_add' := fun p q ↦ by simp
      map_smul' := fun r p ↦ by simp }
  have hzero : (twoDimOp 0 0 0 (-2 * (0 : ℝ)),
      JacobiJordan.NilpotentTwoDim.ofProd ℝ (-3 * 0 * b / d, 0)) = 0 := by
    simp only [mul_zero, zero_mul, zero_div, twoDimOp_eq_zero]; rfl
  have hker : Submodule.comap (rbAdjointAntiderivationSubmodule I).subtype
      rbAdjointInnerAntiderivationSubmodule = LinearMap.ker φ := by
    ext p; have hmem := ex46_sub_rep_mem_inner b d hd p 0; rw [hzero, sub_zero] at hmem
    rw [Submodule.mem_comap, Submodule.coe_subtype, hmem, LinearMap.mem_ker]; exact eq_comm
  have hsurj : Function.Surjective φ := fun a₁₁ ↦
    ⟨⟨(twoDimOp a₁₁ 0 0 (-2 * a₁₁),
        JacobiJordan.NilpotentTwoDim.ofProd ℝ (-3 * a₁₁ * b / d, 0)),
      (ex47_cohomology_representative b d a₁₁ hd).1⟩,
      show ((JacobiJordan.NilpotentTwoDim.ofProd ℝ).symm
        (twoDimOp a₁₁ 0 0 (-2 * a₁₁) e₁)).1 = a₁₁ by simp [e₁, symm_twoDimOp]⟩
  exact (rbZigzagHOneEquivAntiderivQuot (0 : ℝ) I
      (JacobiJordan.adjointRep ℝ (JacobiJordan.NilpotentTwoDim ℝ)) I).trans
    ((Submodule.quotEquivOfEq _ _ hker).trans (LinearMap.quotKerEquivOfSurjective φ hsurj))

/-- Example 4.7: `dim_ℝ H¹_{RB}(A) = 1` for `NilpotentTwoDim ℝ` (`d ≠ 0`). -/
theorem ex47_finrank_cohomology (b d : ℝ) (hd : d ≠ 0) :
    Module.finrank ℝ (RBZigzagHOne (0 : ℝ) (twoDimOp 0 b 0 d)
      (JacobiJordan.adjointRep ℝ (JacobiJordan.NilpotentTwoDim ℝ)) (twoDimOp 0 b 0 d)) = 1 :=
  (ex47_cohomologyEquiv b d hd).finrank_eq.trans (CommSemiring.finrank_self ℝ)

/-- Counterexample for Example 4.6 (`Art3_Corrig__.tex:848, 854, 856`) witnessing that
`I = [[0, 0], [1, 1]]` is `0`-weighted Rota–Baxter while the printed `+3 a₁₁ b / d` sign fails,
the corrected `-3 a₁₁ b / d` sign holds, and `dim ADer(A) = 3 ≠ 5`. -/
theorem ex46_erratum_counterexample :
    IsWeightedRotaBaxterOp (0 : ℝ) (twoDimOp 0 1 0 1) ∧
      ¬IsRBAntiderivation (twoDimOp 0 1 0 1)
          (JacobiJordan.adjointRep ℝ (JacobiJordan.NilpotentTwoDim ℝ))
          (twoDimOp 0 1 0 1)
          (twoDimOp 1 0 0 (-2), JacobiJordan.NilpotentTwoDim.ofProd ℝ (3, 0)) ∧
      IsRBAntiderivation (twoDimOp 0 1 0 1)
        (JacobiJordan.adjointRep ℝ (JacobiJordan.NilpotentTwoDim ℝ))
        (twoDimOp 0 1 0 1)
        (twoDimOp 1 0 0 (-2), JacobiJordan.NilpotentTwoDim.ofProd ℝ (-3, 0)) ∧
      Module.finrank ℝ (rbAdjointAntiderivationSubmodule (twoDimOp 0 1 0 1)) = 3 ∧
      Module.finrank ℝ (rbAdjointAntiderivationSubmodule (twoDimOp 0 1 0 1)) ≠ 5 := by
  have hdim := ex46_finrank_antiderivation 1 1 one_ne_zero
  refine ⟨ex25_weight_zero_family1 1 1, fun h ↦ ?_, ?_, hdim, by omega⟩
  · have hcond := (ex46_isRBAntiderivation_iff 1 1 one_ne_zero 1 0 0 (-2) 3 0).mp h
    norm_num at hcond
  · exact (ex46_isRBAntiderivation_iff 1 1 one_ne_zero 1 0 0 (-2) (-3) 0).mpr
      ⟨rfl, by norm_num, by norm_num⟩

end Examples46And47

/-! ### 2. Example 4.8: 3-dimensional Heisenberg Jacobi–Jordan algebra -/

section Example48

private lemma threeDim_symm_neg (z : JacobiJordan.HeisenbergThreeDim ℝ) :
    (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm (-z) =
      -(JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm z := rfl

private lemma threeDim_symm_sub (u v : JacobiJordan.HeisenbergThreeDim ℝ) :
    (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm (u - v) =
      (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm u -
        (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm v := rfl

/-- The `ℝ`-linear endomorphism of `JacobiJordan.HeisenbergThreeDim ℝ` with matrix
`(rᵢⱼ)_{1 ≤ i, j ≤ 3}` in the basis `{e₁, e₂, e₃}`. -/
@[expose] def threeDimOp (r₁₁ r₁₂ r₁₃ r₂₁ r₂₂ r₂₃ r₃₁ r₃₂ r₃₃ : ℝ) :
    JacobiJordan.HeisenbergThreeDim ℝ →ₗ[ℝ] JacobiJordan.HeisenbergThreeDim ℝ where
  toFun x :=
    let v := (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm x
    JacobiJordan.HeisenbergThreeDim.ofProd ℝ
      (r₁₁ * v.1 + r₁₂ * v.2.1 + r₁₃ * v.2.2,
        r₂₁ * v.1 + r₂₂ * v.2.1 + r₂₃ * v.2.2,
        r₃₁ * v.1 + r₃₂ * v.2.1 + r₃₃ * v.2.2)
  map_add' x y := (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm.injective <| by
    ext <;> (simp; ring)
  map_smul' r x := (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm.injective <| by
    ext <;> (simp; ring)

@[simp, grind =]
theorem symm_threeDimOp (r₁₁ r₁₂ r₁₃ r₂₁ r₂₂ r₂₃ r₃₁ r₃₂ r₃₃ : ℝ)
    (x : JacobiJordan.HeisenbergThreeDim ℝ) :
    (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm
        (threeDimOp r₁₁ r₁₂ r₁₃ r₂₁ r₂₂ r₂₃ r₃₁ r₃₂ r₃₃ x) =
      let v := (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm x
      (r₁₁ * v.1 + r₁₂ * v.2.1 + r₁₃ * v.2.2,
        r₂₁ * v.1 + r₂₂ * v.2.1 + r₂₃ * v.2.2,
        r₃₁ * v.1 + r₃₂ * v.2.1 + r₃₃ * v.2.2) := rfl

private lemma threeDimOp_eq_zero : threeDimOp 0 0 0 0 0 0 0 0 0 = 0 := by
  apply LinearMap.ext; intro x
  apply (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm.injective
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [symm_threeDimOp]

private lemma eq_threeDimOp
    (f : JacobiJordan.HeisenbergThreeDim ℝ →ₗ[ℝ] JacobiJordan.HeisenbergThreeDim ℝ) :
    let e₁ := JacobiJordan.HeisenbergThreeDim.ofProd ℝ (1, 0, 0)
    let e₂ := JacobiJordan.HeisenbergThreeDim.ofProd ℝ (0, 1, 0)
    let e₃ := JacobiJordan.HeisenbergThreeDim.ofProd ℝ (0, 0, 1)
    let c₁ := (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm (f e₁)
    let c₂ := (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm (f e₂)
    let c₃ := (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm (f e₃)
    f = threeDimOp c₁.1 c₂.1 c₃.1 c₁.2.1 c₂.2.1 c₃.2.1 c₁.2.2 c₂.2.2 c₃.2.2 := by
  intro e₁ e₂ e₃ c₁ c₂ c₃
  apply LinearMap.ext; intro x
  let v := (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm x
  have hx : x = v.1 • e₁ + v.2.1 • e₂ + v.2.2 • e₃ :=
    (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm.injective <| by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [v, e₁, e₂, e₃]
  apply (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm.injective
  conv_lhs => rw [hx]
  simp only [map_add, map_smul, JacobiJordan.HeisenbergThreeDim.symm_add,
    JacobiJordan.HeisenbergThreeDim.symm_smul, symm_threeDimOp]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (simp [c₁, c₂, c₃, v]; ring)

/-- Example 4.8 (part 1): classification of `w`-weighted Rota–Baxter operators on
`HeisenbergThreeDim ℝ`. -/
theorem ex48_isWeightedRotaBaxterOp_iff (w r₁₁ r₁₂ r₁₃ r₂₁ r₂₂ r₂₃ r₃₁ r₃₂ r₃₃ : ℝ) :
    IsWeightedRotaBaxterOp w (threeDimOp r₁₁ r₁₂ r₁₃ r₂₁ r₂₂ r₂₃ r₃₁ r₃₂ r₃₃) ↔
      r₁₃ = 0 ∧ r₂₃ = 0 ∧ r₁₁ * r₂₁ - r₂₁ * r₃₃ = 0 ∧ r₁₂ * r₂₂ - r₁₂ * r₃₃ = 0 ∧
        (r₂₂ + r₁₁ + w) * r₃₃ - r₁₁ * r₂₂ - r₁₂ * r₂₁ = 0 := by
  constructor
  · intro hI
    let e₁ := JacobiJordan.HeisenbergThreeDim.ofProd ℝ (1, 0, 0)
    let e₂ := JacobiJordan.HeisenbergThreeDim.ofProd ℝ (0, 1, 0)
    let e₃ := JacobiJordan.HeisenbergThreeDim.ofProd ℝ (0, 0, 1)
    have h11 := congrArg (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm (hI e₁ e₁)
    have h12 := congrArg (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm (hI e₁ e₂)
    have h13 := congrArg (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm (hI e₁ e₃)
    have h22 := congrArg (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm (hI e₂ e₂)
    have h23 := congrArg (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm (hI e₂ e₃)
    simp only [e₁, e₂, e₃, JacobiJordan.HeisenbergThreeDim.symm_mul,
      JacobiJordan.HeisenbergThreeDim.symm_add, JacobiJordan.HeisenbergThreeDim.symm_smul,
      symm_threeDimOp, Equiv.symm_apply_apply, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul,
      Prod.mk.injEq] at h11 h12 h13 h22 h23
    simp only [one_mul, mul_one, mul_zero, add_zero, zero_add, zero_mul] at h11 h12 h13 h22 h23
    have hr₁₃ : r₁₃ = 0 := by nlinarith [h23.1]
    have hr₂₃ : r₂₃ = 0 := by nlinarith [h13.2.1]
    rw [hr₁₃, hr₂₃] at h11 h12 h22
    exact ⟨hr₁₃, hr₂₃, by linarith [h11.2.2], by linarith [h22.2.2], by linarith [h12.2.2]⟩
  · rintro ⟨hr₁₃, hr₂₃, heq1, heq2, heq3⟩ x y
    apply (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm.injective
    let vx := (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm x
    let vy := (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm y
    simp only [JacobiJordan.HeisenbergThreeDim.symm_mul,
      JacobiJordan.HeisenbergThreeDim.symm_add, JacobiJordan.HeisenbergThreeDim.symm_smul,
      symm_threeDimOp, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, hr₁₃, hr₂₃, zero_mul, add_zero]
    refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
    linear_combination (2 * vx.1 * vy.1) * heq1 + (2 * vx.2.1 * vy.2.1) * heq2 -
      (vx.1 * vy.2.1 + vx.2.1 * vy.1) * heq3

/-- Example 4.8 (part 2): explicit `w`-weighted Rota–Baxter family on `HeisenbergThreeDim ℝ`. -/
theorem ex48_special_family_isWeightedRotaBaxterOp (w r₁₁ r₁₂ r₃₁ r₃₂ : ℝ) (hr₁₂ : r₁₂ ≠ 0) :
    IsWeightedRotaBaxterOp w
      (threeDimOp r₁₁ r₁₂ 0 ((w + r₁₁) * r₁₁ / r₁₂) r₁₁ 0 r₃₁ r₃₂ r₁₁) :=
  (ex48_isWeightedRotaBaxterOp_iff w r₁₁ r₁₂ 0 ((w + r₁₁) * r₁₁ / r₁₂) r₁₁ 0 r₃₁ r₃₂ r₁₁).mpr
    ⟨rfl, rfl, by ring, by ring, by field_simp [hr₁₂]; ring⟩

/-- Example 4.8 (part 2, converse direction, `Art3_Corrig__.tex:929–930`): when `r₁₂ ≠ 0` and
`r₂₁ ≠ 0`, any `w`-weighted Rota–Baxter operator `threeDimOp ...` on `HeisenbergThreeDim ℝ`
satisfies `r₁₃ = r₂₃ = 0`, `r₂₂ = r₁₁`, `r₃₃ = r₁₁`, `r₁₁ ≠ 0`, `r₁₁ + w ≠ 0`, and
`r₂₁ = (w + r₁₁) * r₁₁ / r₁₂`. -/
theorem ex48_special_family_of_ne_zero {w r₁₁ r₁₂ r₁₃ r₂₁ r₂₂ r₂₃ r₃₁ r₃₂ r₃₃ : ℝ}
    (hI : IsWeightedRotaBaxterOp w (threeDimOp r₁₁ r₁₂ r₁₃ r₂₁ r₂₂ r₂₃ r₃₁ r₃₂ r₃₃))
    (hr₁₂ : r₁₂ ≠ 0) (hr₂₁ : r₂₁ ≠ 0) :
    r₁₃ = 0 ∧ r₂₃ = 0 ∧ r₂₂ = r₁₁ ∧ r₃₃ = r₁₁ ∧ r₁₁ ≠ 0 ∧ r₁₁ + w ≠ 0 ∧
      r₂₁ = (w + r₁₁) * r₁₁ / r₁₂ := by
  obtain ⟨hr₁₃, hr₂₃, h1, h2, h3⟩ :=
    (ex48_isWeightedRotaBaxterOp_iff w r₁₁ r₁₂ r₁₃ r₂₁ r₂₂ r₂₃ r₃₁ r₃₂ r₃₃).mp hI
  have hr₃₃ : r₃₃ = r₁₁ := by
    have hfac : (r₁₁ - r₃₃) * r₂₁ = 0 := by linarith
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hr₂₁)).symm
  have hr₂₂ : r₂₂ = r₁₁ := by
    have hfac : r₁₂ * (r₂₂ - r₁₁) = 0 := by rw [hr₃₃] at h2; linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hr₁₂)
  have hprod : r₁₂ * r₂₁ = (w + r₁₁) * r₁₁ := by rw [hr₂₂, hr₃₃] at h3; linarith
  have hprod_ne : (w + r₁₁) * r₁₁ ≠ 0 := by
    rw [← hprod]; exact mul_ne_zero hr₁₂ hr₂₁
  have hr₁₁ : r₁₁ ≠ 0 := right_ne_zero_of_mul hprod_ne
  have hrw : r₁₁ + w ≠ 0 := by
    have hne := left_ne_zero_of_mul hprod_ne
    rwa [add_comm] at hne
  have hr₂₁_eq : r₂₁ = (w + r₁₁) * r₁₁ / r₁₂ := by
    refine mul_left_cancel₀ hr₁₂ ?_
    rw [hprod, mul_div_cancel₀ _ hr₁₂]
  exact ⟨hr₁₃, hr₂₃, hr₂₂, hr₃₃, hr₁₁, hrw, hr₂₁_eq⟩

/-- Example 4.8 (part 3): classification of adjoint antiderivations `(δ, x)` for the special
family `I` on `HeisenbergThreeDim ℝ`. -/
theorem ex48_isRBAntiderivation_iff {w r₁₁ r₁₂ : ℝ}
    (hr₁₁ : r₁₁ ≠ 0) (hr₁₂ : r₁₂ ≠ 0) (hrw : r₁₁ + w ≠ 0)
    (r₃₁ r₃₂ d₁₁ d₁₂ d₁₃ d₂₁ d₂₂ d₂₃ d₃₁ d₃₂ d₃₃ α β x₃ : ℝ) :
    IsRBAntiderivation
      (threeDimOp r₁₁ r₁₂ 0 ((w + r₁₁) * r₁₁ / r₁₂) r₁₁ 0 r₃₁ r₃₂ r₁₁)
      (JacobiJordan.adjointRep ℝ (JacobiJordan.HeisenbergThreeDim ℝ))
      (threeDimOp r₁₁ r₁₂ 0 ((w + r₁₁) * r₁₁ / r₁₂) r₁₁ 0 r₃₁ r₃₂ r₁₁)
      (threeDimOp d₁₁ d₁₂ d₁₃ d₂₁ d₂₂ d₂₃ d₃₁ d₃₂ d₃₃,
        JacobiJordan.HeisenbergThreeDim.ofProd ℝ (α, β, x₃)) ↔
      d₁₂ = 0 ∧ d₁₃ = 0 ∧ d₂₁ = 0 ∧ d₂₃ = 0 ∧ d₂₂ = d₁₁ ∧ d₃₃ = -2 * d₁₁ ∧
        α = -d₃₂ + 3 * d₁₁ * r₁₂ * r₃₁ / (r₁₁ * (r₁₁ + w)) ∧
        β = -d₃₁ + 3 * d₁₁ * r₃₂ / r₁₂ := by
  constructor
  · rintro ⟨hder, hrb⟩
    let e₁ := JacobiJordan.HeisenbergThreeDim.ofProd ℝ (1, 0, 0)
    let e₂ := JacobiJordan.HeisenbergThreeDim.ofProd ℝ (0, 1, 0)
    let e₃ := JacobiJordan.HeisenbergThreeDim.ofProd ℝ (0, 0, 1)
    have hd11 := congrArg (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm (hder e₁ e₁)
    have hd12 := congrArg (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm (hder e₁ e₂)
    have hd13 := congrArg (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm (hder e₁ e₃)
    have hd22 := congrArg (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm (hder e₂ e₂)
    have hd23 := congrArg (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm (hder e₂ e₃)
    have hr1 := congrArg (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm (hrb e₁)
    have hr2 := congrArg (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm (hrb e₂)
    simp only [sub_eq_add_neg, e₁, e₂, e₃, JacobiJordan.HeisenbergThreeDim.symm_mul,
      JacobiJordan.HeisenbergThreeDim.symm_add, threeDim_symm_neg, JacobiJordan.adjointRep_apply,
      symm_threeDimOp, Equiv.symm_apply_apply, Prod.neg_mk, Prod.mk_add_mk,
      Prod.mk.injEq] at hd11 hd12 hd13 hd22 hd23 hr1 hr2
    simp only [mul_one, mul_zero, add_zero, zero_add, zero_mul, neg_zero] at hr1 hr2
    have hd₂₁ : d₂₁ = 0 := by linarith [hd11.2.2]
    have hd₁₂ : d₁₂ = 0 := by linarith [hd22.2.2]
    have hd₁₃ : d₁₃ = 0 := by linarith [hd23.2.2]
    have hd₂₃ : d₂₃ = 0 := by linarith [hd13.2.2]
    have hd₃₃ : d₃₃ = -(d₁₁ + d₂₂) := by linarith [hd12.2.2]
    rw [hd₁₂, hd₁₃, hd₂₁, hd₂₃, hd₃₃] at hr1 hr2
    have hd₂₂ : d₂₂ = d₁₁ := mul_left_cancel₀ hr₁₂ (by linarith [hr2.1, mul_comm d₁₁ r₁₂])
    have hd₃₃' : d₃₃ = -2 * d₁₁ := by linarith
    rw [hd₂₂] at hr1 hr2
    have hβ : β = -d₃₁ + 3 * d₁₁ * r₃₂ / r₁₂ := by
      have hraw : r₁₂ * (β + d₃₁) = 3 * d₁₁ * r₃₂ := by
        linarith [hr2.2.2, mul_comm d₃₁ r₁₂, mul_comm d₃₂ r₁₁, mul_comm r₃₂ d₁₁]
      refine mul_left_cancel₀ hr₁₂ ?_
      calc r₁₂ * β = 3 * d₁₁ * r₃₂ - r₁₂ * d₃₁ := by linarith
        _ = r₁₂ * (-d₃₁ + 3 * d₁₁ * r₃₂ / r₁₂) := by field_simp [hr₁₂]; ring
    have hα : α = -d₃₂ + 3 * d₁₁ * r₁₂ * r₃₁ / (r₁₁ * (r₁₁ + w)) := by
      have hprod : r₁₁ * (r₁₁ + w) ≠ 0 := mul_ne_zero hr₁₁ hrw
      have hraw : ((w + r₁₁) * r₁₁ / r₁₂) * (α + d₃₂) - 3 * d₁₁ * r₃₁ = 0 := by
        linarith [hr1.2.2, mul_comm d₃₁ r₁₁, mul_comm d₃₂ ((w + r₁₁) * r₁₁ / r₁₂)]
      have hclr : (w + r₁₁) * r₁₁ * (α + d₃₂) - 3 * d₁₁ * r₁₂ * r₃₁ = 0 := by
        calc (w + r₁₁) * r₁₁ * (α + d₃₂) - 3 * d₁₁ * r₁₂ * r₃₁
            = r₁₂ * (((w + r₁₁) * r₁₁ / r₁₂) * (α + d₃₂) - 3 * d₁₁ * r₃₁) := by
                field_simp [hr₁₂]
          _ = 0 := by rw [hraw, mul_zero]
      refine mul_left_cancel₀ hprod ?_
      calc (r₁₁ * (r₁₁ + w)) * α = 3 * d₁₁ * r₁₂ * r₃₁ - (r₁₁ * (r₁₁ + w)) * d₃₂ := by linarith
        _ = (r₁₁ * (r₁₁ + w)) * (-d₃₂ + 3 * d₁₁ * r₁₂ * r₃₁ / (r₁₁ * (r₁₁ + w))) := by
              field_simp [hprod]; ring
    exact ⟨hd₁₂, hd₁₃, hd₂₁, hd₂₃, hd₂₂, hd₃₃', hα, hβ⟩
  · rintro ⟨hd₁₂, hd₁₃, hd₂₁, hd₂₃, hd₂₂, hd₃₃, hα, hβ⟩
    have hprod : r₁₁ * (r₁₁ + w) ≠ 0 := mul_ne_zero hr₁₁ hrw
    refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
    · apply (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm.injective
      simp only [sub_eq_add_neg, JacobiJordan.HeisenbergThreeDim.symm_add,
        JacobiJordan.HeisenbergThreeDim.symm_mul, JacobiJordan.adjointRep_apply,
        threeDim_symm_neg, symm_threeDimOp, Prod.neg_mk, Prod.mk_add_mk,
        hd₁₂, hd₁₃, hd₂₁, hd₂₃, hd₂₂, hd₃₃]
      exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
    · apply (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm.injective
      simp only [sub_eq_add_neg, JacobiJordan.HeisenbergThreeDim.symm_add,
        JacobiJordan.HeisenbergThreeDim.symm_mul, JacobiJordan.adjointRep_apply,
        threeDim_symm_neg, symm_threeDimOp, Equiv.symm_apply_apply, Prod.neg_mk, Prod.mk_add_mk,
        hd₁₂, hd₁₃, hd₂₁, hd₂₃, hd₂₂, hd₃₃, hα, hβ]
      refine Prod.ext (by ring) (Prod.ext (by ring) ?_); field_simp [hr₁₂, hprod]; ring

/-- Example 4.8 (part 4): inner adjoint antiderivation on `HeisenbergThreeDim ℝ`. -/
theorem ex48_innerRBAntiderivation (x₁ x₂ x₃ : ℝ) :
    innerRBAntiderivation
      (JacobiJordan.adjointRep ℝ (JacobiJordan.HeisenbergThreeDim ℝ))
      (JacobiJordan.HeisenbergThreeDim.ofProd ℝ (x₁, x₂, x₃)) =
      (threeDimOp 0 0 0 0 0 0 x₂ x₁ 0,
        JacobiJordan.HeisenbergThreeDim.ofProd ℝ (-x₁, -x₂, -x₃)) := by
  ext y
  · apply (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm.injective
    ext <;> simp [innerRBAntiderivation_fst, mul_comm]
  · rfl

private lemma ex48_antideriv_eq {w r₁₁ r₁₂ : ℝ}
    (hr₁₁ : r₁₁ ≠ 0) (hr₁₂ : r₁₂ ≠ 0) (hrw : r₁₁ + w ≠ 0) (r₃₁ r₃₂ : ℝ)
    (p : rbAdjointAntiderivationSubmodule
      (threeDimOp r₁₁ r₁₂ 0 ((w + r₁₁) * r₁₁ / r₁₂) r₁₁ 0 r₃₁ r₃₂ r₁₁)) :
    let e₁ := JacobiJordan.HeisenbergThreeDim.ofProd ℝ (1, 0, 0)
    let e₂ := JacobiJordan.HeisenbergThreeDim.ofProd ℝ (0, 1, 0)
    let d₁₁ := ((JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm (p.1.1 e₁)).1
    let d₃₁ := ((JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm (p.1.1 e₁)).2.2
    let d₃₂ := ((JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm (p.1.1 e₂)).2.2
    let x₃ := ((JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm p.1.2).2.2
    p.1 = (threeDimOp d₁₁ 0 0 0 d₁₁ 0 d₃₁ d₃₂ (-2 * d₁₁),
      JacobiJordan.HeisenbergThreeDim.ofProd ℝ
        (-d₃₂ + 3 * d₁₁ * r₁₂ * r₃₁ / (r₁₁ * (r₁₁ + w)),
          -d₃₁ + 3 * d₁₁ * r₃₂ / r₁₂, x₃)) := by
  intro e₁ e₂ d₁₁ d₃₁ d₃₂ x₃
  let c₁ := (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm (p.1.1 e₁)
  let c₂ := (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm (p.1.1 e₂)
  let c₃ := (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm
    (p.1.1 (JacobiJordan.HeisenbergThreeDim.ofProd ℝ (0, 0, 1)))
  let vx := (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm p.1.2
  have hf : p.1.1 = threeDimOp c₁.1 c₂.1 c₃.1 c₁.2.1 c₂.2.1 c₃.2.1 c₁.2.2 c₂.2.2 c₃.2.2 :=
    eq_threeDimOp p.1.1
  have hx : p.1.2 = JacobiJordan.HeisenbergThreeDim.ofProd ℝ (vx.1, vx.2.1, vx.2.2) :=
    (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm.injective (by simp [vx])
  have hp : IsRBAntiderivation
      (threeDimOp r₁₁ r₁₂ 0 ((w + r₁₁) * r₁₁ / r₁₂) r₁₁ 0 r₃₁ r₃₂ r₁₁)
      (JacobiJordan.adjointRep ℝ (JacobiJordan.HeisenbergThreeDim ℝ))
      (threeDimOp r₁₁ r₁₂ 0 ((w + r₁₁) * r₁₁ / r₁₂) r₁₁ 0 r₃₁ r₃₂ r₁₁)
      (threeDimOp c₁.1 c₂.1 c₃.1 c₁.2.1 c₂.2.1 c₃.2.1 c₁.2.2 c₂.2.2 c₃.2.2,
        JacobiJordan.HeisenbergThreeDim.ofProd ℝ (vx.1, vx.2.1, vx.2.2)) := by
    rw [← hf, ← hx]; exact p.2
  obtain ⟨h12, h13, h21, h23, h22, h33, hα, hβ⟩ :=
    (ex48_isRBAntiderivation_iff hr₁₁ hr₁₂ hrw r₃₁ r₃₂
      c₁.1 c₂.1 c₃.1 c₁.2.1 c₂.2.1 c₃.2.1 c₁.2.2 c₂.2.2 c₃.2.2 vx.1 vx.2.1 vx.2.2).mp hp
  exact Prod.ext (by rw [hf, h12, h13, h21, h23, h22, h33]) (by rw [hx, hα, hβ])

/-- Example 4.8: explicit `ℝ`-linear equivalence `ADer(A) ≃ₗ[ℝ] ℝ × ℝ × ℝ × ℝ`. -/
noncomputable def ex48_antiderivationEquiv {w r₁₁ r₁₂ : ℝ}
    (hr₁₁ : r₁₁ ≠ 0) (hr₁₂ : r₁₂ ≠ 0) (hrw : r₁₁ + w ≠ 0) (r₃₁ r₃₂ : ℝ) :
    rbAdjointAntiderivationSubmodule
      (threeDimOp r₁₁ r₁₂ 0 ((w + r₁₁) * r₁₁ / r₁₂) r₁₁ 0 r₃₁ r₃₂ r₁₁) ≃ₗ[ℝ]
        ℝ × ℝ × ℝ × ℝ where
  toFun p :=
    let e₁ := JacobiJordan.HeisenbergThreeDim.ofProd ℝ (1, 0, 0)
    let e₂ := JacobiJordan.HeisenbergThreeDim.ofProd ℝ (0, 1, 0)
    (((JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm (p.1.1 e₁)).1,
      ((JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm (p.1.1 e₁)).2.2,
      ((JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm (p.1.1 e₂)).2.2,
      ((JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm p.1.2).2.2)
  map_add' p q := by refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp
  map_smul' r p := by refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp
  invFun v :=
    ⟨(threeDimOp v.1 0 0 0 v.1 0 v.2.1 v.2.2.1 (-2 * v.1),
      JacobiJordan.HeisenbergThreeDim.ofProd ℝ
        (-v.2.2.1 + 3 * v.1 * r₁₂ * r₃₁ / (r₁₁ * (r₁₁ + w)),
          -v.2.1 + 3 * v.1 * r₃₂ / r₁₂, v.2.2.2)),
      (ex48_isRBAntiderivation_iff hr₁₁ hr₁₂ hrw r₃₁ r₃₂ v.1 0 0 0 v.1 0 v.2.1 v.2.2.1 (-2 * v.1)
        (-v.2.2.1 + 3 * v.1 * r₁₂ * r₃₁ / (r₁₁ * (r₁₁ + w)))
        (-v.2.1 + 3 * v.1 * r₃₂ / r₁₂) v.2.2.2).mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  left_inv p := Subtype.ext (ex48_antideriv_eq hr₁₁ hr₁₂ hrw r₃₁ r₃₂ p).symm
  right_inv v := by refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp [symm_threeDimOp]

/-- Example 4.8: `dim_ℝ ADer(A) = 4` for the special Rota–Baxter family on
`HeisenbergThreeDim ℝ`. -/
theorem ex48_finrank_antiderivation {w r₁₁ r₁₂ : ℝ}
    (hr₁₁ : r₁₁ ≠ 0) (hr₁₂ : r₁₂ ≠ 0) (hrw : r₁₁ + w ≠ 0) (r₃₁ r₃₂ : ℝ) :
    Module.finrank ℝ (rbAdjointAntiderivationSubmodule
      (threeDimOp r₁₁ r₁₂ 0 ((w + r₁₁) * r₁₁ / r₁₂) r₁₁ 0 r₃₁ r₃₂ r₁₁)) = 4 :=
  (ex48_antiderivationEquiv hr₁₁ hr₁₂ hrw r₃₁ r₃₂).finrank_eq.trans <|
    by rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
      CommSemiring.finrank_self ℝ]

/-- Example 4.8: explicit `ℝ`-linear equivalence `InnADer(A) ≃ₗ[ℝ] ℝ × ℝ × ℝ`. -/
def ex48_innerAntiderivationEquiv :
    rbAdjointInnerAntiderivationSubmodule
      (R := ℝ) (A := JacobiJordan.HeisenbergThreeDim ℝ) ≃ₗ[ℝ] ℝ × ℝ × ℝ where
  toFun p :=
    (-((JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm p.1.2).1,
      -((JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm p.1.2).2.1,
      -((JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm p.1.2).2.2)
  map_add' p q := by simp [add_comm]
  map_smul' r p := by simp
  invFun v :=
    ⟨innerRBAntiderivation (JacobiJordan.adjointRep ℝ (JacobiJordan.HeisenbergThreeDim ℝ))
        (JacobiJordan.HeisenbergThreeDim.ofProd ℝ (v.1, v.2.1, v.2.2)),
      ⟨JacobiJordan.HeisenbergThreeDim.ofProd ℝ (v.1, v.2.1, v.2.2), rfl⟩⟩
  left_inv p := by
    rcases p with ⟨p, y, rfl⟩; apply Subtype.ext
    change innerRBAntiderivation (JacobiJordan.adjointRep ℝ (JacobiJordan.HeisenbergThreeDim ℝ))
        (JacobiJordan.HeisenbergThreeDim.ofProd ℝ
          (-(-((JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm y).1),
            -(-((JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm y).2.1),
            -(-((JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm y).2.2))) =
      innerRBAntiderivation (JacobiJordan.adjointRep ℝ (JacobiJordan.HeisenbergThreeDim ℝ)) y
    simp
  right_inv v := by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [threeDim_symm_neg]

/-- Example 4.8: `dim_ℝ InnADer(A) = 3` for `HeisenbergThreeDim ℝ`. -/
theorem ex48_finrank_innerAntiderivation :
    Module.finrank ℝ (rbAdjointInnerAntiderivationSubmodule
      (R := ℝ) (A := JacobiJordan.HeisenbergThreeDim ℝ)) = 3 :=
  ex48_innerAntiderivationEquiv.finrank_eq.trans <|
    by rw [Module.finrank_prod, Module.finrank_prod, CommSemiring.finrank_self ℝ]

/-- Example 4.8 (part 5): explicit generator of `RBZigzagHOne` on `HeisenbergThreeDim ℝ`. -/
theorem ex48_cohomology_representative {w r₁₁ r₁₂ : ℝ}
    (hr₁₁ : r₁₁ ≠ 0) (hr₁₂ : r₁₂ ≠ 0) (hrw : r₁₁ + w ≠ 0)
    (r₃₁ r₃₂ d₁₁ : ℝ) :
    let I := threeDimOp r₁₁ r₁₂ 0 ((w + r₁₁) * r₁₁ / r₁₂) r₁₁ 0 r₃₁ r₃₂ r₁₁
    let δ := threeDimOp d₁₁ 0 0 0 d₁₁ 0 0 0 (-2 * d₁₁)
    let x := JacobiJordan.HeisenbergThreeDim.ofProd ℝ
      (3 * d₁₁ * r₁₂ * r₃₁ / (r₁₁ * (r₁₁ + w)), 3 * d₁₁ * r₃₂ / r₁₂, 0)
    (δ, x) ∈ rbAdjointAntiderivationSubmodule I ∧
      ((δ, x) ∈ rbAdjointInnerAntiderivationSubmodule ↔ d₁₁ = 0) := by
  intro I δ x
  refine ⟨(ex48_isRBAntiderivation_iff hr₁₁ hr₁₂ hrw r₃₁ r₃₂ d₁₁ 0 0 0 d₁₁ 0 0 0 (-2 * d₁₁)
    (3 * d₁₁ * r₁₂ * r₃₁ / (r₁₁ * (r₁₁ + w))) (3 * d₁₁ * r₃₂ / r₁₂) 0).mpr
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, by ring, by ring⟩, ?_⟩
  constructor
  · rintro ⟨y, hy⟩
    let vy := (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm y
    have hy' : innerRBAntiderivation
        (JacobiJordan.adjointRep ℝ (JacobiJordan.HeisenbergThreeDim ℝ))
        (JacobiJordan.HeisenbergThreeDim.ofProd ℝ (vy.1, vy.2.1, vy.2.2)) = (δ, x) := hy
    rw [ex48_innerRBAntiderivation] at hy'
    have h1 := congrArg (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm
      (LinearMap.congr_fun (Prod.mk.inj hy').1
        (JacobiJordan.HeisenbergThreeDim.ofProd ℝ (1, 0, 0)))
    simp only [δ, symm_threeDimOp, Equiv.symm_apply_apply, Prod.mk.injEq] at h1; linarith [h1.1]
  · rintro rfl; refine ⟨0, ?_⟩; ext y
    · apply (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm.injective; ext <;> simp [δ]
    · apply (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm.injective; ext <;> simp [x]

private lemma ex48_sub_rep_mem_inner {w r₁₁ r₁₂ : ℝ}
    (hr₁₁ : r₁₁ ≠ 0) (hr₁₂ : r₁₂ ≠ 0) (hrw : r₁₁ + w ≠ 0) (r₃₁ r₃₂ : ℝ)
    (p : rbAdjointAntiderivationSubmodule
      (threeDimOp r₁₁ r₁₂ 0 ((w + r₁₁) * r₁₁ / r₁₂) r₁₁ 0 r₃₁ r₃₂ r₁₁)) (d' : ℝ) :
    p.1 - (threeDimOp d' 0 0 0 d' 0 0 0 (-2 * d'),
      JacobiJordan.HeisenbergThreeDim.ofProd ℝ
        (3 * d' * r₁₂ * r₃₁ / (r₁₁ * (r₁₁ + w)), 3 * d' * r₃₂ / r₁₂, 0)) ∈
        rbAdjointInnerAntiderivationSubmodule ↔
      d' = ((JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm
        (p.1.1 (JacobiJordan.HeisenbergThreeDim.ofProd ℝ (1, 0, 0)))).1 := by
  let e₁ := JacobiJordan.HeisenbergThreeDim.ofProd ℝ (1, 0, 0)
  let e₂ := JacobiJordan.HeisenbergThreeDim.ofProd ℝ (0, 1, 0)
  constructor
  · rintro ⟨y, hy⟩
    let vy := (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm y
    have hy' : innerRBAntiderivation
        (JacobiJordan.adjointRep ℝ (JacobiJordan.HeisenbergThreeDim ℝ))
        (JacobiJordan.HeisenbergThreeDim.ofProd ℝ (vy.1, vy.2.1, vy.2.2)) = _ := hy
    rw [ex48_innerRBAntiderivation] at hy'
    have h1 := congrArg (fun q ↦ ((JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm (q.1 e₁)).1) hy'
    simp only [e₁, Prod.fst_sub, LinearMap.sub_apply, threeDim_symm_sub,
      symm_threeDimOp, Equiv.symm_apply_apply] at h1
    linarith
  · rintro rfl
    let d₃₁ := ((JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm (p.1.1 e₁)).2.2
    let d₃₂ := ((JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm (p.1.1 e₂)).2.2
    let x₃ := ((JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm p.1.2).2.2
    refine ⟨JacobiJordan.HeisenbergThreeDim.ofProd ℝ (d₃₂, d₃₁, -x₃), ?_⟩
    have hinn := ex48_innerRBAntiderivation d₃₂ d₃₁ (-x₃)
    change innerRBAntiderivation (JacobiJordan.adjointRep ℝ (JacobiJordan.HeisenbergThreeDim ℝ))
      (JacobiJordan.HeisenbergThreeDim.ofProd ℝ (d₃₂, d₃₁, -x₃)) = _
    rw [hinn, ex48_antideriv_eq hr₁₁ hr₁₂ hrw r₃₁ r₃₂ p]
    refine Prod.ext ?_ ?_
    · apply LinearMap.ext; intro z; apply (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm.injective
      refine Prod.ext (by simp [symm_threeDimOp, threeDim_symm_sub])
        (Prod.ext (by simp [symm_threeDimOp, threeDim_symm_sub])
          (by simp [symm_threeDimOp, threeDim_symm_sub, d₃₁, d₃₂]; ring))
    · apply (JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm.injective
      refine Prod.ext (by simp [threeDim_symm_sub, d₃₂]; ring)
        (Prod.ext (by simp [threeDim_symm_sub, d₃₁]; ring) (by simp [threeDim_symm_sub, x₃]))

/-- Example 4.8: existence and uniqueness of the cohomology representative modulo `InnADer(A)`. -/
theorem ex48_exists_unique_representative {w r₁₁ r₁₂ : ℝ}
    (hr₁₁ : r₁₁ ≠ 0) (hr₁₂ : r₁₂ ≠ 0) (hrw : r₁₁ + w ≠ 0) (r₃₁ r₃₂ : ℝ)
    (p : rbAdjointAntiderivationSubmodule
      (threeDimOp r₁₁ r₁₂ 0 ((w + r₁₁) * r₁₁ / r₁₂) r₁₁ 0 r₃₁ r₃₂ r₁₁)) :
    ∃! d₁₁ : ℝ, p.1 - (threeDimOp d₁₁ 0 0 0 d₁₁ 0 0 0 (-2 * d₁₁),
      JacobiJordan.HeisenbergThreeDim.ofProd ℝ
        (3 * d₁₁ * r₁₂ * r₃₁ / (r₁₁ * (r₁₁ + w)), 3 * d₁₁ * r₃₂ / r₁₂, 0)) ∈
        rbAdjointInnerAntiderivationSubmodule :=
  (ex48_sub_rep_mem_inner hr₁₁ hr₁₂ hrw r₃₁ r₃₂ p _).mpr rfl |>
    fun h ↦ ⟨_, h, fun _ h' ↦ (ex48_sub_rep_mem_inner hr₁₁ hr₁₂ hrw r₃₁ r₃₂ p _).mp h'⟩

/-- Example 4.8: explicit `ℝ`-linear equivalence `H¹_{RB}(A) ≃ₗ[ℝ] ℝ` on `HeisenbergThreeDim ℝ`. -/
noncomputable def ex48_cohomologyEquiv {w r₁₁ r₁₂ : ℝ}
    (hr₁₁ : r₁₁ ≠ 0) (hr₁₂ : r₁₂ ≠ 0) (hrw : r₁₁ + w ≠ 0) (r₃₁ r₃₂ : ℝ) :
    let I := threeDimOp r₁₁ r₁₂ 0 ((w + r₁₁) * r₁₁ / r₁₂) r₁₁ 0 r₃₁ r₃₂ r₁₁
    RBZigzagHOne w I (JacobiJordan.adjointRep ℝ (JacobiJordan.HeisenbergThreeDim ℝ)) I ≃ₗ[ℝ]
      ℝ := by
  intro I
  let e₁ := JacobiJordan.HeisenbergThreeDim.ofProd ℝ (1, 0, 0)
  let φ : rbAdjointAntiderivationSubmodule I →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ ((JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm (p.1.1 e₁)).1
      map_add' := fun p q ↦ by simp
      map_smul' := fun r p ↦ by simp }
  have hzero : (threeDimOp (0 : ℝ) 0 0 0 0 0 0 0 (-2 * 0),
      JacobiJordan.HeisenbergThreeDim.ofProd ℝ
        (3 * 0 * r₁₂ * r₃₁ / (r₁₁ * (r₁₁ + w)), 3 * 0 * r₃₂ / r₁₂, 0)) = 0 := by
    simp only [mul_zero, zero_mul, zero_div, threeDimOp_eq_zero]; rfl
  have hker : Submodule.comap (rbAdjointAntiderivationSubmodule I).subtype
      rbAdjointInnerAntiderivationSubmodule = LinearMap.ker φ := by
    ext p; have hmem :=
      ex48_sub_rep_mem_inner hr₁₁ hr₁₂ hrw r₃₁ r₃₂ p 0; rw [hzero, sub_zero] at hmem
    rw [Submodule.mem_comap, Submodule.coe_subtype, hmem, LinearMap.mem_ker]; exact eq_comm
  have hsurj : Function.Surjective φ := fun d₁₁ ↦
    ⟨⟨(threeDimOp d₁₁ 0 0 0 d₁₁ 0 0 0 (-2 * d₁₁),
        JacobiJordan.HeisenbergThreeDim.ofProd ℝ
          (3 * d₁₁ * r₁₂ * r₃₁ / (r₁₁ * (r₁₁ + w)), 3 * d₁₁ * r₃₂ / r₁₂, 0)),
      (ex48_cohomology_representative hr₁₁ hr₁₂ hrw r₃₁ r₃₂ d₁₁).1⟩,
      show ((JacobiJordan.HeisenbergThreeDim.ofProd ℝ).symm
        (threeDimOp d₁₁ 0 0 0 d₁₁ 0 0 0 (-2 * d₁₁) e₁)).1 = d₁₁ by
        simp [e₁, symm_threeDimOp]⟩
  exact (rbZigzagHOneEquivAntiderivQuot w I
      (JacobiJordan.adjointRep ℝ (JacobiJordan.HeisenbergThreeDim ℝ)) I).trans
    ((Submodule.quotEquivOfEq _ _ hker).trans (LinearMap.quotKerEquivOfSurjective φ hsurj))

/-- Example 4.8: `dim_ℝ H¹_{RB}(A) = 1` for the special Rota–Baxter family on
`HeisenbergThreeDim ℝ`. -/
theorem ex48_finrank_cohomology {w r₁₁ r₁₂ : ℝ}
    (hr₁₁ : r₁₁ ≠ 0) (hr₁₂ : r₁₂ ≠ 0) (hrw : r₁₁ + w ≠ 0) (r₃₁ r₃₂ : ℝ) :
    let I := threeDimOp r₁₁ r₁₂ 0 ((w + r₁₁) * r₁₁ / r₁₂) r₁₁ 0 r₃₁ r₃₂ r₁₁
    Module.finrank ℝ
      (RBZigzagHOne w I (JacobiJordan.adjointRep ℝ (JacobiJordan.HeisenbergThreeDim ℝ)) I) = 1 :=
  (ex48_cohomologyEquiv hr₁₁ hr₁₂ hrw r₃₁ r₃₂).finrank_eq.trans (CommSemiring.finrank_self ℝ)

end Example48

end Papers.arxiv_2508_09394
