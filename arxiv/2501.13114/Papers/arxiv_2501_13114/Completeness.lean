module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Purbita Jana, Prateek, "Continuous Algebra:
   Algebraic Semantics for Continuous Propositional Logic", arXiv:2501.13114,
   https://arxiv.org/abs/2501.13114. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2501_13114/README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Papers.arxiv_2501_13114.ContinuousAlgebra
public import Papers.arxiv_2501_13114.ContinuousTerms
public import Papers.arxiv_2501_13114.DivisibleLGroup
public import Papers.arxiv_2501_13114.IdealsAndSubdirect
public import Papers.arxiv_2501_13114.LUStarTerms
public import Papers.arxiv_2501_13114.PropositionalLogic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Chang's Completeness Theorem for Continuous Algebras and Weak Completeness of CPL

This module formalizes the equational completeness theorem for continuous algebras and the
algebraic weak completeness theorem for Continuous Propositional Logic (CPL) in Lean with standard
axioms:

1. **Universe lifting, dual unit-interval isomorphism, and rational unit-interval embedding**:
   - Bundled continuous homomorphisms and isomorphism `ULift.continuousHomUp`,
     `ULift.continuousHomDown`, `ULift.continuousEquiv`, and chain transfer
     `ULift.isContinuousChain_iff` across universes.
   - Bundled continuous isomorphisms `dualContinuousNegContinuousEquiv` and
     `unitIntervalDualContinuousEquiv : ContinuousEquiv (Set.Icc (0 : ℝ) 1) UnitIntervalDual`
     (`x ↦ 1 - x`), invariance of `SatisfiesEquation` across `ContinuousEquiv`, and the injective
     continuous homomorphism `ratUnitIntervalContinuousHom` from
     `(Set.Icc (0 : ℚ) 1, gammaContinuousAlgebra (1 : ℚ) isTwoDivisible_rat)` into
     `Set.Icc (0 : ℝ) 1`.
2. **Scaled piecewise-linear cones and Chang's completeness theorem for continuous algebras**:
   - Variable list `ContinuousTerm.vars` and halving depth `ContinuousTerm.depth`.
   - Dyadically scaled linear-cone representation (`exists_scaled_linear_cone_changGroup`) over the
     totally ordered Chang group `ChangGroup C` of any continuous chain `C`, scaling by
     `2 ^ r.depth` so that every `κ`-step becomes an exact integer linear combination guarded by
     finite homogeneous linear inequalities.
   - Rational and real unit-interval countermodel extraction
     (`exists_rat_unitInterval_eval_pos_of_ne_mvZero`,
     `exists_unitInterval_eval_pos_of_ne_mvZero`) via unit-normalized Fourier–Motzkin elimination
     (`Order.exists_rat_unit_solution_le_of_linearOrderedAddCommGroup`).
   - Universe-polymorphic five-way equivalence `satisfiesEquation_tfae`, main equational
     completeness theorem `forall_satisfiesEquation_iff_unitInterval`, string-level formulation
     `forall_satisfiesStringEquation_iff_unitInterval`, and $\ell u^*$-term semantic bridge
     `satisfiesEquation_zero_unitInterval_iff_toLUStarTerm_eval_real`.
3. **Formula-to-term translation and algebraic weak completeness of CPL**:
   - Syntactic translation `CPLFormula.toContinuousTerm` (`β ∸ γ ↦ τ_β ⊕ ¬τ_γ`, `¬β ↦ ¬τ_β`,
     `½β ↦ κ τ_β`), agreement with `CPLFormula.evalAlg`
     (`CPLFormula.eval_toContinuousTerm_eq_evalAlg`), and the Lindenbaum–Tarski evaluation identity
     `CPLLindenbaum.eval_toContinuousTerm_mk_var`.
   - Algebraic weak completeness `CPLFormula.provable_empty_of_isTautology` (`⊨ α → ⊢ α`) over any
     variable index type `I` without nonemptiness or finiteness assumptions, together with two-way
     soundness-and-completeness characterizations `CPLFormula.provable_empty_iff_isTautology`,
     `CPLFormula.derivable_empty_iff_isTautology`, and
     `CPLFormula.provable_empty_iff_forall_evalAlg_eq_mvOne`.
4. **Intended-domain non-vacuity and sharpness witnesses**:
   - Equational validity of `κ x ⊙ κ x = x` across all continuous algebras in `Type u` and
     refutation of `κ x = x`.
   - Syntactic provability of non-trivial halving tautologies `(½ α) ∸ α` and
     `α ∸ ¬(¬(½ α) ∸ ½ α)` via weak completeness, paired with unprovability of `P₀ ∸ ½ P₀`.

## Main declarations

- `Papers.arxiv_2501_13114.ULift.continuousHomUp`,
  `Papers.arxiv_2501_13114.ULift.continuousHomDown`,
  `Papers.arxiv_2501_13114.ULift.continuousEquiv`,
  `Papers.arxiv_2501_13114.ULift.isContinuousChain_iff`,
  `Papers.arxiv_2501_13114.unitIntervalDualContinuousEquiv`,
  `Papers.arxiv_2501_13114.ratUnitIntervalContinuousHom`.
- `Papers.arxiv_2501_13114.ContinuousTerm.vars`,
  `Papers.arxiv_2501_13114.ContinuousTerm.depth`,
  `Papers.arxiv_2501_13114.exists_scaled_linear_cone_changGroup`,
  `Papers.arxiv_2501_13114.exists_rat_unitInterval_eval_pos_of_ne_mvZero`,
  `Papers.arxiv_2501_13114.exists_unitInterval_eval_pos_of_ne_mvZero`,
  `Papers.arxiv_2501_13114.satisfiesEquation_tfae`,
  `Papers.arxiv_2501_13114.forall_satisfiesEquation_iff_unitInterval`,
  `Papers.arxiv_2501_13114.forall_satisfiesStringEquation_iff_unitInterval`,
  `Papers.arxiv_2501_13114.satisfiesEquation_zero_unitInterval_iff_toLUStarTerm_eval_real`.
- `Papers.arxiv_2501_13114.CPLFormula.toContinuousTerm`,
  `Papers.arxiv_2501_13114.CPLFormula.eval_toContinuousTerm_eq_evalAlg`,
  `Papers.arxiv_2501_13114.CPLLindenbaum.eval_toContinuousTerm_mk_var`,
  `Papers.arxiv_2501_13114.CPLFormula.provable_empty_of_isTautology`,
  `Papers.arxiv_2501_13114.CPLFormula.provable_empty_iff_isTautology`,
  `Papers.arxiv_2501_13114.CPLFormula.derivable_empty_iff_isTautology`,
  `Papers.arxiv_2501_13114.CPLFormula.provable_empty_iff_forall_evalAlg_eq_mvOne`.
- `Papers.arxiv_2501_13114.forall_satisfiesEquation_mvMul_kappa_self`,
  `Papers.arxiv_2501_13114.not_forall_satisfiesEquation_kappa_eq_self`,
  `Papers.arxiv_2501_13114.CPLFormula.provable_half_tsub_self`,
  `Papers.arxiv_2501_13114.CPLFormula.provable_self_tsub_half_add_half`,
  `Papers.arxiv_2501_13114.CPLFormula.not_provable_var_tsub_half`.

## Source correspondence

Corresponds to Section 6 ("Weak Completeness Theorem For Continuous Logic", lines 974–1228) of
`Continuous_algebra_1.tex`:
- Theorem 6.1 and intermediate claims (lines 976–1196): `ContinuousTerm.vars`,
  `ContinuousTerm.depth`, `exists_scaled_linear_cone_changGroup`,
  `exists_rat_unitInterval_eval_pos_of_ne_mvZero`, `exists_unitInterval_eval_pos_of_ne_mvZero`,
  `satisfiesEquation_tfae`, `forall_satisfiesEquation_iff_unitInterval`,
  `forall_satisfiesStringEquation_iff_unitInterval`, `val_unitInterval_eval_eq_toLUStarTerm_eval`,
  `satisfiesEquation_zero_unitInterval_iff_toLUStarTerm_eval_real`.
- Theorem 6.2 and Lindenbaum evaluation claim (lines 1197–1227): `CPLFormula.toContinuousTerm`,
  `CPLFormula.eval_toContinuousTerm_eq_evalAlg`, `CPLLindenbaum.eval_toContinuousTerm_mk_var`,
  `unitIntervalDualContinuousEquiv`, `CPLFormula.provable_empty_of_isTautology`,
  `CPLFormula.provable_empty_iff_isTautology`, `CPLFormula.derivable_empty_iff_isTautology`,
  `CPLFormula.provable_empty_iff_forall_evalAlg_eq_mvOne`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_13114

/-! ### Section 1: Universe Lifting, Dual Isomorphism, and Rational Unit-Interval Embedding -/

namespace ULift
universe u v

/-- Canonical `ContinuousHom` embedding `A → _root_.ULift.{u} A`. -/
def continuousHomUp (A : Type v) [ContinuousAlgebra A] :
    ContinuousHom A (_root_.ULift.{u} A) where
  toMVHom := _root_.ULift.mvHomUp.{u} A
  map_kappa' _ := rfl

/-- Canonical `ContinuousHom` projection `_root_.ULift.{u} A → A`. -/
def continuousHomDown (A : Type v) [ContinuousAlgebra A] :
    ContinuousHom (_root_.ULift.{u} A) A where
  toMVHom := _root_.ULift.mvHomDown.{u} A
  map_kappa' _ := rfl

theorem continuousHomUp_def (A : Type v) [ContinuousAlgebra A] :
    ⇑(continuousHomUp.{u} A) = _root_.ULift.up := rfl
theorem continuousHomDown_def (A : Type v) [ContinuousAlgebra A] :
    ⇑(continuousHomDown.{u} A) = _root_.ULift.down := rfl
@[simp, grind =] theorem continuousHomUp_apply {A : Type v} [ContinuousAlgebra A] (x : A) :
    continuousHomUp.{u} A x = _root_.ULift.up x := rfl
@[simp, grind =] theorem continuousHomDown_apply {A : Type v} [ContinuousAlgebra A]
    (x : _root_.ULift.{u} A) : continuousHomDown.{u} A x = x.down := rfl

/-- Canonical `ContinuousEquiv` isomorphism `A ≃ _root_.ULift.{u} A`. -/
def continuousEquiv (A : Type v) [ContinuousAlgebra A] :
    ContinuousEquiv A (_root_.ULift.{u} A) where
  toEquiv := Equiv.ulift.symm
  map_mvZero' := rfl
  map_mvNeg' _ := rfl
  map_mvAdd' _ _ := rfl
  map_kappa' _ := rfl

@[simp, grind =] theorem continuousEquiv_apply {A : Type v} [ContinuousAlgebra A] (x : A) :
    continuousEquiv.{u} A x = _root_.ULift.up x := rfl
@[simp, grind =] theorem continuousEquiv_symm_apply {A : Type v} [ContinuousAlgebra A]
    (x : _root_.ULift.{u} A) : (continuousEquiv.{u} A).symm x = x.down := rfl

/-- `_root_.ULift.{u} A` is a continuous chain if and only if `A` is a continuous chain. -/
theorem isContinuousChain_iff {A : Type v} [ContinuousAlgebra A] :
    IsContinuousChain (_root_.ULift.{u} A) ↔ IsContinuousChain A :=
  (continuousEquiv.{u} A).symm.isContinuousChain_iff_of_equiv

end ULift

section UnitIntervalBridges

/-- Bundled continuous isomorphism `x ↦ ¬x` from any continuous algebra `A` onto its De Morgan dual
`DualContinuous A`. -/
def dualContinuousNegContinuousEquiv (A : Type*) [ContinuousAlgebra A] :
    ContinuousEquiv A (DualContinuous A) where
  toEquiv := dualContinuousNegEquiv A
  map_mvZero' := dualContinuousNegEquiv_mvZero
  map_mvNeg' := dualContinuousNegEquiv_mvNeg
  map_mvAdd' := dualContinuousNegEquiv_mvAdd
  map_kappa' := dualContinuousNegEquiv_kappa

theorem dualContinuousNegContinuousEquiv_def (A : Type*) [ContinuousAlgebra A] :
    ⇑(dualContinuousNegContinuousEquiv A) = ⇑(dualContinuousNegEquiv A) := rfl

@[simp, grind =]
theorem dualContinuousNegContinuousEquiv_apply {A : Type*} [ContinuousAlgebra A] (x : A) :
    dualContinuousNegContinuousEquiv A x = dualContinuousNegEquiv A x := rfl

/-- Bundled continuous isomorphism `x ↦ 1 - x` from the standard continuous algebra
`Set.Icc (0 : ℝ) 1` (`[0, 1]`) onto its De Morgan dual `UnitIntervalDual` (`[1, 0]`). -/
noncomputable def unitIntervalDualContinuousEquiv :
    ContinuousEquiv (Set.Icc (0 : ℝ) 1) UnitIntervalDual :=
  dualContinuousNegContinuousEquiv (Set.Icc (0 : ℝ) 1)

theorem unitIntervalDualContinuousEquiv_def :
    ⇑unitIntervalDualContinuousEquiv = ⇑unitIntervalDualEquiv := rfl

@[simp, grind =]
theorem unitIntervalDualContinuousEquiv_apply (x : Set.Icc (0 : ℝ) 1) :
    unitIntervalDualContinuousEquiv x = unitIntervalDualEquiv x := rfl

/-- Continuous isomorphisms preserve and reflect `SatisfiesEquation`. -/
theorem ContinuousEquiv.satisfiesEquation_iff {V A B : Type*}
    [ContinuousAlgebra A] [ContinuousAlgebra B] (e : ContinuousEquiv A B)
    (eq : ContinuousEquation V) :
    SatisfiesEquation A eq ↔ SatisfiesEquation B eq := by
  refine ⟨fun h v ↦ ?_, fun h v ↦ ?_⟩
  · have hv := congrArg e.toContinuousHom (h (e.symm ∘ v))
    rw [e.toContinuousHom.map_eval, e.toContinuousHom.map_eval] at hv
    have hid : (⇑e.toContinuousHom ∘ ⇑e.symm ∘ v) = v := funext fun x ↦ e.apply_symm_apply (v x)
    rwa [hid] at hv
  · have hv := congrArg e.symm.toContinuousHom (h (e ∘ v))
    rw [e.symm.toContinuousHom.map_eval, e.symm.toContinuousHom.map_eval] at hv
    have hid : (⇑e.symm.toContinuousHom ∘ ⇑e ∘ v) = v := funext fun x ↦ e.symm_apply_apply (v x)
    rwa [hid] at hv

/-- Explicit formula `unitStar 1 isTwoDivisible_rat x = (x + 1) / 2` on `Set.Icc (0 : ℚ) 1`. -/
theorem unitStar_one_rat (x : Set.Icc (0 : ℚ) 1) :
    unitStar (1 : ℚ) isTwoDivisible_rat x = (x.1 + 1) / 2 :=
  (halfElem_unique isTwoDivisible_rat (by ring)).symm

/-- Canonical `MVHom` embedding `Set.Icc (0 : ℚ) 1 → Set.Icc (0 : ℝ) 1` via `Rat.cast`. -/
def ratUnitIntervalMVHom : MVHom (Set.Icc (0 : ℚ) 1) (Set.Icc (0 : ℝ) 1) where
  toFun x := ⟨(x.1 : ℝ), by exact_mod_cast x.2.1, by exact_mod_cast x.2.2⟩
  map_mvZero' := by exact Subtype.ext (by simp)
  map_mvNeg' _ := by exact Subtype.ext (by simp)
  map_mvAdd' x y := by
    exact Subtype.ext (by
      change ((((x.1 + y.1) ⊓ 1 : ℚ) : ℝ)) = ((x.1 : ℝ) + (y.1 : ℝ)) ⊓ 1
      simp [Rat.cast_min])

@[simp, grind =]
theorem val_ratUnitIntervalMVHom (x : Set.Icc (0 : ℚ) 1) :
    (ratUnitIntervalMVHom x).1 = (x.1 : ℝ) := rfl

/-- Canonical injective continuous homomorphism embedding the rational unit-interval continuous
algebra `(Set.Icc (0 : ℚ) 1, gammaContinuousAlgebra (1 : ℚ) isTwoDivisible_rat)` into
`Set.Icc (0 : ℝ) 1`. -/
noncomputable def ratUnitIntervalContinuousHom :
    @ContinuousHom (Set.Icc (0 : ℚ) 1) (Set.Icc (0 : ℝ) 1)
      (gammaContinuousAlgebra (1 : ℚ) isTwoDivisible_rat)
      instContinuousAlgebraUnitInterval :=
  @ContinuousHom.ofMVHom (Set.Icc (0 : ℚ) 1) (Set.Icc (0 : ℝ) 1)
    (gammaContinuousAlgebra (1 : ℚ) isTwoDivisible_rat)
    instContinuousAlgebraUnitInterval
    ratUnitIntervalMVHom

theorem ratUnitIntervalContinuousHom_def :
    @DFunLike.coe _ _ _
      (@ContinuousHom.instFunLike _ _
        (gammaContinuousAlgebra (1 : ℚ) isTwoDivisible_rat) instContinuousAlgebraUnitInterval)
      ratUnitIntervalContinuousHom = ⇑ratUnitIntervalMVHom := rfl

theorem val_ratUnitIntervalContinuousHom (x : Set.Icc (0 : ℚ) 1) :
    (@DFunLike.coe _ _ _
      (@ContinuousHom.instFunLike _ _
        (gammaContinuousAlgebra (1 : ℚ) isTwoDivisible_rat) instContinuousAlgebraUnitInterval)
      ratUnitIntervalContinuousHom x).1 = (x.1 : ℝ) := rfl

/-- `ratUnitIntervalContinuousHom` is injective. -/
theorem ratUnitIntervalContinuousHom_injective :
    Function.Injective
      (@DFunLike.coe _ _ _
        (@ContinuousHom.instFunLike _ _
          (gammaContinuousAlgebra (1 : ℚ) isTwoDivisible_rat) instContinuousAlgebraUnitInterval)
        ratUnitIntervalContinuousHom) :=
  fun _ _ h ↦ Subtype.ext (Rat.cast_injective (congrArg Subtype.val h))

end UnitIntervalBridges

/-! ### Section 2: Scaled Piecewise-Linear Cones and Equational Completeness -/

namespace ContinuousTerm

/-- Syntactic list of variables occurring in a continuous term `t : ContinuousTerm V`. -/
def vars {V : Type*} : ContinuousTerm V → List V
  | .var x => [x]
  | .zero => []
  | .add t₁ t₂ => t₁.vars ++ t₂.vars
  | .neg t => t.vars
  | .kappa t => t.vars

@[simp, grind =] theorem vars_var {V : Type*} (x : V) : (var x).vars = [x] := rfl
@[simp, grind =] theorem vars_zero {V : Type*} : (zero : ContinuousTerm V).vars = [] := rfl
@[simp, grind =] theorem vars_add {V : Type*} (t₁ t₂ : ContinuousTerm V) :
    (add t₁ t₂).vars = t₁.vars ++ t₂.vars := rfl
@[simp, grind =] theorem vars_neg {V : Type*} (t : ContinuousTerm V) : (neg t).vars = t.vars := rfl
@[simp, grind =] theorem vars_kappa {V : Type*} (t : ContinuousTerm V) :
    (kappa t).vars = t.vars := rfl

/-- Nesting depth of the halving-type operator `kappa` in a continuous term `t : ContinuousTerm V`.
-/
def depth {V : Type*} : ContinuousTerm V → ℕ
  | .var _ => 0
  | .zero => 0
  | .add t₁ t₂ => max t₁.depth t₂.depth
  | .neg t => t.depth
  | .kappa t => t.depth + 1

@[simp, grind =] theorem depth_var {V : Type*} (x : V) : (var x).depth = 0 := rfl
@[simp, grind =] theorem depth_zero {V : Type*} : (zero : ContinuousTerm V).depth = 0 := rfl
@[simp, grind =] theorem depth_add {V : Type*} (t₁ t₂ : ContinuousTerm V) :
    (add t₁ t₂).depth = max t₁.depth t₂.depth := rfl
@[simp, grind =] theorem depth_neg {V : Type*} (t : ContinuousTerm V) :
    (neg t).depth = t.depth := rfl
@[simp, grind =] theorem depth_kappa {V : Type*} (t : ContinuousTerm V) :
    (kappa t).depth = t.depth + 1 := rfl

end ContinuousTerm

section ScaledPiecewiseLinearCone

private def basisVec {m : ℕ} (k : Fin m) : Fin m → ℤ := fun i ↦ if i = k then 1 else 0

private lemma sum_basisVec_zsmul {G : Type*} [AddCommGroup G] {m : ℕ} (k : Fin m) (x : Fin m → G) :
    ∑ i : Fin m, basisVec k i • x i = x k := by simp [basisVec]

private lemma sum_add_zsmul {G : Type*} [AddCommGroup G] {m : ℕ} (a b : Fin m → ℤ)
    (x : Fin m → G) :
    ∑ i : Fin m, (a + b) i • x i = (∑ i, a i • x i) + ∑ i, b i • x i := by
  simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib]

private lemma sum_sub_zsmul {G : Type*} [AddCommGroup G] {m : ℕ} (a b : Fin m → ℤ)
    (x : Fin m → G) :
    ∑ i : Fin m, (a - b) i • x i = (∑ i, a i • x i) - ∑ i, b i • x i := by
  have h (i : Fin m) : (a - b) i • x i = a i • x i - b i • x i := by
    rw [Pi.sub_apply, sub_zsmul]; abel
  simp_rw [h, Finset.sum_sub_distrib]

private lemma zsmul_finset_sum {G ι : Type*} [AddCommGroup G] (s : Finset ι) (k : ℤ) (f : ι → G) :
    k • ∑ i ∈ s, f i = ∑ i ∈ s, k • f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ ha ih => simp [Finset.sum_insert ha, ih, smul_add]

private lemma sum_smul_zsmul {G : Type*} [AddCommGroup G] {m : ℕ} (k : ℤ) (a : Fin m → ℤ)
    (x : Fin m → G) :
    ∑ i : Fin m, (k • a) i • x i = k • ∑ i, a i • x i := by
  rw [zsmul_finset_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.smul_apply, smul_eq_mul, mul_zsmul]

private lemma sum_basisVec_real {m : ℕ} (k : Fin m) (q : Fin m → ℚ) :
    ∑ i : Fin m, (basisVec k i : ℝ) * (q i : ℝ) = (q k : ℝ) := by simp [basisVec]

private lemma sum_add_real {m : ℕ} (a b : Fin m → ℤ) (q : Fin m → ℚ) :
    ∑ i : Fin m, ((a + b) i : ℝ) * (q i : ℝ) =
      (∑ i, (a i : ℝ) * (q i : ℝ)) + ∑ i, (b i : ℝ) * (q i : ℝ) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.add_apply]; push_cast; ring

private lemma sum_sub_real {m : ℕ} (a b : Fin m → ℤ) (q : Fin m → ℚ) :
    ∑ i : Fin m, ((a - b) i : ℝ) * (q i : ℝ) =
      (∑ i, (a i : ℝ) * (q i : ℝ)) - ∑ i, (b i : ℝ) * (q i : ℝ) := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.sub_apply]; push_cast; ring

private lemma sum_smul_real {m : ℕ} (k : ℤ) (a : Fin m → ℤ) (q : Fin m → ℚ) :
    ∑ i : Fin m, ((k • a) i : ℝ) * (q i : ℝ) = (k : ℝ) * ∑ i, (a i : ℝ) * (q i : ℝ) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.smul_apply, smul_eq_mul]; push_cast; ring

private lemma cast_rat_sum_finset {ι : Type*} (s : Finset ι) (a : ι → ℤ) (q : ι → ℚ) :
    ((∑ i ∈ s, (a i : ℚ) * q i : ℚ) : ℝ) = ∑ i ∈ s, (a i : ℝ) * (q i : ℝ) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ ha ih =>
    simp only [Finset.sum_insert ha, Rat.cast_add, Rat.cast_mul, Rat.cast_intCast, ih]

private lemma cast_rat_sum_real {m : ℕ} (a : Fin m → ℤ) (q : Fin m → ℚ) :
    ((∑ i : Fin m, (a i : ℚ) * q i : ℚ) : ℝ) = ∑ i : Fin m, (a i : ℝ) * (q i : ℝ) :=
  cast_rat_sum_finset Finset.univ a q

private lemma zsmul_pos_of_pos {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {k : ℤ} (hk : 0 < k) {g : G} (hg : 0 < g) : 0 < k • g := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
  rw [natCast_zsmul]; exact nsmul_pos hg (by omega)

private lemma zsmul_nonneg_of_nonneg {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {k : ℤ} (hk : 0 ≤ k) {g : G} (hg : 0 ≤ g) : 0 ≤ k • g := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  rw [natCast_zsmul]; exact nsmul_nonneg hg n

/-- **Scaled Piecewise-Linear Cone Representation over Chang Groups**: for any continuous chain `C`,
variable list `vs : List V`, assignment `a : V → C`, and continuous term `r : ContinuousTerm V`
whose variables lie in `vs`, the scaled Chang-group value
`((2 : ℤ) ^ r.depth) • (changGroupEmbed C (r.eval a)).1` is an integer linear combination
`∑ c_i x_i` of `x = ([1̄], [a(vs_0)], …, [a(vs_{m-1})])` guarded by finite linear cones `ges`
(`0 ≤ ·`) and `gts` (`0 < ·`) such that every unit-normalized rational solution `q` (`q 0 = 1`)
satisfying `ges` and `gts` evaluates `r` identically along the same linear branch in
`Set.Icc (0 : ℝ) 1`. -/
theorem exists_scaled_linear_cone_changGroup {V C : Type*} [ContinuousAlgebra C]
    (hC : IsContinuousChain C) (vs : List V) (a : V → C) (r : ContinuousTerm V)
    (hr : ∀ z ∈ r.vars, z ∈ vs) :
    let _ : LinearOrder (ChangGroup C) := changGroupLinearOrder hC
    let x : Fin (vs.length + 1) → ChangGroup C :=
      Fin.cons (changGroupUnit C) (fun i ↦ (changGroupEmbed C (a (vs.get i))).1)
    ∃ (c : Fin (vs.length + 1) → ℤ) (ges gts : List (Fin (vs.length + 1) → ℤ)),
      ∑ i, c i • x i = ((2 : ℤ) ^ r.depth) • (changGroupEmbed C (r.eval a)).1 ∧
      (∀ b ∈ ges, 0 ≤ ∑ i, b i • x i) ∧
      (∀ d ∈ gts, 0 < ∑ i, d i • x i) ∧
      ∀ (q : Fin (vs.length + 1) → ℚ) (w : V → Set.Icc (0 : ℝ) 1),
        q 0 = 1 →
        (∀ i : Fin vs.length, (w (vs.get i)).1 = (q i.succ : ℝ)) →
        (∀ b ∈ ges, 0 ≤ ∑ i, (b i : ℚ) * q i) →
        (∀ d ∈ gts, 0 < ∑ i, (d i : ℚ) * q i) →
        ((2 : ℝ) ^ r.depth) * (r.eval w).1 = ∑ i, (c i : ℝ) * (q i : ℝ) := by
  intro _ x
  let _ : LinearOrder (ChangGroup C) := changGroupLinearOrder hC
  let e₀ : Fin (vs.length + 1) → ℤ := basisVec 0
  induction r with
  | var z =>
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp (hr z (by simp))
    refine ⟨basisVec idx.succ, [], [], ?_, by simp, by simp, fun q w _ hw _ _ ↦ ?_⟩
    · rw [sum_basisVec_zsmul, ContinuousTerm.depth_var, pow_zero, one_zsmul,
        ContinuousTerm.eval_var]
      exact congrArg (fun v ↦ (changGroupEmbed C (a v)).1) hidx
    · rw [ContinuousTerm.depth_var, pow_zero, one_mul, ContinuousTerm.eval_var,
        sum_basisVec_real, ← hidx, hw idx]
  | zero =>
    refine ⟨0, [], [], by simp, by simp, by simp, fun _ _ _ _ _ _ ↦ by simp [coe_mvZero_icc]⟩
  | neg t ih =>
    obtain ⟨ct, get, gtt, hct, hget, hgtt, hqt⟩ := ih hr
    let D : ℤ := (2 : ℤ) ^ t.depth
    refine ⟨D • e₀ - ct, get, gtt, ?_, hget, hgtt, fun q w hq0 hw hge hgt ↦ ?_⟩
    · rw [sum_sub_zsmul, sum_smul_zsmul, sum_basisVec_zsmul, hct, ContinuousTerm.depth_neg,
        ContinuousTerm.eval_neg, val_changGroupEmbed_mvNeg, smul_sub]
      rfl
    · have hwt := hqt q w hq0 hw hge hgt
      have hD : (D : ℝ) = (2 : ℝ) ^ t.depth := by dsimp [D]; push_cast; rfl
      rw [ContinuousTerm.depth_neg, ContinuousTerm.eval_neg, coe_mvNeg_icc,
        sum_sub_real, sum_smul_real, sum_basisVec_real, hq0, Rat.cast_one, hD, ← hwt]
      ring
  | kappa t ih =>
    obtain ⟨ct, get, gtt, hct, hget, hgtt, hqt⟩ := ih hr
    let D : ℤ := (2 : ℤ) ^ t.depth
    refine ⟨D • e₀ + ct, get, gtt, ?_, hget, hgtt, fun q w hq0 hw hge hgt ↦ ?_⟩
    · have hdouble :
          (2 : ℤ) • (changGroupEmbed C (ContinuousAlgebra.kappa (t.eval a))).1 =
            changGroupUnit C + (changGroupEmbed C (t.eval a)).1 := by
        rw [two_zsmul, ← changGroupStar_changGroupEmbed, changGroupStar_add_self]
      rw [sum_add_zsmul, sum_smul_zsmul, sum_basisVec_zsmul, hct]
      change D • changGroupUnit C + D • (changGroupEmbed C (t.eval a)).1 =
        ((2 : ℤ) ^ (t.depth + 1)) • (changGroupEmbed C (ContinuousAlgebra.kappa (t.eval a))).1
      rw [← smul_add, ← hdouble, ← mul_zsmul, pow_succ]
    · have hwt := hqt q w hq0 hw hge hgt
      have hD : (D : ℝ) = (2 : ℝ) ^ t.depth := by dsimp [D]; push_cast; rfl
      rw [ContinuousTerm.depth_kappa, ContinuousTerm.eval_kappa, val_kappa_unitInterval,
        sum_add_real, sum_smul_real, sum_basisVec_real, hq0, Rat.cast_one, hD, pow_succ,
        show ((2 : ℝ) ^ t.depth * 2) * (((t.eval w).1 + 1) / 2) =
          (2 : ℝ) ^ t.depth * 1 + (2 : ℝ) ^ t.depth * (t.eval w).1 by ring, hwt]
  | add t₁ t₂ ih₁ ih₂ =>
    obtain ⟨c₁, ge₁, gt₁, hc₁, hge₁, hgt₁, hq₁⟩ :=
      ih₁ (fun _ hz ↦ hr _ (List.mem_append_left _ hz))
    obtain ⟨c₂, ge₂, gt₂, hc₂, hgeb₂, hgtb₂, hq₂⟩ :=
      ih₂ (fun _ hz ↦ hr _ (List.mem_append_right _ hz))
    let d : ℕ := max t₁.depth t₂.depth
    let s₁ : ℤ := (2 : ℤ) ^ (d - t₁.depth)
    let s₂ : ℤ := (2 : ℤ) ^ (d - t₂.depth)
    let D : ℤ := (2 : ℤ) ^ d
    let c₁' : Fin (vs.length + 1) → ℤ := s₁ • c₁
    let c₂' : Fin (vs.length + 1) → ℤ := s₂ • c₂
    have hs₁_mul : s₁ * (2 : ℤ) ^ t₁.depth = D := by
      dsimp [s₁, D]; rw [← pow_add, Nat.sub_add_cancel (Nat.le_max_left _ _)]
    have hs₂_mul : s₂ * (2 : ℤ) ^ t₂.depth = D := by
      dsimp [s₂, D]; rw [← pow_add, Nat.sub_add_cancel (Nat.le_max_right _ _)]
    have hc₁' : ∑ i, c₁' i • x i = D • (changGroupEmbed C (t₁.eval a)).1 := by
      rw [sum_smul_zsmul, hc₁, ← mul_zsmul, hs₁_mul]
    have hc₂' : ∑ i, c₂' i • x i = D • (changGroupEmbed C (t₂.eval a)).1 := by
      rw [sum_smul_zsmul, hc₂, ← mul_zsmul, hs₂_mul]
    have hD_pos : (0 : ℤ) < D := pow_pos (by decide) d
    have hD_real : (D : ℝ) = (2 : ℝ) ^ d := by dsimp [D]; push_cast; rfl
    have hD_real_pos : (0 : ℝ) < (2 : ℝ) ^ d := pow_pos zero_lt_two d
    have hs₁_real : (s₁ : ℝ) * (2 : ℝ) ^ t₁.depth = (2 : ℝ) ^ d := by
      dsimp [s₁]; push_cast; rw [← pow_add, Nat.sub_add_cancel (Nat.le_max_left _ _)]
    have hs₂_real : (s₂ : ℝ) * (2 : ℝ) ^ t₂.depth = (2 : ℝ) ^ d := by
      dsimp [s₂]; push_cast; rw [← pow_add, Nat.sub_add_cancel (Nat.le_max_right _ _)]
    by_cases hle :
        (changGroupEmbed C (t₁.eval a)).1 + (changGroupEmbed C (t₂.eval a)).1 ≤ changGroupUnit C
    · let bHead : Fin (vs.length + 1) → ℤ := D • e₀ - c₁' - c₂'
      refine ⟨c₁' + c₂', bHead :: (ge₁ ++ ge₂), gt₁ ++ gt₂, ?_, ?_, ?_,
          fun q w hq0 hw hge hgt ↦ ?_⟩
      · rw [sum_add_zsmul, hc₁', hc₂', ← smul_add, ContinuousTerm.depth_add,
          ContinuousTerm.eval_add, val_changGroupEmbed_mvAdd, inf_eq_left.mpr hle]
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb'
        · dsimp only [bHead, e₀]
          rw [sum_sub_zsmul, sum_sub_zsmul, sum_smul_zsmul, sum_basisVec_zsmul, hc₁', hc₂',
            sub_sub, ← smul_add, ← smul_sub]
          exact zsmul_nonneg_of_nonneg hD_pos.le (sub_nonneg.mpr hle)
        · exact (List.mem_append.mp hb').elim (hge₁ b) (hgeb₂ b)
      · exact fun d₀ hd₀ ↦ (List.mem_append.mp hd₀).elim (hgt₁ d₀) (hgtb₂ d₀)
      · have hw₁ := hq₁ q w hq0 hw
          (fun b hb ↦ hge b (List.mem_cons_of_mem _ (List.mem_append_left _ hb)))
          (fun d₀ hd₀ ↦ hgt d₀ (List.mem_append_left _ hd₀))
        have hw₂ := hq₂ q w hq0 hw
          (fun b hb ↦ hge b (List.mem_cons_of_mem _ (List.mem_append_right _ hb)))
          (fun d₀ hd₀ ↦ hgt d₀ (List.mem_append_right _ hd₀))
        have hc₁'_real : ∑ i, (c₁' i : ℝ) * (q i : ℝ) = (2 : ℝ) ^ d * (t₁.eval w).1 := by
          rw [sum_smul_real, ← hw₁, ← mul_assoc, hs₁_real]
        have hc₂'_real : ∑ i, (c₂' i : ℝ) * (q i : ℝ) = (2 : ℝ) ^ d * (t₂.eval w).1 := by
          rw [sum_smul_real, ← hw₂, ← mul_assoc, hs₂_real]
        have hb_real : (0 : ℝ) ≤ ∑ i, (bHead i : ℝ) * (q i : ℝ) := by
          rw [← cast_rat_sum_real]
          exact_mod_cast hge bHead List.mem_cons_self
        dsimp only [bHead, e₀] at hb_real
        rw [sum_sub_real, sum_sub_real, sum_smul_real, sum_basisVec_real, hq0, Rat.cast_one,
          hD_real, hc₁'_real, hc₂'_real] at hb_real
        have hsum_le : (t₁.eval w).1 + (t₂.eval w).1 ≤ 1 := by
          nlinarith
        rw [ContinuousTerm.depth_add, ContinuousTerm.eval_add, coe_mvAdd_icc,
          inf_eq_left.mpr hsum_le, sum_add_real, hc₁'_real, hc₂'_real]
        ring
    · have hlt :
          changGroupUnit C <
            (changGroupEmbed C (t₁.eval a)).1 + (changGroupEmbed C (t₂.eval a)).1 :=
        lt_of_not_ge hle
      let dHead : Fin (vs.length + 1) → ℤ := c₁' + c₂' - D • e₀
      refine ⟨D • e₀, ge₁ ++ ge₂, dHead :: (gt₁ ++ gt₂), ?_, ?_, ?_,
          fun q w hq0 hw hge hgt ↦ ?_⟩
      · rw [sum_smul_zsmul, sum_basisVec_zsmul, ContinuousTerm.depth_add,
          ContinuousTerm.eval_add, val_changGroupEmbed_mvAdd, inf_eq_right.mpr hlt.le]
        rfl
      · exact fun b hb ↦ (List.mem_append.mp hb).elim (hge₁ b) (hgeb₂ b)
      · intro d₀ hd₀
        rcases List.mem_cons.mp hd₀ with rfl | hd₀'
        · dsimp only [dHead, e₀]
          rw [sum_sub_zsmul, sum_add_zsmul, sum_smul_zsmul D (basisVec 0), sum_basisVec_zsmul,
            hc₁', hc₂', ← smul_add, ← smul_sub]
          exact zsmul_pos_of_pos hD_pos (sub_pos.mpr hlt)
        · exact (List.mem_append.mp hd₀').elim (hgt₁ d₀) (hgtb₂ d₀)
      · have hw₁ := hq₁ q w hq0 hw
          (fun b hb ↦ hge b (List.mem_append_left _ hb))
          (fun d₀ hd₀ ↦ hgt d₀ (List.mem_cons_of_mem _ (List.mem_append_left _ hd₀)))
        have hw₂ := hq₂ q w hq0 hw
          (fun b hb ↦ hge b (List.mem_append_right _ hb))
          (fun d₀ hd₀ ↦ hgt d₀ (List.mem_cons_of_mem _ (List.mem_append_right _ hd₀)))
        have hc₁'_real : ∑ i, (c₁' i : ℝ) * (q i : ℝ) = (2 : ℝ) ^ d * (t₁.eval w).1 := by
          rw [sum_smul_real, ← hw₁, ← mul_assoc, hs₁_real]
        have hc₂'_real : ∑ i, (c₂' i : ℝ) * (q i : ℝ) = (2 : ℝ) ^ d * (t₂.eval w).1 := by
          rw [sum_smul_real, ← hw₂, ← mul_assoc, hs₂_real]
        have hd_real : (0 : ℝ) < ∑ i, (dHead i : ℝ) * (q i : ℝ) := by
          rw [← cast_rat_sum_real]
          exact_mod_cast hgt dHead List.mem_cons_self
        dsimp only [dHead, e₀] at hd_real
        rw [sum_sub_real, sum_add_real, sum_smul_real D (basisVec 0), sum_basisVec_real, hq0,
          Rat.cast_one, hD_real, hc₁'_real, hc₂'_real] at hd_real
        have hsum_ge : 1 ≤ (t₁.eval w).1 + (t₂.eval w).1 := by
          nlinarith
        rw [ContinuousTerm.depth_add, ContinuousTerm.eval_add, coe_mvAdd_icc,
          inf_eq_right.mpr hsum_ge, sum_smul_real, sum_basisVec_real, hq0, Rat.cast_one, hD_real]

/-- If a continuous term `τ` evaluates to a nonzero element `τ.eval a ≠ 0` in a continuous chain
`C`, then there exists a rational-valued assignment `w₀ : V → Set.Icc (0 : ℚ) 1` on which `τ`
evaluates to a strictly positive element in `gammaContinuousAlgebra (1 : ℚ) isTwoDivisible_rat`. -/
theorem exists_rat_unitInterval_eval_pos_of_ne_mvZero {V C : Type*} [ContinuousAlgebra C]
    (hC : IsContinuousChain C) {τ : ContinuousTerm V} {a : V → C}
    (hne : τ.eval a ≠ MVAlgebra.mvZero) :
    ∃ w₀ : V → Set.Icc (0 : ℚ) 1,
      0 < (@ContinuousTerm.eval V (Set.Icc (0 : ℚ) 1)
        (gammaContinuousAlgebra (1 : ℚ) isTwoDivisible_rat) w₀ τ).1 := by
  classical
  let _ : Nontrivial C := ⟨⟨τ.eval a, MVAlgebra.mvZero, hne⟩⟩
  let _ : LinearOrder (ChangGroup C) := changGroupLinearOrder hC
  let vs : List V := τ.vars.dedup
  have hnd : vs.Nodup := List.nodup_dedup _
  obtain ⟨c, ges, gts, hc, hges, hgts, hqw⟩ :=
    exists_scaled_linear_cone_changGroup hC vs a τ (fun _ hz ↦ List.mem_dedup.mpr hz)
  let x : Fin (vs.length + 1) → ChangGroup C :=
    Fin.cons (changGroupUnit C) (fun i ↦ (changGroupEmbed C (a (vs.get i))).1)
  have hpos_eval : (0 : ChangGroup C) < (changGroupEmbed C (τ.eval a)).1 := by
    have hlt : (changGroupEmbed C MVAlgebra.mvZero).1 < (changGroupEmbed C (τ.eval a)).1 :=
      val_changGroupEmbed_lt_iff.mpr ⟨MVAlgebra.zero_mvLe _, hne.symm⟩
    rwa [val_changGroupEmbed_mvZero] at hlt
  have hpos_scaled : (0 : ChangGroup C) < ∑ i, c i • x i := by
    rw [hc]
    exact zsmul_pos_of_pos (pow_pos (by decide) τ.depth) hpos_eval
  let e₀ : Fin (vs.length + 1) → ℤ := basisVec 0
  let bndLo := List.ofFn (fun i : Fin vs.length ↦ basisVec (m := vs.length + 1) i.succ)
  let bndHi := List.ofFn
    (fun i : Fin vs.length ↦ e₀ - basisVec (m := vs.length + 1) i.succ)
  obtain ⟨q, hq0, _, hq_ge, hq_gt⟩ :=
    Order.exists_rat_unit_solution_le_of_linearOrderedAddCommGroup
      [] (bndLo ++ bndHi ++ ges) (c :: gts)
      ⟨x, changGroupUnit_pos C, by simp,
        fun b hb ↦ by
          simp only [List.mem_append] at hb
          rcases hb with (h | h) | h
          · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
            rw [sum_basisVec_zsmul]
            exact (changGroupEmbed C _).2.1
          · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
            rw [sum_sub_zsmul, sum_basisVec_zsmul, sum_basisVec_zsmul]
            exact sub_nonneg.mpr (changGroupEmbed C _).2.2
          · exact hges b h,
        fun d hd ↦ (List.mem_cons.mp hd).elim
          (fun h ↦ h ▸ hpos_scaled) (hgts d)⟩
  have hlo (i : Fin vs.length) : 0 ≤ q i.succ := by
    have h := hq_ge (basisVec i.succ) (by simp [bndLo, List.mem_ofFn])
    simpa [basisVec] using h
  have hhi (i : Fin vs.length) : q i.succ ≤ 1 := by
    let bHi : Fin (vs.length + 1) → ℤ := e₀ - basisVec i.succ
    have h := hq_ge bHi (by simp [bHi, bndHi, List.mem_ofFn])
    have hsub : ∑ j : Fin (vs.length + 1), (bHi j : ℚ) * q j = q 0 - q i.succ := by
      have hr := sum_sub_real e₀ (basisVec i.succ) q
      rw [sum_basisVec_real, sum_basisVec_real, ← cast_rat_sum_real] at hr
      exact_mod_cast hr
    rw [hsub, hq0] at h
    linarith
  let w₀ : V → Set.Icc (0 : ℚ) 1 := fun z ↦
    if h : ∃ i : Fin vs.length, vs.get i = z then
      ⟨q (Classical.choose h).succ, hlo _, hhi _⟩
    else
      ⟨0, le_rfl, zero_le_one⟩
  have hw₀ (i : Fin vs.length) : (w₀ (vs.get i)).1 = q i.succ := by
    have hex : ∃ j : Fin vs.length, vs.get j = vs.get i := ⟨i, rfl⟩
    dsimp only [w₀]
    simp only [hex, ↓reduceDIte]
    rw [hnd.get_inj_iff.mp (Classical.choose_spec hex)]
  let instQ : ContinuousAlgebra (Set.Icc (0 : ℚ) 1) :=
    gammaContinuousAlgebra (1 : ℚ) isTwoDivisible_rat
  let fHom : @ContinuousHom (Set.Icc (0 : ℚ) 1) (Set.Icc (0 : ℝ) 1) instQ
      instContinuousAlgebraUnitInterval := ratUnitIntervalContinuousHom
  let w : V → Set.Icc (0 : ℝ) 1 := ⇑fHom ∘ w₀
  have hw (i : Fin vs.length) : (w (vs.get i)).1 = (q i.succ : ℝ) := by
    change (ratUnitIntervalMVHom (w₀ (vs.get i))).1 = (q i.succ : ℝ)
    rw [val_ratUnitIntervalMVHom, hw₀ i]
  have heval_real := hqw q w hq0 hw
    (fun b hb ↦ hq_ge b (by simp [hb]))
    (fun d hd ↦ hq_gt d (List.mem_cons_of_mem _ hd))
  have hc_pos : (0 : ℝ) < ∑ i, (c i : ℝ) * (q i : ℝ) := by
    rw [← cast_rat_sum_real]
    exact_mod_cast hq_gt c List.mem_cons_self
  have hw_pos : 0 < (τ.eval w).1 :=
    pos_of_mul_pos_right (heval_real.symm ▸ hc_pos) (pow_pos zero_lt_two τ.depth).le
  have hmap :
      (@DFunLike.coe _ _ _ (@ContinuousHom.instFunLike _ _ instQ _) fHom
        (@ContinuousTerm.eval V (Set.Icc (0 : ℚ) 1) instQ w₀ τ)).1 = (τ.eval w).1 :=
    congrArg Subtype.val (@ContinuousHom.map_eval V _ _ instQ _ fHom w₀ τ)
  rw [val_ratUnitIntervalContinuousHom] at hmap
  refine ⟨w₀, ?_⟩
  exact_mod_cast (hmap.symm ▸ hw_pos)

/-- Real unit-interval countermodel extraction: if `τ.eval a ≠ 0` in a continuous chain `C`, then
there exists an assignment `w : V → Set.Icc (0 : ℝ) 1` with `0 < (τ.eval w).1`. -/
theorem exists_unitInterval_eval_pos_of_ne_mvZero {V C : Type*} [ContinuousAlgebra C]
    (hC : IsContinuousChain C) {τ : ContinuousTerm V} {a : V → C}
    (hne : τ.eval a ≠ MVAlgebra.mvZero) :
    ∃ w : V → Set.Icc (0 : ℝ) 1, 0 < (τ.eval w).1 := by
  obtain ⟨w₀, hw₀⟩ := exists_rat_unitInterval_eval_pos_of_ne_mvZero hC hne
  let instQ : ContinuousAlgebra (Set.Icc (0 : ℚ) 1) :=
    gammaContinuousAlgebra (1 : ℚ) isTwoDivisible_rat
  let fHom : @ContinuousHom (Set.Icc (0 : ℚ) 1) (Set.Icc (0 : ℝ) 1) instQ
      instContinuousAlgebraUnitInterval := ratUnitIntervalContinuousHom
  refine ⟨⇑fHom ∘ w₀, ?_⟩
  have hmap := congrArg Subtype.val (@ContinuousHom.map_eval V _ _ instQ _ fHom w₀ τ)
  rw [← hmap, val_ratUnitIntervalContinuousHom]
  exact_mod_cast hw₀

end ScaledPiecewiseLinearCone

section ChangCompleteness

/-- **Chang's Equational Completeness Theorem for Continuous Algebras** (five-way `List.TFAE`,
universe-polymorphic in `Type u`): for any continuous equation `eq : ContinuousEquation V`, the
following are equivalent:
1. `eq` is satisfied by every continuous algebra `A : Type u`;
2. `eq` is satisfied by every continuous chain `C : Type u`;
3. `eq` is satisfied by the standard real unit-interval continuous algebra `Set.Icc (0 : ℝ) 1`;
4. `eq` is satisfied by the dual unit-interval continuous algebra `UnitIntervalDual` (`[1, 0]`);
5. `eq` is satisfied by the rational unit-interval continuous algebra
   `(Set.Icc (0 : ℚ) 1, gammaContinuousAlgebra (1 : ℚ) isTwoDivisible_rat)`. -/
theorem satisfiesEquation_tfae.{u} {V : Type*} (eq : ContinuousEquation V) :
    List.TFAE
      [∀ (A : Type u) [ContinuousAlgebra A], SatisfiesEquation A eq,
       ∀ (C : Type u) [ContinuousAlgebra C], IsContinuousChain C → SatisfiesEquation C eq,
       SatisfiesEquation (Set.Icc (0 : ℝ) 1) eq,
       SatisfiesEquation UnitIntervalDual eq,
       @SatisfiesEquation V (Set.Icc (0 : ℚ) 1)
         (gammaContinuousAlgebra (1 : ℚ) isTwoDivisible_rat) eq] := by
  let instQ : ContinuousAlgebra (Set.Icc (0 : ℚ) 1) :=
    gammaContinuousAlgebra (1 : ℚ) isTwoDivisible_rat
  tfae_have 1 ↔ 2 := forall_satisfiesEquation_iff_chains.{u} eq
  tfae_have 2 → 3 := fun hchains v ↦ by
    have hup := hchains (_root_.ULift.{u} (Set.Icc (0 : ℝ) 1))
      (ULift.isContinuousChain_iff.mpr isContinuousChain_unitInterval)
      (ULift.continuousHomUp.{u} (Set.Icc (0 : ℝ) 1) ∘ v)
    have hdown := congrArg (ULift.continuousHomDown.{u} (Set.Icc (0 : ℝ) 1)) hup
    rwa [ContinuousHom.map_eval, ContinuousHom.map_eval] at hdown
  tfae_have 3 ↔ 4 := unitIntervalDualContinuousEquiv.satisfiesEquation_iff eq
  tfae_have 3 → 5 := fun hreal v₀ ↦ by
    let fHom : @ContinuousHom (Set.Icc (0 : ℚ) 1) (Set.Icc (0 : ℝ) 1) instQ
        instContinuousAlgebraUnitInterval := ratUnitIntervalContinuousHom
    apply ratUnitIntervalContinuousHom_injective
    have hm₁ := @ContinuousHom.map_eval V _ _ instQ _ fHom v₀ eq.lhs
    have hm₂ := @ContinuousHom.map_eval V _ _ instQ _ fHom v₀ eq.rhs
    exact hm₁.trans ((hreal _).trans hm₂.symm)
  tfae_have 5 → 2 := by
    intro hrat C _ hC
    rw [satisfiesEquation_iff_dist_eq_zero]
    let τ : ContinuousTerm V :=
      .add (.neg (.add (.neg eq.lhs) eq.rhs)) (.neg (.add (.neg eq.rhs) eq.lhs))
    have hrat_zero : @SatisfiesEquation V (Set.Icc (0 : ℚ) 1) instQ ⟨τ, .zero⟩ :=
      (@satisfiesEquation_iff_dist_eq_zero V (Set.Icc (0 : ℚ) 1) instQ eq.lhs eq.rhs).mp hrat
    intro a
    by_contra hne
    dsimp only at hne
    rw [ContinuousTerm.eval_zero] at hne
    obtain ⟨w₀, hw₀_pos⟩ := exists_rat_unitInterval_eval_pos_of_ne_mvZero hC hne
    have hw₀_zero :
        (@ContinuousTerm.eval V (Set.Icc (0 : ℚ) 1) instQ w₀ τ).1 =
          (MVAlgebra.mvZero : Set.Icc (0 : ℚ) 1).1 :=
      congrArg Subtype.val (hrat_zero w₀)
    rw [coe_mvZero_icc] at hw₀_zero
    linarith
  tfae_finish

/-- **Chang's Completeness Theorem for Continuous Algebras** (universe-polymorphic in `Type u`): a
continuous equation is satisfied by every continuous algebra in `Type u` if and only if it is
satisfied by `Set.Icc (0 : ℝ) 1`. -/
theorem forall_satisfiesEquation_iff_unitInterval.{u} {V : Type*} (eq : ContinuousEquation V) :
    (∀ (A : Type u) [ContinuousAlgebra A], SatisfiesEquation A eq) ↔
      SatisfiesEquation (Set.Icc (0 : ℝ) 1) eq :=
  (satisfiesEquation_tfae.{u} eq).out 1 3

/-- String-level formulation of **Chang's Completeness Theorem for Continuous Algebras**: a pair of
well-formed continuous term strings `τ, σ` satisfies `A ⊨ τ = σ` in every continuous algebra
`A : Type u` if and only if `[0, 1] ⊨ τ = σ` in `Set.Icc (0 : ℝ) 1`. -/
theorem forall_satisfiesStringEquation_iff_unitInterval.{u} {V : Type*}
    (τ σ : List (ContinuousSym V))
    (hτ : IsContinuousTermString τ) (hσ : IsContinuousTermString σ) :
    (∀ (A : Type u) [ContinuousAlgebra A], SatisfiesStringEquation A τ σ hτ hσ) ↔
      SatisfiesStringEquation (Set.Icc (0 : ℝ) 1) τ σ hτ hσ :=
  forall_satisfiesEquation_iff_unitInterval.{u}
    ⟨(continuousTermEquivString V).symm ⟨τ, hτ⟩,
     (continuousTermEquivString V).symm ⟨σ, hσ⟩⟩

/-- Term evaluation on the standard real unit-interval continuous algebra `Set.Icc (0 : ℝ) 1`
coincides with evaluating the translated $\ell u^*$-term `τ.toLUStarTerm` in `(ℝ, 1)` at `y = 1`. -/
theorem val_unitInterval_eval_eq_toLUStarTerm_eval {V : Type*}
    (w : V → Set.Icc (0 : ℝ) 1) (τ : ContinuousTerm V) :
    (τ.eval w).1 =
      τ.toLUStarTerm.eval (1 : ℝ) isTwoDivisible_real
        (fun o ↦ Option.elim o (1 : ℝ) (fun x ↦ (w x).1)) := by
  have h := val_gammaContinuousAlgebra_eval_eq_toLUStarTerm_eval (1 : ℝ) isTwoDivisible_real w τ
  rwa [gammaContinuousAlgebra_real_eq_unitInterval] at h

/-- Bridge between zero-equation satisfaction in `Set.Icc (0 : ℝ) 1` (`Γ(ℝ, 1, *)`) and real
$\ell u^*$-term evaluation `τ.toLUStarTerm.eval 1 _ (w, 1) = 0`. -/
theorem satisfiesEquation_zero_unitInterval_iff_toLUStarTerm_eval_real {V : Type*}
    (τ : ContinuousTerm V) :
    SatisfiesEquation (Set.Icc (0 : ℝ) 1) ⟨τ, .zero⟩ ↔
      ∀ w : V → Set.Icc (0 : ℝ) 1,
        τ.toLUStarTerm.eval (1 : ℝ) isTwoDivisible_real
          (fun o ↦ Option.elim o (1 : ℝ) (fun x ↦ (w x).1)) = 0 := by
  rw [satisfiesEquation_iff]
  refine forall_congr' fun w ↦ ?_
  dsimp only
  rw [ContinuousTerm.eval_zero, Subtype.ext_iff, coe_mvZero_icc,
    val_unitInterval_eval_eq_toLUStarTerm_eval]

end ChangCompleteness

/-! ### Section 3: Formula-to-Term Translation and Algebraic Weak Completeness of CPL -/

namespace CPLFormula

/-- Translate a CPL formula `α : CPLFormula I` to a continuous term `τ_α : ContinuousTerm I` by
substituting `β ∸ γ` with `τ_β ⊕ ¬τ_γ`, `¬β` with `¬τ_β`, `½β` with `κ τ_β`, and propositional
variables with term variables. -/
def toContinuousTerm {I : Type*} : CPLFormula I → ContinuousTerm I
  | .var i => .var i
  | .tsub β γ => .add β.toContinuousTerm (.neg γ.toContinuousTerm)
  | .neg β => .neg β.toContinuousTerm
  | .half β => .kappa β.toContinuousTerm

@[simp, grind =] theorem toContinuousTerm_var {I : Type*} (i : I) :
    (var i).toContinuousTerm = .var i := rfl
@[simp, grind =] theorem toContinuousTerm_tsub {I : Type*} (β γ : CPLFormula I) :
    (tsub β γ).toContinuousTerm = .add β.toContinuousTerm (.neg γ.toContinuousTerm) := rfl
@[simp, grind =] theorem toContinuousTerm_neg {I : Type*} (β : CPLFormula I) :
    (neg β).toContinuousTerm = .neg β.toContinuousTerm := rfl
@[simp, grind =] theorem toContinuousTerm_half {I : Type*} (β : CPLFormula I) :
    (half β).toContinuousTerm = .kappa β.toContinuousTerm := rfl

/-- Evaluating `α.toContinuousTerm` in any continuous algebra `A` coincides with
`CPLFormula.evalAlg`. -/
@[simp, grind =]
theorem eval_toContinuousTerm_eq_evalAlg {I A : Type*} [ContinuousAlgebra A]
    (v : I → A) (α : CPLFormula I) :
    α.toContinuousTerm.eval v = α.evalAlg v := by
  induction α with
  | var _ => rfl
  | tsub _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | neg _ ih => simp [ih]
  | half _ ih => simp [ih]

end CPLFormula

/-- Evaluating the translated continuous term `α.toContinuousTerm` in the Lindenbaum–Tarski
continuous algebra `CPLLindenbaum I` on the propositional variable classes `i ↦ [.var i]` recovers
`[α]`. -/
theorem CPLLindenbaum.eval_toContinuousTerm_mk_var {I : Type*} [Nonempty I] (α : CPLFormula I) :
    α.toContinuousTerm.eval (fun i ↦ CPLLindenbaum.mk (.var i)) = CPLLindenbaum.mk α := by
  rw [CPLFormula.eval_toContinuousTerm_eq_evalAlg, CPLLindenbaum.evalAlg_mk_var]

namespace CPLFormula

/-- **Weak Completeness of Continuous Propositional Logic**: every tautology `α : CPLFormula I`
(`⊨ α`) is syntactically provable from the empty set of hypotheses (`⊢ α`). -/
theorem provable_empty_of_isTautology {I : Type*} {α : CPLFormula I}
    (h : α.IsTautology) : CPLFormula.Provable ∅ α := by
  let _ : Nonempty I := α.nonempty_index
  by_contra hnot
  have hmk_ne : CPLLindenbaum.mk α ≠ (MVAlgebra.mvOne : CPLLindenbaum I) :=
    mt (provable_empty_iff_mk_eq_mvOne α).mpr hnot
  have hnot_C : ¬ SatisfiesEquation (CPLLindenbaum I) ⟨α.toContinuousTerm, .one⟩ := by
    intro hsat
    have heval := hsat (fun i ↦ CPLLindenbaum.mk (.var i))
    rw [CPLLindenbaum.eval_toContinuousTerm_mk_var, ContinuousTerm.eval_one] at heval
    exact hmk_ne heval
  have hnot_Icc : ¬ SatisfiesEquation (Set.Icc (0 : ℝ) 1) ⟨α.toContinuousTerm, .one⟩ :=
    mt (forall_satisfiesEquation_iff_unitInterval ⟨α.toContinuousTerm, .one⟩).mpr
      (fun hall ↦ hnot_C (hall (CPLLindenbaum I)))
  rw [satisfiesEquation_iff] at hnot_Icc
  push Not at hnot_Icc
  obtain ⟨a, ha⟩ := hnot_Icc
  dsimp only at ha
  rw [ContinuousTerm.eval_one] at ha
  have hdual_ne :
      @ContinuousTerm.eval I UnitIntervalDual _
        (⇑unitIntervalDualContinuousEquiv.toContinuousHom ∘ a) α.toContinuousTerm ≠
        (MVAlgebra.mvOne : UnitIntervalDual) := by
    rw [← unitIntervalDualContinuousEquiv.toContinuousHom.map_eval,
      ← unitIntervalDualContinuousEquiv.toContinuousHom.map_mvOne]
    exact unitIntervalDualContinuousEquiv.injective.ne ha
  let v₀ : I → Set.Icc (0 : ℝ) 1 := fun i ↦ MVAlgebra.mvNeg (a i)
  have hv₀ : (α.eval v₀).1 ≠ 0 := by
    rw [ne_eq, eval_eq_zero_iff_evalDual_eq_mvOne, evalDual_eq_evalAlg,
      ← eval_toContinuousTerm_eq_evalAlg]
    exact hdual_ne
  exact hv₀ (isTautology_iff.mp h v₀)

/-- Soundness and weak completeness of CPL: a formula `α : CPLFormula I` is provable from `∅` if
and only if `α` is a tautology (`⊢ α ↔ ⊨ α`). -/
theorem provable_empty_iff_isTautology {I : Type*} (α : CPLFormula I) :
    CPLFormula.Provable ∅ α ↔ α.IsTautology :=
  ⟨Provable.isTautology, provable_empty_of_isTautology⟩

/-- Inductive Hilbert derivability from `∅` in CPL coincides with `[0, 1]` tautologyhood. -/
theorem derivable_empty_iff_isTautology {I : Type*} (α : CPLFormula I) :
    CPLFormula.Derivable ∅ α ↔ α.IsTautology :=
  derivable_iff_provable.trans (provable_empty_iff_isTautology α)

/-- Algebraic soundness and completeness of CPL across all continuous algebras in `Type u`: for
`I : Type u` and `α : CPLFormula I`, `⊢ α` holds if and only if `α.evalAlg v = MVAlgebra.mvOne` in
every continuous algebra `A : Type u` and valuation `v : I → A`. -/
theorem provable_empty_iff_forall_evalAlg_eq_mvOne.{u} {I : Type u} (α : CPLFormula I) :
    CPLFormula.Provable ∅ α ↔
      ∀ (A : Type u) [ContinuousAlgebra A] (v : I → A), α.evalAlg v = MVAlgebra.mvOne := by
  refine ⟨fun h A _ v ↦ h.evalAlg_eq_mvOne v (fun _ hm ↦ False.elim hm), fun hall ↦ ?_⟩
  have hall_eq : ∀ (A : Type u) [ContinuousAlgebra A],
      SatisfiesEquation A ⟨α.toContinuousTerm, .one⟩ := fun A _ v ↦ by
    rw [eval_toContinuousTerm_eq_evalAlg, ContinuousTerm.eval_one]
    exact hall A v
  have hicc := (forall_satisfiesEquation_iff_unitInterval.{u} ⟨α.toContinuousTerm, .one⟩).mp hall_eq
  refine provable_empty_of_isTautology
    ((isTautology_iff_forall_evalAlg_unitInterval_eq_mvOne α).mpr fun u ↦ ?_)
  have hu := hicc u
  rwa [eval_toContinuousTerm_eq_evalAlg, ContinuousTerm.eval_one] at hu

end CPLFormula

/-! ### Section 4: Intended-Domain Non-Vacuity and Sharpness Witnesses -/

section NonVacuityWitnesses

/-- Equational validity of `κ x ⊙ κ x = x` (`¬(¬κ x ⊕ ¬κ x) = x`) across all continuous algebras
in `Type u`, verified on `Set.Icc (0 : ℝ) 1` via Chang's completeness theorem. -/
theorem forall_satisfiesEquation_mvMul_kappa_self.{u} :
    ∀ (A : Type u) [ContinuousAlgebra A],
      SatisfiesEquation A
        ⟨(.neg (.add (.neg (.kappa (.var 0))) (.neg (.kappa (.var 0)))) : ContinuousTerm ℕ),
         .var 0⟩ := by
  rw [forall_satisfiesEquation_iff_unitInterval.{u}]
  intro v
  apply Subtype.ext
  simp only [ContinuousTerm.eval_neg, ContinuousTerm.eval_add, ContinuousTerm.eval_kappa,
    ContinuousTerm.eval_var, coe_mvNeg_icc, coe_mvAdd_icc, val_kappa_unitInterval]
  change 1 - min ((1 - ((v 0).1 + 1) / 2) + (1 - ((v 0).1 + 1) / 2)) 1 = (v 0).1
  rw [min_eq_left (by linarith [(v 0).2.1])]
  ring

/-- Non-validity witness: the continuous equation `κ x = x` is not satisfied across all continuous
algebras in `Type u` (failing on `Set.Icc (0 : ℝ) 1` at `x = 0`, where `κ 0 = 1/2 ≠ 0`). -/
theorem not_forall_satisfiesEquation_kappa_eq_self.{u} :
    ¬ ∀ (A : Type u) [ContinuousAlgebra A],
        SatisfiesEquation A ⟨(.kappa (.var 0) : ContinuousTerm ℕ), .var 0⟩ := by
  rw [forall_satisfiesEquation_iff_unitInterval.{u}]
  intro h
  have h0 := congrArg Subtype.val (h (fun _ ↦ MVAlgebra.mvZero))
  simp [coe_mvZero_icc] at h0

/-- Non-trivial halving tautology `(½ α) ∸ α` proved syntactically (`⊢ (½ α) ∸ α`) via CPL weak
completeness. -/
theorem CPLFormula.provable_half_tsub_self {I : Type*} (α : CPLFormula I) :
    CPLFormula.Provable ∅ (α.half.tsub α) := by
  refine CPLFormula.provable_empty_of_isTautology (CPLFormula.isTautology_iff.mpr fun v₀ ↦ ?_)
  rw [CPLFormula.val_eval_tsub, CPLFormula.val_eval_half]
  exact max_eq_left (by linarith [(α.eval v₀).2.1])

/-- Non-trivial halving-sum tautology `α ∸ ¬(¬(½ α) ∸ ½ α)` (`v(α) ∸ (v(α)/2 + v(α)/2) = 0`)
proved syntactically (`⊢ α ∸ ¬(¬(½ α) ∸ ½ α)`) via CPL weak completeness. -/
theorem CPLFormula.provable_self_tsub_half_add_half {I : Type*} (α : CPLFormula I) :
    CPLFormula.Provable ∅ (α.tsub (α.half.neg.tsub α.half).neg) := by
  refine CPLFormula.provable_empty_of_isTautology (CPLFormula.isTautology_iff.mpr fun v₀ ↦ ?_)
  simp only [CPLFormula.val_eval_tsub, CPLFormula.val_eval_neg, CPLFormula.val_eval_half]
  have hle := (α.eval v₀).2.2
  have hmid : max (0 : ℝ) (1 - (α.eval v₀).1 / 2 - (α.eval v₀).1 / 2) = 1 - (α.eval v₀).1 := by
    rw [show 1 - (α.eval v₀).1 / 2 - (α.eval v₀).1 / 2 = 1 - (α.eval v₀).1 by ring]
    exact max_eq_right (by linarith)
  rw [hmid]
  ring_nf
  exact max_self 0

/-- Sharpness witness: `P₀ ∸ ½ P₀` is not provable from `∅` in `CPLFormula ℕ` (evaluating to
`1/2 ≠ 0` when `v₀(0) = 1`). -/
theorem CPLFormula.not_provable_var_tsub_half :
    ¬ CPLFormula.Provable ∅ ((CPLFormula.var 0 : CPLFormula ℕ).tsub (CPLFormula.var 0).half) := by
  rw [CPLFormula.provable_empty_iff_isTautology, CPLFormula.isTautology_iff]
  intro h
  have h1 := h (fun _ ↦ ⟨1, zero_le_one, le_rfl⟩)
  simp at h1
  norm_num at h1

end NonVacuityWitnesses

end Papers.arxiv_2501_13114
