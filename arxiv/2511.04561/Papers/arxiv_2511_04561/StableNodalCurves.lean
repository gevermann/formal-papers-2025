module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattia Morbello, "Moduli space of
   connections on rational irregular curves", arXiv:2511.04561,
   https://arxiv.org/abs/2511.04561. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2511.04561/README.md.
-/

public import Papers.arxiv_2511_04561.IrregularCurves
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.Basic
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.Iso
public import TauCeti.Geometry.Manifold.Diffeomorph.Sigma
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Automorphism

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Irregular Stable Nodal Curves and Boundary Limit Configurations (`Section 4.2`)

Formalization of Section 4.2 (`\label{secstabnod}`, lines 949–1076) of Mattia Morbello's paper
`arXiv:2511.04561`: stability of rational irregular curves, rational nodal curves built directly
on `TauCeti.NodalGluing.FlagPairData`, the branch-preserving automorphism decomposition
`Aut(C₁ ∪_p C₂) ≅ Aut(C₁; p) × Aut(C₂; p)` (Fact in Section 4.2), irregular nodal curves and
their stability criteria, Example 4.8, and all eight boundary Möbius transformations, limit
computations, and stable 2-component irregular nodal curves over `A₀`, `Q⁰`, `Q¹`, `Q^∞`,
`B₀¹`, `B_∞⁰`, `B_∞^∞`, and `Ā_∞` under standard Lean axioms.

## Main declarations

- `IrregularCurve.autSubgroup`, `IrregularCurve.IsStable`, `pgl_eq_one_of_fix_three`,
  `pgl_eq_one_of_fix_rJetOne_and_point`, `RationalIrregularCurve41.stabilizer_eq_bot`,
  `canonicalCurve41_isStable`, `smul_canonicalCurve41_isStable`
- `pglEquivBiholo`, `RationalNodalCurve`, `twoComponentNodalCurve`, `branchPreservingAut`,
  `twoComponent_branchPreservingAut_equiv`
- `IrregularNodalCurve`, `IrregularNodalCurve.autSubgroup`,
  `IrregularNodalCurve.autSubgroup_equiv`, `IrregularNodalCurve.IsStable`,
  `IrregularNodalCurve.isStable_of_components_rigid`
- `fEx48`, `pglEx48`, `fEx48_one_and_infty_tendsto_infty`, `example48_no_fix_zero_one_tangent`
- `fA0`, `fQ0`, `fQ1`, `fQInf`, `fB01`, `fBInf0`, `gBInf0`, `fAInf`, `gAInf`, their `PGL₂(ℂ)`
  lifts, point/derivative limits, and stable nodal curves `curveOverA0`, `curveOverQ0`,
  `curveOverQ1`, `curveOverQInf`, `curveOverB01`, `curveOverBInf0`, `curveOverBInfInf`,
  `curveOverAInf`

## Formalization notes

- `main.tex` line 1000 (`Q⁰`): the paper writes `\lim_{q \to 0} Df_{Q^0}(1) \cdot t = 1` for
  `f_{Q^0}(x) = x / (x - q)`. In fact `f'_{Q^0}(1) \cdot t = -q t / (1 - q)^2 \to 0` as
  `q \to 0` (proved in `fQ0_deriv_limit_zero` and `fQ0_deriv_limit_ne_one`).
- `main.tex` line 972 (Example 4.8): no Möbius transformation simultaneously fixes `0`, fixes
  `1` with tangent `t` (`Df(1) = 1`), and sends `q \mapsto \infty`
  (`example48_no_fix_zero_one_tangent`). The unique map with `f(0) = 0`, `f(q) = \infty`, and
  `f'(1) = 1` is `fEx48` (sending both `1` and `\infty` to `\infty` as `q \to 0`), whereas `fQ0`
  fixes `0`, sends `q \mapsto \infty`, `\infty \mapsto 1`, and collapses `fQ0(1)` and
  `fQ0(\infty)` together into `1` with `DfQ0(1) \cdot t \to 0`.
-/

public section

open Complex Filter Function Matrix MulAction Set Topology
open scoped ContDiff Manifold MatrixGroups

namespace Papers.arxiv_2511_04561

/-! ### Stable Rational Irregular Curves -/

/-- Automorphism group `Aut(ℙ¹, D, J) ≤ PGL₂(ℂ)` of a rational irregular curve: Möbius
transformations fixing every jet in `J` pointwise (Section 4.2, lines 951–953). -/
noncomputable def IrregularCurve.autSubgroup (c : IrregularCurve) : Subgroup PGL(2, ℂ) where
  carrier := {φ : PGL(2, ℂ) | ∀ (p : OnePoint ℂ) (hp : p ∈ c.divisor.support),
    φ • c.jets p hp = c.jets p hp}
  one_mem' := fun p hp ↦ one_smul PGL(2, ℂ) (c.jets p hp)
  mul_mem' {φ ψ} hφ hψ p hp := by rw [mul_smul, hψ p hp, hφ p hp]
  inv_mem' {φ} hφ p hp := by rw [inv_smul_eq_iff, hφ p hp]

@[simp]
theorem IrregularCurve.mem_autSubgroup_iff {c : IrregularCurve} {φ : PGL(2, ℂ)} :
    φ ∈ c.autSubgroup ↔
      ∀ (p : OnePoint ℂ) (hp : p ∈ c.divisor.support), φ • c.jets p hp = c.jets p hp :=
  Iff.rfl

/-- An automorphism fixing every jet in `J` pointwise fixes every marked point in `D.support`. -/
theorem IrregularCurve.smul_point_eq_self_of_mem_autSubgroup {c : IrregularCurve}
    {φ : PGL(2, ℂ)} (hφ : φ ∈ c.autSubgroup) {p : OnePoint ℂ} (hp : p ∈ c.divisor.support) :
    φ • p = p := by
  have hbase : (c.jets p hp).basePoint = p := (isValidJetAssignment_def _ _).mp c.valid p hp
  have h := congrArg RJetOnP1.basePoint (hφ p hp)
  rwa [basePoint_smul_rJet, hbase] at h

/-- Every element of `c.autSubgroup` fixes the divisor `c.divisor` and the irregular curve `c`. -/
theorem IrregularCurve.smul_eq_self_of_mem_autSubgroup {c : IrregularCurve}
    {φ : PGL(2, ℂ)} (hφ : φ ∈ c.autSubgroup) : φ • c = c := by
  have hinv_fix : ∀ x ∈ c.divisor.support, φ⁻¹ • x = x := fun x hx ↦
    inv_smul_eq_iff.mpr (c.smul_point_eq_self_of_mem_autSubgroup hφ hx).symm
  have hdiv : divisorPushforward φ c.divisor = c.divisor := by
    ext x; rw [divisorPushforward_apply]
    by_cases hx : x ∈ c.divisor.support
    · rw [hinv_fix x hx]
    · have hx' : φ⁻¹ • x ∉ c.divisor.support := fun hmem ↦ by
        have hfix := c.smul_point_eq_self_of_mem_autSubgroup hφ hmem
        rw [smul_inv_smul] at hfix; exact hx (hfix ▸ hmem)
      rw [Finsupp.notMem_support_iff.mp hx, Finsupp.notMem_support_iff.mp hx']
  apply IrregularCurve.ext hdiv
  intro p hp₁ hp₂
  have hL : (φ • c).jets p hp₁ ≍
      φ • c.jets (φ⁻¹ • p) ((mem_support_divisorPushforward φ c.divisor p).mp hp₁) :=
    cast_heq (congrArg (fun n ↦ RJetOnP1 (n - 1)) (divisorPushforward_apply φ c.divisor p).symm) _
  refine hL.trans ?_
  have hEq : ∀ {x y : OnePoint ℂ} (hxy : x = y)
      (hx : x ∈ c.divisor.support) (hy : y ∈ c.divisor.support),
      HEq (φ • c.jets x hx) (φ • c.jets y hy) := by rintro x _ rfl _ _; rfl
  exact (hEq (hinv_fix p hp₂) _ hp₂).trans (heq_of_eq (hφ p hp₂))

/-- **Definition (Stable irregular curve, Section 4.2, lines 951–953).** A rational irregular
curve `(ℙ¹, D, J)` is stable if its automorphism group `Aut(ℙ¹, D, J)` is finite. -/
def IrregularCurve.IsStable (c : IrregularCurve) : Prop :=
  Finite c.autSubgroup

theorem IrregularCurve.isStable_def (c : IrregularCurve) :
    c.IsStable ↔ Finite c.autSubgroup := Iff.rfl

/-- Any element of `PGL₂(ℂ)` fixing three pairwise distinct points of `ℙ¹` is the identity. -/
theorem pgl_eq_one_of_fix_three {φ : PGL(2, ℂ)} {a b c : OnePoint ℂ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : φ • a = a) (hb : φ • b = b) (hc : φ • c = c) : φ = 1 := by
  have hmem : φ ∈ fixingSubgroup PGL(2, ℂ) ({a, b, c} : Set (OnePoint ℂ)) := by
    simp [mem_fixingSubgroup_iff, ha, hb, hc]
  rw [OnePoint.fixingSubgroup_pgl_eq_bot hab hac hbc] at hmem
  exact Subgroup.mem_bot.mp hmem

private theorem mdifferentiableAt_pgl_real (g : PGL(2, ℂ)) (x : OnePoint ℂ) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y : OnePoint ℂ ↦ g • y) x :=
  (contMDiff_const_smul (I := 𝓘(ℝ, ℂ)) (n := ∞) g).mdifferentiableAt (by simp)

private noncomputable def pglDeriv (g : PGL(2, ℂ)) (x : OnePoint ℂ) (u : ℂ) : ℂ :=
  mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y : OnePoint ℂ ↦ g • y) x u

private theorem pglDeriv_one (x : OnePoint ℂ) (u : ℂ) : pglDeriv 1 x u = u := by
  have hid : (fun y : OnePoint ℂ ↦ (1 : PGL(2, ℂ)) • y) = id := funext (one_smul _)
  unfold pglDeriv; rw [hid, mfderiv_id]; rfl

private theorem pglDeriv_zero (g : PGL(2, ℂ)) (x : OnePoint ℂ) : pglDeriv g x 0 = 0 :=
  map_zero (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y : OnePoint ℂ ↦ g • y) x)

private theorem pglDeriv_mul (g₁ g₂ : PGL(2, ℂ)) (x : OnePoint ℂ) (u : ℂ) :
    pglDeriv (g₁ * g₂) x u = pglDeriv g₁ (g₂ • x) (pglDeriv g₂ x u) := by
  have hcomp : (fun y : OnePoint ℂ ↦ (g₁ * g₂) • y) =
      (fun y : OnePoint ℂ ↦ g₁ • y) ∘ (fun y : OnePoint ℂ ↦ g₂ • y) :=
    funext fun y ↦ mul_smul g₁ g₂ y
  unfold pglDeriv
  rw [hcomp, mfderiv_comp x (mdifferentiableAt_pgl_real g₁ _) (mdifferentiableAt_pgl_real g₂ _)]
  rfl

/-- **Weight-`(2, 1)` rigidity of `PGL₂(ℂ)`.** A Möbius transformation fixing a nonzero
first-order jet `(p, v) ∈ T_p ℙ¹` (`v ≠ 0`) and one other distinct point `q ≠ p` is the
identity. -/
theorem pgl_eq_one_of_fix_rJetOne_and_point {φ : PGL(2, ℂ)} {p q : OnePoint ℂ} {v : ℂ}
    (hpq : p ≠ q) (hv : v ≠ 0)
    (hp : φ • rJetOneAt p v = rJetOneAt p v) (hq : φ • q = q) : φ = 1 := by
  classical
  have hp0 : φ • p = p := by
    have h := congrArg RJetOnP1.basePoint hp
    rwa [basePoint_smul_rJet, basePoint_rJetOneAt] at h
  have hderiv : pglDeriv φ p v = v := by
    have h2 := congrArg (fun r : RJetOnP1 1 ↦ ((rJetOneEquivTangentBundle r).2 : ℂ)) hp
    rw [rJetOne_smul_snd, basePoint_rJetOneAt, rJetOneEquivTangentBundle_rJetOneAt] at h2
    exact h2
  obtain ⟨r, hr⟩ := Infinite.exists_notMem_finset ({p, q} : Finset (OnePoint ℂ))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
  obtain ⟨h, hh0, -, hhinf⟩ :=
    (OnePoint.existsUnique_pgl_smul_zero_one_infty_eq (Ne.symm hr.1) hpq hr.2).exists
  set ψ : PGL(2, ℂ) := h⁻¹ * φ * h
  have hψ0 : ψ • ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    rw [mul_smul, mul_smul, hh0, hp0, ← hh0, inv_smul_smul]
  have hψinf : ψ • (OnePoint.infty : OnePoint ℂ) = OnePoint.infty := by
    rw [mul_smul, mul_smul, hhinf, hq, ← hhinf, inv_smul_smul]
  have hψmem : ψ ∈ fixingSubgroup PGL(2, ℂ)
      ({((0 : ℂ) : OnePoint ℂ), OnePoint.infty} : Set (OnePoint ℂ)) := by
    simp [mem_fixingSubgroup_iff, hψ0, hψinf]
  set a : ℂˣ := OnePoint.pglFixingZeroInftyEquiv ⟨ψ, hψmem⟩
  let A : GL (Fin 2) ℂ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![(a : ℂ), 0; 0, 1] (by simp [a.ne_zero])
  have hψ_eq : ψ = Matrix.ProjGenLinGroup.mk A := by
    refine eq_of_smul_eq_smul (α := OnePoint ℂ) fun x ↦ ?_
    induction x using OnePoint.rec with
    | infty =>
      rw [hψinf, OnePoint.pglMk_smul, OnePoint.smul_infty_eq_self_iff.mpr]
      simp [A, Matrix.GeneralLinearGroup.mkOfDetNeZero]
    | coe z =>
      have hcz : ψ • (z : OnePoint ℂ) = (((a : ℂ) * z : ℂ) : OnePoint ℂ) :=
        (OnePoint.coe_pglFixingZeroInftyEquiv_mul ⟨ψ, hψmem⟩ z).symm
      rw [hcz, OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite]
      simp [A, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  have hψ_deriv (u : ℂ) : pglDeriv ψ ((0 : ℂ) : OnePoint ℂ) u = (a : ℂ) * u := by
    have hfun : (fun x : OnePoint ℂ ↦ ψ • x) = (fun x : OnePoint ℂ ↦ A • x) :=
      funext fun x ↦ by rw [hψ_eq, OnePoint.pglMk_smul]
    have hEq : pglDeriv ψ ((0 : ℂ) : OnePoint ℂ) u =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun x : OnePoint ℂ ↦ A • x) ((0 : ℂ) : OnePoint ℂ) u : ℂ) :=
      congrArg (fun f : OnePoint ℂ → OnePoint ℂ ↦
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f ((0 : ℂ) : OnePoint ℂ) u : ℂ)) hfun
    rw [hEq, OnePoint.mfderiv_smul_coe_apply A (z := 0)
      (by simp [A, Matrix.GeneralLinearGroup.mkOfDetNeZero]) u]
    simp [A, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.det_fin_two]
  set w : ℂ := pglDeriv h⁻¹ p v
  have hh_inv_p : h⁻¹ • p = ((0 : ℂ) : OnePoint ℂ) := inv_smul_eq_iff.mpr hh0.symm
  have hhw : pglDeriv h ((0 : ℂ) : OnePoint ℂ) w = v := by
    calc pglDeriv h ((0 : ℂ) : OnePoint ℂ) w
        = pglDeriv h (h⁻¹ • p) (pglDeriv h⁻¹ p v) := by rw [hh_inv_p]
      _ = pglDeriv (h * h⁻¹) p v := (pglDeriv_mul h h⁻¹ p v).symm
      _ = v := by rw [mul_inv_cancel, pglDeriv_one]
  have hw0 : w ≠ 0 := fun h0 ↦ hv (by rw [← hhw, h0, pglDeriv_zero])
  have hchain : pglDeriv ψ ((0 : ℂ) : OnePoint ℂ) w = w := by
    calc pglDeriv ψ ((0 : ℂ) : OnePoint ℂ) w
        = pglDeriv h⁻¹ (φ • (h • ((0 : ℂ) : OnePoint ℂ)))
            (pglDeriv φ (h • ((0 : ℂ) : OnePoint ℂ)) (pglDeriv h ((0 : ℂ) : OnePoint ℂ) w)) := by
          simp only [ψ, pglDeriv_mul]
      _ = pglDeriv h⁻¹ p v := by rw [hh0, hp0, hhw, hderiv]
      _ = w := rfl
  have ha1 : a = 1 := Units.ext (mul_right_cancel₀ hw0 (by
    rw [Units.val_one, one_mul, ← hψ_deriv w, hchain]))
  have hψ1 : ψ = 1 := by
    have hEq : OnePoint.pglFixingZeroInftyEquiv ⟨ψ, hψmem⟩ =
        OnePoint.pglFixingZeroInftyEquiv 1 := by
      rw [map_one]; exact ha1
    exact congrArg Subtype.val (OnePoint.pglFixingZeroInftyEquiv.injective hEq)
  calc φ = h * ψ * h⁻¹ := by simp [ψ, mul_assoc]
    _ = 1 := by rw [hψ1, mul_one, mul_inv_cancel]

/-- Every signature-`(1, 2, 1, 1)` rational irregular curve has trivial `PGL₂(ℂ)` stabilizer. -/
theorem RationalIrregularCurve41.stabilizer_eq_bot (C : RationalIrregularCurve41) :
    MulAction.stabilizer PGL(2, ℂ) C = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun φ hφ ↦ ?_
  have hmem : φ • C = C := hφ
  exact pgl_eq_one_of_fix_three C.hab C.hac C.hbc
    (congrArg RationalIrregularCurve41.a hmem)
    (congrArg RationalIrregularCurve41.b hmem)
    (congrArg RationalIrregularCurve41.c hmem)

/-- Every signature-`(1, 2, 1, 1)` rational irregular curve has finite `PGL₂(ℂ)` stabilizer. -/
theorem RationalIrregularCurve41.finite_stabilizer (C : RationalIrregularCurve41) :
    Finite (MulAction.stabilizer PGL(2, ℂ) C) := by
  rw [C.stabilizer_eq_bot]; infer_instance

/-- Every `PGL₂(ℂ)`-translate of the canonical `(1, 2, 1, 1)` irregular curve has trivial
`IrregularCurve.autSubgroup`. -/
theorem smul_canonicalCurve41_autSubgroup_eq_bot (ψ : PGL(2, ℂ)) (t : ℂˣ)
    (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) :
    (ψ • canonicalCurve41 t q).toIrregularCurve.autSubgroup = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun φ hφ ↦ ?_
  have hdiv : (ψ • canonicalCurve41 t q).toIrregularCurve.divisor =
      Finsupp.single (ψ • ((0 : ℂ) : OnePoint ℂ)) 1 +
      Finsupp.single (ψ • ((1 : ℂ) : OnePoint ℂ)) 2 +
      Finsupp.single (ψ • (OnePoint.infty : OnePoint ℂ)) 1 +
      Finsupp.single (ψ • (q.1 : OnePoint ℂ)) 1 := by
    rw [RationalIrregularCurve41.toIrregularCurve_smul]
    change divisorPushforward ψ (canonicalCurve41 t q).toIrregularCurve.divisor = _
    rw [canonicalCurve41_divisor]
    simp only [divisorPushforward_add, divisorPushforward_single]
  have h0 : ψ • ((0 : ℂ) : OnePoint ℂ) ∈
      (ψ • canonicalCurve41 t q).toIrregularCurve.divisor.support := by
    rw [Finsupp.mem_support_iff, hdiv]; simp
  have h1 : ψ • ((1 : ℂ) : OnePoint ℂ) ∈
      (ψ • canonicalCurve41 t q).toIrregularCurve.divisor.support := by
    rw [Finsupp.mem_support_iff, hdiv]; simp
  have hinf : ψ • (OnePoint.infty : OnePoint ℂ) ∈
      (ψ • canonicalCurve41 t q).toIrregularCurve.divisor.support := by
    rw [Finsupp.mem_support_iff, hdiv]; simp
  exact pgl_eq_one_of_fix_three
    (fun h ↦ zero_ne_one (OnePoint.coe_injective (MulAction.injective ψ h)))
    (fun h ↦ OnePoint.coe_ne_infty 0 (MulAction.injective ψ h))
    (fun h ↦ OnePoint.coe_ne_infty 1 (MulAction.injective ψ h))
    ((ψ • canonicalCurve41 t q).toIrregularCurve.smul_point_eq_self_of_mem_autSubgroup hφ h0)
    ((ψ • canonicalCurve41 t q).toIrregularCurve.smul_point_eq_self_of_mem_autSubgroup hφ h1)
    ((ψ • canonicalCurve41 t q).toIrregularCurve.smul_point_eq_self_of_mem_autSubgroup hφ hinf)

/-- Every `PGL₂(ℂ)`-translate of `canonicalCurve41 t q` is a stable irregular curve. -/
theorem smul_canonicalCurve41_isStable (ψ : PGL(2, ℂ)) (t : ℂˣ)
    (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) :
    (ψ • canonicalCurve41 t q).toIrregularCurve.IsStable := by
  rw [IrregularCurve.isStable_def, smul_canonicalCurve41_autSubgroup_eq_bot]; infer_instance

/-- Every canonical `(1, 2, 1, 1)` rational irregular curve is stable. -/
theorem canonicalCurve41_isStable (t : ℂˣ) (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) :
    (canonicalCurve41 t q).toIrregularCurve.IsStable := by
  simpa using smul_canonicalCurve41_isStable 1 t q

/-! ### Rational Nodal Curves and Branch-Preserving Automorphism Decomposition -/

/-- Canonical group isomorphism `PGL₂(ℂ) ≃* Aut_hol(ℙ¹)` identifying Möbius transformations
with analytic self-diffeomorphisms (`C^ω` biholomorphisms) of `OnePoint ℂ`. -/
noncomputable def pglEquivBiholo :
    PGL(2, ℂ) ≃* (OnePoint ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) :=
  MulEquiv.ofBijective
    ({ toFun := fun g ↦ Diffeomorph.constSmul 𝓘(ℂ) ω g
       map_one' := Diffeomorph.constSmul_one
       map_mul' := fun g h ↦ Diffeomorph.ext fun x ↦ by
         simp [Diffeomorph.constSmul_apply, mul_smul] } :
      PGL(2, ℂ) →* (OnePoint ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ))
    ⟨fun g h hgh ↦ eq_of_smul_eq_smul (α := OnePoint ℂ) fun x ↦ by
        simpa [Diffeomorph.constSmul_apply] using
          congrArg (fun f : OnePoint ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ ↦ f x) hgh,
     fun f ↦ by
      obtain ⟨A, hA⟩ := f.exists_coe_eq_smul (by simp : (ω : WithTop ℕ∞) ≠ 0)
      refine ⟨Matrix.ProjGenLinGroup.mk A, Diffeomorph.ext fun x ↦ ?_⟩
      change Diffeomorph.constSmul 𝓘(ℂ) ω (Matrix.ProjGenLinGroup.mk A) x = f x
      rw [Diffeomorph.constSmul_apply, OnePoint.pglMk_smul, congrFun hA x]⟩

@[simp]
theorem pglEquivBiholo_apply (g : PGL(2, ℂ)) (x : OnePoint ℂ) :
    pglEquivBiholo g x = g • x :=
  Diffeomorph.constSmul_apply g x

@[simp]
theorem pglEquivBiholo_symm_smul (f : OnePoint ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) (x : OnePoint ℂ) :
    pglEquivBiholo.symm f • x = f x := by
  rw [← pglEquivBiholo_apply, MulEquiv.apply_symm_apply]

/-- **Definition (Rational nodal curve, Section 4.2, lines 954–956).** A nodal curve with smooth
rational components `X i = OnePoint ℂ`, directly given by `TauCeti.NodalGluing.FlagPairData`. -/
abbrev RationalNodalCurve (ι Flag : Type*) :=
  TauCeti.NodalGluing.FlagPairData ι Flag (fun _ : ι ↦ OnePoint ℂ)

/-- Node branch points lying on component `i` of a rational nodal curve `d`. -/
def nodePointsOn {ι Flag : Type*} (d : RationalNodalCurve ι Flag) (i : ι) : Set (OnePoint ℂ) :=
  {p : OnePoint ℂ | (⟨i, p⟩ : Σ _ : ι, OnePoint ℂ) ∈ TauCeti.NodalGluing.flagPointSet d}

@[simp]
theorem mem_nodePointsOn_iff {ι Flag : Type*} (d : RationalNodalCurve ι Flag) (i : ι)
    (p : OnePoint ℂ) :
    p ∈ nodePointsOn d i ↔
      (⟨i, p⟩ : Σ _ : ι, OnePoint ℂ) ∈ TauCeti.NodalGluing.flagPointSet d :=
  Iff.rfl

/-- Subgroup of biholomorphic automorphisms of a rational nodal curve fixing all node branches
(`branchPerm = 1`). -/
noncomputable def branchPreservingAut {ι Flag : Type*} (d : RationalNodalCurve ι Flag) :
    Subgroup (TauCeti.NodalGluing.Aut 𝓘(ℂ) ω d) :=
  (TauCeti.NodalGluing.Aut.branchPerm (I := 𝓘(ℂ)) (n := ω) (d := d)).ker

/-- Subgroup of biholomorphic automorphisms preserving every component (`vertexPerm = 1`) and
every node branch (`branchPerm = 1`). -/
noncomputable def componentPreservingAut {ι Flag : Type*} (d : RationalNodalCurve ι Flag) :
    Subgroup (TauCeti.NodalGluing.Aut 𝓘(ℂ) ω d) :=
  (TauCeti.NodalGluing.Aut.vertexPerm (I := 𝓘(ℂ)) (n := ω) (d := d)).ker ⊓ branchPreservingAut d

private theorem flagRel_apply_iff_of_fix_flagPointSet {ι Flag : Type*}
    (d : RationalNodalCurve ι Flag)
    (F : (Σ _ : ι, OnePoint ℂ) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ (Σ _ : ι, OnePoint ℂ))
    (hF : ∀ x ∈ TauCeti.NodalGluing.flagPointSet d, F x = x) (x y : Σ _ : ι, OnePoint ℂ) :
    TauCeti.NodalGluing.flagRel d (F x) (F y) ↔ TauCeti.NodalGluing.flagRel d x y := by
  have hfix : ∀ z, F z ∈ TauCeti.NodalGluing.flagPointSet d → F z = z :=
    fun z hz ↦ F.injective (hF _ hz)
  have hmem : ∀ {a b}, TauCeti.NodalGluing.flagRel d a b →
      a ∈ TauCeti.NodalGluing.flagPointSet d ∧ b ∈ TauCeti.NodalGluing.flagPointSet d := fun h ↦
    ⟨(TauCeti.NodalGluing.mem_flagPointSet_iff_exists_flagRel d _).mpr ⟨_, h⟩,
     (TauCeti.NodalGluing.mem_flagPointSet_iff_exists_flagRel d _).mpr
       ⟨_, TauCeti.NodalGluing.flagRel_symm d h⟩⟩
  exact ⟨fun h ↦ by rwa [hfix x (hmem h).1, hfix y (hmem h).2] at h,
    fun h ↦ by rwa [hF x (hmem h).1, hF y (hmem h).2]⟩

/-- General decomposition of component- and branch-preserving automorphisms of a rational nodal
curve into componentwise `PGL₂(ℂ)` automorphisms fixing each component's node branches. -/
noncomputable def componentPreservingAut_equiv {ι Flag : Type*} (d : RationalNodalCurve ι Flag) :
    componentPreservingAut d ≃*
      (∀ i : ι, fixingSubgroup PGL(2, ℂ) (nodePointsOn d i)) where
  toFun e i :=
    have hv : ∀ x : Σ _ : ι, OnePoint ℂ, (e.1 x).1 = x.1 := fun x ↦ by
      have h1 : e.1.vertexEquiv = 1 := by
        simpa only [TauCeti.NodalGluing.Aut.vertexPerm_apply] using MonoidHom.mem_ker.mp e.2.1
      rw [TauCeti.NodalGluing.Iso.fst_apply, h1, Equiv.Perm.one_apply]
    ⟨pglEquivBiholo.symm (e.1.toDiffeomorph.sigmaFiber hv i), by
      rw [mem_fixingSubgroup_iff]; intro p hp; rw [pglEquivBiholo_symm_smul]
      have hfix : e.1 ⟨i, p⟩ = ⟨i, p⟩ := by
        rw [mem_nodePointsOn_iff, TauCeti.NodalGluing.flagPointSet_eq_range] at hp
        obtain ⟨b, hb⟩ := hp
        have hbr : e.1.branchEquiv = 1 := by
          simpa only [TauCeti.NodalGluing.Aut.branchPerm_apply] using MonoidHom.mem_ker.mp e.2.2
        have := TauCeti.NodalGluing.Iso.flagPoint_branchEquiv e.1 b
        rw [hbr, Equiv.Perm.one_apply, hb] at this; exact this.symm
      exact sigma_mk_injective (i := i) ((Diffeomorph.mk_sigmaFiber_apply _ hv i p).trans hfix)⟩
  invFun φ :=
    let F : (Σ _ : ι, OnePoint ℂ) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ (Σ _ : ι, OnePoint ℂ) :=
      Diffeomorph.sigmaCongrRight fun i ↦ pglEquivBiholo (φ i : PGL(2, ℂ))
    have hfix : ∀ x ∈ TauCeti.NodalGluing.flagPointSet d, F x = x := by
      rintro ⟨i, p⟩ hp
      rw [Diffeomorph.sigmaCongrRight_apply, pglEquivBiholo_apply,
        (mem_fixingSubgroup_iff PGL(2, ℂ)).mp (φ i).2 p hp]
    let e : TauCeti.NodalGluing.Aut 𝓘(ℂ) ω d :=
      ⟨F, flagRel_apply_iff_of_fix_flagPointSet d F hfix⟩
    ⟨e, ⟨MonoidHom.mem_ker.mpr (Equiv.ext fun i ↦ by
        rw [TauCeti.NodalGluing.Aut.vertexPerm_apply,
          TauCeti.NodalGluing.Iso.vertexEquiv_apply_eq_iff]
        exact ⟨((0 : ℂ) : OnePoint ℂ), by
          simp [e, F, TauCeti.NodalGluing.Iso.coe_mk, Diffeomorph.sigmaCongrRight_apply]⟩),
      MonoidHom.mem_ker.mpr (Equiv.ext fun b ↦ by
        rw [TauCeti.NodalGluing.Aut.branchPerm_apply,
          TauCeti.NodalGluing.Iso.branchEquiv_apply_eq_iff, Equiv.Perm.one_apply]
        exact hfix _ (TauCeti.NodalGluing.flagPointSet_eq_range d ▸ Set.mem_range_self b))⟩⟩
  left_inv e := by
    apply Subtype.ext; apply TauCeti.NodalGluing.Iso.ext; rintro ⟨i, x⟩
    simp only [TauCeti.NodalGluing.Iso.coe_mk, Diffeomorph.sigmaCongrRight_apply,
      pglEquivBiholo_apply, pglEquivBiholo_symm_smul]
    exact Diffeomorph.mk_sigmaFiber_apply e.1.toDiffeomorph _ i x
  right_inv φ := by
    funext i; apply Subtype.ext; apply eq_of_smul_eq_smul (α := OnePoint ℂ); intro x
    rw [pglEquivBiholo_symm_smul]
    apply sigma_mk_injective (i := i)
    let F : (Σ _ : ι, OnePoint ℂ) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ (Σ _ : ι, OnePoint ℂ) :=
      Diffeomorph.sigmaCongrRight fun j ↦ pglEquivBiholo (φ j : PGL(2, ℂ))
    exact (Diffeomorph.mk_sigmaFiber_apply F _ i x).trans
      (by simp [F, Diffeomorph.sigmaCongrRight_apply, pglEquivBiholo_apply])
  map_mul' e₁ e₂ := by
    funext i; apply Subtype.ext; apply eq_of_smul_eq_smul (α := OnePoint ℂ); intro x
    change pglEquivBiholo.symm _ • x = (pglEquivBiholo.symm _ * pglEquivBiholo.symm _) • x
    rw [mul_smul, pglEquivBiholo_symm_smul, pglEquivBiholo_symm_smul, pglEquivBiholo_symm_smul]
    apply sigma_mk_injective (i := i)
    rw [Diffeomorph.mk_sigmaFiber_apply, Diffeomorph.mk_sigmaFiber_apply,
      Diffeomorph.mk_sigmaFiber_apply]
    simp only [TauCeti.NodalGluing.Iso.coe_toDiffeomorph, Subgroup.coe_mul,
      TauCeti.NodalGluing.Aut.mul_apply]

@[simp]
theorem componentPreservingAut_apply_mk {ι Flag : Type*} (d : RationalNodalCurve ι Flag)
    (e : componentPreservingAut d) (i : ι) (x : OnePoint ℂ) :
    (e : TauCeti.NodalGluing.Aut 𝓘(ℂ) ω d) ⟨i, x⟩ =
      ⟨i, (componentPreservingAut_equiv d e i : PGL(2, ℂ)) • x⟩ := by
  have hv : ∀ y : Σ _ : ι, OnePoint ℂ, (e.1 y).1 = y.1 := fun y ↦ by
    have h1 : e.1.vertexEquiv = 1 := by
      simpa only [TauCeti.NodalGluing.Aut.vertexPerm_apply] using MonoidHom.mem_ker.mp e.2.1
    rw [TauCeti.NodalGluing.Iso.fst_apply, h1, Equiv.Perm.one_apply]
  have hmk := Diffeomorph.mk_sigmaFiber_apply e.1.toDiffeomorph hv i x
  change e.1 ⟨i, x⟩ = ⟨i, pglEquivBiholo.symm (e.1.toDiffeomorph.sigmaFiber hv i) • x⟩
  rw [pglEquivBiholo_symm_smul]
  exact hmk.symm

/-- A 2-component rational nodal curve `C = C₁ ∪_p C₂` (`ι = Fin 2`, `Flag = Unit`) gluing
`p₀ ∈ C₀` to `p₁ ∈ C₁`. -/
def twoComponentNodalCurve (p₀ p₁ : OnePoint ℂ) : RationalNodalCurve (Fin 2) Unit where
  fst _ := 0
  snd _ := 1
  fstPt _ := p₀
  sndPt _ := p₁
  flagPointOf_injective' := by rintro ⟨⟨⟩, b₁⟩ ⟨⟨⟩, b₂⟩ h; cases b₁ <;> cases b₂ <;> simp_all

@[simp]
theorem nodePointsOn_twoComponent_zero (p₀ p₁ : OnePoint ℂ) :
    nodePointsOn (twoComponentNodalCurve p₀ p₁) 0 = {p₀} := by
  ext x; simp [nodePointsOn, twoComponentNodalCurve, TauCeti.NodalGluing.fstPoint_def,
    TauCeti.NodalGluing.sndPoint_def]

@[simp]
theorem nodePointsOn_twoComponent_one (p₀ p₁ : OnePoint ℂ) :
    nodePointsOn (twoComponentNodalCurve p₀ p₁) 1 = {p₁} := by
  ext x; simp [nodePointsOn, twoComponentNodalCurve, TauCeti.NodalGluing.fstPoint_def,
    TauCeti.NodalGluing.sndPoint_def]

/-- For a 2-component nodal curve `C = C₁ ∪_p C₂`, preserving the two branches of the node
automatically preserves both smooth components. -/
theorem twoComponent_branchPreserving_eq_componentPreserving (p₀ p₁ : OnePoint ℂ) :
    branchPreservingAut (twoComponentNodalCurve p₀ p₁) =
      componentPreservingAut (twoComponentNodalCurve p₀ p₁) := by
  refine le_antisymm (le_inf ?_ le_rfl) inf_le_right
  intro e he
  rw [branchPreservingAut, MonoidHom.mem_ker, TauCeti.NodalGluing.Aut.branchPerm_apply] at he
  rw [MonoidHom.mem_ker, TauCeti.NodalGluing.Aut.vertexPerm_apply]
  refine Equiv.ext fun i ↦ ?_
  fin_cases i
  · have h := TauCeti.NodalGluing.Iso.fst_flagPoint_branchEquiv e ((), false)
    rw [he, Equiv.Perm.one_apply] at h
    simpa [twoComponentNodalCurve, TauCeti.NodalGluing.fstPoint_def] using h.symm
  · have h := TauCeti.NodalGluing.Iso.fst_flagPoint_branchEquiv e ((), true)
    rw [he, Equiv.Perm.one_apply] at h
    simpa [twoComponentNodalCurve, TauCeti.NodalGluing.sndPoint_def] using h.symm

/-- **Fact (Branch-preserving automorphism decomposition, Section 4.2, lines 957–959).** For a
2-component rational nodal curve `C = C₁ ∪_p C₂`, the branch-preserving automorphism group is
canonically isomorphic to `Stab_{PGL₂(ℂ)}(p₀) × Stab_{PGL₂(ℂ)}(p₁)`. -/
noncomputable def twoComponent_branchPreservingAut_equiv (p₀ p₁ : OnePoint ℂ) :
    branchPreservingAut (twoComponentNodalCurve p₀ p₁) ≃*
      MulAction.stabilizer PGL(2, ℂ) p₀ × MulAction.stabilizer PGL(2, ℂ) p₁ :=
  (MulEquiv.subgroupCongr (twoComponent_branchPreserving_eq_componentPreserving p₀ p₁)).trans <|
    (componentPreservingAut_equiv (twoComponentNodalCurve p₀ p₁)).trans
      { toFun := fun φ ↦
          (⟨(φ 0 : PGL(2, ℂ)), (mem_fixingSubgroup_iff PGL(2, ℂ)).mp (φ 0).2 p₀ (by simp)⟩,
           ⟨(φ 1 : PGL(2, ℂ)), (mem_fixingSubgroup_iff PGL(2, ℂ)).mp (φ 1).2 p₁ (by simp)⟩)
        invFun := fun pq i ↦
          match i with
          | ⟨0, _⟩ => ⟨pq.1.1, by
              change pq.1.1 ∈ fixingSubgroup PGL(2, ℂ)
                (nodePointsOn (twoComponentNodalCurve p₀ p₁) 0)
              rw [nodePointsOn_twoComponent_zero, mem_fixingSubgroup_iff]
              rintro _ rfl; exact pq.1.2⟩
          | ⟨1, _⟩ => ⟨pq.2.1, by
              change pq.2.1 ∈ fixingSubgroup PGL(2, ℂ)
                (nodePointsOn (twoComponentNodalCurve p₀ p₁) 1)
              rw [nodePointsOn_twoComponent_one, mem_fixingSubgroup_iff]
              rintro _ rfl; exact pq.2.2⟩
        left_inv := fun φ ↦ by funext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }

/-- Decoupled action on the first component `C₁` of `C = C₁ ∪_p C₂` (Section 4.2, line 958). -/
theorem twoComponent_branchPreservingAut_apply_zero (p₀ p₁ : OnePoint ℂ)
    (e : branchPreservingAut (twoComponentNodalCurve p₀ p₁)) (x : OnePoint ℂ) :
    (e : TauCeti.NodalGluing.Aut 𝓘(ℂ) ω (twoComponentNodalCurve p₀ p₁)) ⟨0, x⟩ =
      ⟨0, (twoComponent_branchPreservingAut_equiv p₀ p₁ e).1.1 • x⟩ :=
  componentPreservingAut_apply_mk (twoComponentNodalCurve p₀ p₁)
    (MulEquiv.subgroupCongr (twoComponent_branchPreserving_eq_componentPreserving p₀ p₁) e) 0 x

/-- Decoupled action on the second component `C₂` of `C = C₁ ∪_p C₂` (Section 4.2, line 958). -/
theorem twoComponent_branchPreservingAut_apply_one (p₀ p₁ : OnePoint ℂ)
    (e : branchPreservingAut (twoComponentNodalCurve p₀ p₁)) (x : OnePoint ℂ) :
    (e : TauCeti.NodalGluing.Aut 𝓘(ℂ) ω (twoComponentNodalCurve p₀ p₁)) ⟨1, x⟩ =
      ⟨1, (twoComponent_branchPreservingAut_equiv p₀ p₁ e).2.1 • x⟩ :=
  componentPreservingAut_apply_mk (twoComponentNodalCurve p₀ p₁)
    (MulEquiv.subgroupCongr (twoComponent_branchPreserving_eq_componentPreserving p₀ p₁) e) 1 x

/-! ### Irregular Nodal Curves and Stability Criteria -/

/-- **Definition (Irregular nodal curve, Section 4.2, lines 963–965).** A rational nodal curve
`gluing` together with a smooth rational irregular curve `(ℙ¹, D_i, J_i)` on each component
`i : ι`. A component divisor `D_i` may carry a higher-order jet at a node (as on `Q¹`, `B_∞⁰`,
`B_∞^∞`, and `Ā_∞`). -/
structure IrregularNodalCurve (ι Flag : Type*) where
  /-- Underlying rational nodal curve gluing data on `TauCeti.NodalGluing.FlagPairData`. -/
  gluing : RationalNodalCurve ι Flag
  /-- Smooth rational irregular curve `(ℙ¹, D_i, J_i)` on each component `i : ι`. -/
  components : ι → IrregularCurve

/-- **Automorphism group `Aut(C, D, J)` of an irregular nodal curve** (Section 4.2, lines 966–968):
component- and branch-preserving biholomorphisms whose component Möbius transformations fix every
jet in each `J_i` and every node branch pointwise. -/
noncomputable def IrregularNodalCurve.autSubgroup {ι Flag : Type*}
    (C : IrregularNodalCurve ι Flag) : Subgroup (TauCeti.NodalGluing.Aut 𝓘(ℂ) ω C.gluing) where
  carrier := {e | ∃ he : e ∈ componentPreservingAut C.gluing,
    ∀ i : ι, (componentPreservingAut_equiv C.gluing ⟨e, he⟩ i : PGL(2, ℂ)) ∈
      (C.components i).autSubgroup}
  one_mem' := ⟨Subgroup.one_mem _, fun i ↦ by
    change (componentPreservingAut_equiv C.gluing 1 i : PGL(2, ℂ)) ∈ (C.components i).autSubgroup
    rw [map_one]; exact Subgroup.one_mem _⟩
  mul_mem' := by
    rintro e₁ e₂ ⟨he₁, h₁⟩ ⟨he₂, h₂⟩
    refine ⟨Subgroup.mul_mem _ he₁ he₂, fun i ↦ ?_⟩
    change (componentPreservingAut_equiv C.gluing (⟨e₁, he₁⟩ * ⟨e₂, he₂⟩) i : PGL(2, ℂ)) ∈ _
    rw [map_mul]; exact Subgroup.mul_mem _ (h₁ i) (h₂ i)
  inv_mem' := by
    rintro e ⟨he, h⟩
    refine ⟨Subgroup.inv_mem _ he, fun i ↦ ?_⟩
    change (componentPreservingAut_equiv C.gluing (⟨e, he⟩⁻¹) i : PGL(2, ℂ)) ∈ _
    rw [map_inv]; exact Subgroup.inv_mem _ (h i)

/-- Componentwise product decomposition of `Aut(C, D, J)` for any irregular nodal curve. -/
noncomputable def IrregularNodalCurve.autSubgroup_equiv {ι Flag : Type*}
    (C : IrregularNodalCurve ι Flag) :
    C.autSubgroup ≃*
      (∀ i : ι, ↥((C.components i).autSubgroup ⊓
        fixingSubgroup PGL(2, ℂ) (nodePointsOn C.gluing i))) where
  toFun e i :=
    ⟨(componentPreservingAut_equiv C.gluing ⟨e.1, e.2.1⟩ i : PGL(2, ℂ)),
      ⟨e.2.2 i, (componentPreservingAut_equiv C.gluing ⟨e.1, e.2.1⟩ i).2⟩⟩
  invFun φ :=
    let g := (componentPreservingAut_equiv C.gluing).symm fun i ↦ ⟨(φ i).1, (φ i).2.2⟩
    ⟨g.1, ⟨g.2, fun i ↦ by
      have hg : componentPreservingAut_equiv C.gluing g = fun j ↦ ⟨(φ j).1, (φ j).2.2⟩ :=
        MulEquiv.apply_symm_apply _ _
      rw [hg]; exact (φ i).2.1⟩⟩
  left_inv e := by
    apply Subtype.ext
    have hfun : (fun i ↦ (⟨(componentPreservingAut_equiv C.gluing ⟨e.1, e.2.1⟩ i : PGL(2, ℂ)),
        (componentPreservingAut_equiv C.gluing ⟨e.1, e.2.1⟩ i).2⟩ :
        fixingSubgroup PGL(2, ℂ) (nodePointsOn C.gluing i))) =
        componentPreservingAut_equiv C.gluing ⟨e.1, e.2.1⟩ :=
      funext fun _ ↦ Subtype.ext rfl
    change ((componentPreservingAut_equiv C.gluing).symm _).1 = e.1
    rw [hfun, MulEquiv.symm_apply_apply]
  right_inv φ := by
    funext i; apply Subtype.ext
    have hg : componentPreservingAut_equiv C.gluing
        ((componentPreservingAut_equiv C.gluing).symm fun j ↦ ⟨(φ j).1, (φ j).2.2⟩) =
        fun j ↦ ⟨(φ j).1, (φ j).2.2⟩ := MulEquiv.apply_symm_apply _ _
    exact congrArg (fun f : ∀ j, fixingSubgroup PGL(2, ℂ) (nodePointsOn C.gluing j) ↦
      (f i : PGL(2, ℂ))) hg
  map_mul' e₁ e₂ := by
    funext i; apply Subtype.ext
    exact congrArg (fun f : ∀ j, fixingSubgroup PGL(2, ℂ) (nodePointsOn C.gluing j) ↦
      (f i : PGL(2, ℂ))) (map_mul (componentPreservingAut_equiv C.gluing) ⟨e₁.1, e₁.2.1⟩
        ⟨e₂.1, e₂.2.1⟩)

/-- **Definition (Stable irregular nodal curve, Section 4.2, lines 966–968).** An irregular nodal
curve `(C, D, J)` is stable if `Aut(C, D, J)` is finite. -/
def IrregularNodalCurve.IsStable {ι Flag : Type*} (C : IrregularNodalCurve ι Flag) : Prop :=
  Finite C.autSubgroup

theorem IrregularNodalCurve.isStable_def {ι Flag : Type*} (C : IrregularNodalCurve ι Flag) :
    C.IsStable ↔ Finite C.autSubgroup := Iff.rfl

/-- Sufficient rigidity condition on a smooth rational component `(ℙ¹, D, J)` with node set
`nodes`: either `≥ 3` pairwise distinct special points (marked or nodal), or a nonzero `1`-jet
`(p, v)` (`v ≠ 0`, weight `2`) together with one other distinct special point `q ≠ p`. -/
def IrregularCurve.HasRigidSpecialPoints (c : IrregularCurve) (nodes : Set (OnePoint ℂ)) : Prop :=
  (∃ a b c' : OnePoint ℂ, a ≠ b ∧ a ≠ c' ∧ b ≠ c' ∧
    a ∈ (c.divisor.support : Set (OnePoint ℂ)) ∪ nodes ∧
    b ∈ (c.divisor.support : Set (OnePoint ℂ)) ∪ nodes ∧
    c' ∈ (c.divisor.support : Set (OnePoint ℂ)) ∪ nodes) ∨
  (∃ (p q : OnePoint ℂ) (v : ℂ) (hp : p ∈ c.divisor.support),
    p ≠ q ∧ v ≠ 0 ∧ c.divisor p = 2 ∧ HEq (c.jets p hp) (rJetOneAt p v) ∧
    q ∈ (c.divisor.support : Set (OnePoint ℂ)) ∪ nodes)

/-- On any component satisfying `HasRigidSpecialPoints`, the stabilizer fixing all jets and node
branches is trivial. -/
theorem IrregularCurve.autSubgroup_inf_fixing_eq_bot_of_hasRigidSpecialPoints
    {c : IrregularCurve} {nodes : Set (OnePoint ℂ)}
    (h : c.HasRigidSpecialPoints nodes) :
    c.autSubgroup ⊓ fixingSubgroup PGL(2, ℂ) nodes = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun φ ⟨hφc, hφn⟩ ↦ ?_
  have hfix : ∀ x ∈ (c.divisor.support : Set (OnePoint ℂ)) ∪ nodes, φ • x = x := by
    rintro x (hx | hx)
    · exact c.smul_point_eq_self_of_mem_autSubgroup hφc hx
    · exact (mem_fixingSubgroup_iff PGL(2, ℂ)).mp hφn x hx
  rcases h with ⟨a, b, c', hab, hac, hbc, ha, hb, hc'⟩ | ⟨p, q, v, hp, hpq, hv, hdiv2, hjet, hq⟩
  · exact pgl_eq_one_of_fix_three hab hac hbc (hfix a ha) (hfix b hb) (hfix c' hc')
  · have hj_fix : φ • rJetOneAt p v = rJetOneAt p v := by
      have hcast : ∀ {n : ℕ} (hn : n = 1) (r : RJetOnP1 n) (r' : RJetOnP1 1),
          HEq r r' → φ • r = r → φ • r' = r' := by
        rintro _ rfl r r' hrr' hfixr; cases eq_of_heq hrr'; exact hfixr
      exact hcast (by omega : c.divisor p - 1 = 1) (c.jets p hp) (rJetOneAt p v) hjet (hφc p hp)
    exact pgl_eq_one_of_fix_rJetOne_and_point hpq hv hj_fix (hfix q hq)

/-- If every smooth component of an irregular nodal curve has rigid special points (total weight
`≥ 3`), then `Aut(C, D, J)` is trivial. -/
theorem IrregularNodalCurve.autSubgroup_eq_bot_of_components_rigid {ι Flag : Type*}
    (C : IrregularNodalCurve ι Flag)
    (h : ∀ i : ι, (C.components i).HasRigidSpecialPoints (nodePointsOn C.gluing i)) :
    C.autSubgroup = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun e he ↦ ?_
  have h1 : (⟨e, he⟩ : C.autSubgroup) = 1 := C.autSubgroup_equiv.injective <| by
    rw [map_one]; funext i; apply Subtype.ext
    set g : PGL(2, ℂ) := (C.autSubgroup_equiv ⟨e, he⟩ i).1
    have hmem : g ∈ (C.components i).autSubgroup ⊓
        fixingSubgroup PGL(2, ℂ) (nodePointsOn C.gluing i) := (C.autSubgroup_equiv ⟨e, he⟩ i).2
    rw [IrregularCurve.autSubgroup_inf_fixing_eq_bot_of_hasRigidSpecialPoints (h i)] at hmem
    exact Subgroup.mem_bot.mp hmem
  exact congrArg Subtype.val h1

/-- Sufficient stability criterion: an irregular nodal curve whose every component has rigid
special points (total weight `≥ 3`) is stable. -/
theorem IrregularNodalCurve.isStable_of_components_rigid {ι Flag : Type*}
    (C : IrregularNodalCurve ι Flag)
    (h : ∀ i : ι, (C.components i).HasRigidSpecialPoints (nodePointsOn C.gluing i)) :
    C.IsStable := by
  rw [IrregularNodalCurve.isStable_def, C.autSubgroup_eq_bot_of_components_rigid h]
  infer_instance

private def pairComponents (c₀ c₁ : IrregularCurve) : Fin 2 → IrregularCurve
  | 0 => c₀
  | 1 => c₁

private theorem twoComponent_isStable (C : IrregularNodalCurve (Fin 2) Unit)
    (h0 : (C.components 0).HasRigidSpecialPoints (nodePointsOn C.gluing 0))
    (h1 : (C.components 1).HasRigidSpecialPoints (nodePointsOn C.gluing 1)) :
    C.IsStable :=
  C.isStable_of_components_rigid fun i ↦ by fin_cases i; exacts [h0, h1]

/-! ### Reusable Component Constructors for Boundary Curves -/

private noncomputable def listDivisor : List (OnePoint ℂ) → (OnePoint ℂ →₀ ℕ)
  | [] => 0
  | p :: ps => Finsupp.single p 1 + listDivisor ps

private theorem listDivisor_apply_of_notMem {L : List (OnePoint ℂ)} {x : OnePoint ℂ}
    (hx : x ∉ L) : listDivisor L x = 0 := by
  induction L with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.mem_cons, not_or] at hx
    rw [listDivisor, Finsupp.add_apply, Finsupp.single_eq_of_ne hx.1, zero_add, ih hx.2]

private theorem listDivisor_apply_of_mem {L : List (OnePoint ℂ)} (hnd : L.Nodup)
    {x : OnePoint ℂ} (hx : x ∈ L) : listDivisor L x = 1 := by
  induction L with
  | nil => cases hx
  | cons p ps ih =>
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hx with rfl | hps
    · rw [listDivisor, Finsupp.add_apply, Finsupp.single_eq_same,
        listDivisor_apply_of_notMem hnd.1, add_zero]
    · have hne : x ≠ p := fun h ↦ hnd.1 (h ▸ hps)
      rw [listDivisor, Finsupp.add_apply, Finsupp.single_eq_of_ne hne, zero_add, ih hnd.2 hps]

private theorem mem_of_mem_support_listDivisor {L : List (OnePoint ℂ)} {x : OnePoint ℂ}
    (hx : x ∈ (listDivisor L).support) : x ∈ L := by
  by_contra hnot
  exact (Finsupp.mem_support_iff.mp hx) (listDivisor_apply_of_notMem hnot)

private noncomputable def castRJet {n m : ℕ} (h : n = m) (q : RJetOnP1 n) : RJetOnP1 m :=
  cast (congrArg RJetOnP1 h) q

private theorem basePoint_castRJet {n m : ℕ} {h : n = m} (q : RJetOnP1 n) :
    (castRJet h q).basePoint = q.basePoint := by
  subst h; rfl

private theorem castRJet_heq {n m : ℕ} {h : n = m} (q : RJetOnP1 n) :
    HEq (castRJet h q) q := by
  subst h; rfl

/-- Smooth rational irregular curve with simple markings (`D = ∑_{p ∈ L} [p]`) and `0`-jets. -/
noncomputable def simpleIrregularCurve (L : List (OnePoint ℂ)) (hnd : L.Nodup) :
    IrregularCurve where
  divisor := listDivisor L
  jets x hx :=
    castRJet (by
      rw [listDivisor_apply_of_mem hnd (mem_of_mem_support_listDivisor hx)] :
        0 = listDivisor L x - 1) (rJetZeroAt x)
  valid := by
    rw [isValidJetAssignment_def]; intro x hx
    rw [basePoint_castRJet, basePoint_rJetZeroAt]

theorem mem_support_simpleIrregularCurve {L : List (OnePoint ℂ)} {hnd : L.Nodup}
    {x : OnePoint ℂ} (hx : x ∈ L) :
    x ∈ (simpleIrregularCurve L hnd).divisor.support := by
  rw [Finsupp.mem_support_iff]; change listDivisor L x ≠ 0
  rw [listDivisor_apply_of_mem hnd hx]; exact one_ne_zero

theorem simpleIrregularCurve_hasRigidSpecialPoints {L : List (OnePoint ℂ)} {hnd : L.Nodup}
    {nodes : Set (OnePoint ℂ)} {a b c : OnePoint ℂ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ L ∨ a ∈ nodes) (hb : b ∈ L ∨ b ∈ nodes) (hc : c ∈ L ∨ c ∈ nodes) :
    (simpleIrregularCurve L hnd).HasRigidSpecialPoints nodes :=
  Or.inl ⟨a, b, c, hab, hac, hbc,
    ha.imp mem_support_simpleIrregularCurve id,
    hb.imp mem_support_simpleIrregularCurve id,
    hc.imp mem_support_simpleIrregularCurve id⟩

/-- Smooth rational irregular curve with a single double point `b` carrying nonzero tangent `v`,
plus simple marked points `L` disjoint from `b`: `D = 2[b] + ∑_{p ∈ L} [p]`. -/
noncomputable def oneDoubleIrregularCurve (b : OnePoint ℂ) (v : ℂˣ)
    (L : List (OnePoint ℂ)) (hb : b ∉ L) (hnd : L.Nodup) : IrregularCurve where
  divisor := Finsupp.single b (2 : ℕ) + listDivisor L
  jets x hx :=
    @dite _ (x = b) (Classical.propDecidable _)
      (fun hxb ↦
        castRJet (by
          subst hxb
          rw [Finsupp.add_apply, Finsupp.single_eq_same, listDivisor_apply_of_notMem hb]; rfl :
            1 = (Finsupp.single b (2 : ℕ) + listDivisor L) x - 1) (rJetOneAt b (v : ℂ)))
      (fun hxb ↦
        castRJet (by
          have hxL : x ∈ L := by
            by_contra hnot
            have h0 : (Finsupp.single b (2 : ℕ) + listDivisor L) x = 0 := by
              rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hxb,
                listDivisor_apply_of_notMem hnot, add_zero]
            exact (Finsupp.mem_support_iff.mp hx) h0
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hxb, zero_add,
            listDivisor_apply_of_mem hnd hxL] :
            0 = (Finsupp.single b (2 : ℕ) + listDivisor L) x - 1) (rJetZeroAt x))
  valid := by
    classical
    rw [isValidJetAssignment_def]; intro x hx
    by_cases hxb : x = b
    · subst hxb; simp only [↓reduceDIte]; rw [basePoint_castRJet, basePoint_rJetOneAt]
    · simp only [hxb, ↓reduceDIte]; rw [basePoint_castRJet, basePoint_rJetZeroAt]

theorem oneDoubleIrregularCurve_divisor_b {b : OnePoint ℂ} {v : ℂˣ}
    {L : List (OnePoint ℂ)} {hb : b ∉ L} {hnd : L.Nodup} :
    (oneDoubleIrregularCurve b v L hb hnd).divisor b = 2 := by
  change (Finsupp.single b (2 : ℕ) + listDivisor L) b = 2
  rw [Finsupp.add_apply, Finsupp.single_eq_same, listDivisor_apply_of_notMem hb, add_zero]

theorem oneDoubleIrregularCurve_mem_support_b {b : OnePoint ℂ} {v : ℂˣ}
    {L : List (OnePoint ℂ)} {hb : b ∉ L} {hnd : L.Nodup} :
    b ∈ (oneDoubleIrregularCurve b v L hb hnd).divisor.support := by
  rw [Finsupp.mem_support_iff, oneDoubleIrregularCurve_divisor_b]; exact two_ne_zero

theorem oneDoubleIrregularCurve_mem_support_of_mem {b : OnePoint ℂ} {v : ℂˣ}
    {L : List (OnePoint ℂ)} {hb : b ∉ L} {hnd : L.Nodup} {x : OnePoint ℂ} (hx : x ∈ L) :
    x ∈ (oneDoubleIrregularCurve b v L hb hnd).divisor.support := by
  rw [Finsupp.mem_support_iff]; change (Finsupp.single b (2 : ℕ) + listDivisor L) x ≠ 0
  have hxb : x ≠ b := fun h ↦ hb (h ▸ hx)
  rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hxb, zero_add, listDivisor_apply_of_mem hnd hx]
  exact one_ne_zero

theorem oneDoubleIrregularCurve_hasRigidSpecialPoints {b q : OnePoint ℂ} {v : ℂˣ}
    {L : List (OnePoint ℂ)} {hb : b ∉ L} {hnd : L.Nodup} {nodes : Set (OnePoint ℂ)}
    (hbq : b ≠ q) (hq : q ∈ ((oneDoubleIrregularCurve b v L hb hnd).divisor.support :
      Set (OnePoint ℂ)) ∪ nodes) :
    (oneDoubleIrregularCurve b v L hb hnd).HasRigidSpecialPoints nodes := by
  refine Or.inr ⟨b, q, (v : ℂ), oneDoubleIrregularCurve_mem_support_b, hbq, v.ne_zero,
    oneDoubleIrregularCurve_divisor_b, ?_, hq⟩
  simp only [oneDoubleIrregularCurve, ↓reduceDIte]; exact castRJet_heq _

theorem oneDoubleIrregularCurve_hasRigidSpecialPoints_of_mem {b q : OnePoint ℂ} {v : ℂˣ}
    {L : List (OnePoint ℂ)} {hb : b ∉ L} {hnd : L.Nodup} {nodes : Set (OnePoint ℂ)}
    (hqL : q ∈ L) :
    (oneDoubleIrregularCurve b v L hb hnd).HasRigidSpecialPoints nodes :=
  oneDoubleIrregularCurve_hasRigidSpecialPoints (fun h ↦ hb (h ▸ hqL))
    (Or.inl (oneDoubleIrregularCurve_mem_support_of_mem hqL))

theorem oneDoubleIrregularCurve_hasRigidSpecialPoints_of_node {b q : OnePoint ℂ} {v : ℂˣ}
    {L : List (OnePoint ℂ)} {hb : b ∉ L} {hnd : L.Nodup} {nodes : Set (OnePoint ℂ)}
    (hbq : b ≠ q) (hqn : q ∈ nodes) :
    (oneDoubleIrregularCurve b v L hb hnd).HasRigidSpecialPoints nodes :=
  oneDoubleIrregularCurve_hasRigidSpecialPoints hbq (Or.inr hqn)

/-! ### Möbius Transformation and Limit Helpers -/

/-- Element of `PGL₂(ℂ)` represented by `!![a, b; c, d]` when `a * d - b * c ≠ 0`. -/
noncomputable def mobiusPGL {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) : PGL(2, ℂ) :=
  Matrix.ProjGenLinGroup.mk
    (Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, b; c, d]
      (by simpa [Matrix.det_fin_two] using hdet))

theorem mobiusPGL_smul_coe {a b c d x : ℂ} (hdet : a * d - b * c ≠ 0) (hx : c * x + d ≠ 0) :
    mobiusPGL hdet • (x : OnePoint ℂ) = (((a * x + b) / (c * x + d) : ℂ) : OnePoint ℂ) := by
  rw [mobiusPGL, OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite]
  simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, hx]

theorem mobiusPGL_smul_pole {a b c d x : ℂ} (hdet : a * d - b * c ≠ 0) (hx : c * x + d = 0) :
    mobiusPGL hdet • (x : OnePoint ℂ) = OnePoint.infty := by
  rw [mobiusPGL, OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite]
  simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, hx]

theorem mobiusPGL_smul_infty_of_ne {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) (hc : c ≠ 0) :
    mobiusPGL hdet • (OnePoint.infty : OnePoint ℂ) = ((a / c : ℂ) : OnePoint ℂ) := by
  rw [mobiusPGL, OnePoint.pglMk_smul, OnePoint.smul_infty_eq_ite]
  simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, hc]

theorem mobiusPGL_smul_infty_of_eq {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) (hc : c = 0) :
    mobiusPGL hdet • (OnePoint.infty : OnePoint ℂ) = OnePoint.infty := by
  rw [mobiusPGL, OnePoint.pglMk_smul, OnePoint.smul_infty_eq_self_iff]
  simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, hc]

private theorem deriv_mobius_one {f : ℂ → ℂ} (a b c d : ℂ) (hden : c + d ≠ 0)
    (hf : ∀ z, f z = (a * z + b) / (c * z + d)) :
    deriv f 1 = (a * d - b * c) / (c + d) ^ 2 := by
  have hden' : c * 1 + d ≠ 0 := by simpa using hden
  have hd : HasDerivAt (fun z : ℂ ↦ (a * z + b) / (c * z + d))
      ((a * d - b * c) / (c * 1 + d) ^ 2) 1 := by
    refine ((((hasDerivAt_id' 1).const_mul a).add_const b).div
      (((hasDerivAt_id' 1).const_mul c).add_const d) hden').congr_deriv ?_
    ring
  rw [show f = _ from funext hf, hd.deriv, mul_one]

private theorem tendsto_comp_inv_cocompact {g : ℂ → ℂ} {L : ℂ}
    (hg : ContinuousAt g 0) (h0 : g 0 = L) :
    Tendsto (fun t : ℂ ↦ g t⁻¹) (cocompact ℂ) (𝓝 L) := by
  rw [← Metric.cobounded_eq_cocompact]
  exact h0 ▸ hg.tendsto.comp tendsto_inv₀_cobounded

private theorem eventually_ne_cocompact (c : ℂ) : ∀ᶠ t : ℂ in cocompact ℂ, t ≠ c := by
  rw [← Metric.cobounded_eq_cocompact]
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop ‖c‖] with t ht htc
  exact lt_irrefl ‖c‖ (htc ▸ ht)

private theorem tendsto_coe_infty_of_inv_tendsto_zero {l : Filter ℂ} {h : ℂ → ℂ}
    (h0 : ∀ᶠ q in l, h q ≠ 0) (hinv : Tendsto (fun q ↦ (h q)⁻¹) l (𝓝 0)) :
    Tendsto (fun q ↦ (h q : OnePoint ℂ)) l (𝓝 (OnePoint.infty : OnePoint ℂ)) := by
  have hc : Tendsto (fun q ↦ OnePoint.invChart.symm (h q)⁻¹) l
      (𝓝 (OnePoint.invChart.symm (0 : ℂ))) :=
    (OnePoint.contMDiff_invChart_symm (𝕜 := ℂ)).continuous.continuousAt.tendsto.comp hinv
  rw [OnePoint.invChart_symm_zero] at hc
  refine hc.congr' ?_
  filter_upwards [h0] with q hq
  rw [OnePoint.invChart_symm_of_ne_zero (inv_ne_zero hq), inv_inv]

/-! ### Example 4.8 (`main.tex`, lines 971–973) -/

/-- Explicit Möbius transformation `f(x) = -(1 - q)² x / (q (x - q))` fixing `0`, sending
`q ↦ ∞`, and having `f'(1) = 1` (hence `f'(1) · t = t`), for `q ≠ 0, 1`. -/
noncomputable def fEx48 (q x : ℂ) : ℂ := -(1 - q) ^ 2 * x / (q * (x - q))

/-- `PGL₂(ℂ)` lift of `fEx48`. -/
noncomputable def pglEx48 {q : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) : PGL(2, ℂ) :=
  mobiusPGL (a := -(1 - q) ^ 2) (b := 0) (c := q) (d := -q ^ 2) (by
    have : -(1 - q) ^ 2 * (-q ^ 2) - 0 * q = q ^ 2 * (1 - q) ^ 2 := by ring
    rw [this]; exact mul_ne_zero (pow_ne_zero 2 hq0) (pow_ne_zero 2 (sub_ne_zero.mpr hq1.symm)))

theorem pglEx48_smul_zero {q : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    pglEx48 hq0 hq1 • ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
  rw [pglEx48, mobiusPGL_smul_coe _ (by simp [hq0])]; simp

theorem pglEx48_smul_q {q : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    pglEx48 hq0 hq1 • (q : OnePoint ℂ) = OnePoint.infty :=
  mobiusPGL_smul_pole _ (by ring)

theorem fEx48_deriv_one {q : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) : deriv (fEx48 q) 1 = 1 := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  have hden_eq : q + -q ^ 2 = q * (1 - q) := by ring
  have hden : q + -q ^ 2 ≠ 0 := by rw [hden_eq]; exact mul_ne_zero hq0 h1q
  rw [deriv_mobius_one (-(1 - q) ^ 2) 0 q (-q ^ 2) hden (fun z ↦ by
    simp only [fEx48, add_zero]; congr 1; ring), hden_eq]
  field_simp [hq0, h1q]; ring

/-- Under `fEx48`, as `q → 0`, both `fEx48 q 1` and `fEx48 q ∞` collapse together to `∞` in
`ℙ¹ = OnePoint ℂ`. -/
theorem fEx48_one_and_infty_tendsto_infty :
    Tendsto (fun q : ℂ ↦ (fEx48 q 1 : OnePoint ℂ)) (𝓝[≠] 0) (𝓝 OnePoint.infty) ∧
    Tendsto (fun q : ℂ ↦ ((-(1 - q) ^ 2 / q : ℂ) : OnePoint ℂ)) (𝓝[≠] 0) (𝓝 OnePoint.infty) := by
  have hne0 : ∀ᶠ q : ℂ in 𝓝[≠] 0, q ≠ 0 := self_mem_nhdsWithin
  have hne1 : ∀ᶠ q : ℂ in 𝓝[≠] 0, q ≠ 1 :=
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (0 : ℂ) ≠ 1))
  constructor
  · refine tendsto_coe_infty_of_inv_tendsto_zero ?_ ?_
    · filter_upwards [hne0, hne1] with q hq0 hq1
      have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
      rw [fEx48]; exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 h1q)) one_ne_zero)
        (mul_ne_zero hq0 h1q)
    · have hc : ContinuousAt (fun q : ℂ ↦ q / (q - 1)) 0 := by fun_prop (disch := norm_num)
      refine (by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds :
        Tendsto (fun q : ℂ ↦ q / (q - 1)) (𝓝[≠] 0) (𝓝 0)).congr' ?_
      filter_upwards [hne0, hne1] with q hq0 hq1
      rw [fEx48]; field_simp [hq0, sub_ne_zero.mpr hq1.symm, sub_ne_zero.mpr hq1]; ring
  · refine tendsto_coe_infty_of_inv_tendsto_zero ?_ ?_
    · filter_upwards [hne0, hne1] with q hq0 hq1
      exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (sub_ne_zero.mpr hq1.symm))) hq0
    · have hc : ContinuousAt (fun q : ℂ ↦ -q / (1 - q) ^ 2) 0 := by fun_prop (disch := norm_num)
      refine (by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds :
        Tendsto (fun q : ℂ ↦ -q / (1 - q) ^ 2) (𝓝[≠] 0) (𝓝 0)).congr' ?_
      filter_upwards [hne0, hne1] with q hq0 hq1
      field_simp [hq0, sub_ne_zero.mpr hq1.symm]

/-- **Clarification of Example 4.8 (`main.tex`, line 972).** No Möbius transformation
simultaneously fixes `0`, sends `q ↦ ∞`, and fixes the `1`-jet `(1, t)` (`t ≠ 0`), because fixing
`0` and `rJetOneAt 1 t` already forces `φ = 1`. -/
theorem example48_no_fix_zero_one_tangent (q : ℂ) (t : ℂˣ) :
    ¬ ∃ φ : PGL(2, ℂ),
      φ • ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) ∧
      φ • (q : OnePoint ℂ) = OnePoint.infty ∧
      φ • rJetOneAt ((1 : ℂ) : OnePoint ℂ) (t : ℂ) = rJetOneAt ((1 : ℂ) : OnePoint ℂ) (t : ℂ) := by
  rintro ⟨φ, h0, hq, ht⟩
  have h1 : φ = 1 := pgl_eq_one_of_fix_rJetOne_and_point (by simp) t.ne_zero ht h0
  rw [h1, one_smul] at hq
  exact OnePoint.coe_ne_infty q hq

/-! ### Boundary `A₀`: `t = 0`, parameter `q ∈ ℂ \ {0, 1}` (`main.tex`, lines 981–991) -/

/-- Möbius transformation `f_{A_0}(x) = (x + 1) t / ((t - 2) x + t + 2)` (`main.tex`, eq. (fA0)). -/
noncomputable def fA0 (t x : ℂ) : ℂ := (x + 1) * t / ((t - 2) * x + t + 2)

/-- `PGL₂(ℂ)` lift of `fA0` for `t ≠ 0`. -/
noncomputable def pglA0 {t : ℂ} (ht : t ≠ 0) : PGL(2, ℂ) :=
  mobiusPGL (a := t) (b := t) (c := t - 2) (d := t + 2) (by
    rw [show t * (t + 2) - t * (t - 2) = 4 * t by ring]; exact mul_ne_zero (by norm_num) ht)

theorem fA0_one {t : ℂ} (ht : t ≠ 0) : fA0 t 1 = 1 := by
  rw [fA0, show ((1 : ℂ) + 1) * t = 2 * t by ring, show (t - 2) * 1 + t + 2 = 2 * t by ring,
    div_self (mul_ne_zero two_ne_zero ht)]

theorem fA0_deriv_one_mul {t : ℂ} (ht : t ≠ 0) : deriv (fA0 t) 1 * t = 1 := by
  have hden : (t - 2) + (t + 2) ≠ 0 := by
    rw [show (t - 2) + (t + 2) = 2 * t by ring]; exact mul_ne_zero two_ne_zero ht
  rw [deriv_mobius_one t t (t - 2) (t + 2) hden (fun z ↦ by simp only [fA0]; congr 1 <;> ring)]
  field_simp [hden]; ring

theorem pglA0_smul_infty {t : ℂ} (ht0 : t ≠ 0) (ht2 : t ≠ 2) :
    pglA0 ht0 • (OnePoint.infty : OnePoint ℂ) = ((t / (t - 2) : ℂ) : OnePoint ℂ) :=
  mobiusPGL_smul_infty_of_ne _ (sub_ne_zero.mpr ht2)

theorem fA0_tendsto_zero : Tendsto (fun t : ℂ ↦ fA0 t 0) (𝓝 0) (𝓝 0) := by
  have hc : ContinuousAt (fun t : ℂ ↦ fA0 t 0) 0 := by unfold fA0; fun_prop (disch := norm_num)
  simpa [fA0] using hc.tendsto

theorem fA0_tendsto_q {q : ℂ} (hq1 : q ≠ 1) : Tendsto (fun t : ℂ ↦ fA0 t q) (𝓝 0) (𝓝 0) := by
  have hden : ((0 : ℂ) - 2) * q + 0 + 2 ≠ 0 := by
    rw [show ((0 : ℂ) - 2) * q + 0 + 2 = 2 * (1 - q) by ring]
    exact mul_ne_zero two_ne_zero (sub_ne_zero.mpr hq1.symm)
  have hc : ContinuousAt (fun t : ℂ ↦ fA0 t q) 0 := by unfold fA0; fun_prop (disch := exact hden)
  simpa [fA0] using hc.tendsto

theorem fA0_tendsto_infty : Tendsto (fun t : ℂ ↦ t / (t - 2)) (𝓝 0) (𝓝 0) := by
  have hc : ContinuousAt (fun t : ℂ ↦ t / (t - 2)) 0 := by fun_prop (disch := norm_num)
  simpa using hc.tendsto

/-- Stable 2-component irregular nodal curve over `A₀` with parameter `q ∈ ℂ \ {0, 1}`. -/
noncomputable def curveOverA0 (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) :
    IrregularNodalCurve (Fin 2) Unit where
  gluing := twoComponentNodalCurve ((1 : ℂ) : OnePoint ℂ) ((0 : ℂ) : OnePoint ℂ)
  components := pairComponents
    (simpleIrregularCurve [((0 : ℂ) : OnePoint ℂ), (q.1 : OnePoint ℂ), OnePoint.infty]
      (by simp [q.2.1.symm, OnePoint.coe_ne_infty]))
    (oneDoubleIrregularCurve ((1 : ℂ) : OnePoint ℂ) 1 [] (by simp) (by simp))

theorem curveOverA0_isStable (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) : (curveOverA0 q).IsStable := by
  refine twoComponent_isStable (curveOverA0 q) ?_ ?_ <;> dsimp [curveOverA0, pairComponents]
  · exact simpleIrregularCurve_hasRigidSpecialPoints (a := ((0 : ℂ) : OnePoint ℂ))
      (b := (q.1 : OnePoint ℂ)) (c := OnePoint.infty)
      (fun h ↦ q.2.1 (OnePoint.coe_injective h).symm) (OnePoint.coe_ne_infty 0)
      (OnePoint.coe_ne_infty q.1) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
  · exact oneDoubleIrregularCurve_hasRigidSpecialPoints_of_node (q := ((0 : ℂ) : OnePoint ℂ))
      (by simp) (by simp)

/-! ### Boundary `Q⁰`: `q = 0`, parameter `t ∈ ℂˣ` (`main.tex`, lines 994–1004) -/

/-- Möbius transformation `f_{Q^0}(x) = x / (x - q)` (`main.tex`, eq. (fQ0)). -/
noncomputable def fQ0 (q x : ℂ) : ℂ := x / (x - q)

/-- `PGL₂(ℂ)` lift of `fQ0` for `q ≠ 0`. -/
noncomputable def pglQ0 {q : ℂ} (hq : q ≠ 0) : PGL(2, ℂ) :=
  mobiusPGL (a := 1) (b := 0) (c := 1) (d := -q) (by simpa using hq)

theorem fQ0_zero (q : ℂ) : fQ0 q 0 = 0 := by simp [fQ0]

theorem pglQ0_smul_q {q : ℂ} (hq : q ≠ 0) : pglQ0 hq • (q : OnePoint ℂ) = OnePoint.infty :=
  mobiusPGL_smul_pole _ (by ring)

theorem pglQ0_smul_infty {q : ℂ} (hq : q ≠ 0) :
    pglQ0 hq • (OnePoint.infty : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := by
  rw [pglQ0, mobiusPGL_smul_infty_of_ne _ one_ne_zero]; simp

theorem fQ0_tendsto_one : Tendsto (fun q : ℂ ↦ fQ0 q 1) (𝓝 0) (𝓝 1) := by
  have hc : ContinuousAt (fun q : ℂ ↦ fQ0 q 1) 0 := by unfold fQ0; fun_prop (disch := norm_num)
  simpa [fQ0] using hc.tendsto

theorem fQ0_deriv_one_mul {q : ℂ} (hq1 : q ≠ 1) (t : ℂ) :
    deriv (fQ0 q) 1 * t = -q * t / (1 - q) ^ 2 := by
  have hden : (1 : ℂ) + -q ≠ 0 := by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr hq1.symm
  rw [deriv_mobius_one 1 0 1 (-q) hden (fun z ↦ by simp [fQ0, sub_eq_add_neg])]; ring

/-- **Correction of `main.tex` line 1000 (`Q⁰` derivative limit).** For `f_{Q^0}(x) = x / (x - q)`,
`lim_{q → 0} Df_{Q^0}(1) · t = 0` (the source paper misprints `= 1`). -/
theorem fQ0_deriv_limit_zero (t : ℂ) :
    Tendsto (fun q : ℂ ↦ deriv (fQ0 q) 1 * t) (𝓝 0) (𝓝 0) := by
  have hc : ContinuousAt (fun q : ℂ ↦ -q * t / (1 - q) ^ 2) 0 := by fun_prop (disch := norm_num)
  refine (by simpa using hc.tendsto : Tendsto (fun q : ℂ ↦ -q * t / (1 - q) ^ 2) (𝓝 0) (𝓝 0)).congr'
    ?_
  filter_upwards [isOpen_ne.mem_nhds (by norm_num : (0 : ℂ) ≠ 1)] with q hq
  exact (fQ0_deriv_one_mul hq t).symm

/-- Direct refutation of the `= 1` typo in `main.tex` line 1000. -/
theorem fQ0_deriv_limit_ne_one (t : ℂ) :
    ¬ Tendsto (fun q : ℂ ↦ deriv (fQ0 q) 1 * t) (𝓝 0) (𝓝 1) :=
  fun h ↦ zero_ne_one (tendsto_nhds_unique (fQ0_deriv_limit_zero t) h)

/-- Stable 2-component irregular nodal curve over `Q⁰` with parameter `t ∈ ℂˣ`. -/
noncomputable def curveOverQ0 (t : ℂˣ) : IrregularNodalCurve (Fin 2) Unit where
  gluing := twoComponentNodalCurve ((0 : ℂ) : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ)
  components := pairComponents
    (oneDoubleIrregularCurve ((1 : ℂ) : OnePoint ℂ) t [OnePoint.infty]
      (by simp [OnePoint.coe_ne_infty]) (by simp))
    (simpleIrregularCurve [((0 : ℂ) : OnePoint ℂ), OnePoint.infty]
      (by simp [OnePoint.coe_ne_infty]))

theorem curveOverQ0_isStable (t : ℂˣ) : (curveOverQ0 t).IsStable := by
  refine twoComponent_isStable (curveOverQ0 t) ?_ ?_ <;> dsimp [curveOverQ0, pairComponents]
  · exact oneDoubleIrregularCurve_hasRigidSpecialPoints_of_node (q := ((0 : ℂ) : OnePoint ℂ))
      (by simp) (by simp)
  · exact simpleIrregularCurve_hasRigidSpecialPoints (a := ((0 : ℂ) : OnePoint ℂ))
      (b := ((1 : ℂ) : OnePoint ℂ)) (c := OnePoint.infty) (by simp) (OnePoint.coe_ne_infty 0)
      (OnePoint.coe_ne_infty 1) (Or.inl (by simp)) (Or.inr (by simp)) (Or.inl (by simp))

/-! ### Boundary `Q¹`: `q = 1`, parameter `t ∈ ℂˣ` (`main.tex`, lines 1005–1012) -/

/-- Möbius transformation `f_{Q^1}(x) = t (x - q) / ((q - 1 + t) x + (-q t - q + 1))`
(`main.tex`, eq. (fQ1)). -/
noncomputable def fQ1 (t q x : ℂ) : ℂ := t * (x - q) / ((q - 1 + t) * x + (-q * t - q + 1))

/-- `PGL₂(ℂ)` lift of `fQ1` for `t ≠ 0` and `q ≠ 1`. -/
noncomputable def pglQ1 {t q : ℂ} (ht : t ≠ 0) (hq1 : q ≠ 1) : PGL(2, ℂ) :=
  mobiusPGL (a := t) (b := -t * q) (c := q - 1 + t) (d := -q * t - q + 1) (by
    rw [show t * (-q * t - q + 1) - -t * q * (q - 1 + t) = t * (q - 1) ^ 2 by ring]
    exact mul_ne_zero ht (pow_ne_zero 2 (sub_ne_zero.mpr hq1)))

theorem fQ1_one {t q : ℂ} (ht : t ≠ 0) (hq1 : q ≠ 1) : fQ1 t q 1 = 1 := by
  rw [fQ1, show (q - 1 + t) * 1 + (-q * t - q + 1) = t * (1 - q) by ring,
    div_self (mul_ne_zero ht (sub_ne_zero.mpr hq1.symm))]

theorem fQ1_q (t q : ℂ) : fQ1 t q q = 0 := by simp [fQ1]

theorem pglQ1_smul_infty {t q : ℂ} (ht : t ≠ 0) (hq1 : q ≠ 1) (hc : q - 1 + t ≠ 0) :
    pglQ1 ht hq1 • (OnePoint.infty : OnePoint ℂ) = ((t / (q - 1 + t) : ℂ) : OnePoint ℂ) :=
  mobiusPGL_smul_infty_of_ne _ hc

theorem fQ1_tendsto_zero {t : ℂ} (ht : t ≠ 0) :
    Tendsto (fun q : ℂ ↦ fQ1 t q 0) (𝓝 1) (𝓝 1) := by
  have hden : ((1 : ℂ) - 1 + t) * 0 + (-1 * t - 1 + 1) ≠ 0 := by simpa using ht
  have hc : ContinuousAt (fun q : ℂ ↦ fQ1 t q 0) 1 := by unfold fQ1; fun_prop (disch := exact hden)
  have hval : fQ1 t 1 0 = 1 := by
    rw [fQ1, show t * (0 - 1) = -t by ring, show ((1 : ℂ) - 1 + t) * 0 + (-1 * t - 1 + 1) = -t by
      ring, div_self (neg_ne_zero.mpr ht)]
  simpa [hval] using hc.tendsto

theorem fQ1_tendsto_infty {t : ℂ} (ht : t ≠ 0) :
    Tendsto (fun q : ℂ ↦ t / (q - 1 + t)) (𝓝 1) (𝓝 1) := by
  have hc : ContinuousAt (fun q : ℂ ↦ t / (q - 1 + t)) 1 := by
    fun_prop (disch := simpa using ht)
  simpa [div_self ht] using hc.tendsto

theorem fQ1_deriv_one_mul {t q : ℂ} (ht : t ≠ 0) (hq1 : q ≠ 1) :
    deriv (fQ1 t q) 1 * t = 1 := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  have hden_eq : (q - 1 + t) + (-q * t - q + 1) = t * (1 - q) := by ring
  have hden : (q - 1 + t) + (-q * t - q + 1) ≠ 0 := by rw [hden_eq]; exact mul_ne_zero ht h1q
  rw [deriv_mobius_one t (-t * q) (q - 1 + t) (-q * t - q + 1) hden
    (fun z ↦ by simp only [fQ1]; congr 1; ring), hden_eq]
  field_simp [ht, h1q]; ring

theorem fQ1_deriv_limit_one {t : ℂ} (ht : t ≠ 0) :
    Tendsto (fun q : ℂ ↦ deriv (fQ1 t q) 1 * t) (𝓝[≠] 1) (𝓝 1) :=
  tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hq ↦
    (fQ1_deriv_one_mul ht hq).symm)

/-- Stable 2-component irregular nodal curve over `Q¹` with parameter `t ∈ ℂˣ`. -/
noncomputable def curveOverQ1 (t : ℂˣ) : IrregularNodalCurve (Fin 2) Unit where
  gluing := twoComponentNodalCurve ((1 : ℂ) : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ)
  components := pairComponents
    (oneDoubleIrregularCurve ((1 : ℂ) : OnePoint ℂ) t [((0 : ℂ) : OnePoint ℂ), OnePoint.infty]
      (by simp [OnePoint.coe_ne_infty]) (by simp [OnePoint.coe_ne_infty]))
    (oneDoubleIrregularCurve ((1 : ℂ) : OnePoint ℂ) 1 [((0 : ℂ) : OnePoint ℂ)] (by simp) (by simp))

theorem curveOverQ1_isStable (t : ℂˣ) : (curveOverQ1 t).IsStable := by
  refine twoComponent_isStable (curveOverQ1 t) ?_ ?_ <;> dsimp [curveOverQ1, pairComponents]
  · exact oneDoubleIrregularCurve_hasRigidSpecialPoints_of_mem (q := ((0 : ℂ) : OnePoint ℂ))
      (by simp)
  · exact oneDoubleIrregularCurve_hasRigidSpecialPoints_of_mem (q := ((0 : ℂ) : OnePoint ℂ))
      (by simp)

/-! ### Boundary `Q^∞`: `q = ∞`, parameter `t ∈ ℂˣ` (`main.tex`, lines 1013–1025) -/

/-- Möbius transformation `f_{Q^∞}(x) = -x / q + 1` (`main.tex`, line 1015). -/
noncomputable def fQInf (q x : ℂ) : ℂ := -x / q + 1

/-- `PGL₂(ℂ)` lift of `fQInf` for `q ≠ 0`. -/
noncomputable def pglQInf {q : ℂ} (hq : q ≠ 0) : PGL(2, ℂ) :=
  mobiusPGL (a := -1) (b := q) (c := 0) (d := q) (by simpa using hq)

theorem fQInf_q {q : ℂ} (hq : q ≠ 0) : fQInf q q = 0 := by
  rw [fQInf, neg_div, div_self hq, neg_add_cancel]

theorem pglQInf_smul_infty {q : ℂ} (hq : q ≠ 0) :
    pglQInf hq • (OnePoint.infty : OnePoint ℂ) = OnePoint.infty :=
  mobiusPGL_smul_infty_of_eq _ rfl

theorem fQInf_tendsto_zero : Tendsto (fun q : ℂ ↦ fQInf q 0) (cocompact ℂ) (𝓝 1) := by simp [fQInf]

theorem fQInf_tendsto_one : Tendsto (fun q : ℂ ↦ fQInf q 1) (cocompact ℂ) (𝓝 1) := by
  have h : (fun q : ℂ ↦ fQInf q 1) = fun q ↦ -(q⁻¹) + 1 :=
    funext fun q ↦ by simp [fQInf, neg_div, one_div]
  rw [h]; exact tendsto_comp_inv_cocompact (g := fun u ↦ -u + 1) (by fun_prop) (by norm_num)

theorem fQInf_deriv_one_mul (q t : ℂ) : deriv (fQInf q) 1 * t = -t / q := by
  have hd : HasDerivAt (fQInf q) (-1 / q) 1 :=
    ((hasDerivAt_id' (1 : ℂ)).neg.div_const q).add_const (1 : ℂ)
  rw [hd.deriv]; ring

theorem fQInf_deriv_limit_zero (t : ℂ) :
    Tendsto (fun q : ℂ ↦ deriv (fQInf q) 1 * t) (cocompact ℂ) (𝓝 0) := by
  have h : (fun q : ℂ ↦ deriv (fQInf q) 1 * t) = fun q ↦ (-t) * q⁻¹ :=
    funext fun q ↦ by rw [fQInf_deriv_one_mul, div_eq_mul_inv]
  rw [h]; exact tendsto_comp_inv_cocompact (g := fun u ↦ (-t) * u) (by fun_prop) (by simp)

/-- Stable 2-component irregular nodal curve over `Q^∞` with parameter `t ∈ ℂˣ`. -/
noncomputable def curveOverQInf (t : ℂˣ) : IrregularNodalCurve (Fin 2) Unit where
  gluing := twoComponentNodalCurve (OnePoint.infty : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ)
  components := pairComponents
    (oneDoubleIrregularCurve ((1 : ℂ) : OnePoint ℂ) t [((0 : ℂ) : OnePoint ℂ)] (by simp) (by simp))
    (simpleIrregularCurve [((0 : ℂ) : OnePoint ℂ), OnePoint.infty]
      (by simp [OnePoint.coe_ne_infty]))

theorem curveOverQInf_isStable (t : ℂˣ) : (curveOverQInf t).IsStable := by
  refine twoComponent_isStable (curveOverQInf t) ?_ ?_ <;> dsimp [curveOverQInf, pairComponents]
  · exact oneDoubleIrregularCurve_hasRigidSpecialPoints_of_mem (q := ((0 : ℂ) : OnePoint ℂ))
      (by simp)
  · exact simpleIrregularCurve_hasRigidSpecialPoints (a := ((0 : ℂ) : OnePoint ℂ))
      (b := ((1 : ℂ) : OnePoint ℂ)) (c := OnePoint.infty) (by simp) (OnePoint.coe_ne_infty 0)
      (OnePoint.coe_ne_infty 1) (Or.inl (by simp)) (Or.inr (by simp)) (Or.inl (by simp))

/-! ### Boundary `B₀¹`: `t = 0, q = 1`, `B = t / (q - 1)` (`main.tex`, lines 1026–1034) -/

/-- Möbius transformation `f_{B_0^1}(x) = (1 - q) x / (x - q)` (`main.tex`, line 1028). -/
noncomputable def fB01 (q x : ℂ) : ℂ := (1 - q) * x / (x - q)

/-- `PGL₂(ℂ)` lift of `fB01` for `q ≠ 0, 1`. -/
noncomputable def pglB01 {q : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) : PGL(2, ℂ) :=
  mobiusPGL (a := 1 - q) (b := 0) (c := 1) (d := -q) (by
    rw [show (1 - q) * -q - 0 * 1 = -((1 - q) * q) by ring]
    exact neg_ne_zero.mpr (mul_ne_zero (sub_ne_zero.mpr hq1.symm) hq0))

theorem fB01_zero (q : ℂ) : fB01 q 0 = 0 := by simp [fB01]

theorem fB01_one {q : ℂ} (hq1 : q ≠ 1) : fB01 q 1 = 1 := by
  rw [fB01, mul_one, div_self (sub_ne_zero.mpr hq1.symm)]

theorem pglB01_smul_q {q : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    pglB01 hq0 hq1 • (q : OnePoint ℂ) = OnePoint.infty :=
  mobiusPGL_smul_pole _ (by ring)

theorem pglB01_smul_infty {q : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    pglB01 hq0 hq1 • (OnePoint.infty : OnePoint ℂ) = ((1 - q : ℂ) : OnePoint ℂ) := by
  rw [pglB01, mobiusPGL_smul_infty_of_ne _ one_ne_zero, div_one]

theorem fB01_tendsto_zero : Tendsto (fun q : ℂ ↦ fB01 q 0) (𝓝 1) (𝓝 0) := by simp [fB01]

theorem fB01_tendsto_infty : Tendsto (fun q : ℂ ↦ (1 : ℂ) - q) (𝓝 1) (𝓝 0) := by
  have hc : ContinuousAt (fun q : ℂ ↦ (1 : ℂ) - q) 1 := by fun_prop
  simpa using hc.tendsto

theorem fB01_deriv_one_mul {q : ℂ} (hq1 : q ≠ 1) (B : ℂ) :
    deriv (fB01 q) 1 * (B * (q - 1)) = B * q := by
  have hden : (1 : ℂ) + -q ≠ 0 := by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr hq1.symm
  rw [deriv_mobius_one (1 - q) 0 1 (-q) hden (fun z ↦ by simp [fB01, sub_eq_add_neg])]
  field_simp [hden]; ring

theorem fB01_deriv_limit (B : ℂ) :
    Tendsto (fun q : ℂ ↦ deriv (fB01 q) 1 * (B * (q - 1))) (𝓝[≠] 1) (𝓝 B) := by
  have hc : ContinuousAt (fun q : ℂ ↦ B * q) 1 := by fun_prop
  refine (by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds :
    Tendsto (fun q : ℂ ↦ B * q) (𝓝[≠] 1) (𝓝 B)).congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hq ↦ (fB01_deriv_one_mul hq B).symm)

/-- Stable 2-component irregular nodal curve over `B₀¹` with coordinate `B ∈ ℂˣ`. -/
noncomputable def curveOverB01 (B : ℂˣ) : IrregularNodalCurve (Fin 2) Unit where
  gluing := twoComponentNodalCurve ((1 : ℂ) : OnePoint ℂ) ((0 : ℂ) : OnePoint ℂ)
  components := pairComponents
    (simpleIrregularCurve [((0 : ℂ) : OnePoint ℂ), OnePoint.infty]
      (by simp [OnePoint.coe_ne_infty]))
    (oneDoubleIrregularCurve ((1 : ℂ) : OnePoint ℂ) B [OnePoint.infty]
      (by simp [OnePoint.coe_ne_infty]) (by simp))

theorem curveOverB01_isStable (B : ℂˣ) : (curveOverB01 B).IsStable := by
  refine twoComponent_isStable (curveOverB01 B) ?_ ?_ <;> dsimp [curveOverB01, pairComponents]
  · exact simpleIrregularCurve_hasRigidSpecialPoints (a := ((0 : ℂ) : OnePoint ℂ))
      (b := ((1 : ℂ) : OnePoint ℂ)) (c := OnePoint.infty) (by simp) (OnePoint.coe_ne_infty 0)
      (OnePoint.coe_ne_infty 1) (Or.inl (by simp)) (Or.inr (by simp)) (Or.inl (by simp))
  · exact oneDoubleIrregularCurve_hasRigidSpecialPoints_of_node (q := ((0 : ℂ) : OnePoint ℂ))
      (by simp) (by simp)

/-! ### Boundaries `B_∞⁰` and `B_∞^∞`: `t = ∞` (`main.tex`, lines 1036–1053) -/

/-- First Möbius transformation `f_{B_∞^0}(x) = (t + 1) x / (t x + 1)` (`main.tex`, line 1038). -/
noncomputable def fBInf0 (t x : ℂ) : ℂ := (t + 1) * x / (t * x + 1)

/-- Second Möbius transformation `g_{B_∞^0}(x) = x / t + (t - 1) / t` (`main.tex`, line 1038). -/
noncomputable def gBInf0 (t x : ℂ) : ℂ := x / t + (t - 1) / t

/-- `PGL₂(ℂ)` lift of `fBInf0` for `t ≠ -1`. -/
noncomputable def pglFBInf0 {t : ℂ} (ht : t ≠ -1) : PGL(2, ℂ) :=
  mobiusPGL (a := t + 1) (b := 0) (c := t) (d := 1) (by simpa [add_eq_zero_iff_eq_neg] using ht)

/-- `PGL₂(ℂ)` lift of `gBInf0` for `t ≠ 0`. -/
noncomputable def pglGBInf0 {t : ℂ} (ht : t ≠ 0) : PGL(2, ℂ) :=
  mobiusPGL (a := 1) (b := t - 1) (c := 0) (d := t) (by simpa using ht)

theorem fBInf0_zero (t : ℂ) : fBInf0 t 0 = 0 := by simp [fBInf0]

theorem fBInf0_one {t : ℂ} (ht : t ≠ -1) : fBInf0 t 1 = 1 := by
  rw [fBInf0, mul_one, mul_one, div_self (fun h ↦ ht (eq_neg_of_add_eq_zero_left h))]

theorem pglFBInf0_smul_infty {t : ℂ} (ht0 : t ≠ 0) (ht1 : t ≠ -1) :
    pglFBInf0 ht1 • (OnePoint.infty : OnePoint ℂ) = (((t + 1) / t : ℂ) : OnePoint ℂ) :=
  mobiusPGL_smul_infty_of_ne _ ht0

theorem gBInf0_one {t : ℂ} (ht : t ≠ 0) : gBInf0 t 1 = 1 := by
  rw [gBInf0, ← add_div, add_sub_cancel, div_self ht]

theorem pglGBInf0_smul_infty {t : ℂ} (ht : t ≠ 0) :
    pglGBInf0 ht • (OnePoint.infty : OnePoint ℂ) = OnePoint.infty :=
  mobiusPGL_smul_infty_of_eq _ rfl

theorem fBInf0_deriv_one_mul {t : ℂ} (ht : t ≠ -1) :
    deriv (fBInf0 t) 1 * t = t / (t + 1) := by
  have ht1 : t + 1 ≠ 0 := fun h ↦ ht (eq_neg_of_add_eq_zero_left h)
  rw [deriv_mobius_one (t + 1) 0 t 1 ht1 (fun z ↦ by simp [fBInf0])]; field_simp [ht1]; ring

theorem fBInf0_deriv_limit_one :
    Tendsto (fun t : ℂ ↦ deriv (fBInf0 t) 1 * t) (cocompact ℂ) (𝓝 1) := by
  refine (tendsto_comp_inv_cocompact (g := fun u ↦ (1 + u)⁻¹)
    (by fun_prop (disch := norm_num)) (by norm_num)).congr' ?_
  filter_upwards [eventually_ne_cocompact 0, eventually_ne_cocompact (-1)] with t ht0 ht1
  have ht1' : t + 1 ≠ 0 := fun h ↦ ht1 (eq_neg_of_add_eq_zero_left h)
  rw [fBInf0_deriv_one_mul ht1]; field_simp [ht0, ht1']

theorem gBInf0_deriv_one_mul {t : ℂ} (ht : t ≠ 0) : deriv (gBInf0 t) 1 * t = 1 := by
  have hd : HasDerivAt (gBInf0 t) (1 / t) 1 :=
    ((hasDerivAt_id' (1 : ℂ)).div_const t).add_const ((t - 1) / t)
  rw [hd.deriv, one_div, inv_mul_cancel₀ ht]

theorem gBInf0_deriv_limit_one :
    Tendsto (fun t : ℂ ↦ deriv (gBInf0 t) 1 * t) (cocompact ℂ) (𝓝 1) :=
  tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ne_cocompact 0] with t ht
    exact (gBInf0_deriv_one_mul ht).symm)

theorem fBInf0_tendsto_R_div {R : ℂ} (hR : R ≠ -1) :
    Tendsto (fun t : ℂ ↦ fBInf0 t (R / t)) (cocompact ℂ) (𝓝 (R / (R + 1))) := by
  have hR1 : R + 1 ≠ 0 := fun h ↦ hR (eq_neg_of_add_eq_zero_left h)
  refine (tendsto_comp_inv_cocompact (g := fun u ↦ (1 + u) * R / (R + 1))
    (by fun_prop (disch := exact hR1)) (by simp)).congr' ?_
  filter_upwards [eventually_ne_cocompact 0] with t ht; rw [fBInf0]; field_simp [ht, hR1]

theorem gBInf0_tendsto_zero : Tendsto (fun t : ℂ ↦ gBInf0 t 0) (cocompact ℂ) (𝓝 1) := by
  refine (tendsto_comp_inv_cocompact (g := fun u ↦ (1 : ℂ) - u)
    (by fun_prop) (by norm_num)).congr' ?_
  filter_upwards [eventually_ne_cocompact 0] with t ht; rw [gBInf0]; field_simp [ht]; ring

theorem gBInf0_tendsto_R_div (R : ℂ) :
    Tendsto (fun t : ℂ ↦ gBInf0 t (R / t)) (cocompact ℂ) (𝓝 1) := by
  refine (tendsto_comp_inv_cocompact (g := fun u ↦ R * u ^ 2 + 1 - u)
    (by fun_prop) (by simp)).congr' ?_
  filter_upwards [eventually_ne_cocompact 0] with t ht; rw [gBInf0]; field_simp [ht]; ring

theorem fBInf0_tendsto_infty : Tendsto (fun t : ℂ ↦ (t + 1) / t) (cocompact ℂ) (𝓝 1) := by
  refine (tendsto_comp_inv_cocompact (g := fun u ↦ (1 : ℂ) + u)
    (by fun_prop) (by norm_num)).congr' ?_
  filter_upwards [eventually_ne_cocompact 0] with t ht; field_simp [ht]

theorem fBInf0_tendsto_div_S {S : ℂ} (hS : S ≠ 0) :
    Tendsto (fun t : ℂ ↦ fBInf0 t (t / S)) (cocompact ℂ) (𝓝 1) := by
  refine (tendsto_comp_inv_cocompact (g := fun u ↦ (1 + u) / (1 + S * u ^ 2))
    (by fun_prop (disch := norm_num)) (by simp)).congr' ?_
  have hden : ∀ᶠ t : ℂ in cocompact ℂ, t ^ 2 + S ≠ 0 := by
    rw [← Metric.cobounded_eq_cocompact]
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop (Real.sqrt ‖S‖ + 1)]
      with t ht h0
    have hnorm : ‖t ^ 2‖ = ‖S‖ := by rw [eq_neg_of_add_eq_zero_left h0, norm_neg]
    have hge : ‖t‖ ^ 2 > ‖S‖ := by
      have ht1 : Real.sqrt ‖S‖ < ‖t‖ := by linarith
      nlinarith [Real.sq_sqrt (norm_nonneg S), Real.sqrt_nonneg ‖S‖]
    rw [norm_pow] at hnorm; linarith
  filter_upwards [eventually_ne_cocompact 0, hden] with t ht hts
  rw [fBInf0]
  have hd2 : t * (t / S) + 1 ≠ 0 := fun h0 ↦ hts (by
    have := congrArg (· * S) h0; field_simp [hS] at this; simpa using this)
  field_simp [ht, hS, hts, hd2]

theorem gBInf0_tendsto_div_S {S : ℂ} (hS : S ≠ 0) :
    Tendsto (fun t : ℂ ↦ gBInf0 t (t / S)) (cocompact ℂ) (𝓝 ((S + 1) / S)) := by
  refine (tendsto_comp_inv_cocompact (g := fun u ↦ (S + 1) / S - u)
    (by fun_prop) (by simp)).congr' ?_
  filter_upwards [eventually_ne_cocompact 0] with t ht; rw [gBInf0]; field_simp [ht, hS]; ring

/-- Stable 2-component irregular nodal curve over `B_∞⁰` with coordinate `R ∈ ℂ \ {0, -1}`. -/
noncomputable def curveOverBInf0 (R : {z : ℂ // z ≠ 0 ∧ z ≠ -1}) :
    IrregularNodalCurve (Fin 2) Unit where
  gluing := twoComponentNodalCurve ((1 : ℂ) : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ)
  components := pairComponents
    (oneDoubleIrregularCurve ((1 : ℂ) : OnePoint ℂ) 1
      [((0 : ℂ) : OnePoint ℂ), ((R.1 / (R.1 + 1) : ℂ) : OnePoint ℂ)]
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        refine ⟨by simp, fun h ↦ ?_⟩
        have hR1 : R.1 + 1 ≠ 0 := fun h0 ↦ R.2.2 (eq_neg_of_add_eq_zero_left h0)
        have h2 : R.1 + 1 = R.1 := by simpa using (eq_div_iff hR1).mp (OnePoint.coe_injective h)
        exact one_ne_zero (by linear_combination h2))
      (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
          and_true]
        refine ⟨fun h ↦ ?_, not_false⟩
        have hR1 : R.1 + 1 ≠ 0 := fun h0 ↦ R.2.2 (eq_neg_of_add_eq_zero_left h0)
        exact R.2.1 ((div_eq_zero_iff.mp (OnePoint.coe_injective h).symm).resolve_right hR1)))
    (oneDoubleIrregularCurve ((1 : ℂ) : OnePoint ℂ) 1 [OnePoint.infty]
      (by simp [OnePoint.coe_ne_infty]) (by simp))

theorem curveOverBInf0_isStable (R : {z : ℂ // z ≠ 0 ∧ z ≠ -1}) : (curveOverBInf0 R).IsStable := by
  refine twoComponent_isStable (curveOverBInf0 R) ?_ ?_ <;> dsimp [curveOverBInf0, pairComponents]
  · exact oneDoubleIrregularCurve_hasRigidSpecialPoints_of_mem (q := ((0 : ℂ) : OnePoint ℂ))
      (by simp)
  · exact oneDoubleIrregularCurve_hasRigidSpecialPoints_of_mem (q := (OnePoint.infty : OnePoint ℂ))
      (by simp)

/-- Stable 2-component irregular nodal curve over `B_∞^∞` with coordinate `S ∈ ℂˣ`. -/
noncomputable def curveOverBInfInf (S : ℂˣ) : IrregularNodalCurve (Fin 2) Unit where
  gluing := twoComponentNodalCurve ((1 : ℂ) : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ)
  components := pairComponents
    (oneDoubleIrregularCurve ((1 : ℂ) : OnePoint ℂ) 1 [((0 : ℂ) : OnePoint ℂ)] (by simp) (by simp))
    (oneDoubleIrregularCurve ((1 : ℂ) : OnePoint ℂ) 1
      [OnePoint.infty, (((((S : ℂ) + 1) / (S : ℂ) : ℂ)) : OnePoint ℂ)]
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        refine ⟨OnePoint.coe_ne_infty 1, fun h ↦ ?_⟩
        have h2 : (S : ℂ) = (S : ℂ) + 1 := by
          simpa using (eq_div_iff S.ne_zero).mp (OnePoint.coe_injective h)
        exact one_ne_zero (by linear_combination -h2))
      (by simp [OnePoint.infty_ne_coe]))

theorem curveOverBInfInf_isStable (S : ℂˣ) : (curveOverBInfInf S).IsStable := by
  refine twoComponent_isStable (curveOverBInfInf S) ?_ ?_ <;>
    dsimp [curveOverBInfInf, pairComponents]
  · exact oneDoubleIrregularCurve_hasRigidSpecialPoints_of_mem (q := ((0 : ℂ) : OnePoint ℂ))
      (by simp)
  · exact oneDoubleIrregularCurve_hasRigidSpecialPoints_of_mem (q := (OnePoint.infty : OnePoint ℂ))
      (by simp)

/-! ### Boundary Point `Ā_∞`: `t = ∞` (`main.tex`, lines 1054–1063) -/

/-- First Möbius transformation `f_{A_∞}(x) = t x / ((t - 1) x + 1)` (`main.tex`, line 1056). -/
noncomputable def fAInf (t x : ℂ) : ℂ := t * x / ((t - 1) * x + 1)

/-- Second Möbius transformation `g_{A_∞}(x) = (x + t - 1) / t` (`main.tex`, line 1056). -/
noncomputable def gAInf (t x : ℂ) : ℂ := (x + t - 1) / t

/-- `PGL₂(ℂ)` lift of `fAInf` for `t ≠ 0`. -/
noncomputable def pglFAInf {t : ℂ} (ht : t ≠ 0) : PGL(2, ℂ) :=
  mobiusPGL (a := t) (b := 0) (c := t - 1) (d := 1) (by simpa using ht)

/-- `PGL₂(ℂ)` lift of `gAInf` for `t ≠ 0`. -/
noncomputable def pglGAInf {t : ℂ} (ht : t ≠ 0) : PGL(2, ℂ) :=
  mobiusPGL (a := 1) (b := t - 1) (c := 0) (d := t) (by simpa using ht)

theorem fAInf_zero (t : ℂ) : fAInf t 0 = 0 := by simp [fAInf]

theorem fAInf_one {t : ℂ} (ht : t ≠ 0) : fAInf t 1 = 1 := by
  rw [fAInf, mul_one, mul_one, sub_add_cancel, div_self ht]

theorem gAInf_one {t : ℂ} (ht : t ≠ 0) : gAInf t 1 = 1 := by
  rw [gAInf, show (1 : ℂ) + t - 1 = t by ring, div_self ht]

theorem fAInf_deriv_one_mul {t : ℂ} (ht : t ≠ 0) : deriv (fAInf t) 1 * t = 1 := by
  have hden : (t - 1) + 1 ≠ 0 := by simpa using ht
  rw [deriv_mobius_one t 0 (t - 1) 1 hden (fun z ↦ by simp [fAInf])]; field_simp [hden]; ring

theorem gAInf_deriv_one_mul {t : ℂ} (ht : t ≠ 0) : deriv (gAInf t) 1 * t = 1 := by
  have hd : HasDerivAt (gAInf t) (1 / t) 1 :=
    (((hasDerivAt_id' (1 : ℂ)).add_const t).sub_const 1).div_const t
  rw [hd.deriv, one_div, inv_mul_cancel₀ ht]

theorem fAInf_tendsto_one {x : ℂ} (hx : x ≠ 0) :
    Tendsto (fun t : ℂ ↦ fAInf t x) (cocompact ℂ) (𝓝 1) := by
  refine (tendsto_comp_inv_cocompact (g := fun u ↦ x / ((1 - u) * x + u))
    (by fun_prop (disch := simpa using hx)) (by simp [div_self hx])).congr' ?_
  filter_upwards [eventually_ne_cocompact 0] with t ht
  rw [fAInf, show (t - 1) * x + 1 = t * ((1 - t⁻¹) * x + t⁻¹) by field_simp [ht],
    mul_div_mul_left _ _ ht]

theorem fAInf_tendsto_infty : Tendsto (fun t : ℂ ↦ t / (t - 1)) (cocompact ℂ) (𝓝 1) := by
  refine (tendsto_comp_inv_cocompact (g := fun u ↦ (1 - u)⁻¹)
    (by fun_prop (disch := norm_num)) (by norm_num)).congr' ?_
  filter_upwards [eventually_ne_cocompact 0, eventually_ne_cocompact 1] with t ht0 ht1
  field_simp [ht0, sub_ne_zero.mpr ht1]

theorem gAInf_tendsto_one (x : ℂ) : Tendsto (fun t : ℂ ↦ gAInf t x) (cocompact ℂ) (𝓝 1) := by
  refine (tendsto_comp_inv_cocompact (g := fun u ↦ (1 : ℂ) + (x - 1) * u)
    (by fun_prop) (by simp)).congr' ?_
  filter_upwards [eventually_ne_cocompact 0] with t ht; rw [gAInf]; field_simp [ht]; ring

theorem fAInf_deriv_limit_one :
    Tendsto (fun t : ℂ ↦ deriv (fAInf t) 1 * t) (cocompact ℂ) (𝓝 1) :=
  tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ne_cocompact 0] with t ht
    exact (fAInf_deriv_one_mul ht).symm)

theorem gAInf_deriv_limit_one :
    Tendsto (fun t : ℂ ↦ deriv (gAInf t) 1 * t) (cocompact ℂ) (𝓝 1) :=
  tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ne_cocompact 0] with t ht
    exact (gAInf_deriv_one_mul ht).symm)

/-- Stable 2-component irregular nodal curve over the contracted point `Ā_∞` (zero free
parameters). -/
noncomputable def curveOverAInf : IrregularNodalCurve (Fin 2) Unit where
  gluing := twoComponentNodalCurve ((1 : ℂ) : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ)
  components := pairComponents
    (oneDoubleIrregularCurve ((1 : ℂ) : OnePoint ℂ) 1 [((0 : ℂ) : OnePoint ℂ)] (by simp) (by simp))
    (oneDoubleIrregularCurve ((1 : ℂ) : OnePoint ℂ) 1 [OnePoint.infty]
      (by simp [OnePoint.coe_ne_infty]) (by simp))

theorem curveOverAInf_isStable : curveOverAInf.IsStable := by
  refine twoComponent_isStable curveOverAInf ?_ ?_ <;> dsimp [curveOverAInf, pairComponents]
  · exact oneDoubleIrregularCurve_hasRigidSpecialPoints_of_mem (q := ((0 : ℂ) : OnePoint ℂ))
      (by simp)
  · exact oneDoubleIrregularCurve_hasRigidSpecialPoints_of_mem (q := (OnePoint.infty : OnePoint ℂ))
      (by simp)

theorem fA0_def (t x : ℂ) : fA0 t x = (x + 1) * t / ((t - 2) * x + t + 2) := by rfl
theorem fQ0_def (q x : ℂ) : fQ0 q x = x / (x - q) := by rfl
theorem fQ1_def (t q x : ℂ) :
    fQ1 t q x = t * (x - q) / ((q - 1 + t) * x + (-q * t - q + 1)) := by rfl
theorem fB01_def (q x : ℂ) : fB01 q x = (1 - q) * x / (x - q) := by rfl
theorem fBInf0_def (t x : ℂ) : fBInf0 t x = (t + 1) * x / (t * x + 1) := by rfl
theorem gBInf0_def (t x : ℂ) : gBInf0 t x = x / t + (t - 1) / t := by rfl
theorem fAInf_def (t x : ℂ) : fAInf t x = t * x / ((t - 1) * x + 1) := by rfl
theorem gAInf_def (t x : ℂ) : gAInf t x = (x + t - 1) / t := by rfl

end Papers.arxiv_2511_04561
