module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Jonsson,
   "Differential Geometry on Pointwise Affine Spaces", arXiv:2509.06748,
   https://arxiv.org/abs/2509.06748. Original paper copyright (c) 2025 Dan Jonsson,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2509_06748.Applications

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Intended-Domain Witnesses and Counterexamples

Concrete non-degenerate models and compiling counterexamples for Dan Jonsson, *Differential
Geometry on Pointwise Affine Spaces* (`arXiv:2509.06748`).

## Main declarations

* `Papers.arxiv_2509_06748.Affine.Pointwise.AffineAction.PointVectorSpace`,
  `Papers.arxiv_2509_06748.Affine.Pointwise.AffineAction.pointVectorLinearEquiv`: transported
  vector space $\vec{A}$ on `A` making $\mathfrak{v}(p) : \vec{A} \simeq_K V$ a linear isomorphism
  (Section 2).
* `Papers.arxiv_2509_06748.Affine.Pointwise.curvedTwoSpace`,
  `Papers.arxiv_2509_06748.Affine.Pointwise.curvedTwoSpace_isDifferentiable`,
  `Papers.arxiv_2509_06748.Affine.Pointwise.curvedTwoSpace_isTwiceDifferentiable`,
  `Papers.arxiv_2509_06748.Affine.Pointwise.curvedTwoSpace_not_isAffineFlat`,
  `Papers.arxiv_2509_06748.Affine.Pointwise.curvedTwoSpace_infinitesimalTorsion_ne_zero`,
  `Papers.arxiv_2509_06748.Affine.Pointwise.curvedTwoSpace_infinitesimalRiemann_ne_zero`: concrete
  2-dimensional smooth curved pointwise affine space with simultaneously non-vanishing torsion and
  affine Riemann curvature, together with intended-domain satisfaction of the Section 8–9 theorems.
* `Papers.arxiv_2509_06748.Affine.Pointwise.expOneSpace`: 1-dimensional exponential curved
  pointwise affine space.
* Compiling counterexamples on genuine carriers for every discrepancy recorded in
  `README.md#formalization-notes`:
  * `erratum_discreteCumulativeCurvature_zero_right_ne_zero` (line 928);
  * `erratum_infinitesimalCumulativeCurvature_not_additive_right` (lines 958–960);
  * `erratum_completeVecDeriv_not_additive`, `erratum_completeVecDeriv_not_smul` (lines
    1151–1153, 1279–1281);
  * `erratum_lem29_counterexample` (Lemma `\label{lem:29}`, lines 1358–1364);
  * `erratum_cor40_counterexample`, `erratum_cor40_1_counterexample`,
    `erratum_prop94_counterexample` (`\ref{eq:c40}`, `\ref{eq:c40-1}`, `\ref{eq:cuvf}`,
    `\ref{eq:p41}`, lines 1507, 1538, 1694, 1703–1722);
  * `erratum_gradient_nonexistence` (Section 9.1, lines 1569–1578);
  * `erratum_koszul_nonunique` (Section 9.6, lines 1814–1817).

## Source correspondence (`arXiv:2509.06748`)

* Section 2 (lines 414–418): `AffineAction.PointVectorSpace`,
  `AffineAction.pointVectorLinearEquiv`.
* Intended-domain inhabitation and errata witnesses for Sections 4–9: `curvedTwoSpace`,
  `expOneSpace`, and the `erratum_*` theorems.

## Formalization Notes

See `README.md#formalization-notes` for full documentation of each verified discrepancy
witnessed here.
-/

@[expose] public section

namespace Papers.arxiv_2509_06748.Affine.Pointwise

open Filter
open scoped Topology RealInnerProductSpace

/-! ### Section 2: Transported vector space $\vec{A}$ on `A` -/

section PointVectorSpace

variable {K V A : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Copy of `A` equipped with the vector space structure transported from `V` along
`α.pointVectorEquiv p : A ≃ V`. -/
def AffineAction.PointVectorSpace (_α : AffineAction K V A) (_p : A) : Type _ := A

/-- Transported `AddCommGroup` structure on `α.PointVectorSpace p` along `α.pointVectorEquiv p`. -/
noncomputable instance AffineAction.instAddCommGroupPointVectorSpace
    (α : AffineAction K V A) (p : A) : AddCommGroup (α.PointVectorSpace p) :=
  (α.pointVectorEquiv p).addCommGroup

/-- Additive isomorphism `α.PointVectorSpace p ≃+ V` induced by `α.pointVectorEquiv p`. -/
noncomputable def AffineAction.pointVectorAddEquiv (α : AffineAction K V A) (p : A) :
    α.PointVectorSpace p ≃+ V :=
  (α.pointVectorEquiv p).addEquiv

/-- Transported `K`-module structure on `α.PointVectorSpace p` along `α.pointVectorAddEquiv p`. -/
noncomputable instance AffineAction.instModulePointVectorSpace
    (α : AffineAction K V A) (p : A) : Module K (α.PointVectorSpace p) :=
  (α.pointVectorAddEquiv p).module K

/-- The point-based vectorization `α.pointVectorEquiv p` upgraded to a `K`-linear isomorphism
`α.PointVectorSpace p ≃ₗ[K] V`. -/
noncomputable def AffineAction.pointVectorLinearEquiv (α : AffineAction K V A) (p : A) :
    α.PointVectorSpace p ≃ₗ[K] V :=
  (α.pointVectorAddEquiv p).linearEquiv K

@[simp]
theorem AffineAction.pointVectorLinearEquiv_apply (α : AffineAction K V A) (p q : A) :
    α.pointVectorLinearEquiv p q = α.pointVectorEquiv p q := rfl

end PointVectorSpace

/-! ### Concrete curved 1D and 2D pointwise affine spaces -/

section ConcreteModels

/-- A 1-dimensional curved normed pointwise affine space on `ℝ` with local frame
`v ↦ Real.exp x * v`. -/
noncomputable def expOneSpace : NormedPointwiseAffineSpace ℝ ℝ ℝ ℝ where
  cframe x :=
    { toFun := fun v ↦ Real.exp x * v
      invFun := fun w ↦ Real.exp (-x) * w
      left_inv := fun v ↦ by
        dsimp only
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      right_inv := fun w ↦ by
        dsimp only
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      map_add' := fun u v ↦ mul_add _ _ _
      map_smul' := fun c v ↦ by simp only [smul_eq_mul, RingHom.id_apply]; ring
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }

@[simp]
theorem expOneSpace_cframe_apply (x v : ℝ) :
    expOneSpace.cframe x v = Real.exp x * v := rfl

@[simp]
theorem expOneSpace_cframe_symm_apply (x w : ℝ) :
    (expOneSpace.cframe x).symm w = Real.exp (-x) * w := rfl

@[simp]
theorem expOneSpace_step (x u : ℝ) :
    expOneSpace.toPointwiseAffineSpace.step x u = Real.exp x * u + x := rfl

theorem expOneSpace_transition (x y v : ℝ) :
    expOneSpace.toPointwiseAffineSpace.transition x y v = Real.exp (y - x) * v := by
  rw [PointwiseAffineSpace.transition_apply,
    NormedPointwiseAffineSpace.toPointwiseAffineSpace_frame_apply,
    NormedPointwiseAffineSpace.toPointwiseAffineSpace_frame_symm_apply,
    expOneSpace_cframe_apply, expOneSpace_cframe_symm_apply, ← mul_assoc, ← Real.exp_add,
    neg_add_eq_sub]

/-- Explicit pseudo-derivative on `expOneSpace`: `Δ_u v(x) = (exp x * u) * v`. -/
theorem expOneSpace_hasPseudoDerivAt (u v x : ℝ) :
    expOneSpace.toPointwiseAffineSpace.HasPseudoDerivAt u v x (Real.exp x * u * v) := by
  rw [PointwiseAffineSpace.hasPseudoDerivAt_iff_hasDerivAt]
  have hfn : (fun τ : ℝ ↦ expOneSpace.toPointwiseAffineSpace.dissociation (τ • u) v x) =
      fun τ : ℝ ↦ (Real.exp (τ * (Real.exp x * u)) - 1) * v := by
    ext τ
    rw [PointwiseAffineSpace.dissociation_eq_transition_sub, expOneSpace_step,
      expOneSpace_transition]
    simp only [smul_eq_mul]
    ring_nf
  rw [hfn]
  have harg : HasDerivAt (fun τ : ℝ ↦ τ * (Real.exp x * u)) (Real.exp x * u) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (Real.exp x * u)
  have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (τ * (Real.exp x * u)) - 1)
      (Real.exp x * u) 0 := by
    simpa using harg.exp.sub_const (1 : ℝ)
  simpa [mul_assoc] using hexp.mul_const v

theorem expOneSpace_pseudoDeriv (u v x : ℝ) :
    expOneSpace.toPointwiseAffineSpace.pseudoDeriv u v x = Real.exp x * u * v :=
  (expOneSpace_hasPseudoDerivAt u v x).pseudoDeriv_eq

/-- `expOneSpace` is differentiable everywhere. -/
theorem expOneSpace_isDifferentiable :
    expOneSpace.toPointwiseAffineSpace.IsDifferentiable :=
  PointwiseAffineSpace.isDifferentiable_of_additive_left
    (fun x u v ↦ ⟨_, expOneSpace_hasPseudoDerivAt u v x⟩)
    (fun x u₁ u₂ v ↦ by simp only [expOneSpace_pseudoDeriv]; ring)

/-- A 2-dimensional curved normed pointwise affine space on `Fin 2 → ℝ` with frame
`![v 0 + p 0 * v 1, Real.exp (p 1) * v 1]`. It is smooth, differentiable, non-flat, and has
simultaneously non-vanishing torsion and affine Riemann curvature at `0`. -/
noncomputable def curvedTwoSpace :
    NormedPointwiseAffineSpace ℝ (Fin 2 → ℝ) (Fin 2 → ℝ) (Fin 2 → ℝ) where
  cframe p :=
    { toFun := fun v ↦ ![v 0 + p 0 * v 1, Real.exp (p 1) * v 1]
      invFun := fun w ↦ ![w 0 - p 0 * Real.exp (-p 1) * w 1, Real.exp (-p 1) * w 1]
      left_inv := fun v ↦ by
        ext i
        fin_cases i
        · dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          have h : Real.exp (-p 1) * Real.exp (p 1) = 1 := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          calc
            v 0 + p 0 * v 1 - p 0 * Real.exp (-p 1) * (Real.exp (p 1) * v 1)
                = v 0 + p 0 * v 1 - p 0 * (Real.exp (-p 1) * Real.exp (p 1)) * v 1 := by ring
            _ = v 0 := by rw [h]; ring
        · change Real.exp (-p 1) * (Real.exp (p 1) * v 1) = v 1
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      right_inv := fun w ↦ by
        ext i
        fin_cases i
        · change (w 0 - p 0 * Real.exp (-p 1) * w 1) + p 0 * (Real.exp (-p 1) * w 1) = w 0
          ring
        · change Real.exp (p 1) * (Real.exp (-p 1) * w 1) = w 1
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      map_add' := fun u v ↦ by
        ext i; fin_cases i <;> simp [mul_add, add_assoc, add_left_comm]
      map_smul' := fun c v ↦ by
        ext i; fin_cases i <;> (simp [smul_eq_mul]; ring)
      continuous_toFun := by
        refine continuous_pi fun i ↦ ?_
        fin_cases i
        · exact (continuous_apply 0).add (continuous_const.mul (continuous_apply 1))
        · exact continuous_const.mul (continuous_apply 1)
      continuous_invFun := by
        refine continuous_pi fun i ↦ ?_
        fin_cases i
        · exact (continuous_apply 0).sub (continuous_const.mul (continuous_apply 1))
        · exact continuous_const.mul (continuous_apply 1) }

@[simp]
theorem curvedTwoSpace_cframe_apply (p v : Fin 2 → ℝ) :
    curvedTwoSpace.cframe p v = ![v 0 + p 0 * v 1, Real.exp (p 1) * v 1] := rfl

@[simp]
theorem curvedTwoSpace_cframe_symm_apply (p w : Fin 2 → ℝ) :
    (curvedTwoSpace.cframe p).symm w =
      ![w 0 - p 0 * Real.exp (-p 1) * w 1, Real.exp (-p 1) * w 1] := rfl

theorem curvedTwoSpace_frame_zero (v : Fin 2 → ℝ) :
    curvedTwoSpace.toPointwiseAffineSpace.frame 0 v = v := by
  ext i
  fin_cases i
  · change v 0 + (0 : Fin 2 → ℝ) 0 * v 1 = v 0; simp
  · change Real.exp ((0 : Fin 2 → ℝ) 1) * v 1 = v 1; simp

theorem curvedTwoSpace_step (p u : Fin 2 → ℝ) :
    curvedTwoSpace.toPointwiseAffineSpace.step p u =
      ![u 0 + p 0 * u 1 + p 0, Real.exp (p 1) * u 1 + p 1] := by
  rw [PointwiseAffineSpace.step_def,
    NormedPointwiseAffineSpace.toPointwiseAffineSpace_frame_apply, curvedTwoSpace_cframe_apply]
  ext i
  fin_cases i <;> rfl

theorem curvedTwoSpace_transition_zero_step (u v : Fin 2 → ℝ) :
    curvedTwoSpace.toPointwiseAffineSpace.transition 0
        (curvedTwoSpace.toPointwiseAffineSpace.step 0 u) v =
      ![v 0 + u 0 * v 1, Real.exp (u 1) * v 1] := by
  rw [PointwiseAffineSpace.transition_apply,
    NormedPointwiseAffineSpace.toPointwiseAffineSpace_frame_apply,
    NormedPointwiseAffineSpace.toPointwiseAffineSpace_frame_symm_apply,
    curvedTwoSpace_step, curvedTwoSpace_cframe_apply, curvedTwoSpace_cframe_symm_apply]
  ext i
  fin_cases i <;> simp

/-- Explicit pseudo-derivative formula at arbitrary `(u, v, p)` on `curvedTwoSpace`. -/
theorem curvedTwoSpace_hasPseudoDerivAt (u v p : Fin 2 → ℝ) :
    curvedTwoSpace.toPointwiseAffineSpace.HasPseudoDerivAt u v p
      ![((u 0 + p 0 * u 1) - p 0 * (Real.exp (p 1) * u 1)) * v 1,
        (Real.exp (p 1) * u 1) * v 1] := by
  rw [PointwiseAffineSpace.hasPseudoDerivAt_iff_hasDerivAt]
  let a : ℝ := u 0 + p 0 * u 1
  let b : ℝ := Real.exp (p 1) * u 1
  have hfn :
      (fun τ : ℝ ↦ curvedTwoSpace.toPointwiseAffineSpace.dissociation (τ • u) v p) =
      fun τ : ℝ ↦
        ![τ * a * v 1 - p 0 * (Real.exp (τ * b) - 1) * v 1, (Real.exp (τ * b) - 1) * v 1] := by
    ext τ i
    rw [PointwiseAffineSpace.dissociation_eq_transition_sub,
      PointwiseAffineSpace.transition_apply,
      NormedPointwiseAffineSpace.toPointwiseAffineSpace_frame_apply,
      NormedPointwiseAffineSpace.toPointwiseAffineSpace_frame_symm_apply,
      curvedTwoSpace_step, curvedTwoSpace_cframe_apply, curvedTwoSpace_cframe_symm_apply]
    fin_cases i
    · change (v 0 + (τ * u 0 + p 0 * (τ * u 1) + p 0) * v 1) -
          p 0 * Real.exp (-p 1) * (Real.exp (Real.exp (p 1) * (τ * u 1) + p 1) * v 1) - v 0 =
        τ * a * v 1 - p 0 * (Real.exp (τ * b) - 1) * v 1
      have hexp : Real.exp (-p 1) * Real.exp (Real.exp (p 1) * (τ * u 1) + p 1) =
          Real.exp (τ * b) := by
        rw [← Real.exp_add]
        congr 1
        simp only [b]
        ring
      calc
        v 0 + (τ * u 0 + p 0 * (τ * u 1) + p 0) * v 1 -
            p 0 * Real.exp (-p 1) * (Real.exp (Real.exp (p 1) * (τ * u 1) + p 1) * v 1) - v 0
            = τ * a * v 1 - p 0 * (Real.exp (-p 1) *
                Real.exp (Real.exp (p 1) * (τ * u 1) + p 1) - 1) * v 1 := by
              simp only [a]; ring
        _ = τ * a * v 1 - p 0 * (Real.exp (τ * b) - 1) * v 1 := by rw [hexp]
    · change Real.exp (-p 1) * (Real.exp (Real.exp (p 1) * (τ * u 1) + p 1) * v 1) - v 1 =
        (Real.exp (τ * b) - 1) * v 1
      have hexp : Real.exp (-p 1) * Real.exp (Real.exp (p 1) * (τ * u 1) + p 1) =
          Real.exp (τ * b) := by
        rw [← Real.exp_add]
        congr 1
        simp only [b]
        ring
      rw [← mul_assoc, hexp]
      ring
  rw [hfn]
  have hb : HasDerivAt (fun τ : ℝ ↦ Real.exp (τ * b) - 1) b 0 := by
    have h0 : HasDerivAt (fun τ : ℝ ↦ τ * b) b 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const b
    simpa using h0.exp.sub_const (1 : ℝ)
  have hcomp0 : HasDerivAt
      (fun τ : ℝ ↦ τ * a * v 1 - p 0 * (Real.exp (τ * b) - 1) * v 1)
      ((a - p 0 * b) * v 1) 0 := by
    have ha' : HasDerivAt (fun τ : ℝ ↦ τ * a * v 1) (a * v 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).mul_const (v 1)
    have hb' : HasDerivAt (fun τ : ℝ ↦ p 0 * (Real.exp (τ * b) - 1) * v 1)
        (p 0 * b * v 1) 0 := by
      simpa [mul_assoc] using (hb.const_mul (p 0)).mul_const (v 1)
    convert (ha'.sub hb') using 1
    ring
  have hcomp1 : HasDerivAt (fun τ : ℝ ↦ (Real.exp (τ * b) - 1) * v 1) (b * v 1) 0 := by
    simpa using hb.mul_const (v 1)
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [a, b] using hcomp0
  · simpa [b] using hcomp1

theorem curvedTwoSpace_pseudoDeriv (u v p : Fin 2 → ℝ) :
    curvedTwoSpace.toPointwiseAffineSpace.pseudoDeriv u v p =
      ![((u 0 + p 0 * u 1) - p 0 * (Real.exp (p 1) * u 1)) * v 1,
        (Real.exp (p 1) * u 1) * v 1] :=
  (curvedTwoSpace_hasPseudoDerivAt u v p).pseudoDeriv_eq

@[simp]
theorem curvedTwoSpace_pseudoDeriv_zero (u v : Fin 2 → ℝ) :
    curvedTwoSpace.toPointwiseAffineSpace.pseudoDeriv u v 0 = ![u 0 * v 1, u 1 * v 1] := by
  simp [curvedTwoSpace_pseudoDeriv]

/-- `curvedTwoSpace` is differentiable everywhere (and hence twice differentiable). -/
theorem curvedTwoSpace_isDifferentiable :
    curvedTwoSpace.toPointwiseAffineSpace.IsDifferentiable :=
  PointwiseAffineSpace.isDifferentiable_of_additive_left
    (fun p u v ↦ ⟨_, curvedTwoSpace_hasPseudoDerivAt u v p⟩)
    (fun p u₁ u₂ v ↦ by
      ext i; fin_cases i <;> simp [curvedTwoSpace_pseudoDeriv] <;> ring)

theorem curvedTwoSpace_isTwiceDifferentiable :
    curvedTwoSpace.toPointwiseAffineSpace.IsTwiceDifferentiable :=
  curvedTwoSpace_isDifferentiable.isTwiceDifferentiable

/-- `curvedTwoSpace` is not affine flat. -/
theorem curvedTwoSpace_not_isAffineFlat :
    ¬ curvedTwoSpace.toPointwiseAffineSpace.IsAffineFlat := by
  intro hflat
  have h := congrFun (hflat ![1, 0] ![0, 0] ![0, 1]) 0
  change (curvedTwoSpace.cframe ![1, 0]) ![0, 1] 0 =
    (curvedTwoSpace.cframe ![0, 0]) ![0, 1] 0 at h
  simp only [curvedTwoSpace_cframe_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  norm_num at h

/-- `curvedTwoSpace` has nonzero infinitesimal torsion at `0`: `T_{e₀, e₁}(0) = e₀ ≠ 0`. -/
theorem curvedTwoSpace_infinitesimalTorsion_ne_zero :
    curvedTwoSpace.toPointwiseAffineSpace.infinitesimalTorsion ![1, 0] ![0, 1] 0 ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [PointwiseAffineSpace.infinitesimalTorsion_def] at h0

/-- `curvedTwoSpace` has nonzero discrete torsion at `0`. -/
theorem curvedTwoSpace_discreteTorsion_ne_zero :
    curvedTwoSpace.toPointwiseAffineSpace.discreteTorsion ![1, 0] ![0, 1] 0 ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp only [PointwiseAffineSpace.discreteTorsion_def,
    PointwiseAffineSpace.dissociation_eq_transition_sub, curvedTwoSpace_transition_zero_step,
    Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
  norm_num at h0

/-- `curvedTwoSpace` has nonzero infinitesimal affine Riemann curvature at `0`:
`R_{e₀, e₁, e₁}(0) = e₀ ≠ 0`. -/
theorem curvedTwoSpace_infinitesimalRiemann_ne_zero :
    curvedTwoSpace.toPointwiseAffineSpace.infinitesimalRiemann ![1, 0] ![0, 1] ![0, 1] 0 ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [PointwiseAffineSpace.infinitesimalRiemann_def,
    PointwiseAffineSpace.secondPseudoDeriv_def] at h0

/-- `curvedTwoSpace` has nonzero infinitesimal cumulative curvature at `0`. -/
theorem curvedTwoSpace_infinitesimalCumulativeCurvature_ne_zero :
    curvedTwoSpace.toPointwiseAffineSpace.infinitesimalCumulativeCurvature
      ![1, 0] ![0, 1] ![0, 1] 0 ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [PointwiseAffineSpace.infinitesimalCumulativeCurvature_def,
    PointwiseAffineSpace.infinitesimalTorsion_def, PointwiseAffineSpace.infinitesimalRiemann_def,
    PointwiseAffineSpace.secondPseudoDeriv_def] at h0

/-- Inhabitation of covariant derivative decomposition on the curved non-torsion-free space
`curvedTwoSpace`: for the identity vector field `vField x := x`,
`triangledown_u vField 0 = u + Δ_u 0(0) = u`. -/
theorem curvedTwoSpace_reducedOnVecDeriv_id (u : Fin 2 → ℝ) :
    reducedOnVecDeriv curvedTwoSpace.toPointwiseAffineSpace u id 0 = u := by
  have hv : HasPlainOnVecDerivAt ℝ u id 0 u := by
    rw [hasPlainOnVecDerivAt_iff_hasDerivAt]
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add (0 : Fin 2 → ℝ)
  have h := curvedTwoSpace.reducedOnVecDeriv_eq_plainOnVecDeriv_add_pseudoDeriv
    (fun w ↦
      (curvedTwoSpace_isDifferentiable.hasPseudoDerivAt u w 0).tendsto_dissociation_zero_within)
    ⟨u, hv⟩ (curvedTwoSpace_isDifferentiable.1 0 u 0)
  simpa [hv.plainOnVecDeriv_eq] using h

/-- Concrete nonconstant affine geodesic on the curved space `curvedTwoSpace`: with interval
`(-1, 1)`, `γ y = ![Real.log ((1 + y.1) / (1 - y.1)), 0]`, and strictly monotone
`ξ x = (Real.exp x - 1) / (Real.exp x + 1)`, the reparametrized curve satisfies
`(γ ∘ ξ) x = ![x, 0]` and `IsAffineGeodesic curvedTwoSpace.toPointwiseAffineSpace γ ξ`. -/
theorem curvedTwoSpace_isAffineGeodesic_example :
    let γ : Set.Ioo (-1 : ℝ) (1 : ℝ) → Fin 2 → ℝ :=
      fun y ↦ ![Real.log ((1 + y.1) / (1 - y.1)), 0]
    let ξ : ℝ → Set.Ioo (-1 : ℝ) (1 : ℝ) := fun x ↦
      ⟨(Real.exp x - 1) / (Real.exp x + 1), by
        have hpos : (0 : ℝ) < Real.exp x + 1 := by positivity
        refine ⟨?_, ?_⟩
        · rw [lt_div_iff₀ hpos]
          linarith [Real.exp_pos x]
        · rw [div_lt_one hpos]
          linarith⟩
    IsAffineGeodesic curvedTwoSpace.toPointwiseAffineSpace γ ξ := by
  intro γ ξ
  have hξ_mono : StrictMono ξ := by
    intro a b hab
    change (Real.exp a - 1) / (Real.exp a + 1) < (Real.exp b - 1) / (Real.exp b + 1)
    have ha : (0 : ℝ) < Real.exp a + 1 := by positivity
    have hb : (0 : ℝ) < Real.exp b + 1 := by positivity
    rw [div_lt_div_iff₀ ha hb]
    have hexp : Real.exp a < Real.exp b := Real.exp_lt_exp.mpr hab
    nlinarith
  have hcomp : ∀ x : ℝ, (γ ∘ ξ) x = ![x, 0] := by
    intro x
    have hpos : (0 : ℝ) < Real.exp x + 1 := by positivity
    have h1 : 1 + (Real.exp x - 1) / (Real.exp x + 1) = (2 * Real.exp x) / (Real.exp x + 1) := by
      field_simp [hpos.ne']
      ring
    have h2 : 1 - (Real.exp x - 1) / (Real.exp x + 1) = 2 / (Real.exp x + 1) := by
      field_simp [hpos.ne']
      ring
    have hratio : (1 + (ξ x).1) / (1 - (ξ x).1) = Real.exp x := by
      change (1 + (Real.exp x - 1) / (Real.exp x + 1)) /
          (1 - (Real.exp x - 1) / (Real.exp x + 1)) = Real.exp x
      rw [h1, h2]
      field_simp [hpos.ne']
    ext i
    fin_cases i
    · simp only [Function.comp_apply, γ]
      change Real.log ((1 + (ξ x).1) / (1 - (ξ x).1)) = x
      rw [hratio, Real.log_exp]
    · simp [γ]
  refine ⟨hξ_mono, ![1, 0], fun x ↦ ?_⟩
  rw [hasCompletePointOnVecDerivAt_iff_hasDerivAt]
  have hfn :
      (fun τ : ℝ ↦
        (curvedTwoSpace.toPointwiseAffineSpace.frame ((γ ∘ ξ) x)).symm
          ((γ ∘ ξ) (x + τ • 1) -ᵥ (γ ∘ ξ) x)) =
      fun τ : ℝ ↦ τ • ![1, 0] := by
    ext τ i
    rw [hcomp (x + τ • 1), hcomp x]
    change (curvedTwoSpace.cframe ![x, 0]).symm (![x + τ * 1, 0] - ![x, 0]) i = (τ • ![1, 0]) i
    have hvsub : (![x + τ * 1, 0] - ![x, 0] : Fin 2 → ℝ) = ![τ, 0] := by
      ext j; fin_cases j <;> simp
    rw [hvsub]
    fin_cases i
    · change (τ - x * Real.exp (-0) * 0) = τ * 1; simp
    · change Real.exp (-0) * 0 = τ * 0; simp
  rw [hfn]
  have hd : HasDerivAt (fun τ : ℝ ↦ τ • (![1, 0] : Fin 2 → ℝ)) ![1, 0] 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (![1, 0] : Fin 2 → ℝ)
  exact hd

/-- `curvedTwoSpace` admits a genuine curved Koszul connection `(∇_u v)` satisfying the Koszul
axioms on directionally differentiable fields. -/
theorem curvedTwoSpace_isKoszulConnection :
    IsKoszulConnection (reducedVecDerivAlong curvedTwoSpace.toPointwiseAffineSpace)
      (plainDerivAlong curvedTwoSpace.toPointwiseAffineSpace)
      (fun ϕ ↦ ∀ (p u : Fin 2 → ℝ),
        ∃ d : ℝ, HasPlainDerivAt curvedTwoSpace.toPointwiseAffineSpace u ϕ p d)
      (fun vField ↦
        (∀ (p u : Fin 2 → ℝ),
          ∃ d : Fin 2 → ℝ,
            HasReducedVecDerivAt curvedTwoSpace.toPointwiseAffineSpace u vField p d) ∧
        (∀ (p u₁ u₂ : Fin 2 → ℝ),
          reducedVecDeriv curvedTwoSpace.toPointwiseAffineSpace (u₁ + u₂) vField p =
            reducedVecDeriv curvedTwoSpace.toPointwiseAffineSpace u₁ vField p +
              reducedVecDeriv curvedTwoSpace.toPointwiseAffineSpace u₂ vField p)) :=
  reducedVecDerivAlong_isKoszulConnection curvedTwoSpace.toPointwiseAffineSpace

end ConcreteModels

/-! ### Compiling counterexamples for `README.md#formalization-notes` -/

section ErrataWitnesses

/-- Counterexample showing `\mathrm{C}_{uv0}(p) = 0` and `\vec{\mathrm{C}}_{uv0}(p) = 0` fail on
`curvedTwoSpace`, because `\mathrm{C}_{uv0}(0) = \mathrm{T}_{uv}(0) ≠ 0`. -/
theorem erratum_discreteCumulativeCurvature_zero_right_ne_zero :
    curvedTwoSpace.toPointwiseAffineSpace.discreteCumulativeCurvature ![1, 0] ![0, 1] 0 0 ≠ 0 ∧
      curvedTwoSpace.toPointwiseAffineSpace.transDiscreteCumulativeCurvature
        ![1, 0] ![0, 1] 0 0 ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [PointwiseAffineSpace.discreteCumulativeCurvature_zero_right]
    exact curvedTwoSpace_discreteTorsion_ne_zero
  · rw [PointwiseAffineSpace.transDiscreteCumulativeCurvature_zero_right,
      PointwiseAffineSpace.transDiscreteTorsion_def, curvedTwoSpace_frame_zero]
    exact curvedTwoSpace_discreteTorsion_ne_zero

/-- Counterexample showing `w ↦ C_{uvw}(p)` is not additive (nor linear) in `w` when
`T_{uv}(p) ≠ 0`. -/
theorem erratum_infinitesimalCumulativeCurvature_not_additive_right :
    curvedTwoSpace.toPointwiseAffineSpace.infinitesimalCumulativeCurvature
        ![1, 0] ![0, 1] (0 + 0) 0 ≠
      curvedTwoSpace.toPointwiseAffineSpace.infinitesimalCumulativeCurvature ![1, 0] ![0, 1] 0 0 +
        curvedTwoSpace.toPointwiseAffineSpace.infinitesimalCumulativeCurvature
          ![1, 0] ![0, 1] 0 0 := by
  intro h
  simp only [add_zero, PointwiseAffineSpace.infinitesimalCumulativeCurvature_zero_right] at h
  exact curvedTwoSpace_infinitesimalTorsion_ne_zero (add_eq_left.mp h.symm)

private lemma expOneSpace_completeVecDeriv_one_add_id :
    completeVecDeriv (PointwiseAffineSpace.canonical ℝ ℝ) expOneSpace.toPointwiseAffineSpace
      1 (fun x : ℝ ↦ (1 : ℝ) + x) 0 = 2 := by
  have hfn :
      (fun τ : ℝ ↦ completeVecDiff (PointwiseAffineSpace.canonical ℝ ℝ)
        expOneSpace.toPointwiseAffineSpace (τ • 1) (fun x : ℝ ↦ (1 : ℝ) + x) 0) =
      fun τ : ℝ ↦ Real.exp τ * (1 + τ) - 1 := by
    ext τ
    rw [completeVecDiff_def, PointwiseAffineSpace.canonical_step_eq_add]
    simp only [smul_eq_mul, mul_one, zero_add, add_zero]
    rw [expOneSpace_transition, add_comm 1 τ, add_sub_cancel_right]
  have hd : HasDerivAt (fun τ : ℝ ↦ Real.exp τ * (1 + τ) - 1) 2 0 := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ Real.exp τ) 1 0 := by simpa using Real.hasDerivAt_exp 0
    have h2 : HasDerivAt (fun τ : ℝ ↦ 1 + τ) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
    convert ((h1.mul h2).sub_const (1 : ℝ)) using 1
    norm_num
  rw [completeVecDeriv_def, hfn, hd.deriv]

private lemma expOneSpace_completeVecDeriv_const_one :
    completeVecDeriv (PointwiseAffineSpace.canonical ℝ ℝ) expOneSpace.toPointwiseAffineSpace
      1 (fun _ : ℝ ↦ (1 : ℝ)) 0 = 0 := by
  have hfn :
      (fun τ : ℝ ↦ completeVecDiff (PointwiseAffineSpace.canonical ℝ ℝ)
        expOneSpace.toPointwiseAffineSpace (τ • 1) (fun _ : ℝ ↦ (1 : ℝ)) 0) =
      fun _ : ℝ ↦ (0 : ℝ) := by
    ext τ; simp [completeVecDiff_def]
  rw [completeVecDeriv_def, hfn, deriv_const]

private lemma expOneSpace_completeVecDeriv_id :
    completeVecDeriv (PointwiseAffineSpace.canonical ℝ ℝ) expOneSpace.toPointwiseAffineSpace
      1 (id : ℝ → ℝ) 0 = 1 := by
  have hfn :
      (fun τ : ℝ ↦ completeVecDiff (PointwiseAffineSpace.canonical ℝ ℝ)
        expOneSpace.toPointwiseAffineSpace (τ • 1) (id : ℝ → ℝ) 0) =
      fun τ : ℝ ↦ Real.exp τ * τ := by
    ext τ
    rw [completeVecDiff_def, PointwiseAffineSpace.canonical_step_eq_add]
    simp only [smul_eq_mul, mul_one, zero_add, id_eq, sub_zero]
    rw [expOneSpace_transition, sub_zero]
  have hd : HasDerivAt (fun τ : ℝ ↦ Real.exp τ * τ) 1 0 := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ Real.exp τ) 1 0 := by simpa using Real.hasDerivAt_exp 0
    have h2 : HasDerivAt (fun τ : ℝ ↦ τ) 1 0 := hasDerivAt_id 0
    convert (h1.mul h2) using 1
    norm_num
  rw [completeVecDeriv_def, hfn, hd.deriv]

/-- Counterexample showing `\overline{\nabla}_u \boldsymbol{v}` is not additive in
`\boldsymbol{v}` for the curved target `expOneSpace`. -/
theorem erratum_completeVecDeriv_not_additive :
    completeVecDeriv (PointwiseAffineSpace.canonical ℝ ℝ) expOneSpace.toPointwiseAffineSpace
        1 ((fun _ : ℝ ↦ (1 : ℝ)) + (id : ℝ → ℝ)) 0 ≠
      completeVecDeriv (PointwiseAffineSpace.canonical ℝ ℝ) expOneSpace.toPointwiseAffineSpace
          1 (fun _ : ℝ ↦ (1 : ℝ)) 0 +
        completeVecDeriv (PointwiseAffineSpace.canonical ℝ ℝ) expOneSpace.toPointwiseAffineSpace
          1 (id : ℝ → ℝ) 0 := by
  have hsum : ((fun _ : ℝ ↦ (1 : ℝ)) + (id : ℝ → ℝ)) = fun x : ℝ ↦ (1 : ℝ) + x := rfl
  rw [hsum, expOneSpace_completeVecDeriv_one_add_id, expOneSpace_completeVecDeriv_const_one,
    expOneSpace_completeVecDeriv_id]
  norm_num

/-- Counterexample showing `\overline{\nabla}_u \boldsymbol{v}` is not `ℝ`-homogeneous in
`\boldsymbol{v}` for the curved target `expOneSpace`. -/
theorem erratum_completeVecDeriv_not_smul :
    completeVecDeriv (PointwiseAffineSpace.canonical ℝ ℝ) expOneSpace.toPointwiseAffineSpace
        1 ((2 : ℝ) • fun x : ℝ ↦ (1 : ℝ) + x) 0 ≠
      (2 : ℝ) • completeVecDeriv (PointwiseAffineSpace.canonical ℝ ℝ)
        expOneSpace.toPointwiseAffineSpace 1 (fun x : ℝ ↦ (1 : ℝ) + x) 0 := by
  have hfn :
      (fun τ : ℝ ↦ completeVecDiff (PointwiseAffineSpace.canonical ℝ ℝ)
        expOneSpace.toPointwiseAffineSpace (τ • 1) ((2 : ℝ) • fun x : ℝ ↦ (1 : ℝ) + x) 0) =
      fun τ : ℝ ↦ Real.exp (2 * τ) * (2 + 2 * τ) - 2 := by
    ext τ
    simp only [completeVecDiff_def, Pi.smul_apply, smul_eq_mul, mul_one,
      PointwiseAffineSpace.canonical_step_eq_add, zero_add, expOneSpace_transition]
    ring_nf
  have hd : HasDerivAt (fun τ : ℝ ↦ Real.exp (2 * τ) * (2 + 2 * τ) - 2) 6 0 := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ Real.exp (2 * τ)) 2 0 := by
      have hm : HasDerivAt (fun τ : ℝ ↦ 2 * τ) 2 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
      simpa using hm.exp
    have h2 : HasDerivAt (fun τ : ℝ ↦ 2 + 2 * τ) 2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).const_add (2 : ℝ)
    have hprod := (h1.mul h2).sub_const (2 : ℝ)
    convert hprod using 1
    norm_num
  rw [completeVecDeriv_def, hfn, hd.deriv, expOneSpace_completeVecDeriv_one_add_id]
  norm_num

/-- Counterexample showing parallel-transport continuity fails without directional continuity of
`vField`, even on the flat differentiable space `PointwiseAffineSpace.canonical ℝ ℝ`. -/
theorem erratum_lem29_counterexample :
    let S := PointwiseAffineSpace.canonical ℝ ℝ
    let vField : ℝ → ℝ := fun x ↦ if x = 0 then 0 else 1
    S.IsDifferentiable ∧
      ¬ Tendsto (fun τ : ℝ ↦ S.transition 0 (S.step 0 (τ • (1 : ℝ)))
          (vField (S.step 0 (τ • (1 : ℝ))))) (𝓝[≠] 0) (𝓝 (vField 0)) := by
  refine ⟨PointwiseAffineSpace.isDifferentiable_canonical, fun hlim ↦ ?_⟩
  have heq : (fun τ : ℝ ↦ (PointwiseAffineSpace.canonical ℝ ℝ).transition 0
      ((PointwiseAffineSpace.canonical ℝ ℝ).step 0 (τ • (1 : ℝ)))
      (if (PointwiseAffineSpace.canonical ℝ ℝ).step 0 (τ • (1 : ℝ)) = 0 then (0 : ℝ) else 1)) =ᶠ[
        𝓝[≠] 0]
      fun _ : ℝ ↦ (1 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hτ' : τ ≠ 0 := hτ
    simp [hτ']
  have h1 : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using hlim.congr' heq
  exact one_ne_zero (tendsto_nhds_unique h1 tendsto_const_nhds).symm

/-- Counterexample showing `δ_u(φ(v))(p) ≠ φ(p)(∇_u v(p)) + (δ_u φ(p))(v(p))` on curved
spaces: on `expOneSpace` with `φ _ = id`, `vField _ = 1`, `u = 1`, `p = 0`, the left-hand side is
`0` while the right-hand side is `1`. -/
theorem erratum_cor40_counterexample :
    let SA := expOneSpace.toPointwiseAffineSpace
    let φ : ℝ → StrongDual ℝ ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let vField : ℝ → ℝ := fun _ ↦ 1
    plainDeriv SA (1 : ℝ) (fun q ↦ φ q (vField q)) 0 ≠
      (φ 0) (reducedVecDeriv SA (1 : ℝ) vField 0) + (plainDeriv SA (1 : ℝ) φ 0) (vField 0) := by
  intro SA φ vField
  have hv_red : reducedVecDeriv SA (1 : ℝ) vField 0 = 1 := by
    have h := expOneSpace.reducedVecDeriv_eq_plainDeriv_add_pseudoDeriv
      (fun w ↦
        (expOneSpace_isDifferentiable.hasPseudoDerivAt 1 w 0).tendsto_dissociation_zero_within)
      ⟨0, hasPlainDerivAt_const SA (1 : ℝ) (1 : ℝ) 0⟩
      ⟨1, by simpa using expOneSpace_hasPseudoDerivAt 1 1 0⟩
    simpa [SA, vField, expOneSpace_pseudoDeriv] using h
  have hlhs : plainDeriv SA (1 : ℝ) (fun q ↦ φ q (vField q)) 0 = 0 := by
    simp [φ, vField]
  have hrhs_phi : plainDeriv SA (1 : ℝ) φ 0 = 0 :=
    plainDeriv_const SA 1 (ContinuousLinearMap.id ℝ ℝ) 0
  rw [hlhs, hv_red, hrhs_phi]
  simp [φ, vField]

/-- Counterexample showing `∂_u(φ(v))(x) ≠ φ(x)(triangledown_u v(x)) + (∂_u φ(x))(v(x))` on
curved spaces: on `expOneSpace` at `x = 0` with `u = 1`, `0 ≠ 1`. -/
theorem erratum_cor40_1_counterexample :
    let SA := expOneSpace.toPointwiseAffineSpace
    let φ : ℝ → StrongDual ℝ ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let vField : ℝ → ℝ := fun _ ↦ 1
    plainOnVecDeriv ℝ (1 : ℝ) (fun x ↦ φ x (vField x)) 0 ≠
      (φ 0) (reducedOnVecDeriv SA (1 : ℝ) vField 0) +
        (plainOnVecDeriv ℝ (1 : ℝ) φ 0) (vField 0) := by
  intro SA φ vField
  have hv_red : reducedOnVecDeriv SA (1 : ℝ) vField 0 = 1 := by
    have h := expOneSpace.reducedOnVecDeriv_eq_plainOnVecDeriv_add_pseudoDeriv
      (fun w ↦
        (expOneSpace_isDifferentiable.hasPseudoDerivAt 1 w 0).tendsto_dissociation_zero_within)
      ⟨0, hasPlainOnVecDerivAt_const (1 : ℝ) (1 : ℝ) 0⟩
      ⟨1, by simpa using expOneSpace_hasPseudoDerivAt 1 1 0⟩
    simpa [SA, vField, expOneSpace_pseudoDeriv] using h
  have hlhs : plainOnVecDeriv ℝ (1 : ℝ) (fun x ↦ φ x (vField x)) 0 = 0 := by
    simp [φ, vField]
  have hrhs_phi : plainOnVecDeriv ℝ (1 : ℝ) φ 0 = 0 :=
    plainOnVecDeriv_const (1 : ℝ) (ContinuousLinearMap.id ℝ ℝ) 0
  rw [hlhs, hv_red, hrhs_phi]
  simp [φ, vField]

/-- Counterexample showing `(δ_u φ(p))(v) ≠ δ_u(φ(v))(p) - φ(p)(Δ_u v(p))` for constant
`vField _ = 1` on `expOneSpace`, where `0 ≠ -1`. -/
theorem erratum_prop94_counterexample :
    let SA := expOneSpace.toPointwiseAffineSpace
    let φ : ℝ → StrongDual ℝ ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    (plainDeriv SA (1 : ℝ) φ 0) (1 : ℝ) ≠
      plainDeriv SA (1 : ℝ) (fun q ↦ φ q (1 : ℝ)) 0 -
        (φ 0) (SA.pseudoDeriv (1 : ℝ) (1 : ℝ) 0) := by
  intro SA φ
  simp [SA, φ, expOneSpace_pseudoDeriv]

/-- Counterexample showing directional differentiability in every direction does not imply
existence of a gradient vector: on `EuclideanSpace ℝ (Fin 2)` with the standard inner product,
`ϕ x = (x 0)^3 / ((x 0)^2 + (x 1)^2)` (`0` at `0`) has a directional derivative `∂_u ϕ(0)` for
every `u`, yet admits no gradient vector at `0`. -/
theorem erratum_gradient_nonexistence :
    let ϕ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      if x 0 ^ 2 + x 1 ^ 2 = 0 then 0 else x 0 ^ 3 / (x 0 ^ 2 + x 1 ^ 2)
    (∀ u : EuclideanSpace ℝ (Fin 2), ∃ d : ℝ, HasPlainOnVecDerivAt ℝ u ϕ 0 d) ∧
      ¬ ∃ g : EuclideanSpace ℝ (Fin 2), ∀ u : EuclideanSpace ℝ (Fin 2),
        ⟪g, u⟫ = plainOnVecDeriv ℝ u ϕ 0 := by
  let ϕ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    if x 0 ^ 2 + x 1 ^ 2 = 0 then 0 else x 0 ^ 3 / (x 0 ^ 2 + x 1 ^ 2)
  have hline : ∀ u : EuclideanSpace ℝ (Fin 2),
      HasPlainOnVecDerivAt ℝ u ϕ 0
        (if u 0 ^ 2 + u 1 ^ 2 = 0 then 0 else u 0 ^ 3 / (u 0 ^ 2 + u 1 ^ 2)) := by
    intro u
    rw [hasPlainOnVecDerivAt_iff_hasDerivAt]
    by_cases hu : u 0 ^ 2 + u 1 ^ 2 = 0
    · have hu0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
      have hu1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
      have hfn : (fun τ : ℝ ↦ ϕ (0 + τ • u)) = fun _ ↦ (0 : ℝ) := by
        ext τ; simp [ϕ, hu0, hu1]
      rw [ite_eq_left hu, hfn]
      exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · have hfn : (fun τ : ℝ ↦ ϕ (0 + τ • u)) =
          fun τ : ℝ ↦ τ * (u 0 ^ 3 / (u 0 ^ 2 + u 1 ^ 2)) := by
        ext τ
        by_cases hτ : τ = 0
        · subst hτ; simp [ϕ]
        · have hdenom : (τ * u 0) ^ 2 + (τ * u 1) ^ 2 ≠ 0 := by
            have : (τ * u 0) ^ 2 + (τ * u 1) ^ 2 = τ ^ 2 * (u 0 ^ 2 + u 1 ^ 2) := by ring
            rw [this]
            exact mul_ne_zero (pow_ne_zero 2 hτ) hu
          have hval : ϕ (0 + τ • u) =
              (τ * u 0) ^ 3 / ((τ * u 0) ^ 2 + (τ * u 1) ^ 2) := by
            dsimp only [ϕ]
            simp only [zero_add, PiLp.smul_apply, smul_eq_mul]
            exact ite_eq_right hdenom
          rw [hval]
          field_simp [hτ, hu]
      rw [ite_eq_right hu, hfn]
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (u 0 ^ 3 / (u 0 ^ 2 + u 1 ^ 2))
  refine ⟨fun u ↦ ⟨_, hline u⟩, ?_⟩
  rintro ⟨g, hg⟩
  let e0 : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  let e01 : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  have he0 : plainOnVecDeriv ℝ e0 ϕ 0 = 1 := by
    have h := (hline e0).plainOnVecDeriv_eq
    simpa [e0] using h
  have he1 : plainOnVecDeriv ℝ e1 ϕ 0 = 0 := by
    have h := (hline e1).plainOnVecDeriv_eq
    simpa [e1] using h
  have he01 : plainOnVecDeriv ℝ e01 ϕ 0 = 1 / 2 := by
    have h := (hline e01).plainOnVecDeriv_eq
    norm_num [e01] at h
    exact h
  have hsum : e01 = e0 + e1 := by
    ext i; fin_cases i <;> simp [e0, e1, e01]
  have hbad : ⟪g, e01⟫ = ⟪g, e0⟫ + ⟪g, e1⟫ := by
    rw [hsum, inner_add_right]
  rw [hg e01, hg e0, hg e1, he01, he0, he1] at hbad
  norm_num at hbad

/-- Counterexample showing Koszul axioms (1)–(3) alone do not uniquely determine a connection,
even on `ℝ`. -/
theorem erratum_koszul_nonunique :
    let RegK : FieldOn ℝ ℝ → Prop :=
      fun ϕ ↦ ∀ (x u : ℝ), ∃ d : ℝ, HasPlainOnVecDerivAt ℝ u ϕ x d
    let RegV : (ℝ → ℝ) → Prop := fun vField ↦
      (∀ (x u : ℝ), ∃ d : ℝ, HasPlainOnVecDerivAt ℝ u vField x d) ∧
      (∀ (x u₁ u₂ : ℝ), plainOnVecDeriv ℝ (u₁ + u₂) vField x =
        plainOnVecDeriv ℝ u₁ vField x + plainOnVecDeriv ℝ u₂ vField x)
    let conn₁ : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) := plainOnVecDerivAlong ℝ
    let conn₂ : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) :=
      fun u v x ↦ plainOnVecDerivAlong ℝ u v x + u x * v x
    IsKoszulConnection conn₁ (plainOnVecDerivAlong ℝ) RegK RegV ∧
      IsKoszulConnection conn₂ (plainOnVecDerivAlong ℝ) RegK RegV ∧
      conn₁ ≠ conn₂ := by
  intro RegK RegV conn₁ conn₂
  have hk1 : IsKoszulConnection conn₁ (plainOnVecDerivAlong ℝ) RegK RegV :=
    plainOnVecDerivAlong_isKoszulConnection
  refine ⟨hk1, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro ϕ u₁ u₂ vField hv
      ext x
      have h1 := congrFun (hk1.1 ϕ u₁ u₂ vField hv) x
      change conn₁ (ϕ • u₁ + u₂) vField x + (ϕ • u₁ + u₂) x * vField x =
        (ϕ • fun x ↦ conn₁ u₁ vField x + u₁ x * vField x) x +
          (conn₁ u₂ vField x + u₂ x * vField x)
      rw [h1]
      simp only [conn₁, Pi.add_apply, smul_eq_mul, Pi.mul_apply]
      ring
    · intro c uField v₁ v₂ hv₁ hv₂
      ext x
      have h2 := congrFun (hk1.2.1 c uField v₁ v₂ hv₁ hv₂) x
      simp only [conn₁, conn₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2 ⊢
      rw [h2]
      ring
    · intro ϕ vField hϕ hv uField
      ext x
      have h3 := congrFun (hk1.2.2 ϕ vField hϕ hv uField) x
      change conn₁ uField (ϕ • vField) x + uField x * (ϕ • vField) x =
        (ϕ • fun x ↦ conn₁ uField vField x + uField x * vField x) x +
          (plainOnVecDerivAlong ℝ uField ϕ • vField) x
      rw [h3]
      simp only [conn₁, Pi.add_apply, smul_eq_mul, Pi.mul_apply]
      ring
  · intro heq
    have h0 := congrFun (congrFun (congrFun heq (fun _ ↦ 1)) (fun _ ↦ 1)) 0
    simp [conn₁, conn₂, plainOnVecDerivAlong_def] at h0

end ErrataWitnesses

end Papers.arxiv_2509_06748.Affine.Pointwise
