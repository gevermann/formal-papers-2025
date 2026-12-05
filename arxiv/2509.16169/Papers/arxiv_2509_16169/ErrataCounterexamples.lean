module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viacheslav Goncharov, "An easier way to
   compute 2-cocycles coming from a reduction for semidirect products", arXiv:2509.16169,
   https://arxiv.org/abs/2509.16169, DOI: https://doi.org/10.1016/j.geomphys.2026.105878.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16169.CircleVirasoroBorel
public import Papers.arxiv_2509_16169.SemidirectReduction
public import TauCeti.Algebra.Lie.Heisenberg.Basic
public import TauCeti.Geometry.Manifold.VectorField.LieBracket

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Shifting-Trick Orbit Term Counterexample and Non-Vacuity Witnesses (`arXiv:2509.16169`)

This module provides:
1. A counterexample on `TauCeti.heisenberg ℝ` and `(T^*\mathbb{R}, dq \wedge dp)` to literal
   equality `c_{res} = c_{stab}` in Section 2.3.2, Theorem `\label{MainTh}`
   (`2.3.2_The_theorem.tex`, lines 7–24 & 51–66) when `\gamma_{\mathfrak{g}}` does not vanish on
   `\mathfrak{g}_{(\eta, a)}`, together with a proof that the cocycles remain cohomologous.
2. Non-vacuity witnesses on `TauCeti.heisenberg ℝ` and non-degenerate witnesses on the
   infinite-dimensional semidirect product Lie algebra `DiffBorelLieAlg`
   (`\mathfrak{h} = \mathrm{loopBorelIdeal} \neq \bot`,
   `\gamma = \mathrm{combinedCocycle}\,4\,1\,1 \neq 0`, `\eta = \mathrm{borelEta} \neq 0`,
   `a = 1`) for `stabilizerQuotientLieEquiv`, `kksSymplecticForm_orbitEquiv`,
   `residualMomentMap_isMomentMap`, and `residualCocycle_eq_stabCocycle_of_reductionDiagram`.
-/

public section

open LieModule.Cohomology Module TauCeti
open scoped Manifold ContDiff

namespace Papers.arxiv_2509_16169

/-! ### Canonical Heisenberg Setup and Symplectic Carrier `(T^*\mathbb{R}, dq \wedge dp)` -/

/-- The dual functional `\eta(A) = A_{0,2}` on `\mathfrak{heis}_3(\mathbb{R})`
(`TauCeti.heisenberg ℝ`), pairing with the central generator `heisenbergZ ℝ`. -/
@[expose] def heisEta : Dual ℝ (TauCeti.heisenberg ℝ) where
  toFun A := (A : Matrix (Fin 3) (Fin 3) ℝ) 0 2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem heisEta_apply (A : TauCeti.heisenberg ℝ) :
    heisEta A = (A : Matrix (Fin 3) (Fin 3) ℝ) 0 2 := rfl

theorem heisEta_heisenbergX : heisEta (heisenbergX ℝ) = 0 := by
  simp [heisEta_apply, coe_heisenbergX]

theorem heisEta_heisenbergY : heisEta (heisenbergY ℝ) = 0 := by
  simp [heisEta_apply, coe_heisenbergY]

theorem heisEta_heisenbergZ : heisEta (heisenbergZ ℝ) = 1 := by
  simp [heisEta_apply, coe_heisenbergZ]

/-- The central extension `2`-cocycle `\gamma_{\mathfrak{g}}(A, B) = -\eta([A, B])` on
`TauCeti.heisenberg ℝ` with trivial coefficients in `ℝ`. -/
@[expose] def heisCocycle :
    twoCocycle ℝ (TauCeti.heisenberg ℝ) (TrivialLieModule ℝ (TauCeti.heisenberg ℝ) ℝ) :=
  mkRealTwoCocycle
    { toFun := fun A ↦
        { toFun := fun B ↦ -heisEta ⁅A, B⁆
          map_add' := fun B₁ B₂ ↦ by rw [lie_add, map_add, neg_add]
          map_smul' := fun r B ↦ by simp [lie_smul] }
      map_add' := fun A₁ A₂ ↦ by
        ext B
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [add_lie, map_add, neg_add]
      map_smul' := fun r A ↦ by ext B; simp [smul_lie] }
    (fun A ↦ by simp)
    (fun A B C ↦ by
      change -heisEta ⁅A, ⁅B, C⁆⁆ = -heisEta ⁅⁅A, B⁆, C⁆ + -heisEta ⁅B, ⁅A, C⁆⁆
      rw [lie_lie_heisenberg_eq_zero, lie_lie_heisenberg_eq_zero', lie_lie_heisenberg_eq_zero',
        map_zero, neg_zero, add_zero])

theorem realTwoCochainEval_heisCocycle (A B : TauCeti.heisenberg ℝ) :
    realTwoCochainEval heisCocycle.1 A B = -heisEta ⁅A, B⁆ :=
  (TrivialLieModule.equiv ℝ (TauCeti.heisenberg ℝ) ℝ).apply_symm_apply _

theorem realTwoCochainEval_heisCocycle_eq_matrix (A B : TauCeti.heisenberg ℝ) :
    realTwoCochainEval heisCocycle.1 A B =
      -((A : Matrix (Fin 3) (Fin 3) ℝ) 0 1 * (B : Matrix (Fin 3) (Fin 3) ℝ) 1 2 -
        (B : Matrix (Fin 3) (Fin 3) ℝ) 0 1 * (A : Matrix (Fin 3) (Fin 3) ℝ) 1 2) := by
  rw [realTwoCochainEval_heisCocycle, lie_eq_smul_heisenbergZ, map_smul, heisEta_heisenbergZ,
    smul_eq_mul, mul_one]

/-- Every element of `\mathfrak{heis}_3(\mathbb{R})` lies in `\mathfrak{g}_{(\eta, 1)}`
for `heisCocycle` and `heisEta`. -/
theorem mem_heisStabilizer (v : TauCeti.heisenberg ℝ) :
    v ∈ affineCoadjointStabilizer heisCocycle heisEta 1 := by
  rw [mem_affineCoadjointStabilizer_iff]
  intro w
  rw [realTwoCochainEval_heisCocycle, one_mul, add_neg_cancel]

/-- The continuous bilinear symplectic form `\omega_0((q_1, p_1), (q_2, p_2)) = q_1 p_2 - p_1 q_2`
on `T^*\mathbb{R} = \mathbb{R} \times \mathbb{R}`. -/
@[expose] noncomputable def canonicalSymplecticBilin : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) -
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)

@[simp]
theorem canonicalSymplecticBilin_apply (v w : ℝ × ℝ) :
    canonicalSymplecticBilin v w = v.1 * w.2 - v.2 * w.1 := rfl

/-- The canonical symplectic `2`-form `\omega = dq \wedge dp` on
`T^*\mathbb{R} = \mathbb{R} \times \mathbb{R}`. -/
@[expose] noncomputable def canonicalSymplecticForm :
    SmoothTwoForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
  SmoothTwoForm.const canonicalSymplecticBilin

theorem canonicalSymplecticForm_eval₂ (m : ℝ × ℝ) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) m) :
    SmoothBundleForm.eval₂ canonicalSymplecticForm m v w =
      (NormedSpace.fromTangentSpace m v).1 * (NormedSpace.fromTangentSpace m w).2 -
        (NormedSpace.fromTangentSpace m v).2 * (NormedSpace.fromTangentSpace m w).1 :=
  SmoothTwoForm.const_apply canonicalSymplecticBilin (fun v ↦ by simp; ring) m v w

/-- `canonicalSymplecticForm` is a genuine symplectic form (closed and fiberwise nondegenerate)
on `T^*\mathbb{R} = \mathbb{R} \times \mathbb{R}`. -/
theorem canonicalSymplecticForm_isSymplectic : canonicalSymplecticForm.IsSymplectic where
  isClosed := by
    rw [canonicalSymplecticForm, SmoothTwoForm.const_eq]
    exact SmoothForm.isClosed_const _
  isNondegenerate := SmoothTwoForm.isNondegenerate_iff_separatingLeft.2 fun m v hv ↦ by
    have h1 := hv ((NormedSpace.fromTangentSpace m).symm (0, 1))
    have h2 := hv ((NormedSpace.fromTangentSpace m).symm (1, 0))
    rw [canonicalSymplecticForm_eval₂, ContinuousLinearEquiv.apply_symm_apply] at h1 h2
    simp only [mul_one, mul_zero, sub_zero, zero_sub, neg_eq_zero] at h1 h2
    apply (NormedSpace.fromTangentSpace m).injective
    rw [map_zero]
    ext <;> assumption

/-- The trivial infinitesimal Lie algebra action on
`T^*\mathbb{R} = \mathbb{R} \times \mathbb{R}`. -/
@[expose] noncomputable def zeroInfinitesimalAction
    (𝔤' : Type*) [LieRing 𝔤'] [LieAlgebra ℝ 𝔤'] :
    InfinitesimalAction 𝔤' 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) where
  toLinearMap := 0
  contMDiff_toLinearMap' _ :=
    contMDiff_vectorSpace_iff_contDiff.2 (contDiff_const (c := ((0, 0) : ℝ × ℝ)))
  toLinearMap_lie' _ _ := by
    funext x
    change ((0, 0) : ℝ × ℝ) =
      -VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ) (fun _ ↦ ((0, 0) : ℝ × ℝ))
        (fun _ ↦ ((0, 0) : ℝ × ℝ)) x
    simp [VectorField.mlieBracket_const_model_space]
    rfl

@[simp]
theorem zeroInfinitesimalAction_apply
    {𝔤' : Type*} [LieRing 𝔤'] [LieAlgebra ℝ 𝔤'] (ξ : 𝔤') (x : ℝ × ℝ) :
    zeroInfinitesimalAction 𝔤' ξ x = 0 := rfl

/-- Any constant dual-valued map is a moment map for `zeroInfinitesimalAction` with respect to
`canonicalSymplecticForm`. -/
theorem isMomentMap_zeroAction_const
    (𝔤' : Type*) [LieRing 𝔤'] [LieAlgebra ℝ 𝔤'] (ν : Dual ℝ 𝔤') :
    canonicalSymplecticForm.IsMomentMap (zeroInfinitesimalAction 𝔤') (fun _ : ℝ × ℝ ↦ ν) := by
  rw [SmoothTwoForm.isMomentMap_iff]
  intro ξ
  refine ⟨contMDiff_const, SmoothTwoForm.isHamiltonianVectorField_iff.2 fun x v ↦ ?_⟩
  change SmoothBundleForm.eval₂ canonicalSymplecticForm x 0 v =
    mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun _ ↦ ν ξ) x v
  rw [SmoothBundleForm.eval₂_zero_left, mvfderiv_const]
  rfl

private theorem heisenbergX_ne_zero : heisenbergX ℝ ≠ 0 := by
  intro h
  have h01 := congrArg (fun A : TauCeti.heisenberg ℝ ↦ (A : Matrix (Fin 3) (Fin 3) ℝ) 0 1) h
  simp [coe_heisenbergX] at h01

private theorem heisenbergY_ne_zero : heisenbergY ℝ ≠ 0 := by
  intro h
  have h12 := congrArg (fun A : TauCeti.heisenberg ℝ ↦ (A : Matrix (Fin 3) (Fin 3) ℝ) 1 2) h
  simp [coe_heisenbergY] at h12

/-- Every element of `\mathfrak{heis}_3(\mathbb{R})` lies in `\mathfrak{g}_{(0, 1)}` when both
the functional and the central cocycle vanish. -/
theorem mem_heisStabilizer_zero (v : TauCeti.heisenberg ℝ) :
    v ∈ affineCoadjointStabilizer
      (0 : twoCocycle ℝ (TauCeti.heisenberg ℝ) (TrivialLieModule ℝ (TauCeti.heisenberg ℝ) ℝ))
      (0 : Dual ℝ (TauCeti.heisenberg ℝ)) 1 := by
  rw [mem_affineCoadjointStabilizer_iff]
  intro w
  simp only [LinearMap.zero_apply, realTwoCochainEval_apply, ZeroMemClass.coe_zero,
    zero_add, one_mul, EmbeddingLike.map_eq_zero_iff]
  rfl

/-! ### Counterexample to Literal Equality in Theorem `\label{MainTh}` -/

/-- **Counterexample to literal equality `c_{res} = c_{stab}` in Theorem `\label{MainTh}`**:
with `\mathfrak{g} = \mathrm{TauCeti.heisenberg}\,\mathbb{R}`, `\mathfrak{h} = \bot`,
`\eta = \mathrm{heisEta}`, `a = 1`, `\gamma_{\mathfrak{g}} = \mathrm{heisCocycle}`, and the
Hamiltonian `\mathfrak{g}`-action on `(T^*\mathbb{R}, dq \wedge dp)` with `\mu \equiv \eta` and
`\overline{\mu} \equiv 0`, every hypothesis of Theorem `\label{MainTh}` holds, yet for
`X = \mathrm{heisenbergX}\,\mathbb{R}, Y = \mathrm{heisenbergY}\,\mathbb{R}`,
`c_{res}(pr(X), pr(Y)) = 0 \neq -1 = c_{stab}(X, Y)`. -/
theorem mainTh_literal_equality_false_without_cocycle_vanishing :
    let σ := canonicalSymplecticForm
    let aM := zeroInfinitesimalAction (TauCeti.heisenberg ℝ)
    let μ : ℝ × ℝ → Dual ℝ (TauCeti.heisenberg ℝ) := fun _ ↦ heisEta
    let hIdeal : LieIdeal ℝ (TauCeti.heisenberg ℝ) := ⊥
    let σred := canonicalSymplecticForm
    let ares := zeroInfinitesimalAction (TauCeti.heisenberg ℝ ⧸ hIdeal)
    let μres : ℝ × ℝ → Dual ℝ (TauCeti.heisenberg ℝ ⧸ hIdeal) := fun _ ↦ 0
    let m₀ : ℝ × ℝ := (0, 0)
    let e₁ : affineCoadjointStabilizer heisCocycle heisEta 1 :=
      ⟨heisenbergX ℝ, mem_heisStabilizer _⟩
    let e₂ : affineCoadjointStabilizer heisCocycle heisEta 1 :=
      ⟨heisenbergY ℝ, mem_heisStabilizer _⟩
    σ.IsSymplectic ∧ σ.IsMomentMap aM μ ∧ σred.IsMomentMap ares μres ∧
    IsCompl (affineCoadjointStabilizer heisCocycle heisEta 1).toSubmodule hIdeal.toSubmodule ∧
    (∀ x y : affineCoadjointStabilizer heisCocycle heisEta 1,
      SmoothBundleForm.eval₂ σred m₀ (ares (LieIdeal.mkQ hIdeal (x : TauCeti.heisenberg ℝ)) m₀)
          (ares (LieIdeal.mkQ hIdeal (y : TauCeti.heisenberg ℝ)) m₀) =
        SmoothBundleForm.eval₂ σ m₀ (aM (x : TauCeti.heisenberg ℝ) m₀)
          (aM (y : TauCeti.heisenberg ℝ) m₀)) ∧
    (∀ z : affineCoadjointStabilizer heisCocycle heisEta 1,
      μres m₀ (LieIdeal.mkQ hIdeal (z : TauCeti.heisenberg ℝ)) =
        μ m₀ (z : TauCeti.heisenberg ℝ) - heisEta (z : TauCeti.heisenberg ℝ)) ∧
    realTwoCochainEval (σred.momentCocycle ares μres m₀)
        (LieIdeal.mkQ hIdeal (e₁ : TauCeti.heisenberg ℝ))
        (LieIdeal.mkQ hIdeal (e₂ : TauCeti.heisenberg ℝ)) ≠
      realTwoCochainEval
        (σ.momentCocycle (aM.comp (affineCoadjointStabilizer heisCocycle heisEta 1).incl)
          (fun m' ↦ (μ m').comp
            (affineCoadjointStabilizer heisCocycle heisEta 1).incl.toLinearMap) m₀)
        e₁ e₂ := by
  refine ⟨canonicalSymplecticForm_isSymplectic,
    isMomentMap_zeroAction_const (TauCeti.heisenberg ℝ) heisEta,
    isMomentMap_zeroAction_const
      (TauCeti.heisenberg ℝ ⧸ (⊥ : LieIdeal ℝ (TauCeti.heisenberg ℝ))) 0,
    ?_, fun _ _ ↦ by simp, fun _ ↦ by simp, ?_⟩
  · have htop : (affineCoadjointStabilizer heisCocycle heisEta 1).toSubmodule = ⊤ :=
      eq_top_iff.2 fun v _ ↦ mem_heisStabilizer v
    rw [htop]
    exact isCompl_top_bot
  · simp only [realTwoCochainEval_apply, SmoothTwoForm.momentCocycle_apply,
      LinearEquiv.apply_symm_apply, LinearMap.coe_comp, Function.comp_apply,
      LieIdeal.mkQ_apply, zeroInfinitesimalAction_apply, SmoothBundleForm.eval₂_self,
      InfinitesimalAction.comp_apply, LieSubalgebra.coe_incl, LieHom.coe_toLinearMap,
      zero_sub, ne_eq, LieSubalgebra.coe_bracket]
    rw [lie_heisenbergX_heisenbergY, heisEta_heisenbergZ]
    norm_num

/-- On the counterexample of `mainTh_literal_equality_false_without_cocycle_vanishing`, the
pulled-back residual `2`-cocycle and the stabilizer `2`-cocycle are cohomologous in
`H^2(\mathfrak{g}_{(\eta, 1)}, \mathbb{R})`. -/
theorem mainTh_counterexample_areCohomologous :
    let σ := canonicalSymplecticForm
    let aM := zeroInfinitesimalAction (TauCeti.heisenberg ℝ)
    let μ : ℝ × ℝ → Dual ℝ (TauCeti.heisenberg ℝ) := fun _ ↦ heisEta
    let hIdeal : LieIdeal ℝ (TauCeti.heisenberg ℝ) := ⊥
    let σred := canonicalSymplecticForm
    let ares := zeroInfinitesimalAction (TauCeti.heisenberg ℝ ⧸ hIdeal)
    let μres : ℝ × ℝ → Dual ℝ (TauCeti.heisenberg ℝ ⧸ hIdeal) := fun _ ↦ 0
    let m₀ : ℝ × ℝ := (0, 0)
    let stab := affineCoadjointStabilizer heisCocycle heisEta 1
    let hμ : σ.IsMomentMap (aM.comp stab.incl)
        (fun m' ↦ (μ m').comp stab.incl.toLinearMap) :=
      (isMomentMap_zeroAction_const (TauCeti.heisenberg ℝ) heisEta).comp stab.incl
    let hμred : σred.IsMomentMap ares μres :=
      isMomentMap_zeroAction_const (TauCeti.heisenberg ℝ ⧸ hIdeal) 0
    AreCohomologousTwoCocycles
      (pullbackTwoCocycle ((LieIdeal.mkQ hIdeal).comp stab.incl)
        ⟨σred.momentCocycle ares μres m₀,
          hμred.momentCocycle_mem_twoCocycle canonicalSymplecticForm_isSymplectic.isClosed m₀⟩)
      ⟨σ.momentCocycle (aM.comp stab.incl)
          (fun m' ↦ (μ m').comp stab.incl.toLinearMap) m₀,
        hμ.momentCocycle_mem_twoCocycle canonicalSymplecticForm_isSymplectic.isClosed m₀⟩ :=
  residualCocycle_areCohomologousTwoCocycles
    (⊥ : LieIdeal ℝ (TauCeti.heisenberg ℝ)) heisCocycle heisEta 1
    ((isMomentMap_zeroAction_const (TauCeti.heisenberg ℝ) heisEta).comp
      (affineCoadjointStabilizer heisCocycle heisEta 1).incl)
    canonicalSymplecticForm_isSymplectic.isClosed
    (isMomentMap_zeroAction_const
      (TauCeti.heisenberg ℝ ⧸ (⊥ : LieIdeal ℝ (TauCeti.heisenberg ℝ))) 0)
    canonicalSymplecticForm_isSymplectic.isClosed
    (0, 0) (0, 0) (fun _ _ ↦ by simp) (fun _ ↦ by simp)

/-! ### Non-Vacuity Witnesses for `SemidirectReduction` -/

/-- Non-vacuity witness for `residualMomentMap_isMomentMap` on `(T^*\mathbb{R}, dq \wedge dp)`
and `TauCeti.heisenberg ℝ` with ideal `\bot` and nontrivial moment map `\mathrm{heisEta}`. -/
theorem residualMomentMap_isMomentMap_nonvacuous :
    let σtilde := canonicalSymplecticForm
    let σred := canonicalSymplecticForm
    let hIdeal : LieIdeal ℝ (TauCeti.heisenberg ℝ) := ⊥
    let a := zeroInfinitesimalAction (TauCeti.heisenberg ℝ)
    let ares := zeroInfinitesimalAction (TauCeti.heisenberg ℝ ⧸ hIdeal)
    let μtilde : ℝ × ℝ → Dual ℝ (TauCeti.heisenberg ℝ) := fun _ ↦ heisEta
    let μres : ℝ × ℝ → Dual ℝ (TauCeti.heisenberg ℝ ⧸ hIdeal) :=
      fun _ ↦ Submodule.liftQ hIdeal.toSubmodule heisEta bot_le
    let i : ℝ × ℝ → ℝ × ℝ := id
    let p : ℝ × ℝ → ℝ × ℝ := id
    σtilde.IsSymplectic ∧ σtilde.IsMomentMap a μtilde ∧
    SmoothForm.mpullback p contMDiff_id σred = SmoothForm.mpullback i contMDiff_id σtilde ∧
    (∀ (z : ℝ × ℝ) (x : TauCeti.heisenberg ℝ),
      μtilde (i z) x = μres (p z) (LieIdeal.mkQ hIdeal x)) ∧
    (∀ (x : TauCeti.heisenberg ℝ) (z : ℝ × ℝ), ∃ Y : TangentSpace 𝓘(ℝ, ℝ × ℝ) z,
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) i z Y = a x (i z) ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) p z Y = ares (LieIdeal.mkQ hIdeal x) (p z)) ∧
    (∀ z : ℝ × ℝ, Function.Surjective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) p z)) ∧
    (∀ q : ℝ × ℝ, ∃ z : ℝ × ℝ, p z = q) ∧
    σred.IsMomentMap ares μres ∧ μtilde (0, 0) (heisenbergZ ℝ) = 1 ∧ heisenbergZ ℝ ≠ 0 := by
  refine ⟨canonicalSymplecticForm_isSymplectic,
    isMomentMap_zeroAction_const (TauCeti.heisenberg ℝ) heisEta,
    rfl, fun _ _ ↦ rfl, fun _ _ ↦ ⟨0, by simp⟩,
    fun z w ↦ ⟨w, by simp⟩, fun q ↦ ⟨q, rfl⟩,
    residualMomentMap_isMomentMap (⊥ : LieIdeal ℝ (TauCeti.heisenberg ℝ))
      contMDiff_id contMDiff_id rfl
      (isMomentMap_zeroAction_const (TauCeti.heisenberg ℝ) heisEta)
      (fun _ ↦ contMDiff_const) (fun _ _ ↦ rfl)
      (fun _ _ ↦ ⟨0, by simp⟩) (fun z w ↦ ⟨w, by simp⟩) (fun q ↦ ⟨q, rfl⟩),
    heisEta_heisenbergZ, heisenbergZ_ne_zero⟩

/-- Non-vacuity witness for `residualCocycle_eq_stabCocycle_of_reductionDiagram` on
`(T^*\mathbb{R}, dq \wedge dp)` with `TauCeti.heisenberg ℝ`, `\gamma = 0`, `\eta = 0`, `a = 1`,
`\mathfrak{h} = \bot`, and nonzero generators `heisenbergX ℝ ≠ 0`, `heisenbergY ℝ ≠ 0`. -/
theorem residualCocycle_eq_stabCocycle_of_reductionDiagram_nonvacuous :
    let γ : twoCocycle ℝ (TauCeti.heisenberg ℝ) (TrivialLieModule ℝ (TauCeti.heisenberg ℝ) ℝ) := 0
    let η : Dual ℝ (TauCeti.heisenberg ℝ) := 0
    let a : ℝ := 1
    let hIdeal : LieIdeal ℝ (TauCeti.heisenberg ℝ) := ⊥
    let σ := canonicalSymplecticForm
    let σred := canonicalSymplecticForm
    let aM := zeroInfinitesimalAction (TauCeti.heisenberg ℝ)
    let ares := zeroInfinitesimalAction (TauCeti.heisenberg ℝ ⧸ hIdeal)
    let μ : ℝ × ℝ → Dual ℝ (TauCeti.heisenberg ℝ) := fun _ ↦ 0
    let μres : ℝ × ℝ → Dual ℝ (TauCeti.heisenberg ℝ ⧸ hIdeal) := fun _ ↦ 0
    let i : ℝ × ℝ → ℝ × ℝ := id
    let p : ℝ × ℝ → ℝ × ℝ := id
    let z₀ : ℝ × ℝ := (0, 0)
    let x₀ : affineCoadjointStabilizer γ η a := ⟨heisenbergX ℝ, mem_heisStabilizer_zero _⟩
    let y₀ : affineCoadjointStabilizer γ η a := ⟨heisenbergY ℝ, mem_heisStabilizer_zero _⟩
    σ.IsSymplectic ∧ σ.IsMomentMap aM μ ∧ σred.IsMomentMap ares μres ∧
    IsCompl (affineCoadjointStabilizer γ η a).toSubmodule hIdeal.toSubmodule ∧
    SmoothForm.mpullback p contMDiff_id σred = SmoothForm.mpullback i contMDiff_id σ ∧
    (∀ x : affineCoadjointStabilizer γ η a, ∃ Y : TangentSpace 𝓘(ℝ, ℝ × ℝ) z₀,
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) i z₀ Y = aM (x : TauCeti.heisenberg ℝ) (i z₀) ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) p z₀ Y =
          ares (LieIdeal.mkQ hIdeal (x : TauCeti.heisenberg ℝ)) (p z₀)) ∧
    (∀ z' : affineCoadjointStabilizer γ η a,
      μres (p z₀) (LieIdeal.mkQ hIdeal (z' : TauCeti.heisenberg ℝ)) =
        μ (i z₀) (z' : TauCeti.heisenberg ℝ) - η (z' : TauCeti.heisenberg ℝ)) ∧
    (∀ x y : affineCoadjointStabilizer γ η a, realTwoCochainEval γ.1 x y = 0) ∧
    heisenbergX ℝ ≠ 0 ∧ heisenbergY ℝ ≠ 0 ∧
    realTwoCochainEval (σred.momentCocycle ares μres (p z₀))
        (LieIdeal.mkQ hIdeal (x₀ : TauCeti.heisenberg ℝ))
        (LieIdeal.mkQ hIdeal (y₀ : TauCeti.heisenberg ℝ)) =
      realTwoCochainEval
        (σ.momentCocycle (aM.comp (affineCoadjointStabilizer γ η a).incl)
          (fun m' ↦ (μ m').comp (affineCoadjointStabilizer γ η a).incl.toLinearMap) (i z₀))
        x₀ y₀ := by
  refine ⟨canonicalSymplecticForm_isSymplectic,
    isMomentMap_zeroAction_const (TauCeti.heisenberg ℝ) 0,
    isMomentMap_zeroAction_const (TauCeti.heisenberg ℝ ⧸ (⊥ : LieIdeal ℝ (TauCeti.heisenberg ℝ))) 0,
    ?_, rfl, fun _ ↦ ⟨0, by simp⟩, fun _ ↦ by simp,
    fun _ _ ↦ by simp only [realTwoCochainEval_apply]; rfl,
    heisenbergX_ne_zero, heisenbergY_ne_zero,
    residualCocycle_eq_stabCocycle_of_reductionDiagram (⊥ : LieIdeal ℝ (TauCeti.heisenberg ℝ))
      0 0 1 contMDiff_id contMDiff_id rfl (0, 0)
      (fun _ ↦ ⟨0, ⟨by simp, by simp only [mfderiv_id, ContinuousLinearMap.coe_id', id_eq]; rfl⟩⟩)
      (fun _ ↦ by simp) (fun _ _ ↦ by simp only [realTwoCochainEval_apply]; rfl)
      ⟨heisenbergX ℝ, mem_heisStabilizer_zero _⟩
      ⟨heisenbergY ℝ, mem_heisStabilizer_zero _⟩⟩
  have htop : (affineCoadjointStabilizer
      (0 : twoCocycle ℝ (TauCeti.heisenberg ℝ) (TrivialLieModule ℝ (TauCeti.heisenberg ℝ) ℝ))
      (0 : Dual ℝ (TauCeti.heisenberg ℝ)) 1).toSubmodule = ⊤ :=
    eq_top_iff.2 fun v _ ↦ mem_heisStabilizer_zero v
  rw [htop]
  exact isCompl_top_bot

/-! ### Non-Degenerate `DiffBorelLieAlg` Witnesses for Section 2 Theorems -/

/-- Smooth `2\pi`-periodic cosine vector field `\cos(\theta)\partial_\theta` on `S^1`. -/
@[expose] noncomputable def witnessCosVect : LieAlgebra.Virasoro.SmoothCircleVect :=
  ⟨Real.cos, Real.contDiff_cos, Real.cos_periodic⟩

@[simp]
theorem witnessCosVect_apply (θ : ℝ) : witnessCosVect θ = Real.cos θ := rfl

/-- Smooth `2\pi`-periodic sine vector field `\sin(\theta)\partial_\theta` on `S^1`. -/
@[expose] noncomputable def witnessSinVect : LieAlgebra.Virasoro.SmoothCircleVect :=
  ⟨Real.sin, Real.contDiff_sin, Real.sin_periodic⟩

@[simp]
theorem witnessSinVect_apply (θ : ℝ) : witnessSinVect θ = Real.sin θ := rfl

private theorem bracket_witnessCosVect_witnessSinVect :
    ⁅witnessCosVect, witnessSinVect⁆ = constCircleVect 1 := by
  ext θ
  simp only [LieAlgebra.Virasoro.SmoothCircleVect.lie_apply, constCircleVect_apply]
  have hc : deriv (⇑witnessCosVect) θ = -Real.sin θ := (Real.hasDerivAt_cos θ).deriv
  have hs : deriv (⇑witnessSinVect) θ = Real.cos θ := (Real.hasDerivAt_sin θ).deriv
  rw [hc, hs]
  have h := Real.cos_sq_add_sin_sq θ
  change Real.cos θ * Real.cos θ - -Real.sin θ * Real.sin θ = 1
  rw [sq, sq] at h
  linarith

/-- Linear functional `u \mapsto \int_0^{2\pi} u_{\mathfrak{X}}(\theta)\,d\theta` on
`DiffBorelLieAlg`, vanishing on `loopBorelIdeal`. -/
@[expose] noncomputable def diffVectIntegral : Dual ℝ DiffBorelLieAlg where
  toFun u := circleIntegral u.right
  map_add' u v := by simp
  map_smul' r u := by simp

@[simp]
theorem diffVectIntegral_apply (u : DiffBorelLieAlg) :
    diffVectIntegral u = circleIntegral u.right := rfl

/-- Quotient functional induced by `diffVectIntegral` on `DiffBorelLieAlg ⧸ loopBorelIdeal`. -/
@[expose] noncomputable def diffVectQuotFunctional : Dual ℝ (DiffBorelLieAlg ⧸ loopBorelIdeal) :=
  Submodule.liftQ loopBorelIdeal.toSubmodule diffVectIntegral fun u hu ↦ by
    change u ∈ loopBorelIdeal at hu
    rw [mem_loopBorelIdeal_iff] at hu
    simp [hu]

@[simp]
theorem diffVectQuotFunctional_mk (u : DiffBorelLieAlg) :
    diffVectQuotFunctional (Submodule.Quotient.mk u) = circleIntegral u.right := rfl

/-- The Borel loop ideal `loopBorelIdeal` is nontrivial (`\mathfrak{h} \neq \bot`). -/
theorem loopBorelIdeal_ne_bot : loopBorelIdeal ≠ ⊥ := by
  intro hbot
  let u : DiffBorelLieAlg :=
    LieAlgebra.SemiDirectSum.inl vectFieldDerivation ⟨LoopBorelAlg.mkBorel 0 (constCircleVect 1)⟩
  have hu_mem : u ∈ loopBorelIdeal := by rw [mem_loopBorelIdeal_iff]; simp [u]
  have hu_bot : u ∈ (⊥ : LieIdeal ℝ DiffBorelLieAlg) := by rw [← hbot]; exact hu_mem
  have hu0 : u = 0 := (Submodule.mem_bot ℝ).1 hu_bot
  have h0 := congrArg (fun w : DiffBorelLieAlg ↦ LoopBorelAlg.upper w.left.unop 0) hu0
  simp [u] at h0

private theorem circleIntegral_constCircleVect_one :
    circleIntegral (constCircleVect 1) = 2 * Real.pi := by
  rw [circleIntegral_def]
  simp [constCircleVect_apply]

/-- The functional `borelEta` on `DiffBorelLieAlg` is nonzero (`\eta \neq 0`). -/
theorem borelEta_ne_zero : borelEta ≠ 0 := by
  intro hzero
  let u : DiffBorelLieAlg :=
    LieAlgebra.SemiDirectSum.inl vectFieldDerivation ⟨LoopBorelAlg.mkBorel 0 (constCircleVect 1)⟩
  have hu : borelEta u = 0 := LinearMap.congr_fun hzero u
  have hcalc : borelEta u = 2 * Real.pi := by
    simpa [u, borelEta_apply] using circleIntegral_constCircleVect_one
  rw [hcalc] at hu
  exact Real.pi_ne_zero (by linarith)

/-- The central extension `2`-cocycle `combinedCocycle 4 1 1` on `DiffBorelLieAlg` is nonzero. -/
theorem combinedCocycle_witness_ne_zero : combinedCocycle 4 1 1 ≠ 0 := by
  intro hzero
  have hcob : ∃ β : Dual ℝ DiffBorelLieAlg, ∀ u v : DiffBorelLieAlg,
      realTwoCochainEval (combinedCocycle 4 1 1).1 u v = β ⁅u, v⁆ := by
    refine ⟨0, fun u v ↦ ?_⟩
    rw [hzero]
    change TrivialLieModule.equiv ℝ DiffBorelLieAlg ℝ
      ((0 : twoCochain ℝ DiffBorelLieAlg (TrivialLieModule ℝ DiffBorelLieAlg ℝ)).1 u v) = 0
    simp
  obtain ⟨h1, _, _⟩ := (combinedCocycle_coboundary_iff_zero 4 1 1).1 hcob
  norm_num at h1

/-- Non-degenerate witness on `DiffBorelLieAlg` for `stabilizerQuotientLieEquiv` and
`kksSymplecticForm_orbitEquiv` (Proposition `\label{SympOfOrbs}`) with `\mathfrak{h} =
\mathrm{loopBorelIdeal} \neq \bot`, `\gamma = \mathrm{combinedCocycle}\,4\,1\,1 \neq 0`,
`\eta = \mathrm{borelEta} \neq 0`, `a = 1`, and `LambdaConsistency 4 1 1`. -/
theorem diffBorel_kksSymplecticForm_orbitEquiv_nonvacuous :
    let γ := combinedCocycle 4 1 1
    let η := borelEta
    let a : ℝ := 1
    let 𝔥 := loopBorelIdeal
    let γh : twoCocycle ℝ 𝔥 (TrivialLieModule ℝ 𝔥 ℝ) := pullbackTwoCocycle 𝔥.incl γ
    let stab := affineCoadjointStabilizer γ η a
    let hcompl : IsCompl stab.toSubmodule 𝔥.toSubmodule :=
      stabilizerSubalgebra_isCompl_loopBorelIdeal lambdaConsistency_witness
    let hres : CocycleRestrictsTo 𝔥 γ γh :=
      fun x y ↦ (pullbackTwoCocycle_apply 𝔥.incl γ x y).symm
    𝔥 ≠ ⊥ ∧ γ ≠ 0 ∧ η ≠ 0 ∧ a ≠ 0 ∧ LambdaConsistency 4 1 1 ∧
    IsCompl stab.toSubmodule 𝔥.toSubmodule ∧ CocycleRestrictsTo 𝔥 γ γh ∧
    Function.Bijective (stabilizerQuotientLieEquiv 𝔥 stab hcompl) ∧
    SymplecticForm.IsSymplectomorphism
      ((extendedFunctional γh (η.comp 𝔥.toSubmodule.subtype) a).kksSymplecticForm.transport
        (subalgebraOrbitTangentModelEquiv 𝔥 γ γh η a hcompl hres).symm)
      (extendedFunctional γ η a).kksSymplecticForm
      (orbitTangentModelEquiv 𝔥 γ η a hcompl) :=
  ⟨loopBorelIdeal_ne_bot, combinedCocycle_witness_ne_zero, borelEta_ne_zero, one_ne_zero,
    lambdaConsistency_witness,
    stabilizerSubalgebra_isCompl_loopBorelIdeal lambdaConsistency_witness,
    fun x y ↦ (pullbackTwoCocycle_apply loopBorelIdeal.incl (combinedCocycle 4 1 1) x y).symm,
    (stabilizerQuotientLieEquiv loopBorelIdeal
      (affineCoadjointStabilizer (combinedCocycle 4 1 1) borelEta 1)
      (stabilizerSubalgebra_isCompl_loopBorelIdeal lambdaConsistency_witness)).bijective,
    kksSymplecticForm_orbitEquiv loopBorelIdeal (combinedCocycle 4 1 1)
      (pullbackTwoCocycle loopBorelIdeal.incl (combinedCocycle 4 1 1)) borelEta 1
      (stabilizerSubalgebra_isCompl_loopBorelIdeal lambdaConsistency_witness)
      (fun x y ↦ (pullbackTwoCocycle_apply loopBorelIdeal.incl (combinedCocycle 4 1 1) x y).symm)⟩

/-- Non-degenerate witness on `DiffBorelLieAlg` and `(T^*\mathbb{R}, dq \wedge dp)` for
`residualMomentMap_isMomentMap` and `residualCocycle_eq_stabCocycle_of_reductionDiagram`
(Theorem `\label{MainTh}`) with `\mathfrak{h} = \mathrm{loopBorelIdeal} \neq \bot`,
`\gamma = \mathrm{combinedCocycle}\,4\,1\,1 \neq 0`, `\eta = \mathrm{borelEta} \neq 0`, `a = 1`,
`canonicalSymplecticForm.IsSymplectic`, nonzero moment maps `μ` and `μres`, and nonzero
stabilizer elements `stabilizerElement 4 1 1 witnessCosVect` and
`stabilizerElement 4 1 1 witnessSinVect` with nonzero moment cocycle value `-(2 * Real.pi)`. -/
theorem diffBorel_mainTh_reductionDiagram_nonvacuous :
    let γ := combinedCocycle 4 1 1
    let η := borelEta
    let a : ℝ := 1
    let hIdeal := loopBorelIdeal
    let σ := canonicalSymplecticForm
    let σred := canonicalSymplecticForm
    let aM := zeroInfinitesimalAction DiffBorelLieAlg
    let ares := zeroInfinitesimalAction (DiffBorelLieAlg ⧸ hIdeal)
    let μ : ℝ × ℝ → Dual ℝ DiffBorelLieAlg := fun _ ↦ η + diffVectIntegral
    let μres : ℝ × ℝ → Dual ℝ (DiffBorelLieAlg ⧸ hIdeal) := fun _ ↦ diffVectQuotFunctional
    let x₀ : affineCoadjointStabilizer γ η a :=
      ⟨stabilizerElement 4 1 1 witnessCosVect,
        stabilizerElement_mem_stabilizer lambdaConsistency_witness witnessCosVect⟩
    let y₀ : affineCoadjointStabilizer γ η a :=
      ⟨stabilizerElement 4 1 1 witnessSinVect,
        stabilizerElement_mem_stabilizer lambdaConsistency_witness witnessSinVect⟩
    hIdeal ≠ ⊥ ∧ γ ≠ 0 ∧ η ≠ 0 ∧ a ≠ 0 ∧
    σ.IsSymplectic ∧ σ.IsMomentMap aM μ ∧ σred.IsMomentMap ares μres ∧
    IsCompl (affineCoadjointStabilizer γ η a).toSubmodule hIdeal.toSubmodule ∧
    SmoothForm.mpullback id contMDiff_id σred = SmoothForm.mpullback id contMDiff_id σ ∧
    (∀ x : affineCoadjointStabilizer γ η a, ∃ Y : TangentSpace 𝓘(ℝ, ℝ × ℝ) (0, 0),
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) id (0, 0) Y = aM (x : DiffBorelLieAlg) (0, 0) ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) id (0, 0) Y =
          ares (LieIdeal.mkQ hIdeal (x : DiffBorelLieAlg)) (0, 0)) ∧
    (∀ z' : affineCoadjointStabilizer γ η a,
      μres (0, 0) (LieIdeal.mkQ hIdeal (z' : DiffBorelLieAlg)) =
        μ (0, 0) (z' : DiffBorelLieAlg) - η (z' : DiffBorelLieAlg)) ∧
    (∀ x y : affineCoadjointStabilizer γ η a, realTwoCochainEval γ.1 x y = 0) ∧
    (x₀ : DiffBorelLieAlg) ≠ 0 ∧ (y₀ : DiffBorelLieAlg) ≠ 0 ∧
    realTwoCochainEval (σred.momentCocycle ares μres (0, 0))
        (LieIdeal.mkQ hIdeal (x₀ : DiffBorelLieAlg))
        (LieIdeal.mkQ hIdeal (y₀ : DiffBorelLieAlg)) = -(2 * Real.pi) ∧
    realTwoCochainEval (σred.momentCocycle ares μres (0, 0))
        (LieIdeal.mkQ hIdeal (x₀ : DiffBorelLieAlg))
        (LieIdeal.mkQ hIdeal (y₀ : DiffBorelLieAlg)) =
      realTwoCochainEval
        (σ.momentCocycle (aM.comp (affineCoadjointStabilizer γ η a).incl)
          (fun m' ↦ (μ m').comp (affineCoadjointStabilizer γ η a).incl.toLinearMap) (0, 0))
        x₀ y₀ := by
  have hvanish : ∀ x y : affineCoadjointStabilizer (combinedCocycle 4 1 1) borelEta 1,
      realTwoCochainEval (combinedCocycle 4 1 1).1 x y = 0 := fun x y ↦ by
    rw [(mem_stabilizer_iff_eq_stabilizerElement lambdaConsistency_witness x.1).1 x.2,
      (mem_stabilizer_iff_eq_stabilizerElement lambdaConsistency_witness y.1).1 y.2]
    exact combinedCocycle_eq_zero_on_stabilizer lambdaConsistency_witness x.1.right y.1.right
  have hcoc_val : realTwoCochainEval
      (canonicalSymplecticForm.momentCocycle
        (zeroInfinitesimalAction (DiffBorelLieAlg ⧸ loopBorelIdeal))
        (fun _ : ℝ × ℝ ↦ diffVectQuotFunctional) (0, 0))
      (LieIdeal.mkQ loopBorelIdeal (stabilizerElement 4 1 1 witnessCosVect))
      (LieIdeal.mkQ loopBorelIdeal (stabilizerElement 4 1 1 witnessSinVect)) = -(2 * Real.pi) := by
    rw [realTwoCochainEval_apply, SmoothTwoForm.momentCocycle_apply,
      LinearEquiv.apply_symm_apply, zeroInfinitesimalAction_apply, zeroInfinitesimalAction_apply,
      SmoothBundleForm.eval₂_self, zero_sub]
    change -diffVectQuotFunctional (LieIdeal.mkQ loopBorelIdeal
      ⁅stabilizerElement 4 1 1 witnessCosVect, stabilizerElement 4 1 1 witnessSinVect⁆) = _
    rw [LieIdeal.mkQ_apply, diffVectQuotFunctional_mk, diffBorelLieAlg_bracket_right,
      stabilizerElement_right, stabilizerElement_right, bracket_witnessCosVect_witnessSinVect,
      circleIntegral_constCircleVect_one]
  exact ⟨loopBorelIdeal_ne_bot, combinedCocycle_witness_ne_zero, borelEta_ne_zero, one_ne_zero,
    canonicalSymplecticForm_isSymplectic,
    isMomentMap_zeroAction_const DiffBorelLieAlg (borelEta + diffVectIntegral),
    residualMomentMap_isMomentMap loopBorelIdeal (σtilde := canonicalSymplecticForm)
      (σred := canonicalSymplecticForm) (a := zeroInfinitesimalAction DiffBorelLieAlg)
      (μtilde := fun _ ↦ diffVectIntegral)
      (ares := zeroInfinitesimalAction (DiffBorelLieAlg ⧸ loopBorelIdeal))
      (μres := fun _ ↦ diffVectQuotFunctional) contMDiff_id contMDiff_id rfl
      (isMomentMap_zeroAction_const DiffBorelLieAlg diffVectIntegral)
      (fun _ ↦ contMDiff_const) (fun _ _ ↦ rfl)
      (fun _ _ ↦ ⟨0, ⟨by simp, by simp⟩⟩) (fun _ w ↦ ⟨w, by simp⟩) (fun q ↦ ⟨q, rfl⟩),
    stabilizerSubalgebra_isCompl_loopBorelIdeal lambdaConsistency_witness,
    rfl, fun _ ↦ ⟨0, by simp⟩, fun _ ↦ by simp, hvanish,
    fun h ↦ by simpa [witnessCosVect] using congrArg (fun w : DiffBorelLieAlg ↦ w.right 0) h,
    fun h ↦ by
      simpa [witnessSinVect] using congrArg (fun w : DiffBorelLieAlg ↦ w.right (Real.pi / 2)) h,
    hcoc_val,
    residualCocycle_eq_stabCocycle_of_reductionDiagram loopBorelIdeal (combinedCocycle 4 1 1)
      borelEta 1 contMDiff_id contMDiff_id rfl (0, 0)
      (fun _ ↦ ⟨0, ⟨by simp, by simp only [mfderiv_id, ContinuousLinearMap.coe_id', id_eq]; rfl⟩⟩)
      (fun _ ↦ by simp) hvanish _ _⟩

end Papers.arxiv_2509_16169
