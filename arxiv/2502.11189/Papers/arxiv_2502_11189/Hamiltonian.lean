module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andronikos Paliathanasis, "Szekeres
   Universes with GUP corrections", arXiv:2502.11189 (v1), https://arxiv.org/abs/2502.11189,
   DOI: https://doi.org/10.1016/j.jheap.2025.100357. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Papers.arxiv_2502_11189.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

/-!
# Hamiltonian Formalism and Classical Szekeres Equations

Formalization of Sections 2, 2.1, and 3 of Andronikos Paliathanasis,
*"Szekeres Universes with GUP corrections"* (`arXiv:2502.11189v1`), with formal refutations
of literal discrepancies and repairs for `(ss.07)-(ss.15)` and `(md3) -> (ms.01)-(ms.04)`.

## Main results

* `spatialCurvature_constraint`, `decelerationParam_eq_of_isSzekeresSystemAt`: `(ss.05)-(ss.05a)`.
* `hasFDerivAt_szekeresUVHamiltonian`, `stdSymplecticForm_hamiltonianVectorField_szekeresUV`,
  `szekeresUVHamiltonian_implies_isSzekeresSystemAt`, `exists_szekeresUV_solution_point`:
  symplectic `(u, v)` Hamiltonian `(ss.06)` deriving `(ss.01)-(ss.04)` and non-vacuity witness.
* `stdSymplecticForm_poissonBracket_gupMomentum`, `gupLiteralSign_not_conserved`,
  `gupHamiltonianVectorField_conserves`, `gupDeformedHamiltonian_uniform_scaling`: GUP Poisson
  bracket `(md1)`, non-conservation of the literal positive-sign equation, and `(md3)`
  conservation and uniform `(1 - β f)` Poisson-bracket scaling.
* `momentaOfThetaSigmaExact_comp`, `momentaOfThetaSigmaExact_leftInverse`,
  `momentaOfThetaSigmaPaper_not_inverse`, `rhoZHamiltonianPaper_deriv_ne_ss14_ss15`,
  `rhoZHamiltonianPaper_derivZ_ne_ss15`, `gupScaling_incompatible_with_ms01`,
  `gupUniformScaling_incompatible_with_ms01_ms02`: discrepancy refutations and repairs.
-/

public section
noncomputable section

namespace Papers.arxiv_2502_11189

/-! ### Classical Szekeres constraint and deceleration parameter `(ss.05)-(ss.05a)` -/

/-- The spatial curvature scalar `{}^{(3)}R` satisfies the classical Hamiltonian constraint
`θ^2 / 3 - 3 σ^2 + {}^{(3)}R / 2 = ρ`. -/
theorem spatialCurvature_constraint (ρ θ σ : ℝ) :
    θ ^ 2 / 3 - 3 * σ ^ 2 + spatialCurvature ρ θ σ / 2 = ρ := by
  simp only [spatialCurvature_apply]
  ring

/-- Along any solution of the classical Szekeres system `(ss.01)-(ss.04)` with nonzero
expansion `θ t ≠ 0`, the deceleration parameter satisfies
`q = 18 (σ / θ)^2 + (3 / 2) (ρ / θ^2)`. -/
theorem decelerationParam_eq_of_isSzekeresSystemAt {ρ θ σ ℰ : ℝ → ℝ} {t : ℝ}
    (h : IsSzekeresSystemAt ρ θ σ ℰ t) (hθ : θ t ≠ 0) :
    decelerationParam θ t = 18 * (σ t / θ t) ^ 2 + 3 / 2 * (ρ t / θ t ^ 2) := by
  rw [isSzekeresSystemAt_iff] at h
  rw [decelerationParam_apply, h.2.1.deriv]
  field_simp
  ring

/-- In the classical dust Szekeres system with non-negative matter density `0 ≤ ρ t` and
`θ t ≠ 0`, the deceleration parameter is non-negative (`q ≥ 0`). -/
theorem decelerationParam_nonneg_of_isSzekeresSystemAt {ρ θ σ ℰ : ℝ → ℝ} {t : ℝ}
    (h : IsSzekeresSystemAt ρ θ σ ℰ t) (hθ : θ t ≠ 0) (hρ : 0 ≤ ρ t) :
    0 ≤ decelerationParam θ t := by
  rw [decelerationParam_eq_of_isSzekeresSystemAt h hθ]
  have h1 : 0 ≤ 18 * (σ t / θ t) ^ 2 := by positivity
  have h2 : 0 ≤ 3 / 2 * (ρ t / θ t ^ 2) := by positivity
  linarith

/-! ### Canonical `(u, v)` Hamiltonian `(ss.06)` and Szekeres ODEs `(ss.01)-(ss.04)` -/

private theorem hasFDerivAt_fst_coord (i : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ y.1 i)
      ((PiLp.proj 2 (fun _ ↦ ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))))
      x :=
  (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x.1 i).comp x (hasFDerivAt_fst (𝕜 := ℝ) (p := x))

private theorem hasFDerivAt_snd_coord (i : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ y.2 i)
      ((PiLp.proj 2 (fun _ ↦ ℝ) i).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))))
      x :=
  (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x.2 i).comp x (hasFDerivAt_snd (𝕜 := ℝ) (p := x))

/-- Wherever `u = x.1 0 ≠ 0`, the canonical Szekeres Hamiltonian `szekeresUVHamiltonian` has
partial gradients `∇_q h = (-2 v / u^3, 1 / u^2)` and `∇_p h = (p_v, p_u)`. -/
theorem hasFDerivAt_szekeresUVHamiltonian
    {x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} (hu : x.1 0 ≠ 0) :
    HasFDerivAt szekeresUVHamiltonian
      ((innerSL ℝ (WithLp.toLp 2 ![-2 * x.1 1 / x.1 0 ^ 3, 1 / x.1 0 ^ 2])).coprod
        (innerSL ℝ (WithLp.toLp 2 ![x.2 1, x.2 0]))) x := by
  have hu_f := hasFDerivAt_fst_coord 0 x
  have hv_f := hasFDerivAt_fst_coord 1 x
  have hpu_f := hasFDerivAt_snd_coord 0 x
  have hpv_f := hasFDerivAt_snd_coord 1 x
  have hden : x.1 0 ^ 2 ≠ 0 := pow_ne_zero 2 hu
  have hkin := hpu_f.mul hpv_f
  have hinv := (hasDerivAt_inv hden).comp_hasFDerivAt x (hu_f.pow 2)
  have hpot := hv_f.mul hinv
  refine ((hkin.add hpot).congr_of_eventuallyEq (.of_forall fun y ↦ ?_)).congr_fderiv ?_
  · simp [szekeresUVHamiltonian_apply, div_eq_mul_inv]
  · refine ContinuousLinearMap.ext fun w ↦ ?_
    simp only [ContinuousLinearMap.coprod_apply, add_apply, smul_apply, Function.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', PiLp.proj_apply, innerSL_apply_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one,
      pow_one]
    field_simp
    ring

/-- With respect to `TauCeti.stdSymplecticForm` on `E × E` (`E = EuclideanSpace ℝ (Fin 2)`),
the Hamiltonian vector field of `szekeresUVHamiltonian` at `x` with `x.1 0 ≠ 0` is
`((p_v, p_u), (2 v / u^3, -1 / u^2))`. -/
theorem stdSymplecticForm_hamiltonianVectorField_szekeresUV
    {x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} (hu : x.1 0 ≠ 0) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
        szekeresUVHamiltonian x =
      (WithLp.toLp 2 ![x.2 1, x.2 0],
        WithLp.toLp 2 ![2 * x.1 1 / x.1 0 ^ 3, -1 / x.1 0 ^ 2]) := by
  rw [TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_szekeresUVHamiltonian hu)]
  ext i <;> fin_cases i <;> simp <;> ring

/-- Component form of `stdSymplecticForm_hamiltonianVectorField_szekeresUV`, giving
`u̇ = p_v`, `v̇ = p_u`, `ṗ_u = 2 v / u^3`, and `ṗ_v = -1 / u^2`. -/
theorem stdSymplecticForm_hamiltonianVectorField_szekeresUV_components
    {x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} (hu : x.1 0 ≠ 0) :
    let X := (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
      szekeresUVHamiltonian x
    X.1 0 = x.2 1 ∧ X.1 1 = x.2 0 ∧
      X.2 0 = 2 * x.1 1 / x.1 0 ^ 3 ∧ X.2 1 = -1 / x.1 0 ^ 2 := by
  dsimp only
  rw [stdSymplecticForm_hamiltonianVectorField_szekeresUV hu]
  simp

private theorem hasDerivAt_fst_coord
    {x : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hx : HasDerivAt x v t) (i : Fin 2) :
    HasDerivAt (fun s ↦ (x s).1 i) (v.1 i) t :=
  ((PiLp.proj 2 (fun _ ↦ ℝ) i).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)))).hasFDerivAt.comp_hasDerivAt t hx

private theorem hasDerivAt_snd_coord
    {x : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hx : HasDerivAt x v t) (i : Fin 2) :
    HasDerivAt (fun s ↦ (x s).2 i) (v.2 i) t :=
  ((PiLp.proj 2 (fun _ ↦ ℝ) i).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)))).hasFDerivAt.comp_hasDerivAt t hx

private theorem hasDerivAt_toLp {f : ℝ → Fin 2 → ℝ} {f' : Fin 2 → ℝ} {t : ℝ}
    (hf : ∀ i, HasDerivAt (fun s ↦ f s i) (f' i) t) :
    HasDerivAt (fun s ↦ (WithLp.toLp 2 (f s) : EuclideanSpace ℝ (Fin 2)))
      (WithLp.toLp 2 f') t :=
  (PiLp.hasFDerivAt_toLp 2 (f t)).comp_hasDerivAt t (hasDerivAt_pi.2 hf)

/-- Any curve `x` solving Hamilton's equations for `szekeresUVHamiltonian` at `t` with
`u t ≠ 0` and `u t ≠ v t` induces a solution `(ρ, θ, σ, ℰ)` of the classical Szekeres
system `(ss.01)-(ss.04)` at `t`. -/
theorem szekeresUVHamiltonian_implies_isSzekeresSystemAt
    {x : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hx : HasDerivAt x
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
        szekeresUVHamiltonian (x t)) t)
    (hu : (x t).1 0 ≠ 0) (huv : (x t).1 0 ≠ (x t).1 1) :
    IsSzekeresSystemAt
      (fun s ↦ rhoOfUV ((x s).1 0) ((x s).1 1))
      (fun s ↦ thetaOfUV ((x s).1 0) ((x s).1 1) ((x s).2 0) ((x s).2 1))
      (fun s ↦ sigmaOfUV ((x s).1 0) ((x s).1 1) ((x s).2 0) ((x s).2 1))
      (fun s ↦ electricOfUV ((x s).1 0) ((x s).1 1)) t := by
  have hcomp := stdSymplecticForm_hamiltonianVectorField_szekeresUV_components hu
  dsimp only at hcomp
  have hdu : HasDerivAt (fun s ↦ (x s).1 0) ((x t).2 1) t := by
    simpa [hcomp.1] using hasDerivAt_fst_coord hx 0
  have hdv : HasDerivAt (fun s ↦ (x s).1 1) ((x t).2 0) t := by
    simpa [hcomp.2.1] using hasDerivAt_fst_coord hx 1
  have hdpu : HasDerivAt (fun s ↦ (x s).2 0) (2 * (x t).1 1 / (x t).1 0 ^ 3) t := by
    simpa [hcomp.2.2.1] using hasDerivAt_snd_coord hx 0
  have hdpv : HasDerivAt (fun s ↦ (x s).2 1) (-1 / (x t).1 0 ^ 2) t := by
    simpa [hcomp.2.2.2] using hasDerivAt_snd_coord hx 1
  have huv_sub : (x t).1 0 - (x t).1 1 ≠ 0 := sub_ne_zero.mpr huv
  have hvu_sub : (x t).1 1 - (x t).1 0 ≠ 0 := sub_ne_zero.mpr huv.symm
  have hden_rho : (x t).1 0 ^ 2 * ((x t).1 0 - (x t).1 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hu) huv_sub
  have hden_theta : (x t).1 0 * ((x t).1 0 - (x t).1 1) ≠ 0 := mul_ne_zero hu huv_sub
  have hden_sigma : 3 * (x t).1 0 * ((x t).1 1 - (x t).1 0) ≠ 0 :=
    mul_ne_zero (mul_ne_zero three_ne_zero hu) hvu_sub
  have hden_elec : (x t).1 0 ^ 3 * ((x t).1 0 - (x t).1 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 hu) huv_sub
  rw [isSzekeresSystemAt_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hdrho := (hasDerivAt_const t (6 : ℝ)).div ((hdu.pow 2).mul (hdu.sub hdv)) hden_rho
    refine (hdrho.congr_of_eventuallyEq (.of_forall fun s ↦ by
      simp [rhoOfUV_apply])).congr_deriv ?_
    simp only [rhoOfUV_apply, thetaOfUV_apply, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply]
    field_simp
    ring
  · have hdnum := (((hdu.const_mul 3).sub (hdv.const_mul 2)).mul hdpv).sub (hdu.mul hdpu)
    have hdtheta := hdnum.div (hdu.mul (hdu.sub hdv)) hden_theta
    refine (hdtheta.congr_of_eventuallyEq (.of_forall fun s ↦ by
      simp [thetaOfUV_apply])).congr_deriv ?_
    simp only [thetaOfUV_apply, sigmaOfUV_apply, rhoOfUV_apply, Pi.mul_apply, Pi.sub_apply]
    field_simp
    ring
  · have hdnum := (hdv.mul hdpv).sub (hdu.mul hdpu)
    have hdsigma := hdnum.div ((hdu.const_mul 3).mul (hdv.sub hdu)) hden_sigma
    refine (hdsigma.congr_of_eventuallyEq (.of_forall fun s ↦ by
      simp [sigmaOfUV_apply])).congr_deriv ?_
    simp only [sigmaOfUV_apply, thetaOfUV_apply, electricOfUV_apply, Pi.mul_apply, Pi.sub_apply]
    field_simp
    ring
  · have hdelec := (hdv.neg).div ((hdu.pow 3).mul (hdu.sub hdv)) hden_elec
    refine (hdelec.congr_of_eventuallyEq (.of_forall fun s ↦ by
      simp [electricOfUV_apply])).congr_deriv ?_
    simp only [electricOfUV_apply, sigmaOfUV_apply, thetaOfUV_apply, rhoOfUV_apply,
      Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, Pi.neg_apply]
    field_simp
    ring

/-- The canonical Hamiltonian `szekeresUVHamiltonian` is conserved along any Hamiltonian
trajectory with `u t ≠ 0`. -/
theorem szekeresUVHamiltonian_conserves
    {x : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hx : HasDerivAt x
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
        szekeresUVHamiltonian (x t)) t)
    (hu : (x t).1 0 ≠ 0) :
    HasDerivAt (fun s ↦ szekeresUVHamiltonian (x s)) 0 t := by
  have hH := hasFDerivAt_szekeresUVHamiltonian hu
  refine (hH.comp_hasDerivAt t hx).congr_deriv ?_
  rw [← hH.fderiv]
  exact (TauCeti.stdSymplecticForm
    (V := EuclideanSpace ℝ (Fin 2))).fderiv_apply_hamiltonianVectorField
    szekeresUVHamiltonian (x t)

/-- Explicit flat isotropic (`v = 0`, `p_u = 0`) solution curve on `(-1, ∞)` for the
canonical Szekeres Hamiltonian `(ss.06)`, satisfying `u > 0`, `u ≠ v`, `θ ≠ 0`, and
`0 < ρ`. -/
theorem exists_szekeresUV_solution_interval :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      ∀ t ∈ Set.Ioi (-1 : ℝ),
        HasDerivAt x
          ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
            szekeresUVHamiltonian (x t)) t ∧
        (x t).1 0 ≠ 0 ∧ (x t).1 0 ≠ (x t).1 1 ∧
        thetaOfUV ((x t).1 0) ((x t).1 1) ((x t).2 0) ((x t).2 1) ≠ 0 ∧
        0 < rhoOfUV ((x t).1 0) ((x t).1 1) := by
  let c : ℝ := (9 / 2 : ℝ) ^ (1 / 3 : ℝ)
  let x : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := fun s ↦
    (WithLp.toLp 2 ![c * (s + 1) ^ (2 / 3 : ℝ), 0],
      WithLp.toLp 2 ![0, (2 / 3 : ℝ) * c * (s + 1) ^ (-1 / 3 : ℝ)])
  refine ⟨x, fun t ht ↦ ?_⟩
  have ht1 : 0 < t + 1 := by linarith [Set.mem_Ioi.mp ht]
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hc3 : c ^ 3 = 9 / 2 := by
    rw [show c ^ (3 : ℕ) = ((9 / 2 : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℝ) by norm_cast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hu_pos : 0 < (x t).1 0 := by
    simpa [x] using mul_pos hc_pos (Real.rpow_pos_of_pos ht1 _)
  have hu_ne : (x t).1 0 ≠ 0 := ne_of_gt hu_pos
  have hv_zero : (x t).1 1 = 0 := by simp [x]
  have hpu_zero : (x t).2 0 = 0 := by simp [x]
  have huv : (x t).1 0 ≠ (x t).1 1 := by rw [hv_zero]; exact hu_ne
  have hadd : HasDerivAt (fun s ↦ s + 1) 1 t := by
    simpa using (hasDerivAt_id t).add_const (1 : ℝ)
  have hdu : HasDerivAt (fun s ↦ c * (s + 1) ^ (2 / 3 : ℝ)) ((x t).2 1) t := by
    refine ((hadd.rpow_const (p := (2 / 3 : ℝ)) (Or.inl ht1.ne')).const_mul c).congr_deriv ?_
    simp only [x, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [show (2 / 3 : ℝ) - 1 = (-1 / 3 : ℝ) by norm_num]; ring
  have hdpv : HasDerivAt (fun s ↦ (2 / 3 : ℝ) * c * (s + 1) ^ (-1 / 3 : ℝ))
      (-1 / (x t).1 0 ^ 2) t := by
    refine ((hadd.rpow_const (p := (-1 / 3 : ℝ)) (Or.inl ht1.ne')).const_mul
      ((2 / 3 : ℝ) * c)).congr_deriv ?_
    simp only [x, Matrix.cons_val_zero]
    rw [show (-1 / 3 : ℝ) - 1 = -(4 / 3 : ℝ) by norm_num, mul_pow,
      show ((t + 1) ^ (2 / 3 : ℝ)) ^ 2 = (t + 1) ^ (4 / 3 : ℝ) by
        rw [← Real.rpow_natCast ((t + 1) ^ (2 / 3 : ℝ)) 2, ← Real.rpow_mul ht1.le]; norm_num,
      Real.rpow_neg ht1.le]
    have h1 : (t + 1) ^ (4 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht1 _).ne'
    have h2 : c ≠ 0 := hc_pos.ne'
    field_simp; rw [show 2 * c ^ 3 = 3 ^ 2 by rw [hc3]; norm_num]
  have hcurve1 : HasDerivAt (fun s ↦ (x s).1)
      (WithLp.toLp 2 ![(x t).2 1, (x t).2 0]) t := by
    refine (hasDerivAt_toLp (f := fun s i ↦ (x s).1 i) fun i ↦ ?_).congr_of_eventuallyEq
      (.of_forall fun s ↦ by ext j; simp)
    fin_cases i
    · exact hdu.congr_of_eventuallyEq (.of_forall fun s ↦ by simp [x])
    · simpa [x, hpu_zero] using hasDerivAt_const t (0 : ℝ)
  have hcurve2 : HasDerivAt (fun s ↦ (x s).2)
      (WithLp.toLp 2 ![2 * (x t).1 1 / (x t).1 0 ^ 3, -1 / (x t).1 0 ^ 2]) t := by
    refine (hasDerivAt_toLp (f := fun s i ↦ (x s).2 i) fun i ↦ ?_).congr_of_eventuallyEq
      (.of_forall fun s ↦ by ext j; simp)
    fin_cases i
    · rw [show 2 * (x t).1 1 / (x t).1 0 ^ 3 = 0 by simp [hv_zero]]
      simpa [x] using hasDerivAt_const t (0 : ℝ)
    · exact hdpv.congr_of_eventuallyEq (.of_forall fun s ↦ by simp [x])
  refine ⟨?_, hu_ne, huv, ?_, ?_⟩
  · rw [stdSymplecticForm_hamiltonianVectorField_szekeresUV hu_ne]
    exact hcurve1.prodMk hcurve2
  · have hpv_pos : 0 < (x t).2 1 := by
      simpa [x] using mul_pos (mul_pos (by norm_num) hc_pos) (Real.rpow_pos_of_pos ht1 _)
    rw [thetaOfUV_apply, hv_zero, hpu_zero, sub_zero,
      show (3 * (x t).1 0 - 2 * 0) * (x t).2 1 - (x t).1 0 * 0 =
        3 * (x t).1 0 * (x t).2 1 by ring]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero three_ne_zero hu_ne) hpv_pos.ne')
      (mul_ne_zero hu_ne hu_ne)
  · rw [rhoOfUV_apply, hv_zero, sub_zero]
    exact div_pos (by norm_num) (mul_pos (sq_pos_of_pos hu_pos) hu_pos)

/-- Non-vacuity witness for the canonical Szekeres Hamiltonian `(ss.06)` at `t = 0`. -/
theorem exists_szekeresUV_solution_point :
    ∃ (x : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) (t : ℝ),
      HasDerivAt x
        ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
          szekeresUVHamiltonian (x t)) t ∧
      (x t).1 0 ≠ 0 ∧ (x t).1 0 ≠ (x t).1 1 ∧
      thetaOfUV ((x t).1 0) ((x t).1 1) ((x t).2 0) ((x t).2 1) ≠ 0 ∧
      0 < rhoOfUV ((x t).1 0) ((x t).1 1) := by
  obtain ⟨x, hx⟩ := exists_szekeresUV_solution_interval
  exact ⟨x, 0, hx 0 (by norm_num)⟩

/-! ### GUP-deformed Hamiltonian conservation and uniform scaling `(md3)` -/

/-- Canonical Poisson bracket of the position coordinate `X_i(x, p) = x_i` and the modified GUP
momentum `P_j(x, p) = p_j (1 - β ‖p‖²)` with respect to `TauCeti.stdSymplecticForm`, yielding
`δ_{ij}(1 - β ‖p‖²) - 2 β p_i p_j` in correspondence with `(md1)`. -/
theorem stdSymplecticForm_poissonBracket_gupMomentum (d : ℕ) (β : ℝ) (i j : Fin d)
    (x : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin d))).poissonBracket
        (fun y ↦ y.1 i) (fun y ↦ y.2 j * (1 - β * ‖y.2‖ ^ 2)) x =
      (if i = j then (1 - β * ‖x.2‖ ^ 2) else 0) - 2 * β * x.2 i * x.2 j := by
  have hF : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ y.1 i)
      ((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).coprod (innerSL ℝ 0)) x := by
    refine ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x.1 i).comp x
      (hasFDerivAt_fst (𝕜 := ℝ) (p := x))).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun w ↦ ?_
    simp [EuclideanSpace.inner_single_left]
  let g : EuclideanSpace ℝ (Fin d) :=
    (1 - β * ‖x.2‖ ^ 2) • EuclideanSpace.single j (1 : ℝ) + (-2 * β * x.2 j) • x.2
  have hG : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        y.2 j * (1 - β * ‖y.2‖ ^ 2))
      ((innerSL ℝ 0).coprod (innerSL ℝ g)) x := by
    have hpj : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ y.2 j)
        ((PiLp.proj 2 (fun _ ↦ ℝ) j).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d))
            (EuclideanSpace ℝ (Fin d)))) x :=
      (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x.2 j).comp x (hasFDerivAt_snd (𝕜 := ℝ) (p := x))
    have hnorm : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ‖y.2‖ ^ 2)
        (2 • (innerSL ℝ x.2).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d))
            (EuclideanSpace ℝ (Fin d)))) x :=
      (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).norm_sq
    have hfac : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ 1 - β * ‖y.2‖ ^ 2)
        (-(β • (2 • (innerSL ℝ x.2).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d))
            (EuclideanSpace ℝ (Fin d)))))) x :=
      (hnorm.const_mul β).const_sub 1
    refine (hpj.mul hfac).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun w ↦ ?_
    simp only [ContinuousLinearMap.coprod_apply, add_apply, smul_apply, neg_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', PiLp.proj_apply,
      innerSL_apply_apply, inner_zero_left, inner_add_left, inner_smul_left,
      starRingEnd_apply, star_trivial, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, zero_add,
      g, EuclideanSpace.inner_single_left]
    ring
  rw [TauCeti.stdSymplecticForm_poissonBracket hF hG]
  simp only [inner_zero_left, sub_zero, g, inner_add_right, inner_smul_right,
    EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul,
    EuclideanSpace.single, PiLp.single_apply]
  split_ifs <;> ring

/-- Non-conservation of the literal positive-sign GUP Hamilton equation
(`ṗ = +(1 - β f(p)) ∂H/∂q` in `main.tex` lines 347 and 364): for `H(q, p) = (q² + p²) / 2`,
`q(t) = 1 + t`, `p(t) = 1 + t`, and `β = 0`, we have `q̇ = ∂H/∂p = 1` and `ṗ = +∂H/∂q = 1` at
`t = 0`, so `d/dt H(q(t), p(t)) = 2 ≠ 0`. This explains why `gupHamiltonianVectorField` uses the
standard symplectic sign from `TauCeti.stdSymplecticForm.hamiltonianVectorField`. -/
theorem gupLiteralSign_not_conserved :
    let H : ℝ × ℝ → ℝ := fun x ↦ (x.1 ^ 2 + x.2 ^ 2) / 2
    let q : ℝ → ℝ := fun t ↦ 1 + t
    let p : ℝ → ℝ := fun t ↦ 1 + t
    HasDerivAt q (deriv (fun r ↦ H (q 0, r)) (p 0)) 0 ∧
      HasDerivAt p (deriv (fun r ↦ H (r, p 0)) (q 0)) 0 ∧
      deriv (fun r ↦ H (q 0, r)) (p 0) = 1 ∧
      deriv (fun r ↦ H (r, p 0)) (q 0) = 1 ∧
      HasDerivAt (fun t ↦ H (q t, p t)) 2 0 ∧
      ¬ HasDerivAt (fun t ↦ H (q t, p t)) 0 0 := by
  intro H q p
  have hdp : HasDerivAt (fun r ↦ H (q 0, r)) 1 (p 0) := by
    have hd := (((hasDerivAt_id (p 0)).pow 2).const_add (q 0 ^ 2)).div_const 2
    refine (hd.congr_of_eventuallyEq (.of_forall fun r ↦ by simp [H])).congr_deriv ?_
    simp [p]
  have hdq : HasDerivAt (fun r ↦ H (r, p 0)) 1 (q 0) := by
    have hd := (((hasDerivAt_id (q 0)).pow 2).add_const (p 0 ^ 2)).div_const 2
    refine (hd.congr_of_eventuallyEq (.of_forall fun r ↦ by simp [H])).congr_deriv ?_
    simp [q]
  have hq : HasDerivAt q 1 0 := by
    simpa [q] using (hasDerivAt_id (0 : ℝ)).const_add 1
  have hp : HasDerivAt p 1 0 := by
    simpa [p] using (hasDerivAt_id (0 : ℝ)).const_add 1
  have hH : HasDerivAt (fun t ↦ H (q t, p t)) 2 0 := by
    have hd := ((hq.pow 2).add (hp.pow 2)).div_const 2
    refine (hd.congr_of_eventuallyEq (.of_forall fun t ↦ by simp [H])).congr_deriv ?_
    simp [q, p]
  refine ⟨?_, ?_, hdp.deriv, hdq.deriv, hH, ?_⟩
  · rw [hdp.deriv]; exact hq
  · rw [hdq.deriv]; exact hp
  · intro h0
    have heq := hH.unique h0
    norm_num at heq

/-- Along any integral curve of the GUP-deformed Hamiltonian vector field `(md3)`, the time
derivative of every differentiable observable `F` equals `(1 - β f(p))` times its undeformed
Poisson bracket `{F, H}`. -/
theorem gupDeformedHamiltonian_uniform_scaling {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {β : ℝ} {f : V → ℝ}
    {H F : V × V → ℝ} {x : ℝ → V × V} {t : ℝ}
    (hF : DifferentiableAt ℝ F (x t))
    (hx : HasDerivAt x (gupHamiltonianVectorField β f H (x t)) t) :
    HasDerivAt (fun s ↦ F (x s))
      ((1 - β * f (x t).2) * (TauCeti.stdSymplecticForm (V := V)).poissonBracket F H (x t))
      t := by
  have hcomp := hF.hasFDerivAt.comp_hasDerivAt t hx
  refine hcomp.congr_deriv ?_
  rw [gupHamiltonianVectorField_apply, map_smul, smul_eq_mul,
    ← TauCeti.SymplecticForm.poissonBracket_eq_fderiv]

/-- The Hamiltonian `H` itself is conserved along any integral curve of the GUP-deformed
Hamiltonian vector field `(md3)`. -/
theorem gupHamiltonianVectorField_conserves {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {β : ℝ} {f : V → ℝ}
    {H : V × V → ℝ} {x : ℝ → V × V} {t : ℝ}
    (hH : DifferentiableAt ℝ H (x t))
    (hx : HasDerivAt x (gupHamiltonianVectorField β f H (x t)) t) :
    HasDerivAt (fun s ↦ H (x s)) 0 t := by
  simpa [TauCeti.SymplecticForm.poissonBracket_self] using
    gupDeformedHamiltonian_uniform_scaling hH hx

/-! ### Discrepancy refutations and repairs for `(ss.07)-(ss.15)` and `(md3) -> (ms.01)-(ms.04)` -/

/-- Exact inverse `momentaOfThetaSigmaExact` recovers `(θ, σ)` from `(thetaOfMomenta,
sigmaOfMomenta)` whenever `0 < ρ`. -/
theorem momentaOfThetaSigmaExact_comp {ρ Z θ σ : ℝ} (hρ : 0 < ρ) :
    let p := momentaOfThetaSigmaExact ρ Z θ σ
    thetaOfMomenta ρ Z p.1 p.2 = θ ∧ sigmaOfMomenta ρ Z p.1 p.2 = σ := by
  have hexp : Real.exp Z * Real.exp (-Z) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hrpow : ρ ^ (2 / 3 : ℝ) * ρ ^ (-2 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_add hρ]
    norm_num
  simp only [momentaOfThetaSigmaExact_apply, thetaOfMomenta_apply, sigmaOfMomenta_apply]
  constructor
  · rw [show (1 / 27 : ℝ) * Real.exp Z * ρ ^ (2 / 3 : ℝ) *
        (12 * (Real.exp (-Z) * ρ ^ (-2 / 3 : ℝ) * (2 * θ + 3 * σ)) +
          3 * Real.exp (-Z) * ρ ^ (-2 / 3 : ℝ) * (θ - 12 * σ)) =
        (Real.exp Z * Real.exp (-Z)) * (ρ ^ (2 / 3 : ℝ) * ρ ^ (-2 / 3 : ℝ)) * θ by ring,
      hexp, hrpow, one_mul, one_mul]
  · rw [show (1 / 81 : ℝ) * Real.exp Z * ρ ^ (2 / 3 : ℝ) *
        (3 * (Real.exp (-Z) * ρ ^ (-2 / 3 : ℝ) * (2 * θ + 3 * σ)) -
          2 * (3 * Real.exp (-Z) * ρ ^ (-2 / 3 : ℝ) * (θ - 12 * σ))) =
        (Real.exp Z * Real.exp (-Z)) * (ρ ^ (2 / 3 : ℝ) * ρ ^ (-2 / 3 : ℝ)) * σ by ring,
      hexp, hrpow, one_mul, one_mul]

/-- Exact left-inverse identity: `momentaOfThetaSigmaExact` recovers `(pρ, pZ)` from
`(thetaOfMomenta, sigmaOfMomenta)` whenever `0 < ρ`. -/
theorem momentaOfThetaSigmaExact_leftInverse {ρ Z pρ pZ : ℝ} (hρ : 0 < ρ) :
    momentaOfThetaSigmaExact ρ Z (thetaOfMomenta ρ Z pρ pZ) (sigmaOfMomenta ρ Z pρ pZ) =
      (pρ, pZ) := by
  have hexp : Real.exp (-Z) * Real.exp Z = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hrpow : ρ ^ (-2 / 3 : ℝ) * ρ ^ (2 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_add hρ]
    norm_num
  simp only [momentaOfThetaSigmaExact_apply, thetaOfMomenta_apply, sigmaOfMomenta_apply]
  ext
  · rw [show Real.exp (-Z) * ρ ^ (-2 / 3 : ℝ) *
        (2 * (1 / 27 * Real.exp Z * ρ ^ (2 / 3 : ℝ) * (12 * pρ + pZ)) +
          3 * (1 / 81 * Real.exp Z * ρ ^ (2 / 3 : ℝ) * (3 * pρ - 2 * pZ))) =
        (Real.exp (-Z) * Real.exp Z) * (ρ ^ (-2 / 3 : ℝ) * ρ ^ (2 / 3 : ℝ)) * pρ by ring,
      hexp, hrpow, one_mul, one_mul]
  · rw [show 3 * Real.exp (-Z) * ρ ^ (-2 / 3 : ℝ) *
        (1 / 27 * Real.exp Z * ρ ^ (2 / 3 : ℝ) * (12 * pρ + pZ) -
          12 * (1 / 81 * Real.exp Z * ρ ^ (2 / 3 : ℝ) * (3 * pρ - 2 * pZ))) =
        (Real.exp (-Z) * Real.exp Z) * (ρ ^ (-2 / 3 : ℝ) * ρ ^ (2 / 3 : ℝ)) * pZ by ring,
      hexp, hrpow, one_mul, one_mul]

/-- Counterexample refuting the literal inverse formulas `(ss.11)-(ss.12)`: at
`(ρ, Z, θ, σ) = (1, 0, 1, 1)`, substituting `momentaOfThetaSigmaPaper 1 0 1 1 = (-1, -39)`
into `(ss.09)-(ss.10)` yields `-17 / 9 ≠ 1` and `25 / 27 ≠ 1`. -/
theorem momentaOfThetaSigmaPaper_not_inverse :
    let p := momentaOfThetaSigmaPaper 1 0 1 1
    thetaOfMomenta 1 0 p.1 p.2 ≠ 1 ∧ sigmaOfMomenta 1 0 p.1 p.2 ≠ 1 := by
  simp only [momentaOfThetaSigmaPaper_apply, thetaOfMomenta_apply, sigmaOfMomenta_apply]
  norm_num

/-- Partial derivative of `rhoZHamiltonianPaper` with respect to `p_ρ` matches
`thetaOfMomenta`, which disagrees in sign and density factor with `(ss.01)` (`ρ̇ = -θ ρ`). -/
theorem hasDerivAt_rhoZHamiltonianPaper_pRho (ρ Z pρ pZ : ℝ) :
    HasDerivAt (fun q ↦ rhoZHamiltonianPaper ρ Z q pZ) (thetaOfMomenta ρ Z pρ pZ) pρ := by
  have h1 := (((hasDerivAt_id pρ).const_mul 6).sub_const pZ).const_mul
    ((1 / 81 : ℝ) * ρ ^ (2 / 3 : ℝ) * Real.exp Z)
  have h2 := ((hasDerivAt_id pρ).const_mul 3).add_const pZ
  have hc := hasDerivAt_const pρ
    ((1 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ) * Real.exp (-4 * Z) * (3 - 9 * Real.exp (3 * Z)))
  refine ((h1.mul h2).add hc).congr_of_eventuallyEq (.of_forall fun q ↦ by
    simp [rhoZHamiltonianPaper_apply]) |>.congr_deriv ?_
  rw [thetaOfMomenta_apply]
  dsimp only [id_eq]
  ring

/-- Partial derivative of `rhoZHamiltonianPaper` with respect to `p_Z` matches
`sigmaOfMomenta`. -/
theorem hasDerivAt_rhoZHamiltonianPaper_pZ (ρ Z pρ pZ : ℝ) :
    HasDerivAt (fun q ↦ rhoZHamiltonianPaper ρ Z pρ q) (sigmaOfMomenta ρ Z pρ pZ) pZ := by
  have h1 := ((hasDerivAt_const pZ (6 * pρ)).sub (hasDerivAt_id pZ)).const_mul
    ((1 / 81 : ℝ) * ρ ^ (2 / 3 : ℝ) * Real.exp Z)
  have h2 := (hasDerivAt_const pZ (3 * pρ)).add (hasDerivAt_id pZ)
  have hc := hasDerivAt_const pZ
    ((1 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ) * Real.exp (-4 * Z) * (3 - 9 * Real.exp (3 * Z)))
  refine ((h1.mul h2).add hc).congr_of_eventuallyEq (.of_forall fun q ↦ by
    simp [rhoZHamiltonianPaper_apply]) |>.congr_deriv ?_
  rw [sigmaOfMomenta_apply]
  simp only [Pi.add_apply, Pi.sub_apply, id_eq]
  ring

/-- Counterexample and structural refutation of `(ss.07)-(ss.08)` relative to `(ss.01)` and
`(ss.09)`: `(ss.08)` writes `θ = -ρ̇`, which contradicts `(ss.01)` `ρ̇ = -θ ρ` whenever `ρ ≠ 1` and
`θ ≠ 0`; moreover `∂h/∂p_ρ = thetaOfMomenta = θ`, contradicting both `ρ̇ = -θ` (when `θ ≠ 0`) and
`ρ̇ = -θ ρ` (when `ρ ≠ -1` and `θ ≠ 0`). Witnessed explicitly at `(ρ, Z, θ, p_ρ, p_Z) = (2, 0, 1,
27 / (12 * 2^(2/3)), 0)`. -/
theorem ss07_ss08_incompatible_with_ss01 :
    (∀ {ρ θ σ ℰ : ℝ → ℝ} {t : ℝ}, IsSzekeresSystemAt ρ θ σ ℰ t →
      ρ t ≠ 1 → θ t ≠ 0 → ¬ HasDerivAt ρ (-(θ t)) t) ∧
    (∀ {ρ Z pρ pZ θ : ℝ}, θ = thetaOfMomenta ρ Z pρ pZ →
      ρ ≠ -1 → θ ≠ 0 →
      deriv (fun q ↦ rhoZHamiltonianPaper ρ Z q pZ) pρ ≠ -(θ * ρ) ∧
        deriv (fun q ↦ rhoZHamiltonianPaper ρ Z q pZ) pρ ≠ -θ) ∧
    (thetaOfMomenta 2 0 (27 / (12 * (2 : ℝ) ^ (2 / 3 : ℝ))) 0 = 1 ∧
      deriv (fun q ↦ rhoZHamiltonianPaper 2 0 q 0) (27 / (12 * (2 : ℝ) ^ (2 / 3 : ℝ))) = 1 ∧
      deriv (fun q ↦ rhoZHamiltonianPaper 2 0 q 0) (27 / (12 * (2 : ℝ) ^ (2 / 3 : ℝ))) ≠
        -(1 * 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ρ θ σ ℰ t hsys hρ1 hθ0 hss08
    have hρ := (isSzekeresSystemAt_iff.mp hsys).1
    have heq := hρ.unique hss08
    have hzero : θ t * (1 - ρ t) = 0 := by linarith
    rcases mul_eq_zero.mp hzero with h | h
    · exact hθ0 h
    · exact hρ1 (by linarith)
  · intro ρ Z pρ pZ θ hθ hρ1 hθ0
    rw [(hasDerivAt_rhoZHamiltonianPaper_pRho ρ Z pρ pZ).deriv, ← hθ]
    refine ⟨?_, ?_⟩
    · intro h; apply hθ0
      have hzero : θ * (1 + ρ) = 0 := by linarith
      rcases mul_eq_zero.mp hzero with h0 | h1
      · exact h0
      · exact absurd (by linarith) hρ1
    · intro h; apply hθ0; linarith
  · let p : ℝ := 27 / (12 * (2 : ℝ) ^ (2 / 3 : ℝ))
    have hrpow : (2 : ℝ) ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hth : thetaOfMomenta 2 0 p 0 = 1 := by
      simp only [thetaOfMomenta_apply, Real.exp_zero, p]
      field_simp [hrpow]; ring
    have hd : deriv (fun q ↦ rhoZHamiltonianPaper 2 0 q 0) p = 1 := by
      rw [(hasDerivAt_rhoZHamiltonianPaper_pRho 2 0 p 0).deriv, hth]
    exact ⟨hth, hd, by rw [hd]; norm_num⟩

/-- Counterexample refuting `(ss.14)` as Hamilton's equation `ṗ_ρ = -∂h/∂ρ` for `(ss.07)`:
at `(ρ, Z, p_ρ, p_Z) = (1, 0, 1, 0)`, `-∂h/∂ρ = 73 / 54`, whereas `(ss.14)` evaluates to
`23 / 27`. -/
theorem rhoZHamiltonianPaper_deriv_ne_ss14_ss15 :
    -deriv (fun r ↦ rhoZHamiltonianPaper r 0 1 0) 1 ≠
      -(1 / 6 * Real.exp 0 * (3 - 9) + 2 / 243 * 6 * 3) := by
  have hr1 := (hasDerivAt_id (1 : ℝ)).rpow_const (p := (2 / 3 : ℝ)) (Or.inl one_ne_zero)
  have hr2 := (hasDerivAt_id (1 : ℝ)).rpow_const (p := (1 / 2 : ℝ)) (Or.inl one_ne_zero)
  have h1 := ((hr1.const_mul (1 / 81 : ℝ)).mul_const (Real.exp 0)).mul_const (6 : ℝ)
    |>.mul_const (3 : ℝ)
  have h2 := ((hr2.const_mul (1 / 2 : ℝ)).mul_const (Real.exp (-4 * 0))).mul_const
    (3 - 9 * Real.exp (3 * 0))
  have hd : HasDerivAt (fun r ↦ rhoZHamiltonianPaper r 0 1 0) _ 1 :=
    (h1.add h2).congr_of_eventuallyEq (.of_forall fun r ↦ by simp [rhoZHamiltonianPaper_apply])
  rw [hd.deriv, Real.exp_zero]; norm_num

/-- Counterexample refuting `(ss.15)` as Hamilton's equation `ṗ_Z = -∂h/∂Z` for `(ss.07)`:
at `(ρ, Z, p_ρ, p_Z) = (64, 0, 1, 0)`, `-∂h/∂Z = 76 / 9`, whereas `(ss.15)` evaluates to
`22 / 9`. -/
theorem rhoZHamiltonianPaper_derivZ_ne_ss15 :
    -deriv (fun z ↦ rhoZHamiltonianPaper 64 z 1 0) 0 ≠
      -(1 / 81 * (64 : ℝ) ^ (2 / 3 : ℝ) * Real.exp 0 * 6 * 3 +
        3 / 2 * Real.exp 0 * (64 : ℝ) ^ (1 / 3 : ℝ) * (-4 + 3 * Real.exp 0)) := by
  have hz1 := Real.hasDerivAt_exp 0
  have hz2 : HasDerivAt (fun z : ℝ ↦ Real.exp (-4 * z)) (-4 * Real.exp 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-4 : ℝ)).exp
  have hz3 : HasDerivAt (fun z : ℝ ↦ 3 - 9 * Real.exp (3 * z)) (-27 * Real.exp 0) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).const_mul (3 : ℝ)).exp).const_mul (9 : ℝ)
    refine ((hasDerivAt_const (0 : ℝ) 3).sub h).congr_of_eventuallyEq
      (.of_forall fun z ↦ by simp) |>.congr_deriv ?_
    simp only [id_eq, mul_zero, Real.exp_zero]; ring
  have h1 := ((hz1.const_mul ((1 / 81 : ℝ) * (64 : ℝ) ^ (2 / 3 : ℝ))).mul_const (6 : ℝ)).mul_const
    (3 : ℝ)
  have h2 := (hz2.mul hz3).const_mul ((1 / 2 : ℝ) * (64 : ℝ) ^ (1 / 2 : ℝ))
  have hd : HasDerivAt (fun z ↦ rhoZHamiltonianPaper 64 z 1 0) _ 0 :=
    (h1.add h2).congr_of_eventuallyEq (.of_forall fun z ↦ by
      simp [rhoZHamiltonianPaper_apply]; ring)
  rw [hd.deriv, Real.exp_zero,
    show (64 : ℝ) ^ (2 / 3 : ℝ) = 16 by
      rw [show (64 : ℝ) = (4 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num,
    show (64 : ℝ) ^ (1 / 2 : ℝ) = 8 by
      rw [show (64 : ℝ) = (8 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num,
    show (64 : ℝ) ^ (1 / 3 : ℝ) = 4 by
      rw [show (64 : ℝ) = (4 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num]
  norm_num

/-- Incompatibility of `(md3)` with `(ms.01)`: along any integral curve of
`gupHamiltonianVectorField β f H`, uniform `(1 - β f)` scaling forces any observable `ρ_obs`
with classical bracket `{ρ_obs, H} = -ρ θ` to satisfy `ρ̇ = -(1 - β f) ρ θ`, which cannot
equal `-(1 + β f) ρ θ` from `(ms.01)` whenever `β * f (x t).2 ≠ 0` and `ρ θ ≠ 0`. -/
theorem gupScaling_incompatible_with_ms01 {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {β : ℝ} {f : V → ℝ}
    {H ρ_obs : V × V → ℝ} {x : ℝ → V × V} {θ : ℝ → ℝ} {t : ℝ}
    (hρ_diff : DifferentiableAt ℝ ρ_obs (x t))
    (hx : HasDerivAt x (gupHamiltonianVectorField β f H (x t)) t)
    (hpb : (TauCeti.stdSymplecticForm (V := V)).poissonBracket ρ_obs H (x t) =
      -(ρ_obs (x t) * θ t))
    (hbf : β * f (x t).2 ≠ 0) (hρ0 : ρ_obs (x t) ≠ 0) (hθ0 : θ t ≠ 0) :
    ¬ HasDerivAt (fun s ↦ ρ_obs (x s))
        (-(1 + β * f (x t).2) * (ρ_obs (x t) * θ t)) t := by
  intro hms01
  have hactual := gupDeformedHamiltonian_uniform_scaling hρ_diff hx
  rw [hpb] at hactual
  have heq := hms01.unique hactual
  have hzero : 2 * (β * f (x t).2) * (ρ_obs (x t) * θ t) = 0 := by linarith
  simp [hbf, hρ0, hθ0] at hzero

/-- Even for an arbitrary uniform scaling `c • X_H` of a Hamiltonian vector field (including
`gupHamiltonianVectorField β' f' H` for any `β', f', H`), no integral curve can simultaneously
realize both `(ms.01)` (`ρ̇ = -(1 + β f) ρ θ`) and `(ms.02)` (`Ż = (1 - β f) σ`) for
observables whose undeformed Poisson brackets are `-ρ θ` and `σ` when `β f ≠ 0`, `ρ θ ≠ 0`,
and `σ ≠ 0`. -/
theorem gupUniformScaling_incompatible_with_ms01_ms02 {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {β c fval : ℝ}
    {H ρ_obs Z_obs : V × V → ℝ} {x : ℝ → V × V} {θ σ : ℝ → ℝ} {t : ℝ}
    (hρ_diff : DifferentiableAt ℝ ρ_obs (x t)) (hZ_diff : DifferentiableAt ℝ Z_obs (x t))
    (hx : HasDerivAt x (c • (TauCeti.stdSymplecticForm (V := V)).hamiltonianVectorField H (x t))
      t)
    (hpb_rho : (TauCeti.stdSymplecticForm (V := V)).poissonBracket ρ_obs H (x t) =
      -(ρ_obs (x t) * θ t))
    (hpb_Z : (TauCeti.stdSymplecticForm (V := V)).poissonBracket Z_obs H (x t) = σ t)
    (hbf : β * fval ≠ 0) (hρ0 : ρ_obs (x t) ≠ 0) (hθ0 : θ t ≠ 0) (hσ0 : σ t ≠ 0) :
    ¬ (HasDerivAt (fun s ↦ ρ_obs (x s)) (-(1 + β * fval) * (ρ_obs (x t) * θ t)) t ∧
        HasDerivAt (fun s ↦ Z_obs (x s)) ((1 - β * fval) * σ t) t) := by
  rintro ⟨h1, h2⟩
  have h1' : HasDerivAt (fun s ↦ ρ_obs (x s)) (c * -(ρ_obs (x t) * θ t)) t := by
    refine (hρ_diff.hasFDerivAt.comp_hasDerivAt t hx).congr_deriv ?_
    rw [map_smul, smul_eq_mul, ← TauCeti.SymplecticForm.poissonBracket_eq_fderiv, hpb_rho]
  have h2' : HasDerivAt (fun s ↦ Z_obs (x s)) (c * σ t) t := by
    refine (hZ_diff.hasFDerivAt.comp_hasDerivAt t hx).congr_deriv ?_
    rw [map_smul, smul_eq_mul, ← TauCeti.SymplecticForm.poissonBracket_eq_fderiv, hpb_Z]
  have eq1 := h1.unique h1'
  have eq2 := h2.unique h2'
  have hc1 : (c - (1 + β * fval)) * (ρ_obs (x t) * θ t) = 0 := by linarith
  have hc2 : (c - (1 - β * fval)) * σ t = 0 := by linarith
  simp [hρ0, hθ0, hσ0, sub_eq_zero] at hc1 hc2
  apply hbf; linarith

/-- Specialization to `V = ℝ` showing `IsModifiedSzekeresSystemAt` cannot arise from
`gupHamiltonianVectorField β f H` when `{ρ_obs, H} = -ρ θ`, `β * f (x t).2 ≠ 0`,
`ρ_obs (x t) ≠ 0`, and `θ t ≠ 0`. -/
theorem not_isModifiedSzekeresSystemAt_of_gupHamiltonian {β : ℝ} {f : ℝ → ℝ}
    {H ρ_obs : ℝ × ℝ → ℝ} {x : ℝ → ℝ × ℝ} {Z θ σ ℰ : ℝ → ℝ} {t : ℝ}
    (hρ_diff : DifferentiableAt ℝ ρ_obs (x t))
    (hx : HasDerivAt x (gupHamiltonianVectorField β f H (x t)) t)
    (hpb : (TauCeti.stdSymplecticForm (V := ℝ)).poissonBracket ρ_obs H (x t) =
      -(ρ_obs (x t) * θ t))
    (hbf : β * f (x t).2 ≠ 0) (hρ0 : ρ_obs (x t) ≠ 0) (hθ0 : θ t ≠ 0) :
    ¬ IsModifiedSzekeresSystemAt β f (fun s ↦ ρ_obs (x s)) Z θ σ ℰ (fun s ↦ (x s).2) t := by
  intro hsys
  rw [isModifiedSzekeresSystemAt_iff] at hsys
  exact gupScaling_incompatible_with_ms01 hρ_diff hx hpb hbf hρ0 hθ0 hsys.1

end Papers.arxiv_2502_11189
