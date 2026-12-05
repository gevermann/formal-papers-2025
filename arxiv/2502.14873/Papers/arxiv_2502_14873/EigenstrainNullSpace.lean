module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Wensrich, Sean Holman, William
   Lionheart, Vladimir Luzin, Dylan Cuskelly, Oliver Kirstein, Filomena Salvemini,
   "Well-posedness and trivial solutions to inverse eigenstrain problems", arXiv:2502.14873
   (v1), https://arxiv.org/abs/2502.14873. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_14873.DomainDivergence
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Null Space, Compatibility, and Range-Null Decomposition of Eigenstrain Fields

This module formalizes Sections 2–4, 6, and 7.3 of Wensrich et al. (`arXiv:2502.14873v1`):
- Forward and inverse eigenstrain boundary value problems
  (`\eqref{StrainDisp}`–`\eqref{BoundaryCondition}`);
- Infinitesimal rigid body motions and characterization of $\ker(\nabla_s)$ on convex open sets;
- **Theorem 1**: characterization of stress-free null eigenstrains as
  symmetric gradients $\epsilon^* = \nabla_s U^*$;
- Saint-Venant compatibility operator $[W\epsilon^*]_{ijkl}$ and Beltrami / Maxwell
  incompatibility operator $\mathcal{R}\Lambda = \nabla \times (\nabla \times \Lambda)^T$
  (`\eqref{MaxwellEigenstrain}`);
- $C$-weighted strain-energy inner product $\langle a, b \rangle_C$ (`\eqref{InnerProd}`),
  orthogonal range-null decomposition $L^2(\mathcal{S}^2; \Omega) = W \oplus W^C$
  (`\eqref{Decomp}`), the trivial inverse solution $\epsilon^{*\perp_C} = -S:\sigma$, and the
  bounded Helmholtz boundary value problem (`\eqref{DecompPDE1}`).
-/

namespace Papers.arxiv_2502_14873

open MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise

public section

/-! ### 1. Forward and Inverse Eigenstrain Boundary Value Problems -/

/-- Kinematic strain decomposition $\nabla_s U^T = \epsilon + \epsilon^*$ on $\Omega$
(`\eqref{StrainDisp}`, `\eqref{StrainDecomp}`). -/
@[expose] def TotalStrainCompat (Ω : DomainFlux) (U_T : Vec3 → Vec3)
    (ε ε_star : Vec3 → Tensor3) : Prop :=
  ∀ x ∈ Ω.domain, symmGrad U_T x = ε x + ε_star x

/-- Static mechanical equilibrium $\mathrm{Div}\,\sigma = 0$ in $\Omega$ and no-traction boundary
condition $\sigma \cdot n = 0$ on $\partial\Omega$ (`\eqref{NoTraction}`, `\eqref{Equilibrium}`). -/
@[expose] def IsEquilibriumStress (Ω : DomainFlux) (σ : Vec3 → Tensor3) : Prop :=
  (∀ x ∈ Ω.domain, tensorDiv σ x = 0) ∧
    (∀ x ∈ Ω.boundary, tensorMulVec (σ x) (Ω.normal x) = 0)

/-- A $C^2$ total displacement field $U^T$ solves the forward eigenstrain boundary value problem
for stiffness $C$ and eigenstrain $\epsilon^*$ (`\eqref{EquilibriumEigenstrain}`,
`\eqref{BoundaryCondition}`). -/
@[expose] def SolvesForwardEigenstrain (Ω : DomainFlux) (C : ElasticityLaw)
    (ε_star : Vec3 → Tensor3) (U_T : Vec3 → Vec3) : Prop :=
  ContDiff ℝ 2 U_T ∧
    (∀ x ∈ Ω.domain,
      tensorDiv (fun y => C.stiffness (symmGrad U_T y)) x =
        tensorDiv (fun y => C.stiffness (ε_star y)) x) ∧
    (∀ x ∈ Ω.boundary,
      tensorMulVec (C.stiffness (symmGrad U_T x)) (Ω.normal x) =
        tensorMulVec (C.stiffness (ε_star x)) (Ω.normal x))

private theorem contDiff_symmGrad {U : Vec3 → Vec3} (hU : ContDiff ℝ 2 U) :
    ContDiff ℝ 1 (symmGrad U) := by
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  simp only [symmGrad_apply]
  have hi : ContDiff ℝ 1 (partialDeriv j (fun y => U y i)) :=
    ((contDiff_vec3_coord hU i).fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have hj : ContDiff ℝ 1 (partialDeriv i (fun y => U y j)) :=
    ((contDiff_vec3_coord hU j).fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  exact contDiff_const.mul (hi.add hj)

private theorem contDiff_linearMap_tensor {L : Tensor3 →ₗ[ℝ] Tensor3} {A : Vec3 → Tensor3}
    (hA : ContDiff ℝ 1 A) : ContDiff ℝ 1 (fun x => L (A x)) :=
  L.toContinuousLinearMap.contDiff.comp hA

/-- Equivalence between `SolvesForwardEigenstrain` for $U^T$ and static equilibrium
(`IsEquilibriumStress`) of $\sigma = C : (\nabla_s U^T - \epsilon^*)$. -/
theorem forward_bvp_iff_equilibrium (Ω : DomainFlux) (C : ElasticityLaw)
    (ε_star : Vec3 → Tensor3) (hε_c1 : ContDiff ℝ 1 ε_star)
    (U_T : Vec3 → Vec3) (hUT_c2 : ContDiff ℝ 2 U_T) :
    SolvesForwardEigenstrain Ω C ε_star U_T ↔
      IsEquilibriumStress Ω (fun x => C.stiffness (symmGrad U_T x - ε_star x)) := by
  have hstiff_eq : (fun x => C.stiffness (symmGrad U_T x - ε_star x)) =
      fun x => C.stiffness (symmGrad U_T x) - C.stiffness (ε_star x) := by
    ext x i j
    simp [map_sub]
  have hC1 : ContDiff ℝ 1 (fun x => C.stiffness (symmGrad U_T x)) :=
    contDiff_linearMap_tensor (contDiff_symmGrad hUT_c2)
  have hC2 : ContDiff ℝ 1 (fun x => C.stiffness (ε_star x)) :=
    contDiff_linearMap_tensor hε_c1
  have hd1 : ∀ x a b, DifferentiableAt ℝ (fun y => C.stiffness (symmGrad U_T y) a b) x :=
    fun x a b =>
      ((contDiff_pi.mp (contDiff_pi.mp hC1 a) b).differentiable one_ne_zero).differentiableAt
  have hd2 : ∀ x a b, DifferentiableAt ℝ (fun y => C.stiffness (ε_star y) a b) x :=
    fun x a b =>
      ((contDiff_pi.mp (contDiff_pi.mp hC2 a) b).differentiable one_ne_zero).differentiableAt
  constructor
  · rintro ⟨_, heq, hbc⟩
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [hstiff_eq, tensorDiv_sub (hd1 x) (hd2 x), heq x hx, sub_self]
    · simp only [map_sub, tensorMulVec_sub_left, hbc x hx, sub_self]
  · rintro ⟨heq, hbc⟩
    refine ⟨hUT_c2, fun x hx => ?_, fun x hx => ?_⟩
    · have h0 := heq x hx
      rw [hstiff_eq, tensorDiv_sub (hd1 x) (hd2 x), sub_eq_zero] at h0
      exact h0
    · have h0 := hbc x hx
      simp only [map_sub, tensorMulVec_sub_left, sub_eq_zero] at h0
      exact h0

/-! ### 2. Infinitesimal Rigid Body Motions and Kernel of `symmGrad` -/

/-- Three-dimensional cross product $\omega \times x$. -/
@[expose] noncomputable def cross3 (ω x : Vec3) : Vec3 :=
  mkVec3 (ω 1 * x 2 - ω 2 * x 1) (ω 2 * x 0 - ω 0 * x 2) (ω 0 * x 1 - ω 1 * x 0)

@[simp] theorem cross3_apply_zero (ω x : Vec3) : cross3 ω x 0 = ω 1 * x 2 - ω 2 * x 1 := rfl
@[simp] theorem cross3_apply_one (ω x : Vec3) : cross3 ω x 1 = ω 2 * x 0 - ω 0 * x 2 := rfl
@[simp] theorem cross3_apply_two (ω x : Vec3) : cross3 ω x 2 = ω 0 * x 1 - ω 1 * x 0 := rfl

/-- An infinitesimal rigid body displacement field $U(x) = a + \omega \times x$
(Section 3, line 196). -/
@[expose] def IsInfinitesimalRigidBody (U : Vec3 → Vec3) : Prop :=
  ∃ (a ω : Vec3), ∀ x : Vec3, U x = a + cross3 ω x

/-- Every infinitesimal rigid body displacement has identically vanishing symmetric gradient
$\nabla_s (a + \omega \times x) = 0$. -/
theorem symmGrad_rigidBody_eq_zero (a ω : Vec3) :
    symmGrad (fun x => a + cross3 ω x) = 0 := by
  have hlin : ∀ (i j : Fin 3) (x : Vec3),
      partialDeriv j (fun y => (a + cross3 ω y) i) x =
        (a + cross3 ω (basisVec3 j)) i - a i := by
    intro i j x
    let L : Vec3 →ₗ[ℝ] ℝ :=
      { toFun := fun v => cross3 ω v i
        map_add' := fun u v => by fin_cases i <;> simp <;> ring
        map_smul' := fun c v => by fin_cases i <;> simp <;> ring }
    let cL : Vec3 →L[ℝ] ℝ := L.toContinuousLinearMap
    have hfn : (fun y => (a + cross3 ω y) i) = fun y => a i + cL y := by
      ext y; simp [cL, L]
    rw [hfn, partialDeriv_def, fderiv_const_add, ContinuousLinearMap.fderiv]
    simp [cL, L]
  ext x i j
  rw [symmGrad_apply, hlin i j x, hlin j i x]
  fin_cases i <;> fin_cases j <;> simp [basisVec3_apply]

/-- Conversely, on any open convex domain $S \subseteq \mathbb{R}^3$, any $C^2$ vector field $U$
with $\nabla_s U = 0$ on $S$ is an infinitesimal rigid body motion $U(x) = a + \omega \times x$
on $S$ (Section 3, line 196). -/
theorem rigidBody_of_symmGrad_eq_zero_on_convex {S : Set Vec3} (hS_open : IsOpen S)
    (hS_conv : Convex ℝ S) (hx₀ : ∃ x₀ ∈ S, True)
    (U : Vec3 → Vec3) (hU_c2 : ContDiff ℝ 2 U)
    (hker : ∀ x ∈ S, symmGrad U x = 0) :
    ∃ (a ω : Vec3), ∀ x ∈ S, U x = a + cross3 ω x := by
  obtain ⟨x₀, hx₀S, _⟩ := hx₀
  have hskew : ∀ x ∈ S, ∀ i j : Fin 3,
      partialDeriv j (fun y => U y i) x + partialDeriv i (fun y => U y j) x = 0 := by
    intro x hx i j
    have h0 := congr_arg (fun M : Tensor3 => M i j) (hker x hx)
    simp only [symmGrad_apply, Matrix.zero_apply] at h0
    linarith
  have hd_c1 : ∀ i j : Fin 3, ContDiff ℝ 1 (partialDeriv j (fun y => U y i)) := fun i j =>
    ((contDiff_vec3_coord hU_c2 i).fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have hsecond_zero : ∀ x ∈ S, ∀ i j k : Fin 3,
      partialDeriv k (partialDeriv j (fun y => U y i)) x = 0 := by
    intro x hx i j k
    have hderiv_sum : ∀ a b c : Fin 3,
        partialDeriv c (partialDeriv b (fun y => U y a)) x +
          partialDeriv c (partialDeriv a (fun y => U y b)) x = 0 := by
      intro a b c
      have hfn_eq : Set.EqOn (fun y => partialDeriv b (fun z => U z a) y +
          partialDeriv a (fun z => U z b) y) 0 S := fun y hy => hskew y hy a b
      have hfderiv_eq : fderiv ℝ (fun y => partialDeriv b (fun z => U z a) y +
          partialDeriv a (fun z => U z b) y) x = fderiv ℝ (0 : Vec3 → ℝ) x :=
        Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (hS_open.mem_nhds hx) hfn_eq)
      have h1 := congr_arg (fun L : Vec3 →L[ℝ] ℝ => L (basisVec3 c)) hfderiv_eq
      have hsum : partialDeriv c (fun y => partialDeriv b (fun z => U z a) y +
          partialDeriv a (fun z => U z b) y) x =
          partialDeriv c (partialDeriv b (fun z => U z a)) x +
            partialDeriv c (partialDeriv a (fun z => U z b)) x :=
        partialDeriv_add
          (((hd_c1 a b).differentiable one_ne_zero).differentiableAt)
          (((hd_c1 b a).differentiable one_ne_zero).differentiableAt)
      rw [← hsum]
      simpa [partialDeriv_def] using h1
    have h1 := hderiv_sum i j k
    have h2 := hderiv_sum i k j
    have h3 := hderiv_sum j k i
    have hc1 : partialDeriv k (partialDeriv i (fun y => U y j)) x =
        partialDeriv i (partialDeriv k (fun y => U y j)) x :=
      partialDeriv_comm (contDiff_vec3_coord hU_c2 j)
    have hc2 : partialDeriv j (partialDeriv i (fun y => U y k)) x =
        partialDeriv i (partialDeriv j (fun y => U y k)) x :=
      partialDeriv_comm (contDiff_vec3_coord hU_c2 k)
    have hc3 : partialDeriv j (partialDeriv k (fun y => U y i)) x =
        partialDeriv k (partialDeriv j (fun y => U y i)) x :=
      partialDeriv_comm (contDiff_vec3_coord hU_c2 i)
    linarith
  have hd_const : ∀ i j : Fin 3, ∀ x ∈ S,
      partialDeriv j (fun y => U y i) x = partialDeriv j (fun y => U y i) x₀ := by
    intro i j x hx
    refine hS_conv.is_const_of_fderivWithin_eq_zero
      ((hd_c1 i j).differentiable one_ne_zero).differentiableOn
      (fun y hy => ?_) hx hx₀S
    rw [fderivWithin_of_isOpen hS_open hy]
    ext v
    have hv_decomp : v = ∑ k : Fin 3, v k • basisVec3 k := by
      ext m; simp [Finset.sum_apply, basisVec3_apply]
    rw [hv_decomp, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_smul, smul_eq_mul]
    have hk0 : fderiv ℝ (partialDeriv j (fun y => U y i)) y (basisVec3 k) = 0 :=
      hsecond_zero y hy i j k
    rw [hk0, mul_zero]
  let ω : Vec3 := mkVec3
    (partialDeriv 1 (fun y => U y 2) x₀)
    (partialDeriv 2 (fun y => U y 0) x₀)
    (partialDeriv 0 (fun y => U y 1) x₀)
  let a : Vec3 := U x₀ - cross3 ω x₀
  refine ⟨a, ω, fun x hx => ?_⟩
  have hcross_diff : ∀ (i : Fin 3) (y : Vec3), DifferentiableAt ℝ (fun z => cross3 ω z i) y := by
    intro i y
    fin_cases i <;>
      exact ((differentiableAt_vec3_coord differentiableAt_id _).const_mul _).sub
        ((differentiableAt_vec3_coord differentiableAt_id _).const_mul _)
  have hdiff_const : ∀ i : Fin 3, (U x - cross3 ω x) i = (U x₀ - cross3 ω x₀) i := by
    intro i
    have hdiff_i : Differentiable ℝ (fun y => (U y - cross3 ω y) i) := fun y =>
      (differentiableAt_vec3_coord
        ((hU_c2.differentiable (by norm_num)).differentiableAt) i).sub (hcross_diff i y)
    refine hS_conv.is_const_of_fderivWithin_eq_zero hdiff_i.differentiableOn
      (fun y hy => ?_) hx hx₀S
    rw [fderivWithin_of_isOpen hS_open hy]
    ext v
    have hv_decomp : v = ∑ j : Fin 3, v j • basisVec3 j := by
      ext m; simp [Finset.sum_apply, basisVec3_apply]
    rw [hv_decomp, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul, smul_eq_mul]
    have hj0 : partialDeriv j (fun y => (U y - cross3 ω y) i) y = 0 := by
      have hsub_fn : (fun z => (U z - cross3 ω z) i) = fun z => U z i - cross3 ω z i := rfl
      rw [hsub_fn, partialDeriv_sub
        (differentiableAt_vec3_coord ((hU_c2.differentiable (by norm_num)).differentiableAt) i)
        (hcross_diff i y)]
      have hcross_pd : partialDeriv j (fun y => cross3 ω y i) y = cross3 ω (basisVec3 j) i := by
        let L : Vec3 →ₗ[ℝ] ℝ :=
          { toFun := fun z => cross3 ω z i
            map_add' := fun u v => by fin_cases i <;> simp <;> ring
            map_smul' := fun c v => by fin_cases i <;> simp <;> ring }
        change fderiv ℝ L.toContinuousLinearMap y (basisVec3 j) =
          L.toContinuousLinearMap (basisVec3 j)
        rw [ContinuousLinearMap.fderiv]
      rw [hcross_pd, hd_const i j y hy]
      have hskew01 := hskew x₀ hx₀S 0 1
      have hskew02 := hskew x₀ hx₀S 0 2
      have hskew12 := hskew x₀ hx₀S 1 2
      have hskew00 := hskew x₀ hx₀S 0 0
      have hskew11 := hskew x₀ hx₀S 1 1
      have hskew22 := hskew x₀ hx₀S 2 2
      fin_cases i <;> fin_cases j <;> simp [ω, basisVec3_apply] <;> linarith
    change v j * fderiv ℝ (fun y => (U y - cross3 ω y) i) y (basisVec3 j) = 0
    rw [← partialDeriv_def, hj0, mul_zero]
  ext i
  have h1 := hdiff_const i
  simp only [PiLp.add_apply, PiLp.sub_apply, a] at h1 ⊢
  linarith

/-! ### 3. Theorem 1: Null Space of the Forward Eigenstrain Problem -/

/-- **Theorem 1 (`\label{NullFields}`, forward direction, lines 180–198)**:
If $\epsilon^* = \nabla_s U^*$ on a bounded domain $\Omega$, then:
1. $U^T = U^*$ is an exact solution of the forward eigenstrain BVP with zero elastic strain
   $\epsilon = 0$ and zero stress $\sigma = 0$;
2. For *any* $C^2$ solution $U^T$ of the forward BVP for $\epsilon^* = \nabla_s U^*$, the difference
   $U^T - U^*$ satisfies $\nabla_s (U^T - U^*) = 0$ on $\Omega$, so the elastic strain
   $\epsilon = \nabla_s U^T - \epsilon^*$ and residual stress $\sigma = C : \epsilon$ vanish
   everywhere on $\Omega$. -/
theorem null_eigenstrain_of_symmGrad (Ω : DomainFlux) (hΩ_bdd : IsCompact (closure Ω.domain))
    (C : ElasticityLaw) (U_star : Vec3 → Vec3) (hU_c3 : ContDiff ℝ 3 U_star) :
    SolvesForwardEigenstrain Ω C (symmGrad U_star) U_star ∧
      ∀ U_T : Vec3 → Vec3, SolvesForwardEigenstrain Ω C (symmGrad U_star) U_T →
        (∀ x ∈ Ω.domain, symmGrad (U_T - U_star) x = 0) ∧
        (∀ x ∈ Ω.domain, symmGrad U_T x - symmGrad U_star x = 0) ∧
        (∀ x ∈ Ω.domain, C.stiffness (symmGrad U_T x - symmGrad U_star x) = 0) := by
  have hU_c2 : ContDiff ℝ 2 U_star := hU_c3.of_le (by norm_num)
  refine ⟨⟨hU_c2, fun _ _ => rfl, fun _ _ => rfl⟩, ?_⟩
  intro U_T hsol
  have heq := (forward_bvp_iff_equilibrium Ω C (symmGrad U_star)
    (contDiff_symmGrad hU_c2) U_T hsol.1).mp hsol
  let V : Vec3 → Vec3 := U_T - U_star
  have hV_c2 : ContDiff ℝ 2 V := hsol.1.sub hU_c2
  have hsymmV : symmGrad V = fun x => symmGrad U_T x - symmGrad U_star x := by
    ext x i j
    exact congr_arg (fun M : Tensor3 => M i j)
      (symmGrad_sub (hsol.1.differentiable (by norm_num)).differentiableAt
        (hU_c2.differentiable (by norm_num)).differentiableAt)
  let τ : Vec3 → Tensor3 := fun x => C.stiffness (symmGrad V x)
  have hτ_symm : ∀ x, (τ x).IsSymm := fun x =>
    C.stiffness_symm (symmGrad V x) (symmGrad_isSymm V x)
  have hsymmV_c1 : ContDiff ℝ 1 (symmGrad V) := contDiff_symmGrad hV_c2
  have hτ_c1 : ContDiff ℝ 1 τ := contDiff_linearMap_tensor hsymmV_c1
  have hτ_eq : IsEquilibriumStress Ω τ := by
    have hτ_eq_fn : τ = fun x => C.stiffness (symmGrad U_T x - symmGrad U_star x) := by
      ext x; simp [τ, hsymmV]
    rwa [hτ_eq_fn]
  have hint1 : IntegrableOn (fun x => inner ℝ (tensorDiv τ x) (V x)) Ω.domain := by
    have h0 : Set.EqOn (fun x => inner ℝ (tensorDiv τ x) (V x)) 0 Ω.domain := fun x hx => by
      simp [hτ_eq.1 x hx]
    exact integrableOn_zero.congr_fun (fun x hx => (h0 hx).symm) Ω.isOpen_domain.measurableSet
  have hent_cont : Continuous (fun x => tensorContract (τ x) (symmGrad V x)) := by
    have hc_entry : ∀ i j : Fin 3, Continuous (fun x => τ x i j * symmGrad V x i j) := fun i j =>
      (contDiff_pi.mp (contDiff_pi.mp hτ_c1 i) j).continuous.mul
        (contDiff_pi.mp (contDiff_pi.mp hsymmV_c1 i) j).continuous
    simpa [tensorContract_def] using by fun_prop
  have hint2 : IntegrableOn (fun x => tensorContract (τ x) (symmGrad V x)) Ω.domain :=
    (hent_cont.continuousOn.integrableOn_compact hΩ_bdd).mono_set subset_closure
  have hibp := integral_tensorContract_symmGrad_eq Ω τ hτ_symm hτ_c1 V
    (hV_c2.of_le one_le_two) hint1 hint2
  have hflux0 : Ω.boundaryFlux (fun x => tensorMulVec (τ x) (V x)) = 0 := by
    refine Ω.boundaryFlux_eq_zero_of_normal_dot_eq_zero _ fun x hx => ?_
    rw [inner_tensorMulVec_symm (τ x) (hτ_symm x) (V x) (Ω.normal x), hτ_eq.2 x hx]
    simp
  have hdom0 : (∫ x in Ω.domain, inner ℝ (tensorDiv τ x) (V x)) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    simp [hτ_eq.1 x hx]
  rw [hflux0, hdom0, sub_zero] at hibp
  have hnonneg : ∀ x ∈ Ω.domain, 0 ≤ tensorContract (τ x) (symmGrad V x) := fun x _ =>
    le_trans (mul_nonneg C.coercivityConst_pos.le (tensorContract_self_nonneg (symmGrad V x)))
      (C.coercive (symmGrad V x) (symmGrad_isSymm V x))
  have hzero_pt : ∀ x ∈ Ω.domain, tensorContract (τ x) (symmGrad V x) = 0 :=
    Ω.eq_zero_of_continuousOn_of_integral_nonpos _ hent_cont.continuousOn hint2 hnonneg hibp.le
  have hsymmV_zero : ∀ x ∈ Ω.domain, symmGrad V x = 0 := by
    intro x hx
    have hco := C.coercive (symmGrad V x) (symmGrad_isSymm V x)
    rw [hzero_pt x hx] at hco
    have hself_le : tensorContract (symmGrad V x) (symmGrad V x) ≤ 0 :=
      nonpos_of_mul_nonpos_right hco C.coercivityConst_pos
    exact (tensorContract_self_eq_zero_iff (symmGrad V x)).mp
      (le_antisymm hself_le (tensorContract_self_nonneg (symmGrad V x)))
  refine ⟨hsymmV_zero, fun x hx => ?_, fun x hx => ?_⟩
  · have h := hsymmV_zero x hx
    rwa [hsymmV] at h
  · have h := hsymmV_zero x hx
    rw [hsymmV] at h
    simp [h]

/-- **Theorem 1 (`\label{NullFields}`, converse direction, line 198)**:
If $U^T$ solves the forward problem for $\epsilon^*$ and produces zero stress
$\sigma = C : (\nabla_s U^T - \epsilon^*) = 0$ on $\Omega$, then $\epsilon^* = \nabla_s U^T$
everywhere on $\Omega$. -/
theorem symmGrad_of_null_eigenstrain (C : ElasticityLaw) (S : Set Vec3)
    (ε_star : Vec3 → Tensor3) (hε_symm : ∀ x ∈ S, (ε_star x).IsSymm)
    (U_T : Vec3 → Vec3)
    (hσ_zero : ∀ x ∈ S, C.stiffness (symmGrad U_T x - ε_star x) = 0) :
    ∀ x ∈ S, ε_star x = symmGrad U_T x := by
  intro x hx
  have hsymm_diff : (symmGrad U_T x - ε_star x).IsSymm :=
    (symmGrad_isSymm U_T x).sub (hε_symm x hx)
  have h0 := (C.stiffness_eq_zero_iff hsymm_diff).mp (hσ_zero x hx)
  exact (sub_eq_zero.mp h0).symm

/-! ### 4. Saint-Venant Compatibility and Beltrami / Maxwell Incompatibility Operator -/

/-- Fourth-rank Saint-Venant compatibility tensor $[W\epsilon^*]_{ijkl}$
(Section 3, line 203):
$$[W\epsilon^*]_{ijkl} = \frac{\partial^2\epsilon^*_{ij}}{\partial x_k \partial x_l}
+ \frac{\partial^2\epsilon^*_{kl}}{\partial x_i \partial x_j}
- \frac{\partial^2\epsilon^*_{il}}{\partial x_j \partial x_k}
- \frac{\partial^2\epsilon^*_{jk}}{\partial x_i \partial x_l}.$$ -/
noncomputable def saintVenantOp (ε : Vec3 → Tensor3) (x : Vec3) (i j k l : Fin 3) : ℝ :=
  partialDeriv k (partialDeriv l (fun y => ε y i j)) x +
    partialDeriv i (partialDeriv j (fun y => ε y k l)) x -
    partialDeriv j (partialDeriv k (fun y => ε y i l)) x -
    partialDeriv i (partialDeriv l (fun y => ε y j k)) x

/-- Any $C^3$ compatible strain field $\epsilon^* = \nabla_s U^*$ satisfies
$[W\epsilon^*]_{ijkl} = 0$ identically (Section 3, line 203). -/
theorem saintVenantOp_symmGrad_eq_zero (U : Vec3 → Vec3) (hU_c3 : ContDiff ℝ 3 U)
    (x : Vec3) (i j k l : Fin 3) :
    saintVenantOp (symmGrad U) x i j k l = 0 := by
  unfold saintVenantOp
  have hd : ∀ a b : Fin 3, ContDiff ℝ 2 (partialDeriv b (fun y => U y a)) := fun a b =>
    ((contDiff_vec3_coord hU_c3 a).fderiv_right (m := 2) le_rfl).clm_apply contDiff_const
  have hdiff2 : ∀ a b c : Fin 3,
      DifferentiableAt ℝ (partialDeriv b (partialDeriv c (fun y => U y a))) x := fun a b c =>
    (((hd a c).fderiv_right (m := 1) le_rfl).clm_apply contDiff_const).differentiable one_ne_zero
      |>.differentiableAt
  have hrew : ∀ (p q a b : Fin 3),
      partialDeriv p (partialDeriv q (fun y => symmGrad U y a b)) x =
        (1 / 2 : ℝ) * (partialDeriv p (partialDeriv q (partialDeriv b (fun y => U y a))) x +
          partialDeriv p (partialDeriv q (partialDeriv a (fun y => U y b))) x) := by
    intro p q a b
    let f1 : Vec3 → ℝ := partialDeriv b (fun z => U z a)
    let f2 : Vec3 → ℝ := partialDeriv a (fun z => U z b)
    have h1 : (fun y => symmGrad U y a b) = fun y => (1 / 2 : ℝ) * (f1 + f2) y := by
      ext y; simp [symmGrad_apply, f1, f2]
    have hq_fn : partialDeriv q (fun y => (1 / 2 : ℝ) * (f1 + f2) y) =
        fun y => (1 / 2 : ℝ) * (partialDeriv q f1 + partialDeriv q f2) y := by
      ext y
      have hda : DifferentiableAt ℝ f1 y :=
        ((hd a b).differentiable (by norm_num)).differentiableAt
      have hdb : DifferentiableAt ℝ f2 y :=
        ((hd b a).differentiable (by norm_num)).differentiableAt
      rw [partialDeriv_smul (1 / 2 : ℝ) (hda.add hdb)]
      change (1 / 2 : ℝ) * partialDeriv q (fun z => f1 z + f2 z) y = _
      rw [partialDeriv_add hda hdb]
      rfl
    rw [h1, hq_fn, partialDeriv_smul (1 / 2 : ℝ) ((hdiff2 a q b).add (hdiff2 b q a))]
    change (1 / 2 : ℝ) * partialDeriv p (fun y => partialDeriv q f1 y + partialDeriv q f2 y) x = _
    rw [partialDeriv_add (hdiff2 a q b) (hdiff2 b q a)]
  rw [hrew k l i j, hrew i j k l, hrew j k i l, hrew i l j k]
  have hc_outer : ∀ (a p q r : Fin 3),
      partialDeriv p (partialDeriv q (partialDeriv r (fun y => U y a))) x =
        partialDeriv q (partialDeriv p (partialDeriv r (fun y => U y a))) x :=
    fun a p q r => partialDeriv_comm (hd a r)
  have hc_inner : ∀ (a p q r : Fin 3),
      partialDeriv p (partialDeriv q (partialDeriv r (fun y => U y a))) x =
        partialDeriv p (partialDeriv r (partialDeriv q (fun y => U y a))) x := by
    intro a p q r
    have hfn : partialDeriv q (partialDeriv r (fun y => U y a)) =
        partialDeriv r (partialDeriv q (fun y => U y a)) := by
      ext y; exact partialDeriv_comm ((contDiff_vec3_coord hU_c3 a).of_le (by norm_num))
    rw [hfn]
  have h_klj : partialDeriv k (partialDeriv l (partialDeriv j (fun y => U y i))) x =
      partialDeriv j (partialDeriv k (partialDeriv l (fun y => U y i))) x := by
    rw [hc_inner i k l j, hc_outer i k j l]
  have h_kli : partialDeriv k (partialDeriv l (partialDeriv i (fun y => U y j))) x =
      partialDeriv i (partialDeriv l (partialDeriv k (fun y => U y j))) x := by
    rw [hc_outer j k l i, hc_inner j l k i, hc_outer j l i k]
  have h_ijl : partialDeriv i (partialDeriv j (partialDeriv l (fun y => U y k))) x =
      partialDeriv j (partialDeriv i (partialDeriv l (fun y => U y k))) x :=
    hc_outer k i j l
  have h_ijk : partialDeriv i (partialDeriv j (partialDeriv k (fun y => U y l))) x =
      partialDeriv j (partialDeriv k (partialDeriv i (fun y => U y l))) x := by
    rw [hc_inner l i j k, hc_outer l i k j, hc_inner l k i j, hc_outer l k j i]
  have h_ilj : partialDeriv i (partialDeriv l (partialDeriv j (fun y => U y k))) x =
      partialDeriv j (partialDeriv i (partialDeriv l (fun y => U y k))) x := by
    rw [hc_inner k i l j, hc_outer k i j l]
  rw [h_klj, h_kli, h_ijl, h_ijk, h_ilj]
  ring

/-- Cyclic successor index $(i + 1) \bmod 3$ for 3D curl-curl (`beltramiOp`). -/
@[expose] def nextIdx3 (i : Fin 3) : Fin 3 :=
  match i with
  | 0 => 1
  | 1 => 2
  | 2 => 0

/-- Cyclic predecessor index $(i + 2) \bmod 3$ for 3D curl-curl (`beltramiOp`). -/
@[expose] def prevIdx3 (i : Fin 3) : Fin 3 :=
  match i with
  | 0 => 2
  | 1 => 0
  | 2 => 1

/-- Beltrami / curl-curl operator $\mathcal{R}\Lambda = \nabla \times (\nabla \times \Lambda)^T$
(`manuscript.tex:207, 565, 626`). -/
noncomputable def beltramiOp (Λ : Vec3 → Tensor3) (x : Vec3) : Tensor3 :=
  Matrix.of fun i j =>
    let m₁ := nextIdx3 i
    let n₁ := prevIdx3 i
    let p₁ := nextIdx3 j
    let q₁ := prevIdx3 j
    partialDeriv m₁ (partialDeriv p₁ (fun y => Λ y n₁ q₁)) x -
      partialDeriv m₁ (partialDeriv q₁ (fun y => Λ y n₁ p₁)) x -
      partialDeriv n₁ (partialDeriv p₁ (fun y => Λ y m₁ q₁)) x +
      partialDeriv n₁ (partialDeriv q₁ (fun y => Λ y m₁ p₁)) x

/-- Diagonal Maxwell potential $\Lambda = \mathrm{diag}(\Lambda_x, \Lambda_y, \Lambda_z)$
(`manuscript.tex:571-575`). -/
@[expose] def maxwellTensor (Λx Λy Λz : Vec3 → ℝ) (x : Vec3) : Tensor3 :=
  Matrix.diagonal ![Λx x, Λy x, Λz x]

theorem maxwellTensor_def (Λx Λy Λz : Vec3 → ℝ) (x : Vec3) :
    maxwellTensor Λx Λy Λz x = Matrix.diagonal ![Λx x, Λy x, Λz x] := by rfl

/-- Explicit matrix formula for $\mathcal{R}\Lambda$ when $\Lambda = \mathrm{diag}(\Lambda_x,
\Lambda_y, \Lambda_z)$ for $C^2$ Maxwell potentials (`\eqref{MaxwellEigenstrain}`,
`\eqref{MaxwellStress}`). -/
theorem beltramiOp_maxwellTensor_eq (Λx Λy Λz : Vec3 → ℝ)
    (hΛx : ContDiff ℝ 2 Λx) (hΛy : ContDiff ℝ 2 Λy) (hΛz : ContDiff ℝ 2 Λz) (x : Vec3) :
    beltramiOp (maxwellTensor Λx Λy Λz) x =
      !![partialDeriv 2 (partialDeriv 2 Λy) x + partialDeriv 1 (partialDeriv 1 Λz) x,
         -partialDeriv 0 (partialDeriv 1 Λz) x,
         -partialDeriv 0 (partialDeriv 2 Λy) x;
         -partialDeriv 1 (partialDeriv 0 Λz) x,
         partialDeriv 0 (partialDeriv 0 Λz) x + partialDeriv 2 (partialDeriv 2 Λx) x,
         -partialDeriv 1 (partialDeriv 2 Λx) x;
         -partialDeriv 2 (partialDeriv 0 Λy) x,
         -partialDeriv 2 (partialDeriv 1 Λx) x,
         partialDeriv 1 (partialDeriv 1 Λx) x + partialDeriv 0 (partialDeriv 0 Λy) x] := by
  have hzero : ∀ p q : Fin 3, partialDeriv p (partialDeriv q (fun _ : Vec3 => (0 : ℝ))) x = 0 := by
    intro p q
    have h1 : partialDeriv q (fun _ : Vec3 => (0 : ℝ)) = 0 := by
      ext y; exact partialDeriv_const q 0 y
    rw [h1]
    exact partialDeriv_const p 0 x
  have hdiag : ∀ (a b : Fin 3), (fun y => maxwellTensor Λx Λy Λz y a b) =
      if a = b then ![Λx, Λy, Λz] a else fun _ => 0 := by
    intro a b
    ext y
    fin_cases a <;> fin_cases b <;> simp [maxwellTensor, Matrix.diagonal]
  have hx12 : partialDeriv 2 (partialDeriv 1 Λx) x = partialDeriv 1 (partialDeriv 2 Λx) x :=
    partialDeriv_comm hΛx
  have hy02 : partialDeriv 2 (partialDeriv 0 Λy) x = partialDeriv 0 (partialDeriv 2 Λy) x :=
    partialDeriv_comm hΛy
  have hz01 : partialDeriv 1 (partialDeriv 0 Λz) x = partialDeriv 0 (partialDeriv 1 Λz) x :=
    partialDeriv_comm hΛz
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [beltramiOp, Matrix.of_apply, nextIdx3, prevIdx3, hdiag, ↓reduceIte,
      Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hzero] <;>
    dsimp <;>
    (try simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]) <;>
    (try rw [hx12]) <;>
    (try rw [hy02]) <;>
    (try rw [hz01]) <;>
    ring

/-- For any $C^2$ symmetric tensor field $\Lambda$, $\mathcal{R}\Lambda$ is symmetric
(`manuscript.tex:205, 565`). -/
theorem beltramiOp_isSymm (Λ : Vec3 → Tensor3) (hΛ_symm : ∀ x, (Λ x).IsSymm)
    (hΛ_c2 : ContDiff ℝ 2 Λ) (x : Vec3) :
    (beltramiOp Λ x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, beltramiOp, Matrix.of_apply]
  have hs : ∀ a b : Fin 3, (fun y => Λ y a b) = (fun y => Λ y b a) := fun a b => by
    ext y; exact (congr_arg (fun M : Tensor3 => M a b) (hΛ_symm y)).symm
  have hc10 : ∀ a b : Fin 3,
      partialDeriv 1 (partialDeriv 0 (fun y => Λ y a b)) x =
        partialDeriv 0 (partialDeriv 1 (fun y => Λ y a b)) x := fun a b =>
    partialDeriv_comm (contDiff_pi.mp (contDiff_pi.mp hΛ_c2 a) b)
  have hc20 : ∀ a b : Fin 3,
      partialDeriv 2 (partialDeriv 0 (fun y => Λ y a b)) x =
        partialDeriv 0 (partialDeriv 2 (fun y => Λ y a b)) x := fun a b =>
    partialDeriv_comm (contDiff_pi.mp (contDiff_pi.mp hΛ_c2 a) b)
  have hc21 : ∀ a b : Fin 3,
      partialDeriv 2 (partialDeriv 1 (fun y => Λ y a b)) x =
        partialDeriv 1 (partialDeriv 2 (fun y => Λ y a b)) x := fun a b =>
    partialDeriv_comm (contDiff_pi.mp (contDiff_pi.mp hΛ_c2 a) b)
  fin_cases i <;> fin_cases j <;>
    simp only [nextIdx3, prevIdx3] <;>
    rw [hs 0 1, hs 0 2, hs 1 2] <;>
    simp only [hc10, hc20, hc21] <;>
    ring

/-- **Divergence-free property of $\mathcal{R}\Lambda$ (`manuscript.tex:567, 623`)**:
For every $C^3$ tensor field $\Lambda$, $\mathrm{Div}(\mathcal{R}\Lambda) = 0$ identically on
$\mathbb{R}^3$. -/
theorem tensorDiv_beltramiOp_eq_zero (Λ : Vec3 → Tensor3) (hΛ_c3 : ContDiff ℝ 3 Λ) (x : Vec3) :
    tensorDiv (beltramiOp Λ) x = 0 := by
  have hd : ∀ (a b q : Fin 3), ContDiff ℝ 2 (partialDeriv q (fun y => Λ y a b)) := fun a b q =>
    ((contDiff_pi.mp (contDiff_pi.mp hΛ_c3 a) b).fderiv_right (m := 2) le_rfl).clm_apply
      contDiff_const
  have hd2 : ∀ (a b p q : Fin 3),
      DifferentiableAt ℝ (partialDeriv p (partialDeriv q (fun y => Λ y a b))) x := fun a b p q =>
    (((hd a b q).fderiv_right (m := 1) le_rfl).clm_apply contDiff_const).differentiable one_ne_zero
      |>.differentiableAt
  have h_expand : ∀ (i j k : Fin 3),
      partialDeriv k (fun y => beltramiOp Λ y i j) x =
        partialDeriv k (partialDeriv (nextIdx3 i) (partialDeriv (nextIdx3 j)
          (fun y => Λ y (prevIdx3 i) (prevIdx3 j)))) x -
        partialDeriv k (partialDeriv (nextIdx3 i) (partialDeriv (prevIdx3 j)
          (fun y => Λ y (prevIdx3 i) (nextIdx3 j)))) x -
        partialDeriv k (partialDeriv (prevIdx3 i) (partialDeriv (nextIdx3 j)
          (fun y => Λ y (nextIdx3 i) (prevIdx3 j)))) x +
        partialDeriv k (partialDeriv (prevIdx3 i) (partialDeriv (prevIdx3 j)
          (fun y => Λ y (nextIdx3 i) (nextIdx3 j)))) x := by
    intro i j k
    set t1 : Vec3 → ℝ := partialDeriv (nextIdx3 i) (partialDeriv (nextIdx3 j)
      (fun z => Λ z (prevIdx3 i) (prevIdx3 j))) with ht1_def
    set t2 : Vec3 → ℝ := partialDeriv (nextIdx3 i) (partialDeriv (prevIdx3 j)
      (fun z => Λ z (prevIdx3 i) (nextIdx3 j))) with ht2_def
    set t3 : Vec3 → ℝ := partialDeriv (prevIdx3 i) (partialDeriv (nextIdx3 j)
      (fun z => Λ z (nextIdx3 i) (prevIdx3 j))) with ht3_def
    set t4 : Vec3 → ℝ := partialDeriv (prevIdx3 i) (partialDeriv (prevIdx3 j)
      (fun z => Λ z (nextIdx3 i) (nextIdx3 j))) with ht4_def
    have ht1 : DifferentiableAt ℝ t1 x := by
      rw [ht1_def]; exact hd2 (prevIdx3 i) (prevIdx3 j) (nextIdx3 i) (nextIdx3 j)
    have ht2 : DifferentiableAt ℝ t2 x := by
      rw [ht2_def]; exact hd2 (prevIdx3 i) (nextIdx3 j) (nextIdx3 i) (prevIdx3 j)
    have ht3 : DifferentiableAt ℝ t3 x := by
      rw [ht3_def]; exact hd2 (nextIdx3 i) (prevIdx3 j) (prevIdx3 i) (nextIdx3 j)
    have ht4 : DifferentiableAt ℝ t4 x := by
      rw [ht4_def]; exact hd2 (nextIdx3 i) (nextIdx3 j) (prevIdx3 i) (prevIdx3 j)
    have hfn : (fun y => beltramiOp Λ y i j) = fun y => ((t1 - t2) - t3) y + t4 y := by
      ext y; simp only [beltramiOp, Matrix.of_apply, ht1_def, ht2_def, ht3_def, ht4_def,
        Pi.sub_apply]
    rw [hfn, partialDeriv_add ((ht1.sub ht2).sub ht3) ht4]
    change partialDeriv k (fun y => (t1 - t2) y - t3 y) x + partialDeriv k t4 x = _
    rw [partialDeriv_sub (ht1.sub ht2) ht3]
    change partialDeriv k (fun y => t1 y - t2 y) x - partialDeriv k t3 x + partialDeriv k t4 x = _
    rw [partialDeriv_sub ht1 ht2, ht1_def, ht2_def, ht3_def, ht4_def]
  have hc_outer : ∀ (a b p q r : Fin 3),
      partialDeriv p (partialDeriv q (partialDeriv r (fun y => Λ y a b))) x =
        partialDeriv q (partialDeriv p (partialDeriv r (fun y => Λ y a b))) x :=
    fun a b p q r => partialDeriv_comm (hd a b r)
  have hc_inner : ∀ (a b p q r : Fin 3),
      partialDeriv p (partialDeriv q (partialDeriv r (fun y => Λ y a b))) x =
        partialDeriv p (partialDeriv r (partialDeriv q (fun y => Λ y a b))) x := by
    intro a b p q r
    have hfn : partialDeriv q (partialDeriv r (fun y => Λ y a b)) =
        partialDeriv r (partialDeriv q (fun y => Λ y a b)) := by
      ext y
      exact partialDeriv_comm ((contDiff_pi.mp (contDiff_pi.mp hΛ_c3 a) b).of_le (by norm_num))
    rw [hfn]
  have h10 : ∀ a b r, partialDeriv 1 (partialDeriv 0 (partialDeriv r (fun y => Λ y a b))) x =
      partialDeriv 0 (partialDeriv 1 (partialDeriv r (fun y => Λ y a b))) x := fun a b r =>
    hc_outer a b 1 0 r
  have h20 : ∀ a b r, partialDeriv 2 (partialDeriv 0 (partialDeriv r (fun y => Λ y a b))) x =
      partialDeriv 0 (partialDeriv 2 (partialDeriv r (fun y => Λ y a b))) x := fun a b r =>
    hc_outer a b 2 0 r
  have h21 : ∀ a b r, partialDeriv 2 (partialDeriv 1 (partialDeriv r (fun y => Λ y a b))) x =
      partialDeriv 1 (partialDeriv 2 (partialDeriv r (fun y => Λ y a b))) x := fun a b r =>
    hc_outer a b 2 1 r
  have k10 : ∀ a b p, partialDeriv p (partialDeriv 1 (partialDeriv 0 (fun y => Λ y a b))) x =
      partialDeriv p (partialDeriv 0 (partialDeriv 1 (fun y => Λ y a b))) x := fun a b p =>
    hc_inner a b p 1 0
  have k20 : ∀ a b p, partialDeriv p (partialDeriv 2 (partialDeriv 0 (fun y => Λ y a b))) x =
      partialDeriv p (partialDeriv 0 (partialDeriv 2 (fun y => Λ y a b))) x := fun a b p =>
    hc_inner a b p 2 0
  have k21 : ∀ a b p, partialDeriv p (partialDeriv 2 (partialDeriv 1 (fun y => Λ y a b))) x =
      partialDeriv p (partialDeriv 1 (partialDeriv 2 (fun y => Λ y a b))) x := fun a b p =>
    hc_inner a b p 2 1
  ext i
  rw [tensorDiv_apply, Fin.sum_univ_three, PiLp.zero_apply, h_expand i 0 0, h_expand i 1 1,
    h_expand i 2 2]
  fin_cases i <;>
    simp only [nextIdx3, prevIdx3, h10, h20, h21, k10, k20, k21] <;>
    ring

/-- **Beltrami compatibility theorem (`\eqref{MaxwellEigenstrain}`, line 207)**:
For every $C^3$ vector field $U$, $\mathcal{R}(\nabla_s U) = 0$ identically on $\mathbb{R}^3$. -/
theorem beltramiOp_symmGrad_eq_zero (U : Vec3 → Vec3) (hU_c3 : ContDiff ℝ 3 U) (x : Vec3) :
    beltramiOp (symmGrad U) x = 0 := by
  ext i j
  have hsv := saintVenantOp_symmGrad_eq_zero U hU_c3 x
  have hsymm : ∀ a b : Fin 3, (fun y => symmGrad U y a b) = (fun y => symmGrad U y b a) :=
    fun a b => funext fun y => by
      simpa [Matrix.IsSymm] using congr_fun (congr_fun (symmGrad_isSymm U y) b) a
  have hsymmU_c2 : ContDiff ℝ 2 (symmGrad U) := by
    refine contDiff_pi.mpr fun a => contDiff_pi.mpr fun b => ?_
    simp only [symmGrad_apply]
    have ha : ContDiff ℝ 2 (partialDeriv b (fun y => U y a)) :=
      ((contDiff_vec3_coord hU_c3 a).fderiv_right (m := 2) le_rfl).clm_apply contDiff_const
    have hb : ContDiff ℝ 2 (partialDeriv a (fun y => U y b)) :=
      ((contDiff_vec3_coord hU_c3 b).fderiv_right (m := 2) le_rfl).clm_apply contDiff_const
    exact contDiff_const.mul (ha.add hb)
  have hc10 : ∀ a b : Fin 3,
      partialDeriv 1 (partialDeriv 0 (fun y => symmGrad U y a b)) x =
        partialDeriv 0 (partialDeriv 1 (fun y => symmGrad U y a b)) x := fun a b =>
    partialDeriv_comm (contDiff_pi.mp (contDiff_pi.mp hsymmU_c2 a) b)
  have hc20 : ∀ a b : Fin 3,
      partialDeriv 2 (partialDeriv 0 (fun y => symmGrad U y a b)) x =
        partialDeriv 0 (partialDeriv 2 (fun y => symmGrad U y a b)) x := fun a b =>
    partialDeriv_comm (contDiff_pi.mp (contDiff_pi.mp hsymmU_c2 a) b)
  have hc21 : ∀ a b : Fin 3,
      partialDeriv 2 (partialDeriv 1 (fun y => symmGrad U y a b)) x =
        partialDeriv 1 (partialDeriv 2 (fun y => symmGrad U y a b)) x := fun a b =>
    partialDeriv_comm (contDiff_pi.mp (contDiff_pi.mp hsymmU_c2 a) b)
  unfold beltramiOp saintVenantOp at *
  simp only [Matrix.of_apply, Matrix.zero_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [nextIdx3, prevIdx3]
  · have h := hsv 2 2 1 1
    simp only [hsymm 2 1, hc21] at h ⊢; linarith
  · have h := hsv 2 0 1 2
    simp only [hsymm 1 0, hsymm 2 0, hc10, hc20] at h ⊢; linarith
  · have h := hsv 1 0 2 1
    simp only [hsymm 1 0, hsymm 2 0, hsymm 2 1, hc10, hc20, hc21] at h ⊢; linarith
  · have h := hsv 2 1 0 2
    simp only [hsymm 1 0, hsymm 2 1, hc10, hc21] at h ⊢; linarith
  · have h := hsv 2 2 0 0
    simp only [hsymm 2 0, hc20] at h ⊢; linarith
  · have h := hsv 0 1 2 0
    simp only [hsymm 2 0, hsymm 2 1, hc20, hc21] at h ⊢; linarith
  · have h := hsv 1 2 0 1
    rw [hsymm 2 0, hc20] at h; linarith
  · have h := hsv 0 2 1 0
    rw [hsymm 2 1, hc21] at h; linarith
  · have h := hsv 1 1 0 0
    simp only [hsymm 1 0, hc10] at h ⊢; linarith

/-! ### 5. Range-Null $C$-Orthogonal Decomposition and Trivial Solution $-S:\sigma$ -/

/-- The $C$-weighted strain-energy inner product $\langle a, b \rangle_C =
\int_\Omega (C : a) : b\,\mathrm{d}V$ (`\eqref{InnerProd}`, lines 220–223). -/
noncomputable def energyInnerProd (Ω : DomainFlux) (C : ElasticityLaw)
    (a b : Vec3 → Tensor3) : ℝ :=
  ∫ x in Ω.domain, tensorContract (C.stiffness (a x)) (b x)

/-- Symmetry of $\langle a, b \rangle_C$ on symmetric tensor fields (from major symmetry of $C$). -/
theorem energyInnerProd_symm (Ω : DomainFlux) (C : ElasticityLaw)
    (a b : Vec3 → Tensor3)
    (ha_symm : ∀ x ∈ Ω.domain, (a x).IsSymm) (hb_symm : ∀ x ∈ Ω.domain, (b x).IsSymm) :
    energyInnerProd Ω C a b = energyInnerProd Ω C b a := by
  unfold energyInnerProd
  refine setIntegral_congr_fun Ω.isOpen_domain.measurableSet fun x hx => ?_
  exact (C.stiffness_selfAdjoint (a x) (b x) (ha_symm x hx) (hb_symm x hx)).trans
    (tensorContract_comm _ _)

/-- Positive semi-definiteness of $\langle a, a \rangle_C \ge 0$ (`manuscript.tex:224`). -/
theorem energyInnerProd_self_nonneg (Ω : DomainFlux) (C : ElasticityLaw)
    (a : Vec3 → Tensor3) (ha_symm : ∀ x ∈ Ω.domain, (a x).IsSymm) :
    0 ≤ energyInnerProd Ω C a a := by
  unfold energyInnerProd
  refine setIntegral_nonneg Ω.isOpen_domain.measurableSet fun x hx => ?_
  exact le_trans (mul_nonneg C.coercivityConst_pos.le (tensorContract_self_nonneg (a x)))
    (C.coercive (a x) (ha_symm x hx))

/-- A symmetric tensor field $\epsilon$ belongs to the null space $W$ (`manuscript.tex:228`) if
$\epsilon = \nabla_s U$ on $\Omega$ for some $C^2$ vector potential $U$. -/
@[expose] def InNullSpace (Ω : DomainFlux) (ε : Vec3 → Tensor3) : Prop :=
  ∃ U : Vec3 → Vec3, ContDiff ℝ 2 U ∧ ∀ x ∈ Ω.domain, ε x = symmGrad U x

/-- A $C^1$ symmetric tensor field $\epsilon^{\perp_C}$ belongs to the $C$-orthogonal complement
$W^C$ (`manuscript.tex:243-244`) if $\mathrm{Div}(C : \epsilon^{\perp_C}) = 0$ on $\Omega$ and
$(C : \epsilon^{\perp_C}) \cdot n = 0$ on $\partial\Omega$. -/
@[expose] def InCOrthogonalComplement (Ω : DomainFlux) (C : ElasticityLaw)
    (ε_perp : Vec3 → Tensor3) : Prop :=
  (∀ x, (ε_perp x).IsSymm) ∧ ContDiff ℝ 1 ε_perp ∧
    IsEquilibriumStress Ω (fun x => C.stiffness (ε_perp x))

/-- Every $\epsilon^{\perp_C} \in W^C$ is $C$-orthogonal to every $\nabla_s U \in W$
(`manuscript.tex:231-245`): $\langle \epsilon^{\perp_C}, \nabla_s U \rangle_C = 0$. -/
theorem energyInnerProd_inCOrthogonalComplement_symmGrad (Ω : DomainFlux)
    (hΩ_bdd : IsCompact (closure Ω.domain)) (C : ElasticityLaw)
    (ε_perp : Vec3 → Tensor3) (hperp : InCOrthogonalComplement Ω C ε_perp)
    (U : Vec3 → Vec3) (hU_c2 : ContDiff ℝ 2 U) :
    energyInnerProd Ω C ε_perp (symmGrad U) = 0 := by
  rcases hperp with ⟨hsymm, hc1, heq⟩
  let τ : Vec3 → Tensor3 := fun x => C.stiffness (ε_perp x)
  have hτ_symm : ∀ x, (τ x).IsSymm := fun x => C.stiffness_symm (ε_perp x) (hsymm x)
  have hτ_c1 : ContDiff ℝ 1 τ := contDiff_linearMap_tensor hc1
  have hint1 : IntegrableOn (fun x => inner ℝ (tensorDiv τ x) (U x)) Ω.domain := by
    have h0 : Set.EqOn (fun x => inner ℝ (tensorDiv τ x) (U x)) 0 Ω.domain := fun x hx => by
      dsimp only
      rw [heq.1 x hx]
      exact inner_zero_left _
    exact integrableOn_zero.congr_fun (fun x hx => (h0 hx).symm) Ω.isOpen_domain.measurableSet
  have hsymmU_c1 : ContDiff ℝ 1 (symmGrad U) := contDiff_symmGrad hU_c2
  have hent_cont : Continuous (fun x => tensorContract (τ x) (symmGrad U x)) := by
    have hc_entry : ∀ i j : Fin 3, Continuous (fun x => τ x i j * symmGrad U x i j) := fun i j =>
      (contDiff_pi.mp (contDiff_pi.mp hτ_c1 i) j).continuous.mul
        (contDiff_pi.mp (contDiff_pi.mp hsymmU_c1 i) j).continuous
    simpa [tensorContract_def] using by fun_prop
  have hint2 : IntegrableOn (fun x => tensorContract (τ x) (symmGrad U x)) Ω.domain :=
    (hent_cont.continuousOn.integrableOn_compact hΩ_bdd).mono_set subset_closure
  have hibp := integral_tensorContract_symmGrad_eq Ω τ hτ_symm hτ_c1 U
    (hU_c2.of_le one_le_two) hint1 hint2
  have hflux0 : Ω.boundaryFlux (fun x => tensorMulVec (τ x) (U x)) = 0 := by
    refine Ω.boundaryFlux_eq_zero_of_normal_dot_eq_zero _ fun x hx => ?_
    rw [inner_tensorMulVec_symm (τ x) (hτ_symm x) (U x) (Ω.normal x), heq.2 x hx]
    exact inner_zero_left _
  have hdom0 : (∫ x in Ω.domain, inner ℝ (tensorDiv τ x) (U x)) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    rw [heq.1 x hx]
    exact inner_zero_left _
  unfold energyInnerProd
  rw [hibp, hflux0, hdom0, sub_zero]

/-- Uniqueness of the orthogonal decomposition $\epsilon^* = \nabla_s U^* + \epsilon^{*\perp_C}$
(`\eqref{Decomp}`, lines 246–254): if $\nabla_s U_1^* + \epsilon_1^{\perp_C} =
\nabla_s U_2^* + \epsilon_2^{\perp_C}$ on $\Omega$ with $\epsilon_1^{\perp_C}, \epsilon_2^{\perp_C}
\in W^C$, then $\nabla_s U_1^* = \nabla_s U_2^*$ and $\epsilon_1^{\perp_C} = \epsilon_2^{\perp_C}$
everywhere on $\Omega$. -/
theorem range_null_decomp_unique (Ω : DomainFlux) (hΩ_bdd : IsCompact (closure Ω.domain))
    (C : ElasticityLaw)
    (U₁ U₂ : Vec3 → Vec3) (hU₁ : ContDiff ℝ 2 U₁) (hU₂ : ContDiff ℝ 2 U₂)
    (ε₁ ε₂ : Vec3 → Tensor3)
    (hε₁ : InCOrthogonalComplement Ω C ε₁) (hε₂ : InCOrthogonalComplement Ω C ε₂)
    (heq : ∀ x ∈ Ω.domain, symmGrad U₁ x + ε₁ x = symmGrad U₂ x + ε₂ x) :
    (∀ x ∈ Ω.domain, symmGrad U₁ x = symmGrad U₂ x) ∧
      (∀ x ∈ Ω.domain, ε₁ x = ε₂ x) := by
  let dε : Vec3 → Tensor3 := ε₁ - ε₂
  have hd_rel : ∀ x ∈ Ω.domain, dε x = symmGrad (U₂ - U₁) x := fun x hx => by
    have h := heq x hx
    have hsub := symmGrad_sub (hU₂.differentiable (by norm_num)).differentiableAt
      (hU₁.differentiable (by norm_num)).differentiableAt (x := x)
    ext i j
    have hij := congr_arg (fun M : Tensor3 => M i j) h
    have hsij := congr_arg (fun M : Tensor3 => M i j) hsub
    simp only [dε, Pi.sub_apply, Matrix.sub_apply, Matrix.add_apply] at hij hsij ⊢
    change ε₁ x i j - ε₂ x i j = symmGrad (fun y => U₂ y - U₁ y) x i j
    linarith
  have hdε_orth : InCOrthogonalComplement Ω C dε := by
    refine ⟨fun x => (hε₁.1 x).sub (hε₂.1 x), hε₁.2.1.sub hε₂.2.1, ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
    · have hst : (fun y => C.stiffness (dε y)) =
          fun y => C.stiffness (ε₁ y) - C.stiffness (ε₂ y) := by
        ext y; simp [dε, map_sub]
      have hC1 : ContDiff ℝ 1 (fun y => C.stiffness (ε₁ y)) :=
        contDiff_linearMap_tensor hε₁.2.1
      have hC2 : ContDiff ℝ 1 (fun y => C.stiffness (ε₂ y)) :=
        contDiff_linearMap_tensor hε₂.2.1
      have hd1 : ∀ a b, DifferentiableAt ℝ (fun y => C.stiffness (ε₁ y) a b) x := fun a b =>
        ((contDiff_pi.mp (contDiff_pi.mp hC1 a) b).differentiable one_ne_zero).differentiableAt
      have hd2 : ∀ a b, DifferentiableAt ℝ (fun y => C.stiffness (ε₂ y) a b) x := fun a b =>
        ((contDiff_pi.mp (contDiff_pi.mp hC2 a) b).differentiable one_ne_zero).differentiableAt
      rw [hst, tensorDiv_sub hd1 hd2, hε₁.2.2.1 x hx, hε₂.2.2.1 x hx, sub_self]
    · simp only [dε, Pi.sub_apply, map_sub, tensorMulVec_sub_left, hε₁.2.2.2 x hx,
        hε₂.2.2.2 x hx, sub_self]
  have horth0 := energyInnerProd_inCOrthogonalComplement_symmGrad Ω hΩ_bdd C dε hdε_orth (U₂ - U₁)
    (hU₂.sub hU₁)
  have hself0 : energyInnerProd Ω C dε dε = 0 := by
    unfold energyInnerProd at horth0 ⊢
    rw [← horth0]
    refine setIntegral_congr_fun Ω.isOpen_domain.measurableSet fun x hx => ?_
    rw [hd_rel x hx]
  have hdε_cont : Continuous (fun x => tensorContract (C.stiffness (dε x)) (dε x)) := by
    have hCdε : ContDiff ℝ 1 (fun x => C.stiffness (dε x)) :=
      contDiff_linearMap_tensor hdε_orth.2.1
    have hc_entry : ∀ i j : Fin 3, Continuous (fun x => C.stiffness (dε x) i j * dε x i j) :=
      fun i j =>
        (contDiff_pi.mp (contDiff_pi.mp hCdε i) j).continuous.mul
          (contDiff_pi.mp (contDiff_pi.mp hdε_orth.2.1 i) j).continuous
    simpa [tensorContract_def] using by fun_prop
  have hdε_int : IntegrableOn (fun x => tensorContract (C.stiffness (dε x)) (dε x)) Ω.domain :=
    (hdε_cont.continuousOn.integrableOn_compact hΩ_bdd).mono_set subset_closure
  have hdε_pt0 : ∀ x ∈ Ω.domain, tensorContract (C.stiffness (dε x)) (dε x) = 0 :=
    Ω.eq_zero_of_continuousOn_of_integral_nonpos _ hdε_cont.continuousOn hdε_int
      (fun x _ => le_trans (mul_nonneg C.coercivityConst_pos.le (tensorContract_self_nonneg (dε x)))
        (C.coercive (dε x) (hdε_orth.1 x)))
      hself0.le
  have hdε_zero : ∀ x ∈ Ω.domain, ε₁ x = ε₂ x := fun x hx => by
    have hco := C.coercive (dε x) (hdε_orth.1 x)
    rw [hdε_pt0 x hx] at hco
    have hself_le : tensorContract (dε x) (dε x) ≤ 0 :=
      nonpos_of_mul_nonpos_right hco C.coercivityConst_pos
    have h0 := (tensorContract_self_eq_zero_iff (dε x)).mp
      (le_antisymm hself_le (tensorContract_self_nonneg (dε x)))
    exact sub_eq_zero.mp h0
  refine ⟨fun x hx => ?_, hdε_zero⟩
  have h := heq x hx
  rw [hdε_zero x hx] at h
  exact add_right_cancel h

/-- **Trivial solution theorem (Section 4, lines 261–267)**:
Given any equilibrium, no-traction stress field $\sigma$, the eigenstrain
$$\epsilon^{*\perp_C} = -S : \sigma$$
belongs to the $C$-orthogonal complement $W^C$, solves the forward eigenstrain BVP with residual
stress $\sigma$ (and zero total displacement $U^T = 0$), and every other solution $\epsilon^*$
generating $\sigma$ differs from $-S : \sigma$ by a null gradient field $\nabla_s U^*$. -/
theorem trivial_solution_solves_inverse_problem (Ω : DomainFlux) (C : ElasticityLaw)
    (σ : Vec3 → Tensor3) (hσ_symm : ∀ x, (σ x).IsSymm) (hσ_c1 : ContDiff ℝ 1 σ)
    (heq : IsEquilibriumStress Ω σ) :
    let ε_triv : Vec3 → Tensor3 := fun x => -C.compliance (σ x)
    InCOrthogonalComplement Ω C ε_triv ∧
      SolvesForwardEigenstrain Ω C ε_triv 0 ∧
      (∀ x ∈ Ω.domain, C.stiffness (symmGrad 0 x - ε_triv x) = σ x) ∧
      (∀ (ε_star : Vec3 → Tensor3), (∀ x ∈ Ω.domain, (ε_star x).IsSymm) →
        ∀ (U_T : Vec3 → Vec3),
          (∀ x ∈ Ω.domain, C.stiffness (symmGrad U_T x - ε_star x) = σ x) →
          ∀ x ∈ Ω.domain, ε_star x - ε_triv x = symmGrad U_T x) := by
  intro ε_triv
  have hC_triv : ∀ x, C.stiffness (ε_triv x) = -σ x := fun x => by
    simp [ε_triv, map_neg, C.stiffness_compliance (σ x) (hσ_symm x)]
  have htriv_symm : ∀ x, (ε_triv x).IsSymm := fun x =>
    (C.compliance_symm (σ x) (hσ_symm x)).neg
  have htriv_c1 : ContDiff ℝ 1 ε_triv :=
    (contDiff_linearMap_tensor hσ_c1).neg
  have htriv_comp : InCOrthogonalComplement Ω C ε_triv := by
    refine ⟨htriv_symm, htriv_c1, ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
    · have hfn : (fun y => C.stiffness (ε_triv y)) = fun y => -σ y := funext hC_triv
      rw [hfn, tensorDiv_neg, heq.1 x hx, neg_zero]
    · have hneg_mv : tensorMulVec (-σ x) (Ω.normal x) = -tensorMulVec (σ x) (Ω.normal x) := by
        ext i; simp [tensorMulVec_apply, Finset.sum_neg_distrib]
      dsimp only
      rw [hC_triv x, hneg_mv, heq.2 x hx, neg_zero]
  have hstress_match : ∀ x ∈ Ω.domain, C.stiffness (symmGrad 0 x - ε_triv x) = σ x := by
    intro x _
    have h0 : symmGrad (0 : Vec3 → Vec3) x = 0 := symmGrad_zero x
    rw [h0, zero_sub, map_neg, hC_triv x, neg_neg]
  have hfvd : SolvesForwardEigenstrain Ω C ε_triv 0 := by
    have h0_fn : ∀ x, symmGrad (0 : Vec3 → Vec3) x = 0 := symmGrad_zero
    refine ⟨contDiff_const, fun x hx => ?_, fun x hx => ?_⟩
    · have hfn : (fun y => C.stiffness (symmGrad (0 : Vec3 → Vec3) y)) = fun _ => 0 := by
        ext y; simp [h0_fn y]
      rw [hfn, tensorDiv_zero]
      exact (htriv_comp.2.2.1 x hx).symm
    · rw [h0_fn x, map_zero, tensorMulVec_zero_left]
      exact (htriv_comp.2.2.2 x hx).symm
  refine ⟨htriv_comp, hfvd, hstress_match, ?_⟩
  intro ε_star hε_symm U_T hσ_match x hx
  have hsymm_e : (symmGrad U_T x - ε_star x).IsSymm :=
    (symmGrad_isSymm U_T x).sub (hε_symm x hx)
  have hcomp := congr_arg C.compliance (hσ_match x hx)
  rw [C.compliance_stiffness _ hsymm_e] at hcomp
  have htriv_x : ε_triv x = -C.compliance (σ x) := rfl
  ext i j
  have hij := congr_arg (fun M : Tensor3 => M i j) hcomp
  simp only [Matrix.sub_apply] at hij
  simp only [htriv_x, Matrix.sub_apply, Matrix.neg_apply]
  linarith

/-- **Bounded Helmholtz decomposition BVP (`\eqref{DecompPDE1}`, lines 739–744)**:
A $C^2$ vector potential $U^*$ extracts the potential part of an eigenstrain $\epsilon^{*\perp_C}$
so that the remainder $\epsilon^{*\perp} = \epsilon^{*\perp_C} - \nabla_s U^*$ is divergence-free
($\mathrm{Div}\,\epsilon^{*\perp} = 0$ in $\Omega$) with zero boundary flux
($\epsilon^{*\perp} \cdot n = 0$ on $\partial\Omega$) if and only if $U^*$ solves the elliptic
Neumann BVP $\mathrm{Div}(\nabla_s U^*) = \mathrm{Div}(\epsilon^{*\perp_C})$ in $\Omega$ with
$(\nabla_s U^*) \cdot n = \epsilon^{*\perp_C} \cdot n$ on $\partial\Omega$. -/
theorem helmholtz_decomp_bvp_iff (Ω : DomainFlux) (ε_c : Vec3 → Tensor3)
    (hε_c1 : ContDiff ℝ 1 ε_c) (U_star : Vec3 → Vec3) (hU_c2 : ContDiff ℝ 2 U_star) :
    IsEquilibriumStress Ω (fun x => ε_c x - symmGrad U_star x) ↔
      (∀ x ∈ Ω.domain, tensorDiv (symmGrad U_star) x = tensorDiv ε_c x) ∧
        (∀ x ∈ Ω.boundary,
          tensorMulVec (symmGrad U_star x) (Ω.normal x) = tensorMulVec (ε_c x) (Ω.normal x)) := by
  have hsymm_c1 : ContDiff ℝ 1 (symmGrad U_star) := contDiff_symmGrad hU_c2
  have hd1 : ∀ x a b, DifferentiableAt ℝ (fun y => ε_c y a b) x := fun x a b =>
    ((contDiff_pi.mp (contDiff_pi.mp hε_c1 a) b).differentiable one_ne_zero).differentiableAt
  have hd2 : ∀ x a b, DifferentiableAt ℝ (fun y => symmGrad U_star y a b) x := fun x a b =>
    ((contDiff_pi.mp (contDiff_pi.mp hsymm_c1 a) b).differentiable one_ne_zero).differentiableAt
  constructor
  · rintro ⟨heq, hbc⟩
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have h0 := heq x hx
      rw [tensorDiv_sub (hd1 x) (hd2 x), sub_eq_zero] at h0
      exact h0.symm
    · have h0 := hbc x hx
      simp only [tensorMulVec_sub_left, sub_eq_zero] at h0
      exact h0.symm
  · rintro ⟨heq, hbc⟩
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [tensorDiv_sub (hd1 x) (hd2 x), heq x hx, sub_self]
    · simp only [tensorMulVec_sub_left, hbc x hx, sub_self]

end

end Papers.arxiv_2502_14873
