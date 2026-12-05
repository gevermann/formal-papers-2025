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

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2511_04561.Connections

import PaperLib.Analysis.BanachAlgebra.ExponentialSurjectivity
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Existence
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Horizontal Sections, Fundamental Solution Matrices, and Local Factorizations (`Section 1.2`)

Formalization of Section 1.2 (`Horizontal Sections`, lines 402–430) of Mattia Morbello's paper
`arXiv:2511.04561` in Lean with standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Horizontal sections & fundamental matrices**: `IsHorizontalSectionOn`,
  `HorizontalSectionSpace`, `IsSolutionMatrixOn`, `IsFundamentalMatrixOn`.
- **Theorem 1.2**: `exists_fundamentalMatrixOn_starConvex`,
  `exists_fundamentalMatrixOn_simplyConnected`, `exists_fundamentalMatrixOn_simplyConnected_conn`,
  `solutionMatrix_eq_mul_const_of_isPreconnected`, `horizontalSectionEvalEquiv`,
  `horizontalSectionEvalEquiv_simplyConnected`.
- **Facts 1 & 2 & Stokes sectors**: `exists_puncturedDisk_monodromy_factorization`,
  `exists_logarithmic_meromorphic_factorization`, and order-2 Stokes sector asymptotics.
-/

public section

open Complex Filter Function Matrix OnePoint Polynomial Set Topology
open scoped Manifold MatrixGroups

namespace Papers.arxiv_2511_04561

/-! ### 3. Horizontal Sections, Theorem 1.2, Facts 1–2 & Stokes Sectors -/

section HorizontalSections

/-- Pointwise complex matrix evaluation of a rational connection matrix `Ω` on `ℂ`. -/
noncomputable def evalConnMatrix (Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j ↦ (Ω i j).eval (RingHom.id ℂ) z

theorem evalConnMatrix_apply (Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) (z : ℂ) (i j : Fin 2) :
    evalConnMatrix Ω z i j = (Ω i j).eval (RingHom.id ℂ) z := by rfl

/-- **Definition 1.4 (`Section 1.2`):** a holomorphic section `y` on `U ⊆ ℂ` is horizontal
(`(d + A) y = 0`) if `y'(z) = -A(z) y(z)` on `U`. -/
def IsHorizontalSectionOn (A : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (U : Set ℂ)
    (y : ℂ → Fin 2 → ℂ) : Prop :=
  ∀ z ∈ U, ∀ i, HasDerivAt (fun w ↦ y w i) (-(A z *ᵥ y z) i) z

/-- The `ℂ`-vector space of horizontal sections on `U ⊆ ℂ`. -/
def HorizontalSectionSpace (A : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (U : Set ℂ) :
    Submodule ℂ (U → Fin 2 → ℂ) where
  carrier := {y | ∃ Y : ℂ → Fin 2 → ℂ, IsHorizontalSectionOn A U Y ∧ ∀ x : U, Y x = y x}
  zero_mem' := ⟨0, fun z _ i ↦ by simpa using hasDerivAt_const z (0 : ℂ), fun _ ↦ rfl⟩
  add_mem' := by
    rintro _ _ ⟨Y₁, hY₁, ha⟩ ⟨Y₂, hY₂, hb⟩
    refine ⟨Y₁ + Y₂, fun z hz i ↦ ?_, fun x ↦ by simp [ha x, hb x]⟩
    convert (hY₁ z hz i).add (hY₂ z hz i) using 1
    simp only [Pi.add_apply, Matrix.mulVec_add]; ring
  smul_mem' := by
    rintro c _ ⟨Y, hY, ha⟩
    refine ⟨c • Y, fun z hz i ↦ ?_, fun x ↦ by simp [ha x]⟩
    convert (hY z hz i).const_mul c using 1
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_smul]; ring

/-- Matrix-valued solution `Y' = -A Y` on `U ⊆ ℂ`. -/
def IsSolutionMatrixOn (A : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (U : Set ℂ)
    (Y : ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ z ∈ U, ∀ i j, HasDerivAt (fun w ↦ Y w i j) (-(A z * Y z) i j) z

/-- Fundamental matrix of solutions: invertible matrix solution on `U ⊆ ℂ`. -/
def IsFundamentalMatrixOn (A : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (U : Set ℂ)
    (Y : ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  IsSolutionMatrixOn A U Y ∧ ∀ z ∈ U, IsUnit (Y z).det

private theorem ratFunc_eval_differentiableAt_of_order_nonneg {r : RatFunc ℂ} {a : ℂ}
    (hord : (0 : WithTop ℤ) ≤ (ratFuncOneForm r).order (a : OnePoint ℂ)) :
    DifferentiableAt ℂ (fun z ↦ r.eval (RingHom.id ℂ) z) a := by
  have hden : r.denom.eval a ≠ 0 := by
    intro h0
    have hnum : r.num.eval a ≠ 0 := by
      rcases RatFunc.isCoprime_num_denom r with ⟨u, v, huv⟩
      intro hn; have he := congrArg (Polynomial.eval a) huv; simp [h0, hn] at he
    set f : ℂ → ℂ := (ratFuncOneForm r).coeff OnePoint.affineChart
    have hf_ord : (-(0 : ℕ) : WithTop ℤ) ≤ meromorphicOrderAt f a := by
      simpa [TauCeti.RiemannSurface.OneForm.order_def, OnePoint.chartAt_coe,
        OnePoint.affineChart_coe] using hord
    have hf_mer : MeromorphicAt f a := by
      simpa [OnePoint.chartAt_coe, OnePoint.affineChart_coe] using
        (TauCeti.RiemannSurface.OneForm.meromorphicAt_def (ratFuncOneForm r) (a : OnePoint ℂ)).mp
          (ratFuncOneForm_meromorphicAt r (a : OnePoint ℂ))
    let φ : TauCeti.meromorphicGerms ℂ a := ⟨(f : Germ (𝓝[≠] a) ℂ),
      TauCeti.coe_mem_meromorphicGerms.mpr hf_mer⟩
    have hP0 : TauCeti.meromorphicGerms.principalPart φ = 0 := by
      have hφ : φ = TauCeti.meromorphicGerms.mk f hf_mer :=
        Subtype.ext (TauCeti.meromorphicGerms.coe_mk f hf_mer).symm
      have hdeg := TauCeti.meromorphicGerms.natDegree_principalPart_mk_le hf_mer hf_ord
      rw [← hφ] at hdeg
      rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg),
        TauCeti.meromorphicGerms.coeff_zero_principalPart φ, map_zero]
    obtain ⟨g, hg_an, hg_eq⟩ :=
      TauCeti.meromorphicGerms.exists_analyticAt_coe_sub_evalInvSub_principalPart φ
    have hg_ev : f =ᶠ[𝓝[≠] a] g := by
      rw [AddSubgroupClass.coe_sub, Polynomial.coe_evalInvSub, hP0] at hg_eq
      have hsub : (f - fun _ ↦ (0 : ℂ)) =ᶠ[𝓝[≠] a] g :=
        Filter.Germ.coe_eq.mp (by simpa [φ, ← Filter.Germ.coe_sub] using hg_eq)
      exact hsub.mono fun z hz ↦ by simpa using hz
    have hprod : Tendsto (fun z ↦ (r.denom.eval z / r.num.eval z) * f z) (𝓝[≠] a) (𝓝 0) := by
      have h1 : Tendsto (fun z ↦ r.denom.eval z / r.num.eval z) (𝓝[≠] a) (𝓝 0) := by
        have hc : ContinuousAt (fun z ↦ r.denom.eval z / r.num.eval z) a :=
          r.denom.continuous.continuousAt.div r.num.continuous.continuousAt hnum
        have ht : Tendsto (fun z ↦ r.denom.eval z / r.num.eval z) (𝓝 a) (𝓝 0) := by
          simpa [h0] using hc.tendsto
        exact ht.mono_left nhdsWithin_le_nhds
      have hg_t := (hg_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hg_ev.symm
      simpa using h1.mul hg_t
    have hconst : (fun z ↦ (r.denom.eval z / r.num.eval z) * f z) =ᶠ[𝓝[≠] a] fun _ ↦ (1 : ℂ) := by
      filter_upwards [ratFuncOneForm_coeff_affine_eventuallyEq r a, eventually_denom_ne_zero r a,
        nhdsWithin_le_nhds (r.num.continuous.continuousAt.eventually_ne hnum)] with z hz hd hn
      dsimp only [f]; rw [hz, (ratFunc_eval_eq_div_of_ne_zero (RatFunc.num_div_denom r).symm hd).2]
      field_simp
    exact zero_ne_one (tendsto_nhds_unique (hprod.congr' hconst) tendsto_const_nhds)
  have hfun : (fun z ↦ r.eval (RingHom.id ℂ) z) =ᶠ[𝓝 a] fun z ↦ r.num.eval z / r.denom.eval z := by
    filter_upwards [r.denom.continuous.continuousAt.eventually_ne hden] with z hz
    exact (ratFunc_eval_eq_div_of_ne_zero (RatFunc.num_div_denom r).symm hz).2
  exact ((r.num.differentiable.differentiableAt).div (r.denom.differentiable.differentiableAt)
    hden).congr_of_eventuallyEq hfun

/-- Outside `Supp(D)`, `evalConnMatrix C.omega0` is holomorphic. -/
theorem evalConnMatrix_differentiableAt_of_notMem_support (C : Rank2MeromorphicConnection)
    {a : ℂ} (ha : (a : OnePoint ℂ) ∉ C.divisor.support) (i j : Fin 2) :
    DifferentiableAt ℂ (fun z ↦ evalConnMatrix C.omega0 z i j) a := by
  have hord := C.pole_bound_finite a i j
  rw [Finsupp.notMem_support_iff.mp ha] at hord
  exact ratFunc_eval_differentiableAt_of_order_nonneg (by simpa using hord)

section PrivateDyson
open scoped Matrix.Norms.Operator

private theorem starConvex_tube {U : Set ℂ} (hU : IsOpen U) {x₀ z : ℂ}
    (hstar : StarConvex ℝ x₀ U) (hz : z ∈ U) :
    ∃ u : Set ℂ, IsOpen u ∧ z ∈ u ∧
      ∀ w ∈ u, ∀ t ∈ Set.uIcc (0 : ℝ) 1, x₀ + (t : ℂ) * (w - x₀) ∈ U := by
  let φ : ℂ × ℝ → ℂ := fun p ↦ x₀ + (p.2 : ℂ) * (p.1 - x₀)
  have hφ : Continuous φ := continuous_const.add
    ((Complex.continuous_ofReal.comp continuous_snd).mul (continuous_fst.sub continuous_const))
  obtain ⟨u, v, hu, _, hzu, hv, huv⟩ := generalized_tube_lemma (s := {z}) (t := Icc (0 : ℝ) 1)
    isCompact_singleton isCompact_Icc (hU.preimage hφ) fun p hp ↦ by
      have hp1 : p.1 = z := hp.1
      change φ p ∈ U
      have hm := hstar hz (a := 1 - p.2) (b := p.2) (by linarith [hp.2.2]) hp.2.1 (by ring)
      convert hm using 1
      simp only [φ, hp1, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
  refine ⟨u, hu, hzu rfl, fun w hw t ht ↦ ?_⟩
  have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le zero_le_one] using ht
  exact huv (Set.mk_mem_prod hw (hv ht'))

private noncomputable def radialPrim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x₀ : ℂ) (g : ℂ → E) (z : ℂ) : E :=
  ∫ t in (0 : ℝ)..1, (z - x₀) • g (x₀ + (t : ℂ) * (z - x₀))

private theorem hasDerivAt_radialPrim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {U : Set ℂ} (hU : IsOpen U) {x₀ : ℂ} (hstar : StarConvex ℝ x₀ U)
    {g : ℂ → E} (hg : DifferentiableOn ℂ g U) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (radialPrim x₀ g) (g z) z := by
  let φ : ℂ × ℝ → ℂ := fun p ↦ x₀ + (p.2 : ℂ) * (p.1 - x₀)
  have hφ_cont : Continuous φ := continuous_const.add
    ((Complex.continuous_ofReal.comp continuous_snd).mul (continuous_fst.sub continuous_const))
  obtain ⟨u, hu_open, hzu', huv'⟩ := starConvex_tube hU hstar hz
  have hderiv_wt : ∀ w ∈ u, ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℂ ↦ (y - x₀) • g (φ (y, t)))
        (g (φ (w, t)) + (w - x₀) • ((t : ℂ) • deriv g (φ (w, t)))) w := fun w hw t ht ↦ by
    have hg_at := (hg.differentiableAt (hU.mem_nhds (huv' w hw t ht))).hasDerivAt
    have hlin : HasDerivAt (fun y : ℂ ↦ x₀ + (t : ℂ) * (y - x₀)) (t : ℂ) w := by
      simpa using (((hasDerivAt_id w).sub_const x₀).const_mul (t : ℂ)).const_add x₀
    have h1 := ((hasDerivAt_id w).sub_const x₀).smul (hg_at.scomp w hlin)
    exact h1.congr_deriv (by simp [φ, add_comm])
  have hF₁ : ContinuousOn (Function.uncurry fun w (t : ℝ) ↦ (w - x₀) • g (φ (w, t)))
      (u ×ˢ Set.uIcc 0 1) :=
    (continuous_fst.sub continuous_const).continuousOn.smul
      (hg.continuousOn.comp hφ_cont.continuousOn fun p hp ↦ huv' p.1 hp.1 p.2 hp.2)
  have hF₂ : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      DifferentiableOn ℂ (fun w ↦ (w - x₀) • g (φ (w, t))) u := fun t ht w hw ↦
    (hderiv_wt w hw t ht).differentiableAt.differentiableWithinAt
  have hF₃ : ContinuousOn (fun p : ℂ × ℝ ↦
      fderiv ℂ (fun y ↦ (y - x₀) • g (φ (y, p.2))) p.1) (u ×ˢ Set.uIcc 0 1) := by
    have hφ_sub : MapsTo φ (u ×ˢ Set.uIcc 0 1) U := fun p hp ↦ huv' p.1 hp.1 p.2 hp.2
    have hmap : ContinuousOn (fun p : ℂ × ℝ ↦
        g (φ p) + (p.1 - x₀) • ((p.2 : ℂ) • deriv g (φ p))) (u ×ˢ Set.uIcc 0 1) :=
      (hg.continuousOn.comp hφ_cont.continuousOn hφ_sub).add <|
        (continuous_fst.sub continuous_const).continuousOn.smul <|
          (Complex.continuous_ofReal.comp continuous_snd).continuousOn.smul <|
            (hg.deriv hU).continuousOn.comp hφ_cont.continuousOn hφ_sub
    exact ((ContinuousLinearMap.smulRightL ℂ ℂ E (1 : ℂ →L[ℂ] ℂ)).continuous.comp_continuousOn
      hmap).congr fun p hp ↦ (hderiv_wt p.1 hp.1 p.2 hp.2).hasFDerivAt.fderiv
  have hfderiv := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
    (𝕜 := ℂ) (μ := MeasureTheory.volume) (hu_open.mem_nhds hzu') hF₁ hF₂ hF₃
  have hderiv_int : HasDerivAt (radialPrim x₀ g)
      (∫ t in (0 : ℝ)..1, (g (φ (z, t)) + (z - x₀) • ((t : ℂ) • deriv g (φ (z, t))))) z := by
    have heval : (∫ t in (0 : ℝ)..1, fderiv ℂ (fun y ↦ (y - x₀) • g (φ (y, t))) z) 1 =
        ∫ t in (0 : ℝ)..1, (g (φ (z, t)) + (z - x₀) • ((t : ℂ) • deriv g (φ (z, t)))) := by
      have hint : IntervalIntegrable
          (fun t : ℝ ↦ fderiv ℂ (fun y ↦ (y - x₀) • g (φ (y, t))) z) MeasureTheory.volume 0 1 :=
        (hF₃.comp (continuous_const.prodMk continuous_id).continuousOn
          fun t ht ↦ ⟨hzu', ht⟩).intervalIntegrable
      have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm
        ((ContinuousLinearMap.apply ℂ E (1 : ℂ)).restrictScalars ℝ) hint
      dsimp only [ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.apply_apply] at hcomm
      rw [← hcomm]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      change fderiv ℂ (fun y ↦ (y - x₀) • g (φ (y, t))) z 1 = _
      rw [(hderiv_wt z hzu' t ht).hasFDerivAt.fderiv]; simp
    exact hfderiv.hasDerivAt.congr_deriv heval
  have hftc : (∫ t in (0 : ℝ)..1, (g (φ (z, t)) + (z - x₀) • ((t : ℂ) • deriv g (φ (z, t))))) =
      g z := by
    have hftc_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ s • g (φ (z, s)))
          (g (φ (z, t)) + (z - x₀) • ((t : ℂ) • deriv g (φ (z, t)))) t := fun t ht ↦ by
      have hγ : HasDerivAt (fun s : ℝ ↦ φ (z, s)) (z - x₀) t := by
        simpa [φ] using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (z - x₀)).const_add x₀
      have hcomp := ((hg.differentiableAt (hU.mem_nhds (huv' z hzu' t ht))).hasDerivAt.hasFDerivAt
        |>.restrictScalars ℝ).comp_hasDerivAt t hγ
      have hsmul := (hasDerivAt_id t).smul hcomp
      refine hsmul.congr_deriv ?_
      simp only [id_eq, Function.comp_apply, one_smul, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, ← Complex.coe_smul]
      rw [add_comm, smul_comm]
    have hint : IntervalIntegrable
        (fun t : ℝ ↦ g (φ (z, t)) + (z - x₀) • ((t : ℂ) • deriv g (φ (z, t))))
        MeasureTheory.volume 0 1 :=
      ((hg.continuousOn.comp (hφ_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
        fun t ht ↦ huv' z hzu' t ht).add <| continuousOn_const.smul <|
          Complex.continuous_ofReal.continuousOn.smul <|
            (hg.deriv hU).continuousOn.comp
              (hφ_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
              fun t ht ↦ huv' z hzu' t ht).intervalIntegrable
    simpa [φ] using intervalIntegral.integral_eq_sub_of_hasDerivAt hftc_deriv hint
  rwa [hftc] at hderiv_int

private noncomputable def dysonTerm (x₀ : ℂ) (A : ℂ → Matrix (Fin 2) (Fin 2) ℂ) :
    ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ
  | 0, _ => 1
  | n + 1, z => radialPrim x₀ (fun w ↦ -(A w * dysonTerm x₀ A n w)) z

private theorem exists_solutionMatrix_starConvex {U : Set ℂ} (hU : IsOpen U) {x₀ : ℂ}
    (hstar : StarConvex ℝ x₀ U) {A : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hA : DifferentiableOn ℂ A U) :
    ∃ Y : ℂ → Matrix (Fin 2) (Fin 2) ℂ,
      Y x₀ = 1 ∧ ∀ z ∈ U, HasDerivAt Y (-(A z * Y z)) z := by
  have hd_term : ∀ n, DifferentiableOn ℂ (dysonTerm x₀ A n) U ∧
      ∀ z ∈ U, HasDerivAt (dysonTerm x₀ A (n + 1)) (-(A z * dysonTerm x₀ A n z)) z := by
    intro n; induction n with
    | zero => exact ⟨differentiableOn_const _, fun z hz ↦
        hasDerivAt_radialPrim hU hstar (hA.mul (differentiableOn_const _)).neg hz⟩
    | succ n ih =>
      have hdiff : DifferentiableOn ℂ (dysonTerm x₀ A (n + 1)) U :=
        fun z hz ↦ (ih.2 z hz).differentiableAt.differentiableWithinAt
      exact ⟨hdiff, fun z hz ↦ hasDerivAt_radialPrim hU hstar (hA.mul hdiff).neg hz⟩
  have hbound : ∀ {S : Set ℂ} {M : ℝ}, S ⊆ U → StarConvex ℝ x₀ S → 0 ≤ M →
      (∀ w ∈ S, ‖A w‖ ≤ M) → ∀ n, ∀ w ∈ S,
        ‖dysonTerm x₀ A n w‖ ≤ (M * ‖w - x₀‖) ^ n / (n.factorial : ℝ) := by
    intro S M hSU hSstar hM0 hAM n; induction n with
    | zero => intro w _; simp [dysonTerm]
    | succ n ih =>
      intro w hw
      have hle : ∀ t ∈ Ioc (0 : ℝ) 1,
          ‖(w - x₀) • (-(A (x₀ + (t : ℂ) * (w - x₀)) *
            dysonTerm x₀ A n (x₀ + (t : ℂ) * (w - x₀))))‖ ≤
          ((M * ‖w - x₀‖) ^ (n + 1) / (n.factorial : ℝ)) * t ^ n := fun t ht ↦ by
        have hmem : x₀ + (t : ℂ) * (w - x₀) ∈ S := by
          convert hSstar hw (a := 1 - t) (b := t) (by linarith [ht.2]) ht.1.le (by ring) using 1
          simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
        have hdist : ‖(x₀ + (t : ℂ) * (w - x₀)) - x₀‖ = t * ‖w - x₀‖ := by
          rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
        calc ‖(w - x₀) • (-(A (x₀ + (t : ℂ) * (w - x₀)) *
              dysonTerm x₀ A n (x₀ + (t : ℂ) * (w - x₀))))‖
            = ‖w - x₀‖ * ‖A (x₀ + (t : ℂ) * (w - x₀)) *
                dysonTerm x₀ A n (x₀ + (t : ℂ) * (w - x₀))‖ := by rw [norm_smul, norm_neg]
          _ ≤ ‖w - x₀‖ * (M * ((M * ‖(x₀ + (t : ℂ) * (w - x₀)) - x₀‖) ^ n / (n.factorial : ℝ))) :=
              mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans <|
                mul_le_mul (hAM _ hmem) (ih _ hmem) (norm_nonneg _) hM0) (norm_nonneg _)
          _ = ((M * ‖w - x₀‖) ^ (n + 1) / (n.factorial : ℝ)) * t ^ n := by
              rw [hdist, show M * (t * ‖w - x₀‖) = (M * ‖w - x₀‖) * t by ring, mul_pow, pow_succ]
              ring
      have hpow_int : ∫ t in (0 : ℝ)..1, t ^ n = 1 / ((n : ℝ) + 1) := by
        have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun s : ℝ ↦ s ^ (n + 1) / ((n : ℝ) + 1)) (t ^ n) t := fun t _ ↦ by
          convert (hasDerivAt_pow (n + 1) t).div_const ((n : ℝ) + 1) using 1
          have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
          push_cast; field_simp
        simpa [zero_pow (Nat.succ_ne_zero n)] using intervalIntegral.integral_eq_sub_of_hasDerivAt
          hd ((continuous_pow n).intervalIntegrable (μ := MeasureTheory.volume) 0 1)
      refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (Filter.Eventually.of_forall hle)
        ((continuous_const.mul (continuous_pow n)).intervalIntegrable 0 1)).trans_eq ?_
      rw [intervalIntegral.integral_const_mul, hpow_int]
      simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hfac : ((n.factorial : ℝ)) ≠ 0 := by positivity
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp
  refine ⟨fun z ↦ ∑' n, dysonTerm x₀ A n z, ?_, fun y hy ↦ ?_⟩
  · dsimp only
    rw [tsum_eq_single 0 fun n hn ↦ by
      cases n with
      | zero => exact absurd rfl hn
      | succ m => simp [dysonTerm, radialPrim]]
    rfl
  · let φ : ℂ × ℝ → ℂ := fun p ↦ x₀ + (p.2 : ℂ) * (p.1 - x₀)
    have hφ_cont : Continuous φ := continuous_const.add
      ((Complex.continuous_ofReal.comp continuous_snd).mul (continuous_fst.sub continuous_const))
    obtain ⟨u, hu_open, hyu, huv⟩ := starConvex_tube hU hstar hy
    obtain ⟨δ, hδpos, hδsub⟩ := Metric.isOpen_iff.mp hu_open y hyu
    set r := δ / 2; have hrpos : 0 < r := half_pos hδpos
    have hcb_u : Metric.closedBall y r ⊆ u :=
      (Metric.closedBall_subset_ball (half_lt_self hδpos)).trans hδsub
    set S := φ '' (Metric.closedBall y r ×ˢ Icc (0 : ℝ) 1)
    have hS_sub : S ⊆ U := by
      rintro _ ⟨⟨w, t⟩, ⟨hw, ht⟩, rfl⟩
      exact huv w (hcb_u hw) t (by simpa [Set.uIcc_of_le zero_le_one] using ht)
    have hS_comp : IsCompact S := ((isCompact_closedBall y r).prod isCompact_Icc).image hφ_cont
    have hS_star : StarConvex ℝ x₀ S := by
      rintro _ ⟨⟨w, t⟩, ⟨hw, ht⟩, rfl⟩ a b ha hb hab
      refine ⟨(w, b * t), ⟨hw, mul_nonneg hb ht.1,
        (mul_le_of_le_one_left ht.1 (by linarith)).trans ht.2⟩, ?_⟩
      simp only [φ, Complex.real_smul, Complex.ofReal_mul]
      have ha' : (a : ℂ) = 1 - (b : ℂ) := by exact_mod_cast (show a = 1 - b by linarith)
      rw [ha']; ring
    have hcb_S : Metric.closedBall y r ⊆ S := fun w hw ↦
      ⟨(w, 1), ⟨hw, zero_le_one, le_rfl⟩, by simp [φ]⟩
    obtain ⟨M₀, hM₀⟩ := (hS_comp.image_of_continuousOn
      (continuous_norm.comp_continuousOn
        (hA.continuousOn.mono hS_sub))).isBounded.subset_closedBall 0
    obtain ⟨R₀, hR₀⟩ := (hS_comp.image_of_continuousOn
      (continuous_norm.comp_continuousOn
        (continuous_id.sub continuous_const).continuousOn)).isBounded.subset_closedBall 0
    set M := max M₀ 0; set R := max R₀ 0; have hM0 : 0 ≤ M := le_max_right _ _
    have hAM : ∀ w ∈ S, ‖A w‖ ≤ M := fun w hw ↦
      ((mem_closedBall_zero_iff.mp (hM₀ ⟨w, hw, rfl⟩)).trans' (le_abs_self _)).trans
        (le_max_left _ _)
    have hRS : ∀ w ∈ S, ‖w - x₀‖ ≤ R := fun w hw ↦
      ((mem_closedBall_zero_iff.mp (hR₀ ⟨w, hw, rfl⟩)).trans' (le_abs_self _)).trans
        (le_max_left _ _)
    let g' : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ
      | 0, _ => 0
      | n + 1, w => -(A w * dysonTerm x₀ A n w)
    let u_bd : ℕ → ℝ
      | 0 => 0
      | n + 1 => M * ((M * R) ^ n / (n.factorial : ℝ))
    have hu_sum : Summable u_bd :=
      (summable_nat_add_iff 1).mp ((Real.summable_pow_div_factorial (M * R)).mul_left M)
    have hterm_bd : ∀ w ∈ S, ∀ n, ‖g' n w‖ ≤ u_bd n := fun w hwS n ↦ by
      cases n with
      | zero => simp [g', u_bd]
      | succ m =>
        simp only [g', u_bd, norm_neg]
        exact (norm_mul_le _ _).trans <| mul_le_mul (hAM w hwS)
          ((hbound hS_sub hS_star hM0 hAM m w hwS).trans <|
            div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hM0 (norm_nonneg _))
              (mul_le_mul_of_nonneg_left (hRS w hwS) hM0) m) (Nat.cast_nonneg _))
          (norm_nonneg _) hM0
    have hdy_sum : Summable fun n ↦ dysonTerm x₀ A n y := by
      refine Summable.of_norm_bounded (Real.summable_pow_div_factorial (M * R)) fun n ↦ ?_
      have hyS : y ∈ S := hcb_S (Metric.mem_closedBall_self hrpos.le)
      exact (hbound hS_sub hS_star hM0 hAM n y hyS).trans <|
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hM0 (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (hRS y hyS) hM0) n) (Nat.cast_nonneg _)
    have htsum := hasDerivAt_tsum_of_isPreconnected (g' := g') hu_sum Metric.isOpen_ball
      (convex_ball y r).isPreconnected
      (fun n w hw ↦ by
        have hwU : w ∈ U := hS_sub (hcb_S (Metric.ball_subset_closedBall hw))
        cases n with
        | zero => exact hasDerivAt_const w (1 : Matrix (Fin 2) (Fin 2) ℂ)
        | succ m => exact (hd_term m).2 w hwU)
      (fun n w hw ↦ hterm_bd w (hcb_S (Metric.ball_subset_closedBall hw)) n)
      (Metric.mem_ball_self hrpos) hdy_sum (Metric.mem_ball_self hrpos)
    have hsum_eq : (∑' n, g' n y) = -(A y * ∑' n, dysonTerm x₀ A n y) := by
      have hmul_sum := (-ContinuousLinearMap.mul ℂ (Matrix (Fin 2) (Fin 2) ℂ) (A y)).hasSum
        hdy_sum.hasSum
      have hg_sum : Summable fun n ↦ g' n y :=
        hu_sum.of_norm_bounded (hterm_bd y (hcb_S (Metric.mem_closedBall_self hrpos.le)))
      rw [hg_sum.tsum_eq_zero_add]
      have hts := hmul_sum.tsum_eq
      change (0 : Matrix (Fin 2) (Fin 2) ℂ) + ∑' n, -(A y * dysonTerm x₀ A n y) = _
      rw [zero_add]
      exact hts
    exact htsum.congr_deriv hsum_eq

private theorem hasDerivAt_matrix_of_entrywise {f f' : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {z : ℂ}
    (h : ∀ i j, HasDerivAt (fun w ↦ f w i j) (f' z i j) z) : HasDerivAt f (f' z) z := by
  let L : (Fin 2 × Fin 2 → ℂ) →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    LinearMap.mkContinuous
      ⟨⟨fun g ↦ Matrix.of fun i j ↦ g (i, j), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ 2 fun g ↦ by
        have hle : ‖Matrix.of (fun i j ↦ g (i, j))‖₊ ≤ 2 * ‖g‖₊ := by
          rw [Matrix.linfty_opNNNorm_def]
          refine Finset.sup_le fun i _ ↦ ?_
          rw [Fin.sum_univ_two, two_mul]
          exact add_le_add (nnNorm_le_pi_nnNorm g (i, 0)) (nnNorm_le_pi_nnNorm g (i, 1))
        exact hle
  have h1 := L.hasFDerivAt.comp_hasDerivAt z
    ((hasFDerivAt_pi.mpr fun p : Fin 2 × Fin 2 ↦ (h p.1 p.2).hasFDerivAt).hasDerivAt)
  exact h1.congr_deriv (by ext i j; simp [L]; rfl)

private theorem entrywise_hasDerivAt_of_matrix {f : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {M : Matrix (Fin 2) (Fin 2) ℂ} {z : ℂ} (h : HasDerivAt f M z) (i j : Fin 2) :
    HasDerivAt (fun w ↦ f w i j) (M i j) z :=
  let L : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ := ⟨⟨fun A ↦ A i j, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt z h

private theorem differentiableOn_matrix_of_entrywise {U : Set ℂ} {A : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hA : ∀ z ∈ U, ∀ i j, DifferentiableAt ℂ (fun w ↦ A w i j) z) : DifferentiableOn ℂ A U :=
  fun z hz ↦ (hasDerivAt_matrix_of_entrywise (f' := fun w i j ↦ deriv (fun u ↦ A u i j) w)
    fun i j ↦ (hA z hz i j).hasDerivAt).differentiableAt.differentiableWithinAt

private theorem exp_smul_hasDerivAt_entrywise (B : Matrix (Fin 2) (Fin 2) ℂ) (w : ℂ) (i j : Fin 2) :
    HasDerivAt (fun u : ℂ ↦ NormedSpace.exp (u • B) i j) ((NormedSpace.exp (w • B) * B) i j) w :=
  entrywise_hasDerivAt_of_matrix (hasDerivAt_exp_smul_const B w) i j

private theorem halfPlane_opNorm_growth_of_ode {u₀ M : ℝ}
    {Y B : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hderiv : ∀ w : ℂ, w.re ≤ u₀ → HasDerivAt Y (B w * Y w) w)
    (hB : ∀ w : ℂ, w.re ≤ u₀ → ‖B w‖ ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, w.re ≤ u₀ → |w.im| ≤ Real.pi →
      ‖Y w‖ ≤ C * Real.exp (M * (u₀ - w.re)) := by
  have hcont : ContinuousOn (fun v : ℝ ↦ ‖Y ((u₀ : ℂ) + (v : ℂ) * Complex.I)‖)
      (Icc (-Real.pi) Real.pi) :=
    continuous_norm.comp_continuousOn fun v _ ↦
      ((hderiv _ (by simp)).continuousAt.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
      ).continuousWithinAt
  obtain ⟨c, hc⟩ := (isCompact_Icc.image_of_continuousOn hcont).isBounded.subset_closedBall 0
  refine ⟨max c 0, le_max_right _ _, fun w hwre hwim ↦ ?_⟩
  set s := u₀ - w.re; have hs0 : 0 ≤ s := sub_nonneg.mpr hwre
  let γ : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦ Y ((u₀ : ℂ) - (t : ℂ) + (w.im : ℂ) * Complex.I)
  have hre : ∀ t ∈ Icc 0 s, ((u₀ : ℂ) - (t : ℂ) + (w.im : ℂ) * Complex.I).re ≤ u₀ := fun t ht ↦ by
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]; linarith [ht.1]
  have hγd : ∀ t ∈ Icc 0 s, HasDerivAt γ
      (-(B ((u₀ : ℂ) - (t : ℂ) + (w.im : ℂ) * Complex.I) * γ t)) t := fun t ht ↦ by
    have hlin : HasDerivAt (fun τ : ℝ ↦ (u₀ : ℂ) - (τ : ℂ) + (w.im : ℂ) * Complex.I) (-1) t := by
      simpa using ((hasDerivAt_const t (u₀ : ℂ)).sub Complex.ofRealCLM.hasDerivAt).add_const
        ((w.im : ℂ) * Complex.I)
    have hcomp := ((hderiv _ (hre t ht)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
    exact hcomp.congr_deriv (by
      change (ContinuousLinearMap.toSpanSingleton ℂ
        (B ((u₀ : ℂ) - (t : ℂ) + (w.im : ℂ) * Complex.I) * γ t)) (-1) = _
      simp [γ])
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun t ht ↦ (hγd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hγd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (δ := max c 0) (K := M) (ε := 0)
    (by
      have hv := hc ⟨w.im, abs_le.mp hwim, rfl⟩
      have hle : ‖Y ((u₀ : ℂ) + (w.im : ℂ) * Complex.I)‖ ≤ max c 0 :=
        ((le_abs_self _).trans (mem_closedBall_zero_iff.mp hv)).trans (le_max_left _ _)
      simpa [γ] using hle)
    (fun t ht ↦ by
      rw [add_zero, norm_neg]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        (hB _ (hre t (Ico_subset_Icc_self ht))) (norm_nonneg _)))
    s ⟨hs0, le_rfl⟩
  have hγs : γ s = Y w := by dsimp only [γ, s]; congr 1; apply Complex.ext <;> simp
  rw [hγs, sub_zero, gronwallBound_ε0] at hgr; exact hgr

private theorem halfPlane_exp_smul_opNorm_bound (u₀ : ℝ) (B : Matrix (Fin 2) (Fin 2) ℂ) (σ : ℝ)
    (hσ : |σ| = 1) (w : ℂ) (hwre : w.re ≤ u₀) (hwim : |w.im| ≤ Real.pi) :
    ‖NormedSpace.exp ((σ • w) • B)‖ ≤
      Real.exp ((|u₀| + Real.pi) * ‖B‖) * Real.exp (‖B‖ * (u₀ - w.re)) := by
  have hw_le : ‖w‖ ≤ |u₀| + Real.pi + (u₀ - w.re) := by
    have h1 := Complex.norm_le_abs_re_add_abs_im w
    have h2 : |w.re| ≤ |u₀| + (u₀ - w.re) := by
      rcases le_total 0 w.re with h | h <;> rcases le_total 0 u₀ with hu | hu <;>
        simp [abs_of_nonneg, abs_of_nonpos, *] <;> linarith
    linarith
  have hsm : ‖(σ • w) • B‖ ≤ (|u₀| + Real.pi) * ‖B‖ + ‖B‖ * (u₀ - w.re) := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, hσ, one_mul]
    nlinarith [norm_nonneg B]
  calc ‖NormedSpace.exp ((σ • w) • B)‖
      ≤ Real.exp ‖(σ • w) • B‖ := TauCeti.norm_exp_le_exp_norm (by simp) _
    _ ≤ Real.exp ((|u₀| + Real.pi) * ‖B‖ + ‖B‖ * (u₀ - w.re)) := Real.exp_le_exp.mpr hsm
    _ = Real.exp ((|u₀| + Real.pi) * ‖B‖) * Real.exp (‖B‖ * (u₀ - w.re)) := Real.exp_add _ _

private theorem entry_norm_le_of_mul_opNorm {X Y : Matrix (Fin 2) (Fin 2) ℂ} (i j : Fin 2) :
    ‖(X * Y) i j‖ ≤ ‖X‖ * ‖Y‖ :=
  (Matrix.norm_apply_le_linfty_opNorm (X * Y) i j).trans (norm_mul_le X Y)

end PrivateDyson

private theorem hasDerivAt_matMul_entry {X X' Y Y' : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {z : ℂ}
    (hX : ∀ i j, HasDerivAt (fun w ↦ X w i j) (X' z i j) z)
    (hY : ∀ i j, HasDerivAt (fun w ↦ Y w i j) (Y' z i j) z) (i j : Fin 2) :
    HasDerivAt (fun w ↦ (X w * Y w) i j) ((X' z * Y z + X z * Y' z) i j) z := by
  rw [show (fun w ↦ (X w * Y w) i j) = fun w ↦ X w i 0 * Y w 0 j + X w i 1 * Y w 1 j from
    funext fun w ↦ by simp [Matrix.mul_apply, Fin.sum_univ_two]]
  convert ((hX i 0).mul (hY 0 j)).add ((hX i 1).mul (hY 1 j)) using 1
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]; ring

private theorem const_of_hasDerivAt_zero_preconnected {U : Set ℂ} (hU : IsOpen U)
    (hconn : IsPreconnected U) {f : ℂ → ℂ} (hf : ∀ z ∈ U, HasDerivAt f 0 z) {x₀ z : ℂ}
    (hx₀ : x₀ ∈ U) (hz : z ∈ U) : f z = f x₀ :=
  hU.is_const_of_deriv_eq_zero hconn
    (fun w hw ↦ (hf w hw).differentiableAt.differentiableWithinAt) (fun w hw ↦ (hf w hw).deriv)
    hz hx₀

private theorem hasDerivAt_matInv_of_solution {U : Set ℂ} (hU : IsOpen U)
    {A Y : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hY : IsFundamentalMatrixOn A U Y) :
    ∀ z ∈ U, ∀ i j, HasDerivAt (fun w ↦ (Y w)⁻¹ i j) (((Y z)⁻¹ * A z) i j) z := by
  intro z hz i j
  have hdet_ne : (Y z).det ≠ 0 := isUnit_iff_ne_zero.mp (hY.2 z hz)
  have hdet_d : DifferentiableAt ℂ (fun w ↦ (Y w).det) z := by
    rw [show (fun w ↦ (Y w).det) = fun w ↦ Y w 0 0 * Y w 1 1 - Y w 0 1 * Y w 1 0 from
      funext fun w ↦ Matrix.det_fin_two _]
    exact (((hY.1 z hz 0 0).differentiableAt).mul (hY.1 z hz 1 1).differentiableAt).sub
      (((hY.1 z hz 0 1).differentiableAt).mul (hY.1 z hz 1 0).differentiableAt)
  have hZ_d : ∀ r c, DifferentiableAt ℂ (fun w ↦ (Y w)⁻¹ r c) z := fun r c ↦ by
    have hcongr : (fun w ↦ (Y w)⁻¹ r c) =ᶠ[𝓝 z] fun w ↦ ((Y w).det)⁻¹ * (Y w).adjugate r c :=
      Filter.Eventually.of_forall fun w ↦ by simp [Matrix.inv_def]
    refine ((hdet_d.inv hdet_ne).mul ?_).congr_of_eventuallyEq hcongr
    simp_rw [Matrix.adjugate_fin_two]; fin_cases r <;> fin_cases c
    · exact (hY.1 z hz 1 1).differentiableAt
    · exact (hY.1 z hz 0 1).differentiableAt.neg
    · exact (hY.1 z hz 1 0).differentiableAt.neg
    · exact (hY.1 z hz 0 0).differentiableAt
  have hprod : ∀ a b, ((Matrix.of fun r c ↦ deriv (fun w ↦ (Y w)⁻¹ r c) z) * Y z +
      (Y z)⁻¹ * (-(A z * Y z))) a b = 0 := fun a b ↦ by
    have h0 : HasDerivAt (fun w ↦ ((Y w)⁻¹ * Y w) a b) 0 z :=
      (hasDerivAt_const z ((1 : Matrix (Fin 2) (Fin 2) ℂ) a b)).congr_of_eventuallyEq <| by
        filter_upwards [hU.mem_nhds hz] with w hw; rw [Matrix.nonsing_inv_mul _ (hY.2 w hw)]
    exact (hasDerivAt_matMul_entry (X' := fun _ ↦ Matrix.of fun r c ↦ deriv (fun w ↦ (Y w)⁻¹ r c) z)
      (Y' := fun w ↦ -(A w * Y w)) (fun r c ↦ (hZ_d r c).hasDerivAt) (hY.1 z hz) a b).unique h0
  have hmat : (Matrix.of fun r c ↦ deriv (fun w ↦ (Y w)⁻¹ r c) z) = (Y z)⁻¹ * A z := by
    have hmul : (Matrix.of fun r c ↦ deriv (fun w ↦ (Y w)⁻¹ r c) z) * Y z =
        (Y z)⁻¹ * A z * Y z := by
      ext a b; have h := hprod a b
      rw [Matrix.add_apply, Matrix.mul_neg, Matrix.neg_apply, ← Matrix.mul_assoc] at h
      linear_combination h
    calc _ = _ * Y z * (Y z)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hY.2 z hz), Matrix.mul_one]
      _ = _ := by rw [hmul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hY.2 z hz), Matrix.mul_one]
  simpa [← congrFun (congrFun hmat i) j] using (hZ_d i j).hasDerivAt

/-- **Theorem 1.2(i) (`Section 1.2`):** on any star-convex open `U ⊆ ℂ` where `A` is holomorphic,
there exists a fundamental matrix of solutions `Y` with `Y(x₀) = I₂`. -/
theorem exists_fundamentalMatrixOn_starConvex {U : Set ℂ} (hU : IsOpen U) {x₀ : ℂ}
    (hx₀ : x₀ ∈ U) (hstar : StarConvex ℝ x₀ U) {A : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hA : ∀ z ∈ U, ∀ i j, DifferentiableAt ℂ (fun w ↦ A w i j) z) :
    ∃ Y : ℂ → Matrix (Fin 2) (Fin 2) ℂ, IsFundamentalMatrixOn A U Y ∧ Y x₀ = 1 := by
  obtain ⟨Y, hYx₀, hYd⟩ := exists_solutionMatrix_starConvex hU hstar
    (differentiableOn_matrix_of_entrywise hA)
  obtain ⟨W, hWx₀, hWd⟩ := exists_solutionMatrix_starConvex hU hstar
    (differentiableOn_matrix_of_entrywise (A := fun z ↦ -(A z)ᵀ) fun z hz i j ↦ (hA z hz j i).neg)
  have hY_ent : IsSolutionMatrixOn A U Y := fun z hz i j ↦
    entrywise_hasDerivAt_of_matrix (hYd z hz) i j
  have hZ_ent : ∀ z ∈ U, ∀ i j, HasDerivAt (fun w ↦ (W w)ᵀ i j) (((W z)ᵀ * A z) i j) z :=
    fun z hz i j ↦ (entrywise_hasDerivAt_of_matrix (hWd z hz) j i).congr_deriv <| by
      simp only [Matrix.neg_mul, neg_neg, Matrix.transpose_apply, Matrix.mul_apply,
        Fin.sum_univ_two]
      ring
  have hZY : ∀ z ∈ U, (W z)ᵀ * Y z = 1 := fun z hz ↦ by
    ext i j
    have hconst := const_of_hasDerivAt_zero_preconnected hU
      (hstar.isPathConnected hx₀).isConnected.isPreconnected
      (f := fun w ↦ ((W w)ᵀ * Y w) i j) (fun w hw ↦
        (hasDerivAt_matMul_entry (X' := fun u ↦ (W u)ᵀ * A u) (Y' := fun u ↦ -(A u * Y u))
          (hZ_ent w hw) (hY_ent w hw) i j).congr_deriv <| by
            simp only [Matrix.mul_neg, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_assoc,
              add_neg_cancel]) hx₀ hz
    rw [hconst, hWx₀, hYx₀, Matrix.transpose_one, Matrix.one_mul]
  refine ⟨Y, ⟨hY_ent, fun z hz ↦ ?_⟩, hYx₀⟩
  have hdet := congrArg Matrix.det (hZY z hz)
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact isUnit_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hdet

/-- **Theorem 1.2(ii) (`Section 1.2`):** on a connected open `U ⊆ ℂ`, any solution matrix `Y'`
differs from a fundamental matrix `Y` by a constant right factor `Y'(z) = Y(z) · C`. -/
theorem solutionMatrix_eq_mul_const_of_isPreconnected {U : Set ℂ} (hU : IsOpen U)
    (hconn : IsPreconnected U) {A : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {Y Y' : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hY : IsFundamentalMatrixOn A U Y)
    (hY' : IsSolutionMatrixOn A U Y') {x₀ : ℂ} (hx₀ : x₀ ∈ U) :
    ∀ z ∈ U, Y' z = Y z * ((Y x₀)⁻¹ * Y' x₀) := by
  have hZ := hasDerivAt_matInv_of_solution hU hY
  have hconst : ∀ z ∈ U, (Y z)⁻¹ * Y' z = (Y x₀)⁻¹ * Y' x₀ := fun z hz ↦ by
    ext i j
    exact const_of_hasDerivAt_zero_preconnected hU hconn (f := fun w ↦ ((Y w)⁻¹ * Y' w) i j)
      (fun w hw ↦ (hasDerivAt_matMul_entry (X' := fun u ↦ (Y u)⁻¹ * A u)
        (Y' := fun u ↦ -(A u * Y' u)) (hZ w hw) (hY' w hw) i j).congr_deriv <| by
          simp only [Matrix.mul_neg, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_assoc,
            add_neg_cancel]) hx₀ hz
  intro z hz
  rw [← hconst z hz, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hY.2 z hz), Matrix.one_mul]

/-- **Theorem 1.2(iii) (`Section 1.2`):** evaluation at any `x₀ ∈ U` is a `ℂ`-linear isomorphism
`HorizontalSectionSpace A U ≃ₗ[ℂ] (Fin 2 → ℂ)`. -/
noncomputable def horizontalSectionEvalEquiv {U : Set ℂ} (hU : IsOpen U) (hconn : IsPreconnected U)
    {A : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {Y : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hY : IsFundamentalMatrixOn A U Y) {x₀ : ℂ} (hx₀ : x₀ ∈ U) :
    HorizontalSectionSpace A U ≃ₗ[ℂ] (Fin 2 → ℂ) where
  toFun s := s.1 ⟨x₀, hx₀⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨fun x ↦ Y x *ᵥ ((Y x₀)⁻¹ *ᵥ v),
    ⟨fun z ↦ Y z *ᵥ ((Y x₀)⁻¹ *ᵥ v), fun z hz i ↦ by
      rw [show (fun w ↦ (Y w *ᵥ ((Y x₀)⁻¹ *ᵥ v)) i) =
        fun w ↦ Y w i 0 * ((Y x₀)⁻¹ *ᵥ v) 0 + Y w i 1 * ((Y x₀)⁻¹ *ᵥ v) 1 from
        funext fun w ↦ by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]]
      refine (((hY.1 z hz i 0).mul_const _).add ((hY.1 z hz i 1).mul_const _)).congr_deriv ?_
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]; ring, fun _ ↦ rfl⟩⟩
  left_inv := by
    rintro ⟨y, Ys, hYs, hEq⟩; apply Subtype.ext; funext ⟨z, hz⟩
    let M' : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun w ↦ Matrix.of fun i _ ↦ Ys w i
    have hM' : IsSolutionMatrixOn A U M' := fun w hw i j ↦
      (hYs w hw i).congr_deriv <| by
        simp [M', Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
    have hrel := solutionMatrix_eq_mul_const_of_isPreconnected hU hconn hY hM' hx₀ z hz
    ext i; have hij := congrFun (congrFun hrel i) 0
    simp only [M', Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
      hEq ⟨z, hz⟩, hEq ⟨x₀, hx₀⟩] at hij ⊢
    linear_combination -hij
  right_inv v := by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hY.2 x₀ hx₀)]

/-- **Theorem 1.2(i) (`Section 1.2`, general simply connected open `U ⊆ ℂ`):** on any simply
connected open `U ⊆ ℂ` where `A` is holomorphic and `x₀ ∈ U`, there exists a fundamental matrix of
solutions `Y` with `Y(x₀) = I₂`, obtained by pulling back to the unit disk via the Riemann Mapping
Theorem (or directly on `ℂ` when `U = univ`). -/
theorem exists_fundamentalMatrixOn_simplyConnected
    {U : Set ℂ} {x₀ : ℂ} {A : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hU : IsOpen U) (hUsc : IsSimplyConnected U) (hx₀ : x₀ ∈ U)
    (hA : ∀ z ∈ U, ∀ i j, DifferentiableAt ℂ (fun w ↦ A w i j) z) :
    ∃ Y : ℂ → Matrix (Fin 2) (Fin 2) ℂ, IsFundamentalMatrixOn A U Y ∧ Y x₀ = 1 := by
  by_cases hUniv : U = Set.univ
  · subst hUniv
    exact exists_fundamentalMatrixOn_starConvex hU hx₀ (starConvex_univ x₀) hA
  · obtain ⟨f, hf_bij, hf_diff, hg_diff, hgf, _⟩ :=
      TauCeti.exists_bijOn_ball_differentiableOn_invFunOn hU hUsc hUniv
    set g : ℂ → ℂ := Function.invFunOn f U
    let B : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun w ↦ deriv g w • A (g w)
    have hB : ∀ w ∈ Metric.ball (0 : ℂ) 1, ∀ i j, DifferentiableAt ℂ (fun u ↦ B u i j) w := by
      intro w hw i j
      have hw_nhds : Metric.ball (0 : ℂ) 1 ∈ 𝓝 w := Metric.isOpen_ball.mem_nhds hw
      have hdg : DifferentiableAt ℂ (deriv g) w :=
        (hg_diff.deriv Metric.isOpen_ball).differentiableAt hw_nhds
      have hgw : g w ∈ U := Function.invFunOn_mem (hf_bij.surjOn hw)
      have hAg : DifferentiableAt ℂ (fun u ↦ A (g u) i j) w :=
        (hA (g w) hgw i j).comp w (hg_diff.differentiableAt hw_nhds)
      exact (hdg.mul hAg).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ by simp [B])
    have hfx₀ : f x₀ ∈ Metric.ball (0 : ℂ) 1 := hf_bij.mapsTo hx₀
    obtain ⟨Z, hZ, hZ0⟩ := exists_fundamentalMatrixOn_starConvex Metric.isOpen_ball hfx₀
      ((convex_ball (0 : ℂ) 1).starConvex hfx₀) hB
    refine ⟨fun z ↦ Z (f z), ⟨fun z hz i j ↦ ?_, fun z hz ↦ hZ.2 (f z) (hf_bij.mapsTo hz)⟩, hZ0⟩
    have hfz : f z ∈ Metric.ball (0 : ℂ) 1 := hf_bij.mapsTo hz
    have hf_at : HasDerivAt f (deriv f z) z :=
      (hf_diff.differentiableAt (hU.mem_nhds hz)).hasDerivAt
    have hg_at : HasDerivAt g (deriv g (f z)) (f z) :=
      (hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hfz)).hasDerivAt
    have hgf_deriv : deriv g (f z) * deriv f z = 1 := by
      have h1 : HasDerivAt (g ∘ f) (deriv g (f z) * deriv f z) z := hg_at.comp z hf_at
      have h2 : HasDerivAt (g ∘ f) 1 z :=
        (hasDerivAt_id z).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ hgf hw)
      exact h1.unique h2
    refine ((hZ.1 (f z) hfz i j).comp z hf_at).congr_deriv ?_
    have hBZ : (B (f z) * Z (f z)) i j = deriv g (f z) * (A z * Z (f z)) i j := by
      simp only [B, hgf hz, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    rw [hBZ]
    calc -(deriv g (f z) * (A z * Z (f z)) i j) * deriv f z
        = -((deriv g (f z) * deriv f z) * (A z * Z (f z)) i j) := by ring
      _ = -(A z * Z (f z)) i j := by rw [hgf_deriv, one_mul]

/-- **Theorem 1.2(iii) (`Section 1.2`, general simply connected open `U ⊆ ℂ`):** evaluation at
`x₀ ∈ U` is a `ℂ`-linear isomorphism `HorizontalSectionSpace A U ≃ₗ[ℂ] (Fin 2 → ℂ)` on any simply
connected open `U ⊆ ℂ` where `A` is holomorphic. -/
noncomputable def horizontalSectionEvalEquiv_simplyConnected
    {U : Set ℂ} {x₀ : ℂ} {A : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hU : IsOpen U) (hUsc : IsSimplyConnected U) (hx₀ : x₀ ∈ U)
    (hA : ∀ z ∈ U, ∀ i j, DifferentiableAt ℂ (fun w ↦ A w i j) z) :
    HorizontalSectionSpace A U ≃ₗ[ℂ] (Fin 2 → ℂ) :=
  horizontalSectionEvalEquiv hU hUsc.isPathConnected.isConnected.isPreconnected
    (exists_fundamentalMatrixOn_simplyConnected hU hUsc hx₀ hA).choose_spec.1 hx₀

theorem horizontalSectionEvalEquiv_simplyConnected_apply
    {U : Set ℂ} {x₀ : ℂ} {A : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hU : IsOpen U) (hUsc : IsSimplyConnected U) (hx₀ : x₀ ∈ U)
    (hA : ∀ z ∈ U, ∀ i j, DifferentiableAt ℂ (fun w ↦ A w i j) z)
    (s : HorizontalSectionSpace A U) :
    horizontalSectionEvalEquiv_simplyConnected hU hUsc hx₀ hA s = s.1 ⟨x₀, hx₀⟩ := by rfl

/-- **Theorem 1.2 (`Section 1.2`, connection specialization):** for any rank-2 meromorphic
connection `C` on `ℙ¹_ℂ` and any simply connected open `U ⊆ ℂ` disjoint from `Supp(D)` containing
`x₀`, there exists a fundamental matrix `Y` of `C.omega0` on `U` with `Y(x₀) = I₂`. -/
theorem exists_fundamentalMatrixOn_simplyConnected_conn (C : Rank2MeromorphicConnection)
    {U : Set ℂ} {x₀ : ℂ} (hU : IsOpen U) (hUsc : IsSimplyConnected U) (hx₀ : x₀ ∈ U)
    (hdisj : ∀ z ∈ U, (z : OnePoint ℂ) ∉ C.divisor.support) :
    ∃ Y : ℂ → Matrix (Fin 2) (Fin 2) ℂ,
      IsFundamentalMatrixOn (evalConnMatrix C.omega0) U Y ∧ Y x₀ = 1 :=
  exists_fundamentalMatrixOn_simplyConnected hU hUsc hx₀
    (fun z hz i j ↦ evalConnMatrix_differentiableAt_of_notMem_support C (hdisj z hz) i j)

private lemma exists_matrix_exp_eq (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : IsUnit M.det) :
    ∃ B : Matrix (Fin 2) (Fin 2) ℂ, NormedSpace.exp B = M :=
  Matrix.mem_range_exp_of_isUnit ((Matrix.isUnit_iff_isUnit_det M).mpr hM)

private lemma exp_smul_add_smul (B : Matrix (Fin 2) (Fin 2) ℂ) (u v : ℂ) :
    NormedSpace.exp (u • B) * NormedSpace.exp (v • B) = NormedSpace.exp ((u + v) • B) := by
  have hcomm : Commute (u • B) (v • B) := (Commute.refl B).smul_left u |>.smul_right v
  rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul]

/-- **Fact 2 (`Section 1.2`):** around any isolated singularity `a` in a punctured disk
`B(a, r) \ {a}`, the pulled-back fundamental matrix on `{w | Re w < log r}` factors as
`Ỹ(w) = F(a + e^w) · exp(w · B)` with `F` single-valued and holomorphically invertible on
`B(a, r) \ {a}`. -/
theorem exists_puncturedDisk_monodromy_factorization {a : ℂ} {r : ℝ} (hr : 0 < r)
    {A : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hA : ∀ z ∈ Metric.ball a r \ {a}, ∀ i j, DifferentiableAt ℂ (fun u ↦ A u i j) z) :
    ∃ (B : Matrix (Fin 2) (Fin 2) ℂ) (F : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
      (Ytilde : ℂ → Matrix (Fin 2) (Fin 2) ℂ),
      IsFundamentalMatrixOn (fun w ↦ Complex.exp w • A (a + Complex.exp w))
        {w : ℂ | w.re < Real.log r} Ytilde ∧
      (∀ z ∈ Metric.ball a r \ {a}, ∀ i j, DifferentiableAt ℂ (fun u ↦ F u i j) z) ∧
      (∀ z ∈ Metric.ball a r \ {a}, IsUnit (F z).det) ∧
      (∀ w : ℂ, w.re < Real.log r →
        Ytilde w = F (a + Complex.exp w) * NormedSpace.exp (w • B)) := by
  let H : Set ℂ := {w : ℂ | w.re < Real.log r}
  have hH_open : IsOpen H := isOpen_lt Complex.continuous_re continuous_const
  have hH_conv : Convex ℝ H := fun x hx y hy c d hc hd hcd ↦ by
    change x.re < Real.log r at hx; change y.re < Real.log r at hy
    change (c • x + d • y).re < Real.log r
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have h1 : c * x.re ≤ c * Real.log r := mul_le_mul_of_nonneg_left hx.le hc
    have h2 : d * y.re ≤ d * Real.log r := mul_le_mul_of_nonneg_left hy.le hd
    rcases lt_or_eq_of_le hc with hc' | rfl
    · have h1' : c * x.re < c * Real.log r := mul_lt_mul_of_pos_left hx hc'
      have hsum : c * Real.log r + d * Real.log r = Real.log r := by
        linear_combination hcd * Real.log r
      linarith
    · have hd1 : d = 1 := by linarith
      subst hd1; simpa using hy
  let w₀ : ℂ := ((Real.log r - 1 : ℝ) : ℂ)
  have hw₀ : w₀ ∈ H := by change Real.log r - 1 < Real.log r; linarith
  have hexp_mem : ∀ w ∈ H, a + Complex.exp w ∈ Metric.ball a r \ {a} := fun w hw ↦
    ⟨by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
        exact (Real.exp_lt_exp.mpr hw).trans_eq (Real.exp_log hr), by simp [Complex.exp_ne_zero]⟩
  let A_tilde : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun w ↦ Complex.exp w • A (a + Complex.exp w)
  obtain ⟨Ytilde, hYfund, _⟩ := exists_fundamentalMatrixOn_starConvex hH_open hw₀
    (hH_conv.starConvex hw₀) (A := A_tilde) fun w hw i j ↦
      Complex.differentiable_exp.differentiableAt.mul <| (hA _ (hexp_mem w hw) i j).comp w
        ((differentiableAt_const a).add Complex.differentiable_exp.differentiableAt)
  let p : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hp_ne : p ≠ 0 := by simp [p, Real.pi_ne_zero, Complex.I_ne_zero]
  have hp_re : p.re = 0 := by simp [p]
  have hYshift : IsSolutionMatrixOn A_tilde H (fun w ↦ Ytilde (w + p)) := fun w hw i j ↦ by
    have hwp : w + p ∈ H := by change (w + p).re < Real.log r; simpa [H, hp_re] using hw
    refine ((hYfund.1 (w + p) hwp i j).comp w ((hasDerivAt_id w).add_const p)).congr_deriv ?_
    simp [A_tilde, p, Complex.exp_add, Complex.exp_two_pi_mul_I]
  let M : Matrix (Fin 2) (Fin 2) ℂ := (Ytilde w₀)⁻¹ * Ytilde (w₀ + p)
  have hM_rel := solutionMatrix_eq_mul_const_of_isPreconnected hH_open hH_conv.isPreconnected
    hYfund hYshift hw₀
  have hM_unit : IsUnit M.det := by
    have hwp₀ : w₀ + p ∈ H := by change (w₀ + p).re < Real.log r; simpa [H, hp_re] using hw₀
    rw [Matrix.det_mul, isUnit_iff_ne_zero]
    exact mul_ne_zero (fun h0 ↦ by
      have h1 := congrArg Matrix.det (Matrix.nonsing_inv_mul (Ytilde w₀) (hYfund.2 w₀ hw₀))
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1; exact zero_ne_one h1)
      (isUnit_iff_ne_zero.mp (hYfund.2 _ hwp₀))
  obtain ⟨B₀, hB₀⟩ := exists_matrix_exp_eq M hM_unit
  let B : Matrix (Fin 2) (Fin 2) ℂ := p⁻¹ • B₀
  have hexp_pB : NormedSpace.exp (p • B) = M := by
    rw [smul_smul, mul_inv_cancel₀ hp_ne, one_smul]; exact hB₀
  let G : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun w ↦ Ytilde w * NormedSpace.exp ((-w) • B)
  have hG_per : ∀ w ∈ H, G (w + p) = G w := fun w hw ↦ by
    dsimp only [G]
    rw [hM_rel w hw, show -(w + p) = -p + -w by ring, ← exp_smul_add_smul B (-p) (-w)]
    have hcancel : M * NormedSpace.exp ((-p) • B) = 1 := by
      rw [← hexp_pB, exp_smul_add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc M, hcancel, Matrix.one_mul]
  have hG_int : ∀ (n : ℤ) (w : ℂ), w ∈ H → G (w + n * p) = G w := fun n ↦ by
    induction n using Int.induction_on with
    | zero => intro w _; simp
    | succ k ih =>
      intro w hw; have hwk : w + ((k : ℤ) : ℂ) * p ∈ H := by
        change (w + ((k : ℤ) : ℂ) * p).re < Real.log r; simpa [H, hp_re] using hw
      rw [show w + ((k + 1 : ℤ) : ℂ) * p = (w + ((k : ℤ) : ℂ) * p) + p by push_cast; ring,
        hG_per _ hwk, ih w hw]
    | pred k ih =>
      intro w hw; have hwk : w + ((-((k : ℤ)) - 1 : ℤ) : ℂ) * p ∈ H := by
        change (w + ((-((k : ℤ)) - 1 : ℤ) : ℂ) * p).re < Real.log r; simpa [H, hp_re] using hw
      have heq := hG_per _ hwk
      rw [show w + ((-((k : ℤ)) - 1 : ℤ) : ℂ) * p + p = w + ((-((k : ℤ)) : ℤ) : ℂ) * p by
        push_cast; ring] at heq
      exact heq.symm.trans (ih w hw)
  let F : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun z ↦ G (Complex.log (z - a))
  have hlog_mem : ∀ z ∈ Metric.ball a r \ {a}, Complex.log (z - a) ∈ H := fun z hz ↦ by
    change (Complex.log (z - a)).re < Real.log r; rw [Complex.log_re]
    exact Real.log_lt_log (norm_pos_iff.mpr (sub_ne_zero.mpr hz.2))
      (by simpa [Metric.mem_ball, dist_eq_norm] using hz.1)
  have hFG : ∀ w ∈ H, F (a + Complex.exp w) = G w := fun w hw ↦ by
    dsimp only [F]; rw [add_sub_cancel_left]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (Complex.exp_log (Complex.exp_ne_zero w))
    rw [hn]; exact hG_int n w hw
  refine ⟨B, F, Ytilde, hYfund, ?_, ?_, fun w hw ↦ ?_⟩
  · intro z hz i j
    set w₁ := Complex.log (z - a); have hw₁ := hlog_mem z hz; have hzd := sub_ne_zero.mpr hz.2
    let φ : ℂ → ℂ := fun u ↦ w₁ + Complex.log ((u - a) / (z - a))
    have hφ_z : φ z = w₁ := by simp [φ, div_self hzd]
    have hφ_diff : DifferentiableAt ℂ φ z := (differentiableAt_const w₁).add <|
      ((differentiableAt_id.sub_const a).div_const (z - a)).clog
        (by dsimp only [id_eq]; rw [div_self hzd]; exact Complex.one_mem_slitPlane)
    have hG_diff : DifferentiableAt ℂ (fun u ↦ G u i j) (φ z) := by
      rw [hφ_z]
      have he : ∀ c, DifferentiableAt ℂ (fun u ↦ NormedSpace.exp ((-u) • B) c j) w₁ := fun c ↦
        ((exp_smul_hasDerivAt_entrywise B (-w₁) c j).comp w₁
          (hasDerivAt_id w₁).neg).differentiableAt
      rw [show (fun u ↦ G u i j) = fun u ↦ Ytilde u i 0 * NormedSpace.exp ((-u) • B) 0 j +
        Ytilde u i 1 * NormedSpace.exp ((-u) • B) 1 j from
        funext fun u ↦ by simp [G, Matrix.mul_apply, Fin.sum_univ_two]]
      exact (((hYfund.1 w₁ hw₁ i 0).differentiableAt).mul (he 0)).add
        (((hYfund.1 w₁ hw₁ i 1).differentiableAt).mul (he 1))
    have hcongr : (fun u ↦ F u i j) =ᶠ[𝓝 z] fun u ↦ G (φ u) i j := by
      have hmemH : ∀ᶠ u in 𝓝 z, φ u ∈ H :=
        hφ_diff.continuousAt.preimage_mem_nhds (by rw [hφ_z]; exact hH_open.mem_nhds hw₁)
      have hne_ev : ∀ᶠ u in 𝓝 z, u - a ≠ 0 :=
        (continuous_id.sub continuous_const).continuousAt.eventually_ne hzd
      filter_upwards [hmemH, hne_ev] with u hu hne
      have hu_eq : a + Complex.exp (φ u) = u := by
        dsimp only [φ]; rw [Complex.exp_add, Complex.exp_log hzd,
          Complex.exp_log (div_ne_zero hne hzd), mul_div_cancel₀ _ hzd, add_sub_cancel]
      have hFu : F u = G (φ u) := by
        have h1 := hFG (φ u) hu
        rwa [hu_eq] at h1
      exact congrFun (congrFun hFu i) j
    exact (hG_diff.comp z hφ_diff).congr_of_eventuallyEq hcongr
  · intro z hz; dsimp only [F, G]; rw [Matrix.det_mul]
    have hexp_u : IsUnit (NormedSpace.exp ((-Complex.log (z - a)) • B)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp _)
    exact (hYfund.2 _ (hlog_mem z hz)).mul hexp_u
  · rw [hFG w hw]; dsimp only [G]
    rw [Matrix.mul_assoc, exp_smul_add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero,
      Matrix.mul_one]

private theorem meromorphicAt_of_poly_growth {a : ℂ} {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : ∀ z ∈ Metric.ball a r \ {a}, DifferentiableAt ℂ f z)
    {C : ℝ} {N : ℕ} (hbd : ∀ z ∈ Metric.ball a r \ {a}, ‖f z‖ ≤ C * ‖z - a‖ ^ (-(N : ℤ))) :
    MeromorphicAt f a := by
  let g : ℂ → ℂ := fun z ↦ (z - a) ^ N * f z
  have hg_diff : DifferentiableOn ℂ g (Metric.ball a r \ {a}) := fun z hz ↦
    (((differentiableAt_id.sub_const a).pow N).mul (hf z hz)).differentiableWithinAt
  have hg_bd : BddAbove ((norm ∘ g) '' (Metric.ball a r \ {a})) := by
    refine ⟨max C 0, ?_⟩; rintro _ ⟨z, hz, rfl⟩
    have hza : ‖z - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz.2)
    calc ‖(z - a) ^ N * f z‖ = ‖z - a‖ ^ N * ‖f z‖ := by rw [norm_mul, norm_pow]
      _ ≤ ‖z - a‖ ^ N * (C * ‖z - a‖ ^ (-(N : ℤ))) :=
          mul_le_mul_of_nonneg_left (hbd z hz) (by positivity)
      _ = C * (‖z - a‖ ^ (N : ℤ) * ‖z - a‖ ^ (-(N : ℤ))) := by rw [zpow_natCast]; ring
      _ = C := by rw [← zpow_add₀ hza, add_neg_cancel, zpow_zero, mul_one]
      _ ≤ max C 0 := le_max_left _ _
  have han : AnalyticAt ℂ (Function.update g a (limUnder (𝓝[≠] a) g)) a :=
    (Complex.differentiableOn_update_limUnder_of_bddAbove
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)) hg_diff hg_bd).analyticAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  have hmer : MeromorphicAt (fun z ↦ ((z - a) ^ N)⁻¹ * Function.update g a (limUnder (𝓝[≠] a) g) z)
      a := (((MeromorphicAt.id a).sub (MeromorphicAt.const a a)).pow N).inv.mul han.meromorphicAt
  refine hmer.congr ?_
  filter_upwards [self_mem_nhdsWithin] with z (hza : z ≠ a)
  simp [Function.update, hza, g, inv_mul_cancel_left₀ (pow_ne_zero N (sub_ne_zero.mpr hza))]

section PrivateLogBounds
open scoped Matrix.Norms.Operator

private theorem opNorm_transpose_le_two_mul (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖Xᵀ‖ ≤ 2 * ‖X‖ := by
  have hle : ‖Xᵀ‖₊ ≤ 2 * ‖X‖₊ := by
    rw [Matrix.linfty_opNNNorm_def]
    refine Finset.sup_le fun i _ ↦ ?_
    rw [Fin.sum_univ_two, two_mul]
    exact add_le_add (Matrix.nnNorm_apply_le_linfty_opNNNorm X 0 i)
      (Matrix.nnNorm_apply_le_linfty_opNNNorm X 1 i)
  exact_mod_cast hle

private theorem continuousOn_closedBall_opNorm_bound {a : ℂ} {r : ℝ} (hr : 0 < r)
    {R : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hR : ∀ z ∈ Metric.ball a r, ∀ i j, DifferentiableAt ℂ (fun u ↦ R u i j) z) :
    ∃ MR : ℝ, 0 ≤ MR ∧ ∀ z ∈ Metric.closedBall a (r / 2), ‖R z‖ ≤ MR := by
  have hsub : Metric.closedBall a (r / 2) ⊆ Metric.ball a r :=
    Metric.closedBall_subset_ball (half_lt_self hr)
  have hR_cont : ContinuousOn R (Metric.closedBall a (r / 2)) :=
    (differentiableOn_matrix_of_entrywise fun z hz ↦ hR z (hsub hz)).continuousOn
  obtain ⟨MR₀, hMR₀⟩ := ((isCompact_closedBall a (r / 2)).image_of_continuousOn
    (continuous_norm.comp_continuousOn hR_cont)).isBounded.subset_closedBall 0
  refine ⟨max MR₀ 0, le_max_right _ _, fun z hz ↦ ?_⟩
  exact ((le_abs_self _).trans (mem_closedBall_zero_iff.mp (hMR₀ ⟨z, hz, rfl⟩))).trans
    (le_max_left _ _)

private theorem logarithmic_coeff_halfPlane_bound {a : ℂ} {r : ℝ} (hr : 0 < r)
    (A₁ : Matrix (Fin 2) (Fin 2) ℂ) {R : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hR : ∀ z ∈ Metric.ball a r, ∀ i j, DifferentiableAt ℂ (fun u ↦ R u i j) z) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ w : ℂ, w.re ≤ Real.log (r / 2) → ‖A₁ + Complex.exp w • R (a + Complex.exp w)‖ ≤ M := by
  have hr₁ : 0 < r / 2 := half_pos hr
  obtain ⟨MR, hMR0, hMR⟩ := continuousOn_closedBall_opNorm_bound hr hR
  refine ⟨‖A₁‖ + (r / 2) * MR, by positivity, fun w hw ↦ ?_⟩
  have hexp : ‖Complex.exp w‖ ≤ r / 2 := by
    rw [Complex.norm_exp]; exact (Real.exp_le_exp.mpr hw).trans_eq (Real.exp_log hr₁)
  have hmem : a + Complex.exp w ∈ Metric.closedBall a (r / 2) := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hexp
  have hsm : ‖Complex.exp w • R (a + Complex.exp w)‖ ≤ (r / 2) * MR :=
    (norm_smul _ _).le.trans (mul_le_mul hexp (hMR _ hmem) (norm_nonneg _) hr₁.le)
  exact (norm_add_le _ _).trans (add_le_add_right hsm _)

private theorem logarithmic_ode_halfPlane_bounds {a : ℂ} {r : ℝ} (hr : 0 < r)
    (A₁ : Matrix (Fin 2) (Fin 2) ℂ) {R Ytilde : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hR : ∀ z ∈ Metric.ball a r, ∀ i j, DifferentiableAt ℂ (fun u ↦ R u i j) z)
    (hYfund : IsFundamentalMatrixOn (fun w ↦ A₁ + Complex.exp w • R (a + Complex.exp w))
      {w : ℂ | w.re < Real.log r} Ytilde) :
    ∃ (M C₁ C₂ : ℝ), 0 ≤ M ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ w : ℂ, w.re ≤ Real.log (r / 2) → |w.im| ≤ Real.pi →
        ‖Ytilde w‖ ≤ C₁ * Real.exp (M * (Real.log (r / 2) - w.re)) ∧
        ‖(Ytilde w)⁻¹‖ ≤ 2 * C₂ * Real.exp (2 * M * (Real.log (r / 2) - w.re)) := by
  have hr₁ : 0 < r / 2 := half_pos hr
  have hu₀_lt : Real.log (r / 2) < Real.log r := Real.log_lt_log hr₁ (half_lt_self hr)
  let A_t : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun w ↦ A₁ + Complex.exp w • R (a + Complex.exp w)
  obtain ⟨M, hM0, hAt_bd⟩ := logarithmic_coeff_halfPlane_bound hr A₁ hR
  have hZ_diff := hasDerivAt_matInv_of_solution
    (isOpen_lt Complex.continuous_re continuous_const) hYfund
  obtain ⟨C₁, hC₁0, hY_bd⟩ := halfPlane_opNorm_growth_of_ode (M := M)
    (Y := Ytilde) (B := fun w ↦ -A_t w)
    (fun w hw ↦ hasDerivAt_matrix_of_entrywise (f' := fun u ↦ -A_t u * Ytilde u) fun i j ↦
      (hYfund.1 w (hw.trans_lt hu₀_lt) i j).congr_deriv (by
        rw [Matrix.neg_mul]; rfl))
    (fun w hw ↦ by rw [norm_neg]; exact hAt_bd w hw)
  obtain ⟨C₂, hC₂0, hZ_bd⟩ := halfPlane_opNorm_growth_of_ode (M := 2 * M)
    (Y := fun w ↦ (Ytilde w)⁻¹ᵀ) (B := fun w ↦ (A_t w)ᵀ)
    (fun w hw ↦ hasDerivAt_matrix_of_entrywise (f' := fun u ↦ (A_t u)ᵀ * (Ytilde u)⁻¹ᵀ) fun i j ↦
      (hZ_diff w (hw.trans_lt hu₀_lt) j i).congr_deriv <| by
        simp only [Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_two]; ring)
    (fun w hw ↦ (opNorm_transpose_le_two_mul _).trans
      (mul_le_mul_of_nonneg_left (hAt_bd w hw) (by norm_num)))
  refine ⟨M, C₁, C₂, hM0, hC₁0, hC₂0, fun w hwre hwim ↦ ⟨hY_bd w hwre hwim, ?_⟩⟩
  have htr : ‖(Ytilde w)⁻¹‖ ≤ 2 * ‖(Ytilde w)⁻¹ᵀ‖ := by
    simpa [Matrix.transpose_transpose] using opNorm_transpose_le_two_mul (Ytilde w)⁻¹ᵀ
  calc ‖(Ytilde w)⁻¹‖ ≤ 2 * ‖(Ytilde w)⁻¹ᵀ‖ := htr
    _ ≤ 2 * (C₂ * Real.exp (2 * M * (Real.log (r / 2) - w.re))) :=
        mul_le_mul_of_nonneg_left (hZ_bd w hwre hwim) (by norm_num)
    _ = 2 * C₂ * Real.exp (2 * M * (Real.log (r / 2) - w.re)) := by ring

private theorem logarithmic_poly_growth_bounds {a : ℂ} {r : ℝ} (hr : 0 < r)
    (A₁ B : Matrix (Fin 2) (Fin 2) ℂ) {R H Ytilde : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hR : ∀ z ∈ Metric.ball a r, ∀ i j, DifferentiableAt ℂ (fun u ↦ R u i j) z)
    (hYfund : IsFundamentalMatrixOn (fun w ↦ A₁ + Complex.exp w • R (a + Complex.exp w))
      {w : ℂ | w.re < Real.log r} Ytilde)
    (hH_unit : ∀ z ∈ Metric.ball a r \ {a}, IsUnit (H z).det)
    (hfac : ∀ w : ℂ, w.re < Real.log r →
      Ytilde w = H (a + Complex.exp w) * NormedSpace.exp (w • B)) :
    ∃ (CY CZ : ℝ) (N : ℕ), 0 ≤ CY ∧ 0 ≤ CZ ∧
      ∀ z ∈ Metric.ball a (r / 2) \ {a},
        (∀ i j, ‖H z i j‖ ≤ CY * ‖z - a‖ ^ (-(N : ℤ))) ∧
        (∀ i j, ‖(H z)⁻¹ i j‖ ≤ CZ * ‖z - a‖ ^ (-(N : ℤ))) := by
  set r₁ := r / 2; have hr₁ : 0 < r₁ := half_pos hr
  set u₀ := Real.log r₁; have hu₀_lt : u₀ < Real.log r := Real.log_lt_log hr₁ (half_lt_self hr)
  obtain ⟨M, C₁, C₂, hM0, hC₁0, hC₂0, hYZ⟩ :=
    logarithmic_ode_halfPlane_bounds hr A₁ hR hYfund
  set N := Nat.ceil (2 * M + ‖B‖); set CB := Real.exp ((|u₀| + Real.pi) * ‖B‖)
  refine ⟨C₁ * CB * r₁ ^ (N : ℤ), 2 * CB * C₂ * r₁ ^ (N : ℤ), N, by positivity, by positivity,
    fun z hz ↦ ?_⟩
  set w := Complex.log (z - a); have hza := sub_ne_zero.mpr hz.2
  have hw_re : w.re ≤ u₀ := by
    rw [Complex.log_re]; exact (Real.log_lt_log (norm_pos_iff.mpr hza)
      (by simpa [Metric.mem_ball, dist_eq_norm] using hz.1)).le
  have hw_im : |w.im| ≤ Real.pi := by
    rw [Complex.log_im, abs_le]; exact ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  have hw_lt : w.re < Real.log r := hw_re.trans_lt hu₀_lt
  have hexp_s : Real.exp ((N : ℝ) * (u₀ - w.re)) = r₁ ^ (N : ℤ) * ‖z - a‖ ^ (-(N : ℤ)) := by
    rw [show (N : ℝ) * (u₀ - w.re) = (N : ℝ) * Real.log r₁ - (N : ℝ) * Real.log ‖z - a‖ by
      rw [Complex.log_re]; ring, Real.exp_sub, Real.exp_nat_mul, Real.exp_log hr₁,
      Real.exp_nat_mul, Real.exp_log (norm_pos_iff.mpr hza), _root_.zpow_neg, zpow_natCast,
      zpow_natCast, div_eq_mul_inv]
  have hH_eq : H z = Ytilde w * NormedSpace.exp ((-w) • B) := by
    have h1 := hfac w hw_lt; rw [Complex.exp_log hza, add_sub_cancel] at h1
    rw [h1, Matrix.mul_assoc, exp_smul_add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero,
      Matrix.mul_one]
  have hHinv_eq : (H z)⁻¹ = NormedSpace.exp (w • B) * (Ytilde w)⁻¹ := by
    have h1 := hfac w hw_lt; rw [Complex.exp_log hza, add_sub_cancel] at h1
    have hmul : H z * (NormedSpace.exp (w • B) * (Ytilde w)⁻¹) = 1 := by
      rw [← Matrix.mul_assoc, ← h1, Matrix.mul_nonsing_inv _ (hYfund.2 w hw_lt)]
    calc (H z)⁻¹ = (H z)⁻¹ * (H z * (NormedSpace.exp (w • B) * (Ytilde w)⁻¹)) := by
          rw [hmul, Matrix.mul_one]
      _ = NormedSpace.exp (w • B) * (Ytilde w)⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _
            (hH_unit z ⟨Metric.ball_subset_ball (half_lt_self hr).le hz.1, hz.2⟩), Matrix.one_mul]
  have hE_neg := halfPlane_exp_smul_opNorm_bound u₀ B (-1) (by norm_num) w hw_re hw_im
  have hE_pos := halfPlane_exp_smul_opNorm_bound u₀ B 1 (by norm_num) w hw_re hw_im
  simp only [neg_one_smul, one_smul] at hE_neg hE_pos
  obtain ⟨hY_bd, hZ_norm⟩ := hYZ w hw_re hw_im
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [hH_eq]
    calc ‖(Ytilde w * NormedSpace.exp ((-w) • B)) i j‖
        ≤ ‖Ytilde w‖ * ‖NormedSpace.exp ((-w) • B)‖ := entry_norm_le_of_mul_opNorm i j
      _ ≤ (C₁ * Real.exp (M * (u₀ - w.re))) * (CB * Real.exp (‖B‖ * (u₀ - w.re))) :=
          mul_le_mul hY_bd hE_neg (norm_nonneg _) (by positivity)
      _ = C₁ * CB * Real.exp ((M + ‖B‖) * (u₀ - w.re)) := by
          rw [show (M + ‖B‖) * (u₀ - w.re) = M * (u₀ - w.re) + ‖B‖ * (u₀ - w.re) by ring,
            Real.exp_add]; ring
      _ ≤ C₁ * CB * Real.exp ((N : ℝ) * (u₀ - w.re)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
            (by linarith [Nat.le_ceil (2 * M + ‖B‖)]) (sub_nonneg.mpr hw_re))) (by positivity)
      _ = C₁ * CB * r₁ ^ (N : ℤ) * ‖z - a‖ ^ (-(N : ℤ)) := by rw [hexp_s]; ring
  · rw [hHinv_eq]
    calc ‖(NormedSpace.exp (w • B) * (Ytilde w)⁻¹) i j‖
        ≤ ‖NormedSpace.exp (w • B)‖ * ‖(Ytilde w)⁻¹‖ := entry_norm_le_of_mul_opNorm i j
      _ ≤ (CB * Real.exp (‖B‖ * (u₀ - w.re))) * (2 * C₂ * Real.exp (2 * M * (u₀ - w.re))) :=
          mul_le_mul hE_pos hZ_norm (norm_nonneg _) (by positivity)
      _ = 2 * CB * C₂ * Real.exp ((2 * M + ‖B‖) * (u₀ - w.re)) := by
          rw [show (2 * M + ‖B‖) * (u₀ - w.re) = ‖B‖ * (u₀ - w.re) + 2 * M * (u₀ - w.re) by ring,
            Real.exp_add]; ring
      _ ≤ 2 * CB * C₂ * Real.exp ((N : ℝ) * (u₀ - w.re)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
            (Nat.le_ceil _) (sub_nonneg.mpr hw_re))) (by positivity)
      _ = 2 * CB * C₂ * r₁ ^ (N : ℤ) * ‖z - a‖ ^ (-(N : ℤ)) := by rw [hexp_s]; ring

end PrivateLogBounds

/-- **Fact 1 (`Section 1.2`):** at a logarithmic singularity `A(z) = (z - a)⁻¹ A₁ + R(z)` with `R`
holomorphic on `B(a, r)`, the monodromy factorization `Ỹ(w) = H(a + e^w) exp(w · B)` has BOTH `H`
and `H⁻¹` meromorphic at `a`. -/
theorem exists_logarithmic_meromorphic_factorization {a : ℂ} {r : ℝ} (hr : 0 < r)
    (A₁ : Matrix (Fin 2) (Fin 2) ℂ) {R : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hR : ∀ z ∈ Metric.ball a r, ∀ i j, DifferentiableAt ℂ (fun u ↦ R u i j) z) :
    ∃ (B : Matrix (Fin 2) (Fin 2) ℂ) (H : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
      (Ytilde : ℂ → Matrix (Fin 2) (Fin 2) ℂ),
      IsFundamentalMatrixOn (fun w ↦ A₁ + Complex.exp w • R (a + Complex.exp w))
        {w : ℂ | w.re < Real.log r} Ytilde ∧
      (∀ z ∈ Metric.ball a r \ {a}, ∀ i j, DifferentiableAt ℂ (fun u ↦ H u i j) z) ∧
      (∀ z ∈ Metric.ball a r \ {a}, IsUnit (H z).det) ∧
      (∀ i j, MeromorphicAt (fun z ↦ H z i j) a) ∧
      (∀ i j, MeromorphicAt (fun z ↦ (H z)⁻¹ i j) a) ∧
      (∀ w : ℂ, w.re < Real.log r →
        Ytilde w = H (a + Complex.exp w) * NormedSpace.exp (w • B)) := by
  let A : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun z ↦ (z - a)⁻¹ • A₁ + R z
  obtain ⟨B, H, Ytilde, hYfund, hH_diff, hH_unit, hfac⟩ :=
    exists_puncturedDisk_monodromy_factorization hr (A := A) fun z hz i j ↦
      (((differentiableAt_id.sub_const a).inv (sub_ne_zero.mpr hz.2)).mul_const (A₁ i j)).add
        (hR z hz.1 i j)
  have hAt_eq : (fun w ↦ Complex.exp w • A (a + Complex.exp w)) =
      fun w ↦ A₁ + Complex.exp w • R (a + Complex.exp w) := by
    ext w i j; simp only [A, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, add_sub_cancel_left]
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ (Complex.exp_ne_zero w), one_mul]
  rw [hAt_eq] at hYfund
  have hr₁ : 0 < r / 2 := half_pos hr
  obtain ⟨CY, CZ, N, _, _, hbd⟩ :=
    logarithmic_poly_growth_bounds hr A₁ B hR hYfund hH_unit hfac
  refine ⟨B, H, Ytilde, hYfund, hH_diff, hH_unit, fun i j ↦
    meromorphicAt_of_poly_growth hr₁
      (fun z hz ↦ hH_diff z ⟨Metric.ball_subset_ball (half_lt_self hr).le hz.1, hz.2⟩ i j)
      (fun z hz ↦ (hbd z hz).1 i j), fun i j ↦
    meromorphicAt_of_poly_growth hr₁ (fun z hz ↦ ?_) (fun z hz ↦ (hbd z hz).2 i j), hfac⟩
  have hz' : z ∈ Metric.ball a r \ {a} := ⟨Metric.ball_subset_ball (half_lt_self hr).le hz.1, hz.2⟩
  have hdet_d : DifferentiableAt ℂ (fun u ↦ (H u).det) z := by
    rw [show (fun u ↦ (H u).det) = fun u ↦ H u 0 0 * H u 1 1 - H u 0 1 * H u 1 0 from
      funext fun u ↦ Matrix.det_fin_two _]
    exact ((hH_diff z hz' 0 0).mul (hH_diff z hz' 1 1)).sub
      ((hH_diff z hz' 0 1).mul (hH_diff z hz' 1 0))
  have hadj_d : DifferentiableAt ℂ (fun u ↦ (H u).adjugate i j) z := by
    simp_rw [Matrix.adjugate_fin_two]; fin_cases i <;> fin_cases j
    · exact hH_diff z hz' 1 1
    · exact (hH_diff z hz' 0 1).neg
    · exact (hH_diff z hz' 1 0).neg
    · exact hH_diff z hz' 0 0
  exact ((hdet_d.inv (isUnit_iff_ne_zero.mp (hH_unit z hz'))).mul hadj_d).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u ↦ by simp [Matrix.inv_def])

/-- **Stokes sectors (`Section 1.2`):** angular sectors `V^k` of opening `2π` for an order-2
irregular singularity centered at `0` in `𝔻*`. -/
def stokesSector (θ : ℝ) (k : Fin 2) : Set ℂ :=
  {x : ℂ | 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ |Complex.arg x - (θ + (k.1 : ℝ) * Real.pi)| < Real.pi}

/-- **Order-2 Stokes phenomenon (`Section 1.2`, lines 425–427):** for `dY + diag(t / x², 0) Y = 0`
(`t > 0`), `Y(x) = diag(exp(t / x), 1)` is not meromorphic at `0`, grows faster than any power on
`V⁰` (`x → 0⁺`), and decays faster than any power `|x|^N` on `V¹` (`x → 0⁻`). -/
theorem stokes_order_two_model {t : ℝ} (ht : 0 < t) :
    let A : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun x ↦ Matrix.diagonal ![(t : ℂ) / x ^ 2, 0]
    let Y : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun x ↦ Matrix.diagonal ![Complex.exp ((t : ℂ) / x), 1]
    IsFundamentalMatrixOn A {x : ℂ | x ≠ 0} Y ∧
    ¬ MeromorphicAt (fun x ↦ Y x 0 0) 0 ∧
    (∀ N : ℕ, Tendsto (fun s : ℝ ↦ ‖(s : ℂ)‖ ^ N * ‖Y (s : ℂ) 0 0‖) (𝓝[>] 0) atTop) ∧
    (∀ N : ℕ, Tendsto (fun s : ℝ ↦ ‖(-s : ℂ)‖ ^ (-(N : ℤ)) * ‖Y (-s : ℂ) 0 0‖)
      (𝓝[>] 0) (𝓝 0)) := by
  intro A Y
  have hinv : Tendsto (fun s : ℝ ↦ t / s) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop ht tendsto_inv_nhdsGT_zero
  have hgrow : ∀ N : ℕ, Tendsto (fun s : ℝ ↦ ‖(s : ℂ)‖ ^ N * ‖Y (s : ℂ) 0 0‖) (𝓝[>] 0) atTop :=
    fun N ↦
      (((Real.tendsto_exp_div_pow_atTop N).comp hinv).const_mul_atTop (pow_pos ht N)).congr' <| by
        filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        simp only [Function.comp_apply, Y, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
          Complex.norm_real, Real.norm_of_nonneg hs.le, Complex.norm_exp,
          show ((t : ℂ) / (s : ℂ)).re = t / s by rw [← Complex.ofReal_div, Complex.ofReal_re]]
        rw [div_pow]; field_simp [hs.ne', ht.ne']
  refine ⟨⟨fun z hz i j ↦ ?_, fun z _ ↦ ?_⟩, ?_, hgrow, fun N ↦ ?_⟩
  · fin_cases i <;> fin_cases j
    · have hd : HasDerivAt (fun w : ℂ ↦ (t : ℂ) / w) (-(t : ℂ) / z ^ 2) z := by
        simpa [div_eq_mul_inv] using (hasDerivAt_inv hz).const_mul (t : ℂ)
      refine ((Complex.hasDerivAt_exp ((t : ℂ) / z)).comp z hd).congr_deriv ?_
      simp [A, Y, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simpa [A, Y] using hasDerivAt_const z (0 : ℂ)
    · simpa [A, Y] using hasDerivAt_const z (0 : ℂ)
    · simpa [A, Y] using hasDerivAt_const z (1 : ℂ)
  · rw [Matrix.det_diagonal, Fin.prod_univ_two]; simp
  · rintro ⟨N, han⟩
    have ht0 : Tendsto (fun s : ℝ ↦ (s : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun s hs ↦ Complex.ofReal_ne_zero.mpr (ne_of_gt hs))
    have hcont : Tendsto (fun s : ℝ ↦ ‖(s : ℂ)‖ ^ N * ‖Y (s : ℂ) 0 0‖) (𝓝[>] 0)
        (𝓝 ‖((0 - 0 : ℂ) ^ N) • Y 0 0 0‖) :=
      ((han.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).comp ht0).norm.congr' <| by
        filter_upwards [self_mem_nhdsWithin] with s _; simp [smul_eq_mul, norm_pow]
    exact not_tendsto_nhds_of_tendsto_atTop (hgrow N) _ hcont
  · have h0 : Tendsto (fun u : ℝ ↦ u ^ N / Real.exp u) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp (Real.tendsto_exp_div_pow_atTop N)).congr fun u ↦ inv_div _ _
    have hcomp := (h0.comp hinv).const_mul (t⁻¹ ^ N); rw [mul_zero] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    simp only [Function.comp_apply, Y, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, norm_neg,
      Complex.norm_real, Real.norm_of_nonneg hs.le, Complex.norm_exp, _root_.zpow_neg, zpow_natCast,
      show ((t : ℂ) / -(s : ℂ)).re = -(t / s) by
        rw [div_neg, ← Complex.ofReal_div, Complex.neg_re, Complex.ofReal_re], Real.exp_neg]
    rw [div_pow, inv_pow]; field_simp [hs.ne', ht.ne']

end HorizontalSections

end Papers.arxiv_2511_04561
