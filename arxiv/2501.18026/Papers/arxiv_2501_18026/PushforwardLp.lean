module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sander C. Hille, Rainey Lyons, Adrian
   Muntean, "Invariance properties of the solution operator for measure-valued semilinear
   transport equations", arXiv:2501.18026v1, https://arxiv.org/abs/2501.18026. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18026.VelocityJacobian
public import PaperLib.MeasureTheory.Measure.FortetMourier
public import Mathlib.Basic.ENNReal.Holder

import PaperLib.MeasureTheory.Integral.PeriodicCube
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Flow Change of Variables, Pushforward Density, and $L^p$ Invariance

Formalizes the Jacobian change-of-variables formula on $\Omega \in \{\mathbb{R}^d, \mathbb{T}^d\}$,
the pushforward density formula of Lemma 4.2 eq. (2.5) (`pushforwardDensity`,
`pushforward_density_velocityFlow`), and the $L^p$-invariance norm bound of Proposition 4.1
(`clry:invaraiance Lp under Pt`) for all $1 \le p \le \infty$ (`eLpNorm_pushforwardDensity_le`,
`pushforward_lp_velocityFlow_memLpNonneg`), under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_18026

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ContDiff InnerProductSpace Pointwise

private theorem isAddFundamentalDomain_torusUnitCube_push (d : ℕ) :
    IsAddFundamentalDomain (MeasureTheory.zLattice d) (torusUnitCube d) volume := by
  have heq : torusUnitCube d = MeasureTheory.unitCubeIco d := by
    ext x; simp [torusUnitCube_def, MeasureTheory.mem_unitCubeIco_iff]
  rw [heq]; exact MeasureTheory.isAddFundamentalDomain_unitCubeIco d

private theorem zLattice_mem_integerLattice_push {d : ℕ} (g : MeasureTheory.zLattice d) :
    (g : EuclideanDomain d) ∈ integerLattice d := by
  obtain ⟨k, hk⟩ := MeasureTheory.mem_zLattice_iff.mp g.2
  rw [← hk]; intro i; exact ⟨k i, rfl⟩

/-- Change-of-variables measure identity on `domainLebesgue d k`:
$(\lvert\det D\Phi^v_{s,t}\rvert\,\lambda)\circ (\Phi^v_{s,t})^{-1} = \lambda$. -/
theorem map_withDensity_abs_det_domainFDerivDet_eq {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v) (s t : ℝ) :
    ((domainLebesgue d k).withDensity fun x ↦
        ENNReal.ofReal |domainFDerivDet v hv s t x|).map (velocityFlow v hv s t) =
      domainLebesgue d k := by
  let Φ := velocityLiftFlow v hv s t
  let Ψ := velocityLiftFlow v hv t s
  let ϕ := velocityFlow v hv s t
  let E_diff := {y : EuclideanDomain d | DifferentiableAt ℝ Φ y}
  have hae : ∀ᵐ y ∂(volume : Measure (EuclideanDomain d)), y ∈ E_diff :=
    (lipschitzWith_velocityLiftFlow_any hv s t).ae_differentiableAt
  have hnull_img : (volume : Measure (EuclideanDomain d)) (Φ '' E_diffᶜ) = 0 :=
    (lipschitzWith_velocityLiftFlow_any hv s t).lipschitzOnWith.addHaar_image_eq_zero
      volume volume le_rfl (ae_iff.mp hae)
  have hinj : InjOn Φ Set.univ := fun a _ b _ hab ↦ by
    have h1 := congrArg Ψ hab
    simpa [Φ, Ψ, velocityLiftFlow_trans, velocityLiftFlow_self] using h1
  cases k with
  | euclidean =>
    have hE_eq : (volume : Measure (EuclideanDomain d)).restrict E_diff = volume :=
      Measure.restrict_eq_self_of_ae_mem hae
    have himg_ae : (Φ '' E_diff : Set (EuclideanDomain d)) =ᵐ[volume] Set.univ := by
      rw [eventuallyEqSet_iff]
      have hsub : (Φ '' E_diff)ᶜ ⊆ Φ '' E_diffᶜ := fun z hz ↦
        ⟨Ψ z, fun hd ↦ hz ⟨Ψ z, hd, by simp [Φ, Ψ, velocityLiftFlow_trans,
          velocityLiftFlow_self]⟩, by simp [Φ, Ψ, velocityLiftFlow_trans, velocityLiftFlow_self]⟩
      exact Filter.eventually_of_mem (compl_mem_ae_iff.mpr (measure_mono_null hsub hnull_img))
        fun z hz ↦ ⟨fun _ ↦ trivial, fun _ ↦ by by_contra hnot; exact hz hnot⟩
    have hE_nm : NullMeasurableSet E_diff volume := by
      simpa only [Set.compl_ofPred, not_not, Set.ofPred_mem_eq] using
        (NullMeasurableSet.of_null (ae_iff.mp hae)).compl
    have hjac := MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar
      (volume : Measure (EuclideanDomain d)) (s := E_diff) (f := Φ) (f' := fderiv ℝ Φ)
      hE_nm (fun y hy ↦ hy.hasFDerivAt.hasFDerivWithinAt) (hinj.mono (Set.subset_univ _))
    rw [hE_eq, Measure.restrict_congr_set himg_ae, Measure.restrict_univ] at hjac
    have hdet : (fun x : DomainType d .euclidean ↦
          ENNReal.ofReal |domainFDerivDet v hv s t x|) =
        fun x : DomainType d .euclidean ↦ ENNReal.ofReal |(fderiv ℝ Φ x).det| := by
      ext x; rw [domainFDerivDet_euclidean]
    rw [hdet]
    ext A _
    change (Measure.map Φ ((volume : Measure (EuclideanDomain d)).withDensity fun x ↦
        ENNReal.ofReal |(fderiv ℝ Φ x).det|)) A = (volume : Measure (EuclideanDomain d)) A
    rw [hjac]
  | torus =>
    ext A hA
    have hm_mk : Measurable (domainMk d .torus) := measurable_domainMk d .torus
    have hm_ϕ : Measurable ϕ := (lipschitzWith_velocityFlow_any hv s t).continuous.measurable
    have hm_det : Measurable fun y : DomainType d .torus ↦
        ENNReal.ofReal |domainFDerivDet v hv s t y| :=
      ENNReal.continuous_ofReal.measurable.comp
        (continuous_abs.measurable.comp (measurable_domainFDerivDet hv s t))
    rw [Measure.map_apply hm_ϕ hA, withDensity_apply _ (hm_ϕ hA), domainLebesgue_torus]
    change ∫⁻ y in ϕ ⁻¹' A, ENNReal.ofReal |domainFDerivDet v hv s t y|
        ∂(Measure.map (domainMk d .torus) (volume.restrict (torusUnitCube d))) =
      (Measure.map (domainMk d .torus) (volume.restrict (torusUnitCube d))) A
    rw [setLIntegral_map (hm_ϕ hA) hm_det hm_mk]
    let A0 : Set (EuclideanDomain d) := domainMk d .torus ⁻¹' A
    have hA0_m : MeasurableSet A0 := hA.preimage hm_mk
    have hset_pre : domainMk d .torus ⁻¹' (ϕ ⁻¹' A) = Φ ⁻¹' A0 := by
      ext x
      simp only [Set.mem_preimage, A0, ϕ, Φ]
      rw [← domainMk_velocityLiftFlow hv s t]
    have hQ_ae : torusUnitCube d ∩ E_diff =ᵐ[volume] torusUnitCube d :=
      eventuallyEqSet_iff.2 (hae.mono fun x hx ↦ by simp [hx])
    have hE_nm : NullMeasurableSet E_diff volume := by
      simpa only [Set.compl_ofPred, not_not, Set.ofPred_mem_eq] using
        (NullMeasurableSet.of_null (ae_iff.mp hae)).compl
    have hjac := MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar
      (volume : Measure (EuclideanDomain d)) (s := torusUnitCube d ∩ E_diff) (f := Φ)
      (f' := fderiv ℝ Φ) ((measurableSet_torusUnitCube d).nullMeasurableSet.inter hE_nm)
      (fun y hy ↦ hy.2.hasFDerivAt.hasFDerivWithinAt) (hinj.mono (Set.subset_univ _))
    have heval := congrArg (fun μ : Measure (EuclideanDomain d) ↦ μ A0) hjac
    rw [Measure.map_apply (lipschitzWith_velocityLiftFlow_any hv s t).continuous.measurable hA0_m,
      withDensity_apply _ ((lipschitzWith_velocityLiftFlow_any hv s t).continuous.measurable hA0_m),
      Measure.restrict_congr_set hQ_ae,
      Measure.restrict_restrict (hA0_m.preimage
        (lipschitzWith_velocityLiftFlow_any hv s t).continuous.measurable),
      Measure.restrict_apply hA0_m] at heval
    have hfd_dom :
        IsAddFundamentalDomain (MeasureTheory.zLattice d) (Φ '' torusUnitCube d) volume := by
      let eqv : EuclideanDomain d ≃ EuclideanDomain d :=
        ⟨Φ, Ψ, fun y ↦ by simp [Φ, Ψ, velocityLiftFlow_trans, velocityLiftFlow_self],
          fun y ↦ by simp [Φ, Ψ, velocityLiftFlow_trans, velocityLiftFlow_self]⟩
      have hqmp : QuasiMeasurePreserving (⇑eqv.symm) volume volume :=
        ⟨(lipschitzWith_velocityLiftFlow_any hv t s).continuous.measurable.aemeasurable,
          Measure.AbsolutelyContinuous.mk fun S hS hvol ↦ by
            change (Measure.map Ψ volume) S = 0
            rw [Measure.map_apply
              (lipschitzWith_velocityLiftFlow_any hv t s).continuous.measurable hS]
            have hsub : Ψ ⁻¹' S ⊆ Φ '' S := fun y hy ↦ ⟨Ψ y, hy, by
              simp [Φ, Ψ, velocityLiftFlow_trans, velocityLiftFlow_self]⟩
            exact measure_mono_null hsub
              ((lipschitzWith_velocityLiftFlow_any hv s t).lipschitzOnWith.addHaar_image_eq_zero
                volume volume le_rfl hvol)⟩
      exact (isAddFundamentalDomain_torusUnitCube_push d).image_of_equiv eqv hqmp (Equiv.refl _)
        fun g y ↦ by
          change Φ ((g : EuclideanDomain d) + y) = (g : EuclideanDomain d) + Φ y
          rw [add_comm ((g : EuclideanDomain d)) y, add_comm ((g : EuclideanDomain d)) (Φ y)]
          exact velocityLiftFlow_add_of_mem_integerLattice hv s t y
            (zLattice_mem_integerLattice_push g)
    have hinv_A0 : ∀ g : MeasureTheory.zLattice d, (fun x ↦ g +ᵥ x) ⁻¹' A0 = A0 := fun g ↦ by
      ext x; simp only [Set.mem_preimage, A0]
      have hmk : domainMk d .torus (g +ᵥ x) = domainMk d .torus x := by
        change FlatTorus.mk ((g : EuclideanDomain d) + x) = FlatTorus.mk x
        rw [FlatTorus.mk_eq_mk_iff, add_comm]
        simpa [add_sub_cancel_right] using zLattice_mem_integerLattice_push g
      rw [hmk]
    have himg_eq :
        (volume : Measure (EuclideanDomain d)) (A0 ∩ Φ '' (torusUnitCube d ∩ E_diff)) =
        volume (A0 ∩ Φ '' torusUnitCube d) := by
      apply measure_congr
      rw [eventuallyEqSet_iff]
      have hsub : Φ '' torusUnitCube d \ Φ '' (torusUnitCube d ∩ E_diff) ⊆ Φ '' E_diffᶜ := by
        rintro z ⟨⟨y, hy, rfl⟩, hnot⟩; exact ⟨y, fun hyd ↦ hnot ⟨y, ⟨hy, hyd⟩, rfl⟩, rfl⟩
      refine Filter.eventually_of_mem (compl_mem_ae_iff.mpr (measure_mono_null hsub hnull_img))
        fun z hz ↦ ⟨fun h ↦ ⟨h.1, Set.image_mono inter_subset_left h.2⟩, fun h ↦ ⟨h.1, ?_⟩⟩
      by_contra hnot; exact hz ⟨h.2, hnot⟩
    have hm_flow := (lipschitzWith_velocityLiftFlow_any hv s t).continuous.measurable
    have hL_eq : ∫⁻ x in domainMk d .torus ⁻¹' (ϕ ⁻¹' A),
          ENNReal.ofReal |domainFDerivDet v hv s t (domainMk d .torus x)|
            ∂volume.restrict (torusUnitCube d) =
        ∫⁻ x in Φ ⁻¹' A0 ∩ torusUnitCube d, ENNReal.ofReal |(fderiv ℝ Φ x).det| ∂volume := by
      rw [hset_pre, Measure.restrict_restrict (hA0_m.preimage hm_flow)]
      refine lintegral_congr fun x ↦ ?_
      rw [domainFDerivDet_domainMk]
    rw [hL_eq, heval, himg_eq,
      hfd_dom.measure_set_eq (isAddFundamentalDomain_torusUnitCube_push d) hA0_m hinv_A0,
      Measure.map_apply hm_mk hA, Measure.restrict_apply hA0_m, Set.inter_comm]

/-- Quasi-measure-preserving property of `velocityFlow v hv s t` on `domainLebesgue d k`. -/
theorem quasiMeasurePreserving_velocityFlow {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v) (s t : ℝ) :
    QuasiMeasurePreserving (velocityFlow v hv s t) (domainLebesgue d k) (domainLebesgue d k) := by
  refine ⟨(lipschitzWith_velocityFlow_any hv s t).continuous.measurable.aemeasurable,
    Measure.AbsolutelyContinuous.mk fun A hA hA0 ↦ ?_⟩
  have hcov := congrArg (fun μ : Measure (DomainType d k) ↦ μ (velocityFlow v hv s t ⁻¹' A))
    (map_withDensity_abs_det_domainFDerivDet_eq hv t s)
  have hm_ψ : Measurable (velocityFlow v hv t s) :=
    (lipschitzWith_velocityFlow_any hv t s).continuous.measurable
  have hm_ϕ : Measurable (velocityFlow v hv s t) :=
    (lipschitzWith_velocityFlow_any hv s t).continuous.measurable
  rw [Measure.map_apply hm_ψ (hm_ϕ hA),
    withDensity_apply _ (hm_ψ (hm_ϕ hA)),
    show velocityFlow v hv t s ⁻¹' (velocityFlow v hv s t ⁻¹' A) = A by
      ext y; simp [velocityFlow_trans, velocityFlow_self]] at hcov
  rw [Measure.map_apply hm_ϕ hA, ← hcov]
  exact setLIntegral_measure_zero A _ hA0

/-- Change-of-variables `lintegral` identity for `velocityFlow`:
$\int_\Omega g(\Phi^v_{t,s}(x))\,|\det D\Phi^v_{t,s}(x)|\,dx = \int_\Omega g(y)\,dy$. -/
theorem lintegral_comp_velocityFlow_mul_abs_det {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (s t : ℝ) {g : DomainType d k → ℝ≥0∞} (hg : AEMeasurable g (domainLebesgue d k)) :
    ∫⁻ x, g (velocityFlow v hv t s x) * ENNReal.ofReal |domainFDerivDet v hv t s x|
      ∂domainLebesgue d k = ∫⁻ y, g y ∂domainLebesgue d k := by
  have hm_det : Measurable fun x ↦ ENNReal.ofReal |domainFDerivDet v hv t s x| :=
    ENNReal.continuous_ofReal.measurable.comp
      (continuous_abs.measurable.comp (measurable_domainFDerivDet hv t s))
  have hm_ψ : Measurable (velocityFlow v hv t s) :=
    (lipschitzWith_velocityFlow_any hv t s).continuous.measurable
  have hg' : AEMeasurable g
      (((domainLebesgue d k).withDensity fun x ↦
        ENNReal.ofReal |domainFDerivDet v hv t s x|).map (velocityFlow v hv t s)) := by
    rwa [map_withDensity_abs_det_domainFDerivDet_eq hv t s]
  calc ∫⁻ x, g (velocityFlow v hv t s x) * ENNReal.ofReal |domainFDerivDet v hv t s x|
        ∂domainLebesgue d k
      = ∫⁻ x, ENNReal.ofReal |domainFDerivDet v hv t s x| * g (velocityFlow v hv t s x)
          ∂domainLebesgue d k := lintegral_congr fun x ↦ mul_comm _ _
    _ = ∫⁻ x, g (velocityFlow v hv t s x)
          ∂((domainLebesgue d k).withDensity fun x ↦
            ENNReal.ofReal |domainFDerivDet v hv t s x|) :=
        (lintegral_withDensity_eq_lintegral_mul₀ hm_det.aemeasurable
          (hg.comp_quasiMeasurePreserving (quasiMeasurePreserving_velocityFlow hv t s))).symm
    _ = ∫⁻ y, g y ∂(((domainLebesgue d k).withDensity fun x ↦
          ENNReal.ofReal |domainFDerivDet v hv t s x|).map (velocityFlow v hv t s)) :=
        (lintegral_map' hg' hm_ψ.aemeasurable).symm
    _ = ∫⁻ y, g y ∂domainLebesgue d k := by
        rw [map_withDensity_abs_det_domainFDerivDet_eq hv t s]

/-- The pushforward density $u_t(x) = u_0((\Phi^v_{s,t})^{-1}(x))\,
|\det D\Phi^v_{s,t}((\Phi^v_{s,t})^{-1}(x))|^{-1}$ from Lemma 4.2, eq. (2.5). -/
@[expose] def pushforwardDensity {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
    (s t : ℝ) (u₀ : DomainType d k → ℝ) (x : DomainType d k) : ℝ :=
  u₀ (velocityFlow v hv t s x) * |domainFDerivDet v hv s t (velocityFlow v hv t s x)|⁻¹

/-- Definitional equality for `pushforwardDensity`. -/
theorem pushforwardDensity_def {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
    (s t : ℝ) (u₀ : DomainType d k → ℝ) :
    pushforwardDensity v hv s t u₀ = fun x ↦
      u₀ (velocityFlow v hv t s x) * |domainFDerivDet v hv s t (velocityFlow v hv t s x)|⁻¹ := rfl

@[simp, grind =]
theorem pushforwardDensity_apply {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
    (s t : ℝ) (u₀ : DomainType d k → ℝ) (x : DomainType d k) :
    pushforwardDensity v hv s t u₀ x =
      u₀ (velocityFlow v hv t s x) * |domainFDerivDet v hv s t (velocityFlow v hv t s x)|⁻¹ := rfl

/-- `AEStronglyMeasurable` invariance under `pushforwardDensity`. -/
theorem aestronglyMeasurable_pushforwardDensity {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (s t : ℝ) {u₀ : DomainType d k → ℝ}
    (hu₀ : AEStronglyMeasurable u₀ (domainLebesgue d k)) :
    AEStronglyMeasurable (pushforwardDensity v hv s t u₀) (domainLebesgue d k) := by
  have hu : AEStronglyMeasurable (fun x ↦ u₀ (velocityFlow v hv t s x)) (domainLebesgue d k) :=
    hu₀.comp_quasiMeasurePreserving (quasiMeasurePreserving_velocityFlow hv t s)
  have hd : Measurable fun x ↦ |domainFDerivDet v hv s t (velocityFlow v hv t s x)|⁻¹ :=
    ((continuous_abs.measurable.comp (measurable_domainFDerivDet hv s t)).comp
      (lipschitzWith_velocityFlow_any hv t s).continuous.measurable).inv
  exact hu.mul hd.aestronglyMeasurable

/-- Nonnegativity a.e. invariance under `pushforwardDensity`. -/
theorem pushforwardDensity_ae_nonneg {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (s t : ℝ) {u₀ : DomainType d k → ℝ} (hu₀ : 0 ≤ᵐ[domainLebesgue d k] u₀) :
    0 ≤ᵐ[domainLebesgue d k] pushforwardDensity v hv s t u₀ :=
  ((quasiMeasurePreserving_velocityFlow hv t s).ae hu₀).mono fun _ hx ↦
    mul_nonneg hx (inv_nonneg.mpr (abs_nonneg _))

private theorem ae_abs_det_inv_eq_abs_det {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (s t : ℝ) :
    ∀ᵐ x ∂domainLebesgue d k,
      |domainFDerivDet v hv s t (velocityFlow v hv t s x)|⁻¹ =
        |domainFDerivDet v hv t s x| := by
  filter_upwards [domainFDerivDet_comp_ae hv t s] with x hx
  have h1 : |domainFDerivDet v hv s t (velocityFlow v hv t s x)| *
      |domainFDerivDet v hv t s x| = 1 := by rw [← abs_mul, hx, abs_one]
  exact inv_eq_of_mul_eq_one_right h1

/-- Measure pushforward identity for a nonnegative `u₀`:
$\Phi^v_{s,t}{}_\#(u_0\,\lambda) = u_t\,\lambda$. -/
theorem map_withDensity_velocityFlow_eq {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (s t : ℝ) {u₀ : DomainType d k → ℝ}
    (hu₀ : AEStronglyMeasurable u₀ (domainLebesgue d k))
    (hu₀_nonneg : 0 ≤ᵐ[domainLebesgue d k] u₀) :
    ((domainLebesgue d k).withDensity fun y ↦ ENNReal.ofReal (u₀ y)).map (velocityFlow v hv s t) =
      (domainLebesgue d k).withDensity
        fun x ↦ ENNReal.ofReal (pushforwardDensity v hv s t u₀ x) := by
  ext A hA
  have hm_ϕ : Measurable (velocityFlow v hv s t) :=
    (lipschitzWith_velocityFlow_any hv s t).continuous.measurable
  rw [Measure.map_apply hm_ϕ hA, withDensity_apply' _ (velocityFlow v hv s t ⁻¹' A),
    withDensity_apply' _ A]
  have hae_det : ∀ᵐ x ∂domainLebesgue d k,
      ENNReal.ofReal (pushforwardDensity v hv s t u₀ x) =
        ENNReal.ofReal (u₀ (velocityFlow v hv t s x)) *
          ENNReal.ofReal |domainFDerivDet v hv t s x| := by
    filter_upwards [ae_abs_det_inv_eq_abs_det hv s t,
      (quasiMeasurePreserving_velocityFlow hv t s).ae hu₀_nonneg] with x hdet hx0
    rw [pushforwardDensity_apply, hdet, ENNReal.ofReal_mul hx0]
  have hcongr : ∫⁻ x in A, ENNReal.ofReal (pushforwardDensity v hv s t u₀ x) ∂domainLebesgue d k =
      ∫⁻ x in A, ENNReal.ofReal (u₀ (velocityFlow v hv t s x)) *
        ENNReal.ofReal |domainFDerivDet v hv t s x| ∂domainLebesgue d k :=
    lintegral_congr_ae (ae_restrict_of_ae hae_det)
  rw [hcongr, ← lintegral_indicator hA, ← lintegral_indicator (hm_ϕ hA)]
  have hind : (fun x ↦ A.indicator (fun x ↦ ENNReal.ofReal (u₀ (velocityFlow v hv t s x)) *
      ENNReal.ofReal |domainFDerivDet v hv t s x|) x) =
      fun x ↦ (velocityFlow v hv s t ⁻¹' A).indicator (fun y ↦ ENNReal.ofReal (u₀ y))
        (velocityFlow v hv t s x) * ENNReal.ofReal |domainFDerivDet v hv t s x| := by
    ext x; by_cases hx : x ∈ A
    · have hx' : velocityFlow v hv t s x ∈ velocityFlow v hv s t ⁻¹' A := by
        simpa [velocityFlow_trans, velocityFlow_self] using hx
      simp [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
    · have hx' : velocityFlow v hv t s x ∉ velocityFlow v hv s t ⁻¹' A := by
        simpa [velocityFlow_trans, velocityFlow_self] using hx
      simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
  rw [hind]
  exact (lintegral_comp_velocityFlow_mul_abs_det hv s t
    (g := (velocityFlow v hv s t ⁻¹' A).indicator (fun y ↦ ENNReal.ofReal (u₀ y)))
    ((ENNReal.continuous_ofReal.measurable.comp_aemeasurable hu₀.aemeasurable).indicator
      (hm_ϕ hA))).symm

/-- `Integrable` preservation under `pushforwardDensity`, with exact $L^1$ norm equality for
nonnegative densities and in general. -/
theorem integrable_pushforwardDensity {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (s t : ℝ) {u₀ : DomainType d k → ℝ} (hu₀ : Integrable u₀ (domainLebesgue d k)) :
    Integrable (pushforwardDensity v hv s t u₀) (domainLebesgue d k) := by
  refine ⟨aestronglyMeasurable_pushforwardDensity hv s t hu₀.1, ?_⟩
  have hnorm_ae : (fun x ↦ ‖pushforwardDensity v hv s t u₀ x‖ₑ) =ᵐ[domainLebesgue d k]
      fun x ↦ ‖u₀ (velocityFlow v hv t s x)‖ₑ *
        ENNReal.ofReal |domainFDerivDet v hv t s x| := by
    filter_upwards [ae_abs_det_inv_eq_abs_det hv s t] with x hx
    rw [pushforwardDensity_apply, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      abs_mul, abs_inv, abs_abs, hx, ENNReal.ofReal_mul (abs_nonneg _)]
  change ∫⁻ x, ‖pushforwardDensity v hv s t u₀ x‖ₑ ∂domainLebesgue d k < ⊤
  rw [lintegral_congr_ae hnorm_ae, lintegral_comp_velocityFlow_mul_abs_det hv s t
    hu₀.1.aemeasurable.eNorm]
  exact hu₀.2

/-- **Lemma 4.2, eq. (2.5) (set-integral form)**: for every $u_0 \in L^1(\Omega,\lambda)$ and
measurable $A \subseteq \Omega$,
$\int_A u_t\,d\lambda = \int_{(\Phi^v_{s,t})^{-1}(A)} u_0\,d\lambda$. -/
theorem setIntegral_pushforwardDensity {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (s t : ℝ) {u₀ : DomainType d k → ℝ} (hu₀ : Integrable u₀ (domainLebesgue d k))
    {A : Set (DomainType d k)} (hA : MeasurableSet A) :
    ∫ x in A, pushforwardDensity v hv s t u₀ x ∂domainLebesgue d k =
      ∫ y in velocityFlow v hv s t ⁻¹' A, u₀ y ∂domainLebesgue d k := by
  let uPos : DomainType d k → ℝ := fun y ↦ max (u₀ y) 0
  let uNeg : DomainType d k → ℝ := fun y ↦ max (-u₀ y) 0
  have huPos_int : Integrable uPos (domainLebesgue d k) := hu₀.pos_part
  have huNeg_int : Integrable uNeg (domainLebesgue d k) := hu₀.neg_part
  have hnonneg_set : ∀ (w : DomainType d k → ℝ), Integrable w (domainLebesgue d k) →
      (0 ≤ᵐ[domainLebesgue d k] w) →
      ∫ x in A, pushforwardDensity v hv s t w x ∂domainLebesgue d k =
        ∫ y in velocityFlow v hv s t ⁻¹' A, w y ∂domainLebesgue d k := fun w hw hw0 ↦ by
    have hm_ϕ : Measurable (velocityFlow v hv s t) :=
      (lipschitzWith_velocityFlow_any hv s t).continuous.measurable
    have hmap := congrArg (fun μ : Measure (DomainType d k) ↦ μ A)
      (map_withDensity_velocityFlow_eq hv s t hw.1 hw0)
    rw [Measure.map_apply hm_ϕ hA, withDensity_apply' _ (velocityFlow v hv s t ⁻¹' A),
      withDensity_apply' _ A] at hmap
    have hw_push : Integrable (pushforwardDensity v hv s t w) (domainLebesgue d k) :=
      integrable_pushforwardDensity hv s t hw
    have hw_push0 := pushforwardDensity_ae_nonneg hv s t hw0
    have hl := ofReal_integral_eq_lintegral_ofReal (hw_push.integrableOn (s := A))
      (ae_restrict_of_ae (s := A) hw_push0)
    have hr := ofReal_integral_eq_lintegral_ofReal
      (hw.integrableOn (s := velocityFlow v hv s t ⁻¹' A))
      (ae_restrict_of_ae (s := velocityFlow v hv s t ⁻¹' A) hw0)
    have hfin : ENNReal.ofReal (∫ x in A, pushforwardDensity v hv s t w x ∂domainLebesgue d k) =
        ENNReal.ofReal (∫ y in velocityFlow v hv s t ⁻¹' A, w y ∂domainLebesgue d k) := by
      rw [hl, hr, hmap]
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae (ae_restrict_of_ae hw_push0))
      (integral_nonneg_of_ae (ae_restrict_of_ae hw0))).mp hfin
  have hsplit : pushforwardDensity v hv s t u₀ =
      pushforwardDensity v hv s t uPos - pushforwardDensity v hv s t uNeg := by
    ext x; simp only [Pi.sub_apply, uPos, uNeg, pushforwardDensity_apply, ← sub_mul,
      max_zero_sub_max_neg_zero_eq_self]
  rw [hsplit, Pi.sub_def, integral_sub
    (integrable_pushforwardDensity hv s t huPos_int).integrableOn
    (integrable_pushforwardDensity hv s t huNeg_int).integrableOn,
    hnonneg_set uPos huPos_int (Eventually.of_forall fun _ ↦ le_max_right _ _),
    hnonneg_set uNeg huNeg_int (Eventually.of_forall fun _ ↦ le_max_right _ _),
    ← integral_sub huPos_int.integrableOn huNeg_int.integrableOn]
  congr 1; ext y; simp only [uPos, uNeg, max_zero_sub_max_neg_zero_eq_self]

/-- **Lemma 4.2, eq. (2.5)**: pushforward of an absolutely continuous signed measure
$u_0\,\lambda \in \mathcal{M}(\Omega)$ under $P^v_{s,t} = (\Phi^v_{s,t})_\#$ is $u_t\,\lambda$,
where $u_t = \mathrm{pushforwardDensity}\ v\ hv\ s\ t\ u_0$. -/
theorem pushforward_density_velocityFlow {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (s t : ℝ) {u₀ : DomainType d k → ℝ} (hu₀ : Integrable u₀ (domainLebesgue d k)) :
    (FortetMourierMeasure.ofSignedMeasure ((domainLebesgue d k).withDensityᵥ u₀)).map
        (lipschitzWith_velocityFlow_any hv s t).continuous.measurable =
      FortetMourierMeasure.ofSignedMeasure
        ((domainLebesgue d k).withDensityᵥ (pushforwardDensity v hv s t u₀)) := by
  refine FortetMourierMeasure.ext_of_forall_measurableSet fun A hA ↦ ?_
  rw [FortetMourierMeasure.map_apply _ _ hA, FortetMourierMeasure.ofSignedMeasure_apply,
    FortetMourierMeasure.ofSignedMeasure_apply,
    withDensityᵥ_apply hu₀ ((lipschitzWith_velocityFlow_any hv s t).continuous.measurable hA),
    withDensityᵥ_apply (integrable_pushforwardDensity hv s t hu₀) hA]
  exact (setIntegral_pushforwardDensity hv s t hu₀ hA).symm

/-- Nonnegative `densityFiniteMeasure` pushforward version of Lemma 4.2, eq. (2.5). -/
theorem pushforward_densityFiniteMeasure_velocityFlow {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (s t : ℝ) {u₀ : DomainType d k → ℝ} (hu₀ : Integrable u₀ (domainLebesgue d k))
    (hu₀_nonneg : 0 ≤ᵐ[domainLebesgue d k] u₀) :
    (FortetMourierMeasure.ofFiniteMeasure
        (densityFiniteMeasure (domainLebesgue d k) u₀ hu₀ hu₀_nonneg)).map
        (lipschitzWith_velocityFlow_any hv s t).continuous.measurable =
      FortetMourierMeasure.ofFiniteMeasure
        (densityFiniteMeasure (domainLebesgue d k) (pushforwardDensity v hv s t u₀)
          (integrable_pushforwardDensity hv s t hu₀)
          (pushforwardDensity_ae_nonneg hv s t hu₀_nonneg)) := by
  refine FortetMourierMeasure.ext_of_forall_measurableSet fun A hA ↦ ?_
  have hm_ϕ : Measurable (velocityFlow v hv s t) :=
    (lipschitzWith_velocityFlow_any hv s t).continuous.measurable
  rw [FortetMourierMeasure.map_apply _ _ hA, FortetMourierMeasure.ofFiniteMeasure_apply _ (hm_ϕ hA),
    FortetMourierMeasure.ofFiniteMeasure_apply _ hA, densityFiniteMeasure_toMeasure,
    densityFiniteMeasure_toMeasure]
  have hmap := congrArg (fun μ : Measure (DomainType d k) ↦ μ.real A)
    (map_withDensity_velocityFlow_eq hv s t hu₀.1 hu₀_nonneg)
  rwa [Measure.real, Measure.map_apply hm_ϕ hA, ← Measure.real] at hmap

/-- **Proposition 4.1 (`clry:invaraiance Lp under Pt`)**, `eLpNorm` bound for all
$1 \le p \le \infty$ with conjugate $q$ ($\frac{1}{p} + \frac{1}{q} = 1$). -/
theorem eLpNorm_pushforwardDensity_le {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {s t : ℝ} (hst : s ≤ t) {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q]
    {u₀ : DomainType d k → ℝ} (hu₀ : AEStronglyMeasurable u₀ (domainLebesgue d k)) :
    eLpNorm (pushforwardDensity v hv s t u₀) p (domainLebesgue d k) ≤
      ENNReal.ofReal (Real.exp ((q⁻¹).toReal * ∫ τ in s..t, velocityDivNegNorm v τ.toNNReal)) *
        eLpNorm u₀ p (domainLebesgue d k) := by
  let I : ℝ := ∫ τ in s..t, velocityDivNegNorm v τ.toNNReal
  have hinv_le : ∀ᵐ x ∂domainLebesgue d k,
      |domainFDerivDet v hv s t (velocityFlow v hv t s x)|⁻¹ ≤ Real.exp I :=
    ((quasiMeasurePreserving_velocityFlow hv t s).ae (ae_domainFDerivDet_bounds hv hst)).mono
      fun x hx ↦ by
        have hpos : 0 < domainFDerivDet v hv s t (velocityFlow v hv t s x) :=
          (Real.exp_pos _).trans_le hx.1
        rw [abs_of_pos hpos, inv_le_iff_one_le_mul₀ hpos]
        calc (1 : ℝ) = Real.exp I * Real.exp (-I) := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          _ ≤ Real.exp I * domainFDerivDet v hv s t (velocityFlow v hv t s x) :=
              mul_le_mul_of_nonneg_left hx.1 (Real.exp_pos I).le
  by_cases hp_top : p = ⊤
  · subst hp_top
    have hq1 : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ⊤ q).mp rfl
    rw [hq1, inv_one, ENNReal.toReal_one, one_mul,
      eLpNorm_exponent_top (aestronglyMeasurable_pushforwardDensity hv s t hu₀),
      eLpNorm_exponent_top hu₀]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [hinv_le, (quasiMeasurePreserving_velocityFlow hv t s).ae
      (eNorm_ae_le_eLpNormEssSup u₀ (domainLebesgue d k))] with x hdet hx_u
    rw [pushforwardDensity_apply, Real.eNorm_eq_ofReal_abs, abs_mul, abs_inv, abs_abs,
      ENNReal.ofReal_mul (abs_nonneg _), mul_comm (ENNReal.ofReal |u₀ _|),
      ← Real.eNorm_eq_ofReal_abs (u₀ _)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hdet) hx_u
  · have hp0 : p ≠ 0 := ENNReal.HolderConjugate.ne_zero p q
    have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
    have hpr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    have hpr_ge1 : 1 ≤ p.toReal := by
      simpa using ENNReal.toReal_mono hp_top hp1
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
        (aestronglyMeasurable_pushforwardDensity hv s t hu₀),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hu₀]
    have hpow_le : ∫⁻ x, ‖pushforwardDensity v hv s t u₀ x‖ₑ ^ p.toReal ∂domainLebesgue d k ≤
        ENNReal.ofReal (Real.exp ((p.toReal - 1) * I)) *
          ∫⁻ y, ‖u₀ y‖ₑ ^ p.toReal ∂domainLebesgue d k := by
      have hae_int : (fun x ↦ ‖pushforwardDensity v hv s t u₀ x‖ₑ ^ p.toReal) ≤ᵐ[domainLebesgue d k]
          fun x ↦ ENNReal.ofReal (Real.exp ((p.toReal - 1) * I)) *
            (‖u₀ (velocityFlow v hv t s x)‖ₑ ^ p.toReal *
              ENNReal.ofReal |domainFDerivDet v hv t s x|) := by
        filter_upwards [hinv_le, ae_abs_det_inv_eq_abs_det hv s t] with x hdet hx_det
        have hrpow : (ENNReal.ofReal |domainFDerivDet v hv s t (velocityFlow v hv t s x)|⁻¹) ^
              p.toReal =
            (ENNReal.ofReal |domainFDerivDet v hv s t (velocityFlow v hv t s x)|⁻¹) ^
              (p.toReal - 1) * ENNReal.ofReal |domainFDerivDet v hv t s x| := by
          rw [ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (abs_nonneg _)) hpr_pos.le,
            ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (abs_nonneg _))
              (sub_nonneg.mpr hpr_ge1),
            ← hx_det, ← ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr (abs_nonneg _)) _)]
          congr 1
          by_cases h0 : |domainFDerivDet v hv s t (velocityFlow v hv t s x)|⁻¹ = 0
          · simp [h0, hpr_pos.ne']
          · have hpos : 0 < |domainFDerivDet v hv s t (velocityFlow v hv t s x)|⁻¹ :=
              lt_of_le_of_ne (inv_nonneg.mpr (abs_nonneg _)) (Ne.symm h0)
            conv_lhs => rhs; rw [show p.toReal = (p.toReal - 1) + 1 by ring]
            rw [Real.rpow_add hpos, Real.rpow_one]
        calc ‖pushforwardDensity v hv s t u₀ x‖ₑ ^ p.toReal
            = (‖u₀ (velocityFlow v hv t s x)‖ₑ *
                ENNReal.ofReal |domainFDerivDet v hv s t (velocityFlow v hv t s x)|⁻¹) ^
                  p.toReal := by
                rw [pushforwardDensity_apply, Real.eNorm_eq_ofReal_abs, abs_mul, abs_inv, abs_abs,
                  ENNReal.ofReal_mul (abs_nonneg _), Real.eNorm_eq_ofReal_abs]
          _ = ‖u₀ (velocityFlow v hv t s x)‖ₑ ^ p.toReal *
                (ENNReal.ofReal |domainFDerivDet v hv s t (velocityFlow v hv t s x)|⁻¹) ^
                  p.toReal :=
                ENNReal.mul_rpow_of_nonneg _ _ hpr_pos.le
          _ = (ENNReal.ofReal |domainFDerivDet v hv s t (velocityFlow v hv t s x)|⁻¹) ^
                  (p.toReal - 1) *
                (‖u₀ (velocityFlow v hv t s x)‖ₑ ^ p.toReal *
                  ENNReal.ofReal |domainFDerivDet v hv t s x|) := by
                rw [hrpow]; ring
          _ ≤ ENNReal.ofReal (Real.exp ((p.toReal - 1) * I)) *
                (‖u₀ (velocityFlow v hv t s x)‖ₑ ^ p.toReal *
                  ENNReal.ofReal |domainFDerivDet v hv t s x|) := by
                refine mul_le_mul' ?_ le_rfl
                rw [ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (abs_nonneg _))
                  (sub_nonneg.mpr hpr_ge1)]
                refine ENNReal.ofReal_le_ofReal ?_
                calc (|domainFDerivDet v hv s t (velocityFlow v hv t s x)|⁻¹) ^ (p.toReal - 1)
                    ≤ (Real.exp I) ^ (p.toReal - 1) :=
                      Real.rpow_le_rpow (inv_nonneg.mpr (abs_nonneg _)) hdet
                        (sub_nonneg.mpr hpr_ge1)
                  _ = Real.exp ((p.toReal - 1) * I) := by rw [← Real.exp_mul, mul_comm]
      calc ∫⁻ x, ‖pushforwardDensity v hv s t u₀ x‖ₑ ^ p.toReal ∂domainLebesgue d k
          ≤ ∫⁻ x, ENNReal.ofReal (Real.exp ((p.toReal - 1) * I)) *
              (‖u₀ (velocityFlow v hv t s x)‖ₑ ^ p.toReal *
                ENNReal.ofReal |domainFDerivDet v hv t s x|) ∂domainLebesgue d k :=
            lintegral_mono_ae hae_int
        _ = ENNReal.ofReal (Real.exp ((p.toReal - 1) * I)) *
              ∫⁻ x, ‖u₀ (velocityFlow v hv t s x)‖ₑ ^ p.toReal *
                ENNReal.ofReal |domainFDerivDet v hv t s x| ∂domainLebesgue d k :=
            lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top)
        _ = ENNReal.ofReal (Real.exp ((p.toReal - 1) * I)) *
              ∫⁻ y, ‖u₀ y‖ₑ ^ p.toReal ∂domainLebesgue d k := by
            rw [lintegral_comp_velocityFlow_mul_abs_det hv s t (hu₀.aemeasurable.eNorm.pow_const _)]
    calc (∫⁻ x, ‖pushforwardDensity v hv s t u₀ x‖ₑ ^ p.toReal ∂domainLebesgue d k) ^
          (1 / p.toReal)
        ≤ (ENNReal.ofReal (Real.exp ((p.toReal - 1) * I)) *
            ∫⁻ y, ‖u₀ y‖ₑ ^ p.toReal ∂domainLebesgue d k) ^ (1 / p.toReal) :=
          ENNReal.rpow_le_rpow hpow_le (by positivity)
      _ = (ENNReal.ofReal (Real.exp ((p.toReal - 1) * I))) ^ (1 / p.toReal) *
            (∫⁻ y, ‖u₀ y‖ₑ ^ p.toReal ∂domainLebesgue d k) ^ (1 / p.toReal) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ = ENNReal.ofReal (Real.exp ((q⁻¹).toReal * I)) *
            (∫⁻ y, ‖u₀ y‖ₑ ^ p.toReal ∂domainLebesgue d k) ^ (1 / p.toReal) := by
          congr 1
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by positivity),
            ← Real.exp_mul]
          congr 2
          have hsub := ENNReal.HolderConjugate.sub_one_mul_inv p q hp_top
          have hq_eq : (q⁻¹).toReal = (p.toReal - 1) * (1 / p.toReal) := by
            have := congrArg ENNReal.toReal hsub
            rw [ENNReal.toReal_mul, ENNReal.toReal_sub_of_le hp1 hp_top, ENNReal.toReal_one,
              ENNReal.toReal_inv] at this
            simpa [one_div] using this.symm
          rw [hq_eq]; ring

/-- Real-valued $L^p$ norm bound corresponding to Proposition 4.1 (`clry:invaraiance Lp under Pt`).
-/
theorem eLpNorm_toReal_pushforwardDensity_le {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {s t : ℝ} (hst : s ≤ t) {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q]
    {u₀ : DomainType d k → ℝ} (hu₀ : MemLp u₀ p (domainLebesgue d k)) :
    (eLpNorm (pushforwardDensity v hv s t u₀) p (domainLebesgue d k)).toReal ≤
      (eLpNorm u₀ p (domainLebesgue d k)).toReal *
        Real.exp ((q⁻¹).toReal * ∫ τ in s..t, velocityDivNegNorm v τ.toNNReal) := by
  have hle := eLpNorm_pushforwardDensity_le hv hst (p := p) (q := q) hu₀.aestronglyMeasurable
  have hfin : ENNReal.ofReal (Real.exp ((q⁻¹).toReal *
      ∫ τ in s..t, velocityDivNegNorm v τ.toNNReal)) * eLpNorm u₀ p (domainLebesgue d k) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu₀.eLpNorm_lt_top.ne
  exact (ENNReal.toReal_mono hfin hle).trans_eq (by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm])

/-- $L^p$ membership invariance under `pushforwardDensity` for all $1 \le p \le \infty$. -/
theorem memLp_pushforwardDensity_of_memLp {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {s t : ℝ} (hst : s ≤ t) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u₀ : DomainType d k → ℝ} (hu₀ : MemLp u₀ p (domainLebesgue d k)) :
    MemLp (pushforwardDensity v hv s t u₀) p (domainLebesgue d k) := by
  let q := ENNReal.conjExponent p
  have _inst : ENNReal.HolderConjugate p q := ENNReal.HolderConjugate.conjExponent hp
  exact memLp_iff.mpr ((eLpNorm_pushforwardDensity_le hv hst (p := p) (q := q)
    hu₀.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu₀.eLpNorm_lt_top))

/-- **Proposition 4.1 (`clry:invaraiance Lp under Pt`)**: $P^v_{s,t}$ leaves $L^1_+ \cap L^p_+$
invariant for all $1 \le p \le \infty$ and preserves the $L^p$ norm bound (22). -/
theorem pushforward_lp_velocityFlow_memLpNonneg {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {s t : ℝ} (hst : s ≤ t) {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q]
    {u₀ : DomainType d k → ℝ} (hu₀ : MemLpNonneg (domainLebesgue d k) p u₀) :
    MemLpNonneg (domainLebesgue d k) p (pushforwardDensity v hv s t u₀) ∧
      (eLpNorm (pushforwardDensity v hv s t u₀) p (domainLebesgue d k)).toReal ≤
        (eLpNorm u₀ p (domainLebesgue d k)).toReal *
          Real.exp ((q⁻¹).toReal * ∫ τ in s..t, velocityDivNegNorm v τ.toNNReal) := by
  refine ⟨⟨integrable_pushforwardDensity hv s t hu₀.integrable,
    memLp_pushforwardDensity_of_memLp hv hst (ENNReal.HolderConjugate.one_le p q) hu₀.memLp,
    pushforwardDensity_ae_nonneg hv s t hu₀.ae_nonneg⟩,
    eLpNorm_toReal_pushforwardDensity_le hv hst (p := p) (q := q) hu₀.memLp⟩

end Papers.arxiv_2501_18026

end
