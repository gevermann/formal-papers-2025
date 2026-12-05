module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Henneking, Sreeram Venkat, Omar
   Ghattas, "Goal-Oriented Real-Time Bayesian Inference for Linear Autonomous Dynamical Systems
   With Application to Digital Twins for Tsunami Early Warning", arXiv:2501.14911,
   https://arxiv.org/abs/2501.14911, DOI: https://doi.org/10.1016/j.jcp.2026.114682. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14911.AcousticGravityPDE
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Integrated Energy Conservation, Absorbing Dissipation, and Green Duality on 3D Boxes

Box-integrated conservation laws and forward-adjoint Green duality for the coupled acoustic-gravity
wave system from `arXiv:2501.14911` (`3_model.tex`, `5_numerical.tex`), including the 3D box
divergence theorem for `TauCeti.PDE.pointwiseDiv`, box acoustic and surface energy balance,
nonincreasing and vanishing total energy under unforced homogeneous initial data, and the bilinear
box Lagrange pairing identity.

## Main declarations

* `Papers.arxiv_2501_14911.boxFaceFlux`, `Papers.arxiv_2501_14911.boxBoundaryFlux`,
  `Papers.arxiv_2501_14911.boxBoundaryFlux_eq_sum`,
  `Papers.arxiv_2501_14911.integral_pointwiseDiv_box`:
  six-face boundary flux and 3D box divergence theorem.
* `Papers.arxiv_2501_14911.boxAcousticEnergy`,
  `Papers.arxiv_2501_14911.hasDerivAt_boxAcousticEnergy`,
  `Papers.arxiv_2501_14911.testBoxLo`, `Papers.arxiv_2501_14911.testBoxHi`,
  `Papers.arxiv_2501_14911.testSurfaceEnergy`, `Papers.arxiv_2501_14911.boxTotalEnergy`,
  `Papers.arxiv_2501_14911.testAbsorbingDissipation`,
  `Papers.arxiv_2501_14911.testAbsorbingDissipation_nonneg`,
  `Papers.arxiv_2501_14911.hasDerivAt_boxTotalEnergy_of_unforced`,
  `Papers.arxiv_2501_14911.boxTotalEnergy_le_of_unforced`,
  `Papers.arxiv_2501_14911.boxTotalEnergy_eq_zero_of_unforced`: integrated box energy balance,
  absorbing
  lateral boundary dissipation, and vanishing of unforced solutions.
* `Papers.arxiv_2501_14911.hasDerivAt_boxLagrangePairing`: spatial Green duality identity for
  forward and
  adjoint solutions on 3D boxes.

## Source correspondence

* `JCP-tsunami-paper.tex` (Section 3): energy balance and Green duality for `\eq{fwd-pde}`
  and `\eq{adj-pde}`.
* `JCP-tsunami-paper.tex` (Section 5): 3D test configuration box
  $[0, 128] \times [0, 128] \times [0, 4]$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2501_14911

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped InnerProductSpace

section EnergyBalance

private lemma hasDerivAt_norm_sq_of_differentiableAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : ℝ → E} {t : ℝ} (hu : DifferentiableAt ℝ u t) :
    HasDerivAt (fun s ↦ ‖u s‖ ^ 2) (2 * ⟪u t, deriv u t⟫_ℝ) t := by
  have hsq : (fun s ↦ ‖u s‖ ^ 2) = fun s ↦ ⟪u s, u s⟫_ℝ :=
    funext fun s ↦ (real_inner_self_eq_norm_sq _).symm
  rw [hsq]
  convert (hu.hasDerivAt.inner ℝ hu.hasDerivAt) using 1
  rw [real_inner_comm (deriv u t)]
  ring

private lemma hasDerivAt_sq_of_differentiableAt {p : ℝ → ℝ} {t : ℝ} (hp : DifferentiableAt ℝ p t) :
    HasDerivAt (fun s ↦ (p s) ^ 2) (2 * (p t * deriv p t)) t := by
  convert hp.hasDerivAt.pow 2 using 1
  ring

/-- Outward coordinate flux on one 2D face of a 3D box `[a, b]`, evaluated at `x i = c`. -/
def boxFaceFlux (W : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (a b : Fin 3 → ℝ) (i : Fin 3) (c : ℝ) : ℝ :=
  ∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
    W (WithLp.toLp 2 (i.insertNth (α := fun _ ↦ ℝ) c y)) i

/-- Definitional formula for `boxFaceFlux`. -/
theorem boxFaceFlux_def (W : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (a b : Fin 3 → ℝ) (i : Fin 3) (c : ℝ) :
    boxFaceFlux W a b i c =
      ∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        W (WithLp.toLp 2 (i.insertNth (α := fun _ ↦ ℝ) c y)) i := rfl

/-- Total outward boundary flux of a 3D vector field across all six faces of the box `[a, b]`. -/
def boxBoundaryFlux (W : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (a b : Fin 3 → ℝ) : ℝ :=
  (boxFaceFlux W a b 0 (b 0) - boxFaceFlux W a b 0 (a 0)) +
  (boxFaceFlux W a b 1 (b 1) - boxFaceFlux W a b 1 (a 1)) +
  (boxFaceFlux W a b 2 (b 2) - boxFaceFlux W a b 2 (a 2))

/-- Summation form of the six-face box boundary flux over `i : Fin 3`. -/
theorem boxBoundaryFlux_eq_sum (W : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (a b : Fin 3 → ℝ) :
    boxBoundaryFlux W a b =
      ∑ i : Fin 3, (boxFaceFlux W a b i (b i) - boxFaceFlux W a b i (a i)) := by
  simp only [boxBoundaryFlux, Fin.sum_univ_three]

/-- **3D Box Divergence Theorem.** For any continuous vector field `W` on `[a, b]` (`a < b`
coordinatewise) that is Fréchet differentiable on `interior [a, b]` with integrable pointwise
divergence, the bulk integral of `TauCeti.PDE.pointwiseDiv W` equals the six-face outward boundary
flux `boxBoundaryFlux W a b`. -/
theorem integral_pointwiseDiv_box {a b : Fin 3 → ℝ} (hab : ∀ i, a i < b i)
    {W : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hWc : ContinuousOn W (Set.Icc (WithLp.toLp 2 a) (WithLp.toLp 2 b)))
    (hWd : ∀ x ∈ interior (Set.Icc (WithLp.toLp 2 a) (WithLp.toLp 2 b)), DifferentiableAt ℝ W x)
    (hWi : IntegrableOn (TauCeti.PDE.pointwiseDiv W)
      (Set.Icc (WithLp.toLp 2 a) (WithLp.toLp 2 b))) :
    ∫ x in Set.Icc (WithLp.toLp 2 a) (WithLp.toLp 2 b), TauCeti.PDE.pointwiseDiv W x =
      boxBoundaryFlux W a b := by
  let eL : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) := EuclideanSpace.equiv (Fin 3) ℝ
  let aE : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 a
  let bE : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 b
  have hle : aE ≤ bE := fun i ↦ (hab i).le
  have he_ord : ∀ x y : EuclideanSpace ℝ (Fin 3), eL x ≤ eL y ↔ x ≤ y := fun _ _ ↦ Iff.rfl
  have he_vol : MeasurePreserving eL volume volume := PiLp.volume_preserving_ofLp (Fin 3)
  let f : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ := fun i x ↦ W x i
  let f' : Fin 3 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    fun i x ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ W x)
  have hc : ∀ i, ContinuousOn (f i) (Set.Icc aE bE) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hWc
  have hd : ∀ x ∈ interior (Set.Icc aE bE) \ (∅ : Set (EuclideanSpace ℝ (Fin 3))),
      ∀ i, HasFDerivAt (f i) (f' i x) x := fun x hx i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x (hWd x hx.1).hasFDerivAt
  have hDF : ∀ x, TauCeti.PDE.pointwiseDiv W x =
      ∑ i : Fin 3, f' i x (eL.symm (Pi.single i 1)) := by
    intro x
    rw [TauCeti.PDE.pointwiseDiv_apply,
      LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hbasis : eL.symm (Pi.single i 1) = EuclideanSpace.basisFun (Fin 3) ℝ i := by
      ext j
      simp [eL, EuclideanSpace.basisFun_apply]
    rw [hbasis]
    change ⟪EuclideanSpace.basisFun (Fin 3) ℝ i,
        fderiv ℝ W x (EuclideanSpace.basisFun (Fin 3) ℝ i)⟫_ℝ =
      (fderiv ℝ W x (EuclideanSpace.basisFun (Fin 3) ℝ i)) i
    simpa using ((EuclideanSpace.basisFun (Fin 3) ℝ).repr_apply_apply
      (fderiv ℝ W x (EuclideanSpace.basisFun (Fin 3) ℝ i)) i).symm
  have hdiv := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable_of_equiv
    eL he_ord he_vol f f' ∅ countable_empty aE bE hle hc hd
    (TauCeti.PDE.pointwiseDiv W) hDF hWi
  rw [hdiv, boxBoundaryFlux_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rfl

private lemma isCompact_Icc_euclidean {n : ℕ} (a b : Fin n → ℝ) :
    IsCompact (Set.Icc (WithLp.toLp 2 a) (WithLp.toLp 2 b)) := by
  let eL : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  have hpre : eL.toHomeomorph ⁻¹' Set.Icc a b = Set.Icc (WithLp.toLp 2 a) (WithLp.toLp 2 b) := rfl
  rw [← hpre]
  exact eL.toHomeomorph.isCompact_preimage.mpr isCompact_Icc

private lemma interior_box_ae_eq {n : ℕ} (a b : Fin (n + 1) → ℝ) :
    interior (Set.Icc (WithLp.toLp 2 a) (WithLp.toLp 2 b)) =ᵐ[volume]
      Set.Icc (WithLp.toLp 2 a) (WithLp.toLp 2 b) := by
  let eL : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
    EuclideanSpace.equiv (Fin (n + 1)) ℝ
  have he_vol : MeasurePreserving eL volume volume := PiLp.volume_preserving_ofLp (Fin (n + 1))
  have hint_pre : eL ⁻¹' (Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)) =
      interior (Set.Icc (WithLp.toLp 2 a) (WithLp.toLp 2 b)) := by
    have h1 : Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)) = interior (Set.Icc a b) := by
      rw [← pi_univ_Icc, interior_pi_set finite_univ]
      simp [interior_Icc]
    rw [h1]
    exact eL.toHomeomorph.preimage_interior (Set.Icc a b)
  have hae_pi : Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)) =ᵐ[volume] Set.Icc a b := by
    rw [volume_pi]
    exact Measure.univ_pi_Ioo_ae_eq_Icc
  rw [← hint_pre]
  exact he_vol.quasiMeasurePreserving.ae hae_pi

private lemma pi_Ioo_ae_eq_Icc {n : ℕ} (a b : Fin n → ℝ) :
    Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)) =ᵐ[volume] Set.Icc a b := by
  rw [volume_pi]
  exact Measure.univ_pi_Ioo_ae_eq_Icc

private lemma ae_restrict_of_ae_eq_set {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {S K : Set E} (hKm : MeasurableSet K) (hS_ae : S =ᵐ[μ] K) :
    ∀ᵐ x ∂(μ.restrict K), x ∈ S := by
  filter_upwards [ae_restrict_mem hKm, ae_restrict_of_ae hS_ae] with x hx hEq
  exact hEq.mpr hx

private lemma continuousOn_setIntegral_of_continuousOn
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {K : Set E} (hK : IsCompact K) (hKm : MeasurableSet K) {T : ℝ} {F : ℝ → E → ℝ}
    (hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc 0 T ×ˢ K)) :
    ContinuousOn (fun s ↦ ∫ x in K, F s x ∂μ) (Set.Icc 0 T) := by
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod hK).exists_bound_of_continuousOn
    hF_cont
  intro s hs
  refine continuousWithinAt_of_dominated (bound := fun _ ↦ B) ?_ ?_
    (integrableOn_const hK.measure_lt_top.ne) ?_
  · exact eventually_of_mem self_mem_nhdsWithin fun r hr ↦
      (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x hx ↦ ⟨hr, hx⟩)).aestronglyMeasurable hKm
  · filter_upwards [eventually_of_mem self_mem_nhdsWithin fun r hr ↦ hr] with r hr
    filter_upwards [ae_restrict_mem hKm] with x hx
    exact hB (r, x) ⟨hr, hx⟩
  · filter_upwards [ae_restrict_mem hKm] with x hx
    exact (hF_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun r hr ↦ ⟨hr, hx⟩)).continuousWithinAt hs

private lemma hasDerivAt_setIntegral_of_continuousOn
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {K : Set E} (hK : IsCompact K) (hKm : MeasurableSet K)
    {S : Set E} (hS_ae : S =ᵐ[μ] K)
    {I : Set ℝ} (hI : IsOpen I) {t : ℝ} (ht : t ∈ I)
    {F F' : ℝ → E → ℝ}
    (hF_cont : ContinuousOn (Function.uncurry F) (I ×ˢ K))
    (hF'_cont : ContinuousOn (Function.uncurry F') (I ×ˢ K))
    (hdiff : ∀ s ∈ I, ∀ x ∈ S, HasDerivAt (fun τ ↦ F τ x) (F' s x) s) :
    IntegrableOn (F' t) K μ ∧
      HasDerivAt (fun s ↦ ∫ x in K, F s x ∂μ) (∫ x in K, F' t x ∂μ) t := by
  obtain ⟨r, hr, hrI⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds ht)
  let δ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hcb_sub : closedBall t δ ⊆ I :=
    (closedBall_subset_ball (half_lt_self hr)).trans hrI
  have hb_sub : ball t δ ⊆ I := ball_subset_closedBall.trans hcb_sub
  obtain ⟨B, hB⟩ := ((isCompact_closedBall t δ).prod hK).exists_bound_of_continuousOn
    (hF'_cont.mono (prod_mono hcb_sub Subset.rfl))
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) (μ.restrict K) :=
    eventually_of_mem (hI.mem_nhds ht) fun s hs ↦
      (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x hx ↦ ⟨hs, hx⟩)).aestronglyMeasurable hKm
  have hF_int : Integrable (F t) (μ.restrict K) :=
    (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx ↦ ⟨ht, hx⟩)).integrableOn_compact hK
  have hF'_meas : AEStronglyMeasurable (F' t) (μ.restrict K) :=
    (hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx ↦ ⟨ht, hx⟩)).aestronglyMeasurable hKm
  have h_bound : ∀ᵐ x ∂(μ.restrict K), ∀ s ∈ ball t δ, ‖F' s x‖ ≤ B := by
    filter_upwards [ae_restrict_mem hKm] with x hx s hs
    exact hB (s, x) ⟨ball_subset_closedBall hs, hx⟩
  have h_diff_ae : ∀ᵐ x ∂(μ.restrict K), ∀ s ∈ ball t δ, HasDerivAt (fun τ ↦ F τ x) (F' s x) s := by
    filter_upwards [ae_restrict_of_ae_eq_set hKm hS_ae] with x hx s hs
    exact hdiff s (hb_sub hs) x hx
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds t hδ)
    hF_meas hF_int hF'_meas h_bound (integrableOn_const hK.measure_lt_top.ne) h_diff_ae

private lemma hasDerivAt_boxIntegral_div {T : ℝ} {a b : Fin 3 → ℝ} (hab : ∀ i, a i < b i)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) {F F' : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {W : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF_cont : ContinuousOn (Function.uncurry F)
      (Set.Ioo 0 T ×ˢ Set.Icc (WithLp.toLp 2 a) (WithLp.toLp 2 b)))
    (hF'_cont : ContinuousOn (Function.uncurry F')
      (Set.Ioo 0 T ×ˢ Set.Icc (WithLp.toLp 2 a) (WithLp.toLp 2 b)))
    (hdiff : ∀ s ∈ Set.Ioo 0 T, ∀ x ∈ interior (Set.Icc (WithLp.toLp 2 a) (WithLp.toLp 2 b)),
      HasDerivAt (fun τ ↦ F τ x) (F' s x) s)
    (hdiv_pt : ∀ x ∈ interior (Set.Icc (WithLp.toLp 2 a) (WithLp.toLp 2 b)),
      HasDerivAt (fun τ ↦ F τ x) (-TauCeti.PDE.pointwiseDiv W x) t)
    (hW_cont : ContinuousOn W (Set.Icc (WithLp.toLp 2 a) (WithLp.toLp 2 b)))
    (hW_diff : ∀ x ∈ interior (Set.Icc (WithLp.toLp 2 a) (WithLp.toLp 2 b)),
      DifferentiableAt ℝ W x) :
    HasDerivAt (fun s ↦ ∫ x in Set.Icc (WithLp.toLp 2 a) (WithLp.toLp 2 b), F s x)
      (-boxBoundaryFlux W a b) t := by
  let K : Set (EuclideanSpace ℝ (Fin 3)) := Set.Icc (WithLp.toLp 2 a) (WithLp.toLp 2 b)
  obtain ⟨hF't_int, hderiv⟩ := hasDerivAt_setIntegral_of_continuousOn
    (isCompact_Icc_euclidean a b) isClosed_Icc.measurableSet (interior_box_ae_eq a b)
    isOpen_Ioo ht hF_cont hF'_cont hdiff
  have heq_ae : F' t =ᵐ[volume.restrict K] fun x ↦ -TauCeti.PDE.pointwiseDiv W x := by
    filter_upwards [ae_restrict_of_ae_eq_set isClosed_Icc.measurableSet (interior_box_ae_eq a b)]
      with x hx
    exact (hdiff t ht x hx).unique (hdiv_pt x hx)
  have hdiv_int : IntegrableOn (TauCeti.PDE.pointwiseDiv W) K := by
    have hneg : IntegrableOn (fun y ↦ -TauCeti.PDE.pointwiseDiv W y) K := hF't_int.congr heq_ae
    exact hneg.neg.congr_fun (fun _ _ ↦ neg_neg _) isClosed_Icc.measurableSet
  have hflux_eq : ∫ x in K, F' t x = -boxBoundaryFlux W a b := by
    calc ∫ x in K, F' t x = ∫ x in K, -TauCeti.PDE.pointwiseDiv W x := integral_congr_ae heq_ae
      _ = -∫ x in K, TauCeti.PDE.pointwiseDiv W x := integral_neg _
      _ = -boxBoundaryFlux W a b := by
          rw [integral_pointwiseDiv_box hab hW_cont hW_diff hdiv_int]
  rw [hflux_eq] at hderiv
  exact hderiv

/-- Total acoustic energy in the 3D box `[a, b]`. -/
def boxAcousticEnergy (P : AcousticGravityParams)
    (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (a b : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  ∫ x in Set.Icc (WithLp.toLp 2 a) (WithLp.toLp 2 b), acousticEnergyDensity P u p t x

/-- Integrated box energy balance: on any box `[a, b]` whose interior lies inside $\Omega$, the
time derivative of the box acoustic energy equals minus the outward flux of $p u$ across the
six box faces. -/
theorem hasDerivAt_boxAcousticEnergy {P : AcousticGravityParams} {Ω : OceanDomain 3} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p η m : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsol : IsClassicalFwdAcousticGravity P Ω T u p η m)
    {a b : Fin 3 → ℝ} (hab : ∀ i, a i < b i)
    (hsub : interior (Set.Icc (WithLp.toLp 2 a) (WithLp.toLp 2 b)) ⊆ Ω.bulk)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T)
    (hu_cont : ContinuousOn (Function.uncurry u)
      (Set.Ioo 0 T ×ˢ Set.Icc (WithLp.toLp 2 a) (WithLp.toLp 2 b)))
    (hp_cont : ContinuousOn (Function.uncurry p)
      (Set.Ioo 0 T ×ˢ Set.Icc (WithLp.toLp 2 a) (WithLp.toLp 2 b)))
    (hut_cont : ContinuousOn (Function.uncurry (timeDeriv u))
      (Set.Ioo 0 T ×ˢ Set.Icc (WithLp.toLp 2 a) (WithLp.toLp 2 b)))
    (hpt_cont : ContinuousOn (Function.uncurry (timeDeriv p))
      (Set.Ioo 0 T ×ˢ Set.Icc (WithLp.toLp 2 a) (WithLp.toLp 2 b))) :
    HasDerivAt (boxAcousticEnergy P u p a b)
      (-boxBoundaryFlux (fun y ↦ p t y • u t y) a b) t := by
  let F' : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun s x ↦ P.ρ * ⟪u s x, timeDeriv u s x⟫_ℝ + P.bulkMod⁻¹ * (p s x * timeDeriv p s x)
  have hF_cont : ContinuousOn (Function.uncurry (acousticEnergyDensity P u p))
      (Set.Ioo 0 T ×ˢ Set.Icc (WithLp.toLp 2 a) (WithLp.toLp 2 b)) :=
    continuousOn_const.mul ((continuousOn_const.mul (hu_cont.norm.pow 2)).add
      (continuousOn_const.mul (hp_cont.pow 2)))
  have hF'_cont : ContinuousOn (Function.uncurry F')
      (Set.Ioo 0 T ×ˢ Set.Icc (WithLp.toLp 2 a) (WithLp.toLp 2 b)) :=
    (continuousOn_const.mul (hu_cont.inner hut_cont)).add
      (continuousOn_const.mul (hp_cont.mul hpt_cont))
  have hdiff : ∀ s ∈ Set.Ioo 0 T,
      ∀ x ∈ interior (Set.Icc (WithLp.toLp 2 a) (WithLp.toLp 2 b)),
        HasDerivAt (fun τ ↦ acousticEnergyDensity P u p τ x) (F' s x) s := by
    intro s hs x hx
    have h1 := ((hasDerivAt_norm_sq_of_differentiableAt
      (hsol.u_diff_time s hs x (hsub hx))).const_mul P.ρ).add
      ((hasDerivAt_sq_of_differentiableAt
        (hsol.p_diff_time s hs x (hsub hx))).const_mul P.bulkMod⁻¹)
    refine (h1.const_mul (1 / 2 : ℝ)).congr_deriv ?_
    dsimp only [F', timeDeriv_apply]
    ring
  have hW_cont : ContinuousOn (fun y ↦ p t y • u t y)
      (Set.Icc (WithLp.toLp 2 a) (WithLp.toLp 2 b)) :=
    (hp_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hx ↦ ⟨ht, hx⟩).smul
      (hu_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hx ↦ ⟨ht, hx⟩)
  exact hasDerivAt_boxIntegral_div hab ht hF_cont hF'_cont hdiff
    (fun x hx ↦ hasDerivAt_acousticEnergyDensity hsol ht (hsub hx)) hW_cont
    (fun x hx ↦ (hsol.p_diff_space t ht x (hsub hx)).smul
      (hsol.u_diff_space t ht x (hsub hx)))

/-- Lower corner `(0, 0, 0)` of the 3D test cuboid. -/
def testBoxLo : Fin 3 → ℝ := ![0, 0, 0]

/-- Upper corner `(128, 128, 4)` of the 3D test cuboid. -/
def testBoxHi : Fin 3 → ℝ := ![128, 128, 4]

/-- Surface gravity-wave energy integrated over the top face $z = 4$ of the 3D test cuboid. -/
def testSurfaceEnergy (P : AcousticGravityParams) (η : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (t : ℝ) : ℝ :=
  ∫ y in Set.Icc (testBoxLo ∘ (2 : Fin 3).succAbove) (testBoxHi ∘ (2 : Fin 3).succAbove),
    surfaceEnergyDensity P η t (WithLp.toLp 2 ((2 : Fin 3).insertNth (α := fun _ ↦ ℝ) 4 y))

/-- Total acoustic-gravity energy on the 3D test domain: sum of bulk acoustic energy and
sea-surface gravity-wave potential energy. -/
def boxTotalEnergy (P : AcousticGravityParams)
    (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p η : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ) : ℝ :=
  boxAcousticEnergy P u p testBoxLo testBoxHi t + testSurfaceEnergy P η t

/-- Absorbing-boundary energy dissipation rate
$Z^{-1} \int_{\partial\Omega_{\mathrm a}} p^2 \, dS \ge 0$ summed over the four lateral faces of
the 3D test cuboid. -/
def testAbsorbingDissipation (P : AcousticGravityParams)
    (p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ) : ℝ :=
  P.impedance⁻¹ * (
    (∫ y in Set.Icc (testBoxLo ∘ (0 : Fin 3).succAbove) (testBoxHi ∘ (0 : Fin 3).succAbove),
      (p t (WithLp.toLp 2 ((0 : Fin 3).insertNth (α := fun _ ↦ ℝ) 128 y))) ^ 2) +
    (∫ y in Set.Icc (testBoxLo ∘ (0 : Fin 3).succAbove) (testBoxHi ∘ (0 : Fin 3).succAbove),
      (p t (WithLp.toLp 2 ((0 : Fin 3).insertNth (α := fun _ ↦ ℝ) 0 y))) ^ 2) +
    (∫ y in Set.Icc (testBoxLo ∘ (1 : Fin 3).succAbove) (testBoxHi ∘ (1 : Fin 3).succAbove),
      (p t (WithLp.toLp 2 ((1 : Fin 3).insertNth (α := fun _ ↦ ℝ) 128 y))) ^ 2) +
    (∫ y in Set.Icc (testBoxLo ∘ (1 : Fin 3).succAbove) (testBoxHi ∘ (1 : Fin 3).succAbove),
      (p t (WithLp.toLp 2 ((1 : Fin 3).insertNth (α := fun _ ↦ ℝ) 0 y))) ^ 2))

/-- Nonnegativity of the absorbing-boundary energy dissipation rate. -/
theorem testAbsorbingDissipation_nonneg (P : AcousticGravityParams)
    (p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ) :
    0 ≤ testAbsorbingDissipation P p t := by
  have hsq : ∀ f : (Fin 2 → ℝ) → ℝ, ∀ S : Set (Fin 2 → ℝ), 0 ≤ ∫ y in S, (f y) ^ 2 :=
    fun f S ↦ setIntegral_nonneg_of_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
  exact mul_nonneg (inv_nonneg.mpr P.impedance_pos.le)
    (add_nonneg (add_nonneg (add_nonneg (hsq _ _) (hsq _ _)) (hsq _ _)) (hsq _ _))

private lemma interior_testBox_eq :
    interior (Set.Icc (WithLp.toLp 2 testBoxLo) (WithLp.toLp 2 testBoxHi)) =
      testOceanDomain.bulk := by
  let eL : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) := EuclideanSpace.equiv (Fin 3) ℝ
  have h1 : Set.pi Set.univ (fun i ↦ Set.Ioo (testBoxLo i) (testBoxHi i)) =
      interior (Set.Icc testBoxLo testBoxHi) := by
    rw [← pi_univ_Icc, interior_pi_set finite_univ]
    simp [interior_Icc]
  have h2 : interior (Set.Icc (WithLp.toLp 2 testBoxLo) (WithLp.toLp 2 testBoxHi)) =
      eL ⁻¹' Set.pi Set.univ (fun i ↦ Set.Ioo (testBoxLo i) (testBoxHi i)) := by
    rw [h1]
    exact (eL.toHomeomorph.preimage_interior (Set.Icc testBoxLo testBoxHi)).symm
  rw [h2]
  ext x
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_Ioo, forall_const,
    Fin.forall_fin_succ, Fin.isValue, testBoxLo, testBoxHi, Matrix.cons_val_zero,
    Matrix.cons_val_succ, IsEmpty.forall_iff, and_true, mem_testOceanDomain_bulk, eL]
  tauto

private lemma testBox_hab : ∀ i : Fin 3, testBoxLo i < testBoxHi i := by
  intro i
  fin_cases i <;> simp [testBoxLo, testBoxHi]

private lemma mem_face_lifts (y : Fin 2 → ℝ) :
    (y ∈ Set.pi Set.univ (fun j ↦
      Set.Ioo ((testBoxLo ∘ (2 : Fin 3).succAbove) j) ((testBoxHi ∘ (2 : Fin 3).succAbove) j)) →
      WithLp.toLp 2 ((2 : Fin 3).insertNth (α := fun _ ↦ ℝ) 4 y) ∈ testOceanDomain.surface ∧
      WithLp.toLp 2 ((2 : Fin 3).insertNth (α := fun _ ↦ ℝ) 0 y) ∈ testOceanDomain.bottom) ∧
    (y ∈ Set.pi Set.univ (fun j ↦
      Set.Ioo ((testBoxLo ∘ (0 : Fin 3).succAbove) j) ((testBoxHi ∘ (0 : Fin 3).succAbove) j)) →
      WithLp.toLp 2 ((0 : Fin 3).insertNth (α := fun _ ↦ ℝ) 128 y) ∈ testOceanDomain.absorbing ∧
      WithLp.toLp 2 ((0 : Fin 3).insertNth (α := fun _ ↦ ℝ) 0 y) ∈ testOceanDomain.absorbing) ∧
    (y ∈ Set.pi Set.univ (fun j ↦
      Set.Ioo ((testBoxLo ∘ (1 : Fin 3).succAbove) j) ((testBoxHi ∘ (1 : Fin 3).succAbove) j)) →
      WithLp.toLp 2 ((1 : Fin 3).insertNth (α := fun _ ↦ ℝ) 128 y) ∈ testOceanDomain.absorbing ∧
      WithLp.toLp 2 ((1 : Fin 3).insertNth (α := fun _ ↦ ℝ) 0 y) ∈ testOceanDomain.absorbing) := by
  have hy_bounds : ∀ {i : Fin 3} (hy : y ∈ Set.pi Set.univ (fun j ↦
      Set.Ioo ((testBoxLo ∘ i.succAbove) j) ((testBoxHi ∘ i.succAbove) j))),
      (testBoxLo (i.succAbove 0) < y 0 ∧ y 0 < testBoxHi (i.succAbove 0)) ∧
      (testBoxLo (i.succAbove 1) < y 1 ∧ y 1 < testBoxHi (i.succAbove 1)) := by
    intro i hy
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Ioo, forall_const, Fin.forall_fin_two,
      Function.comp_apply] at hy
    exact hy
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_, fun hy ↦ ?_⟩
  · obtain ⟨h0, h1⟩ := hy_bounds hy
    dsimp [testBoxLo, testBoxHi] at h0 h1
    exact ⟨⟨h0.1, h0.2, h1.1, h1.2, rfl⟩, ⟨h0.1, h0.2, h1.1, h1.2, rfl⟩⟩
  · obtain ⟨h0, h1⟩ := hy_bounds hy
    dsimp [testBoxLo, testBoxHi] at h0 h1
    exact ⟨Or.inl ⟨Or.inr rfl, h0.1, h0.2, h1.1, h1.2⟩,
      Or.inl ⟨Or.inl rfl, h0.1, h0.2, h1.1, h1.2⟩⟩
  · obtain ⟨h0, h1⟩ := hy_bounds hy
    dsimp [testBoxLo, testBoxHi] at h0 h1
    exact ⟨Or.inr ⟨Or.inr rfl, h0.1, h0.2, h1.1, h1.2⟩,
      Or.inr ⟨Or.inl rfl, h0.1, h0.2, h1.1, h1.2⟩⟩

private lemma test_absorbing_face_flux {P : AcousticGravityParams} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p η : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsol : IsClassicalFwdAcousticGravity P testOceanDomain T u p η 0)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) (i : Fin 3) (c sgn : ℝ)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hlift : ∀ y ∈ Set.pi Set.univ (fun j ↦
      Set.Ioo ((testBoxLo ∘ i.succAbove) j) ((testBoxHi ∘ i.succAbove) j)),
      WithLp.toLp 2 (i.insertNth (α := fun _ ↦ ℝ) c y) ∈ testOceanDomain.absorbing ∧
      testOceanDomain.outwardNormal (WithLp.toLp 2 (i.insertNth (α := fun _ ↦ ℝ) c y)) =
        EuclideanSpace.single i sgn) :
    boxFaceFlux (fun y ↦ p t y • u t y) testBoxLo testBoxHi i c =
      sgn * (P.impedance⁻¹ * ∫ y in Set.Icc (testBoxLo ∘ i.succAbove) (testBoxHi ∘ i.succAbove),
        (p t (WithLp.toLp 2 (i.insertNth (α := fun _ ↦ ℝ) c y))) ^ 2) := by
  rw [boxFaceFlux_def, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_eq_set isClosed_Icc.measurableSet (pi_Ioo_ae_eq_Icc _ _)]
    with y hy
  obtain ⟨hxa, hn⟩ := hlift y hy
  have hbc := hsol.absorbing_bc t ht _ hxa
  rw [hn] at hbc
  have hinner : ⟪u t (WithLp.toLp 2 (i.insertNth (α := fun _ ↦ ℝ) c y)),
      EuclideanSpace.single i sgn⟫_ℝ =
      sgn * (u t (WithLp.toLp 2 (i.insertNth (α := fun _ ↦ ℝ) c y)) i) := by
    simp [EuclideanSpace.inner_single_right]
  rw [hinner] at hbc
  have hsgn_sq : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hu_i : u t (WithLp.toLp 2 (i.insertNth (α := fun _ ↦ ℝ) c y)) i =
      sgn * (P.impedance⁻¹ * p t (WithLp.toLp 2 (i.insertNth (α := fun _ ↦ ℝ) c y))) := by
    calc u t _ i = (sgn * sgn) * u t _ i := by rw [hsgn_sq, one_mul]
      _ = sgn * (sgn * u t _ i) := by ring
      _ = sgn * (P.impedance⁻¹ * p t _) := by rw [hbc]
  change p t (WithLp.toLp 2 (i.insertNth (α := fun _ ↦ ℝ) c y)) *
      u t (WithLp.toLp 2 (i.insertNth (α := fun _ ↦ ℝ) c y)) i = _
  rw [hu_i]
  ring

private lemma testOceanDomain_outwardNormal_face0 {c : ℝ} (hc : c = 0 ∨ c = 128)
    {y : Fin 2 → ℝ} (h2a : 0 < y 1) (h2b : y 1 < 4) :
    testOceanDomain.outwardNormal
        (WithLp.toLp 2 ((0 : Fin 3).insertNth (α := fun _ ↦ ℝ) c y)) =
      EuclideanSpace.single 0 (if c = 0 then -1 else 1) := by
  rw [outwardNormal_testOceanDomain_apply]
  change (if y 1 = 4 then EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
    else if y 1 = 0 then EuclideanSpace.single 2 (-1)
    else if c = 0 then EuclideanSpace.single 0 (-1)
    else if c = 128 then EuclideanSpace.single 0 1
    else if y 0 = 0 then EuclideanSpace.single 1 (-1) else EuclideanSpace.single 1 1) = _
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2b.ne,
    ite_eq_right_iff.mpr fun h ↦ absurd h h2a.ne']
  rcases hc with rfl | rfl <;> simp

private lemma testOceanDomain_outwardNormal_face1 {c : ℝ} (hc : c = 0 ∨ c = 128)
    {y : Fin 2 → ℝ} (h0a : 0 < y 0) (h0b : y 0 < 128) (h2a : 0 < y 1) (h2b : y 1 < 4) :
    testOceanDomain.outwardNormal
        (WithLp.toLp 2 ((1 : Fin 3).insertNth (α := fun _ ↦ ℝ) c y)) =
      EuclideanSpace.single 1 (if c = 0 then -1 else 1) := by
  rw [outwardNormal_testOceanDomain_apply]
  change (if y 1 = 4 then EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
    else if y 1 = 0 then EuclideanSpace.single 2 (-1)
    else if y 0 = 0 then EuclideanSpace.single 0 (-1)
    else if y 0 = 128 then EuclideanSpace.single 0 1
    else if c = 0 then EuclideanSpace.single 1 (-1) else EuclideanSpace.single 1 1) = _
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2b.ne,
    ite_eq_right_iff.mpr fun h ↦ absurd h h2a.ne',
    ite_eq_right_iff.mpr fun h ↦ absurd h h0a.ne',
    ite_eq_right_iff.mpr fun h ↦ absurd h h0b.ne]
  rcases hc with rfl | rfl <;> simp

/-- Total energy balance for unforced ($m = 0$) forward acoustic-gravity waves on `testOceanDomain`:
$\frac{d}{dt} E_{\mathrm{tot}}(t) = -Z^{-1} \int_{\partial\Omega_{\mathrm a}} p^2 \, dS \le 0$. -/
theorem hasDerivAt_boxTotalEnergy_of_unforced {P : AcousticGravityParams} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p η : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsol : IsClassicalFwdAcousticGravity P testOceanDomain T u p η 0)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T)
    (hu_cont : ContinuousOn (Function.uncurry u)
      (Set.Ioo 0 T ×ˢ Set.Icc (WithLp.toLp 2 testBoxLo) (WithLp.toLp 2 testBoxHi)))
    (hp_cont : ContinuousOn (Function.uncurry p)
      (Set.Ioo 0 T ×ˢ Set.Icc (WithLp.toLp 2 testBoxLo) (WithLp.toLp 2 testBoxHi)))
    (hut_cont : ContinuousOn (Function.uncurry (timeDeriv u))
      (Set.Ioo 0 T ×ˢ Set.Icc (WithLp.toLp 2 testBoxLo) (WithLp.toLp 2 testBoxHi)))
    (hpt_cont : ContinuousOn (Function.uncurry (timeDeriv p))
      (Set.Ioo 0 T ×ˢ Set.Icc (WithLp.toLp 2 testBoxLo) (WithLp.toLp 2 testBoxHi)))
    (hη_cont : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) ↦
        η q.1 (WithLp.toLp 2 ((2 : Fin 3).insertNth (α := fun _ ↦ ℝ) 4 q.2)))
      (Set.Ioo 0 T ×ˢ
        Set.Icc (testBoxLo ∘ (2 : Fin 3).succAbove) (testBoxHi ∘ (2 : Fin 3).succAbove)))
    (hηt_cont : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) ↦
        timeDeriv η q.1 (WithLp.toLp 2 ((2 : Fin 3).insertNth (α := fun _ ↦ ℝ) 4 q.2)))
      (Set.Ioo 0 T ×ˢ
        Set.Icc (testBoxLo ∘ (2 : Fin 3).succAbove) (testBoxHi ∘ (2 : Fin 3).succAbove))) :
    HasDerivAt (boxTotalEnergy P u p η) (-testAbsorbingDissipation P p t) t := by
  have hbulk := hasDerivAt_boxAcousticEnergy hsol testBox_hab
    (by rw [interior_testBox_eq]) ht hu_cont hp_cont hut_cont hpt_cont
  let K2 := Set.Icc (testBoxLo ∘ (2 : Fin 3).succAbove) (testBoxHi ∘ (2 : Fin 3).succAbove)
  let S2 := Set.pi Set.univ (fun j ↦
    Set.Ioo ((testBoxLo ∘ (2 : Fin 3).succAbove) j) ((testBoxHi ∘ (2 : Fin 3).succAbove) j))
  let Fη : ℝ → (Fin 2 → ℝ) → ℝ :=
    fun s y ↦
      surfaceEnergyDensity P η s (WithLp.toLp 2 ((2 : Fin 3).insertNth (α := fun _ ↦ ℝ) 4 y))
  let Fη' : ℝ → (Fin 2 → ℝ) → ℝ := fun s y ↦
    P.ρ * P.grav * η s (WithLp.toLp 2 ((2 : Fin 3).insertNth (α := fun _ ↦ ℝ) 4 y)) *
      timeDeriv η s (WithLp.toLp 2 ((2 : Fin 3).insertNth (α := fun _ ↦ ℝ) 4 y))
  have hdiffη : ∀ s ∈ Set.Ioo 0 T, ∀ y ∈ S2, HasDerivAt (fun τ ↦ Fη τ y) (Fη' s y) s := by
    intro s hs y hy
    have hη_t := hsol.η_diff_time s hs _ ((mem_face_lifts y).1 hy).1
    refine ((hasDerivAt_sq_of_differentiableAt hη_t).const_mul (P.ρ * P.grav) |>.const_mul
      (1 / 2 : ℝ)).congr_deriv ?_
    dsimp only [Fη', timeDeriv_apply]
    ring
  obtain ⟨_, hsurf⟩ := hasDerivAt_setIntegral_of_continuousOn isCompact_Icc
    isClosed_Icc.measurableSet (pi_Ioo_ae_eq_Icc _ _) isOpen_Ioo ht
    (continuousOn_const.mul (continuousOn_const.mul (hη_cont.pow 2)))
    ((continuousOn_const.mul hη_cont).mul hηt_cont) hdiffη
  have h0b := test_absorbing_face_flux hsol ht 0 128 1 (Or.inl rfl) fun y hy ↦ by
    have hy' : (0 < y 0 ∧ y 0 < 128) ∧ (0 < y 1 ∧ y 1 < 4) := by
      simpa [Set.mem_pi, Fin.forall_fin_two, testBoxLo, testBoxHi] using hy
    exact ⟨((mem_face_lifts y).2.1 hy).1,
      (testOceanDomain_outwardNormal_face0 (Or.inr rfl) hy'.2.1 hy'.2.2).trans (by norm_num)⟩
  have h0a := test_absorbing_face_flux hsol ht 0 0 (-1) (Or.inr rfl) fun y hy ↦ by
    have hy' : (0 < y 0 ∧ y 0 < 128) ∧ (0 < y 1 ∧ y 1 < 4) := by
      simpa [Set.mem_pi, Fin.forall_fin_two, testBoxLo, testBoxHi] using hy
    exact ⟨((mem_face_lifts y).2.1 hy).2,
      (testOceanDomain_outwardNormal_face0 (Or.inl rfl) hy'.2.1 hy'.2.2).trans (by norm_num)⟩
  have h1b := test_absorbing_face_flux hsol ht 1 128 1 (Or.inl rfl) fun y hy ↦ by
    have hy' : (0 < y 0 ∧ y 0 < 128) ∧ (0 < y 1 ∧ y 1 < 4) := by
      simpa [Set.mem_pi, Fin.forall_fin_two, testBoxLo, testBoxHi] using hy
    exact ⟨((mem_face_lifts y).2.2 hy).1,
      (testOceanDomain_outwardNormal_face1 (Or.inr rfl)
        hy'.1.1 hy'.1.2 hy'.2.1 hy'.2.2).trans (by norm_num)⟩
  have h1a := test_absorbing_face_flux hsol ht 1 0 (-1) (Or.inr rfl) fun y hy ↦ by
    have hy' : (0 < y 0 ∧ y 0 < 128) ∧ (0 < y 1 ∧ y 1 < 4) := by
      simpa [Set.mem_pi, Fin.forall_fin_two, testBoxLo, testBoxHi] using hy
    exact ⟨((mem_face_lifts y).2.2 hy).2,
      (testOceanDomain_outwardNormal_face1 (Or.inl rfl)
        hy'.1.1 hy'.1.2 hy'.2.1 hy'.2.2).trans (by norm_num)⟩
  have h2a : boxFaceFlux (fun y ↦ p t y • u t y) testBoxLo testBoxHi 2 0 = 0 := by
    rw [boxFaceFlux_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_of_ae_eq_set isClosed_Icc.measurableSet (pi_Ioo_ae_eq_Icc _ _)]
      with y hy
    have hbc := hsol.bottom_bc t ht _ ((mem_face_lifts y).1 hy).2
    have hn : testOceanDomain.outwardNormal
        (WithLp.toLp 2 ((2 : Fin 3).insertNth (α := fun _ ↦ ℝ) 0 y)) =
        EuclideanSpace.single 2 (-1) := outwardNormal_testOceanDomain_of_eq_zero rfl
    rw [hn, EuclideanSpace.inner_single_right] at hbc
    change -1 * u t (WithLp.toLp 2 ((2 : Fin 3).insertNth (α := fun _ ↦ ℝ) 0 y)) 2 = 0 at hbc
    have hu2 : u t (WithLp.toLp 2 ((2 : Fin 3).insertNth (α := fun _ ↦ ℝ) 0 y)) 2 = 0 := by
      linarith
    simp [hu2]
  have h2b : boxFaceFlux (fun y ↦ p t y • u t y) testBoxLo testBoxHi 2 4 =
      ∫ y in K2, Fη' t y := by
    rw [boxFaceFlux_def]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_eq_set isClosed_Icc.measurableSet (pi_Ioo_ae_eq_Icc _ _)]
      with y hy
    have hxs := ((mem_face_lifts y).1 hy).1
    have hp_bc := hsol.surface_pressure_bc t ht _ hxs
    have hk_bc := hsol.surface_kinematic_bc t ht _ hxs
    have hn : testOceanDomain.outwardNormal
        (WithLp.toLp 2 ((2 : Fin 3).insertNth (α := fun _ ↦ ℝ) 4 y)) =
        EuclideanSpace.single 2 1 := outwardNormal_testOceanDomain_of_eq_four rfl
    rw [hn, EuclideanSpace.inner_single_right] at hk_bc
    change timeDeriv η t (WithLp.toLp 2 ((2 : Fin 3).insertNth (α := fun _ ↦ ℝ) 4 y)) =
      1 * u t (WithLp.toLp 2 ((2 : Fin 3).insertNth (α := fun _ ↦ ℝ) 4 y)) 2 at hk_bc
    change p t _ * u t _ 2 = Fη' t y
    dsimp only [Fη']
    rw [hp_bc, hk_bc]
    ring
  refine (hbulk.add hsurf).congr_deriv ?_
  have hflux_val : boxBoundaryFlux (fun y ↦ p t y • u t y) testBoxLo testBoxHi =
      testAbsorbingDissipation P p t + ∫ y in K2, Fη' t y := by
    have hb0 : testBoxHi 0 = 128 := rfl
    have ha0 : testBoxLo 0 = 0 := rfl
    have hb1 : testBoxHi 1 = 128 := rfl
    have ha1 : testBoxLo 1 = 0 := rfl
    have hb2 : testBoxHi 2 = 4 := rfl
    have ha2 : testBoxLo 2 = 0 := rfl
    rw [boxBoundaryFlux, hb0, ha0, hb1, ha1, hb2, ha2, h0b, h0a, h1b, h1a, h2b, h2a]
    simp only [testAbsorbingDissipation]
    ring
  rw [hflux_val]
  ring

/-- Unforced ($m = 0$) total energy on `testOceanDomain` is nonincreasing in time on $[0, T]$. -/
theorem boxTotalEnergy_le_of_unforced {P : AcousticGravityParams} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p η : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsol : IsClassicalFwdAcousticGravity P testOceanDomain T u p η 0)
    (hu_cont : ContinuousOn (Function.uncurry u)
      (Set.Icc 0 T ×ˢ Set.Icc (WithLp.toLp 2 testBoxLo) (WithLp.toLp 2 testBoxHi)))
    (hp_cont : ContinuousOn (Function.uncurry p)
      (Set.Icc 0 T ×ˢ Set.Icc (WithLp.toLp 2 testBoxLo) (WithLp.toLp 2 testBoxHi)))
    (hut_cont : ContinuousOn (Function.uncurry (timeDeriv u))
      (Set.Ioo 0 T ×ˢ Set.Icc (WithLp.toLp 2 testBoxLo) (WithLp.toLp 2 testBoxHi)))
    (hpt_cont : ContinuousOn (Function.uncurry (timeDeriv p))
      (Set.Ioo 0 T ×ˢ Set.Icc (WithLp.toLp 2 testBoxLo) (WithLp.toLp 2 testBoxHi)))
    (hη_cont : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) ↦
        η q.1 (WithLp.toLp 2 ((2 : Fin 3).insertNth (α := fun _ ↦ ℝ) 4 q.2)))
      (Set.Icc 0 T ×ˢ
        Set.Icc (testBoxLo ∘ (2 : Fin 3).succAbove) (testBoxHi ∘ (2 : Fin 3).succAbove)))
    (hηt_cont : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) ↦
        timeDeriv η q.1 (WithLp.toLp 2 ((2 : Fin 3).insertNth (α := fun _ ↦ ℝ) 4 q.2)))
      (Set.Ioo 0 T ×ˢ
        Set.Icc (testBoxLo ∘ (2 : Fin 3).succAbove) (testBoxHi ∘ (2 : Fin 3).succAbove)))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    boxTotalEnergy P u p η t ≤ boxTotalEnergy P u p η 0 := by
  have hbulk_cont : ContinuousOn (boxAcousticEnergy P u p testBoxLo testBoxHi) (Set.Icc 0 T) :=
    continuousOn_setIntegral_of_continuousOn (isCompact_Icc_euclidean _ _)
      isClosed_Icc.measurableSet (continuousOn_const.mul
        ((continuousOn_const.mul (hu_cont.norm.pow 2)).add
          (continuousOn_const.mul (hp_cont.pow 2))))
  have hsurf_cont : ContinuousOn (testSurfaceEnergy P η) (Set.Icc 0 T) :=
    continuousOn_setIntegral_of_continuousOn isCompact_Icc isClosed_Icc.measurableSet
      (continuousOn_const.mul (continuousOn_const.mul (hη_cont.pow 2)))
  have hanti : AntitoneOn (boxTotalEnergy P u p η) (Set.Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s ↦ -testAbsorbingDissipation P p s)
      (convex_Icc 0 T) (hbulk_cont.add hsurf_cont) ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      exact (hasDerivAt_boxTotalEnergy_of_unforced hsol hs
        (hu_cont.mono (prod_mono Ioo_subset_Icc_self Subset.rfl))
        (hp_cont.mono (prod_mono Ioo_subset_Icc_self Subset.rfl))
        hut_cont hpt_cont
        (hη_cont.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)) hηt_cont).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      exact neg_nonpos.mpr (testAbsorbingDissipation_nonneg P p s)
  exact hanti ⟨le_rfl, hsol.time_pos.le⟩ ht ht.1

/-- Under homogeneous initial conditions ($w_0 = 0$) and zero seafloor forcing ($m = 0$), total
energy on `testOceanDomain` vanishes identically for all $t \in [0, T]$. -/
theorem boxTotalEnergy_eq_zero_of_unforced {P : AcousticGravityParams} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p η : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsol : IsClassicalFwdAcousticGravity P testOceanDomain T u p η 0)
    (hu_cont : ContinuousOn (Function.uncurry u)
      (Set.Icc 0 T ×ˢ Set.Icc (WithLp.toLp 2 testBoxLo) (WithLp.toLp 2 testBoxHi)))
    (hp_cont : ContinuousOn (Function.uncurry p)
      (Set.Icc 0 T ×ˢ Set.Icc (WithLp.toLp 2 testBoxLo) (WithLp.toLp 2 testBoxHi)))
    (hut_cont : ContinuousOn (Function.uncurry (timeDeriv u))
      (Set.Ioo 0 T ×ˢ Set.Icc (WithLp.toLp 2 testBoxLo) (WithLp.toLp 2 testBoxHi)))
    (hpt_cont : ContinuousOn (Function.uncurry (timeDeriv p))
      (Set.Ioo 0 T ×ˢ Set.Icc (WithLp.toLp 2 testBoxLo) (WithLp.toLp 2 testBoxHi)))
    (hη_cont : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) ↦
        η q.1 (WithLp.toLp 2 ((2 : Fin 3).insertNth (α := fun _ ↦ ℝ) 4 q.2)))
      (Set.Icc 0 T ×ˢ
        Set.Icc (testBoxLo ∘ (2 : Fin 3).succAbove) (testBoxHi ∘ (2 : Fin 3).succAbove)))
    (hηt_cont : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) ↦
        timeDeriv η q.1 (WithLp.toLp 2 ((2 : Fin 3).insertNth (α := fun _ ↦ ℝ) 4 q.2)))
      (Set.Ioo 0 T ×ˢ
        Set.Icc (testBoxLo ∘ (2 : Fin 3).succAbove) (testBoxHi ∘ (2 : Fin 3).succAbove)))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    boxTotalEnergy P u p η t = 0 := by
  have hle :=
    boxTotalEnergy_le_of_unforced hsol hu_cont hp_cont hut_cont hpt_cont hη_cont hηt_cont ht
  have h0_bulk : boxAcousticEnergy P u p testBoxLo testBoxHi 0 = 0 := by
    rw [boxAcousticEnergy]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_of_ae_eq_set isClosed_Icc.measurableSet
      (interior_box_ae_eq testBoxLo testBoxHi)] with x hx
    have hxb : x ∈ testOceanDomain.bulk := by rw [← interior_testBox_eq]; exact hx
    have hinit := hsol.init_bulk x hxb
    simp [acousticEnergyDensity_apply, hinit.1, hinit.2]
  have h0_surf : testSurfaceEnergy P η 0 = 0 := by
    rw [testSurfaceEnergy]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_of_ae_eq_set isClosed_Icc.measurableSet (pi_Ioo_ae_eq_Icc _ _)]
      with y hy
    simp [surfaceEnergyDensity_apply, hsol.init_surface _ ((mem_face_lifts y).1 hy).1]
  have hge : 0 ≤ boxTotalEnergy P u p η t := add_nonneg
    (setIntegral_nonneg_of_ae (Eventually.of_forall fun _ ↦ acousticEnergyDensity_nonneg _ _ _ _ _))
    (setIntegral_nonneg_of_ae (Eventually.of_forall fun _ ↦ surfaceEnergyDensity_nonneg _ _ _ _))
  linarith [show boxTotalEnergy P u p η 0 = 0 by simp [boxTotalEnergy, h0_bulk, h0_surf]]


/-- **Spatial Green Duality Identity** on any 3D box `[a, b]` whose interior lies inside $\Omega$:
the time derivative of the bilinear Lagrange pairing equals minus the six-face boundary flux of
$p \tau + v u$. -/
theorem hasDerivAt_boxLagrangePairing {P : AcousticGravityParams} {Ω : OceanDomain 3} {T : ℝ}
    {u τ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p η m v ξ adjSrc : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hfwd : IsClassicalFwdAcousticGravity P Ω T u p η m)
    (hadj : IsClassicalAdjP2O P Ω T τ v ξ adjSrc)
    {a b : Fin 3 → ℝ} (hab : ∀ i, a i < b i)
    (hsub : interior (Set.Icc (WithLp.toLp 2 a) (WithLp.toLp 2 b)) ⊆ Ω.bulk)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T)
    (hu_cont : ContinuousOn (Function.uncurry u)
      (Set.Ioo 0 T ×ˢ Set.Icc (WithLp.toLp 2 a) (WithLp.toLp 2 b)))
    (hp_cont : ContinuousOn (Function.uncurry p)
      (Set.Ioo 0 T ×ˢ Set.Icc (WithLp.toLp 2 a) (WithLp.toLp 2 b)))
    (hut_cont : ContinuousOn (Function.uncurry (timeDeriv u))
      (Set.Ioo 0 T ×ˢ Set.Icc (WithLp.toLp 2 a) (WithLp.toLp 2 b)))
    (hpt_cont : ContinuousOn (Function.uncurry (timeDeriv p))
      (Set.Ioo 0 T ×ˢ Set.Icc (WithLp.toLp 2 a) (WithLp.toLp 2 b)))
    (hτ_cont : ContinuousOn (Function.uncurry τ)
      (Set.Ioo 0 T ×ˢ Set.Icc (WithLp.toLp 2 a) (WithLp.toLp 2 b)))
    (hv_cont : ContinuousOn (Function.uncurry v)
      (Set.Ioo 0 T ×ˢ Set.Icc (WithLp.toLp 2 a) (WithLp.toLp 2 b)))
    (hτt_cont : ContinuousOn (Function.uncurry (timeDeriv τ))
      (Set.Ioo 0 T ×ˢ Set.Icc (WithLp.toLp 2 a) (WithLp.toLp 2 b)))
    (hvt_cont : ContinuousOn (Function.uncurry (timeDeriv v))
      (Set.Ioo 0 T ×ˢ Set.Icc (WithLp.toLp 2 a) (WithLp.toLp 2 b))) :
    HasDerivAt (fun s ↦ ∫ x in Set.Icc (WithLp.toLp 2 a) (WithLp.toLp 2 b),
        P.ρ * ⟪u s x, τ s x⟫_ℝ + P.bulkMod⁻¹ * (p s x * v s x))
      (-boxBoundaryFlux (fun y ↦ p t y • τ t y + v t y • u t y) a b) t := by
  let K : Set (EuclideanSpace ℝ (Fin 3)) := Set.Icc (WithLp.toLp 2 a) (WithLp.toLp 2 b)
  let F : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun s x ↦ P.ρ * ⟪u s x, τ s x⟫_ℝ + P.bulkMod⁻¹ * (p s x * v s x)
  let F' : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun s x ↦
    P.ρ * (⟪u s x, timeDeriv τ s x⟫_ℝ + ⟪timeDeriv u s x, τ s x⟫_ℝ) +
      P.bulkMod⁻¹ * (timeDeriv p s x * v s x + p s x * timeDeriv v s x)
  have hF_cont : ContinuousOn (Function.uncurry F) (Set.Ioo 0 T ×ˢ K) :=
    (continuousOn_const.mul (hu_cont.inner hτ_cont)).add
      (continuousOn_const.mul (hp_cont.mul hv_cont))
  have hF'_cont : ContinuousOn (Function.uncurry F') (Set.Ioo 0 T ×ˢ K) :=
    (continuousOn_const.mul ((hu_cont.inner hτt_cont).add (hut_cont.inner hτ_cont))).add
      (continuousOn_const.mul ((hpt_cont.mul hv_cont).add (hp_cont.mul hvt_cont)))
  have hdiff : ∀ s ∈ Set.Ioo 0 T, ∀ x ∈ interior K, HasDerivAt (fun r ↦ F r x) (F' s x) s := by
    intro s hs x hx
    have hxb := hsub hx
    exact (((hfwd.u_diff_time s hs x hxb).hasDerivAt.inner ℝ
      (hadj.τ_diff_time s hs x hxb).hasDerivAt).const_mul P.ρ).add
      (((hfwd.p_diff_time s hs x hxb).hasDerivAt.mul
        (hadj.v_diff_time s hs x hxb).hasDerivAt).const_mul P.bulkMod⁻¹)
  have hW_cont : ContinuousOn (fun y ↦ p t y • τ t y + v t y • u t y) K :=
    ((hp_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hx ↦ ⟨ht, hx⟩).smul
      (hτ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ hx ↦ ⟨ht, hx⟩)).add
      ((hv_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ hx ↦ ⟨ht, hx⟩).smul
      (hu_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ hx ↦ ⟨ht, hx⟩))
  exact hasDerivAt_boxIntegral_div hab ht hF_cont hF'_cont hdiff
    (fun x hx ↦ hasDerivAt_lagrangeDensity hfwd hadj ht (hsub hx)) hW_cont
    (fun x hx ↦ ((hfwd.p_diff_space t ht x (hsub hx)).smul (hadj.τ_diff_space t ht x (hsub hx))).add
      ((hadj.v_diff_space t ht x (hsub hx)).smul (hfwd.u_diff_space t ht x (hsub hx))))

end EnergyBalance

end Papers.arxiv_2501_14911
