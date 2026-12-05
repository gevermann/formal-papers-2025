module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josselin Garnier, Laure Giovangigli,
   Quentin Goepfert, Pierre Millien, "Probing the speckle to estimate the effective speed of
   sound, a first step towards quantitative ultrasound imaging", arXiv:2505.07566,
   https://arxiv.org/abs/2505.07566. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_07566.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Virtual Domain, Focal Spots, Dual Focal Spots, and Truncation

Formalizes focal-spot and dual-focal-spot theory (`arXiv:2505.07566`, Sections 3.1--3.3 and
4.1--4.2) under standard Lean axioms: virtual domain characterization, uniform $L^1$/continuity
bounds for `pointSpreadFunction3D`, superlevel and ball focal/dual-focal-spot existence,
matched-speed symmetry at $c = c^\star$, and $O(\delta)$ truncation along `probingCurve`.
Section 3.3.1 states $F^{c^\star}(z, y) = F^{c^\star}(y, z)$; modulus
equality holds instead (`norm_pointSpreadFunction3D_comm_self`), yielding
`isFocalSpot3D_iff_isDualFocalSpot3D_self`.
-/

public section
noncomputable section
namespace Papers.arxiv_2505_07566

open Filter MeasureTheory Metric Set
open scoped Topology

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "hg3" => HelmholtzPDE.helmholtzGreen3D
local notation "psf3" => pointSpreadFunction3D

/-! ### 1. Virtual Domain Characterization and Geometry (`Sections 3.1--3.2`, `L458--490`) -/

/-- Pullback characterization $z \in D' = \varphi_c(D) \iff \varphi_c^{-1}(z) \in D$. -/
theorem virtualDomain_symm_paraxialMapInv {d : ℕ} {c cStar : ℝ} (hc : c ≠ 0) (hcStar : cStar ≠ 0)
    (D : Set (EuclideanSpace ℝ (Fin (d + 1)))) (z : EuclideanSpace ℝ (Fin (d + 1))) :
    z ∈ virtualDomain c cStar D ↔ paraxialMapInv c cStar z ∈ D :=
  mem_virtualDomain_iff.trans
    ⟨fun ⟨_, hy, hyz⟩ ↦ hyz ▸ by rwa [paraxialMapInv_paraxialMap hc hcStar],
      fun h ↦ ⟨_, h, paraxialMap_paraxialMapInv hc hcStar z⟩⟩

/-- Membership of $\varphi_c(y)$ in $D' = \varphi_c(D)$ for $c, c^\star \ne 0$. -/
theorem paraxialMap_mem_virtualDomain_iff {d : ℕ} {c cStar : ℝ} (hc : c ≠ 0) (hcStar : cStar ≠ 0)
    (D : Set (EuclideanSpace ℝ (Fin (d + 1)))) (y : EuclideanSpace ℝ (Fin (d + 1))) :
    paraxialMap c cStar y ∈ virtualDomain c cStar D ↔ y ∈ D := by
  rw [virtualDomain_symm_paraxialMapInv hc hcStar, paraxialMapInv_paraxialMap hc hcStar]

/-- At the true speed $c = c^\star \ne 0$, the virtual domain equals $D$. -/
@[simp] theorem virtualDomain_self {d : ℕ} {cStar : ℝ} (hc : cStar ≠ 0)
    (D : Set (EuclideanSpace ℝ (Fin (d + 1)))) : virtualDomain cStar cStar D = D := by
  ext z; simp [virtualDomain_symm_paraxialMapInv hc hc, paraxialMapInv_apply, paraxialMap_self hc]

private lemma virtualDomain_eq_preimage {d : ℕ} {c cStar : ℝ} (hc : c ≠ 0) (hcStar : cStar ≠ 0)
    (D : Set (EuclideanSpace ℝ (Fin (d + 1)))) :
    virtualDomain c cStar D = (paraxialEquiv (d := d) hc hcStar).symm ⁻¹' D := by
  ext z; simp [virtualDomain_symm_paraxialMapInv hc hcStar]

/-- The virtual domain preserves measurability when $c, c^\star \ne 0$. -/
theorem measurableSet_virtualDomain {d : ℕ} {c cStar : ℝ} (hc : c ≠ 0) (hcStar : cStar ≠ 0)
    {D : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hD : MeasurableSet D) :
    MeasurableSet (virtualDomain c cStar D) :=
  (virtualDomain_eq_preimage hc hcStar D).symm ▸
    hD.preimage (paraxialEquiv hc hcStar).symm.continuous.measurable

/-- The virtual domain preserves boundedness when $c, c^\star \ne 0$. -/
theorem isBounded_virtualDomain {d : ℕ} {c cStar : ℝ} (hc : c ≠ 0) (hcStar : cStar ≠ 0)
    {D : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hD : Bornology.IsBounded D) :
    Bornology.IsBounded (virtualDomain c cStar D) :=
  (show virtualDomain c cStar D = (paraxialEquiv (d := d) hc hcStar) '' D by
    ext z; simp [mem_virtualDomain_iff]).symm ▸
    ((paraxialEquiv hc hcStar).toContinuousLinearMap.lipschitzWith).isBounded_image hD

/-- The virtual domain preserves openness when $c, c^\star \ne 0$. -/
theorem isOpen_virtualDomain {d : ℕ} {c cStar : ℝ} (hc : c ≠ 0) (hcStar : cStar ≠ 0)
    {D : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hD : IsOpen D) :
    IsOpen (virtualDomain c cStar D) :=
  (virtualDomain_eq_preimage hc hcStar D).symm ▸
    hD.preimage (paraxialEquiv hc hcStar).symm.continuous

/-! ### 2. Bounds, Continuity, and Integrability of `pointSpreadFunction3D` (`L466--518`) -/

private lemma measurableSet_probeCube (d : ℕ) (ℓ : ℝ) : MeasurableSet (probeCube d ℓ) :=
  (show probeCube d ℓ = ⋂ i : Fin d, (fun u : EuclideanSpace ℝ (Fin d) ↦ u i) ⁻¹' Icc (-ℓ) ℓ by
    ext u; simp) ▸
    (isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)).measurableSet

private lemma measure_probeCube_lt_top (d : ℕ) (ℓ : ℝ) : volume (probeCube d ℓ) < ⊤ := by
  rw [show probeCube d ℓ = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
      Icc (fun _ : Fin d ↦ -ℓ) (fun _ : Fin d ↦ ℓ) by
    ext u; simp only [mem_probeCube_iff, mem_preimage, mem_Icc, Pi.le_def]; exact forall_and,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
      isClosed_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top

private lemma sq_le_max_abs_sq {w wMin wMax : ℝ} (hw : w ∈ Icc wMin wMax) :
    w ^ 2 ≤ (max |wMin| |wMax|) ^ 2 :=
  sq_abs w ▸ pow_le_pow_left₀ (abs_nonneg w) (abs_le.mpr
    ⟨by linarith [hw.1, neg_abs_le wMin, le_max_left |wMin| |wMax|],
     hw.2.trans ((le_abs_self wMax).trans (le_max_right |wMin| |wMax|))⟩) 2

private lemma helmholtzGreen3D_eq_div (k : ℝ) (x y : E3) : hg3 k x y =
    Complex.exp (Complex.I * (k : ℂ) * (‖x - y‖ : ℂ)) / (4 * (Real.pi : ℂ) * (‖x - y‖ : ℂ)) := by
  by_cases hxy : x = y <;> [subst hxy; exact HelmholtzPDE.helmholtzGreen3D_eq_of_ne k hxy]; simp

private lemma norm_psf_integrand_le {ℓ cStar c w r0 : ℝ} {z y : E3} (hr0 : 0 < r0)
    (hz : ∀ x ∈ probeEmbed '' probeCube 2 ℓ, r0 ≤ dist z x)
    (hy : ∀ x ∈ probeEmbed '' probeCube 2 ℓ, r0 ≤ dist y x) {xr : E2} (hxr : xr ∈ probeCube 2 ℓ) :
    ‖hg3 (w / c) z (probeEmbed xr) * starRingEnd ℂ (hg3 (w / cStar) y (probeEmbed xr))‖ ≤
      (4 * Real.pi * r0)⁻¹ ^ 2 := by
  rw [norm_mul, Complex.norm_conj, sq]
  exact mul_le_mul (HelmholtzPDE.norm_helmholtzGreen3D_le_of_dist _ hr0 (hz _ ⟨xr, hxr, rfl⟩))
    (HelmholtzPDE.norm_helmholtzGreen3D_le_of_dist _ hr0 (hy _ ⟨xr, hxr, rfl⟩))
    (norm_nonneg _) (by positivity)

private lemma norm_psf_inner_le (ℓ cStar c w : ℝ) {z y : E3} {r0 : ℝ} (hr0 : 0 < r0)
    (hz : ∀ x ∈ probeEmbed '' probeCube 2 ℓ, r0 ≤ dist z x)
    (hy : ∀ x ∈ probeEmbed '' probeCube 2 ℓ, r0 ≤ dist y x) :
    ‖∫ xr in probeCube 2 ℓ, hg3 (w / c) z (probeEmbed xr) *
        starRingEnd ℂ (hg3 (w / cStar) y (probeEmbed xr))‖ ≤
      (4 * Real.pi * r0)⁻¹ ^ 2 * volume.real (probeCube 2 ℓ) :=
  norm_setIntegral_le_of_norm_le_const (measure_probeCube_lt_top 2 ℓ) fun _ hxr ↦
    norm_psf_integrand_le hr0 hz hy hxr

private lemma continuousAt_hg3_probe (c : ℝ) (xr : E2) {q : ℝ × E3} (hq : q.2 ≠ probeEmbed xr) :
    ContinuousAt (fun p : ℝ × E3 ↦ hg3 (p.1 / c) p.2 (probeEmbed xr)) q := by
  simp_rw [helmholtzGreen3D_eq_div]
  exact ContinuousAt.div (by fun_prop) (by fun_prop) (mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hq))))

private lemma continuousOn_psf_inner_prod (ℓ cStar c : ℝ) {D' D : Set E3} {r0 : ℝ} (hr0 : 0 < r0)
    (hD' : ∀ z ∈ D', ∀ x ∈ probeEmbed '' probeCube 2 ℓ, r0 ≤ dist z x)
    (hD : ∀ y ∈ D, ∀ x ∈ probeEmbed '' probeCube 2 ℓ, r0 ≤ dist y x) :
    ContinuousOn (fun q : ℝ × E3 × E3 ↦ ∫ xr in probeCube 2 ℓ, hg3 (q.1 / c) q.2.1
      (probeEmbed xr) * starRingEnd ℂ (hg3 (q.1 / cStar) q.2.2 (probeEmbed xr)))
      ((univ : Set ℝ) ×ˢ (D' ×ˢ D)) := by
  let F : ℝ × E3 × E3 → E2 → ℂ := fun q xr ↦ hg3 (q.1 / c) q.2.1 (probeEmbed xr) *
    starRingEnd ℂ (hg3 (q.1 / cStar) q.2.2 (probeEmbed xr))
  have hm (w c' : ℝ) (x : E3) : Measurable (fun xr : E2 ↦ hg3 (w / c') x (probeEmbed xr)) := by
    have := (isometry_probeEmbed 2).continuous.measurable
    simp_rw [helmholtzGreen3D_eq_div]; fun_prop
  refine continuousOn_of_dominated (μ := (volume : Measure E2).restrict (probeCube 2 ℓ)) (F := F)
    (fun q _ ↦ ((hm q.1 c q.2.1).mul
      (Complex.continuous_conj.measurable.comp (hm q.1 cStar q.2.2))).aestronglyMeasurable)
    (fun q hq ↦ (ae_restrict_mem (measurableSet_probeCube 2 ℓ)).mono fun _ hxr ↦
      norm_psf_integrand_le hr0 (hD' _ hq.2.1) (hD _ hq.2.2) hxr)
    (integrableOn_const (measure_probeCube_lt_top 2 ℓ).ne).integrable ?_
  filter_upwards [ae_restrict_mem (measurableSet_probeCube 2 ℓ)] with xr hxr q₀ hq₀
  have hne {p : E3} (hp : ∀ x ∈ probeEmbed '' probeCube 2 ℓ, r0 ≤ dist p x) :
      p ≠ probeEmbed xr := fun h ↦ by
    have := hp _ ⟨xr, hxr, rfl⟩; rw [h, dist_self] at this; linarith
  have hc1 : ContinuousAt (fun q : ℝ × E3 × E3 ↦ hg3 (q.1 / c) q.2.1 (probeEmbed xr)) q₀ :=
    (continuousAt_hg3_probe c xr (hne (hD' _ hq₀.2.1))).comp
      (continuousAt_fst.prodMk (continuousAt_fst.comp continuousAt_snd))
  have hc2 : ContinuousAt (fun q : ℝ × E3 × E3 ↦
      starRingEnd ℂ (hg3 (q.1 / cStar) q.2.2 (probeEmbed xr))) q₀ :=
    Complex.continuous_conj.continuousAt.comp
      ((continuousAt_hg3_probe cStar xr (hne (hD _ hq₀.2.2))).comp
        (continuousAt_fst.prodMk (continuousAt_snd.comp continuousAt_snd)))
  exact (hc1.mul hc2).continuousWithinAt

/-- Uniform pointwise modulus bound on `pointSpreadFunction3D` for probe-separated points. -/
theorem norm_pointSpreadFunction3D_le_of_dist (ℓ cStar c : ℝ) {Bset : Set ℝ} {wMin wMax : ℝ}
    (hB : Bset ⊆ Icc wMin wMax) {z y : E3} {r0 : ℝ} (hr0 : 0 < r0)
    (hz : ∀ x ∈ probeEmbed '' probeCube 2 ℓ, r0 ≤ dist z x)
    (hy : ∀ x ∈ probeEmbed '' probeCube 2 ℓ, r0 ≤ dist y x) :
    ‖psf3 ℓ Bset cStar c z y‖ ≤ (max |wMin| |wMax|) ^ 2 *
      ((4 * Real.pi * r0)⁻¹ ^ 2 * volume.real (probeCube 2 ℓ)) ^ 2 * volume.real Bset := by
  rw [pointSpreadFunction3D_apply]
  refine norm_setIntegral_le_of_norm_le_const ((measure_mono hB).trans_lt
    (Real.volume_Icc ▸ ENNReal.ofReal_lt_top)) fun w hw ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg w), norm_pow]
  exact mul_le_mul (sq_le_max_abs_sq (hB hw)) (pow_le_pow_left₀ (norm_nonneg _)
    (norm_psf_inner_le _ _ _ _ hr0 hz hy) 2) (by positivity) (by positivity)

/-- Joint continuity of $(z, y) \mapsto F^c(z, y)$ on probe-separated $D' \times D$. -/
theorem continuousOn_pointSpreadFunction3D (ℓ cStar c : ℝ) {Bset : Set ℝ} {wMin wMax : ℝ}
    (hB : Bset ⊆ Icc wMin wMax) {D' D : Set E3} {r0 : ℝ} (hr0 : 0 < r0)
    (hD' : ∀ z ∈ D', ∀ x ∈ probeEmbed '' probeCube 2 ℓ, r0 ≤ dist z x)
    (hD : ∀ y ∈ D, ∀ x ∈ probeEmbed '' probeCube 2 ℓ, r0 ≤ dist y x) :
    ContinuousOn (fun p : E3 × E3 ↦ psf3 ℓ Bset cStar c p.1 p.2) (D' ×ˢ D) := by
  simp_rw [pointSpreadFunction3D_apply]
  have hcont := continuousOn_psf_inner_prod ℓ cStar c hr0 hD' hD
  refine continuousOn_of_dominated (fun p hp ↦ ((Complex.continuous_ofReal.comp
      (continuous_pow 2)).mul ((continuousOn_univ.mp (hcont.comp
      (continuous_id.prodMk continuous_const).continuousOn
      fun _ _ ↦ ⟨trivial, hp⟩)).pow 2)).aestronglyMeasurable)
    (fun p hp ↦ ae_of_all _ fun w ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg w), norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (norm_psf_inner_le ℓ cStar c w hr0 (hD' _ hp.1) (hD _ hp.2)) 2) (sq_nonneg w))
    (((continuous_pow 2).mul continuous_const).continuousOn.integrableOn_Icc.mono_set
      hB).integrable (ae_of_all _ fun w ↦ continuousOn_const.mul ((hcont.comp
        (continuous_const.prodMk continuous_id).continuousOn fun _ hp ↦ ⟨trivial, hp⟩).pow 2))

private lemma integrableOn_of_bdd_cont {α : Type*} [NormedAddCommGroup α] [MeasurableSpace α]
    [BorelSpace α] {μ : Measure α} {S : Set α} {F : α → ℂ} {M : ℝ} (hμ : μ S < ⊤)
    (hS : MeasurableSet S) (hc : ContinuousOn F S) (hb : ∀ x ∈ S, ‖F x‖ ≤ M) :
    IntegrableOn F S μ :=
  (integrableOn_const hμ.ne).mono' (hc.aestronglyMeasurable hS) ((ae_restrict_mem hS).mono hb)

/-- Joint product integrability of `pointSpreadFunction3D` on `D' ×ˢ D`. -/
theorem integrableOn_pointSpreadFunction3D_prod_of_bounded (ℓ cStar c : ℝ) {Bset : Set ℝ}
    {wMin wMax r0 : ℝ} (hB : Bset ⊆ Icc wMin wMax) {D' D : Set E3}
    (hD'_bdd : Bornology.IsBounded D') (hD'_meas : MeasurableSet D')
    (hD_bdd : Bornology.IsBounded D) (hD_meas : MeasurableSet D) (hr0 : 0 < r0)
    (hD'_sep : ∀ z ∈ D', ∀ x ∈ probeEmbed '' probeCube 2 ℓ, r0 ≤ dist z x)
    (hD_sep : ∀ y ∈ D, ∀ x ∈ probeEmbed '' probeCube 2 ℓ, r0 ≤ dist y x) :
    IntegrableOn (fun p : E3 × E3 ↦ psf3 ℓ Bset cStar c p.1 p.2) (D' ×ˢ D) volume :=
  integrableOn_of_bdd_cont
    (by rw [Measure.volume_eq_prod, Measure.prod_prod]
        exact ENNReal.mul_lt_top hD'_bdd.measure_lt_top hD_bdd.measure_lt_top)
    (hD'_meas.prod hD_meas) (continuousOn_pointSpreadFunction3D ℓ cStar c hB hr0 hD'_sep hD_sep)
    fun _ hp ↦ norm_pointSpreadFunction3D_le_of_dist _ _ _ hB hr0 (hD'_sep _ hp.1) (hD_sep _ hp.2)

/-- Complex $L^1$ integrability of $z \mapsto F^c(z, y_0)$ on a bounded measurable set $D'$. -/
theorem integrableOn_pointSpreadFunction3D_fst (ℓ cStar c : ℝ) {Bset : Set ℝ} {wMin wMax r0 : ℝ}
    (hB : Bset ⊆ Icc wMin wMax) {D' : Set E3} (hD'_bdd : Bornology.IsBounded D')
    (hD'_meas : MeasurableSet D') {y0 : E3} (hr0 : 0 < r0)
    (hD'_sep : ∀ z ∈ D', ∀ x ∈ probeEmbed '' probeCube 2 ℓ, r0 ≤ dist z x)
    (hy0 : ∀ x ∈ probeEmbed '' probeCube 2 ℓ, r0 ≤ dist y0 x) :
    IntegrableOn (fun z ↦ psf3 ℓ Bset cStar c z y0) D' volume :=
  integrableOn_of_bdd_cont hD'_bdd.measure_lt_top hD'_meas
    ((continuousOn_pointSpreadFunction3D ℓ cStar c hB hr0 hD'_sep
      fun _ (hy : _ ∈ ({y0} : Set _)) ↦ hy ▸ hy0).comp
      (continuous_id.prodMk continuous_const).continuousOn fun _ hz ↦ ⟨hz, rfl⟩)
    fun _ hz ↦ norm_pointSpreadFunction3D_le_of_dist _ _ _ hB hr0 (hD'_sep _ hz) hy0

/-- Complex $L^1$ integrability of $y \mapsto F^c(z_0, y)$ on a bounded measurable set $D$. -/
theorem integrableOn_pointSpreadFunction3D_snd (ℓ cStar c : ℝ) {Bset : Set ℝ} {wMin wMax r0 : ℝ}
    (hB : Bset ⊆ Icc wMin wMax) {D : Set E3} (hD_bdd : Bornology.IsBounded D)
    (hD_meas : MeasurableSet D) {z0 : E3} (hr0 : 0 < r0)
    (hD_sep : ∀ y ∈ D, ∀ x ∈ probeEmbed '' probeCube 2 ℓ, r0 ≤ dist y x)
    (hz0 : ∀ x ∈ probeEmbed '' probeCube 2 ℓ, r0 ≤ dist z0 x) :
    IntegrableOn (fun y ↦ psf3 ℓ Bset cStar c z0 y) D volume :=
  integrableOn_of_bdd_cont hD_bdd.measure_lt_top hD_meas
    ((continuousOn_pointSpreadFunction3D ℓ cStar c hB hr0
      (fun _ (hz : _ ∈ ({z0} : Set _)) ↦ hz ▸ hz0) hD_sep).comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ hy ↦ ⟨rfl, hy⟩)
    fun _ hy ↦ norm_pointSpreadFunction3D_le_of_dist _ _ _ hB hr0 hz0 (hD_sep _ hy)

/-- $L^1$ norm integrability of $z \mapsto \lVert F^c(z, y_0) \rVert$ on $D'$. -/
theorem integrableOn_pointSpreadFunction3D_of_bounded (ℓ cStar c : ℝ) {Bset : Set ℝ}
    {wMin wMax r0 : ℝ} (hB : Bset ⊆ Icc wMin wMax) {D' : Set E3}
    (hD'_bdd : Bornology.IsBounded D') (hD'_meas : MeasurableSet D') {y0 : E3} (hr0 : 0 < r0)
    (hD'_sep : ∀ z ∈ D', ∀ x ∈ probeEmbed '' probeCube 2 ℓ, r0 ≤ dist z x)
    (hy0 : ∀ x ∈ probeEmbed '' probeCube 2 ℓ, r0 ≤ dist y0 x) :
    IntegrableOn (fun z ↦ ‖psf3 ℓ Bset cStar c z y0‖) D' volume :=
  (integrableOn_pointSpreadFunction3D_fst ℓ cStar c hB hD'_bdd hD'_meas hr0 hD'_sep hy0).norm

/-- $L^1$ norm integrability of $y \mapsto \lVert F^c(z_0, y) \rVert$ on $D$. -/
theorem integrableOn_pointSpreadFunction3D_snd_of_bounded (ℓ cStar c : ℝ) {Bset : Set ℝ}
    {wMin wMax r0 : ℝ} (hB : Bset ⊆ Icc wMin wMax) {D : Set E3} (hD_bdd : Bornology.IsBounded D)
    (hD_meas : MeasurableSet D) {z0 : E3} (hr0 : 0 < r0)
    (hD_sep : ∀ y ∈ D, ∀ x ∈ probeEmbed '' probeCube 2 ℓ, r0 ≤ dist y x)
    (hz0 : ∀ x ∈ probeEmbed '' probeCube 2 ℓ, r0 ≤ dist z0 x) :
    IntegrableOn (fun y ↦ ‖psf3 ℓ Bset cStar c z0 y‖) D volume :=
  (integrableOn_pointSpreadFunction3D_snd ℓ cStar c hB hD_bdd hD_meas hr0 hD_sep hz0).norm

/-! ### 3. Focal Spot & Dual Focal Spot Monotonicity, Existence, and Symmetry -/

/-- Antitonicity of the focal-spot tail integral under $\Omega_1 \subseteq \Omega_2$. -/
theorem isFocalSpot3D_antitone_closure {D' Ω₁ Ω₂ : Set E3} {ℓ : ℝ} {Bset : Set ℝ} {cStar c : ℝ}
    {y0 : E3} (h₁₂ : Ω₁ ⊆ Ω₂)
    (hint : IntegrableOn (fun z ↦ ‖psf3 ℓ Bset cStar c z y0‖) D' volume) :
    ∫ z in D' \ closure Ω₂, ‖psf3 ℓ Bset cStar c z y0‖ ≤
      ∫ z in D' \ closure Ω₁, ‖psf3 ℓ Bset cStar c z y0‖ :=
  setIntegral_mono_set (hint.mono_set sdiff_subset) (ae_of_all _ fun _ ↦ norm_nonneg _)
    (Eventually.of_forall (sdiff_subset_sdiff_right (closure_mono h₁₂)))

/-- Antitonicity of the dual-focal-spot tail integral under $\Omega_1 \subseteq \Omega_2$. -/
theorem isDualFocalSpot3D_antitone_closure {D Ω₁ Ω₂ : Set E3} {ℓ : ℝ} {Bset : Set ℝ} {cStar c : ℝ}
    {z0 : E3} (h₁₂ : Ω₁ ⊆ Ω₂)
    (hint : IntegrableOn (fun y ↦ ‖psf3 ℓ Bset cStar c z0 y‖) D volume) :
    ∫ y in D \ closure Ω₂, ‖psf3 ℓ Bset cStar c z0 y‖ ≤
      ∫ y in D \ closure Ω₁, ‖psf3 ℓ Bset cStar c z0 y‖ :=
  setIntegral_mono_set (hint.mono_set sdiff_subset) (ae_of_all _ fun _ ↦ norm_nonneg _)
    (Eventually.of_forall (sdiff_subset_sdiff_right (closure_mono h₁₂)))

/-- Enlarging a focal spot inside $D'$ preserves `IsFocalSpot3D`. -/
theorem IsFocalSpot3D.mono {D' Ω₁ Ω₂ : Set E3} {ℓ : ℝ} {Bset : Set ℝ} {cStar c δ : ℝ} {y0 : E3}
    (hspot : IsFocalSpot3D D' ℓ Bset cStar c δ y0 Ω₁) (h₁₂ : Ω₁ ⊆ Ω₂) (h₂D : Ω₂ ⊆ D')
    (hint : IntegrableOn (fun z ↦ ‖psf3 ℓ Bset cStar c z y0‖) D' volume) :
    IsFocalSpot3D D' ℓ Bset cStar c δ y0 Ω₂ :=
  isFocalSpot3D_iff.mpr
    ⟨h₂D, (isFocalSpot3D_antitone_closure h₁₂ hint).trans_lt (isFocalSpot3D_iff.mp hspot).2⟩

/-- Threshold monotonicity of the superlevel focal-spot tail integral. -/
theorem monotone_tailIntegral_superlevel {D' : Set E3} {ℓ : ℝ} {Bset : Set ℝ} {cStar c : ℝ}
    {y0 : E3} (hint : IntegrableOn (fun z ↦ ‖psf3 ℓ Bset cStar c z y0‖) D' volume) :
    Monotone (fun Θ : ℝ ↦ ∫ z in D' \ closure (D' ∩ {z | Θ < ‖psf3 ℓ Bset cStar c z y0‖}),
      ‖psf3 ℓ Bset cStar c z y0‖) := fun _ _ hΘ ↦
  isFocalSpot3D_antitone_closure (inter_subset_inter_right D' fun _ hz ↦ hΘ.trans_lt hz) hint

private lemma tendsto_tailIntegral_of_dom {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {D : Set E3} {g h : E3 → ℝ} (S U : ι → Set E3) (hg_nn : ∀ x, 0 ≤ g x)
    (hh_nn : ∀ x, 0 ≤ h x) (hh_int : Integrable h (volume.restrict D))
    (hS_meas : ∀ t, MeasurableSet (S t))
    (hlim : ∀ x, Tendsto (fun t ↦ (S t).indicator h x) l (𝓝 0))
    (hle : ∀ t, ∫ x in U t, g x ≤ ∫ x in D, (S t).indicator h x) :
    Tendsto (fun t ↦ ∫ x in U t, g x) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ setIntegral_nonneg_of_ae (ae_of_all _ hg_nn))
    (Eventually.of_forall hle)
  rw [← show (∫ _ in D, (0 : ℝ)) = 0 by simp]
  exact tendsto_integral_filter_of_dominated_convergence (F := fun t ↦ (S t).indicator h)
    (f := 0) (bound := h)
    (Eventually.of_forall fun t ↦ hh_int.aestronglyMeasurable.indicator (hS_meas t))
    (Eventually.of_forall fun _ ↦ ae_of_all _ fun x ↦
      (norm_indicator_le_norm_self _ _).trans_eq (Real.norm_of_nonneg (hh_nn x)))
    hh_int (ae_of_all _ hlim)

private lemma tendsto_tailIntegral_superlevel {D : Set E3} {g : E3 → ℝ} (hg_nn : ∀ x, 0 ≤ g x)
    (hg_int : IntegrableOn g D volume) :
    Tendsto (fun Θ : ℝ ↦ ∫ x in D \ closure (D ∩ {x | Θ < g x}), g x) (𝓝[>] 0) (𝓝 0) := by
  let μ : Measure E3 := volume.restrict D
  let h : E3 → ℝ := fun x ↦ max (hg_int.aestronglyMeasurable.mk g x) 0
  have hh_meas : Measurable h :=
    hg_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable.max measurable_const
  have hh_ae : g =ᵐ[μ] h := hg_int.aestronglyMeasurable.ae_eq_mk.mono fun x hx ↦ by
    dsimp only [h]; rw [← hx, max_eq_left (hg_nn x)]
  let A : ℝ → Set E3 := fun Θ ↦ {x | h x ≤ Θ}
  refine tendsto_tailIntegral_of_dom A (fun Θ ↦ D \ closure (D ∩ {x | Θ < g x})) hg_nn
    (fun _ ↦ le_max_right _ _) (hg_int.congr hh_ae) (fun _ ↦ hh_meas measurableSet_Iic)
    (fun x ↦ ?_) (fun Θ ↦ ?_)
  · by_cases hx0 : h x = 0
    · exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ hΘ ↦
        ((indicator_of_mem (by simp [A, hx0, hΘ.le]) h).trans hx0).symm)
    · exact tendsto_const_nhds.congr' (Eventually.mono
        (Ioo_mem_nhdsGT (lt_of_le_of_ne (le_max_right _ _) (Ne.symm hx0))) fun _ hΘ ↦
          (indicator_of_notMem (not_le.mpr hΘ.2) h).symm)
  · have hU_sub : D \ closure (D ∩ {x | Θ < g x}) ⊆ D := sdiff_subset
    have hA_meas : MeasurableSet (A Θ) := hh_meas measurableSet_Iic
    have hU_ae : D \ closure (D ∩ {x | Θ < g x}) ≤ᵐ[μ] A Θ := ae_subset.mpr
      (measure_mono_null (t := {x | g x ≠ h x}) (fun _ ⟨⟨hxD, hxcl⟩, hnot⟩ hgh ↦
        hxcl (subset_closure ⟨hxD, (not_le.mp hnot).trans_eq hgh.symm⟩)) (ae_iff.mp hh_ae))
    refine (integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hU_sub hh_ae)).le.trans ?_
    rw [← Measure.restrict_restrict_of_subset hU_sub]
    exact (setIntegral_mono_set (hg_int.congr hh_ae).integrableOn
      (ae_of_all _ fun _ ↦ le_max_right _ _) hU_ae).trans_eq (integral_indicator hA_meas).symm

private lemma exists_spot_superlevel {D : Set E3} {g : E3 → ℝ} (hg_nn : ∀ x, 0 ≤ g x) {δ : ℝ}
    (hδ : 0 < δ) (hg_int : IntegrableOn g D volume) (hpos : 0 < ∫ x in D, g x) :
    ∃ Θ > 0, ∫ x in D \ closure (D ∩ {x | Θ < g x}), g x < δ * ∫ x in D, g x :=
  let ⟨Θ, h1, h2⟩ := ((tendsto_tailIntegral_superlevel hg_nn hg_int).eventually
    (gt_mem_nhds (mul_pos hδ hpos)) |>.and self_mem_nhdsWithin).exists
  ⟨Θ, h2, h1⟩

/-- Existence of a superlevel focal spot at threshold $\Theta > 0$. -/
theorem exists_isFocalSpot3D_superlevel {D' : Set E3} {ℓ : ℝ} {Bset : Set ℝ} {cStar c δ : ℝ}
    {y0 : E3} (hδ : 0 < δ) (hint : IntegrableOn (fun z ↦ ‖psf3 ℓ Bset cStar c z y0‖) D' volume)
    (hpos : 0 < ∫ z in D', ‖psf3 ℓ Bset cStar c z y0‖) :
    ∃ Θ > 0, IsFocalSpot3D D' ℓ Bset cStar c δ y0 (D' ∩ {z | Θ < ‖psf3 ℓ Bset cStar c z y0‖}) :=
  let ⟨Θ, hΘ, hlt⟩ := exists_spot_superlevel (fun _ ↦ norm_nonneg _) hδ hint hpos
  ⟨Θ, hΘ, isFocalSpot3D_iff.mpr ⟨inter_subset_left, hlt⟩⟩

/-- Existence of a focal spot containing $D' \cap L_\Theta(y_0)$. -/
theorem exists_isFocalSpot3D_ge_levelSet {D' : Set E3} {ℓ : ℝ} {Bset : Set ℝ} {cStar c δ : ℝ}
    {y0 : E3} (hδ : 0 < δ) (hint : IntegrableOn (fun z ↦ ‖psf3 ℓ Bset cStar c z y0‖) D' volume)
    (hpos : 0 < ∫ z in D', ‖psf3 ℓ Bset cStar c z y0‖) :
    ∃ Θ > 0, D' ∩ psfLevelSet3D ℓ Bset cStar c y0 Θ ⊆ D' ∩ {z | Θ ≤ ‖psf3 ℓ Bset cStar c z y0‖} ∧
      IsFocalSpot3D D' ℓ Bset cStar c δ y0 (D' ∩ {z | Θ ≤ ‖psf3 ℓ Bset cStar c z y0‖}) :=
  let ⟨Θ, hΘ, hspot⟩ := exists_isFocalSpot3D_superlevel hδ hint hpos
  ⟨Θ, hΘ, fun _ ⟨hzD, hzeq⟩ ↦ ⟨hzD, le_of_eq (mem_psfLevelSet3D_iff.mp hzeq).symm⟩,
    hspot.mono (inter_subset_inter_right D' fun _ (h : _ < _) ↦ le_of_lt h) inter_subset_left hint⟩

/-- Existence of a dual superlevel focal spot at threshold $\Theta > 0$. -/
theorem exists_isDualFocalSpot3D_superlevel {D : Set E3} {ℓ : ℝ} {Bset : Set ℝ} {cStar c δ : ℝ}
    {z0 : E3} (hδ : 0 < δ) (hint : IntegrableOn (fun y ↦ ‖psf3 ℓ Bset cStar c z0 y‖) D volume)
    (hpos : 0 < ∫ y in D, ‖psf3 ℓ Bset cStar c z0 y‖) :
    ∃ Θ > 0, IsDualFocalSpot3D D ℓ Bset cStar c δ z0 (D ∩ {y | Θ < ‖psf3 ℓ Bset cStar c z0 y‖}) :=
  let ⟨Θ, hΘ, hlt⟩ := exists_spot_superlevel (fun _ ↦ norm_nonneg _) hδ hint hpos
  ⟨Θ, hΘ, isDualFocalSpot3D_iff.mpr ⟨inter_subset_left, hlt⟩⟩

private lemma exists_spot_ball {D : Set E3} {g : E3 → ℝ} (hg_nn : ∀ x, 0 ≤ g x) {b δ_mul : ℝ}
    (hb : 0 ≤ b) (hlt : b < δ_mul) (hg_int : IntegrableOn g D volume) (center : E3) :
    ∃ R > 0, ∫ x in D \ closure (D ∩ Metric.ball center R), g x < δ_mul :=
  ((tendsto_tailIntegral_of_dom (fun R ↦ (Metric.ball center R)ᶜ)
    (fun R ↦ D \ closure (D ∩ Metric.ball center R)) hg_nn hg_nn hg_int
    (fun _ ↦ isOpen_ball.measurableSet.compl)
    (fun x ↦ tendsto_const_nhds.congr' (Eventually.mono (eventually_gt_atTop (dist x center))
      fun _ hR ↦ (indicator_of_notMem (not_not.mpr (mem_ball.mpr hR)) g).symm))
    fun R ↦ by
      rw [setIntegral_indicator isOpen_ball.measurableSet.compl]
      exact setIntegral_mono_set (hg_int.mono_set inter_subset_left) (ae_of_all _ hg_nn)
        (Eventually.of_forall (show D \ closure (D ∩ Metric.ball center R) ⊆
          D ∩ (Metric.ball center R)ᶜ from
          fun _ ⟨hxD, hxnot⟩ ↦ ⟨hxD, fun hb ↦ hxnot (subset_closure ⟨hxD, hb⟩)⟩)))
    |>.eventually (gt_mem_nhds (hb.trans_lt hlt)) |>.and (eventually_gt_atTop 0)).exists.elim
    fun R hR ↦ ⟨R, hR.2, hR.1⟩

/-- Existence of a bounded open-ball focal spot $D' \cap B(\text{center}, R)$. -/
theorem exists_isFocalSpot3D_ball {D' Ω₀ : Set E3} {ℓ : ℝ} {Bset : Set ℝ} {cStar c δ : ℝ}
    {y0 center : E3} (hspot : IsFocalSpot3D D' ℓ Bset cStar c δ y0 Ω₀)
    (hint : IntegrableOn (fun z ↦ ‖psf3 ℓ Bset cStar c z y0‖) D' volume) :
    ∃ R > 0, IsFocalSpot3D D' ℓ Bset cStar c δ y0 (D' ∩ Metric.ball center R) :=
  let ⟨R, hR, hlt⟩ := exists_spot_ball (fun _ ↦ norm_nonneg _)
    (integral_nonneg fun _ ↦ norm_nonneg _) (isFocalSpot3D_iff.mp hspot).2 hint center
  ⟨R, hR, isFocalSpot3D_iff.mpr ⟨inter_subset_left, hlt⟩⟩

/-- Existence of a bounded open-ball dual focal spot $D \cap B(\text{center}, R)$. -/
theorem exists_isDualFocalSpot3D_ball {D Ω₀ : Set E3} {ℓ : ℝ} {Bset : Set ℝ} {cStar c δ : ℝ}
    {z0 center : E3} (hspot : IsDualFocalSpot3D D ℓ Bset cStar c δ z0 Ω₀)
    (hint : IntegrableOn (fun y ↦ ‖psf3 ℓ Bset cStar c z0 y‖) D volume) :
    ∃ R > 0, IsDualFocalSpot3D D ℓ Bset cStar c δ z0 (D ∩ Metric.ball center R) :=
  let ⟨R, hR, hlt⟩ := exists_spot_ball (fun _ ↦ norm_nonneg _)
    (integral_nonneg fun _ ↦ norm_nonneg _) (isDualFocalSpot3D_iff.mp hspot).2 hint center
  ⟨R, hR, isDualFocalSpot3D_iff.mpr ⟨inter_subset_left, hlt⟩⟩

/-- Null $D$-frontier of $D \cap B(\text{center}, R)$ when $\mathrm{vol}(D \cap \partial D) = 0$. -/
theorem volume_inter_frontier_inter_ball_eq_zero {D : Set E3}
    (hfront : volume (D ∩ frontier D) = 0) (center : E3) (R : ℝ) :
    volume (D ∩ frontier (D ∩ Metric.ball center R)) = 0 :=
  measure_mono_null (fun _ ⟨hxD, hxf⟩ ↦ (frontier_inter_subset D (Metric.ball center R) hxf).elim
      (fun h ↦ Or.inl ⟨hxD, h.1⟩) (fun h ↦ Or.inr (Metric.frontier_ball_subset_sphere h.2)))
    (measure_union_null hfront (Measure.addHaar_sphere volume center R))

/-- At the matched sound speed $c = c^\star$, focal spots and dual focal spots coincide. -/
theorem isFocalSpot3D_iff_isDualFocalSpot3D_self {D Ω : Set E3} {ℓ : ℝ} {Bset : Set ℝ}
    {cStar δ : ℝ} {y0 : E3} :
    IsFocalSpot3D D ℓ Bset cStar cStar δ y0 Ω ↔ IsDualFocalSpot3D D ℓ Bset cStar cStar δ y0 Ω := by
  simp only [isFocalSpot3D_iff, isDualFocalSpot3D_iff,
    show (fun z ↦ ‖psf3 ℓ Bset cStar cStar z y0‖) = fun y ↦ ‖psf3 ℓ Bset cStar cStar y0 y‖ from
      funext fun z ↦ norm_pointSpreadFunction3D_comm_self ℓ Bset cStar z y0]

/-! ### 4. Dual-Spot Truncation and Probing Curve (`Section 4.2`, `eq:Icpsic`, `L839--892`) -/

/-- Dual-focal-spot $O(\delta)$ truncation on $D \cap \overline{\Omega}$. -/
theorem imagingFunctional3D_truncation_dualSpot {D Ω : Set E3} {ℓ : ℝ} {Bset : Set ℝ}
    {cStar c δ M nStar : ℝ} {z0 : E3} {nEps : E3 → ℝ} (hD : MeasurableSet D)
    (hn : Measurable nEps) (hM : 0 ≤ M) (hbound : ∀ y ∈ D, |nEps y - nStar| ≤ M)
    (hint : IntegrableOn (fun y ↦ psf3 ℓ Bset cStar c z0 y) D volume)
    (hspot : IsDualFocalSpot3D D ℓ Bset cStar c δ z0 Ω) :
    ‖(∫ y in D, ((nEps y - nStar : ℝ) : ℂ) * psf3 ℓ Bset cStar c z0 y) -
      (∫ y in D ∩ closure Ω, ((nEps y - nStar : ℝ) : ℂ) * psf3 ℓ Bset cStar c z0 y)‖ ≤
      M * δ * ∫ y in D, ‖psf3 ℓ Bset cStar c z0 y‖ := by
  let g : E3 → ℂ := fun y ↦ ((nEps y - nStar : ℝ) : ℂ) * psf3 ℓ Bset cStar c z0 y
  have hnb (y : E3) (hy : y ∈ D) : ‖g y‖ ≤ M * ‖psf3 ℓ Bset cStar c z0 y‖ := by
    dsimp only [g]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hbound y hy) (norm_nonneg _)
  have hg_int : IntegrableOn g D volume := (hint.norm.const_mul M).mono'
    ((Complex.continuous_ofReal.measurable.comp (hn.sub_const nStar)).aestronglyMeasurable.mul
      hint.aestronglyMeasurable) ((ae_restrict_mem hD).mono hnb)
  rw [show (∫ y in D, g y) - (∫ y in D ∩ closure Ω, g y) = ∫ y in D \ closure Ω, g y by
    rw [inter_comm D, ← Measure.restrict_restrict isClosed_closure.measurableSet,
      ← setIntegral_compl isClosed_closure.measurableSet hg_int,
      Measure.restrict_restrict isClosed_closure.measurableSet.compl, inter_comm, sdiff_eq]]
  refine ((norm_integral_le_integral_norm _).trans (integral_mono_ae
    (hg_int.mono_set sdiff_subset).norm (IntegrableOn.mono_set (hint.norm.const_mul M)
      sdiff_subset) ((ae_restrict_mem (hD.diff isClosed_closure.measurableSet)).mono fun y hy ↦
      hnb y hy.1))).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (isDualFocalSpot3D_iff.mp hspot).2.le hM).trans_eq (by ring)

/-- Zero-frontier dual-focal-spot $O(\delta)$ truncation over $\Omega$. -/
theorem imagingFunctional3D_truncation_dualSpot_of_measure_frontier_eq_zero {D Ω : Set E3} {ℓ : ℝ}
    {Bset : Set ℝ} {cStar c δ M nStar : ℝ} {z0 : E3} {nEps : E3 → ℝ} (hD : MeasurableSet D)
    (hn : Measurable nEps) (hM : 0 ≤ M) (hbound : ∀ y ∈ D, |nEps y - nStar| ≤ M)
    (hint : IntegrableOn (fun y ↦ psf3 ℓ Bset cStar c z0 y) D volume)
    (hspot : IsDualFocalSpot3D D ℓ Bset cStar c δ z0 Ω) (hfront : volume (D ∩ frontier Ω) = 0) :
    ‖(∫ y in D, ((nEps y - nStar : ℝ) : ℂ) * psf3 ℓ Bset cStar c z0 y) -
      (∫ y in Ω, ((nEps y - nStar : ℝ) : ℂ) * psf3 ℓ Bset cStar c z0 y)‖ ≤
      M * δ * ∫ y in D, ‖psf3 ℓ Bset cStar c z0 y‖ := by
  have hsub1 : Ω \ (D ∩ closure Ω) = ∅ := sdiff_eq_empty.mpr fun _ hy ↦
    ⟨(isDualFocalSpot3D_iff.mp hspot).1 hy, subset_closure hy⟩
  have hsub2 : (D ∩ closure Ω) \ Ω ⊆ D ∩ frontier Ω := fun _ ⟨⟨hyD, hycl⟩, hyn⟩ ↦
    ⟨hyD, hycl, fun hi ↦ hyn (interior_subset hi)⟩
  have hae : Ω =ᵐ[volume] D ∩ closure Ω :=
    ae_eq_set.mpr ⟨by rw [hsub1, measure_empty], measure_mono_null hsub2 hfront⟩
  rw [Measure.restrict_congr_set hae]
  exact imagingFunctional3D_truncation_dualSpot hD hn hM hbound hint hspot

/-- Born representation `imagingFunctional3D_born_eq` under boundedness and separation. -/
theorem imagingFunctional3D_born_eq_of_bounded (ℓ : ℝ) {Bset : Set ℝ} {wMin wMax : ℝ}
    (hB : Bset ⊆ Icc wMin wMax) {D : Set E3} (hD_bdd : Bornology.IsBounded D)
    (hD_meas : MeasurableSet D) (cStar c : ℝ) {nEps : E3 → ℝ} (hn : Measurable nEps)
    {nStar M : ℝ} (hM : 0 ≤ M) (hbound : ∀ y ∈ D, |nEps y - nStar| ≤ M) {z : E3} {r0 : ℝ}
    (hr0 : 0 < r0) (hD_sep : ∀ y ∈ D, ∀ x ∈ probeEmbed '' probeCube 2 ℓ, r0 ≤ dist y x)
    (hz_sep : ∀ x ∈ probeEmbed '' probeCube 2 ℓ, r0 ≤ dist z x) :
    imagingFunctional3D ℓ Bset (bornScatteredField3D D cStar nEps nStar) c z =
      ∫ y in D, ((nEps y - nStar : ℝ) : ℂ) * psf3 ℓ Bset cStar c z y := by
  let S₀ : Set ((ℝ × E2 × E2) × E3) := (Icc wMin wMax ×ˢ (probeCube 2 ℓ ×ˢ probeCube 2 ℓ)) ×ˢ D
  let K : (ℝ × E2 × E2) × E3 → ℂ := fun q ↦ ((q.1.1 ^ 2 : ℝ) : ℂ) *
    ((nEps q.2 - nStar : ℝ) : ℂ) * starRingEnd ℂ (hg3 (q.1.1 / cStar) q.2 (probeEmbed q.1.2.1)) *
    starRingEnd ℂ (hg3 (q.1.1 / cStar) q.2 (probeEmbed q.1.2.2)) *
    hg3 (q.1.1 / c) z (probeEmbed q.1.2.1) * hg3 (q.1.1 / c) z (probeEmbed q.1.2.2)
  have hS₀_meas : MeasurableSet S₀ := (measurableSet_Icc.prod
    ((measurableSet_probeCube 2 ℓ).prod (measurableSet_probeCube 2 ℓ))).prod hD_meas
  have hS₀_lt : volume S₀ < ⊤ := by
    simp only [S₀, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (Real.volume_Icc ▸ ENNReal.ofReal_lt_top)
      (ENNReal.mul_lt_top (measure_probeCube_lt_top 2 ℓ) (measure_probeCube_lt_top 2 ℓ)))
      hD_bdd.measure_lt_top
  have hK_meas : Measurable K := by
    have := (isometry_probeEmbed 2).continuous.measurable
    simp_rw [K, helmholtzGreen3D_eq_div]; fun_prop
  have hint_S₀ : IntegrableOn K S₀ volume := by
    let rB := (4 * Real.pi * r0)⁻¹
    refine (integrableOn_const hS₀_lt.ne (C := (max |wMin| |wMax|) ^ 2 * M * rB * rB * rB *
      rB)).mono' hK_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hS₀_meas] with q hq
    dsimp only [K]; simp only [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg q.1.1), Real.norm_eq_abs, Complex.norm_conj]
    have hg (c' : ℝ) {x : E3} (hx : ∀ y ∈ probeEmbed '' probeCube 2 ℓ, r0 ≤ dist x y)
        {u : E2} (hu : u ∈ probeCube 2 ℓ) :=
      HelmholtzPDE.norm_helmholtzGreen3D_le_of_dist (q.1.1 / c') hr0 (hx _ ⟨u, hu, rfl⟩)
    have h1 := hg cStar (hD_sep _ hq.2) hq.1.2.1; have h2 := hg cStar (hD_sep _ hq.2) hq.1.2.2
    have h3 := hg c hz_sep hq.1.2.1; have h4 := hg c hz_sep hq.1.2.2
    have := sq_le_max_abs_sq hq.1.1; have := hbound _ hq.2; gcongr
  exact imagingFunctional3D_born_eq ℓ Bset D cStar c nEps nStar z
    (hint_S₀.mono_set (prod_mono_left (prod_mono_left hB)))

/-- Travel-time probing-curve $O(\delta)$ truncation (`eq:Icpsic`) on $D \cap \overline{\Omega}$. -/
theorem imagingFunctional3D_probingCurve_truncation {ℓ η t0 c cStar δ M nStar wMin wMax r0 : ℝ}
    {Bset : Set ℝ} {D Ω : Set E3} {s0 : E2} {nEps : E3 → ℝ} (hcStar : cStar ≠ 0)
    (hB : Bset ⊆ Icc wMin wMax) (hD_bdd : Bornology.IsBounded D) (hD_meas : MeasurableSet D)
    (hr0 : 0 < r0) (hD_sep : ∀ y ∈ D, ∀ x ∈ probeEmbed '' probeCube 2 ℓ, r0 ≤ dist y x)
    (hz_sep : ∀ x ∈ probeEmbed '' probeCube 2 ℓ, r0 ≤ dist (probingCurve η s0 t0 c) x)
    (hn : Measurable nEps) (hM : 0 ≤ M) (hbound : ∀ y ∈ D, |nEps y - nStar| ≤ M)
    (hspot : IsDualFocalSpot3D D ℓ Bset cStar c δ
      (paraxialMap c cStar (probingCurve η s0 t0 cStar)) Ω) :
    ‖imagingFunctional3D ℓ Bset (bornScatteredField3D D cStar nEps nStar) c
        (probingCurve η s0 t0 c) -
      ∫ y in D ∩ closure Ω, ((nEps y - nStar : ℝ) : ℂ) *
        psf3 ℓ Bset cStar c (paraxialMap c cStar (probingCurve η s0 t0 cStar)) y‖ ≤
      M * δ * ∫ y in D,
        ‖psf3 ℓ Bset cStar c (paraxialMap c cStar (probingCurve η s0 t0 cStar)) y‖ := by
  have hz_eq := probingCurve_eq_paraxialMap η s0 t0 c hcStar
  rw [imagingFunctional3D_born_eq_of_bounded ℓ hB hD_bdd hD_meas cStar c hn hM hbound hr0
    hD_sep hz_sep, hz_eq]
  exact imagingFunctional3D_truncation_dualSpot hD_meas hn hM hbound
    (integrableOn_pointSpreadFunction3D_snd ℓ cStar c hB hD_bdd hD_meas hr0 hD_sep
      (hz_eq ▸ hz_sep)) hspot

end Papers.arxiv_2505_07566
