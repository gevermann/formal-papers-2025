module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natasha S. Sharma, Giordano Tierra,
   "Unconditionally Energy Stable Second-Order Numerical Scheme for a Microemulsion Model",
   arXiv:2503.23516v1, https://arxiv.org/abs/2503.23516v1, DOI: https://doi.org/10.1137/24m168060x.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetRegularity
public import Papers.arxiv_2503_23516.SobolevPairings

/-!
# Space-Discrete Weak System, Energy Law, and Mass Conservation

Formalizes the continuous-in-time finite-element space-discrete weak formulation (Section 3.1)
of the Gompper--Schick--Zschocke model over `Papers.«arxiv-2503.23516».SobolevPairings`, proving
the space-discrete energy dissipation law (`\label{eq:energylawdiscrtespace}`) and discrete mass
conservation, together with non-vacuity and separation witnesses on `unitBox1D`.

## Main declarations

All public declarations below live in `namespace Papers.«arxiv-2503.23516»`:
- **Space-discrete weak formulation & Lemma 3.1**: `SolvesSpaceDiscreteWeak`,
  `solvesSpaceDiscreteWeak_def`, `spaceDiscrete_energy_law`, `spaceDiscrete_mass_conservation`.
- **Box domain and witnesses**: `unitBox1D`, `unitBox1D_def`, `instIsFiniteMeasureUnitBox1D`,
  `spaceDiscrete_const_witness`, `spaceDiscrete_sigma_fail_witness`.

## Source correspondence

`ME_GTCNSS.tex` (`arXiv:2503.23516`):
- **Section 3.1 (`\label{eq:weaksystem}`, lines 333--351; `\label{eq:energylawdiscrtespace}`,
  lines 354--366)**: `SolvesSpaceDiscreteWeak`, `spaceDiscrete_energy_law`,
  `spaceDiscrete_mass_conservation`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Sobolev.PoincareQuotient TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2503_23516

private theorem hasDerivAt_clm_bilinear {E₁ E₂ G : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] G) {f : ℝ → E₁} {g : ℝ → E₂} {f' : E₁} {g' : E₂} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ B (f s) (g s)) (B (f t) g' + B f' (g t)) t := by
  have hfd := B.hasFDerivAt_of_bilinear hf.hasFDerivAt hg.hasFDerivAt
  simpa using hfd.hasDerivAt

/-! ### Space-discrete weak formulation, energy law, and mass conservation -/

section SpaceDiscreteWeak

variable {F : Type*} [MeasurableSpace F] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [OpensMeasurableSpace F] {mu : Measure F} [mu.IsAddHaarMeasure] {Omega : Opens F}

/-- Continuous-in-time, space-discrete finite-element weak formulation (`\label{eq:weaksystem}`)
for `(φ, μ, σ) : ℝ → Phi_h × M_h × Sigma_h` over time set `I`, with `φt` giving the time
derivative of `φ`. -/
def SolvesSpaceDiscreteWeak (h0 β g2 g0 lam M : ℝ)
    (Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2))
    (I : Set ℝ) (φ φt : ℝ → Phi_h) (μ : ℝ → M_h) (σ : ℝ → Sigma_h) : Prop :=
  ∀ t ∈ I,
    HasDerivAt φ (φt t) t ∧
    (∀ μbar : M_h,
      l2Inner (φt t : W1p mu Omega 2) μbar + M * l2GradInner (μ t : W1p mu Omega 2) μbar = 0) ∧
    (∀ φbar : Phi_h,
      β * ∫ x in (Omega : Set F),
          f0Deriv h0 (W1p.value (φ t : W1p mu Omega 2) x) *
            W1p.value (φbar : W1p mu Omega 2) x ∂mu +
        (1 / 2 : ℝ) * ∫ x in (Omega : Set F),
          gCoeffDeriv g2 (W1p.value (φ t : W1p mu Omega 2) x) *
            ‖W1p.gradient (φ t : W1p mu Omega 2) x‖ ^ 2 *
            W1p.value (φbar : W1p mu Omega 2) x ∂mu +
        ∫ x in (Omega : Set F),
          gCoeff g2 g0 (W1p.value (φ t : W1p mu Omega 2) x) *
            ⟪W1p.gradient (φ t : W1p mu Omega 2) x,
              W1p.gradient (φbar : W1p mu Omega 2) x⟫_ℝ ∂mu +
        lam * l2GradInner (σ t : W1p mu Omega 2) φbar =
      l2Inner (μ t : W1p mu Omega 2) φbar) ∧
    (∀ σbar : Sigma_h,
      l2Inner (σ t : W1p mu Omega 2) σbar = l2GradInner (φ t : W1p mu Omega 2) σbar)

/-- Definitional unfolding of `SolvesSpaceDiscreteWeak`. -/
theorem solvesSpaceDiscreteWeak_def (h0 β g2 g0 lam M : ℝ)
    (Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2))
    (I : Set ℝ) (φ φt : ℝ → Phi_h) (μ : ℝ → M_h) (σ : ℝ → Sigma_h) :
    SolvesSpaceDiscreteWeak h0 β g2 g0 lam M Phi_h M_h Sigma_h I φ φt μ σ ↔
      ∀ t ∈ I,
        HasDerivAt φ (φt t) t ∧
        (∀ μbar : M_h,
          l2Inner (φt t : W1p mu Omega 2) μbar + M * l2GradInner (μ t : W1p mu Omega 2) μbar = 0) ∧
        (∀ φbar : Phi_h,
          β * ∫ x in (Omega : Set F),
              f0Deriv h0 (W1p.value (φ t : W1p mu Omega 2) x) *
                W1p.value (φbar : W1p mu Omega 2) x ∂mu +
            (1 / 2 : ℝ) * ∫ x in (Omega : Set F),
              gCoeffDeriv g2 (W1p.value (φ t : W1p mu Omega 2) x) *
                ‖W1p.gradient (φ t : W1p mu Omega 2) x‖ ^ 2 *
                W1p.value (φbar : W1p mu Omega 2) x ∂mu +
            ∫ x in (Omega : Set F),
              gCoeff g2 g0 (W1p.value (φ t : W1p mu Omega 2) x) *
                ⟪W1p.gradient (φ t : W1p mu Omega 2) x,
                  W1p.gradient (φbar : W1p mu Omega 2) x⟫_ℝ ∂mu +
            lam * l2GradInner (σ t : W1p mu Omega 2) φbar =
          l2Inner (μ t : W1p mu Omega 2) φbar) ∧
        (∀ σbar : Sigma_h,
          l2Inner (σ t : W1p mu Omega 2) σbar = l2GradInner (φ t : W1p mu Omega 2) σbar) :=
  Iff.rfl

section Laws

variable [IsFiniteMeasure (mu.restrict (Omega : Set F))]

private lemma hasDerivAt_f0_integral {h0 : ℝ} {Phi_h : Submodule ℝ (W1p mu Omega 2)}
    [FiniteDimensional ℝ Phi_h]
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    {φ φt : ℝ → Phi_h} {t : ℝ} (hφ : HasDerivAt φ (φt t) t) :
    HasDerivAt (fun s ↦ ∫ x in (Omega : Set F), f0 h0 (W1p.value (φ s : W1p mu Omega 2) x) ∂mu)
      (∫ x in (Omega : Set F),
        f0Deriv h0 (W1p.value (φ t : W1p mu Omega 2) x) *
          W1p.value (φt t : W1p mu Omega 2) x ∂mu) t := by
  let mul := mulInfL mu Omega
  let u : ℝ → Lp ℝ ∞ (mu.restrict (Omega : Set F)) := fun s ↦ valInfL hPhi (φ s)
  let u' : Lp ℝ ∞ (mu.restrict (Omega : Set F)) := valInfL hPhi (φt t)
  have hu : HasDerivAt u u' t := (valInfL hPhi).hasFDerivAt.comp_hasDerivAt t hφ
  let u2 : ℝ → Lp ℝ ∞ (mu.restrict (Omega : Set F)) := fun s ↦ mul (u s) (u s)
  let u2' : Lp ℝ ∞ (mu.restrict (Omega : Set F)) := (2 : ℝ) • mul (u t) u'
  have hu2 : HasDerivAt u2 u2' t := by
    have h := hasDerivAt_clm_bilinear mul hu hu
    refine h.congr_deriv ?_
    rw [mulInfL_comm mu Omega u' (u t), ← two_smul ℝ (mul (u t) u')]
  let u4 : ℝ → Lp ℝ ∞ (mu.restrict (Omega : Set F)) := fun s ↦ mul (u2 s) (u2 s)
  let u4' : Lp ℝ ∞ (mu.restrict (Omega : Set F)) := (4 : ℝ) • mul (mul (u2 t) (u t)) u'
  have hu4 : HasDerivAt u4 u4' t := by
    have h := hasDerivAt_clm_bilinear mul hu2 hu2
    refine h.congr_deriv ?_
    have hterm1 : mul (u2 t) u2' = (2 : ℝ) • mul (mul (u2 t) (u t)) u' := by
      simp only [u2', map_smul]
      exact congrArg ((2 : ℝ) • ·) (mulInfL_assoc mu Omega (u2 t) (u t) u').symm
    have hterm2 : mul u2' (u2 t) = (2 : ℝ) • mul (mul (u2 t) (u t)) u' := by
      have hsmul : mul u2' (u2 t) = (2 : ℝ) • mul (mul (u t) u') (u2 t) := by
        simp only [u2', map_smul, smul_apply]
      rw [hsmul]
      change (2 : ℝ) • mulInfL mu Omega (mulInfL mu Omega (u t) u') (u2 t) =
        (2 : ℝ) • mulInfL mu Omega (mulInfL mu Omega (u2 t) (u t)) u'
      rw [mulInfL_comm mu Omega (mulInfL mu Omega (u t) u') (u2 t),
        ← mulInfL_assoc mu Omega (u2 t) (u t) u']
    rw [hterm1, hterm2, ← add_smul]
    dsimp only [u4']
    norm_num
  let u6 : ℝ → Lp ℝ ∞ (mu.restrict (Omega : Set F)) := fun s ↦ mul (u2 s) (u4 s)
  let u6' : Lp ℝ ∞ (mu.restrict (Omega : Set F)) := (6 : ℝ) • mul (mul (u4 t) (u t)) u'
  have hu6 : HasDerivAt u6 u6' t := by
    have h := hasDerivAt_clm_bilinear mul hu2 hu4
    refine h.congr_deriv ?_
    have hterm1 : mul (u2 t) u4' = (4 : ℝ) • mul (mul (u4 t) (u t)) u' := by
      simp only [u4', map_smul, u4]
      exact congrArg ((4 : ℝ) • ·) <|
        (mulInfL_assoc mu Omega (u2 t) (mul (u2 t) (u t)) u').symm.trans
          (congrArg (fun z ↦ mulInfL mu Omega z u')
            (mulInfL_assoc mu Omega (u2 t) (u2 t) (u t)).symm)
    have hterm2 : mul u2' (u4 t) = (2 : ℝ) • mul (mul (u4 t) (u t)) u' := by
      have hsmul : mul u2' (u4 t) = (2 : ℝ) • mul (mul (u t) u') (u4 t) := by
        simp only [u2', map_smul, smul_apply]
      rw [hsmul]
      change (2 : ℝ) • mulInfL mu Omega (mulInfL mu Omega (u t) u') (u4 t) =
        (2 : ℝ) • mulInfL mu Omega (mulInfL mu Omega (u4 t) (u t)) u'
      rw [mulInfL_comm mu Omega (mulInfL mu Omega (u t) u') (u4 t),
        ← mulInfL_assoc mu Omega (u4 t) (u t) u']
    rw [hterm1, hterm2, ← add_smul]
    dsimp only [u6']
    norm_num
  let c_h0 : Lp ℝ ∞ (mu.restrict (Omega : Set F)) := Lp.const ∞ (mu.restrict (Omega : Set F)) h0
  let f0Lp : ℝ → Lp ℝ ∞ (mu.restrict (Omega : Set F)) :=
    fun s ↦ u6 s + (h0 - 2) • u4 s + (1 - 2 * h0) • u2 s + c_h0
  let f0Lp' : Lp ℝ ∞ (mu.restrict (Omega : Set F)) :=
    u6' + (h0 - 2) • u4' + (1 - 2 * h0) • u2'
  have hf0Lp : HasDerivAt f0Lp f0Lp' t := by
    refine (((hu6.add (hu4.const_smul (h0 - 2))).add (hu2.const_smul (1 - 2 * h0))).add
      (hasDerivAt_const t c_h0)).congr_deriv ?_
    dsimp only [f0Lp']
    rw [add_zero]
  have hf0L1 : HasDerivAt (fun s ↦ valToL1L mu Omega (f0Lp s)) (valToL1L mu Omega f0Lp') t :=
    (valToL1L mu Omega).hasFDerivAt.comp_hasDerivAt t hf0Lp
  refine hasDerivAt_setIntegral_of_ae_l1 hf0L1 ?_ ?_
  · intro s
    have h_u := coeFn_valInfL_ae hPhi (φ s)
    have h_u2 := coeFn_mulInfL_ae mu Omega (u s) (u s)
    have h_u4 := coeFn_mulInfL_ae mu Omega (u2 s) (u2 s)
    have h_u6 := coeFn_mulInfL_ae mu Omega (u2 s) (u4 s)
    have h_c : (c_h0 : F → ℝ) =ᵐ[mu.restrict (Omega : Set F)] fun _ ↦ h0 :=
      Lp.coeFn_const ∞ (mu.restrict (Omega : Set F)) h0
    filter_upwards [coeFn_valToL1L_ae mu Omega (f0Lp s),
      Lp.coeFn_add (u6 s + (h0 - 2) • u4 s + (1 - 2 * h0) • u2 s) c_h0,
      Lp.coeFn_add (u6 s + (h0 - 2) • u4 s) ((1 - 2 * h0) • u2 s),
      Lp.coeFn_add (u6 s) ((h0 - 2) • u4 s),
      Lp.coeFn_smul (h0 - 2) (u4 s), Lp.coeFn_smul (1 - 2 * h0) (u2 s),
      h_u, h_u2, h_u4, h_u6, h_c]
      with x hto1 ha1 ha2 ha3 hs4 hs2 hu_x hu2_x hu4_x hu6_x hc_x
    rw [hto1]
    change (u6 s + (h0 - 2) • u4 s + (1 - 2 * h0) • u2 s + c_h0) x = _
    rw [ha1, Pi.add_apply, ha2, Pi.add_apply, ha3, Pi.add_apply, hs4, hs2,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hu6_x, hu4_x, hu2_x, hu_x, hc_x,
      f0_expanded]
    ring
  · have h_u := coeFn_valInfL_ae hPhi (φ t)
    have h_u' := coeFn_valInfL_ae hPhi (φt t)
    have h_u2 := coeFn_mulInfL_ae mu Omega (u t) (u t)
    have h_u4 := coeFn_mulInfL_ae mu Omega (u2 t) (u2 t)
    have h_m1 := coeFn_mulInfL_ae mu Omega (u t) u'
    have h_m2 := coeFn_mulInfL_ae mu Omega (mul (u2 t) (u t)) u'
    have h_m2a := coeFn_mulInfL_ae mu Omega (u2 t) (u t)
    have h_m4 := coeFn_mulInfL_ae mu Omega (mul (u4 t) (u t)) u'
    have h_m4a := coeFn_mulInfL_ae mu Omega (u4 t) (u t)
    filter_upwards [coeFn_valToL1L_ae mu Omega f0Lp',
      Lp.coeFn_add (u6' + (h0 - 2) • u4') ((1 - 2 * h0) • u2'),
      Lp.coeFn_add u6' ((h0 - 2) • u4'),
      Lp.coeFn_smul (h0 - 2) u4', Lp.coeFn_smul (1 - 2 * h0) u2',
      Lp.coeFn_smul (6 : ℝ) (mul (mul (u4 t) (u t)) u'),
      Lp.coeFn_smul (4 : ℝ) (mul (mul (u2 t) (u t)) u'),
      Lp.coeFn_smul (2 : ℝ) (mul (u t) u'),
      h_u, h_u', h_u2, h_u4, h_m1, h_m2, h_m2a, h_m4, h_m4a]
      with x hto1 ha1 ha2 hs4 hs2 hs6' hs4' hs2' hu_x hu'_x hu2_x hu4_x hm1 hm2 hm2a hm4 hm4a
    rw [hto1]
    change (u6' + (h0 - 2) • u4' + (1 - 2 * h0) • u2') x = _
    rw [ha1, Pi.add_apply, ha2, Pi.add_apply, hs4, hs2, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
    change u6' x + (h0 - 2) * u4' x + (1 - 2 * h0) * u2' x = _
    rw [hs6', hs4', hs2', Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, hm4, hm4a, hm2, hm2a, hm1, hu4_x, hu2_x, hu_x, hu'_x, f0Deriv_expanded]
    ring

private lemma hasDerivAt_gradEnergy_integral {g2 g0 : ℝ} {Phi_h : Submodule ℝ (W1p mu Omega 2)}
    [FiniteDimensional ℝ Phi_h]
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    {φ φt : ℝ → Phi_h} {t : ℝ} (hφ : HasDerivAt φ (φt t) t) :
    HasDerivAt
      (fun s ↦ (1 / 2 : ℝ) * ∫ x in (Omega : Set F),
        gCoeff g2 g0 (W1p.value (φ s : W1p mu Omega 2) x) *
          ‖W1p.gradient (φ s : W1p mu Omega 2) x‖ ^ 2 ∂mu)
      ((1 / 2 : ℝ) * ∫ x in (Omega : Set F),
          gCoeffDeriv g2 (W1p.value (φ t : W1p mu Omega 2) x) *
            ‖W1p.gradient (φ t : W1p mu Omega 2) x‖ ^ 2 *
            W1p.value (φt t : W1p mu Omega 2) x ∂mu +
        ∫ x in (Omega : Set F),
          gCoeff g2 g0 (W1p.value (φ t : W1p mu Omega 2) x) *
            ⟪W1p.gradient (φ t : W1p mu Omega 2) x,
              W1p.gradient (φt t : W1p mu Omega 2) x⟫_ℝ ∂mu) t := by
  let mul := mulInfL mu Omega
  let u : ℝ → Lp ℝ ∞ (mu.restrict (Omega : Set F)) := fun s ↦ valInfL hPhi (φ s)
  let u' : Lp ℝ ∞ (mu.restrict (Omega : Set F)) := valInfL hPhi (φt t)
  have hu : HasDerivAt u u' t := (valInfL hPhi).hasFDerivAt.comp_hasDerivAt t hφ
  let u2 : ℝ → Lp ℝ ∞ (mu.restrict (Omega : Set F)) := fun s ↦ mul (u s) (u s)
  let u2' : Lp ℝ ∞ (mu.restrict (Omega : Set F)) := (2 : ℝ) • mul (u t) u'
  have hu2 : HasDerivAt u2 u2' t := by
    have h := hasDerivAt_clm_bilinear mul hu hu
    refine h.congr_deriv ?_
    rw [mulInfL_comm mu Omega u' (u t), ← two_smul ℝ (mul (u t) u')]
  let c_g0 : Lp ℝ ∞ (mu.restrict (Omega : Set F)) := Lp.const ∞ (mu.restrict (Omega : Set F)) g0
  let gLp : ℝ → Lp ℝ ∞ (mu.restrict (Omega : Set F)) := fun s ↦ g2 • u2 s + c_g0
  let gLp' : Lp ℝ ∞ (mu.restrict (Omega : Set F)) := g2 • u2'
  have hgLp : HasDerivAt gLp gLp' t := by
    refine ((hu2.const_smul g2).add (hasDerivAt_const t c_g0)).congr_deriv ?_
    dsimp only [gLp']
    rw [add_zero]
  let gradL : Phi_h →L[ℝ] Lp F 2 (mu.restrict (Omega : Set F)) :=
    (W1p.gradientL (mu := mu) (Omega := Omega) (p := 2)).comp Phi_h.subtypeL
  let g : ℝ → Lp F 2 (mu.restrict (Omega : Set F)) := fun s ↦ gradL (φ s)
  let g' : Lp F 2 (mu.restrict (Omega : Set F)) := gradL (φt t)
  have hg : HasDerivAt g g' t := gradL.hasFDerivAt.comp_hasDerivAt t hφ
  let ip := innerTwoOneL mu Omega
  let gradSq : ℝ → Lp ℝ 1 (mu.restrict (Omega : Set F)) := fun s ↦ ip (g s) (g s)
  let gradSq' : Lp ℝ 1 (mu.restrict (Omega : Set F)) := (2 : ℝ) • ip (g t) g'
  have hgradSq : HasDerivAt gradSq gradSq' t := by
    have h := hasDerivAt_clm_bilinear ip hg hg
    refine h.congr_deriv ?_
    rw [innerTwoOneL_comm mu Omega g' (g t), ← two_smul ℝ (ip (g t) g')]
  let prodLp : ℝ → Lp ℝ 1 (mu.restrict (Omega : Set F)) :=
    fun s ↦ mulInfOneL mu Omega (gLp s) (gradSq s)
  let prodLp' : Lp ℝ 1 (mu.restrict (Omega : Set F)) :=
    mulInfOneL mu Omega (gLp t) gradSq' + mulInfOneL mu Omega gLp' (gradSq t)
  have hprod : HasDerivAt prodLp prodLp' t :=
    hasDerivAt_clm_bilinear (mulInfOneL mu Omega) hgLp hgradSq
  have hint_deriv : HasDerivAt
      (fun s ↦ ∫ x in (Omega : Set F),
        gCoeff g2 g0 (W1p.value (φ s : W1p mu Omega 2) x) *
          ‖W1p.gradient (φ s : W1p mu Omega 2) x‖ ^ 2 ∂mu)
      (∫ x in (Omega : Set F),
        (gCoeff g2 g0 (W1p.value (φ t : W1p mu Omega 2) x) *
            (2 * ⟪W1p.gradient (φ t : W1p mu Omega 2) x,
              W1p.gradient (φt t : W1p mu Omega 2) x⟫_ℝ) +
          gCoeffDeriv g2 (W1p.value (φ t : W1p mu Omega 2) x) *
            ‖W1p.gradient (φ t : W1p mu Omega 2) x‖ ^ 2 *
            W1p.value (φt t : W1p mu Omega 2) x) ∂mu) t := by
    refine hasDerivAt_setIntegral_of_ae_l1 hprod ?_ ?_
    · intro s
      have h_u := coeFn_valInfL_ae hPhi (φ s)
      have h_u2 := coeFn_mulInfL_ae mu Omega (u s) (u s)
      have h_c : (c_g0 : F → ℝ) =ᵐ[mu.restrict (Omega : Set F)] fun _ ↦ g0 :=
        Lp.coeFn_const ∞ (mu.restrict (Omega : Set F)) g0
      have hg_s : g s = W1p.gradient (φ s : W1p mu Omega 2) := by
        dsimp only [g, gradL]
        rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, W1p.gradientL_apply]
      filter_upwards [coeFn_mulInfOneL_ae mu Omega (gLp s) (gradSq s),
        Lp.coeFn_add (g2 • u2 s) c_g0, Lp.coeFn_smul g2 (u2 s),
        coeFn_innerTwoOneL_ae mu Omega (g s) (g s), h_u, h_u2, h_c]
        with x hmo ha hs hg2x hu_x hu2_x hc_x
      rw [hmo]
      change (g2 • u2 s + c_g0) x * (gradSq s) x = _
      rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hu2_x, hu_x, hc_x, hg2x,
        real_inner_self_eq_norm_sq, gCoeff_def, hg_s]
      ring
    · have h_u := coeFn_valInfL_ae hPhi (φ t)
      have h_u' := coeFn_valInfL_ae hPhi (φt t)
      have h_u2 := coeFn_mulInfL_ae mu Omega (u t) (u t)
      have h_m1 := coeFn_mulInfL_ae mu Omega (u t) u'
      have h_c : (c_g0 : F → ℝ) =ᵐ[mu.restrict (Omega : Set F)] fun _ ↦ g0 :=
        Lp.coeFn_const ∞ (mu.restrict (Omega : Set F)) g0
      have hg_t : g t = W1p.gradient (φ t : W1p mu Omega 2) := by
        dsimp only [g, gradL]
        rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, W1p.gradientL_apply]
      have hg' : g' = W1p.gradient (φt t : W1p mu Omega 2) := by
        dsimp only [g', gradL]
        rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, W1p.gradientL_apply]
      filter_upwards [Lp.coeFn_add (mulInfOneL mu Omega (gLp t) gradSq')
          (mulInfOneL mu Omega gLp' (gradSq t)),
        coeFn_mulInfOneL_ae mu Omega (gLp t) gradSq',
        coeFn_mulInfOneL_ae mu Omega gLp' (gradSq t),
        Lp.coeFn_add (g2 • u2 t) c_g0, Lp.coeFn_smul g2 (u2 t),
        Lp.coeFn_smul g2 u2', Lp.coeFn_smul (2 : ℝ) (mul (u t) u'),
        Lp.coeFn_smul (2 : ℝ) (ip (g t) g'),
        coeFn_innerTwoOneL_ae mu Omega (g t) g',
        coeFn_innerTwoOneL_ae mu Omega (g t) (g t),
        h_u, h_u', h_u2, h_m1, h_c]
        with x hadd hm_1 hm_2 ha_g hs_g hs_g' hs_u2' hs_ip hip_1 hip_2 hu_x hu'_x hu2_x hm1 hc_x
      change (mulInfOneL mu Omega (gLp t) gradSq' + mulInfOneL mu Omega gLp' (gradSq t)) x = _
      rw [hadd, Pi.add_apply, hm_1, hm_2]
      change (g2 • u2 t + c_g0) x * gradSq' x + (g2 • u2') x * (gradSq t) x = _
      rw [ha_g, Pi.add_apply, hs_g, hs_g', Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        hs_u2', hs_ip, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hip_1, hip_2,
        real_inner_self_eq_norm_sq, hm1, hu2_x, hu_x, hu'_x, hc_x, gCoeff_def, gCoeffDeriv_def,
        hg_t, hg']
      ring
  have hscaled := hint_deriv.const_mul (1 / 2 : ℝ)
  have hint1 : Integrable (fun x ↦ gCoeff g2 g0 (W1p.value (φ t : W1p mu Omega 2) x) *
      (2 * ⟪W1p.gradient (φ t : W1p mu Omega 2) x, W1p.gradient (φt t : W1p mu Omega 2) x⟫_ℝ))
      (mu.restrict (Omega : Set F)) := by
    have h0 := (integrable_gCoeff_mul_inner_gradient g2 g0 (hPhi _ (φ t).2)
      (φ t : W1p mu Omega 2) (φt t : W1p mu Omega 2)).const_mul 2
    refine h0.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    ring
  have hint2 : Integrable (fun x ↦ gCoeffDeriv g2 (W1p.value (φ t : W1p mu Omega 2) x) *
      ‖W1p.gradient (φ t : W1p mu Omega 2) x‖ ^ 2 * W1p.value (φt t : W1p mu Omega 2) x)
      (mu.restrict (Omega : Set F)) :=
    integrable_gCoeffDeriv_mul_norm_gradient_sq_mul g2 (hPhi _ (φ t).2)
      (φ t : W1p mu Omega 2) (hPhi _ (φt t).2)
  refine hscaled.congr_deriv ?_
  rw [integral_add hint1 hint2]
  have h1 : ∫ x in (Omega : Set F), gCoeff g2 g0 (W1p.value (φ t : W1p mu Omega 2) x) *
      (2 * ⟪W1p.gradient (φ t : W1p mu Omega 2) x, W1p.gradient (φt t : W1p mu Omega 2) x⟫_ℝ) ∂mu =
      2 * ∫ x in (Omega : Set F), gCoeff g2 g0 (W1p.value (φ t : W1p mu Omega 2) x) *
        ⟪W1p.gradient (φ t : W1p mu Omega 2) x,
          W1p.gradient (φt t : W1p mu Omega 2) x⟫_ℝ ∂mu := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  rw [h1]
  ring

/-- **Space-discrete energy dissipation law** (`\label{eq:energylawdiscrtespace}`):
any continuous-in-time solution `(φ, μ, σ)` of `SolvesSpaceDiscreteWeak` on an open time interval
`I` with `Phi_h ⊆ L^∞(Ω)` and `HasDerivAt σ σt t` satisfies
`(d/dt) E_h(φ(t), σ(t)) + M ‖∇μ(t)‖_{L²(Ω)}² = 0` at `t ∈ I`. -/
theorem spaceDiscrete_energy_law {h0 β g2 g0 lam M : ℝ}
    {Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2)} [FiniteDimensional ℝ Phi_h]
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    {I : Set ℝ} (hI : IsOpen I) {φ φt : ℝ → Phi_h} {μ : ℝ → M_h} {σ : ℝ → Sigma_h}
    (hsol : SolvesSpaceDiscreteWeak h0 β g2 g0 lam M Phi_h M_h Sigma_h I φ φt μ σ)
    {t : ℝ} (ht : t ∈ I) {σt : Sigma_h} (hσ : HasDerivAt σ σt t) :
    HasDerivAt (fun s ↦ freeEnergyW1p h0 β g2 g0 lam mu Omega (φ s) (σ s))
        (-M * ‖W1p.gradient (μ t : W1p mu Omega 2)‖ ^ 2) t ∧
      deriv (fun s ↦ freeEnergyW1p h0 β g2 g0 lam mu Omega (φ s) (σ s)) t +
        M * ‖W1p.gradient (μ t : W1p mu Omega 2)‖ ^ 2 = 0 := by
  obtain ⟨hφ, hEq1, hEq2, _⟩ := hsol t ht
  have hE_split : (fun s ↦ freeEnergyW1p h0 β g2 g0 lam mu Omega (φ s) (σ s)) =
      fun s ↦ β * ∫ x in (Omega : Set F), f0 h0 (W1p.value (φ s : W1p mu Omega 2) x) ∂mu +
        (1 / 2 : ℝ) * ∫ x in (Omega : Set F),
          gCoeff g2 g0 (W1p.value (φ s : W1p mu Omega 2) x) *
            ‖W1p.gradient (φ s : W1p mu Omega 2) x‖ ^ 2 ∂mu +
        (lam / 2) * ∫ x in (Omega : Set F), (W1p.value (σ s : W1p mu Omega 2) x) ^ 2 ∂mu := by
    ext s
    rw [freeEnergyW1p_def]
    simp_rw [energyDensity_def]
    have hf := (integrable_f0_value h0 (hPhi _ (φ s).2)).const_mul β
    have hg : Integrable (fun x ↦ (1 / 2 : ℝ) * gCoeff g2 g0 (W1p.value (φ s : W1p mu Omega 2) x) *
        ‖W1p.gradient (φ s : W1p mu Omega 2) x‖ ^ 2) (mu.restrict (Omega : Set F)) := by
      simpa only [mul_assoc] using
        (integrable_gCoeff_mul_norm_gradient_sq g2 g0 (hPhi _ (φ s).2)
          (φ s : W1p mu Omega 2)).const_mul (1 / 2 : ℝ)
    have hs : Integrable (fun x ↦ (lam / 2) * (W1p.value (σ s : W1p mu Omega 2) x) ^ 2)
        (mu.restrict (Omega : Set F)) := by
      have h2 : Integrable (fun x ↦ W1p.value (σ s : W1p mu Omega 2) x *
          W1p.value (σ s : W1p mu Omega 2) x) (mu.restrict (Omega : Set F)) :=
        (Lp.memLp (W1p.value (σ s : W1p mu Omega 2))).integrable_mul
          (Lp.memLp (W1p.value (σ s : W1p mu Omega 2)))
      simpa [sq] using h2.const_mul (lam / 2)
    rw [integral_add (hf.fun_add hg) hs, integral_add hf hg, integral_const_mul, integral_const_mul]
    have hmul : ∫ x in (Omega : Set F),
        (1 / 2 : ℝ) * gCoeff g2 g0 (W1p.value (φ s : W1p mu Omega 2) x) *
          ‖W1p.gradient (φ s : W1p mu Omega 2) x‖ ^ 2 ∂mu =
        (1 / 2 : ℝ) * ∫ x in (Omega : Set F),
          gCoeff g2 g0 (W1p.value (φ s : W1p mu Omega 2) x) *
            ‖W1p.gradient (φ s : W1p mu Omega 2) x‖ ^ 2 ∂mu := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
    rw [hmul]
  have h1 := (hasDerivAt_f0_integral (h0 := h0) hPhi hφ).const_mul β
  have h2 := hasDerivAt_gradEnergy_integral (g2 := g2) (g0 := g0) hPhi hφ
  let valSigL : Sigma_h →L[ℝ] Lp ℝ 2 (mu.restrict (Omega : Set F)) :=
    (W1p.valueL (mu := mu) (Omega := Omega) (p := 2)).comp Sigma_h.subtypeL
  have hvalSig_eq : (⇑valSigL ∘ σ) = fun s ↦ W1p.value (σ s : W1p mu Omega 2) := by
    funext s
    simp only [Function.comp_apply, valSigL, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, W1p.valueL_apply]
  have hvalSig : HasDerivAt (fun s ↦ W1p.value (σ s : W1p mu Omega 2))
      (W1p.value (σt : W1p mu Omega 2)) t := by
    have h := valSigL.hasFDerivAt.comp_hasDerivAt t hσ
    rw [hvalSig_eq] at h
    simpa only [valSigL, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      W1p.valueL_apply] using h
  have h3_norm : HasDerivAt (fun s ↦ ‖W1p.value (σ s : W1p mu Omega 2)‖ ^ 2)
      (2 * ⟪W1p.value (σ t : W1p mu Omega 2), W1p.value (σt : W1p mu Omega 2)⟫_ℝ) t :=
    hvalSig.norm_sq
  have h3 : HasDerivAt
      (fun s ↦ (lam / 2) * ∫ x in (Omega : Set F), (W1p.value (σ s : W1p mu Omega 2) x) ^ 2 ∂mu)
      (lam * l2Inner (σ t : W1p mu Omega 2) (σt : W1p mu Omega 2)) t := by
    simp_rw [integral_value_sq_eq_norm_value_sq]
    refine (h3_norm.const_mul (lam / 2)).congr_deriv ?_
    rw [l2Inner_eq_inner]
    ring
  have hσ_lhs : HasDerivAt (fun s ↦ l2Inner (σ s : W1p mu Omega 2) (σ t : W1p mu Omega 2))
      (l2Inner (σt : W1p mu Omega 2) (σ t : W1p mu Omega 2)) t := by
    let ℓ : Sigma_h →L[ℝ] ℝ :=
      (innerSL ℝ (W1p.value (σ t : W1p mu Omega 2))).comp valSigL
    have heq : (fun s ↦ l2Inner (σ s : W1p mu Omega 2) (σ t : W1p mu Omega 2)) =
        fun s ↦ ℓ (σ s) := by
      ext s
      simp only [ℓ, ContinuousLinearMap.comp_apply, innerSL_apply_apply, valSigL,
        Submodule.subtypeL_apply, W1p.valueL_apply, l2Inner_eq_inner, real_inner_comm]
    rw [heq, show l2Inner (σt : W1p mu Omega 2) (σ t : W1p mu Omega 2) = ℓ σt by
      simp only [ℓ, ContinuousLinearMap.comp_apply, innerSL_apply_apply, valSigL,
        Submodule.subtypeL_apply, W1p.valueL_apply, l2Inner_eq_inner, real_inner_comm]]
    exact ℓ.hasFDerivAt.comp_hasDerivAt t hσ
  have hφ_rhs : HasDerivAt (fun s ↦ l2GradInner (φ s : W1p mu Omega 2) (σ t : W1p mu Omega 2))
      (l2GradInner (φt t : W1p mu Omega 2) (σ t : W1p mu Omega 2)) t := by
    let ℓ : Phi_h →L[ℝ] ℝ :=
      (innerSL ℝ (W1p.gradient (σ t : W1p mu Omega 2))).comp
        ((W1p.gradientL (mu := mu) (Omega := Omega) (p := 2)).comp Phi_h.subtypeL)
    have heq : (fun s ↦ l2GradInner (φ s : W1p mu Omega 2) (σ t : W1p mu Omega 2)) =
        fun s ↦ ℓ (φ s) := by
      ext s
      simp only [ℓ, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        Submodule.subtypeL_apply, W1p.gradientL_apply, l2GradInner_eq_inner, real_inner_comm]
    rw [heq, show l2GradInner (φt t : W1p mu Omega 2) (σ t : W1p mu Omega 2) = ℓ (φt t) by
      simp only [ℓ, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        Submodule.subtypeL_apply, W1p.gradientL_apply, l2GradInner_eq_inner, real_inner_comm]]
    exact ℓ.hasFDerivAt.comp_hasDerivAt t hφ
  have hev : (fun s ↦ l2Inner (σ s : W1p mu Omega 2) (σ t : W1p mu Omega 2)) =ᶠ[𝓝 t]
      fun s ↦ l2GradInner (φ s : W1p mu Omega 2) (σ t : W1p mu Omega 2) := by
    filter_upwards [hI.mem_nhds ht] with s hs
    exact (hsol s hs).2.2.2 (σ t)
  have h_sig_dt : l2Inner (σ t : W1p mu Omega 2) (σt : W1p mu Omega 2) =
      l2GradInner (σ t : W1p mu Omega 2) (φt t : W1p mu Omega 2) := by
    rw [l2Inner_comm, l2GradInner_comm (σ t : W1p mu Omega 2)]
    exact hσ_lhs.unique (hφ_rhs.congr_of_eventuallyEq hev)
  have hsum := (h1.fun_add h2).fun_add h3
  rw [← hE_split] at hsum
  have hderiv_val :
      β * ∫ x in (Omega : Set F),
          f0Deriv h0 (W1p.value (φ t : W1p mu Omega 2) x) *
            W1p.value (φt t : W1p mu Omega 2) x ∂mu +
        ((1 / 2 : ℝ) * ∫ x in (Omega : Set F),
            gCoeffDeriv g2 (W1p.value (φ t : W1p mu Omega 2) x) *
              ‖W1p.gradient (φ t : W1p mu Omega 2) x‖ ^ 2 *
              W1p.value (φt t : W1p mu Omega 2) x ∂mu +
          ∫ x in (Omega : Set F),
            gCoeff g2 g0 (W1p.value (φ t : W1p mu Omega 2) x) *
              ⟪W1p.gradient (φ t : W1p mu Omega 2) x,
                W1p.gradient (φt t : W1p mu Omega 2) x⟫_ℝ ∂mu) +
        lam * l2Inner (σ t : W1p mu Omega 2) (σt : W1p mu Omega 2) =
      -M * ‖W1p.gradient (μ t : W1p mu Omega 2)‖ ^ 2 := by
    have htest2 := hEq2 (φt t)
    have htest1 := hEq1 (μ t)
    rw [l2Inner_comm (φt t : W1p mu Omega 2), l2GradInner_self_eq_norm_sq] at htest1
    rw [h_sig_dt]
    linarith
  have hmain := hsum.congr_deriv hderiv_val
  refine ⟨hmain, ?_⟩
  rw [hmain.deriv]
  ring

end Laws

end SpaceDiscreteWeak

section MassConservation

variable {F : Type*} [MeasurableSpace F] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [BorelSpace F] {mu : Measure F} [mu.IsAddHaarMeasure]
  {Omega : Opens F} [IsFiniteMeasure (mu.restrict (Omega : Set F))]

/-- **Space-discrete mass conservation**: if `W1p.const 1 ∈ M_h`, then every solution of
`SolvesSpaceDiscreteWeak` preserves total mass `∫_Ω φ(t) dμ` at every `t ∈ I`. -/
theorem spaceDiscrete_mass_conservation
    {h0 β g2 g0 lam M : ℝ} {Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2)}
    {I : Set ℝ} {φ φt : ℝ → Phi_h} {μ : ℝ → M_h} {σ : ℝ → Sigma_h}
    (hsol : SolvesSpaceDiscreteWeak h0 β g2 g0 lam M Phi_h M_h Sigma_h I φ φt μ σ)
    (hconst : (W1p.const 1 : W1p mu Omega 2) ∈ M_h) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ ∫ x in (Omega : Set F), W1p.value (φ s : W1p mu Omega 2) x ∂mu) 0 t ∧
      deriv (fun s ↦ ∫ x in (Omega : Set F),
        W1p.value (φ s : W1p mu Omega 2) x ∂mu) t = 0 := by
  obtain ⟨hφ, hEq1, -⟩ := hsol t ht
  let ℓ : Phi_h →L[ℝ] ℝ :=
    (innerSL ℝ (W1p.value (W1p.const 1 : W1p mu Omega 2))).comp
      ((W1p.valueL (mu := mu) (Omega := Omega) (p := 2)).comp Phi_h.subtypeL)
  have hint_eq (u : Phi_h) :
      ∫ x in (Omega : Set F), W1p.value (u : W1p mu Omega 2) x ∂mu = ℓ u := by
    have h1 := l2Inner_const_right (u : W1p mu Omega 2) 1
    rw [one_mul, l2Inner_eq_inner, real_inner_comm] at h1
    simpa only [ℓ, ContinuousLinearMap.comp_apply, innerSL_apply_apply, Submodule.subtypeL_apply,
      W1p.valueL_apply] using h1.symm
  have hderiv : HasDerivAt
      (fun s ↦ ∫ x in (Omega : Set F), W1p.value (φ s : W1p mu Omega 2) x ∂mu) (ℓ (φt t)) t := by
    simp_rw [hint_eq]
    exact ℓ.hasFDerivAt.comp_hasDerivAt t hφ
  have hzero : ℓ (φt t) = 0 := by
    have htest := hEq1 ⟨W1p.const 1, hconst⟩
    rw [l2GradInner_const_right, mul_zero, add_zero] at htest
    rw [← hint_eq]
    have h1 := l2Inner_const_right (φt t : W1p mu Omega 2) 1
    rw [one_mul] at h1
    rw [← h1]
    exact htest
  rw [hzero] at hderiv
  exact ⟨hderiv, hderiv.deriv⟩

end MassConservation

/-! ### Non-vacuity and separation witnesses on `polyhedronBox` -/

section Witnesses

/-- The open 1D unit box `(0, 1) ⊆ EuclideanSpace ℝ (Fin 1)` used in space-discrete witness
constructions. -/
def unitBox1D : Opens (EuclideanSpace ℝ (Fin 1)) :=
  polyhedronBox (fun _ ↦ 0) (fun _ ↦ 1)

/-- Definitional unfolding of `unitBox1D`. -/
theorem unitBox1D_def :
    unitBox1D = polyhedronBox (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) :=
  rfl

/-- Finite-measure instance on `unitBox1D = (0, 1) ⊆ EuclideanSpace ℝ (Fin 1)`. -/
instance instIsFiniteMeasureUnitBox1D :
    IsFiniteMeasure (volume.restrict (unitBox1D : Set (EuclideanSpace ℝ (Fin 1)))) :=
  isFiniteMeasure_restrict.2
    ((measure_mono subset_closure).trans_lt
      (isBounded_polyhedronBox _ _).isCompact_closure.measure_lt_top).ne

private lemma unitBox1D_constSubmodule_finiteDimensional :
    FiniteDimensional ℝ (constSubmodule volume unitBox1D 2) := by
  rw [constSubmodule_def]
  infer_instance

private lemma unitBox1D_constSubmodule_memLp_top
    (u : W1p volume unitBox1D 2) (hu : u ∈ constSubmodule volume unitBox1D 2) :
    MemLp (W1p.value u) ∞ (volume.restrict (unitBox1D : Set (EuclideanSpace ℝ (Fin 1)))) := by
  obtain ⟨c, rfl⟩ := (mem_constSubmodule_iff u).mp hu
  rw [W1p.value_const]
  have hc : (Lp.const 2 (volume.restrict (unitBox1D : Set (EuclideanSpace ℝ (Fin 1)))) c :
      EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[
      volume.restrict (unitBox1D : Set (EuclideanSpace ℝ (Fin 1)))] fun _ ↦ c :=
    Lp.coeFn_const 2 (volume.restrict (unitBox1D : Set (EuclideanSpace ℝ (Fin 1)))) c
  exact (memLp_top_const c).ae_eq hc.symm

private lemma unitBox1D_value_const_one_ae :
    ∀ᵐ x ∂volume.restrict (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))),
      W1p.value (W1p.const (mu := volume) (Omega := unitBox1D) (p := 2) 1) x = 1 := by
  rw [W1p.value_const]
  filter_upwards [Lp.coeFn_const 2
    (volume.restrict (unitBox1D : Set (EuclideanSpace ℝ (Fin 1)))) (1 : ℝ)] with x hx
  rw [hx, Function.const_apply]

private lemma unitBox1D_gradient_const_one_ae :
    ∀ᵐ x ∂volume.restrict (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))),
      W1p.gradient (W1p.const (mu := volume) (Omega := unitBox1D) (p := 2) 1) x = 0 := by
  rw [W1p.gradient_const]
  filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin 1)) 2
    (volume.restrict (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))))] with x hx
  rw [hx, Pi.zero_apply]

private lemma unitBox1D_const_one_hi1 (u : W1p volume unitBox1D 2) :
    ∫ x in (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))),
      f0Deriv 1 (W1p.value (W1p.const (mu := volume) (Omega := unitBox1D) (p := 2) 1) x) *
        W1p.value u x ∂volume = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [unitBox1D_value_const_one_ae] with x hx
  rw [hx, f0Deriv_one, zero_mul]
  rfl

private lemma unitBox1D_const_one_hi2 (u : W1p volume unitBox1D 2) :
    ∫ x in (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))),
      gCoeffDeriv 1 (W1p.value (W1p.const (mu := volume) (Omega := unitBox1D) (p := 2) 1) x) *
        ‖W1p.gradient (W1p.const (mu := volume) (Omega := unitBox1D) (p := 2) 1) x‖ ^ 2 *
        W1p.value u x ∂volume = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [unitBox1D_gradient_const_one_ae] with x hx
  rw [hx, norm_zero, zero_pow two_ne_zero, mul_zero, zero_mul]
  rfl

private lemma unitBox1D_const_one_hi3 (u : W1p volume unitBox1D 2) :
    ∫ x in (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))),
      gCoeff 1 1 (W1p.value (W1p.const (mu := volume) (Omega := unitBox1D) (p := 2) 1) x) *
        ⟪W1p.gradient (W1p.const (mu := volume) (Omega := unitBox1D) (p := 2) 1) x,
          W1p.gradient u x⟫_ℝ ∂volume = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [unitBox1D_gradient_const_one_ae] with x hx
  rw [hx, inner_zero_left, mul_zero]
  rfl

private lemma unitBox1D_const_one_eq2
    (φbar : constSubmodule volume unitBox1D 2) :
    1 * ∫ x in (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))),
        f0Deriv 1 (W1p.value (W1p.const (mu := volume) (Omega := unitBox1D) (p := 2) 1) x) *
          W1p.value (φbar : W1p volume unitBox1D 2) x ∂volume +
      (1 / 2 : ℝ) * ∫ x in (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))),
        gCoeffDeriv 1 (W1p.value (W1p.const (mu := volume) (Omega := unitBox1D) (p := 2) 1) x) *
          ‖W1p.gradient (W1p.const (mu := volume) (Omega := unitBox1D) (p := 2) 1) x‖ ^ 2 *
          W1p.value (φbar : W1p volume unitBox1D 2) x ∂volume +
      ∫ x in (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))),
        gCoeff 1 1 (W1p.value (W1p.const (mu := volume) (Omega := unitBox1D) (p := 2) 1) x) *
          ⟪W1p.gradient (W1p.const (mu := volume) (Omega := unitBox1D) (p := 2) 1) x,
            W1p.gradient (φbar : W1p volume unitBox1D 2) x⟫_ℝ ∂volume +
      1 * l2GradInner (0 : W1p volume unitBox1D 2) φbar =
      l2Inner (0 : W1p volume unitBox1D 2) φbar := by
  rw [unitBox1D_const_one_hi1, unitBox1D_const_one_hi2, unitBox1D_const_one_hi3,
    l2GradInner_zero_left, l2Inner_zero_left]
  norm_num

private lemma unitBox1D_const_solves :
    SolvesSpaceDiscreteWeak 1 1 1 1 1 1
      (constSubmodule volume unitBox1D 2)
      (constSubmodule volume unitBox1D 2)
      (constSubmodule volume unitBox1D 2)
      Set.univ
      (fun _ ↦ ⟨W1p.const 1, const_mem_constSubmodule 1⟩) 0 0 0 := by
  intro t _
  have hzero :
      ((0 : ℝ → constSubmodule volume unitBox1D 2) t : W1p volume unitBox1D 2) = 0 := rfl
  have hval :
      ((⟨W1p.const 1, const_mem_constSubmodule 1⟩ :
        constSubmodule volume unitBox1D 2) : W1p volume unitBox1D 2) = W1p.const 1 := rfl
  refine ⟨hasDerivAt_const t _, fun μbar ↦ ?_, fun φbar ↦ ?_, fun σbar ↦ ?_⟩
  · rw [hzero, l2Inner_zero_left, l2GradInner_zero_left, mul_zero, add_zero]
  · simp only [Pi.zero_apply, ZeroMemClass.coe_zero]
    exact unitBox1D_const_one_eq2 φbar
  · rw [hzero, hval, l2Inner_zero_left, l2GradInner_const_left]

/-- Non-vacuity witness on the 1D box `unitBox1D = (0, 1) ⊆ EuclideanSpace ℝ (Fin 1)`:
with `Phi_h = M_h = Sigma_h = constSubmodule volume unitBox1D 2`, the constant trajectory
`(φ(t) = W1p.const 1, μ(t) = 0, σ(t) = 0)` satisfies `SolvesSpaceDiscreteWeak`, the `L^∞` and
finite-dimensionality hypotheses of `spaceDiscrete_energy_law`, and `W1p.const 1 ∈ M_h` for
`spaceDiscrete_mass_conservation`, with zero free energy and zero energy dissipation. -/
theorem spaceDiscrete_const_witness :
    ∃ (Phi_h M_h Sigma_h : Submodule ℝ (W1p volume unitBox1D 2))
      (φ φt : ℝ → Phi_h) (μ : ℝ → M_h) (σ : ℝ → Sigma_h),
      FiniteDimensional ℝ Phi_h ∧
      (∀ u ∈ Phi_h,
        MemLp (W1p.value u) ∞ (volume.restrict (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))))) ∧
      (W1p.const 1 : W1p volume unitBox1D 2) ∈ M_h ∧
      SolvesSpaceDiscreteWeak 1 1 1 1 1 1 Phi_h M_h Sigma_h Set.univ φ φt μ σ ∧
      HasDerivAt (fun s ↦ freeEnergyW1p 1 1 1 1 1 volume unitBox1D (φ s) (σ s)) 0 0 ∧
      freeEnergyW1p 1 1 1 1 1 volume unitBox1D (φ 0) (σ 0) = 0 := by
  have hfd : FiniteDimensional ℝ (constSubmodule volume unitBox1D 2) :=
    unitBox1D_constSubmodule_finiteDimensional
  have hlaw := spaceDiscrete_energy_law unitBox1D_constSubmodule_memLp_top isOpen_univ
    unitBox1D_const_solves (Set.mem_univ (0 : ℝ)) (hasDerivAt_const (0 : ℝ) 0)
  have hgrad_zero :
      (-1 : ℝ) * ‖W1p.gradient
        (((0 : ℝ → constSubmodule volume unitBox1D 2) 0 :
          constSubmodule volume unitBox1D 2) : W1p volume unitBox1D 2)‖ ^ 2 = 0 := by
    have h0 :
        (((0 : ℝ → constSubmodule volume unitBox1D 2) 0 :
          constSubmodule volume unitBox1D 2) : W1p volume unitBox1D 2) = 0 := rfl
    rw [h0, ← W1p.gradientL_apply, map_zero, norm_zero, zero_pow two_ne_zero, mul_zero]
  have hder0 : HasDerivAt
      (fun s ↦ freeEnergyW1p 1 1 1 1 1 volume unitBox1D
        ((⟨W1p.const 1, const_mem_constSubmodule 1⟩ :
          constSubmodule volume unitBox1D 2) : W1p volume unitBox1D 2)
        (((0 : ℝ → constSubmodule volume unitBox1D 2) s : W1p volume unitBox1D 2))) 0 0 :=
    hlaw.1.congr_deriv hgrad_zero
  have hE0 : freeEnergyW1p 1 1 1 1 1 volume unitBox1D
      ((⟨W1p.const 1, const_mem_constSubmodule 1⟩ :
        constSubmodule volume unitBox1D 2) : W1p volume unitBox1D 2)
      (((0 : ℝ → constSubmodule volume unitBox1D 2) 0 : W1p volume unitBox1D 2)) = 0 := by
    have hφ0 :
        ((⟨W1p.const 1, const_mem_constSubmodule 1⟩ :
          constSubmodule volume unitBox1D 2) : W1p volume unitBox1D 2) = W1p.const 1 := rfl
    have hσ0_coe :
        (((0 : ℝ → constSubmodule volume unitBox1D 2) 0 :
          constSubmodule volume unitBox1D 2) : W1p volume unitBox1D 2) = 0 := rfl
    rw [freeEnergyW1p_def, hφ0, hσ0_coe]
    refine integral_eq_zero_of_ae ?_
    have hσ0 : ∀ᵐ x ∂volume.restrict (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))),
        W1p.value (0 : W1p volume unitBox1D 2) x = 0 := by
      rw [← W1p.valueL_apply, map_zero]
      filter_upwards [Lp.coeFn_zero ℝ 2
        (volume.restrict (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))))] with x hx
      rw [hx, Pi.zero_apply]
    filter_upwards [unitBox1D_value_const_one_ae, unitBox1D_gradient_const_one_ae, hσ0]
      with x hx1 hx2 hx3
    rw [hx1, hx2, hx3, energyDensity_def]
    simp [f0_one]
  exact ⟨constSubmodule volume unitBox1D 2, constSubmodule volume unitBox1D 2,
    constSubmodule volume unitBox1D 2,
    fun _ ↦ ⟨W1p.const 1, const_mem_constSubmodule 1⟩, 0, 0, 0,
    hfd, unitBox1D_constSubmodule_memLp_top,
    const_mem_constSubmodule 1, unitBox1D_const_solves, hder0, hE0⟩

/-- Separation witness on the 1D box `unitBox1D = (0, 1) ⊆ EuclideanSpace ℝ (Fin 1)`:
taking `φ = 0`, `μ = 0`, and `σ(t) = W1p.const 1` fails `SolvesSpaceDiscreteWeak` because the
auxiliary curvature equation `(σ, σbar) = (∇φ, ∇σbar)` is violated at `σbar = W1p.const 1`. -/
theorem spaceDiscrete_sigma_fail_witness :
    let S : Submodule ℝ (W1p volume unitBox1D 2) := constSubmodule volume unitBox1D 2
    ¬ SolvesSpaceDiscreteWeak 1 1 1 1 1 1 S S S Set.univ
        (0 : ℝ → S) (0 : ℝ → S) (0 : ℝ → S)
        (fun _ ↦ ⟨W1p.const 1, const_mem_constSubmodule 1⟩) := by
  intro S hsol
  have hfin : volume (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))) < ∞ :=
    (measure_mono subset_closure).trans_lt
      (isBounded_polyhedronBox _ _).isCompact_closure.measure_lt_top
  have hne : (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))).Nonempty :=
    nonempty_polyhedronBox fun _ ↦ zero_lt_one
  have hpos_vol : 0 < volume.real (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))) :=
    ENNReal.toReal_pos (unitBox1D.isOpen.measure_pos volume hne).ne' hfin.ne
  have heq3 := (hsol 0 (Set.mem_univ 0)).2.2.2 ⟨W1p.const 1, const_mem_constSubmodule 1⟩
  have h0_rhs : l2GradInner (0 : W1p volume unitBox1D 2) (W1p.const 1) = 0 :=
    l2GradInner_const_right 0 1
  have hlhs : l2Inner (W1p.const (mu := volume) (Omega := unitBox1D) (p := 2) 1) (W1p.const 1) =
      volume.real (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [l2Inner_const_left, one_mul,
      integral_congr_ae unitBox1D_value_const_one_ae, setIntegral_const, smul_eq_mul, mul_one]
  change l2Inner (W1p.const (mu := volume) (Omega := unitBox1D) (p := 2) 1) (W1p.const 1) =
    l2GradInner (0 : W1p volume unitBox1D 2) (W1p.const 1) at heq3
  rw [hlhs, h0_rhs] at heq3
  linarith

end Witnesses

end Papers.arxiv_2503_23516

end
