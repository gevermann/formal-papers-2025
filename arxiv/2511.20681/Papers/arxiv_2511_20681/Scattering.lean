module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonidas Mindrinos, Nikolaos Pallikarakis,
   Nikolaos L Tsitsas, "Inverse Electromagnetic Scattering for Doubly-Connected Cylinders using
   Convolutional Neural Networks", arXiv:2511.20681v2, https://arxiv.org/abs/2511.20681v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CylinderFunction.Hankel
public import Papers.arxiv_2511_20681.Defs

/-!
# Three-Dimensional Maxwell Formulation, Cylindrical Reduction, and Far-Field Data Space

Formalization of Sections 2.1--2.2 and 3.1--3.2 of *Inverse Electromagnetic Scattering for
Doubly-Connected Cylinders using Convolutional Neural Networks* (`arxiv-2511.20681`):

## Main declarations

- **Time-harmonic Maxwell equations** (Eq. (1)):
  `Papers.arxiv_2511_20681.SatisfiesScalarMaxwell`,
  `Papers.arxiv_2511_20681.SatisfiesDoublyConnectedMaxwell`,
  `Papers.arxiv_2511_20681.satisfiesScalarMaxwell_iff_complexMaxwell`, and non-vacuity /
  non-tautology witnesses on `Papers.arxiv_2511_20681.paperRegime`.
- **Outward normal, Leontovich IBC, and transmission** (Eqs. (2)--(3)):
  `Papers.arxiv_2511_20681.crossProduct_tangentialTrace_normal_eq`,
  `Papers.arxiv_2511_20681.SatisfiesLeontovichIBC`,
  `Papers.arxiv_2511_20681.SatisfiesC1LeontovichIBC`,
  `Papers.arxiv_2511_20681.SatisfiesTransmissionBC`,
  `Papers.arxiv_2511_20681.Solves3DScatteringBVP`,
  `Papers.arxiv_2511_20681.IsOutwardUnitNormal2D`,
  `Papers.arxiv_2511_20681.diskOpen2D_regular_and_annulus_connected`,
  `Papers.arxiv_2511_20681.isOutwardUnitNormal2D_diskOpen2D`, and
  `Papers.arxiv_2511_20681.isOutwardUnitNormal2D_diskOpen2D_unique`.
- **Cylindrical `e^{i \beta z}` reduction and admissible BVP** (Section 2.2):
  `Papers.arxiv_2511_20681.partialDeriv2DC`, `Papers.arxiv_2511_20681.laplacian2DC`,
  `Papers.arxiv_2511_20681.cylindricalHarmonicField`, divergence-free and curl-curl identities,
  `Papers.arxiv_2511_20681.cylindricalReduction_helmholtz2D` with exterior/interior
  specializations, and `Papers.arxiv_2511_20681.IsAdmissibleScatteringBVP`.
- **Oblique TM incident plane wave & 2D radiating fundamental solution**:
  `Papers.arxiv_2511_20681.scalarIncidentWave`, `Papers.arxiv_2511_20681.incidentField3D`,
  `Papers.arxiv_2511_20681.incidentMagField3D`,
  `Papers.arxiv_2511_20681.paperRegime_dispersion_and_normal`,
  `Papers.arxiv_2511_20681.helmholtzFundSol2D`,
  `Papers.arxiv_2511_20681.laplacian2DC_helmholtzFundSol2D_add`.
- **Far-field Hilbert space & channel reshape** (Sections 3.1--3.2):
  `Papers.arxiv_2511_20681.farFieldReshape`, `Papers.arxiv_2511_20681.farFieldInner`,
  `Papers.arxiv_2511_20681.packFarFieldChannels`, `Papers.arxiv_2511_20681.farFieldVec2`,
  `Papers.arxiv_2511_20681.farFieldVec4`, `Papers.arxiv_2511_20681.farFieldVec8`, and
  `Papers.arxiv_2511_20681.farFieldSample_paper_dims`.

## Source correspondence
* `main_v2.tex`: Sections 2.1--2.2 and 3.1--3.2.
-/

@[expose] public section

namespace Papers.arxiv_2511_20681

open scoped Matrix Matrix.Norms.Frobenius

/-! ### Section 1: 3D Time-Harmonic Maxwell Equations -/

section ScalarMaxwell

/-- Isotropic constant-parameter 3D time-harmonic Maxwell equations on `Ω`:
`∇ × E = i ω μ H` and `∇ × H = -i ω ε E`. -/
def SatisfiesScalarMaxwell (Ω : Set Electromagnetism.Vec3R) (ω eps mu : ℝ)
    (E H : Electromagnetism.Vec3R → Electromagnetism.Vec3C) : Prop :=
  ∀ x ∈ Ω, Electromagnetism.curl3DC E x = (Complex.I * (ω : ℂ) * (mu : ℂ)) • H x ∧
    Electromagnetism.curl3DC H x = (-Complex.I * (ω : ℂ) * (eps : ℂ)) • E x

@[simp, grind =] lemma satisfiesScalarMaxwell_iff (Ω : Set Electromagnetism.Vec3R) (ω eps mu : ℝ)
    (E H : Electromagnetism.Vec3R → Electromagnetism.Vec3C) :
    SatisfiesScalarMaxwell Ω ω eps mu E H ↔
      ∀ x ∈ Ω, Electromagnetism.curl3DC E x = (Complex.I * (ω : ℂ) * (mu : ℂ)) • H x ∧
        Electromagnetism.curl3DC H x = (-Complex.I * (ω : ℂ) * (eps : ℂ)) • E x := Iff.rfl

/-- Equivalence between `SatisfiesScalarMaxwell` and
`Electromagnetism.SatisfiesComplexMaxwellEquations` with `ε I`, `μ I`, and `J = 0`. -/
theorem satisfiesScalarMaxwell_iff_complexMaxwell (Ω : Set Electromagnetism.Vec3R) (ω eps mu : ℝ)
    (E H : Electromagnetism.Vec3R → Electromagnetism.Vec3C) :
    SatisfiesScalarMaxwell Ω ω eps mu E H ↔ Electromagnetism.SatisfiesComplexMaxwellEquations Ω
      (fun _ ↦ (eps : ℂ) • (1 : Electromagnetism.Mat3C))
      (fun _ ↦ (mu : ℂ) • (1 : Electromagnetism.Mat3C)) 0 ω E H := by
  simp only [satisfiesScalarMaxwell_iff, Electromagnetism.satisfiesComplexMaxwellEquations_iff,
    Matrix.smul_mulVec, Matrix.one_mulVec, Pi.zero_apply, add_zero, smul_smul]

/-- Restriction of `SatisfiesScalarMaxwell` to a smaller spatial domain. -/
theorem satisfiesScalarMaxwell_mono {Ω₁ Ω₂ : Set Electromagnetism.Vec3R} (hsub : Ω₁ ⊆ Ω₂)
    {ω eps mu : ℝ} {E H : Electromagnetism.Vec3R → Electromagnetism.Vec3C}
    (hMax : SatisfiesScalarMaxwell Ω₂ ω eps mu E H) :
    SatisfiesScalarMaxwell Ω₁ ω eps mu E H := fun x hx ↦ hMax x (hsub hx)

/-- Coupled doubly-connected 3D time-harmonic Maxwell system on the exterior and annular
domains. -/
def SatisfiesDoublyConnectedMaxwell (r : ScatteringRegime)
    (Uimp : Set (EuclideanSpace ℝ (Fin 2)))
    (Eext Hext Eint Hint : Electromagnetism.Vec3R → Electromagnetism.Vec3C) : Prop :=
  SatisfiesScalarMaxwell (extrudeZ exteriorDomain2D) r.omega r.eps0 r.mu0 Eext Hext ∧
    SatisfiesScalarMaxwell (extrudeZ (annulus2D Uimp)) r.omega r.eps1 r.mu1 Eint Hint

@[simp, grind =] lemma satisfiesDoublyConnectedMaxwell_iff (r : ScatteringRegime)
    (Uimp : Set (EuclideanSpace ℝ (Fin 2)))
    (Eext Hext Eint Hint : Electromagnetism.Vec3R → Electromagnetism.Vec3C) :
    SatisfiesDoublyConnectedMaxwell r Uimp Eext Hext Eint Hint ↔
      SatisfiesScalarMaxwell (extrudeZ exteriorDomain2D) r.omega r.eps0 r.mu0 Eext Hext ∧
        SatisfiesScalarMaxwell (extrudeZ (annulus2D Uimp)) r.omega r.eps1 r.mu1 Eint Hint := Iff.rfl

private lemma satisfiesScalarMaxwell_scaledPlaneWave {ω eps mu : ℝ}
    (heps : 0 < eps) (hmu : 0 < mu) {d : Electromagnetism.Vec3R}
    {P : Electromagnetism.Vec3C} (hd : Electromagnetism.normSqR d = 1)
    (hP : Electromagnetism.realToComplexVec d ⬝ᵥ P = 0) :
    SatisfiesScalarMaxwell Set.univ ω eps mu
      (Electromagnetism.planeWaveField (ω * Real.sqrt (eps * mu)) d P)
      (fun x ↦ ((Real.sqrt eps / Real.sqrt mu : ℝ) : ℂ) •
        Electromagnetism.planeWaveMagneticField (ω * Real.sqrt (eps * mu)) d P x) := by
  intro x _
  set k := ω * Real.sqrt (eps * mu); set α : ℂ := ((Real.sqrt eps / Real.sqrt mu : ℝ) : ℂ)
  have hsmu : Real.sqrt mu ≠ 0 := (Real.sqrt_pos.mpr hmu).ne'
  have hdiff : DifferentiableAt ℝ (Electromagnetism.planeWaveMagneticField k d P) x := by
    rw [show Electromagnetism.planeWaveMagneticField k d P = fun y ↦
        Electromagnetism.planeWavePhase k d y • (Electromagnetism.realToComplexVec d ⨯₃ P) from
      funext fun y ↦ Electromagnetism.planeWaveMagneticField_apply k d P y]
    exact (Electromagnetism.differentiableAt_planeWavePhase k d x).smul (differentiableAt_const _)
  have hC1 : (mu : ℂ) * α = (Real.sqrt (eps * mu) : ℂ) := by
    have hre : mu * (Real.sqrt eps / Real.sqrt mu) = Real.sqrt (eps * mu) := by
      rw [Real.sqrt_mul heps.le]
      calc mu * (Real.sqrt eps / Real.sqrt mu) = (Real.sqrt mu * Real.sqrt mu) *
              (Real.sqrt eps / Real.sqrt mu) := by rw [Real.mul_self_sqrt hmu.le]
        _ = Real.sqrt eps * Real.sqrt mu := by field_simp [hsmu]
    simpa [α, Complex.ofReal_div] using congrArg ((↑) : ℝ → ℂ) hre
  have hC2 : α * (Real.sqrt (eps * mu) : ℂ) = (eps : ℂ) := by
    have hre : (Real.sqrt eps / Real.sqrt mu) * Real.sqrt (eps * mu) = eps := by
      rw [Real.sqrt_mul heps.le]; field_simp [hsmu]; exact Real.sq_sqrt heps.le
    simpa [α, Complex.ofReal_div] using congrArg ((↑) : ℝ → ℂ) hre
  have hc1 : (Complex.I * (ω : ℂ) * (mu : ℂ)) * α = Complex.I * (k : ℂ) := by
    rw [mul_assoc (Complex.I * (ω : ℂ)), hC1]; simp [k, mul_assoc]
  have hc2 : α * (-Complex.I * (k : ℂ)) = -Complex.I * (ω : ℂ) * (eps : ℂ) := by
    calc α * (-Complex.I * (k : ℂ)) = -Complex.I * (ω : ℂ) *
        (α * (Real.sqrt (eps * mu) : ℂ)) := by simp [k]; ring
      _ = -Complex.I * (ω : ℂ) * (eps : ℂ) := by rw [hC2]
  exact ⟨by rw [Electromagnetism.curl3DC_planeWaveField, smul_smul, hc1],
    by rw [Electromagnetism.curl3DC_smul α hdiff,
      Electromagnetism.curl3DC_planeWaveMagneticField hd hP x, smul_smul, hc2]⟩

/-- Non-vacuity witness for `SatisfiesDoublyConnectedMaxwell` on `paperRegime` and
`diskOpen2D (1 / 2)` with strictly nonzero exterior and interior fields. -/
theorem exists_satisfiesDoublyConnectedMaxwell :
    ∃ Eext Hext Eint Hint : Electromagnetism.Vec3R → Electromagnetism.Vec3C,
      Eext ≠ 0 ∧ Hext ≠ 0 ∧ Eint ≠ 0 ∧ Hint ≠ 0 ∧
        SatisfiesDoublyConnectedMaxwell paperRegime (diskOpen2D (1 / 2)) Eext Hext Eint Hint := by
  let d := Electromagnetism.stdBasisR 0
  let P := Electromagnetism.realToComplexVec (Electromagnetism.stdBasisR 1)
  have hd : Electromagnetism.normSqR d = 1 := by
    simp [d, Electromagnetism.normSqR_eq_sum_sq, Electromagnetism.stdBasisR_apply]
  have hP : Electromagnetism.realToComplexVec d ⬝ᵥ P = 0 := by
    simp [d, P, dotProduct, Fin.sum_univ_three, Electromagnetism.realToComplexVec_apply,
      Electromagnetism.stdBasisR_apply]
  have hr := (isPhysicalRegime_iff paperRegime).mp isPhysicalRegime_paperRegime
  let k0 := paperRegime.omega * Real.sqrt (paperRegime.eps0 * paperRegime.mu0)
  let k1 := paperRegime.omega * Real.sqrt (paperRegime.eps1 * paperRegime.mu1)
  have hneE : ∀ k : ℝ, Electromagnetism.planeWaveField k d P ≠ 0 := fun k h0 ↦ by
    simpa [Electromagnetism.planeWaveField_apply, P, Electromagnetism.realToComplexVec_apply,
      Electromagnetism.stdBasisR_apply] using congr_fun (congr_fun h0 0) 1
  have hneH : ∀ (k : ℝ) {c : ℝ}, c ≠ 0 →
      (fun x ↦ (c : ℂ) • Electromagnetism.planeWaveMagneticField k d P x) ≠ 0 := fun k c hc h0 ↦ by
    simpa [Electromagnetism.planeWaveMagneticField_apply, d, P, cross_apply,
      Electromagnetism.realToComplexVec_apply, Electromagnetism.stdBasisR_apply, hc] using
      congr_fun (congr_fun h0 0) 2
  exact ⟨Electromagnetism.planeWaveField k0 d P,
    fun x ↦ ((Real.sqrt paperRegime.eps0 / Real.sqrt paperRegime.mu0 : ℝ) : ℂ) •
      Electromagnetism.planeWaveMagneticField k0 d P x, Electromagnetism.planeWaveField k1 d P,
    fun x ↦ ((Real.sqrt paperRegime.eps1 / Real.sqrt paperRegime.mu1 : ℝ) : ℂ) •
      Electromagnetism.planeWaveMagneticField k1 d P x,
    hneE k0, hneH k0 (by simp [paperRegime_def]), hneE k1, hneH k1 (by simp [paperRegime_def]),
    ⟨satisfiesScalarMaxwell_mono (Set.subset_univ _) (satisfiesScalarMaxwell_scaledPlaneWave
      hr.2.2.2.1 hr.2.2.2.2.1 hd hP), satisfiesScalarMaxwell_mono (Set.subset_univ _)
      (satisfiesScalarMaxwell_scaledPlaneWave hr.2.2.2.2.2.1 hr.2.2.2.2.2.2 hd hP)⟩⟩

/-- Non-tautology witness for `SatisfiesDoublyConnectedMaxwell` on `paperRegime`. -/
theorem exists_not_satisfiesDoublyConnectedMaxwell :
    ∃ Eext Hext Eint Hint : Electromagnetism.Vec3R → Electromagnetism.Vec3C,
      ¬ SatisfiesDoublyConnectedMaxwell paperRegime (diskOpen2D (1 / 2)) Eext Hext Eint Hint := by
  let c := Electromagnetism.realToComplexVec (Electromagnetism.stdBasisR 0)
  refine ⟨fun _ ↦ c, fun _ ↦ c, fun _ ↦ c, fun _ ↦ c, fun ⟨hExt, _⟩ ↦ ?_⟩
  let x₀ : Electromagnetism.Vec3R := ![1, 0, 0]
  have hx₀ : x₀ ∈ extrudeZ exteriorDomain2D := by
    rw [mem_extrudeZ, mem_exteriorDomain2D, exteriorCircleRadius_def]
    have hsq : ‖!₂[x₀ 0, x₀ 1]‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x₀]
    rw [show ‖!₂[x₀ 0, x₀ 1]‖ = 1 by nlinarith [norm_nonneg !₂[x₀ 0, x₀ 1]]]; norm_num
  have h1 := (hExt x₀ hx₀).1; rw [Electromagnetism.curl3DC_const] at h1
  simpa [c, paperRegime_def, Electromagnetism.realToComplexVec_apply,
    Electromagnetism.stdBasisR_apply] using congr_fun h1 0

end ScalarMaxwell

/-! ### Section 2: Leontovich Impedance and Transmission Boundary Conditions -/

section BoundaryConditions

/-- Double cross-product projection identity for a unit vector `ν x`:
`(ν x × E x) × ν x = E x - (ν x · E x) ν x`. -/
theorem crossProduct_tangentialTrace_normal_eq
    {ν : Electromagnetism.Vec3R → Electromagnetism.Vec3R}
    (E : Electromagnetism.Vec3R → Electromagnetism.Vec3C) {x : Electromagnetism.Vec3R}
    (hν : Electromagnetism.normSqR (ν x) = 1) :
    Electromagnetism.tangentialTrace ν E x ⨯₃ Electromagnetism.realToComplexVec (ν x) =
      E x - (Electromagnetism.realToComplexVec (ν x) ⬝ᵥ E x) •
        Electromagnetism.realToComplexVec (ν x) := by
  have hnormC : (ν x 0 : ℂ) ^ 2 + (ν x 1 : ℂ) ^ 2 + (ν x 2 : ℂ) ^ 2 = 1 := by
    rw [Electromagnetism.normSqR_eq_sum_sq] at hν; exact_mod_cast hν
  ext i
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    simp only [Electromagnetism.tangentialTrace_apply, cross_apply, dotProduct, Fin.sum_univ_three,
      Electromagnetism.realToComplexVec_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] <;> first
    | linear_combination E x 0 * hnormC
    | linear_combination E x 1 * hnormC
    | linear_combination E x 2 * hnormC

/-- Pointwise Leontovich impedance boundary condition on `Γ₁`:
`(ν × E_int) × ν = λ (ν × H_int)`. -/
def SatisfiesLeontovichIBC (Γ₁ : Set Electromagnetism.Vec3R)
    (ν : Electromagnetism.Vec3R → Electromagnetism.Vec3R) (lam : Electromagnetism.Vec3R → ℝ)
    (Eint Hint : Electromagnetism.Vec3R → Electromagnetism.Vec3C) : Prop :=
  ∀ x ∈ Γ₁, Electromagnetism.tangentialTrace ν Eint x ⨯₃ Electromagnetism.realToComplexVec (ν x) =
    (lam x : ℂ) • Electromagnetism.tangentialTrace ν Hint x

@[simp, grind =] lemma satisfiesLeontovichIBC_iff (Γ₁ : Set Electromagnetism.Vec3R)
    (ν : Electromagnetism.Vec3R → Electromagnetism.Vec3R) (lam : Electromagnetism.Vec3R → ℝ)
    (Eint Hint : Electromagnetism.Vec3R → Electromagnetism.Vec3C) :
    SatisfiesLeontovichIBC Γ₁ ν lam Eint Hint ↔ ∀ x ∈ Γ₁, Electromagnetism.tangentialTrace ν
      Eint x ⨯₃ Electromagnetism.realToComplexVec (ν x) =
        (lam x : ℂ) • Electromagnetism.tangentialTrace ν Hint x := Iff.rfl

/-- `C¹`-regular Leontovich impedance boundary condition pairing
`SatisfiesLeontovichIBC` with `ContDiffOn ℝ 1 lam U` on an open neighborhood `U ⊇ Γ₁`. -/
def SatisfiesC1LeontovichIBC (Γ₁ : Set Electromagnetism.Vec3R)
    (ν : Electromagnetism.Vec3R → Electromagnetism.Vec3R) (lam : Electromagnetism.Vec3R → ℝ)
    (Eint Hint : Electromagnetism.Vec3R → Electromagnetism.Vec3C) : Prop :=
  (∃ U : Set Electromagnetism.Vec3R, IsOpen U ∧ Γ₁ ⊆ U ∧ ContDiffOn ℝ 1 lam U) ∧
    SatisfiesLeontovichIBC Γ₁ ν lam Eint Hint

@[simp, grind =] lemma satisfiesC1LeontovichIBC_iff (Γ₁ : Set Electromagnetism.Vec3R)
    (ν : Electromagnetism.Vec3R → Electromagnetism.Vec3R) (lam : Electromagnetism.Vec3R → ℝ)
    (Eint Hint : Electromagnetism.Vec3R → Electromagnetism.Vec3C) :
    SatisfiesC1LeontovichIBC Γ₁ ν lam Eint Hint ↔ (∃ U : Set Electromagnetism.Vec3R,
      IsOpen U ∧ Γ₁ ⊆ U ∧ ContDiffOn ℝ 1 lam U) ∧
      SatisfiesLeontovichIBC Γ₁ ν lam Eint Hint := Iff.rfl

/-- Constructor for `SatisfiesC1LeontovichIBC` from an explicit `C¹` open neighborhood. -/
theorem satisfiesC1LeontovichIBC_of_contDiffOn {Γ₁ U : Set Electromagnetism.Vec3R}
    (hU : IsOpen U) (hsub : Γ₁ ⊆ U) {lam : Electromagnetism.Vec3R → ℝ}
    (hlam : ContDiffOn ℝ 1 lam U) {ν : Electromagnetism.Vec3R → Electromagnetism.Vec3R}
    {Eint Hint : Electromagnetism.Vec3R → Electromagnetism.Vec3C}
    (hibc : SatisfiesLeontovichIBC Γ₁ ν lam Eint Hint) :
    SatisfiesC1LeontovichIBC Γ₁ ν lam Eint Hint := ⟨⟨U, hU, hsub, hlam⟩, hibc⟩

/-- Every constant impedance function `fun _ ↦ c` is automatically `C¹`. -/
theorem satisfiesC1LeontovichIBC_const_iff (Γ₁ : Set Electromagnetism.Vec3R)
    (ν : Electromagnetism.Vec3R → Electromagnetism.Vec3R) (c : ℝ)
    (Eint Hint : Electromagnetism.Vec3R → Electromagnetism.Vec3C) :
    SatisfiesC1LeontovichIBC Γ₁ ν (fun _ ↦ c) Eint Hint ↔
      SatisfiesLeontovichIBC Γ₁ ν (fun _ ↦ c) Eint Hint :=
  and_iff_right ⟨Set.univ, isOpen_univ, Set.subset_univ _, contDiffOn_const⟩

/-- Specialization of `SatisfiesC1LeontovichIBC` to `paperFixedImpedance`. -/
theorem satisfiesC1LeontovichIBC_paperFixedImpedance_iff (Γ₁ : Set Electromagnetism.Vec3R)
    (ν : Electromagnetism.Vec3R → Electromagnetism.Vec3R)
    (Eint Hint : Electromagnetism.Vec3R → Electromagnetism.Vec3C) :
    SatisfiesC1LeontovichIBC Γ₁ ν (fun _ ↦ paperFixedImpedance) Eint Hint ↔
      SatisfiesLeontovichIBC Γ₁ ν (fun _ ↦ paperFixedImpedance) Eint Hint :=
  satisfiesC1LeontovichIBC_const_iff Γ₁ ν paperFixedImpedance Eint Hint

/-- Transmission boundary conditions across `Γ₀`: continuity of tangential
electric and magnetic traces. -/
def SatisfiesTransmissionBC (Γ₀ : Set Electromagnetism.Vec3R)
    (ν : Electromagnetism.Vec3R → Electromagnetism.Vec3R)
    (Eext Hext Eint Hint : Electromagnetism.Vec3R → Electromagnetism.Vec3C) : Prop :=
  ∀ x ∈ Γ₀, Electromagnetism.tangentialTrace ν Eint x = Electromagnetism.tangentialTrace ν Eext x ∧
    Electromagnetism.tangentialTrace ν Hint x = Electromagnetism.tangentialTrace ν Hext x

@[simp, grind =] lemma satisfiesTransmissionBC_iff (Γ₀ : Set Electromagnetism.Vec3R)
    (ν : Electromagnetism.Vec3R → Electromagnetism.Vec3R)
    (Eext Hext Eint Hint : Electromagnetism.Vec3R → Electromagnetism.Vec3C) :
    SatisfiesTransmissionBC Γ₀ ν Eext Hext Eint Hint ↔ ∀ x ∈ Γ₀,
      Electromagnetism.tangentialTrace ν Eint x = Electromagnetism.tangentialTrace ν Eext x ∧
      Electromagnetism.tangentialTrace ν Hint x = Electromagnetism.tangentialTrace ν Hext x :=
  Iff.rfl

/-- Symmetry of the tangential transmission condition between interior and exterior fields. -/
theorem satisfiesTransmissionBC_symm {Γ₀ : Set Electromagnetism.Vec3R}
    {ν : Electromagnetism.Vec3R → Electromagnetism.Vec3R}
    {Eext Hext Eint Hint : Electromagnetism.Vec3R → Electromagnetism.Vec3C}
    (h : SatisfiesTransmissionBC Γ₀ ν Eext Hext Eint Hint) :
    SatisfiesTransmissionBC Γ₀ ν Eint Hint Eext Hext :=
  fun x hx ↦ ⟨(h x hx).1.symm, (h x hx).2.symm⟩

/-- Complete coupled 3D doubly-connected electromagnetic scattering boundary-value problem
combining `SatisfiesDoublyConnectedMaxwell`, `SatisfiesC1LeontovichIBC`, and
`SatisfiesTransmissionBC`. -/
def Solves3DScatteringBVP (r : ScatteringRegime)
    (Uimp : Set (EuclideanSpace ℝ (Fin 2))) (Γ₁ Γ₀ : Set Electromagnetism.Vec3R)
    (ν : Electromagnetism.Vec3R → Electromagnetism.Vec3R) (lam : Electromagnetism.Vec3R → ℝ)
    (Eext Hext Eint Hint : Electromagnetism.Vec3R → Electromagnetism.Vec3C) : Prop :=
  SatisfiesDoublyConnectedMaxwell r Uimp Eext Hext Eint Hint ∧
    SatisfiesC1LeontovichIBC Γ₁ ν lam Eint Hint ∧
    SatisfiesTransmissionBC Γ₀ ν Eext Hext Eint Hint

@[simp, grind =] lemma solves3DScatteringBVP_iff (r : ScatteringRegime)
    (Uimp : Set (EuclideanSpace ℝ (Fin 2))) (Γ₁ Γ₀ : Set Electromagnetism.Vec3R)
    (ν : Electromagnetism.Vec3R → Electromagnetism.Vec3R) (lam : Electromagnetism.Vec3R → ℝ)
    (Eext Hext Eint Hint : Electromagnetism.Vec3R → Electromagnetism.Vec3C) :
    Solves3DScatteringBVP r Uimp Γ₁ Γ₀ ν lam Eext Hext Eint Hint ↔
      SatisfiesDoublyConnectedMaxwell r Uimp Eext Hext Eint Hint ∧
        SatisfiesC1LeontovichIBC Γ₁ ν lam Eint Hint ∧
        SatisfiesTransmissionBC Γ₀ ν Eext Hext Eint Hint := Iff.rfl

/-- Tangential projection form of the Leontovich boundary condition for any solution of
`Solves3DScatteringBVP` at unit-normal points of `Γ₁`. -/
theorem solves3DScatteringBVP_tangentialProjection_ibc {r : ScatteringRegime}
    {Uimp : Set (EuclideanSpace ℝ (Fin 2))} {Γ₁ Γ₀ : Set Electromagnetism.Vec3R}
    {ν : Electromagnetism.Vec3R → Electromagnetism.Vec3R} {lam : Electromagnetism.Vec3R → ℝ}
    {Eext Hext Eint Hint : Electromagnetism.Vec3R → Electromagnetism.Vec3C}
    (hsol : Solves3DScatteringBVP r Uimp Γ₁ Γ₀ ν lam Eext Hext Eint Hint)
    {x : Electromagnetism.Vec3R} (hx : x ∈ Γ₁) (hν : Electromagnetism.normSqR (ν x) = 1) :
    Eint x - (Electromagnetism.realToComplexVec (ν x) ⬝ᵥ Eint x) •
        Electromagnetism.realToComplexVec (ν x) =
      (lam x : ℂ) • Electromagnetism.tangentialTrace ν Hint x := by
  rw [← crossProduct_tangentialTrace_normal_eq Eint hν]; exact hsol.2.1.2 x hx

/-- Non-tautology witness for `Solves3DScatteringBVP` on `paperRegime`. -/
theorem exists_not_solves3DScatteringBVP :
    ∃ Eext Hext Eint Hint : Electromagnetism.Vec3R → Electromagnetism.Vec3C,
      ¬ Solves3DScatteringBVP paperRegime (diskOpen2D (1 / 2)) ∅
        (cylinderSurface exteriorCircle) (fun _ ↦ Electromagnetism.stdBasisR 0)
        (fun _ ↦ paperFixedImpedance) Eext Hext Eint Hint := by
  rcases exists_not_satisfiesDoublyConnectedMaxwell with ⟨Eext, Hext, Eint, Hint, hnot⟩
  exact ⟨Eext, Hext, Eint, Hint, fun hsol ↦ hnot hsol.1⟩

/-- Geometric outward unit normal at `p ∈ frontier U` of a planar obstacle `U`: `n` has unit norm,
is orthogonal to secants of `frontier U` approaching `p`, and points along `+n` into `annulus2D U`
and along `-n` into `U`. -/
def IsOutwardUnitNormal2D (U : Set (EuclideanSpace ℝ (Fin 2)))
    (p n : EuclideanSpace ℝ (Fin 2)) : Prop := ‖n‖ = 1 ∧
  (∀ ε > 0, ∃ δ > 0, ∀ q ∈ frontier U, ‖q - p‖ < δ → |inner ℝ (q - p) n| ≤ ε * ‖q - p‖) ∧
  (∃ r > 0, ∀ t ∈ Set.Ioo (0 : ℝ) r, p + t • n ∈ annulus2D U ∧ p - t • n ∈ U)

lemma isOutwardUnitNormal2D_def (U : Set (EuclideanSpace ℝ (Fin 2)))
    (p n : EuclideanSpace ℝ (Fin 2)) : IsOutwardUnitNormal2D U p n ↔ ‖n‖ = 1 ∧
    (∀ ε > 0, ∃ δ > 0, ∀ q ∈ frontier U, ‖q - p‖ < δ → |inner ℝ (q - p) n| ≤ ε * ‖q - p‖) ∧
    (∃ r > 0, ∀ t ∈ Set.Ioo (0 : ℝ) r, p + t • n ∈ annulus2D U ∧ p - t • n ∈ U) := Iff.rfl

@[simp, grind =] lemma isOutwardUnitNormal2D_iff (U : Set (EuclideanSpace ℝ (Fin 2)))
    (p n : EuclideanSpace ℝ (Fin 2)) : IsOutwardUnitNormal2D U p n ↔ ‖n‖ = 1 ∧
    (∀ ε > 0, ∃ δ > 0, ∀ q ∈ frontier U, ‖q - p‖ < δ → |inner ℝ (q - p) n| ≤ ε * ‖q - p‖) ∧
    (∃ r > 0, ∀ t ∈ Set.Ioo (0 : ℝ) r, p + t • n ∈ annulus2D U ∧ p - t • n ∈ U) := Iff.rfl

private lemma diskOpen2D_eq_ball (R : ℝ) : diskOpen2D R = Metric.ball 0 R := by
  ext x; simp [mem_diskOpen2D, Metric.mem_ball, dist_zero_right]

private lemma mem_annulus2D_diskOpen2D {R : ℝ} (hR0 : 0 < R) {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ annulus2D (diskOpen2D R) ↔ R < ‖x‖ ∧ ‖x‖ < exteriorCircleRadius := by
  rw [mem_annulus2D, mem_diskOpen2D, diskOpen2D_eq_ball, closure_ball _ hR0.ne',
    Metric.mem_closedBall, dist_zero_right, not_le, and_comm]

/-- Any concentric open disk `diskOpen2D R` (`0 < R < exteriorCircleRadius`) equals the interior
of its closure and has connected surrounding annular layer `annulus2D (diskOpen2D R)`. -/
theorem diskOpen2D_regular_and_annulus_connected {R : ℝ} (hR0 : 0 < R)
    (hR1 : R < exteriorCircleRadius) :
    interior (closure (diskOpen2D R)) = diskOpen2D R ∧ IsConnected (annulus2D (diskOpen2D R)) := by
  refine ⟨?_, IsPathConnected.isConnected ?_⟩
  · rw [diskOpen2D_eq_ball, closure_ball _ hR0.ne', interior_closedBall _ hR0.ne']
  · let rMid := (R + exteriorCircleRadius) / 2
    have hMid : R < rMid ∧ rMid < exteriorCircleRadius :=
      ⟨by dsimp [rMid]; linarith, by dsimp [rMid]; linarith⟩
    have hx₀ : rMid • unitDir2D 0 ∈ annulus2D (diskOpen2D R) := by
      rw [mem_annulus2D_diskOpen2D hR0, norm_smul,
        Real.norm_of_nonneg (hR0.trans hMid.1).le, norm_unitDir2D, mul_one]; exact hMid
    refine ⟨rMid • unitDir2D 0, hx₀, fun y hy ↦ ?_⟩
    obtain ⟨hy_lo, hy_hi⟩ := (mem_annulus2D_diskOpen2D hR0).mp hy
    let θ := Complex.arg (BoundaryElement.toComplex y)
    have hy_polar : ‖y‖ • unitDir2D θ = y := by
      have hz := BoundaryElement.norm_toComplex y; ext i; fin_cases i
      · change ‖y‖ * Real.cos θ = y 0; rw [← hz, Complex.norm_mul_cos_arg]; rfl
      · change ‖y‖ * Real.sin θ = y 1; rw [← hz, Complex.norm_mul_sin_arg]; rfl
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ ((1 - t) * rMid + t * ‖y‖) • unitDir2D (t * θ)
    have hcont : Continuous γ := (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)).smul
      (continuous_unitDir2D.comp (continuous_id.mul continuous_const))
    refine JoinedIn.ofLine hcont.continuousOn (by simp [γ]) (by simp [γ, hy_polar]) ?_
    rintro _ ⟨t, ht, rfl⟩
    have hrad : R < (1 - t) * rMid + t * ‖y‖ ∧ (1 - t) * rMid + t * ‖y‖ < exteriorCircleRadius := by
      rcases eq_or_lt_of_le ht.2 with rfl | ht1; · simp [hy_lo, hy_hi]
      · have h1t : 0 < 1 - t := sub_pos.mpr ht1; exact ⟨by nlinarith [ht.1], by nlinarith [ht.1]⟩
    rw [mem_annulus2D_diskOpen2D hR0, norm_smul,
      Real.norm_of_nonneg (hR0.trans hrad.1).le, norm_unitDir2D, mul_one]; exact hrad

/-- Radial unit vector `(1 / R) • p` satisfies `IsOutwardUnitNormal2D` at every boundary point
`p` (`‖p‖ = R`) of `diskOpen2D R` for `0 < R < exteriorCircleRadius`. -/
theorem isOutwardUnitNormal2D_diskOpen2D {R : ℝ} (hR0 : 0 < R) (hR1 : R < exteriorCircleRadius)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ = R) :
    IsOutwardUnitNormal2D (diskOpen2D R) p ((1 / R) • p) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), hp, one_div_mul_cancel hR0.ne']
  · intro ε hε; refine ⟨2 * R * ε, by positivity, fun q hq hqp ↦ ?_⟩
    have hq_norm : ‖q‖ = R := by
      rwa [diskOpen2D_eq_ball, frontier_ball _ hR0.ne', Metric.mem_sphere, dist_zero_right] at hq
    have h2 : inner ℝ (q - p) p = -(‖q - p‖ ^ 2 / 2) := by
      have h := norm_add_sq_real p (q - p)
      rw [add_sub_cancel, real_inner_comm, hq_norm, hp] at h; linarith
    have habs : |inner ℝ (q - p) ((1 / R) • p)| = ‖q - p‖ ^ 2 / (2 * R) := by
      rw [inner_smul_right, h2, abs_mul, abs_of_pos (by positivity : 0 < 1 / R), abs_neg,
        abs_of_nonneg (div_nonneg (sq_nonneg _) (by norm_num))]; ring
    rw [habs, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (q - p), mul_le_mul_of_nonneg_right hqp.le (norm_nonneg (q - p))]
  · refine ⟨min R (exteriorCircleRadius - R), lt_min hR0 (sub_pos.mpr hR1), fun t ht ↦ ?_⟩
    have htR : t < R := lt_of_lt_of_le ht.2 (min_le_left _ _)
    have hpos : ‖p + t • ((1 / R) • p)‖ = R + t := by
      rw [show p + t • ((1 / R) • p) = (1 + t / R) • p by rw [add_smul, one_smul, smul_smul,
          mul_one_div], norm_smul, Real.norm_of_nonneg (by have := ht.1; positivity), hp]
      field_simp [hR0.ne']
    have hneg : ‖p - t • ((1 / R) • p)‖ = R - t := by
      rw [show p - t • ((1 / R) • p) = (1 - t / R) • p by rw [sub_smul, one_smul, smul_smul,
          mul_one_div], norm_smul, Real.norm_of_nonneg (sub_pos.mpr ((div_lt_one hR0).mpr
          htR)).le, hp]; field_simp [hR0.ne']
    exact ⟨(mem_annulus2D_diskOpen2D hR0).mpr ⟨by linarith [ht.1],
      by linarith [ht.2, min_le_right R (exteriorCircleRadius - R)]⟩,
      by rw [mem_diskOpen2D, hneg]; linarith [ht.1]⟩

private lemma eq_inner_smul_add_clockwiseRot2D {p v : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ = 1) :
    v = inner ℝ v p • p + inner ℝ v (BoundaryElement.clockwiseRot2D p) •
      BoundaryElement.clockwiseRot2D p := by
  have hp2 : p 0 ^ 2 + p 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hp
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h; simpa [Real.norm_eq_abs, sq_abs] using h
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      BoundaryElement.clockwiseRot2D_apply_zero, BoundaryElement.clockwiseRot2D_apply_one] <;>
    first | linear_combination -v 0 * hp2 | linear_combination -v 1 * hp2

private lemma norm_smul_add_clockwiseRot2D_sq (p : EuclideanSpace ℝ (Fin 2)) (x y : ℝ) :
    ‖x • p + y • BoundaryElement.clockwiseRot2D p‖ ^ 2 = (x ^ 2 + y ^ 2) * ‖p‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    real_inner_smul_left, real_inner_smul_right, BoundaryElement.inner_clockwiseRot2D_self,
    BoundaryElement.norm_clockwiseRot2D]; nlinarith [sq_abs x, sq_abs y]

/-- Uniqueness of `IsOutwardUnitNormal2D` on `diskOpen2D R`: every vector `n` satisfying
`IsOutwardUnitNormal2D (diskOpen2D R) p n` at `‖p‖ = R` (`0 < R`) equals `(1 / R) • p`. -/
theorem isOutwardUnitNormal2D_diskOpen2D_unique {R : ℝ} (hR0 : 0 < R)
    {p n : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ = R)
    (hn : IsOutwardUnitNormal2D (diskOpen2D R) p n) : n = (1 / R) • p := by
  let p₀ : EuclideanSpace ℝ (Fin 2) := (1 / R) • p; let u := BoundaryElement.clockwiseRot2D p₀
  have hp₀ : ‖p₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hp, one_div_mul_cancel hR0.ne']
  have horth_rot : inner ℝ (BoundaryElement.clockwiseRot2D p) n = 0 := by
    by_contra hne
    set c := |inner ℝ (BoundaryElement.clockwiseRot2D p) n|; have hc : 0 < c := abs_pos.mpr hne
    obtain ⟨δ, hδ, hsec⟩ := hn.2.1 (c / (4 * R)) (by positivity)
    set s := min (1 / 2) (min (δ / (4 * R)) (c / (4 * R)))
    have hs0 : 0 < s := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    have hs1 : s ≤ 1 / 2 := min_le_left _ _
    set r := Real.sqrt (1 - s ^ 2); let w := BoundaryElement.clockwiseRot2D p
    let q := r • p + s • w
    have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
    have hr_sq : r ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by nlinarith)
    have hr_le : r ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
    have h1r : 1 - r ≤ s ^ 2 := by nlinarith
    have hq_mem : q ∈ frontier (diskOpen2D R) := by
      rw [diskOpen2D_eq_ball, frontier_ball _ hR0.ne', Metric.mem_sphere, dist_zero_right]
      have hq_sq : ‖q‖ ^ 2 = R ^ 2 := by
        rw [show q = r • p + s • w from rfl, norm_smul_add_clockwiseRot2D_sq, hp]; nlinarith
      nlinarith [norm_nonneg q]
    have hqp_eq : q - p = (r - 1) • p + s • w := by simp only [q, sub_smul, one_smul]; abel
    have hqp_le : ‖q - p‖ ≤ 2 * s * R := by
      have hqp_sq : ‖q - p‖ ^ 2 ≤ (2 * s * R) ^ 2 := by
        rw [hqp_eq, norm_smul_add_clockwiseRot2D_sq, hp]; nlinarith [sq_nonneg R]
      nlinarith [norm_nonneg (q - p), mul_pos (mul_pos zero_lt_two hs0) hR0]
    have hqp_lt : ‖q - p‖ < δ := by
      have hsδ : s ≤ δ / (4 * R) := (min_le_right _ _).trans (min_le_left _ _)
      have hdivδ := mul_div_cancel₀ δ (by positivity : 4 * R ≠ 0); nlinarith
    have hinner : s * inner ℝ w n = inner ℝ (q - p) n + (1 - r) * inner ℝ p n := by
      rw [hqp_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring
    have hpn_le : |inner ℝ p n| ≤ R := by simpa [hp, hn.1] using abs_real_inner_le_norm p n
    have h_abs : s * c ≤ c / (4 * R) * (2 * s * R) + s ^ 2 * R := by
      have htri : |s * inner ℝ w n| ≤ |inner ℝ (q - p) n| + (1 - r) * |inner ℝ p n| := by
        rw [hinner]; simpa only [abs_mul, abs_of_nonneg (sub_nonneg.mpr hr_le)] using
          abs_add_le (inner ℝ (q - p) n) ((1 - r) * inner ℝ p n)
      rw [abs_mul, abs_of_pos hs0] at htri
      exact htri.trans (add_le_add ((hsec q hq_mem hqp_lt).trans (by gcongr)) (by gcongr))
    have h1 : c / (4 * R) * (2 * s * R) = s * (c / 2) := by field_simp [hR0.ne']; ring
    have hsR : s * R ≤ c / 4 := by
      have hsε : s ≤ c / (4 * R) := (min_le_right _ _).trans (min_le_right _ _)
      nlinarith [mul_div_cancel₀ c (by positivity : 4 * R ≠ 0)]
    nlinarith
  have horth_u : inner ℝ n u = 0 := by rw [real_inner_comm, show u = (1 / R) •
    BoundaryElement.clockwiseRot2D p by ext i; fin_cases i <;> simp [u, p₀],
    real_inner_smul_left, horth_rot, mul_zero]
  have hn_col : n = inner ℝ n p₀ • p₀ := by
    have h := eq_inner_smul_add_clockwiseRot2D hp₀ (v := n)
    rwa [show BoundaryElement.clockwiseRot2D p₀ = u from rfl, horth_u, zero_smul, add_zero] at h
  have hcoeff_abs : |inner ℝ n p₀| = 1 := by
    have hnorm := congrArg norm hn_col
    rw [hn.1, norm_smul, Real.norm_eq_abs, hp₀, mul_one] at hnorm; exact hnorm.symm
  rcases (abs_eq zero_le_one).mp hcoeff_abs with hpos | hneg
  · rw [hn_col, hpos, one_smul]
  · exfalso; obtain ⟨r, hr0, hr_ray⟩ := hn.2.2; set t := min (r / 2) (R / 2)
    have ht_mem : t ∈ Set.Ioo (0 : ℝ) r :=
      ⟨lt_min (half_pos hr0) (half_pos hR0), lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr0)⟩
    have hnorm_lt : ‖p + t • n‖ < R := by
      have htR : t < R := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hR0)
      rw [hn_col, hneg, neg_one_smul, show p + t • (-p₀) = (1 - t / R) • p by
          rw [sub_smul, one_smul]; simp [p₀, smul_smul, sub_eq_add_neg, div_eq_mul_inv],
        norm_smul, Real.norm_of_nonneg (sub_pos.mpr ((div_lt_one hR0).mpr htR)).le, hp]
      nlinarith [mul_div_cancel₀ t hR0.ne', ht_mem.1]
    exact (hr_ray t ht_mem).1.2 (subset_closure (mem_diskOpen2D.mpr hnorm_lt))

end BoundaryConditions

/-! ### Section 3: Cylindrical `e^{i \beta z}` Reduction to 2D Helmholtz Equations -/

section CylindricalReduction

/-- Two-dimensional coordinate partial derivative `∂_i f(x) = Df(x)(e_i)`. -/
noncomputable def partialDeriv2DC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 2) (f : EuclideanSpace ℝ (Fin 2) → E) (x : EuclideanSpace ℝ (Fin 2)) : E :=
  fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))

@[grind =] lemma partialDeriv2DC_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 2) (f : EuclideanSpace ℝ (Fin 2) → E) (x : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv2DC i f x = fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) := rfl

@[simp] lemma partialDeriv2DC_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv2DC i (0 : EuclideanSpace ℝ (Fin 2) → E) x = 0 := by simp [partialDeriv2DC]

@[simp] lemma partialDeriv2DC_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 2) (c : E) (x : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv2DC i (fun _ ↦ c) x = 0 := by simp [partialDeriv2DC]

private lemma partialDeriv2DC_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : EuclideanSpace ℝ (Fin 2) → E} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 2) :
    partialDeriv2DC i (fun y ↦ f y - g y) x = partialDeriv2DC i f x - partialDeriv2DC i g x := by
  change fderiv ℝ (f - g) x (EuclideanSpace.single i (1 : ℝ)) = _; rw [fderiv_sub hf hg]; rfl

/-- Complex scalar multiplication pulls out of `partialDeriv2DC`. -/
lemma partialDeriv2DC_smul_complex {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (c : ℂ)
    {f : EuclideanSpace ℝ (Fin 2) → F} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f x) (i : Fin 2) :
    partialDeriv2DC i (fun y ↦ c • f y) x = c • partialDeriv2DC i f x := by
  let L : F →L[ℝ] F := (c • ContinuousLinearMap.id ℂ F).restrictScalars ℝ
  have hcomp : HasFDerivAt (fun y ↦ L (f y)) (L.comp (fderiv ℝ f x)) x :=
    L.hasFDerivAt.comp x hf.hasFDerivAt
  rw [partialDeriv2DC, show (fun y ↦ c • f y) = fun y ↦ L (f y) from rfl, hcomp.fderiv]; rfl

private lemma partialDeriv2DC_const_mul (c : ℂ) {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f x) (i : Fin 2) :
    partialDeriv2DC i (fun y ↦ c * f y) x = c * partialDeriv2DC i f x := by
  simpa only [smul_eq_mul] using partialDeriv2DC_smul_complex c hf i

/-- Pointwise agreement on a neighborhood preserves `partialDeriv2DC`. -/
lemma partialDeriv2DC_congr_nhds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : EuclideanSpace ℝ (Fin 2) → E} {x : EuclideanSpace ℝ (Fin 2)}
    (hfg : f =ᶠ[nhds x] g) (i : Fin 2) : partialDeriv2DC i f x = partialDeriv2DC i g x := by
  rw [partialDeriv2DC, hfg.fderiv_eq, partialDeriv2DC]

private lemma partialDeriv2DC_mul {φ ψ : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x)
    (i : Fin 2) : partialDeriv2DC i (fun y ↦ φ y * ψ y) x =
      partialDeriv2DC i φ x * ψ x + φ x * partialDeriv2DC i ψ x := by
  have hmul : HasFDerivAt (fun y ↦ φ y * ψ y) (φ x • fderiv ℝ ψ x + ψ x • fderiv ℝ φ x) x :=
    hφ.hasFDerivAt.mul hψ.hasFDerivAt
  rw [partialDeriv2DC, hmul.fderiv]
  simp only [FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul, partialDeriv2DC]; ring

/-- Two-dimensional scalar Laplacian `Δ u = ∂₀² u + ∂₁² u` on `EuclideanSpace ℝ (Fin 2) → ℂ`. -/
noncomputable def laplacian2DC (u : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  partialDeriv2DC 0 (partialDeriv2DC 0 u) x + partialDeriv2DC 1 (partialDeriv2DC 1 u) x

@[grind =] lemma laplacian2DC_apply (u : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : laplacian2DC u x =
      partialDeriv2DC 0 (partialDeriv2DC 0 u) x + partialDeriv2DC 1 (partialDeriv2DC 1 u) x := rfl

@[simp] lemma laplacian2DC_zero (x : EuclideanSpace ℝ (Fin 2)) : laplacian2DC 0 x = 0 := by
  rw [laplacian2DC_apply, show partialDeriv2DC 0 (0 : EuclideanSpace ℝ (Fin 2) → ℂ) = 0 from
    funext (partialDeriv2DC_zero 0), show partialDeriv2DC 1 (0 : EuclideanSpace ℝ (Fin 2) → ℂ) = 0
    from funext (partialDeriv2DC_zero 1)]; simp

@[simp] lemma laplacian2DC_const (c : ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    laplacian2DC (fun _ ↦ c) x = 0 := by
  rw [laplacian2DC_apply, show partialDeriv2DC 0 (fun _ ↦ c) = 0 from
    funext (partialDeriv2DC_const 0 c), show partialDeriv2DC 1 (fun _ ↦ c) = 0 from
    funext (partialDeriv2DC_const 1 c)]; simp

/-- Complex scalar multiplication pulls out of `laplacian2DC` for `C²` functions. -/
lemma laplacian2DC_smul (c : ℂ) {u : EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiffAt ℝ 2 u x) : laplacian2DC (fun y ↦ c * u y) x = c * laplacian2DC u x := by
  have h1 : ∀ i : Fin 2, DifferentiableAt ℝ (partialDeriv2DC i u) x := fun i ↦
    (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i (1 : ℝ))).differentiableAt.comp x
      ((hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
  have hev : ∀ i : Fin 2, partialDeriv2DC i (fun y ↦ c * u y) =ᶠ[nhds x]
      fun y ↦ c * partialDeriv2DC i u y := fun i ↦ (hu.eventually (by norm_num)).mono fun _ hy ↦
    partialDeriv2DC_const_mul c (hy.differentiableAt (by norm_num)) i
  rw [laplacian2DC_apply, laplacian2DC_apply, partialDeriv2DC_congr_nhds (hev 0) 0,
    partialDeriv2DC_congr_nhds (hev 1) 1, partialDeriv2DC_const_mul c (h1 0) 0,
    partialDeriv2DC_const_mul c (h1 1) 1]; ring

/-- Extrusion of a 2D complex vector field `f` into 3D with axial `e^{i β z}` harmonic factor. -/
noncomputable def cylindricalHarmonicField (β : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → Electromagnetism.Vec3C)
    (x : Electromagnetism.Vec3R) : Electromagnetism.Vec3C :=
  Complex.exp (Complex.I * (β : ℂ) * (x 2 : ℂ)) • f !₂[x 0, x 1]

@[simp, grind =] lemma cylindricalHarmonicField_apply (β : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → Electromagnetism.Vec3C) (x : Electromagnetism.Vec3R) :
    cylindricalHarmonicField β f x =
      Complex.exp (Complex.I * (β : ℂ) * (x 2 : ℂ)) • f !₂[x 0, x 1] := rfl

private lemma div3DC_congr_nhds {u v : Electromagnetism.Vec3R → Electromagnetism.Vec3C}
    {x : Electromagnetism.Vec3R} (huv : u =ᶠ[nhds x] v) :
    Electromagnetism.div3DC u x = Electromagnetism.div3DC v x := by
  rw [Electromagnetism.div3DC_def, Electromagnetism.div3DC_def]
  exact Finset.sum_congr rfl fun i _ ↦
    Electromagnetism.partialDerivC_congr_nhds (huv.mono fun _ hy ↦ congr_fun hy i) i

/-- Every `C²` solution `(E, H)` of `SatisfiesScalarMaxwell` on an open set `Ω` with nonzero
`ω, eps, mu` is divergence-free on `Ω`. -/
theorem div3DC_eq_zero_of_satisfiesScalarMaxwell {Ω : Set Electromagnetism.Vec3R}
    (hΩ : IsOpen Ω) {ω eps mu : ℝ} (hω : ω ≠ 0) (heps : eps ≠ 0) (hmu : mu ≠ 0)
    {E H : Electromagnetism.Vec3R → Electromagnetism.Vec3C}
    (hE : ContDiffOn ℝ 2 E Ω) (hH : ContDiffOn ℝ 2 H Ω)
    (hMax : SatisfiesScalarMaxwell Ω ω eps mu E H) {x : Electromagnetism.Vec3R} (hx : x ∈ Ω) :
    Electromagnetism.div3DC E x = 0 ∧ Electromagnetism.div3DC H x = 0 := by
  have hE_at := hE.contDiffAt (hΩ.mem_nhds hx); have hH_at := hH.contDiffAt (hΩ.mem_nhds hx)
  have hevE : Electromagnetism.curl3DC E =ᶠ[nhds x] fun y ↦ (Complex.I * (ω : ℂ) * (mu : ℂ)) •
    H y := Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦ (hMax y hy).1
  have hevH : Electromagnetism.curl3DC H =ᶠ[nhds x] fun y ↦ (-Complex.I * (ω : ℂ) * (eps : ℂ)) •
    E y := Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦ (hMax y hy).2
  have hdivH : (Complex.I * (ω : ℂ) * (mu : ℂ)) * Electromagnetism.div3DC H x = 0 := by
    rw [← Electromagnetism.div3DC_smul _ (hH_at.differentiableAt (by norm_num)),
      ← div3DC_congr_nhds hevE]; exact Electromagnetism.div3DC_curl3DC hE_at
  have hdivE : (-Complex.I * (ω : ℂ) * (eps : ℂ)) * Electromagnetism.div3DC E x = 0 := by
    rw [← Electromagnetism.div3DC_smul _ (hE_at.differentiableAt (by norm_num)),
      ← div3DC_congr_nhds hevH]; exact Electromagnetism.div3DC_curl3DC hH_at
  exact ⟨(mul_eq_zero.mp hdivE).resolve_left (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr
      Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hω)) (Complex.ofReal_ne_zero.mpr heps)),
    (mul_eq_zero.mp hdivH).resolve_left (mul_ne_zero (mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr hω)) (Complex.ofReal_ne_zero.mpr hmu))⟩

/-- Every `C¹` (in particular `C²`) solution `(E, H)` of `SatisfiesScalarMaxwell` on an open set
`Ω` satisfies `∇ × (∇ × E) = ω² μ ε E` and `∇ × (∇ × H) = ω² μ ε H`. -/
theorem curlCurl3DC_eq_of_satisfiesScalarMaxwell {Ω : Set Electromagnetism.Vec3R}
    (hΩ : IsOpen Ω) {ω eps mu : ℝ} {E H : Electromagnetism.Vec3R → Electromagnetism.Vec3C}
    (hE : ContDiffOn ℝ 1 E Ω) (hH : ContDiffOn ℝ 1 H Ω)
    (hMax : SatisfiesScalarMaxwell Ω ω eps mu E H) {x : Electromagnetism.Vec3R} (hx : x ∈ Ω) :
    Electromagnetism.curlCurl3DC E x = ((ω : ℂ) ^ 2 * (mu : ℂ) * (eps : ℂ)) • E x ∧
      Electromagnetism.curlCurl3DC H x = ((ω : ℂ) ^ 2 * (mu : ℂ) * (eps : ℂ)) • H x := by
  have hevE : Electromagnetism.curl3DC E =ᶠ[nhds x] fun y ↦ (Complex.I * (ω : ℂ) * (mu : ℂ)) •
    H y := Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦ (hMax y hy).1
  have hevH : Electromagnetism.curl3DC H =ᶠ[nhds x] fun y ↦ (-Complex.I * (ω : ℂ) * (eps : ℂ)) •
    E y := Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦ (hMax y hy).2
  have hc : (Complex.I * (ω : ℂ) * (mu : ℂ)) * (-Complex.I * (ω : ℂ) * (eps : ℂ)) =
      (ω : ℂ) ^ 2 * (mu : ℂ) * (eps : ℂ) := by
    calc (Complex.I * (ω : ℂ) * (mu : ℂ)) * (-Complex.I * (ω : ℂ) * (eps : ℂ))
        = -(Complex.I ^ 2) * (ω : ℂ) ^ 2 * (mu : ℂ) * (eps : ℂ) := by ring
      _ = (ω : ℂ) ^ 2 * (mu : ℂ) * (eps : ℂ) := by rw [Complex.I_sq]; ring
  exact ⟨by rw [Electromagnetism.curlCurl3DC_def, Electromagnetism.curl3DC_congr_nhds hevE,
      Electromagnetism.curl3DC_smul _ ((hH.contDiffAt (hΩ.mem_nhds hx)).differentiableAt
        one_ne_zero), (hMax x hx).2, smul_smul, hc],
    by rw [Electromagnetism.curlCurl3DC_def, Electromagnetism.curl3DC_congr_nhds hevH,
      Electromagnetism.curl3DC_smul _ ((hE.contDiffAt (hΩ.mem_nhds hx)).differentiableAt
        one_ne_zero), (hMax x hx).1, smul_smul, mul_comm, hc]⟩

private noncomputable def proj2DCLM :
    Electromagnetism.Vec3R →L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := !₂[x 0, x 1]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp
  cont := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ by fin_cases i <;> exact continuous_apply _)

private lemma partialDerivC_axialExp_mul {g : EuclideanSpace ℝ (Fin 2) → ℂ} (β : ℝ)
    {x : Electromagnetism.Vec3R} (hg : DifferentiableAt ℝ g !₂[x 0, x 1]) :
    (Electromagnetism.partialDerivC 0
        (fun y ↦ Complex.exp (Complex.I * (β : ℂ) * (y 2 : ℂ)) * g !₂[y 0, y 1]) x =
        Complex.exp (Complex.I * (β : ℂ) * (x 2 : ℂ)) * partialDeriv2DC 0 g !₂[x 0, x 1]) ∧
    (Electromagnetism.partialDerivC 1
        (fun y ↦ Complex.exp (Complex.I * (β : ℂ) * (y 2 : ℂ)) * g !₂[y 0, y 1]) x =
        Complex.exp (Complex.I * (β : ℂ) * (x 2 : ℂ)) * partialDeriv2DC 1 g !₂[x 0, x 1]) ∧
    (Electromagnetism.partialDerivC 2
        (fun y ↦ Complex.exp (Complex.I * (β : ℂ) * (y 2 : ℂ)) * g !₂[y 0, y 1]) x =
        Complex.I * (β : ℂ) * Complex.exp (Complex.I * (β : ℂ) * (x 2 : ℂ)) * g !₂[x 0, x 1]) := by
  let L2 := Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2)
  have hexp_fd : HasFDerivAt
      (fun y : Electromagnetism.Vec3R ↦ Complex.exp (Complex.I * (β : ℂ) * (y 2 : ℂ)))
      ((Complex.I * (β : ℂ) * Complex.exp (Complex.I * (β : ℂ) * (x 2 : ℂ))) • L2) x := by
    refine ((Complex.hasDerivAt_exp _).comp_hasFDerivAt x (L2.hasFDerivAt.const_smul
      (Complex.I * (β : ℂ)))).congr_fderiv ?_; ext v; simp [L2, smul_eq_mul]; ring
  have hg_fd : HasFDerivAt (fun y : Electromagnetism.Vec3R ↦ g !₂[y 0, y 1])
      ((fderiv ℝ g !₂[x 0, x 1]).comp proj2DCLM) x := hg.hasFDerivAt.comp x proj2DCLM.hasFDerivAt
  have hb0 : proj2DCLM (Electromagnetism.stdBasisR 0) = EuclideanSpace.single 0 (1 : ℝ) := by
    ext j; fin_cases j <;> simp [proj2DCLM, Electromagnetism.stdBasisR_apply]
  have hb1 : proj2DCLM (Electromagnetism.stdBasisR 1) = EuclideanSpace.single 1 (1 : ℝ) := by
    ext j; fin_cases j <;> simp [proj2DCLM, Electromagnetism.stdBasisR_apply]
  have hb2 : proj2DCLM (Electromagnetism.stdBasisR 2) = 0 := by
    ext j; fin_cases j <;> simp [proj2DCLM, Electromagnetism.stdBasisR_apply]
  have hexp_pd : ∀ j : Fin 3, Electromagnetism.partialDerivC j
      (fun y ↦ Complex.exp (Complex.I * (β : ℂ) * (y 2 : ℂ))) x = if j = 2 then
        Complex.I * (β : ℂ) * Complex.exp (Complex.I * (β : ℂ) * (x 2 : ℂ)) else 0 := fun j ↦ by
    rw [Electromagnetism.partialDerivC_apply, hexp_fd.fderiv]; fin_cases j <;>
      simp [L2, Electromagnetism.stdBasisR_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [Electromagnetism.partialDerivC_smul_field hexp_fd.differentiableAt hg_fd.differentiableAt,
      hexp_pd 0]
    simp [Electromagnetism.partialDerivC_apply, hg_fd.fderiv, hb0, partialDeriv2DC_apply]
  · rw [Electromagnetism.partialDerivC_smul_field hexp_fd.differentiableAt hg_fd.differentiableAt,
      hexp_pd 1]
    simp [Electromagnetism.partialDerivC_apply, hg_fd.fderiv, hb1, partialDeriv2DC_apply]
  · rw [Electromagnetism.partialDerivC_smul_field hexp_fd.differentiableAt hg_fd.differentiableAt,
      hexp_pd 2]
    simp [Electromagnetism.partialDerivC_apply, hg_fd.fderiv, hb2]

private lemma contDiffOn_cylindricalHarmonicField {U : Set (EuclideanSpace ℝ (Fin 2))}
    (β : ℝ) {f : EuclideanSpace ℝ (Fin 2) → Electromagnetism.Vec3C} (hf : ContDiffOn ℝ 2 f U) :
    ContDiffOn ℝ 2 (cylindricalHarmonicField β f) (extrudeZ U) :=
  ((Complex.contDiff_exp.comp (contDiff_const.mul ((Complex.ofRealCLM.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2)).contDiff))).contDiffOn).smul
    (hf.comp ((proj2DCLM.contDiff.contDiffOn).mono (Set.subset_univ _)) fun _ hx ↦ hx)

private lemma cylindrical_helmholtz2D_component {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) {β ω eps mu : ℝ} (hω : ω ≠ 0) (heps : eps ≠ 0) (hmu : mu ≠ 0)
    {eVec hVec : EuclideanSpace ℝ (Fin 2) → Electromagnetism.Vec3C}
    (heVec : ContDiffOn ℝ 2 eVec U) (hhVec : ContDiffOn ℝ 2 hVec U)
    (hMax : SatisfiesScalarMaxwell (extrudeZ U) ω eps mu
      (cylindricalHarmonicField β eVec) (cylindricalHarmonicField β hVec))
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ U) :
    laplacian2DC (fun z ↦ eVec z 2) y + ((ω ^ 2 * eps * mu - β ^ 2 : ℝ) : ℂ) * eVec y 2 = 0 := by
  let E := cylindricalHarmonicField β eVec; let x₀ : Electromagnetism.Vec3R := ![y 0, y 1, 0]
  have hx₀_proj : !₂[x₀ 0, x₀ 1] = y := by ext i; fin_cases i <;> rfl
  have hx₀_U : !₂[x₀ 0, x₀ 1] ∈ U := by rwa [hx₀_proj]
  have hx₀_two : x₀ 2 = 0 := rfl
  have hΩ := isOpen_extrudeZ hU; have hE2 := contDiffOn_cylindricalHarmonicField β heVec
  have hH2 := contDiffOn_cylindricalHarmonicField β hhVec
  have hdiv := (div3DC_eq_zero_of_satisfiesScalarMaxwell hΩ hω heps hmu hE2 hH2 hMax hx₀_U).1
  have hcc := (curlCurl3DC_eq_of_satisfiesScalarMaxwell hΩ (hE2.of_le (by norm_num))
    (hH2.of_le (by norm_num)) hMax hx₀_U).1
  have he_comp : ∀ j : Fin 3, ContDiffOn ℝ 2 (fun z ↦ eVec z j) U := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j).contDiff.comp_contDiffOn heVec
  have he_at := fun j : Fin 3 ↦ (he_comp j).contDiffAt (hU.mem_nhds hy)
  have he_diff := fun j : Fin 3 ↦ (he_at j).differentiableAt (by norm_num)
  have he_pd_diff : ∀ i : Fin 2, DifferentiableAt ℝ (partialDeriv2DC i (fun z ↦ eVec z 2)) y :=
    fun i ↦ (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i (1 : ℝ))).differentiableAt.comp
      y (((he_at 2).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
  have hE_pd : ∀ j : Fin 3, ∀ z, !₂[z 0, z 1] ∈ U →
      Electromagnetism.partialDerivC 0 (fun w ↦ E w j) z = Complex.exp (Complex.I * (β : ℂ) *
        (z 2 : ℂ)) * partialDeriv2DC 0 (fun w ↦ eVec w j) !₂[z 0, z 1] ∧
      Electromagnetism.partialDerivC 1 (fun w ↦ E w j) z = Complex.exp (Complex.I * (β : ℂ) *
        (z 2 : ℂ)) * partialDeriv2DC 1 (fun w ↦ eVec w j) !₂[z 0, z 1] ∧
      Electromagnetism.partialDerivC 2 (fun w ↦ E w j) z = Complex.I * (β : ℂ) *
        Complex.exp (Complex.I * (β : ℂ) * (z 2 : ℂ)) * eVec !₂[z 0, z 1] j := fun j z hz ↦
    partialDerivC_axialExp_mul (g := fun w ↦ eVec w j) β
      ((he_comp j).contDiffAt (hU.mem_nhds hz) |>.differentiableAt (by norm_num))
  have hdiv_sum : partialDeriv2DC 0 (fun z ↦ eVec z 0) y +
      partialDeriv2DC 1 (fun z ↦ eVec z 1) y = -(Complex.I * (β : ℂ) * eVec y 2) := by
    rw [Electromagnetism.div3DC_def, Fin.sum_univ_three] at hdiv
    change Electromagnetism.partialDerivC 0 (fun w ↦ E w 0) x₀ + Electromagnetism.partialDerivC 1
      (fun w ↦ E w 1) x₀ + Electromagnetism.partialDerivC 2 (fun w ↦ E w 2) x₀ = 0 at hdiv
    rw [(hE_pd 0 x₀ hx₀_U).1, (hE_pd 1 x₀ hx₀_U).2.1, (hE_pd 2 x₀ hx₀_U).2.2,
      hx₀_proj, hx₀_two] at hdiv; exact eq_neg_of_add_eq_zero_left (by simpa using hdiv)
  have hpd_c1 : Electromagnetism.partialDerivC 0 (fun z ↦ Electromagnetism.curl3DC E z 1) x₀ =
      Complex.I * (β : ℂ) * partialDeriv2DC 0 (fun z ↦ eVec z 0) y -
        partialDeriv2DC 0 (partialDeriv2DC 0 (fun z ↦ eVec z 2)) y := by
    have hev : (fun z ↦ Electromagnetism.curl3DC E z 1) =ᶠ[nhds x₀] fun z ↦
        Complex.exp (Complex.I * (β : ℂ) * (z 2 : ℂ)) * (Complex.I * (β : ℂ) *
          eVec !₂[z 0, z 1] 0 - partialDeriv2DC 0 (fun w ↦ eVec w 2) !₂[z 0, z 1]) := by
      filter_upwards [hΩ.mem_nhds hx₀_U] with z hz
      rw [Electromagnetism.curl3DC_apply_one, (hE_pd 0 z hz).2.2, (hE_pd 2 z hz).1]; ring
    have hg : DifferentiableAt ℝ (fun w ↦ Complex.I * (β : ℂ) * eVec w 0 -
        partialDeriv2DC 0 (fun z ↦ eVec z 2) w) !₂[x₀ 0, x₀ 1] := by
      rw [hx₀_proj]; exact ((he_diff 0).const_mul _).sub (he_pd_diff 0)
    rw [Electromagnetism.partialDerivC_congr_nhds hev 0, (partialDerivC_axialExp_mul β hg).1,
      hx₀_proj, hx₀_two, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
      partialDeriv2DC_sub ((he_diff 0).const_mul _) (he_pd_diff 0) 0,
      partialDeriv2DC_const_mul (Complex.I * (β : ℂ)) (he_diff 0) 0]
  have hpd_c0 : Electromagnetism.partialDerivC 1 (fun z ↦ Electromagnetism.curl3DC E z 0) x₀ =
      partialDeriv2DC 1 (partialDeriv2DC 1 (fun z ↦ eVec z 2)) y -
        Complex.I * (β : ℂ) * partialDeriv2DC 1 (fun z ↦ eVec z 1) y := by
    have hev : (fun z ↦ Electromagnetism.curl3DC E z 0) =ᶠ[nhds x₀] fun z ↦
        Complex.exp (Complex.I * (β : ℂ) * (z 2 : ℂ)) * (partialDeriv2DC 1 (fun w ↦ eVec w 2)
          !₂[z 0, z 1] - Complex.I * (β : ℂ) * eVec !₂[z 0, z 1] 1) := by
      filter_upwards [hΩ.mem_nhds hx₀_U] with z hz
      rw [Electromagnetism.curl3DC_apply_zero, (hE_pd 2 z hz).2.1, (hE_pd 1 z hz).2.2]; ring
    have hg : DifferentiableAt ℝ (fun w ↦ partialDeriv2DC 1 (fun z ↦ eVec z 2) w -
        Complex.I * (β : ℂ) * eVec w 1) !₂[x₀ 0, x₀ 1] := by
      rw [hx₀_proj]; exact (he_pd_diff 1).sub ((he_diff 1).const_mul _)
    rw [Electromagnetism.partialDerivC_congr_nhds hev 1, (partialDerivC_axialExp_mul β hg).2.1,
      hx₀_proj, hx₀_two, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
      partialDeriv2DC_sub (he_pd_diff 1) ((he_diff 1).const_mul _) 1,
      partialDeriv2DC_const_mul (Complex.I * (β : ℂ)) (he_diff 1) 1]
  have hcc2 := congr_fun hcc 2
  rw [Electromagnetism.curlCurl3DC_def, Electromagnetism.curl3DC_apply_two, hpd_c1, hpd_c0,
    Pi.smul_apply, smul_eq_mul, show cylindricalHarmonicField β eVec x₀ 2 = eVec y 2 by
      simp [cylindricalHarmonicField_apply, hx₀_proj, hx₀_two]] at hcc2
  have hrel : Complex.I * (β : ℂ) * (partialDeriv2DC 0 (fun z ↦ eVec z 0) y +
      partialDeriv2DC 1 (fun z ↦ eVec z 1) y) - (partialDeriv2DC 0 (partialDeriv2DC 0
        (fun z ↦ eVec z 2)) y + partialDeriv2DC 1 (partialDeriv2DC 1 (fun z ↦ eVec z 2)) y) =
      (ω : ℂ) ^ 2 * (mu : ℂ) * (eps : ℂ) * eVec y 2 := by linear_combination hcc2
  rw [hdiv_sum] at hrel; rw [laplacian2DC_apply]; push_cast
  linear_combination -hrel - (β : ℂ) ^ 2 * eVec y 2 * Complex.I_sq

/-- Cylindrical `e^{i β z}` reduction theorem: if the extruded fields
`(cylindricalHarmonicField β eVec, cylindricalHarmonicField β hVec)` solve
`SatisfiesScalarMaxwell` on `extrudeZ U` (`U` open, `ω, eps, mu ≠ 0`), then `z ↦ eVec z 2` and
`z ↦ hVec z 2` satisfy `Δ u + (ω² ε μ - β²) u = 0` on `U`. -/
theorem cylindricalReduction_helmholtz2D {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    {β ω eps mu : ℝ} (hω : ω ≠ 0) (heps : eps ≠ 0) (hmu : mu ≠ 0)
    {eVec hVec : EuclideanSpace ℝ (Fin 2) → Electromagnetism.Vec3C}
    (heVec : ContDiffOn ℝ 2 eVec U) (hhVec : ContDiffOn ℝ 2 hVec U)
    (hMax : SatisfiesScalarMaxwell (extrudeZ U) ω eps mu
      (cylindricalHarmonicField β eVec) (cylindricalHarmonicField β hVec))
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ U) :
    laplacian2DC (fun z ↦ eVec z 2) y + ((ω ^ 2 * eps * mu - β ^ 2 : ℝ) : ℂ) * eVec y 2 = 0 ∧
      laplacian2DC (fun z ↦ hVec z 2) y + ((ω ^ 2 * eps * mu - β ^ 2 : ℝ) : ℂ) * hVec y 2 = 0 := by
  have hMax_swap : SatisfiesScalarMaxwell (extrudeZ U) (-ω) mu eps
      (cylindricalHarmonicField β hVec) (cylindricalHarmonicField β eVec) := fun x hx ↦
    ⟨by rw [(hMax x hx).2]; congr 1; push_cast; ring,
     by rw [(hMax x hx).1]; congr 1; push_cast; ring⟩
  exact ⟨cylindrical_helmholtz2D_component hU hω heps hmu heVec hhVec hMax hy,
    by simpa [neg_sq, mul_comm, mul_assoc, mul_left_comm] using
      cylindrical_helmholtz2D_component hU (neg_ne_zero.mpr hω) hmu heps hhVec heVec hMax_swap hy⟩

/-- Dispersion specialization of `cylindricalReduction_helmholtz2D` on `exteriorDomain2D`. -/
theorem cylindricalReduction_exterior_helmholtz2D {r : ScatteringRegime} (hr : IsPhysicalRegime r)
    {eExt hExt : EuclideanSpace ℝ (Fin 2) → Electromagnetism.Vec3C}
    (heExt : ContDiffOn ℝ 2 eExt exteriorDomain2D) (hhExt : ContDiffOn ℝ 2 hExt exteriorDomain2D)
    (hMax : SatisfiesScalarMaxwell (extrudeZ exteriorDomain2D) r.omega r.eps0 r.mu0
      (cylindricalHarmonicField (axialWavenumber r) eExt)
      (cylindricalHarmonicField (axialWavenumber r) hExt))
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ exteriorDomain2D) :
    laplacian2DC (fun z ↦ eExt z 2) y + (extWavenumberSq r : ℂ) * eExt y 2 = 0 ∧
      laplacian2DC (fun z ↦ hExt z 2) y + (extWavenumberSq r : ℂ) * hExt y 2 = 0 := by
  have hr' := (isPhysicalRegime_iff r).mp hr
  simpa only [show r.omega ^ 2 * r.eps0 * r.mu0 - axialWavenumber r ^ 2 = extWavenumberSq r by
    linarith [extWavenumberSq_add_axialWavenumber_sq hr]] using cylindricalReduction_helmholtz2D
    isOpen_exteriorDomain2D hr'.1.ne' hr'.2.2.2.1.ne' hr'.2.2.2.2.1.ne' heExt hhExt hMax hy

/-- Dispersion specialization of `cylindricalReduction_helmholtz2D` on `annulus2D Uimp`. -/
theorem cylindricalReduction_interior_helmholtz2D {r : ScatteringRegime} (hr : IsPhysicalRegime r)
    (Uimp : Set (EuclideanSpace ℝ (Fin 2)))
    {eInt hInt : EuclideanSpace ℝ (Fin 2) → Electromagnetism.Vec3C}
    (heInt : ContDiffOn ℝ 2 eInt (annulus2D Uimp)) (hhInt : ContDiffOn ℝ 2 hInt (annulus2D Uimp))
    (hMax : SatisfiesScalarMaxwell (extrudeZ (annulus2D Uimp)) r.omega r.eps1 r.mu1
      (cylindricalHarmonicField (axialWavenumber r) eInt)
      (cylindricalHarmonicField (axialWavenumber r) hInt))
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ annulus2D Uimp) :
    laplacian2DC (fun z ↦ eInt z 2) y + (intWavenumberSq r : ℂ) * eInt y 2 = 0 ∧
      laplacian2DC (fun z ↦ hInt z 2) y + (intWavenumberSq r : ℂ) * hInt y 2 = 0 := by
  have hr' := (isPhysicalRegime_iff r).mp hr
  simpa only [show r.omega ^ 2 * r.eps1 * r.mu1 - axialWavenumber r ^ 2 = intWavenumberSq r by
    linarith [intWavenumberSq_add_axialWavenumber_sq hr]] using cylindricalReduction_helmholtz2D
    (isOpen_annulus2D Uimp) hr'.1.ne' hr'.2.2.2.2.2.1.ne' hr'.2.2.2.2.2.2.ne' heInt hhInt hMax hy

/-- Complete geometrically and analytically admissible doubly-connected 3D scattering BVP
predicate: `U` is regular (`interior (closure U) = U`) inside `diskOpen2D exteriorCircleRadius`
with connected `annulus2D U`; `ν` is the geometric outward normal on `Γ₁ = extrudeZ (frontier U)`
and radial outward normal on `cylinderSurface exteriorCircle`; `0 < lam` on `Γ₁`; the 2D fields
are `C²` inside, continuous on closures, and the extruded fields solve `Solves3DScatteringBVP`. -/
def IsAdmissibleScatteringBVP (r : ScatteringRegime) (U : Set (EuclideanSpace ℝ (Fin 2)))
    (Γ₁ : Set Electromagnetism.Vec3R) (ν : Electromagnetism.Vec3R → Electromagnetism.Vec3R)
    (lam : Electromagnetism.Vec3R → ℝ)
    (eExt hExt eInt hInt : EuclideanSpace ℝ (Fin 2) → Electromagnetism.Vec3C) : Prop :=
  IsOpen U ∧ U.Nonempty ∧ interior (closure U) = U ∧ closure U ⊆ diskOpen2D exteriorCircleRadius ∧
    IsConnected (annulus2D U) ∧ Γ₁ = extrudeZ (frontier U) ∧
    (∀ x ∈ Γ₁, IsOutwardUnitNormal2D U !₂[x 0, x 1] !₂[ν x 0, ν x 1] ∧ ν x 2 = 0) ∧
    (∀ x ∈ cylinderSurface exteriorCircle,
      ν x = liftNormal3D ((1 / exteriorCircleRadius) • !₂[x 0, x 1])) ∧ (∀ x ∈ Γ₁, 0 < lam x) ∧
    ContDiffOn ℝ 2 eExt exteriorDomain2D ∧ ContDiffOn ℝ 2 hExt exteriorDomain2D ∧
    ContinuousOn eExt (closure exteriorDomain2D) ∧ ContinuousOn hExt (closure exteriorDomain2D) ∧
    ContDiffOn ℝ 2 eInt (annulus2D U) ∧ ContDiffOn ℝ 2 hInt (annulus2D U) ∧
    ContinuousOn eInt (closure (annulus2D U)) ∧ ContinuousOn hInt (closure (annulus2D U)) ∧
    Solves3DScatteringBVP r U Γ₁ (cylinderSurface exteriorCircle) ν lam
      (cylindricalHarmonicField (axialWavenumber r) eExt)
      (cylindricalHarmonicField (axialWavenumber r) hExt)
      (cylindricalHarmonicField (axialWavenumber r) eInt)
      (cylindricalHarmonicField (axialWavenumber r) hInt)

lemma isAdmissibleScatteringBVP_def (r : ScatteringRegime) (U : Set (EuclideanSpace ℝ (Fin 2)))
    (Γ₁ : Set Electromagnetism.Vec3R) (ν : Electromagnetism.Vec3R → Electromagnetism.Vec3R)
    (lam : Electromagnetism.Vec3R → ℝ)
    (eExt hExt eInt hInt : EuclideanSpace ℝ (Fin 2) → Electromagnetism.Vec3C) :
    IsAdmissibleScatteringBVP r U Γ₁ ν lam eExt hExt eInt hInt ↔
    IsOpen U ∧ U.Nonempty ∧ interior (closure U) = U ∧ closure U ⊆ diskOpen2D exteriorCircleRadius ∧
    IsConnected (annulus2D U) ∧ Γ₁ = extrudeZ (frontier U) ∧
    (∀ x ∈ Γ₁, IsOutwardUnitNormal2D U !₂[x 0, x 1] !₂[ν x 0, ν x 1] ∧ ν x 2 = 0) ∧
    (∀ x ∈ cylinderSurface exteriorCircle,
      ν x = liftNormal3D ((1 / exteriorCircleRadius) • !₂[x 0, x 1])) ∧ (∀ x ∈ Γ₁, 0 < lam x) ∧
    ContDiffOn ℝ 2 eExt exteriorDomain2D ∧ ContDiffOn ℝ 2 hExt exteriorDomain2D ∧
    ContinuousOn eExt (closure exteriorDomain2D) ∧ ContinuousOn hExt (closure exteriorDomain2D) ∧
    ContDiffOn ℝ 2 eInt (annulus2D U) ∧ ContDiffOn ℝ 2 hInt (annulus2D U) ∧
    ContinuousOn eInt (closure (annulus2D U)) ∧ ContinuousOn hInt (closure (annulus2D U)) ∧
    Solves3DScatteringBVP r U Γ₁ (cylinderSurface exteriorCircle) ν lam
      (cylindricalHarmonicField (axialWavenumber r) eExt)
      (cylindricalHarmonicField (axialWavenumber r) hExt)
      (cylindricalHarmonicField (axialWavenumber r) eInt)
      (cylindricalHarmonicField (axialWavenumber r) hInt) := Iff.rfl

@[simp, grind =] lemma isAdmissibleScatteringBVP_iff (r : ScatteringRegime)
    (U : Set (EuclideanSpace ℝ (Fin 2))) (Γ₁ : Set Electromagnetism.Vec3R)
    (ν : Electromagnetism.Vec3R → Electromagnetism.Vec3R) (lam : Electromagnetism.Vec3R → ℝ)
    (eExt hExt eInt hInt : EuclideanSpace ℝ (Fin 2) → Electromagnetism.Vec3C) :
    IsAdmissibleScatteringBVP r U Γ₁ ν lam eExt hExt eInt hInt ↔
    IsOpen U ∧ U.Nonempty ∧ interior (closure U) = U ∧ closure U ⊆ diskOpen2D exteriorCircleRadius ∧
    IsConnected (annulus2D U) ∧ Γ₁ = extrudeZ (frontier U) ∧
    (∀ x ∈ Γ₁, IsOutwardUnitNormal2D U !₂[x 0, x 1] !₂[ν x 0, ν x 1] ∧ ν x 2 = 0) ∧
    (∀ x ∈ cylinderSurface exteriorCircle,
      ν x = liftNormal3D ((1 / exteriorCircleRadius) • !₂[x 0, x 1])) ∧ (∀ x ∈ Γ₁, 0 < lam x) ∧
    ContDiffOn ℝ 2 eExt exteriorDomain2D ∧ ContDiffOn ℝ 2 hExt exteriorDomain2D ∧
    ContinuousOn eExt (closure exteriorDomain2D) ∧ ContinuousOn hExt (closure exteriorDomain2D) ∧
    ContDiffOn ℝ 2 eInt (annulus2D U) ∧ ContDiffOn ℝ 2 hInt (annulus2D U) ∧
    ContinuousOn eInt (closure (annulus2D U)) ∧ ContinuousOn hInt (closure (annulus2D U)) ∧
    Solves3DScatteringBVP r U Γ₁ (cylinderSurface exteriorCircle) ν lam
      (cylindricalHarmonicField (axialWavenumber r) eExt)
      (cylindricalHarmonicField (axialWavenumber r) hExt)
      (cylindricalHarmonicField (axialWavenumber r) eInt)
      (cylindricalHarmonicField (axialWavenumber r) hInt) := Iff.rfl

end CylindricalReduction

/-! ### Section 4: Oblique TM Incident Plane Wave -/

section IncidentWave

/-- Two-dimensional scalar TM incident electric wave
`e_{inc}(d̂; x) = (sin θ / √ε₀) exp (i κ₀ (d̂(φ) · x))`. -/
noncomputable def scalarIncidentWave (r : ScatteringRegime) (φ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ((Real.sin r.theta / Real.sqrt r.eps0 : ℝ) : ℂ) *
    Complex.exp (Complex.I * (extWavenumber r : ℂ) * ((inner ℝ (unitDir2D φ) x : ℝ) : ℂ))

@[grind =] lemma scalarIncidentWave_apply (r : ScatteringRegime) (φ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : scalarIncidentWave r φ x =
      ((Real.sin r.theta / Real.sqrt r.eps0 : ℝ) : ℂ) *
        Complex.exp (Complex.I * (extWavenumber r : ℂ) * ((inner ℝ (unitDir2D φ) x : ℝ) : ℂ)) := rfl

/-- Two-dimensional scalar TM incident magnetic wave `h_{inc}(d̂; x) = 0`. -/
def scalarIncidentMagWave (_x : EuclideanSpace ℝ (Fin 2)) : ℂ := 0

@[simp, grind =] lemma scalarIncidentMagWave_apply (x : EuclideanSpace ℝ (Fin 2)) :
    scalarIncidentMagWave x = 0 := rfl

/-- Three-dimensional oblique incidence unit propagation vector
`(sin θ cos φ, sin θ sin φ, cos θ)`. -/
noncomputable def incidentDir3D (r : ScatteringRegime) (φ : ℝ) : Electromagnetism.Vec3R :=
  ![Real.sin r.theta * Real.cos φ, Real.sin r.theta * Real.sin φ, Real.cos r.theta]

@[grind =] lemma incidentDir3D_apply_zero (r : ScatteringRegime) (φ : ℝ) :
    incidentDir3D r φ 0 = Real.sin r.theta * Real.cos φ := rfl
@[grind =] lemma incidentDir3D_apply_one (r : ScatteringRegime) (φ : ℝ) :
    incidentDir3D r φ 1 = Real.sin r.theta * Real.sin φ := rfl
@[grind =] lemma incidentDir3D_apply_two (r : ScatteringRegime) (φ : ℝ) :
    incidentDir3D r φ 2 = Real.cos r.theta := rfl

/-- The 3D oblique incidence direction `incidentDir3D r φ` has unit squared Euclidean norm. -/
theorem normSqR_incidentDir3D (r : ScatteringRegime) (φ : ℝ) :
    Electromagnetism.normSqR (incidentDir3D r φ) = 1 := by
  rw [Electromagnetism.normSqR_eq_sum_sq]
  simp only [incidentDir3D_apply_zero, incidentDir3D_apply_one, incidentDir3D_apply_two]
  calc (Real.sin r.theta * Real.cos φ) ^ 2 + (Real.sin r.theta * Real.sin φ) ^ 2 +
        Real.cos r.theta ^ 2 = Real.sin r.theta ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) +
        Real.cos r.theta ^ 2 := by ring
    _ = 1 := by rw [Real.cos_sq_add_sin_sq]; linarith [Real.cos_sq_add_sin_sq r.theta]

/-- Three-dimensional TM polarization vector orthogonal to `incidentDir3D r φ`. -/
noncomputable def incidentPol3D (r : ScatteringRegime) (φ : ℝ) : Electromagnetism.Vec3C :=
  ![((-Real.cos r.theta * Real.cos φ / Real.sqrt r.eps0 : ℝ) : ℂ),
    ((-Real.cos r.theta * Real.sin φ / Real.sqrt r.eps0 : ℝ) : ℂ),
    ((Real.sin r.theta / Real.sqrt r.eps0 : ℝ) : ℂ)]

lemma incidentPol3D_apply_zero (r : ScatteringRegime) (φ : ℝ) :
    incidentPol3D r φ 0 = ((-Real.cos r.theta * Real.cos φ / Real.sqrt r.eps0 : ℝ) : ℂ) := rfl
lemma incidentPol3D_apply_one (r : ScatteringRegime) (φ : ℝ) :
    incidentPol3D r φ 1 = ((-Real.cos r.theta * Real.sin φ / Real.sqrt r.eps0 : ℝ) : ℂ) := rfl
lemma incidentPol3D_apply_two (r : ScatteringRegime) (φ : ℝ) :
    incidentPol3D r φ 2 = ((Real.sin r.theta / Real.sqrt r.eps0 : ℝ) : ℂ) := rfl

lemma dotProduct_incidentDir3D_pol (r : ScatteringRegime) (φ : ℝ) :
    Electromagnetism.realToComplexVec (incidentDir3D r φ) ⬝ᵥ incidentPol3D r φ = 0 := by
  have hre : (Real.sin r.theta * Real.cos φ) * (-Real.cos r.theta * Real.cos φ / Real.sqrt r.eps0) +
      (Real.sin r.theta * Real.sin φ) * (-Real.cos r.theta * Real.sin φ / Real.sqrt r.eps0) +
      Real.cos r.theta * (Real.sin r.theta / Real.sqrt r.eps0) = 0 := by
    linear_combination -(Real.sin r.theta * Real.cos r.theta / Real.sqrt r.eps0) *
      Real.cos_sq_add_sin_sq φ
  simpa only [dotProduct, Fin.sum_univ_three, Electromagnetism.realToComplexVec_apply,
    incidentDir3D_apply_zero, incidentDir3D_apply_one, incidentDir3D_apply_two,
    incidentPol3D_apply_zero, incidentPol3D_apply_one, incidentPol3D_apply_two,
    ← Complex.ofReal_mul, ← Complex.ofReal_add] using (by exact_mod_cast hre : ((_ : ℝ) : ℂ) = 0)

/-- Three-dimensional oblique TM incident electric field `E_{inc}`. -/
noncomputable def incidentField3D (r : ScatteringRegime) (φ : ℝ)
    (x : Electromagnetism.Vec3R) : Electromagnetism.Vec3C :=
  Electromagnetism.planeWaveField (r.omega * Real.sqrt (r.eps0 * r.mu0))
    (incidentDir3D r φ) (incidentPol3D r φ) x

/-- Three-dimensional oblique TM incident magnetic field `H_{inc}`. -/
noncomputable def incidentMagField3D (r : ScatteringRegime) (φ : ℝ)
    (x : Electromagnetism.Vec3R) : Electromagnetism.Vec3C :=
  ((Real.sqrt r.eps0 / Real.sqrt r.mu0 : ℝ) : ℂ) •
    Electromagnetism.planeWaveMagneticField (r.omega * Real.sqrt (r.eps0 * r.mu0))
      (incidentDir3D r φ) (incidentPol3D r φ) x

private lemma partialDeriv2DC_planeWave2D (κ : ℝ) (φ : ℝ) (y : EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) : partialDeriv2DC i (fun z : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (Complex.I * (κ : ℂ) * ((inner ℝ (unitDir2D φ) z : ℝ) : ℂ))) y =
      Complex.I * (κ : ℂ) * (unitDir2D φ i : ℂ) *
        Complex.exp (Complex.I * (κ : ℂ) * ((inner ℝ (unitDir2D φ) y : ℝ) : ℂ)) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    (Complex.I * (κ : ℂ)) • (Complex.ofRealCLM.comp (innerSL ℝ (unitDir2D φ)))
  have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦
      Complex.I * (κ : ℂ) * ((inner ℝ (unitDir2D φ) z : ℝ) : ℂ)) L y := by
    rw [show (fun z ↦ Complex.I * (κ : ℂ) * ((inner ℝ (unitDir2D φ) z : ℝ) : ℂ)) = fun z ↦ L z from
      funext fun z ↦ by simp [L, innerSL_apply_apply, smul_eq_mul]]; exact L.hasFDerivAt
  have hexp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (Complex.I * (κ : ℂ) * ((inner ℝ (unitDir2D φ) z : ℝ) : ℂ)))
      (Complex.exp (Complex.I * (κ : ℂ) * ((inner ℝ (unitDir2D φ) y : ℝ) : ℂ)) • L) y :=
    (Complex.hasDerivAt_exp _).comp_hasFDerivAt y hlin
  rw [partialDeriv2DC_apply, hexp.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    innerSL_apply_apply, smul_eq_mul, L]
  rw [show inner ℝ (unitDir2D φ) (EuclideanSpace.single i (1 : ℝ)) = unitDir2D φ i by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; fin_cases i <;> simp [EuclideanSpace.single]]; ring

/-- The scalar TM incident wave solves the 2D Helmholtz equation `Δ e_{inc} + κ₀² e_{inc} = 0`. -/
theorem laplacian2DC_scalarIncidentWave_add {r : ScatteringRegime} (hr : IsPhysicalRegime r)
    (φ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    laplacian2DC (scalarIncidentWave r φ) x +
      (extWavenumberSq r : ℂ) * scalarIncidentWave r φ x = 0 := by
  let κ := extWavenumber r
  let f : EuclideanSpace ℝ (Fin 2) → ℂ := fun z ↦
    Complex.exp (Complex.I * (κ : ℂ) * ((inner ℝ (unitDir2D φ) z : ℝ) : ℂ))
  have hlin_eq : (fun z : EuclideanSpace ℝ (Fin 2) ↦
      Complex.I * (κ : ℂ) * ((inner ℝ (unitDir2D φ) z : ℝ) : ℂ)) = fun z ↦
      ((Complex.I * (κ : ℂ)) • (Complex.ofRealCLM.comp (innerSL ℝ (unitDir2D φ)))) z :=
    funext fun z ↦ by simp [innerSL_apply_apply, smul_eq_mul]
  have hf_diff : DifferentiableAt ℝ f x := Complex.differentiableAt_exp.comp x
    (by rw [hlin_eq]; exact ContinuousLinearMap.differentiableAt _)
  have h1 : ∀ i : Fin 2, partialDeriv2DC i f =
      fun y ↦ (Complex.I * (κ : ℂ) * (unitDir2D φ i : ℂ)) * f y :=
    fun i ↦ funext fun y ↦ partialDeriv2DC_planeWave2D κ φ y i
  have h2 : ∀ i : Fin 2, partialDeriv2DC i (partialDeriv2DC i f) x =
      -((κ : ℂ) ^ 2 * (unitDir2D φ i : ℂ) ^ 2) * f x := fun i ↦ by
    rw [h1 i, partialDeriv2DC_const_mul _ hf_diff i, h1 i]
    calc (Complex.I * (κ : ℂ) * (unitDir2D φ i : ℂ)) * ((Complex.I * (κ : ℂ) *
          (unitDir2D φ i : ℂ)) * f x) = Complex.I ^ 2 * (κ : ℂ) ^ 2 *
          (unitDir2D φ i : ℂ) ^ 2 * f x := by ring
      _ = -((κ : ℂ) ^ 2 * (unitDir2D φ i : ℂ) ^ 2) * f x := by rw [Complex.I_sq]; ring
  have hlap_f : laplacian2DC f x = -((κ : ℂ) ^ 2) * f x := by
    rw [laplacian2DC_apply, h2 0, h2 1]
    have htrig : (unitDir2D φ 0 : ℂ) ^ 2 + (unitDir2D φ 1 : ℂ) ^ 2 = 1 := by
      exact_mod_cast (by simp [unitDir2D_apply_zero, unitDir2D_apply_one, Real.cos_sq_add_sin_sq])
    linear_combination -((κ : ℂ) ^ 2) * f x * htrig
  have hf_c2 : ContDiffAt ℝ 2 f x :=
    (Complex.contDiff_exp.comp (by rw [hlin_eq]; exact ContinuousLinearMap.contDiff _)).contDiffAt
  have hsw : scalarIncidentWave r φ = fun z ↦ ((Real.sin r.theta / Real.sqrt r.eps0 : ℝ) : ℂ) *
      f z := funext fun z ↦ scalarIncidentWave_apply r φ z
  have hksq : (κ : ℂ) ^ 2 = (extWavenumberSq r : ℂ) := by exact_mod_cast extWavenumber_sq_eq hr
  rw [hsw, laplacian2DC_smul _ hf_c2, hlap_f, hksq]; ring

/-- The 3D oblique TM incident pair `(incidentField3D r φ, incidentMagField3D r φ)` satisfies
`SatisfiesScalarMaxwell` globally on `ℝ³`. -/
theorem satisfiesScalarMaxwell_incidentField3D {r : ScatteringRegime} (hr : IsPhysicalRegime r)
    (φ : ℝ) : SatisfiesScalarMaxwell Set.univ r.omega r.eps0 r.mu0
      (incidentField3D r φ) (incidentMagField3D r φ) :=
  satisfiesScalarMaxwell_scaledPlaneWave hr.2.2.2.1 hr.2.2.2.2.1
    (normSqR_incidentDir3D r φ) (dotProduct_incidentDir3D_pol r φ)

/-- Exact matching of `incidentField3D r φ x 2` with `exp (i β z) * e_{inc}(x₀, x₁)`. -/
theorem incidentField3D_apply_two {r : ScatteringRegime} (hr : IsPhysicalRegime r) (φ : ℝ)
    (x : Electromagnetism.Vec3R) :
    incidentField3D r φ x 2 = Complex.exp (Complex.I * (axialWavenumber r : ℂ) * (x 2 : ℂ)) *
      scalarIncidentWave r φ !₂[x 0, x 1] := by
  have hk0 : extWavenumber r = r.omega * Real.sqrt (r.eps0 * r.mu0) * Real.sin r.theta := by
    rw [extWavenumber_def, extWavenumberSq_def, show 1 - Real.cos r.theta ^ 2 = Real.sin r.theta ^ 2
      by linarith [Real.cos_sq_add_sin_sq r.theta]]
    have heq : r.omega ^ 2 * r.eps0 * r.mu0 * Real.sin r.theta ^ 2 =
        (r.omega * Real.sqrt (r.eps0 * r.mu0) * Real.sin r.theta) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_pos hr.2.2.2.1 hr.2.2.2.2.1).le]; ring
    rw [heq, Real.sqrt_sq (mul_nonneg (mul_nonneg hr.1.le (Real.sqrt_nonneg _))
      (Real.sin_pos_of_pos_of_lt_pi hr.2.1 hr.2.2.1).le)]
  have hdot : incidentDir3D r φ ⬝ᵥ x =
      Real.sin r.theta * inner ℝ (unitDir2D φ) !₂[x 0, x 1] + Real.cos r.theta * x 2 := by
    rw [dotProduct, Fin.sum_univ_three, PiLp.inner_apply, Fin.sum_univ_two]
    simp [incidentDir3D_apply_zero, incidentDir3D_apply_one, incidentDir3D_apply_two,
      unitDir2D_apply_zero, unitDir2D_apply_one]; ring
  have hexp_eq : Complex.I * ((r.omega * Real.sqrt (r.eps0 * r.mu0) : ℝ) : ℂ) *
      ((incidentDir3D r φ ⬝ᵥ x : ℝ) : ℂ) = Complex.I * (axialWavenumber r : ℂ) * (x 2 : ℂ) +
        Complex.I * (extWavenumber r : ℂ) *
          ((inner ℝ (unitDir2D φ) !₂[x 0, x 1] : ℝ) : ℂ) := by
    rw [hdot, hk0, axialWavenumber_def]; push_cast; ring
  rw [incidentField3D, Electromagnetism.planeWaveField_apply, Pi.smul_apply, smul_eq_mul,
    Electromagnetism.planeWavePhase_apply, incidentPol3D_apply_two, scalarIncidentWave_apply,
    hexp_eq, Complex.exp_add]; ring

/-- The `z`-component of the TM incident magnetic field `incidentMagField3D` vanishes. -/
theorem incidentMagField3D_apply_two (r : ScatteringRegime) (φ : ℝ)
    (x : Electromagnetism.Vec3R) : incidentMagField3D r φ x 2 = 0 := by
  rw [incidentMagField3D, Pi.smul_apply, smul_eq_mul, Electromagnetism.planeWaveMagneticField_apply,
    Pi.smul_apply, smul_eq_mul, show
      (Electromagnetism.realToComplexVec (incidentDir3D r φ) ⨯₃ incidentPol3D r φ) 2 = 0 by
      simp only [cross_apply, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Electromagnetism.realToComplexVec_apply, incidentDir3D_apply_zero, incidentDir3D_apply_one,
        incidentPol3D_apply_zero, incidentPol3D_apply_one]; push_cast; ring, mul_zero, mul_zero]

/-- Exact matching of `incidentMagField3D r φ x 2` with `exp (i β z) * h_{inc}`. -/
theorem incidentMagField3D_apply_two_eq (r : ScatteringRegime) (φ : ℝ)
    (x : Electromagnetism.Vec3R) :
    incidentMagField3D r φ x 2 = Complex.exp (Complex.I * (axialWavenumber r : ℂ) * (x 2 : ℂ)) *
      scalarIncidentMagWave !₂[x 0, x 1] := by
  rw [incidentMagField3D_apply_two, scalarIncidentMagWave_apply, mul_zero]

/-- Exact dispersion wavenumbers (`β = 5√3/2`, `κ₀² = 25/4`, `κ₀ = 5/2`, `κ₁² = 125/4 > 0`)
and unit outward normal normalization for `paperRegime`. -/
theorem paperRegime_dispersion_and_normal (τ : ℝ) :
    axialWavenumber paperRegime = 5 * Real.sqrt 3 / 2 ∧
      extWavenumberSq paperRegime = 25 / 4 ∧
      extWavenumber paperRegime = 5 / 2 ∧
      intWavenumberSq paperRegime = 125 / 4 ∧
      0 < intWavenumberSq paperRegime ∧
      Electromagnetism.normSqR (liftNormal3D (unitDir2D τ)) = 1 := by
  have hcos : Real.cos (Real.pi / 6) = Real.sqrt 3 / 2 := Real.cos_pi_div_six
  have hsq : Real.cos (Real.pi / 6) ^ 2 = 3 / 4 := by
    rw [hcos, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hk0sq : extWavenumberSq paperRegime = 25 / 4 := by
    rw [extWavenumberSq_def, paperRegime_def]; dsimp only; rw [hsq]; norm_num
  refine ⟨?_, hk0sq, ?_, ?_, ?_, ?_⟩
  · rw [axialWavenumber_def, paperRegime_def]; dsimp only; rw [hcos]; norm_num; ring
  · rw [extWavenumber_def, hk0sq, show (25 / 4 : ℝ) = (5 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  · rw [intWavenumberSq_def, paperRegime_def]; dsimp only; rw [hsq]; norm_num
  · rw [intWavenumberSq_def, paperRegime_def]; dsimp only; rw [hsq]; norm_num
  · rw [normSqR_liftNormal3D, norm_unitDir2D, one_pow]

end IncidentWave

/-! ### Section 5: 2D Radiating Helmholtz Fundamental Solution -/

section HelmholtzFundamentalSolution

/-- Two-dimensional radiating Helmholtz fundamental solution
`Φ_κ(x, y) = (i / 4) H₀^{(1)}(κ ‖x - y‖)`. -/
noncomputable def helmholtzFundSol2D (κ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (Complex.I / 4) * Complex.hankelH1 0 (((κ * ‖x - y‖ : ℝ) : ℂ))

lemma helmholtzFundSol2D_def (κ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    helmholtzFundSol2D κ x y = (Complex.I / 4) * Complex.hankelH1 0 (((κ * ‖x - y‖ : ℝ) : ℂ)) := rfl

/-- Totalized diagonal value of `helmholtzFundSol2D` vanishes. -/
@[simp] theorem helmholtzFundSol2D_self (κ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzFundSol2D κ x x = 0 := by simp [helmholtzFundSol2D_def]

/-- Symmetry of the 2D radiating Helmholtz fundamental solution. -/
theorem helmholtzFundSol2D_comm (κ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    helmholtzFundSol2D κ x y = helmholtzFundSol2D κ y x := by
  rw [helmholtzFundSol2D_def, helmholtzFundSol2D_def, norm_sub_rev]

private lemma inner_sub_single (z y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    inner ℝ (z - y) (EuclideanSpace.single i (1 : ℝ)) = z i - y i := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; fin_cases i <;> simp [EuclideanSpace.single]

private lemma hasFDerivAt_norm_sub_euclid {y z : EuclideanSpace ℝ (Fin 2)} (hne : z ≠ y) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖w - y‖)
      (‖z - y‖⁻¹ • innerSL ℝ (z - y)) z := by
  have hpos : ‖z - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have hsq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖w - y‖ ^ 2)
      (2 • innerSL ℝ (z - y)) z := by simpa using ((hasFDerivAt_id z).sub_const y).norm_sq
  have hsqrt := hsq.sqrt (pow_ne_zero 2 hpos)
  rw [show (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (‖w - y‖ ^ 2)) = fun w ↦ ‖w - y‖ from
    funext fun w ↦ Real.sqrt_sq (norm_nonneg _)] at hsqrt
  refine hsqrt.congr_fderiv ?_; ext v
  simp only [smul_apply, innerSL_apply_apply, Real.sqrt_sq (norm_nonneg _), smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat]; field_simp [hpos]

private lemma hasFDerivAt_radial_complex {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F Complex.slitPlane)
    {κ : ℝ} (hκ : 0 < κ) {y z : EuclideanSpace ℝ (Fin 2)} (hne : z ≠ y) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ F (((κ * ‖w - y‖ : ℝ) : ℂ)))
      (((κ : ℂ) * deriv F (((κ * ‖z - y‖ : ℝ) : ℂ))) •
        (Complex.ofRealCLM.comp (‖z - y‖⁻¹ • innerSL ℝ (z - y)))) z := by
  have hw_fd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ ((κ * ‖w - y‖ : ℝ) : ℂ))
      ((κ : ℂ) • (Complex.ofRealCLM.comp (‖z - y‖⁻¹ • innerSL ℝ (z - y)))) z := by
    refine (Complex.ofRealCLM.hasFDerivAt.comp z
      ((hasFDerivAt_norm_sub_euclid hne).const_mul κ)).congr_fderiv ?_; ext v; simp
  have hw_mem : ((κ * ‖z - y‖ : ℝ) : ℂ) ∈ Complex.slitPlane :=
    Complex.ofReal_mem_slitPlane.mpr (mul_pos hκ (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  have hF_at := hF.differentiableAt (Complex.isOpen_slitPlane.mem_nhds hw_mem)
  refine (hF_at.hasDerivAt.comp_hasFDerivAt z hw_fd).congr_fderiv ?_
  ext v; simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    innerSL_apply_apply, smul_eq_mul]; ring

private lemma partialDeriv2DC_radial_complex {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F Complex.slitPlane) {κ : ℝ} (hκ : 0 < κ)
    {y z : EuclideanSpace ℝ (Fin 2)} (hne : z ≠ y) (i : Fin 2) :
    partialDeriv2DC i (fun w ↦ F (((κ * ‖w - y‖ : ℝ) : ℂ))) z =
      (κ : ℂ) * deriv F (((κ * ‖z - y‖ : ℝ) : ℂ)) * (((z i - y i) / ‖z - y‖ : ℝ) : ℂ) := by
  rw [partialDeriv2DC_apply, (hasFDerivAt_radial_complex hF hκ hne).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    innerSL_apply_apply, smul_eq_mul, inner_sub_single, inv_mul_eq_div, Complex.ofReal_div]

private lemma hasFDerivAt_coord_div_norm {y x : EuclideanSpace ℝ (Fin 2)} (hne : x ≠ y)
    (i : Fin 2) : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (((w i - y i) / ‖w - y‖ : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((x i - y i) • (-(‖x - y‖ ^ 2)⁻¹ •
        (‖x - y‖⁻¹ • innerSL ℝ (x - y))) + ‖x - y‖⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) i)) x := by
  have hnum : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w i - y i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) x := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.sub_const _
  have hinv := (hasDerivAt_inv (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))).comp_hasFDerivAt x
    (hasFDerivAt_norm_sub_euclid hne)
  have hdiv : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w i - y i) / ‖w - y‖)
      ((x i - y i) • (-(‖x - y‖ ^ 2)⁻¹ • (‖x - y‖⁻¹ • innerSL ℝ (x - y))) +
        ‖x - y‖⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
    convert hnum.fun_mul hinv using 1; · ext w; exact div_eq_mul_inv (w i - y i) ‖w - y‖
    · rfl
  exact Complex.ofRealCLM.hasFDerivAt.comp x hdiv

private lemma partialDeriv2DC_coord_div_norm {y x : EuclideanSpace ℝ (Fin 2)} (hne : x ≠ y)
    (i : Fin 2) : partialDeriv2DC i (fun w ↦ (((w i - y i) / ‖w - y‖ : ℝ) : ℂ)) x =
      (((‖x - y‖ ^ 2 - (x i - y i) ^ 2) / ‖x - y‖ ^ 3 : ℝ) : ℂ) := by
  have hr_ne : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  rw [partialDeriv2DC_apply, (hasFDerivAt_coord_div_norm hne i).fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, FunLike.coe_add,
    Pi.add_apply, smul_apply, PiLp.proj_apply, innerSL_apply_apply, smul_eq_mul, inner_sub_single]
  rw [show (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) i = 1 by
    fin_cases i <;> simp [EuclideanSpace.single]]; congr 1; field_simp [hr_ne]; ring

private lemma laplacian2DC_radial_bessel_add {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F Complex.slitPlane)
    (hODE : ∀ w ∈ Complex.slitPlane, w ^ 2 * deriv (deriv F) w + w * deriv F w + w ^ 2 * F w = 0)
    {κ : ℝ} (hκ : 0 < κ) {x y : EuclideanSpace ℝ (Fin 2)} (hne : x ≠ y) :
    laplacian2DC (fun z ↦ F (((κ * ‖z - y‖ : ℝ) : ℂ))) x +
      ((κ ^ 2 : ℝ) : ℂ) * F (((κ * ‖x - y‖ : ℝ) : ℂ)) = 0 := by
  have hF' := (hF.analyticOnNhd Complex.isOpen_slitPlane).deriv.differentiableOn
  have hr_ne_r : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have hev_pd : ∀ i : Fin 2, partialDeriv2DC i (fun z ↦ F (((κ * ‖z - y‖ : ℝ) : ℂ))) =ᶠ[nhds x]
      fun z ↦ ((κ : ℂ) * deriv F (((κ * ‖z - y‖ : ℝ) : ℂ))) *
        (((z i - y i) / ‖z - y‖ : ℝ) : ℂ) := fun i ↦ by
    filter_upwards [isOpen_ne.mem_nhds hne] with z hz
    exact partialDeriv2DC_radial_complex hF hκ hz i
  have hF'_diff : DifferentiableAt ℝ
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ (κ : ℂ) * deriv F (((κ * ‖z - y‖ : ℝ) : ℂ))) x :=
    ((hasFDerivAt_radial_complex hF' hκ hne).differentiableAt).const_mul _
  have hpd2 : ∀ i : Fin 2,
      partialDeriv2DC i (partialDeriv2DC i (fun z ↦ F (((κ * ‖z - y‖ : ℝ) : ℂ)))) x =
        (κ : ℂ) ^ 2 * deriv (deriv F) (((κ * ‖x - y‖ : ℝ) : ℂ)) *
          ((((x i - y i) / ‖x - y‖ : ℝ) : ℂ) ^ 2) + (κ : ℂ) * deriv F (((κ * ‖x - y‖ : ℝ) : ℂ)) *
          (((‖x - y‖ ^ 2 - (x i - y i) ^ 2) / ‖x - y‖ ^ 3 : ℝ) : ℂ) := fun i ↦ by
    rw [partialDeriv2DC_congr_nhds (hev_pd i) i, partialDeriv2DC_mul hF'_diff
        (hasFDerivAt_coord_div_norm hne i).differentiableAt i, partialDeriv2DC_const_mul (κ : ℂ)
        (hasFDerivAt_radial_complex hF' hκ hne).differentiableAt i,
      partialDeriv2DC_radial_complex hF' hκ hne i, partialDeriv2DC_coord_div_norm hne i]
    push_cast; ring
  have hr_sq : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hsum_q : (((x 0 - y 0) / ‖x - y‖ : ℝ) : ℂ) ^ 2 +
      (((x 1 - y 1) / ‖x - y‖ : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast (by field_simp [hr_ne_r]; exact hr_sq :
      ((x 0 - y 0) / ‖x - y‖) ^ 2 + ((x 1 - y 1) / ‖x - y‖) ^ 2 = 1)
  have hsum_c : (((‖x - y‖ ^ 2 - (x 0 - y 0) ^ 2) / ‖x - y‖ ^ 3 +
      (‖x - y‖ ^ 2 - (x 1 - y 1) ^ 2) / ‖x - y‖ ^ 3 : ℝ) : ℂ) = (((1 / ‖x - y‖ : ℝ) : ℂ)) := by
    exact_mod_cast (by field_simp [hr_ne_r]; linarith :
      (‖x - y‖ ^ 2 - (x 0 - y 0) ^ 2) / ‖x - y‖ ^ 3 +
        (‖x - y‖ ^ 2 - (x 1 - y 1) ^ 2) / ‖x - y‖ ^ 3 = 1 / ‖x - y‖)
  have hode := hODE (((κ * ‖x - y‖ : ℝ) : ℂ)) (Complex.ofReal_mem_slitPlane.mpr
    (mul_pos hκ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))))
  have hr_ne : (‖x - y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne_r
  have hlap : laplacian2DC (fun z ↦ F (((κ * ‖z - y‖ : ℝ) : ℂ))) x =
      (κ : ℂ) ^ 2 * deriv (deriv F) (((κ * ‖x - y‖ : ℝ) : ℂ)) +
        (κ : ℂ) / (‖x - y‖ : ℂ) * deriv F (((κ * ‖x - y‖ : ℝ) : ℂ)) := by
    rw [laplacian2DC_apply, hpd2 0, hpd2 1]
    have h1 := congrArg (fun z : ℂ ↦ (κ : ℂ) ^ 2 * deriv (deriv F) (((κ * ‖x - y‖ : ℝ) : ℂ)) * z)
      hsum_q
    have h2 := congrArg (fun z : ℂ ↦ (κ : ℂ) * deriv F (((κ * ‖x - y‖ : ℝ) : ℂ)) * z) hsum_c
    push_cast at h1 h2 ⊢; linear_combination h1 + h2
  have hnum_zero : (κ : ℂ) ^ 2 * (‖x - y‖ : ℂ) ^ 2 * deriv (deriv F) (((κ * ‖x - y‖ : ℝ) : ℂ)) +
      (κ : ℂ) * (‖x - y‖ : ℂ) * deriv F (((κ * ‖x - y‖ : ℝ) : ℂ)) +
      (κ : ℂ) ^ 2 * (‖x - y‖ : ℂ) ^ 2 * F (((κ * ‖x - y‖ : ℝ) : ℂ)) = 0 := by
    simpa only [Complex.ofReal_mul, mul_pow] using hode
  rw [hlap]
  calc (κ : ℂ) ^ 2 * deriv (deriv F) (((κ * ‖x - y‖ : ℝ) : ℂ)) +
        (κ : ℂ) / (‖x - y‖ : ℂ) * deriv F (((κ * ‖x - y‖ : ℝ) : ℂ)) +
        ((κ ^ 2 : ℝ) : ℂ) * F (((κ * ‖x - y‖ : ℝ) : ℂ)) =
        ((κ : ℂ) ^ 2 * (‖x - y‖ : ℂ) ^ 2 * deriv (deriv F) (((κ * ‖x - y‖ : ℝ) : ℂ)) +
          (κ : ℂ) * (‖x - y‖ : ℂ) * deriv F (((κ * ‖x - y‖ : ℝ) : ℂ)) +
          (κ : ℂ) ^ 2 * (‖x - y‖ : ℂ) ^ 2 * F (((κ * ‖x - y‖ : ℝ) : ℂ))) / (‖x - y‖ : ℂ) ^ 2 := by
        simp only [Complex.ofReal_pow]; field_simp [hr_ne]
    _ = 0 := by rw [hnum_zero, zero_div]

/-- For `κ > 0` and `x ≠ y`, `helmholtzFundSol2D κ · y` solves `Δ Φ_κ(·, y) + κ² Φ_κ(·, y) = 0`. -/
theorem laplacian2DC_helmholtzFundSol2D_add {κ : ℝ} (hκ : 0 < κ)
    {x y : EuclideanSpace ℝ (Fin 2)} (hne : x ≠ y) :
    laplacian2DC (fun z ↦ helmholtzFundSol2D κ z y) x +
      ((κ ^ 2 : ℝ) : ℂ) * helmholtzFundSol2D κ x y = 0 := by
  have hw_mem : ((κ * ‖x - y‖ : ℝ) : ℂ) ∈ Complex.slitPlane :=
    Complex.ofReal_mem_slitPlane.mpr (mul_pos hκ (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  have hF_c2 : ContDiffAt ℝ 2 (fun z ↦ Complex.hankelH1 0 (((κ * ‖z - y‖ : ℝ) : ℂ))) x :=
    ((Complex.analyticOnNhd_hankelH1 0 _ hw_mem).contDiffAt.restrict_scalars ℝ).comp x
      (Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_const.mul
        ((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hne))))
  have hbase := laplacian2DC_radial_bessel_add (Complex.differentiableOn_hankelH1 0)
    (fun w hw ↦ by simpa using Complex.sq_mul_deriv_deriv_hankelH1_add 0 hw) hκ hne
  rw [show (fun z ↦ helmholtzFundSol2D κ z y) = fun z ↦ (Complex.I / 4) * Complex.hankelH1 0
      (((κ * ‖z - y‖ : ℝ) : ℂ)) from rfl, laplacian2DC_smul (Complex.I / 4) hF_c2,
    helmholtzFundSol2D_def]; linear_combination (Complex.I / 4) * hbase

end HelmholtzFundamentalSolution

/-! ### Section 6: Far-Field Hilbert Space and Channel-Reshape Isometry -/

section FarFieldDataSpace

/-- Canonical channel-major reshape linear isometric equivalence `ℝ^{C₀ · T₀} ≃ₗᵢ ℝ^{T₀ × C₀}`. -/
noncomputable def farFieldReshape (C₀ T₀ : ℕ) :
    EuclideanSpace ℝ (Fin (C₀ * T₀)) ≃ₗᵢ[ℝ] Matrix (Fin T₀) (Fin C₀) ℝ :=
  NeuralNetwork.reshapeChannels C₀ T₀

@[simp, grind =] lemma farFieldReshape_apply (C₀ T₀ : ℕ) (x : EuclideanSpace ℝ (Fin (C₀ * T₀)))
    (i : Fin T₀) (c : Fin C₀) : farFieldReshape C₀ T₀ x i c = x (finProdFinEquiv (c, i)) :=
  NeuralNetwork.reshapeChannels_apply C₀ T₀ x i c

@[simp, grind =] lemma farFieldReshape_symm_apply (C₀ T₀ : ℕ) (X : Matrix (Fin T₀) (Fin C₀) ℝ)
    (k : Fin (C₀ * T₀)) : (farFieldReshape C₀ T₀).symm X k =
      X (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1 :=
  NeuralNetwork.reshapeChannels_symm_apply C₀ T₀ X k

lemma farFieldReshape_apply_val (C₀ T₀ : ℕ) (x : EuclideanSpace ℝ (Fin (C₀ * T₀)))
    (i : Fin T₀) (c : Fin C₀) (h : c.1 * T₀ + i.1 < C₀ * T₀) :
    farFieldReshape C₀ T₀ x i c = x ⟨c.1 * T₀ + i.1, h⟩ :=
  NeuralNetwork.reshapeChannels_apply_val C₀ T₀ x i c h

/-- Euclidean inner product on the flattened far-field measurement space `ℝ^{C₀ · T₀}`. -/
noncomputable def farFieldInner {C₀ T₀ : ℕ} (x y : EuclideanSpace ℝ (Fin (C₀ * T₀))) : ℝ :=
  inner ℝ x y

lemma farFieldInner_def {C₀ T₀ : ℕ} (x y : EuclideanSpace ℝ (Fin (C₀ * T₀))) :
    farFieldInner x y = inner ℝ x y := rfl

/-- Coordinate sum formula for `farFieldInner`. -/
theorem farFieldInner_eq_sum {C₀ T₀ : ℕ} (x y : EuclideanSpace ℝ (Fin (C₀ * T₀))) :
    farFieldInner x y = ∑ k : Fin (C₀ * T₀), x k * y k := by
  rw [farFieldInner_def, PiLp.inner_apply]; exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]

/-- `farFieldReshape C₀ T₀` preserves the Euclidean/Frobenius norm. -/
theorem norm_farFieldReshape (C₀ T₀ : ℕ) (x : EuclideanSpace ℝ (Fin (C₀ * T₀))) :
    ‖farFieldReshape C₀ T₀ x‖ = ‖x‖ := (farFieldReshape C₀ T₀).norm_map x

/-- `farFieldReshape C₀ T₀` preserves inner products into the Frobenius matrix inner product. -/
theorem inner_farFieldReshape (C₀ T₀ : ℕ) (x y : EuclideanSpace ℝ (Fin (C₀ * T₀))) :
    inner ℝ (farFieldReshape C₀ T₀ x) (farFieldReshape C₀ T₀ y) = farFieldInner x y := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, farFieldInner_eq_sum]
  simp only [farFieldReshape_apply]; rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv finProdFinEquiv _ _ fun _ ↦ rfl

/-- `farFieldReshape C₀ T₀` equates `farFieldInner x y` with `∑ i, ∑ c, X_{i,c} Y_{i,c}`. -/
theorem inner_farFieldReshape_eq_sum (C₀ T₀ : ℕ) (x y : EuclideanSpace ℝ (Fin (C₀ * T₀))) :
    farFieldInner x y = ∑ i : Fin T₀, ∑ c : Fin C₀,
      farFieldReshape C₀ T₀ x i c * farFieldReshape C₀ T₀ y i c := by
  rw [← inner_farFieldReshape C₀ T₀ x y, Matrix.frobenius_real_inner_eq_sum_mul]

/-- Pack `C₀` real angular channels of length `T₀` sequentially into `ℝ^{C₀ · T₀}`. -/
noncomputable def packFarFieldChannels {C₀ T₀ : ℕ} (channels : Fin C₀ → Fin T₀ → ℝ) :
    EuclideanSpace ℝ (Fin (C₀ * T₀)) :=
  WithLp.toLp 2 fun k : Fin (C₀ * T₀) ↦ if hT : 0 < T₀ then
    channels ⟨k.1 / T₀, Nat.div_lt_of_lt_mul (by simp [Nat.mul_comm, k.2])⟩
      ⟨k.1 % T₀, Nat.mod_lt k.1 hT⟩ else 0

/-- Reshaping `packFarFieldChannels channels` recovers `channels c i` at entry `(i, c)`. -/
theorem farFieldReshape_packFarFieldChannels {C₀ T₀ : ℕ} (channels : Fin C₀ → Fin T₀ → ℝ)
    (i : Fin T₀) (c : Fin C₀) :
    farFieldReshape C₀ T₀ (packFarFieldChannels channels) i c = channels c i := by
  have hT : 0 < T₀ := i.pos
  rw [farFieldReshape_apply_val C₀ T₀ _ i c (by linarith [Nat.mul_le_mul_right T₀ c.2, i.2]),
    packFarFieldChannels]; change (if hT : 0 < T₀ then _ else 0) = channels c i; split_ifs
  have hdiv : (c.1 * T₀ + i.1) / T₀ = c.1 := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hT, Nat.div_eq_of_lt i.2, Nat.zero_add]
  have hmod : (c.1 * T₀ + i.1) % T₀ = i.1 := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2]
  congr 1 <;> exact Fin.ext (by first | exact hdiv | exact hmod)

/-- Flattened 2-channel far-field vector `(Re e^∞, Im e^∞) ∈ ℝ^{2 T₀}`. -/
noncomputable def farFieldVec2 (T₀ : ℕ) (eInf : Fin T₀ → ℂ) : EuclideanSpace ℝ (Fin (2 * T₀)) :=
  packFarFieldChannels ![(fun i ↦ (eInf i).re), (fun i ↦ (eInf i).im)]

/-- `farFieldReshape 2 T₀` maps `farFieldVec2 T₀ eInf` to `(Re e^∞, Im e^∞)`. -/
theorem farFieldReshape_farFieldVec2 (T₀ : ℕ) (eInf : Fin T₀ → ℂ) (i : Fin T₀) :
    farFieldReshape 2 T₀ (farFieldVec2 T₀ eInf) i 0 = (eInf i).re ∧
      farFieldReshape 2 T₀ (farFieldVec2 T₀ eInf) i 1 = (eInf i).im := by
  rw [farFieldVec2]; simp only [farFieldReshape_packFarFieldChannels]; exact ⟨rfl, rfl⟩

/-- Flattened 4-channel far-field vector `(Re e^∞, Im e^∞, Re h^∞, Im h^∞) ∈ ℝ^{4 T₀}`. -/
noncomputable def farFieldVec4 (T₀ : ℕ) (eInf hInf : Fin T₀ → ℂ) :
    EuclideanSpace ℝ (Fin (4 * T₀)) :=
  packFarFieldChannels ![(fun i ↦ (eInf i).re), (fun i ↦ (eInf i).im),
    (fun i ↦ (hInf i).re), (fun i ↦ (hInf i).im)]

/-- `farFieldReshape 4 T₀` maps `farFieldVec4 T₀ eInf hInf` to the four real/imag channels. -/
theorem farFieldReshape_farFieldVec4 (T₀ : ℕ) (eInf hInf : Fin T₀ → ℂ) (i : Fin T₀) :
    farFieldReshape 4 T₀ (farFieldVec4 T₀ eInf hInf) i 0 = (eInf i).re ∧
      farFieldReshape 4 T₀ (farFieldVec4 T₀ eInf hInf) i 1 = (eInf i).im ∧
      farFieldReshape 4 T₀ (farFieldVec4 T₀ eInf hInf) i 2 = (hInf i).re ∧
      farFieldReshape 4 T₀ (farFieldVec4 T₀ eInf hInf) i 3 = (hInf i).im := by
  rw [farFieldVec4]; simp only [farFieldReshape_packFarFieldChannels]; exact ⟨rfl, rfl, rfl, rfl⟩

/-- Flattened 8-channel far-field vector for `φ = 0` and `φ = π` in `ℝ^{8 T₀}`. -/
noncomputable def farFieldVec8 (T₀ : ℕ) (eInf0 hInf0 eInfPi hInfPi : Fin T₀ → ℂ) :
    EuclideanSpace ℝ (Fin (8 * T₀)) :=
  packFarFieldChannels ![(fun i ↦ (eInf0 i).re), (fun i ↦ (eInf0 i).im),
    (fun i ↦ (hInf0 i).re), (fun i ↦ (hInf0 i).im), (fun i ↦ (eInfPi i).re),
    (fun i ↦ (eInfPi i).im), (fun i ↦ (hInfPi i).re), (fun i ↦ (hInfPi i).im)]

/-- `farFieldReshape 8 T₀` maps `farFieldVec8` to the eight real/imag channels at sample `i`. -/
theorem farFieldReshape_farFieldVec8 (T₀ : ℕ) (eInf0 hInf0 eInfPi hInfPi : Fin T₀ → ℂ)
    (i : Fin T₀) :
    farFieldReshape 8 T₀ (farFieldVec8 T₀ eInf0 hInf0 eInfPi hInfPi) i 0 = (eInf0 i).re ∧
      farFieldReshape 8 T₀ (farFieldVec8 T₀ eInf0 hInf0 eInfPi hInfPi) i 1 = (eInf0 i).im ∧
      farFieldReshape 8 T₀ (farFieldVec8 T₀ eInf0 hInf0 eInfPi hInfPi) i 2 = (hInf0 i).re ∧
      farFieldReshape 8 T₀ (farFieldVec8 T₀ eInf0 hInf0 eInfPi hInfPi) i 3 = (hInf0 i).im ∧
      farFieldReshape 8 T₀ (farFieldVec8 T₀ eInf0 hInf0 eInfPi hInfPi) i 4 = (eInfPi i).re ∧
      farFieldReshape 8 T₀ (farFieldVec8 T₀ eInf0 hInf0 eInfPi hInfPi) i 5 = (eInfPi i).im ∧
      farFieldReshape 8 T₀ (farFieldVec8 T₀ eInf0 hInf0 eInfPi hInfPi) i 6 = (hInfPi i).re ∧
      farFieldReshape 8 T₀ (farFieldVec8 T₀ eInf0 hInf0 eInfPi hInfPi) i 7 = (hInfPi i).im := by
  rw [farFieldVec8]; simp only [farFieldReshape_packFarFieldChannels]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact paper far-field measurement space dimensions and reshape norm preservation. -/
theorem farFieldSample_paper_dims :
    2 * sparseFarFieldCount = 64 ∧ 2 * denseFarFieldCount = 256 ∧
      4 * denseFarFieldCount = 512 ∧ 8 * denseFarFieldCount = 1024 ∧
      ‖farFieldReshape 2 sparseFarFieldCount (farFieldVec2 sparseFarFieldCount (fun _ ↦ 1))‖ =
        ‖farFieldVec2 sparseFarFieldCount (fun _ ↦ 1)‖ ∧
      ‖farFieldReshape 2 denseFarFieldCount (farFieldVec2 denseFarFieldCount (fun _ ↦ 1))‖ =
        ‖farFieldVec2 denseFarFieldCount (fun _ ↦ 1)‖ ∧
      ‖farFieldReshape 4 denseFarFieldCount
          (farFieldVec4 denseFarFieldCount (fun _ ↦ 1) (fun _ ↦ Complex.I))‖ =
        ‖farFieldVec4 denseFarFieldCount (fun _ ↦ 1) (fun _ ↦ Complex.I)‖ ∧
      ‖farFieldReshape 8 denseFarFieldCount
          (farFieldVec8 denseFarFieldCount (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1))‖ =
        ‖farFieldVec8 denseFarFieldCount (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1)‖ := by
  rw [sparseFarFieldCount_def, denseFarFieldCount_def]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, norm_farFieldReshape _ _ _,
    norm_farFieldReshape _ _ _, norm_farFieldReshape _ _ _, norm_farFieldReshape _ _ _⟩

end FarFieldDataSpace
end Papers.arxiv_2511_20681
