module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward M. Terrell, Boyce E. Griffith, "An
   efficient and accurate semi-implicit time integration scheme for dynamics in nearly- and
   fully-incompressible hyperelastic solids", arXiv:2502.14284 (v1),
   https://arxiv.org/abs/2502.14284v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2502_14284.ContinuumMechanics

/-!
# Semi-Implicit Time Integration Schemes and Schur Complement Solver (Section 3)

Formalizes the weak formulation, spatial Galerkin finite element
discretization, second-order semi-implicit backward
differentiation formula (`SBDF2`, Eq. `\ref{SBDF2}`), modified semi-implicit BDF2 (`MSBDF2`,
Eq. `\ref{MSBDF2}`), forward Euler / BDF2 (`FEBDF2`, Eq. `\ref{FEBDF2}`), the fully discretized
block linear system, and the Schur complement reduction from Section 3 of Terrell and Griffith
(`arXiv:2502.14284v1`).
-/

public section

namespace Papers.arxiv_2502_14284

open Matrix Filter Topology

/-! ### 1. Weak Formulation and Spatial Galerkin Discretization -/

/-- Abstract weak formulation of the mixed velocity-pressure elastodynamics system (Eq. `WeakForm`):
for all test functions `w ∈ V` and `q ∈ P`,
`(w, V̇)_Ω₀ = (w, T)_{∂Ω₀} - (∇₀ w, P)_Ω₀ + (w, B)_Ω₀` and
`(q, κ⁻¹ p)_Ω₀ = (q, κ⁻¹ W^{vol}_J)_Ω₀`. -/
structure WeakElastodynamicsSystem (VSpace PSpace : Type*) where
  /-- Domain `L²` pairing `(w, ·)_Ω₀` for velocity test functions. -/
  velPairing : VSpace → VSpace → ℝ
  /-- Boundary traction pairing `(w, T)_{∂Ω₀}`. -/
  tractionPairing : VSpace → ℝ
  /-- Internal virtual work `(∇₀ w, P)_Ω₀` evaluated at displacement `U` and pressure `p`. -/
  internalWork : VSpace → VSpace → PSpace → ℝ
  /-- Body force pairing `(w, B)_Ω₀`. -/
  bodyPairing : VSpace → ℝ
  /-- Pressure `L²` pairing `(q, ·)_Ω₀`. -/
  pressPairing : PSpace → PSpace → ℝ
  /-- Volumetric derivative evaluation `U ↦ W^{vol}_J(J(U))` in the pressure space. -/
  volPressureField : VSpace → PSpace

/-- Weak solution predicate corresponding to Eq. (`WeakForm`). -/
def WeakElastodynamicsSystem.IsWeakSolution {VSpace PSpace : Type*}
    [AddCommMonoid PSpace] [Module ℝ PSpace]
    (sys : WeakElastodynamicsSystem VSpace PSpace) (κ : ℝ)
    (U Vdot : VSpace) (p : PSpace) : Prop :=
  (∀ w : VSpace,
    sys.velPairing w Vdot =
      sys.tractionPairing w - sys.internalWork w U p + sys.bodyPairing w) ∧
  (∀ q : PSpace,
    sys.pressPairing q (κ⁻¹ • p) = sys.pressPairing q (κ⁻¹ • sys.volPressureField U))

/-- Finite element Galerkin reconstruction `u_h(X) = ∑_{i=1}^N φ_i(X) {u_h}_i` (Eqs. 209–211). -/
def galerkinReconstruct {N : ℕ} {XSpace YSpace : Type*} [AddCommMonoid YSpace] [Module ℝ YSpace]
    (shape : Fin N → XSpace → ℝ) (coeffs : Fin N → YSpace) (X : XSpace) : YSpace :=
  ∑ i : Fin N, shape i X • coeffs i

lemma galerkinReconstruct_zero {N : ℕ} {XSpace YSpace : Type*}
    [AddCommMonoid YSpace] [Module ℝ YSpace]
    (shape : Fin N → XSpace → ℝ) (X : XSpace) :
    galerkinReconstruct shape (0 : Fin N → YSpace) X = 0 := by
  simp [galerkinReconstruct]

lemma galerkinReconstruct_add {N : ℕ} {XSpace YSpace : Type*}
    [AddCommMonoid YSpace] [Module ℝ YSpace]
    (shape : Fin N → XSpace → ℝ) (c₁ c₂ : Fin N → YSpace) (X : XSpace) :
    galerkinReconstruct shape (c₁ + c₂) X =
      galerkinReconstruct shape c₁ X + galerkinReconstruct shape c₂ X := by
  simp only [galerkinReconstruct, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-! ### 2. AB2 Extrapolation, BDF2 Operator, SBDF2, MSBDF2, and FEBDF2 -/

/-- Second-order Adams-Bashforth (AB2) forward extrapolation `ỹ^{n,n-1} = 2 y^n - y^{n-1}`. -/
def ab2Extrapolate {E : Type*} [AddCommGroup E] [Module ℝ E] (yCurr yPrev : E) : E :=
  (2 : ℝ) • yCurr - yPrev

@[simp]
lemma ab2Extrapolate_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (yCurr yPrev : E) :
    ab2Extrapolate yCurr yPrev = (2 : ℝ) • yCurr - yPrev := by
  unfold ab2Extrapolate; rfl

lemma ab2Extrapolate_const {E : Type*} [AddCommGroup E] [Module ℝ E] (c : E) :
    ab2Extrapolate c c = c := by
  unfold ab2Extrapolate
  module

lemma ab2Extrapolate_linear {E : Type*} [AddCommGroup E] [Module ℝ E]
    (y₀ v : E) (t Δt : ℝ) :
    ab2Extrapolate (y₀ + t • v) (y₀ + (t - Δt) • v) = y₀ + (t + Δt) • v := by
  unfold ab2Extrapolate
  module

/-- Second-order backward differentiation formula (BDF2) time-derivative approximation
`D_{BDF2}(y^{n+1}, y^n, y^{n-1}) = (3 y^{n+1} - 4 y^n + y^{n-1}) / (2 Δt)`. -/
noncomputable def bdf2Rate {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Δt : ℝ) (yNext yCurr yPrev : E) : E :=
  (2 * Δt)⁻¹ • ((3 : ℝ) • yNext - (4 : ℝ) • yCurr + yPrev)

@[simp]
lemma bdf2Rate_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Δt : ℝ) (yNext yCurr yPrev : E) :
    bdf2Rate Δt yNext yCurr yPrev =
      (2 * Δt)⁻¹ • ((3 : ℝ) • yNext - (4 : ℝ) • yCurr + yPrev) := by
  unfold bdf2Rate; rfl

lemma bdf2Rate_const {E : Type*} [AddCommGroup E] [Module ℝ E] (Δt : ℝ) (c : E) :
    bdf2Rate Δt c c c = 0 := by
  unfold bdf2Rate
  have h : (3 : ℝ) • c - (4 : ℝ) • c + c = 0 := by module
  rw [h, smul_zero]

lemma bdf2Rate_linear {E : Type*} [AddCommGroup E] [Module ℝ E]
    (y₀ v : E) (t : ℝ) {Δt : ℝ} (hΔt : Δt ≠ 0) :
    bdf2Rate Δt (y₀ + (t + Δt) • v) (y₀ + t • v) (y₀ + (t - Δt) • v) = v := by
  unfold bdf2Rate
  have h : (3 : ℝ) • (y₀ + (t + Δt) • v) - (4 : ℝ) • (y₀ + t • v) + (y₀ + (t - Δt) • v) =
      (2 * Δt) • v := by
    module
  rw [h, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hΔt), one_smul]

/-- Equivalence between the BDF2 kinematic relation
`(3 U^{n+1} - 4 U^n + U^{n-1}) / (2 Δt) = V^{n+1}` (Eqs. 246, 263) and the explicit update
`U^{n+1} = (1/3)(4 U^n - U^{n-1} + 2 Δt V^{n+1})` (Eq. 302). -/
theorem bdf2_displacement_update_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Δt : ℝ} (hΔt : Δt ≠ 0) (UNext UCurr UPrev VNext : E) :
    bdf2Rate Δt UNext UCurr UPrev = VNext ↔
      UNext = (1 / 3 : ℝ) • ((4 : ℝ) • UCurr - UPrev + (2 * Δt) • VNext) := by
  unfold bdf2Rate
  have h2Δt : 2 * Δt ≠ 0 := mul_ne_zero two_ne_zero hΔt
  constructor
  · intro h
    have h1 : (3 : ℝ) • UNext - (4 : ℝ) • UCurr + UPrev = (2 * Δt) • VNext := by
      have := congrArg (fun z : E => (2 * Δt) • z) h
      rw [smul_smul, mul_inv_cancel₀ h2Δt, one_smul] at this
      exact this
    have h2 : (3 : ℝ) • UNext = (4 : ℝ) • UCurr - UPrev + (2 * Δt) • VNext := by
      calc
        (3 : ℝ) • UNext
            = ((3 : ℝ) • UNext - (4 : ℝ) • UCurr + UPrev) + (4 : ℝ) • UCurr - UPrev := by
          module
        _ = (2 * Δt) • VNext + (4 : ℝ) • UCurr - UPrev := by rw [h1]
        _ = (4 : ℝ) • UCurr - UPrev + (2 * Δt) • VNext := by module
    have h3 := congrArg (fun z : E => (1 / 3 : ℝ) • z) h2
    simpa [smul_smul] using h3
  · intro h
    have h1 : (3 : ℝ) • UNext = (4 : ℝ) • UCurr - UPrev + (2 * Δt) • VNext := by
      have := congrArg (fun z : E => (3 : ℝ) • z) h
      simpa [smul_smul] using this
    have h2 : (3 : ℝ) • UNext - (4 : ℝ) • UCurr + UPrev = (2 * Δt) • VNext := by
      rw [h1]
      module
    rw [h2, smul_smul, inv_mul_cancel₀ h2Δt, one_smul]

/-- Standard SBDF2 step for `ẏ = f(y) + g(y)` (Eq. `SBDF2`). -/
def IsSBDF2Step {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (Δt : ℝ) (yNext yCurr yPrev : E) : Prop :=
  bdf2Rate Δt yNext yCurr yPrev = ab2Extrapolate (f yCurr) (f yPrev) + g yNext

/-- Semi-discrete SBDF2 step for elastodynamics (Eq. 230), where `p^{n+1}` and `H(U^{n+1})`
remain coupled implicitly. -/
def IsSBDF2ElastodynamicsStep {VSpace SSpace PSpace : Type*}
    [AddCommGroup VSpace] [Module ℝ VSpace]
    [AddCommGroup SSpace] [Module ℝ SSpace]
    [AddCommGroup PSpace] [Module ℝ PSpace]
    (sys : MixedMomentumFormulation (VSpace := VSpace) (SSpace := SSpace) (PSpace := PSpace))
    (Δt : ℝ) (UNext UCurr UPrev VNext VCurr VPrev BNext : VSpace) (pNext : PSpace) : Prop :=
  sys.ρ₀ • bdf2Rate Δt VNext VCurr VPrev =
    sys.div₀ (ab2Extrapolate (sys.Pdev UCurr) (sys.Pdev UPrev)) +
      sys.div₀ (sys.cofactorPressure UNext pNext) + sys.ρ₀ • BNext ∧
  bdf2Rate Δt UNext UCurr UPrev = VNext ∧
  sys.κ⁻¹ • pNext = sys.κ⁻¹ • sys.volPressure UNext

/-- Modified SBDF2 (`MSBDF2`) semi-discrete step (Eq. `MSBDF2`), extrapolating both
`P^{dev}` and `H` via AB2 so that `p^{n+1}` enters linearly. -/
def IsMSBDF2Step {VSpace SSpace PSpace : Type*}
    [AddCommGroup VSpace] [Module ℝ VSpace]
    [AddCommGroup SSpace] [Module ℝ SSpace]
    [AddCommGroup PSpace] [Module ℝ PSpace]
    (ρ₀ κ Δt : ℝ) (div₀ : SSpace → VSpace)
    (Pdev : VSpace → SSpace) (H : VSpace → SSpace)
    (actPressure : PSpace → SSpace → SSpace)
    (volPressure : VSpace → PSpace)
    (UNext UCurr UPrev VNext VCurr VPrev BNext : VSpace) (pNext : PSpace) : Prop :=
  ρ₀ • bdf2Rate Δt VNext VCurr VPrev =
    div₀ (ab2Extrapolate (Pdev UCurr) (Pdev UPrev)) +
      div₀ (actPressure pNext (ab2Extrapolate (H UCurr) (H UPrev))) + ρ₀ • BNext ∧
  bdf2Rate Δt UNext UCurr UPrev = VNext ∧
  κ⁻¹ • pNext = κ⁻¹ • volPressure UNext

/-- Forward Euler predictor stage `U^* = U^n + Δt V^n` (Eq. `FEBDF2`, first line). -/
def forwardEulerPredictor {VSpace : Type*} [AddCommGroup VSpace] [Module ℝ VSpace]
    (Δt : ℝ) (UCurr VCurr : VSpace) : VSpace :=
  UCurr + Δt • VCurr

@[simp]
lemma forwardEulerPredictor_apply {VSpace : Type*} [AddCommGroup VSpace] [Module ℝ VSpace]
    (Δt : ℝ) (UCurr VCurr : VSpace) :
    forwardEulerPredictor Δt UCurr VCurr = UCurr + Δt • VCurr := by
  unfold forwardEulerPredictor; rfl

/-- Forward Euler / BDF2 (`FEBDF2`) semi-discrete step (Eq. `FEBDF2`), evaluating both
`P^{dev}` and `H` at the explicit predictor `U^* = U^n + Δt V^n`. -/
def IsFEBDF2Step {VSpace SSpace PSpace : Type*}
    [AddCommGroup VSpace] [Module ℝ VSpace]
    [AddCommMonoid PSpace] [Module ℝ PSpace]
    (ρ₀ κ Δt : ℝ) (div₀ : SSpace → VSpace)
    (Pdev : VSpace → SSpace) (H : VSpace → SSpace)
    (actPressure : PSpace → SSpace → SSpace)
    (volPressure : VSpace → PSpace)
    (UNext UCurr UPrev VNext VCurr VPrev BNext : VSpace) (pNext : PSpace) : Prop :=
  let UStar := forwardEulerPredictor Δt UCurr VCurr
  ρ₀ • bdf2Rate Δt VNext VCurr VPrev =
    div₀ (Pdev UStar) + div₀ (actPressure pNext (H UStar)) + ρ₀ • BNext ∧
  bdf2Rate Δt UNext UCurr UPrev = VNext ∧
  κ⁻¹ • pNext = κ⁻¹ • volPressure UNext

/-! ### 3. Fully Discretized Block System and Schur Complement Solver
(`\ref{LinearSystem}`–`\ref{Iteration}`) -/

/-- Fully discretized `2 × 2` block linear system (Eq. `LinearSystem`)
for `(V_h^{n+1}, p_h^{n+1})`. -/
structure BlockLinearSystem (nv np : ℕ) where
  /-- Velocity mass block `M_V`. -/
  MV : Matrix (Fin nv) (Fin nv) ℝ
  /-- Pressure-gradient coupling block `M_{Vp}`. -/
  MVp : Matrix (Fin nv) (Fin np) ℝ
  /-- Velocity-divergence coupling block `M_{pV}`. -/
  MpV : Matrix (Fin np) (Fin nv) ℝ
  /-- Pressure mass block `M_p` (proportional to `1 / κ`). -/
  Mp : Matrix (Fin np) (Fin np) ℝ
  /-- Momentum right-hand side residual `R_V`. -/
  RV : Fin nv → ℝ
  /-- Pressure right-hand side residual `R_p`. -/
  Rp : Fin np → ℝ

/-- Assembled block matrix `[[M_V, M_{Vp}], [M_{pV}, M_p]]` of Eq. (`LinearSystem`). -/
def BlockLinearSystem.blockMatrix {nv np : ℕ} (sys : BlockLinearSystem nv np) :
    Matrix (Fin nv ⊕ Fin np) (Fin nv ⊕ Fin np) ℝ :=
  Matrix.fromBlocks sys.MV sys.MVp sys.MpV sys.Mp

/-- Assembled right-hand side vector `[R_V, R_p]ᵀ`. -/
def BlockLinearSystem.rhsVec {nv np : ℕ} (sys : BlockLinearSystem nv np) :
    Fin nv ⊕ Fin np → ℝ :=
  Sum.elim sys.RV sys.Rp

/-- Schur complement matrix `S = M_p - M_{pV} M_V⁻¹ M_{Vp}` (Eq. `SchurComplement`). -/
noncomputable def BlockLinearSystem.schurComplement {nv np : ℕ} (sys : BlockLinearSystem nv np) :
    Matrix (Fin np) (Fin np) ℝ :=
  sys.Mp - sys.MpV * sys.MV⁻¹ * sys.MVp

/-- Solution predicate for the coupled block linear system (Eq. `LinearSystem`). -/
def BlockLinearSystem.IsSolution {nv np : ℕ} (sys : BlockLinearSystem nv np)
    (VNext : Fin nv → ℝ) (pNext : Fin np → ℝ) : Prop :=
  sys.MV *ᵥ VNext + sys.MVp *ᵥ pNext = sys.RV ∧
  sys.MpV *ᵥ VNext + sys.Mp *ᵥ pNext = sys.Rp

/-- Coupled block equations hold iff the assembled `Matrix.fromBlocks` system holds. -/
theorem BlockLinearSystem.isSolution_iff_fromBlocks {nv np : ℕ} (sys : BlockLinearSystem nv np)
    (VNext : Fin nv → ℝ) (pNext : Fin np → ℝ) :
    sys.IsSolution VNext pNext ↔
      sys.blockMatrix *ᵥ Sum.elim VNext pNext = sys.rhsVec := by
  unfold BlockLinearSystem.IsSolution BlockLinearSystem.blockMatrix BlockLinearSystem.rhsVec
  rw [Matrix.fromBlocks_mulVec]
  constructor
  · rintro ⟨h1, h2⟩
    ext x
    rcases x with i | j <;> simp [h1, h2]
  · intro h
    refine ⟨?_, ?_⟩
    · ext i
      simpa using congrFun h (Sum.inl i)
    · ext j
      simpa using congrFun h (Sum.inr j)

/-- Pressure solve step `p^{n+1} = S⁻¹ (R_p - M_{pV} M_V⁻¹ R_V)` of the Schur complement
algorithm (Eq. `Iteration`). -/
noncomputable def BlockLinearSystem.schurSolvePressure {nv np : ℕ}
    (sys : BlockLinearSystem nv np) : Fin np → ℝ :=
  sys.schurComplement⁻¹ *ᵥ (sys.Rp - sys.MpV *ᵥ (sys.MV⁻¹ *ᵥ sys.RV))

/-- Velocity back-substitution step `V^{n+1} = M_V⁻¹ (R_V - M_{Vp} p^{n+1})` of the Schur
complement algorithm (Eq. `Iteration`). -/
noncomputable def BlockLinearSystem.schurSolveVelocity {nv np : ℕ}
    (sys : BlockLinearSystem nv np) : Fin nv → ℝ :=
  sys.MV⁻¹ *ᵥ (sys.RV - sys.MVp *ᵥ sys.schurSolvePressure)

/-- Exact algebraic equivalence between solving the coupled block linear system
(Eq. `LinearSystem`) and executing the Schur complement algorithm (Eq. `Iteration`)
whenever `M_V` and `S` are nonsingular. -/
theorem BlockLinearSystem.isSolution_iff_schurSolve {nv np : ℕ} (sys : BlockLinearSystem nv np)
    (hMV : IsUnit sys.MV.det) (hS : IsUnit sys.schurComplement.det)
    (VNext : Fin nv → ℝ) (pNext : Fin np → ℝ) :
    sys.IsSolution VNext pNext ↔
      VNext = sys.schurSolveVelocity ∧ pNext = sys.schurSolvePressure := by
  have hMV_mul : sys.MV * sys.MV⁻¹ = 1 := Matrix.mul_nonsing_inv sys.MV hMV
  have hMV_inv_mul : sys.MV⁻¹ * sys.MV = 1 := Matrix.nonsing_inv_mul sys.MV hMV
  have hS_mul : sys.schurComplement * sys.schurComplement⁻¹ = 1 :=
    Matrix.mul_nonsing_inv sys.schurComplement hS
  have hS_inv_mul : sys.schurComplement⁻¹ * sys.schurComplement = 1 :=
    Matrix.nonsing_inv_mul sys.schurComplement hS
  constructor
  · rintro ⟨h1, h2⟩
    have hV : VNext = sys.MV⁻¹ *ᵥ (sys.RV - sys.MVp *ᵥ pNext) := by
      have h1' : sys.MV *ᵥ VNext = sys.RV - sys.MVp *ᵥ pNext := eq_sub_of_add_eq h1
      calc
        VNext = (1 : Matrix (Fin nv) (Fin nv) ℝ) *ᵥ VNext := by rw [Matrix.one_mulVec]
        _ = (sys.MV⁻¹ * sys.MV) *ᵥ VNext := by rw [hMV_inv_mul]
        _ = sys.MV⁻¹ *ᵥ (sys.MV *ᵥ VNext) := by rw [Matrix.mulVec_mulVec]
        _ = sys.MV⁻¹ *ᵥ (sys.RV - sys.MVp *ᵥ pNext) := by rw [h1']
    have hSp : sys.schurComplement *ᵥ pNext = sys.Rp - sys.MpV *ᵥ (sys.MV⁻¹ *ᵥ sys.RV) := by
      unfold BlockLinearSystem.schurComplement
      rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hsub : sys.MpV *ᵥ VNext =
          sys.MpV *ᵥ (sys.MV⁻¹ *ᵥ sys.RV) - sys.MpV *ᵥ (sys.MV⁻¹ *ᵥ (sys.MVp *ᵥ pNext)) := by
        conv_lhs => rw [hV]
        rw [Matrix.mulVec_sub, Matrix.mulVec_sub]
      calc
        sys.Mp *ᵥ pNext - sys.MpV *ᵥ (sys.MV⁻¹ *ᵥ (sys.MVp *ᵥ pNext))
            = (sys.MpV *ᵥ VNext + sys.Mp *ᵥ pNext) - sys.MpV *ᵥ (sys.MV⁻¹ *ᵥ sys.RV) := by
          rw [hsub]
          abel
        _ = sys.Rp - sys.MpV *ᵥ (sys.MV⁻¹ *ᵥ sys.RV) := by rw [h2]
    have hp : pNext = sys.schurSolvePressure := by
      unfold BlockLinearSystem.schurSolvePressure
      calc
        pNext = (1 : Matrix (Fin np) (Fin np) ℝ) *ᵥ pNext := by rw [Matrix.one_mulVec]
        _ = (sys.schurComplement⁻¹ * sys.schurComplement) *ᵥ pNext := by rw [hS_inv_mul]
        _ = sys.schurComplement⁻¹ *ᵥ (sys.schurComplement *ᵥ pNext) := by rw [Matrix.mulVec_mulVec]
        _ = sys.schurComplement⁻¹ *ᵥ (sys.Rp - sys.MpV *ᵥ (sys.MV⁻¹ *ᵥ sys.RV)) := by rw [hSp]
    refine ⟨?_, hp⟩
    rw [hV, hp]
    rfl
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · unfold BlockLinearSystem.schurSolveVelocity
      rw [Matrix.mulVec_mulVec, hMV_mul, Matrix.one_mulVec, sub_add_cancel]
    · unfold BlockLinearSystem.schurSolveVelocity
      have hMVp : sys.MpV *ᵥ (sys.MV⁻¹ *ᵥ (sys.RV - sys.MVp *ᵥ sys.schurSolvePressure)) =
          sys.MpV *ᵥ (sys.MV⁻¹ *ᵥ sys.RV) -
            (sys.MpV * sys.MV⁻¹ * sys.MVp) *ᵥ sys.schurSolvePressure := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_sub,
          Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      rw [hMVp]
      have hS_eq : sys.schurComplement *ᵥ sys.schurSolvePressure =
          sys.Rp - sys.MpV *ᵥ (sys.MV⁻¹ *ᵥ sys.RV) := by
        unfold BlockLinearSystem.schurSolvePressure
        rw [Matrix.mulVec_mulVec, hS_mul, Matrix.one_mulVec]
      have hS_expand : sys.schurComplement *ᵥ sys.schurSolvePressure =
          sys.Mp *ᵥ sys.schurSolvePressure -
            (sys.MpV * sys.MV⁻¹ * sys.MVp) *ᵥ sys.schurSolvePressure := by
        unfold BlockLinearSystem.schurComplement
        rw [Matrix.sub_mulVec]
      calc
        sys.MpV *ᵥ (sys.MV⁻¹ *ᵥ sys.RV) -
            (sys.MpV * sys.MV⁻¹ * sys.MVp) *ᵥ sys.schurSolvePressure +
            sys.Mp *ᵥ sys.schurSolvePressure
            = sys.MpV *ᵥ (sys.MV⁻¹ *ᵥ sys.RV) +
                (sys.Mp *ᵥ sys.schurSolvePressure -
                  (sys.MpV * sys.MV⁻¹ * sys.MVp) *ᵥ sys.schurSolvePressure) := by
              abel
        _ = sys.MpV *ᵥ (sys.MV⁻¹ *ᵥ sys.RV) +
              sys.schurComplement *ᵥ sys.schurSolvePressure := by
            rw [← hS_expand]
        _ = sys.MpV *ᵥ (sys.MV⁻¹ *ᵥ sys.RV) +
              (sys.Rp - sys.MpV *ᵥ (sys.MV⁻¹ *ᵥ sys.RV)) := by
            rw [hS_eq]
        _ = sys.Rp := add_sub_cancel _ _

/-- In the incompressible limit `κ → ∞`, the pressure mass matrix `M_p(κ) = κ⁻¹ • M_{p,0}`
converges entrywise to zero (establishing the saddle-point limit on line 293). -/
theorem tendsto_pressureMassMatrix_incompressible {np : ℕ}
    (Mp₀ : Matrix (Fin np) (Fin np) ℝ) (i j : Fin np) :
    Tendsto (fun κ : ℝ => (κ⁻¹ • Mp₀) i j) atTop (𝓝 0) := by
  simp only [Matrix.smul_apply, smul_eq_mul]
  simpa using tendsto_inv_atTop_zero.mul_const (Mp₀ i j)

/-- Concrete positive-definite diagonal witness for `BlockLinearSystem`:
for `nv = 2`, `np = 1`, `M_V = 1`, `M_{Vp} = !![1; 0]`, `M_{pV} = !![-1, 0]`, and `M_p = !![c]`
with `c > -1` (including the incompressible saddle-point case `c = 0`), both `M_V` and the
Schur complement `S = !![c + 1]` are nonsingular and `isSolution_iff_schurSolve` applies. -/
theorem blockLinearSystem_saddlePoint_witness (c : ℝ) (hc : -1 < c) (RV : Fin 2 → ℝ)
    (Rp : Fin 1 → ℝ) :
    let sys : BlockLinearSystem 2 1 :=
      { MV := 1
        MVp := !![1; 0]
        MpV := !![-1, 0]
        Mp := !![c]
        RV := RV
        Rp := Rp }
    IsUnit sys.MV.det ∧ IsUnit sys.schurComplement.det ∧
      sys.IsSolution sys.schurSolveVelocity sys.schurSolvePressure := by
  intro sys
  have hMV : IsUnit sys.MV.det := by
    change IsUnit (1 : Matrix (Fin 2) (Fin 2) ℝ).det
    simp
  have hS : IsUnit sys.schurComplement.det := by
    have hdet : sys.schurComplement.det = c + 1 := by
      unfold BlockLinearSystem.schurComplement
      dsimp only [sys]
      rw [inv_one, Matrix.mul_one, Matrix.det_fin_one]
      simp
    rw [hdet, isUnit_iff_ne_zero]
    linarith
  exact ⟨hMV, hS, (sys.isSolution_iff_schurSolve hMV hS _ _).mpr ⟨rfl, rfl⟩⟩

end Papers.arxiv_2502_14284
