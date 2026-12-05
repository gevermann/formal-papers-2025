module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Coyle, Nilima Nigam, "The whys and
   hows of conditioning of DG plane wave Trefftz methods: a single element", arXiv:2509.14500v1,
   https://arxiv.org/abs/2509.14500. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GMRES
public import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning
public import Papers.arxiv_2509_14500.Defs

/-!
# Single-Element DG Variational Formulation, Preconditioning, and Relative $L^2$ Error

Single-element discontinuous Galerkin plane-wave Trefftz variational formulation, exact
variational-to-matrix bridge to `systemMatrix`, Trefftz flux consistency identity, left / right /
two-sided preconditioning residual and GMRES optimality/distortion analysis, singular
preconditioner non-uniqueness, and relative $L^2(K)$ error stability bounds for
`CoyleNigamArxiv_2025.tex` (Sections 1, 5, and 6).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_14500

open Complex InnerProductSpace MeasureTheory
open scoped BigOperators ComplexConjugate Matrix Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Single-Element DG Variational Formulation and Matrix Bridge -/

/-- Robin boundary datum $g = \nabla u \cdot \mathbf{n} + i \kappa u$ on $\partial K$. -/
def robinBoundaryData (κ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x n : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  normalDeriv u x n + Complex.I * (κ : ℂ) * u x

theorem robinBoundaryData_def (κ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x n : EuclideanSpace ℝ (Fin 2)) :
    robinBoundaryData κ u x n = normalDeriv u x n + Complex.I * (κ : ℂ) * u x := by rfl

/-- Single-element DG Trefftz sesquilinear form $\mathcal{A}_K(u, v)$ specializing
`\label{eq_A}` to $\mathcal{E}^I = \emptyset$ and $\mathcal{E}^B = \partial K$. -/
def singleElemDGForm (Γ : List BoundaryArc) (κ δ : ℝ)
    (u v : EuclideanSpace ℝ (Fin 2) → ℂ) : ℂ :=
  boundaryLineIntegral Γ fun x n ↦
    ((1 - δ : ℝ) : ℂ) * u x * star (normalDeriv v x n) +
      Complex.I * (κ : ℂ)⁻¹ * (δ : ℂ) * normalDeriv u x n * star (normalDeriv v x n) -
      (δ : ℂ) * normalDeriv u x n * star (v x) +
      Complex.I * (κ : ℂ) * ((1 - δ : ℝ) : ℂ) * u x * star (v x)

theorem singleElemDGForm_def (Γ : List BoundaryArc) (κ δ : ℝ)
    (u v : EuclideanSpace ℝ (Fin 2) → ℂ) :
    singleElemDGForm Γ κ δ u v =
      boundaryLineIntegral Γ fun x n ↦
        ((1 - δ : ℝ) : ℂ) * u x * star (normalDeriv v x n) +
          Complex.I * (κ : ℂ)⁻¹ * (δ : ℂ) * normalDeriv u x n * star (normalDeriv v x n) -
          (δ : ℂ) * normalDeriv u x n * star (v x) +
          Complex.I * (κ : ℂ) * ((1 - δ : ℝ) : ℂ) * u x * star (v x) := by rfl

/-- Single-element DG Trefftz linear functional $\ell_K(g, v)$ specializing `\label{eq_ell}`
with wave-number scaling $i \kappa^{-1}$ in place of the source's $i \omega^{-1}$ typo. -/
def singleElemDGRHS (Γ : List BoundaryArc) (κ δ : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ)
    (v : EuclideanSpace ℝ (Fin 2) → ℂ) : ℂ :=
  boundaryLineIntegral Γ fun x n ↦
    Complex.I * (κ : ℂ)⁻¹ * (δ : ℂ) * g x n * star (normalDeriv v x n) +
      ((1 - δ : ℝ) : ℂ) * g x n * star (v x)

theorem singleElemDGRHS_def (Γ : List BoundaryArc) (κ δ : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ)
    (v : EuclideanSpace ℝ (Fin 2) → ℂ) :
    singleElemDGRHS Γ κ δ g v =
      boundaryLineIntegral Γ fun x n ↦
        Complex.I * (κ : ℂ)⁻¹ * (δ : ℂ) * g x n * star (normalDeriv v x n) +
          ((1 - δ : ℝ) : ℂ) * g x n * star (v x) := by rfl

/-- Scaled single-element right-hand-side vector
$\mathbf{f}_m = -2 i \kappa \, \ell_K(g, \varphi_m)$ matching $-2 i \kappa \mathcal{A}_K$. -/
def singleElemRHSVec {p : ℕ} (Γ : List BoundaryArc) (κ δ : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ)
    (xK : EuclideanSpace ℝ (Fin 2)) (d : Fin p → EuclideanSpace ℝ (Fin 2)) : Fin p → ℂ :=
  fun m ↦ -2 * Complex.I * (κ : ℂ) * singleElemDGRHS Γ κ δ g (planeWave κ xK (d m))

theorem singleElemRHSVec_def {p : ℕ} (Γ : List BoundaryArc) (κ δ : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ)
    (xK : EuclideanSpace ℝ (Fin 2)) (d : Fin p → EuclideanSpace ℝ (Fin 2)) :
    singleElemRHSVec Γ κ δ g xK d =
      fun m ↦ -2 * Complex.I * (κ : ℂ) * singleElemDGRHS Γ κ δ g (planeWave κ xK (d m)) := by
  rfl

@[simp]
theorem singleElemRHSVec_apply {p : ℕ} (Γ : List BoundaryArc) (κ δ : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ)
    (xK : EuclideanSpace ℝ (Fin 2)) (d : Fin p → EuclideanSpace ℝ (Fin 2)) (m : Fin p) :
    singleElemRHSVec Γ κ δ g xK d m =
      -2 * Complex.I * (κ : ℂ) * singleElemDGRHS Γ κ δ g (planeWave κ xK (d m)) := by rfl

/-- A `BoundaryArc` is regular $C^1$ if the curve is continuous on `[seg.a, seg.b]`, both
coordinate functions are differentiable at every point of `[seg.a, seg.b]` with continuous
derivatives on `[seg.a, seg.b]`, and the parametric speed is strictly nonzero throughout
`[seg.a, seg.b]`. -/
def IsRegularC1Arc (seg : BoundaryArc) : Prop :=
  ContinuousOn seg.curve (Set.Icc seg.a seg.b) ∧
    (∀ t ∈ Set.Icc seg.a seg.b, DifferentiableAt ℝ (fun s ↦ (seg.curve s).ofLp 0) t) ∧
    (∀ t ∈ Set.Icc seg.a seg.b, DifferentiableAt ℝ (fun s ↦ (seg.curve s).ofLp 1) t) ∧
    ContinuousOn (fun t ↦ deriv (fun s ↦ (seg.curve s).ofLp 0) t) (Set.Icc seg.a seg.b) ∧
    ContinuousOn (fun t ↦ deriv (fun s ↦ (seg.curve s).ofLp 1) t) (Set.Icc seg.a seg.b) ∧
    ∀ t ∈ Set.Icc seg.a seg.b, curveSpeed seg.curve t ≠ 0

theorem isRegularC1Arc_def (seg : BoundaryArc) :
    IsRegularC1Arc seg ↔
      ContinuousOn seg.curve (Set.Icc seg.a seg.b) ∧
        (∀ t ∈ Set.Icc seg.a seg.b, DifferentiableAt ℝ (fun s ↦ (seg.curve s).ofLp 0) t) ∧
        (∀ t ∈ Set.Icc seg.a seg.b, DifferentiableAt ℝ (fun s ↦ (seg.curve s).ofLp 1) t) ∧
        ContinuousOn (fun t ↦ deriv (fun s ↦ (seg.curve s).ofLp 0) t) (Set.Icc seg.a seg.b) ∧
        ContinuousOn (fun t ↦ deriv (fun s ↦ (seg.curve s).ofLp 1) t) (Set.Icc seg.a seg.b) ∧
        ∀ t ∈ Set.Icc seg.a seg.b, curveSpeed seg.curve t ≠ 0 := by rfl

/-- A boundary list `Γ` is piecewise regular $C^1$ if every constituent arc is regular $C^1$. -/
def IsRegularC1Boundary (Γ : List BoundaryArc) : Prop :=
  ∀ seg ∈ Γ, IsRegularC1Arc seg

theorem isRegularC1Boundary_def (Γ : List BoundaryArc) :
    IsRegularC1Boundary Γ ↔ ∀ seg ∈ Γ, IsRegularC1Arc seg := by rfl

@[simp]
theorem isRegularC1Boundary_nil : IsRegularC1Boundary [] := by
  intro _ h
  simp at h

@[simp]
theorem isRegularC1Boundary_cons (seg : BoundaryArc) (Γ : List BoundaryArc) :
    IsRegularC1Boundary (seg :: Γ) ↔ IsRegularC1Arc seg ∧ IsRegularC1Boundary Γ := by
  simp [IsRegularC1Boundary]

/-- Every nonzero-radius disk boundary `diskBoundary h` is piecewise regular $C^1$. -/
theorem isRegularC1Boundary_diskBoundary {h : ℝ} (hh : h ≠ 0) :
    IsRegularC1Boundary (diskBoundary h) := by
  intro seg hseg
  rw [diskBoundary_def, List.mem_singleton] at hseg
  subst hseg
  have hcont_curve : Continuous (fun t ↦ polarVec h t) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · change Continuous (fun t ↦ (polarVec h t).ofLp 0)
      simp_rw [polarVec_ofLp_zero]
      fun_prop
    · change Continuous (fun t ↦ (polarVec h t).ofLp 1)
      simp_rw [polarVec_ofLp_one]
      fun_prop
  have hhasDeriv0 : ∀ t : ℝ,
      HasDerivAt (fun s ↦ (polarVec h s).ofLp 0) (-(h * Real.sin t)) t := by
    intro t
    have hfun : (fun s ↦ (polarVec h s).ofLp 0) = fun s ↦ h * Real.cos s := by
      ext s
      exact polarVec_ofLp_zero h s
    rw [hfun]
    simpa [mul_neg] using (Real.hasDerivAt_cos t).const_mul h
  have hhasDeriv1 : ∀ t : ℝ,
      HasDerivAt (fun s ↦ (polarVec h s).ofLp 1) (h * Real.cos t) t := by
    intro t
    have hfun : (fun s ↦ (polarVec h s).ofLp 1) = fun s ↦ h * Real.sin s := by
      ext s
      exact polarVec_ofLp_one h s
    rw [hfun]
    exact (Real.hasDerivAt_sin t).const_mul h
  have hderiv0 : ∀ t : ℝ, deriv (fun s ↦ (polarVec h s).ofLp 0) t = -(h * Real.sin t) :=
    fun t ↦ (hhasDeriv0 t).deriv
  have hderiv1 : ∀ t : ℝ, deriv (fun s ↦ (polarVec h s).ofLp 1) t = h * Real.cos t :=
    fun t ↦ (hhasDeriv1 t).deriv
  refine ⟨hcont_curve.continuousOn, fun t _ ↦ (hhasDeriv0 t).differentiableAt,
    fun t _ ↦ (hhasDeriv1 t).differentiableAt, ?_, ?_, ?_⟩
  · simp_rw [hderiv0]
    exact Continuous.continuousOn (by fun_prop)
  · simp_rw [hderiv1]
    exact Continuous.continuousOn (by fun_prop)
  · intro t _
    rw [curveSpeed_def, hderiv0, hderiv1]
    have hsq : (-(h * Real.sin t)) ^ 2 + (h * Real.cos t) ^ 2 = h ^ 2 := by
      calc (-(h * Real.sin t)) ^ 2 + (h * Real.cos t) ^ 2
          = h ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
        _ = h ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
    rw [hsq, Real.sqrt_sq_eq_abs]
    exact abs_ne_zero.mpr hh

private lemma continuousOn_curveSpeed {seg : BoundaryArc} (hseg : IsRegularC1Arc seg) :
    ContinuousOn (curveSpeed seg.curve) (Set.Icc seg.a seg.b) := by
  have heq : curveSpeed seg.curve = fun t ↦
      Real.sqrt ((deriv (fun s ↦ (seg.curve s).ofLp 0) t) ^ 2 +
        (deriv (fun s ↦ (seg.curve s).ofLp 1) t) ^ 2) :=
    funext fun t ↦ curveSpeed_def _ t
  rw [heq]
  rcases hseg with ⟨_, _, _, hd0, hd1, _⟩
  exact ((hd0.pow 2).add (hd1.pow 2)).sqrt

private lemma continuousOn_curveOutwardNormal {seg : BoundaryArc} (hseg : IsRegularC1Arc seg) :
    ContinuousOn (curveOutwardNormal seg.curve) (Set.Icc seg.a seg.b) := by
  have hspd := continuousOn_curveSpeed hseg
  have heq : curveOutwardNormal seg.curve = fun t ↦ (curveSpeed seg.curve t)⁻¹ •
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![deriv (fun s ↦ (seg.curve s).ofLp 1) t, -deriv (fun s ↦ (seg.curve s).ofLp 0) t] :=
    funext fun t ↦ curveOutwardNormal_def _ t
  rw [heq]
  rcases hseg with ⟨_, _, _, hd0, hd1, hne⟩
  have hinv : ContinuousOn (fun t ↦ (curveSpeed seg.curve t)⁻¹) (Set.Icc seg.a seg.b) :=
    hspd.inv₀ hne
  have hvec : ContinuousOn
      (fun t ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![deriv (fun s ↦ (seg.curve s).ofLp 1) t, -deriv (fun s ↦ (seg.curve s).ofLp 0) t])
      (Set.Icc seg.a seg.b) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn ?_
    refine continuousOn_pi.mpr fun i ↦ ?_
    fin_cases i
    · simpa using hd1
    · simpa using hd0.neg
  exact hinv.smul hvec

private lemma continuousOn_normalDeriv_of_contDiff {seg : BoundaryArc} (hseg : IsRegularC1Arc seg)
    {u : EuclideanSpace ℝ (Fin 2) → ℂ} (hu : ContDiff ℝ 1 u) :
    ContinuousOn (fun t ↦ normalDeriv u (seg.curve t) (curveOutwardNormal seg.curve t))
      (Set.Icc seg.a seg.b) := by
  have heq : (fun t ↦ normalDeriv u (seg.curve t) (curveOutwardNormal seg.curve t)) =
      fun t ↦ fderiv ℝ u (seg.curve t) (curveOutwardNormal seg.curve t) :=
    funext fun t ↦ normalDeriv_def _ _ _
  rw [heq]
  have hfd : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  exact (hfd.comp_continuousOn hseg.1).clm_apply (continuousOn_curveOutwardNormal hseg)

private lemma intervalIntegrable_boundaryIntegrand {seg : BoundaryArc} (hseg : IsRegularC1Arc seg)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ)
    (hF : ContinuousOn (fun t ↦ F (seg.curve t) (curveOutwardNormal seg.curve t))
      (Set.Icc seg.a seg.b)) :
    IntervalIntegrable
      (fun t ↦ F (seg.curve t) (curveOutwardNormal seg.curve t) *
        (curveSpeed seg.curve t : ℂ)) volume seg.a seg.b := by
  have hspd : ContinuousOn (fun t ↦ (curveSpeed seg.curve t : ℂ)) (Set.Icc seg.a seg.b) :=
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_curveSpeed hseg)
  have hcont := hF.mul hspd
  rw [← Set.uIcc_of_le seg.hab.le] at hcont
  exact hcont.intervalIntegrable

private lemma boundaryLineIntegral_nil
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ) :
    boundaryLineIntegral [] F = 0 := by
  rw [boundaryLineIntegral_def]
  simp

private lemma boundaryLineIntegral_cons (seg : BoundaryArc) (rest : List BoundaryArc)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ) :
    boundaryLineIntegral (seg :: rest) F =
      (∫ t in seg.a..seg.b,
          F (seg.curve t) (curveOutwardNormal seg.curve t) * (curveSpeed seg.curve t : ℂ)) +
        boundaryLineIntegral rest F := by
  rw [boundaryLineIntegral_def, boundaryLineIntegral_def, List.map_cons, List.sum_cons]

private lemma star_boundaryLineIntegral (Γ : List BoundaryArc)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ) :
    star (boundaryLineIntegral Γ F) =
      boundaryLineIntegral Γ (fun x n ↦ star (F x n)) := by
  induction Γ with
  | nil => simp [boundaryLineIntegral_nil]
  | cons seg rest ih =>
    rw [boundaryLineIntegral_cons, boundaryLineIntegral_cons, star_add, ih]
    congr 1
    rw [RCLike.star_def, ← intervalIntegral.intervalIntegral_conj]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp

private lemma boundaryLineIntegral_zero (Γ : List BoundaryArc) :
    boundaryLineIntegral Γ (fun _ _ ↦ 0) = 0 := by
  induction Γ with
  | nil => exact boundaryLineIntegral_nil _
  | cons seg rest ih =>
    rw [boundaryLineIntegral_cons, ih, add_zero]
    simp

private lemma boundaryLineIntegral_const_mul (Γ : List BoundaryArc) (c : ℂ)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ) :
    c * boundaryLineIntegral Γ F = boundaryLineIntegral Γ (fun x n ↦ c * F x n) := by
  induction Γ with
  | nil => simp [boundaryLineIntegral_nil]
  | cons seg rest ih =>
    rw [boundaryLineIntegral_cons, boundaryLineIntegral_cons, mul_add, ih,
      ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring

private lemma boundaryLineIntegral_add (Γ : List BoundaryArc)
    (F₁ F₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ)
    (h₁ : ∀ seg ∈ Γ, IntervalIntegrable
      (fun t ↦ F₁ (seg.curve t) (curveOutwardNormal seg.curve t) * (curveSpeed seg.curve t : ℂ))
      volume seg.a seg.b)
    (h₂ : ∀ seg ∈ Γ, IntervalIntegrable
      (fun t ↦ F₂ (seg.curve t) (curveOutwardNormal seg.curve t) * (curveSpeed seg.curve t : ℂ))
      volume seg.a seg.b) :
    boundaryLineIntegral Γ F₁ + boundaryLineIntegral Γ F₂ =
      boundaryLineIntegral Γ (fun x n ↦ F₁ x n + F₂ x n) := by
  induction Γ with
  | nil => simp [boundaryLineIntegral_nil]
  | cons seg rest ih =>
    have hrest₁ : ∀ s ∈ rest, IntervalIntegrable
        (fun t ↦ F₁ (s.curve t) (curveOutwardNormal s.curve t) * (curveSpeed s.curve t : ℂ))
        volume s.a s.b := fun s hs ↦ h₁ s (List.mem_cons_of_mem seg hs)
    have hrest₂ : ∀ s ∈ rest, IntervalIntegrable
        (fun t ↦ F₂ (s.curve t) (curveOutwardNormal s.curve t) * (curveSpeed s.curve t : ℂ))
        volume s.a s.b := fun s hs ↦ h₂ s (List.mem_cons_of_mem seg hs)
    rw [boundaryLineIntegral_cons, boundaryLineIntegral_cons, boundaryLineIntegral_cons,
      add_add_add_comm, ih hrest₁ hrest₂,
      ← intervalIntegral.integral_add (h₁ seg List.mem_cons_self) (h₂ seg List.mem_cons_self)]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring

private lemma boundaryLineIntegral_sub (Γ : List BoundaryArc)
    (F₁ F₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ)
    (h₁ : ∀ seg ∈ Γ, IntervalIntegrable
      (fun t ↦ F₁ (seg.curve t) (curveOutwardNormal seg.curve t) * (curveSpeed seg.curve t : ℂ))
      volume seg.a seg.b)
    (h₂ : ∀ seg ∈ Γ, IntervalIntegrable
      (fun t ↦ F₂ (seg.curve t) (curveOutwardNormal seg.curve t) * (curveSpeed seg.curve t : ℂ))
      volume seg.a seg.b) :
    boundaryLineIntegral Γ F₁ - boundaryLineIntegral Γ F₂ =
      boundaryLineIntegral Γ (fun x n ↦ F₁ x n - F₂ x n) := by
  have hneg : -boundaryLineIntegral Γ F₂ = boundaryLineIntegral Γ (fun x n ↦ -F₂ x n) := by
    simpa using boundaryLineIntegral_const_mul Γ (-1) F₂
  have h₂' : ∀ seg ∈ Γ, IntervalIntegrable
      (fun t ↦ -F₂ (seg.curve t) (curveOutwardNormal seg.curve t) *
        (curveSpeed seg.curve t : ℂ)) volume seg.a seg.b := by
    intro seg hseg
    have heq : (fun t ↦ -F₂ (seg.curve t) (curveOutwardNormal seg.curve t) *
        (curveSpeed seg.curve t : ℂ)) =
        fun t ↦ -(F₂ (seg.curve t) (curveOutwardNormal seg.curve t) *
          (curveSpeed seg.curve t : ℂ)) := by
      ext t
      ring
    rw [heq]
    exact (h₂ seg hseg).neg
  rw [sub_eq_add_neg, hneg, boundaryLineIntegral_add Γ F₁ (fun x n ↦ -F₂ x n) h₁ h₂']
  simp_rw [← sub_eq_add_neg]

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) {a b : ℝ}
    (g : ι → ℝ → ℂ) (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, g i t) volume a b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s' hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hg x (Finset.mem_insert_self x s')).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma boundaryLineIntegral_sum {ι : Type*} (s : Finset ι) (Γ : List BoundaryArc)
    (F : ι → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ)
    (hF : ∀ i ∈ s, ∀ seg ∈ Γ, IntervalIntegrable
      (fun t ↦ F i (seg.curve t) (curveOutwardNormal seg.curve t) * (curveSpeed seg.curve t : ℂ))
      volume seg.a seg.b) :
    ∑ i ∈ s, boundaryLineIntegral Γ (F i) =
      boundaryLineIntegral Γ (fun x n ↦ ∑ i ∈ s, F i x n) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp [boundaryLineIntegral_zero]
  | @insert a s' ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hFs' : ∀ i ∈ s', ∀ seg ∈ Γ, IntervalIntegrable
        (fun t ↦ F i (seg.curve t) (curveOutwardNormal seg.curve t) *
          (curveSpeed seg.curve t : ℂ)) volume seg.a seg.b :=
      fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    rw [ih hFs']
    have ha_int : ∀ seg ∈ Γ, IntervalIntegrable
        (fun t ↦ F a (seg.curve t) (curveOutwardNormal seg.curve t) *
          (curveSpeed seg.curve t : ℂ)) volume seg.a seg.b :=
      hF a (Finset.mem_insert_self a s')
    have hs'_int : ∀ seg ∈ Γ, IntervalIntegrable
        (fun t ↦ (∑ i ∈ s', F i (seg.curve t) (curveOutwardNormal seg.curve t)) *
          (curveSpeed seg.curve t : ℂ)) volume seg.a seg.b := by
      intro seg hseg
      have heq : (fun t ↦ (∑ i ∈ s', F i (seg.curve t) (curveOutwardNormal seg.curve t)) *
          (curveSpeed seg.curve t : ℂ)) =
          fun t ↦ ∑ i ∈ s', F i (seg.curve t) (curveOutwardNormal seg.curve t) *
            (curveSpeed seg.curve t : ℂ) := by
        ext t
        rw [Finset.sum_mul]
      rw [heq]
      exact intervalIntegrable_finset_sum s' _ fun i hi ↦ hFs' i hi seg hseg
    exact boundaryLineIntegral_add Γ (F a) (fun x n ↦ ∑ i ∈ s', F i x n) ha_int hs'_int

private lemma normalDeriv_const_mul {u : EuclideanSpace ℝ (Fin 2) → ℂ} (c : ℂ)
    {x n : EuclideanSpace ℝ (Fin 2)} (hu : DifferentiableAt ℝ u x) :
    normalDeriv (fun y ↦ c * u y) x n = c * normalDeriv u x n := by
  rw [normalDeriv_def, normalDeriv_def]
  change fderiv ℝ (c • u) x n = c * fderiv ℝ u x n
  rw [fderiv_const_smul hu, smul_apply, smul_eq_mul]

private lemma normalDeriv_sum {ι : Type*} (s : Finset ι)
    (u : ι → EuclideanSpace ℝ (Fin 2) → ℂ) {x n : EuclideanSpace ℝ (Fin 2)}
    (hu : ∀ i ∈ s, DifferentiableAt ℝ (u i) x) :
    normalDeriv (fun y ↦ ∑ i ∈ s, u i y) x n = ∑ i ∈ s, normalDeriv (u i) x n := by
  rw [normalDeriv_def]
  have heq : (fun y ↦ ∑ i ∈ s, u i y) = ∑ i ∈ s, u i := by
    ext y
    exact (Finset.sum_apply y s u).symm
  rw [heq, fderiv_sum hu, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (normalDeriv_def (u i) x n).symm

private lemma contDiff_planeWaveComb {p : ℕ} (κ : ℝ) (xK : EuclideanSpace ℝ (Fin 2))
    (d : Fin p → EuclideanSpace ℝ (Fin 2)) (α : Fin p → ℂ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (planeWaveComb κ xK d α) := by
  have hfun : planeWaveComb κ xK d α =
      fun x ↦ ∑ ℓ : Fin p, α ℓ • planeWave κ xK (d ℓ) x := by
    ext x
    rw [planeWaveComb_def]
    simp [smul_eq_mul]
  rw [hfun]
  exact ContDiff.sum fun ℓ _ ↦ (contDiff_planeWave κ xK (d ℓ)).const_smul (α ℓ)

private lemma intervalIntegrable_dg_term_uu {Γ : List BoundaryArc} (hΓ : IsRegularC1Boundary Γ)
    {u v : EuclideanSpace ℝ (Fin 2) → ℂ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    ∀ seg ∈ Γ, IntervalIntegrable
      (fun t ↦ u (seg.curve t) * star (v (seg.curve t)) * (curveSpeed seg.curve t : ℂ))
      volume seg.a seg.b := by
  intro seg hseg
  refine intervalIntegrable_boundaryIntegrand (hΓ seg hseg) (fun x _ ↦ u x * star (v x)) ?_
  exact (hu.continuous.comp_continuousOn (hΓ seg hseg).1).mul
    ((hv.continuous.comp_continuousOn (hΓ seg hseg).1).star)

private lemma intervalIntegrable_dg_term_un {Γ : List BoundaryArc} (hΓ : IsRegularC1Boundary Γ)
    {u v : EuclideanSpace ℝ (Fin 2) → ℂ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    ∀ seg ∈ Γ, IntervalIntegrable
      (fun t ↦ u (seg.curve t) *
        star (normalDeriv v (seg.curve t) (curveOutwardNormal seg.curve t)) *
        (curveSpeed seg.curve t : ℂ)) volume seg.a seg.b := by
  intro seg hseg
  refine intervalIntegrable_boundaryIntegrand (hΓ seg hseg)
    (fun x n ↦ u x * star (normalDeriv v x n)) ?_
  exact (hu.continuous.comp_continuousOn (hΓ seg hseg).1).mul
    ((continuousOn_normalDeriv_of_contDiff (hΓ seg hseg) hv).star)

private lemma intervalIntegrable_dg_term_nu {Γ : List BoundaryArc} (hΓ : IsRegularC1Boundary Γ)
    {u v : EuclideanSpace ℝ (Fin 2) → ℂ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    ∀ seg ∈ Γ, IntervalIntegrable
      (fun t ↦ normalDeriv u (seg.curve t) (curveOutwardNormal seg.curve t) *
        star (v (seg.curve t)) * (curveSpeed seg.curve t : ℂ)) volume seg.a seg.b := by
  intro seg hseg
  refine intervalIntegrable_boundaryIntegrand (hΓ seg hseg)
    (fun x n ↦ normalDeriv u x n * star (v x)) ?_
  exact (continuousOn_normalDeriv_of_contDiff (hΓ seg hseg) hu).mul
    ((hv.continuous.comp_continuousOn (hΓ seg hseg).1).star)

private lemma intervalIntegrable_dg_term_nn {Γ : List BoundaryArc} (hΓ : IsRegularC1Boundary Γ)
    {u v : EuclideanSpace ℝ (Fin 2) → ℂ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    ∀ seg ∈ Γ, IntervalIntegrable
      (fun t ↦ normalDeriv u (seg.curve t) (curveOutwardNormal seg.curve t) *
        star (normalDeriv v (seg.curve t) (curveOutwardNormal seg.curve t)) *
        (curveSpeed seg.curve t : ℂ)) volume seg.a seg.b := by
  intro seg hseg
  refine intervalIntegrable_boundaryIntegrand (hΓ seg hseg)
    (fun x n ↦ normalDeriv u x n * star (normalDeriv v x n)) ?_
  exact (continuousOn_normalDeriv_of_contDiff (hΓ seg hseg) hu).mul
    ((continuousOn_normalDeriv_of_contDiff (hΓ seg hseg) hv).star)

private lemma intervalIntegrable_singleElemDGForm_integrand {Γ : List BoundaryArc}
    (hΓ : IsRegularC1Boundary Γ) (κ δ : ℝ) {u v : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    ∀ seg ∈ Γ, IntervalIntegrable
      (fun t ↦ (((1 - δ : ℝ) : ℂ) * u (seg.curve t) *
          star (normalDeriv v (seg.curve t) (curveOutwardNormal seg.curve t)) +
          Complex.I * (κ : ℂ)⁻¹ * (δ : ℂ) *
            normalDeriv u (seg.curve t) (curveOutwardNormal seg.curve t) *
            star (normalDeriv v (seg.curve t) (curveOutwardNormal seg.curve t)) -
          (δ : ℂ) * normalDeriv u (seg.curve t) (curveOutwardNormal seg.curve t) *
            star (v (seg.curve t)) +
          Complex.I * (κ : ℂ) * ((1 - δ : ℝ) : ℂ) * u (seg.curve t) * star (v (seg.curve t))) *
        (curveSpeed seg.curve t : ℂ)) volume seg.a seg.b := by
  intro seg hseg
  refine intervalIntegrable_boundaryIntegrand (hΓ seg hseg)
    (fun x n ↦ ((1 - δ : ℝ) : ℂ) * u x * star (normalDeriv v x n) +
      Complex.I * (κ : ℂ)⁻¹ * (δ : ℂ) * normalDeriv u x n * star (normalDeriv v x n) -
      (δ : ℂ) * normalDeriv u x n * star (v x) +
      Complex.I * (κ : ℂ) * ((1 - δ : ℝ) : ℂ) * u x * star (v x)) ?_
  have hu_c := hu.continuous.comp_continuousOn (hΓ seg hseg).1
  have hv_c := hv.continuous.comp_continuousOn (hΓ seg hseg).1
  have hun_c := continuousOn_normalDeriv_of_contDiff (hΓ seg hseg) hu
  have hvn_c := continuousOn_normalDeriv_of_contDiff (hΓ seg hseg) hv
  exact ((((continuousOn_const.mul hu_c).mul hvn_c.star).add
    ((continuousOn_const.mul hun_c).mul hvn_c.star)).sub
    ((continuousOn_const.mul hun_c).mul hv_c.star)).add
    ((continuousOn_const.mul hu_c).mul hv_c.star)

/-- Exact variational-to-matrix entry identity at $\delta = 1/2$:
$-2 i \kappa \, \mathcal{A}_K(\varphi_m, \varphi_\ell) = [\mathtt{SyS}]_{m, \ell}$. -/
theorem neg_two_I_mul_kappa_mul_singleElemDGForm_planeWave {p : ℕ} {Γ : List BoundaryArc}
    (hΓ : IsRegularC1Boundary Γ) {κ : ℝ} (hκ : κ ≠ 0) (xK : EuclideanSpace ℝ (Fin 2))
    (d : Fin p → EuclideanSpace ℝ (Fin 2)) (m ℓ : Fin p) :
    -2 * Complex.I * (κ : ℂ) *
        singleElemDGForm Γ κ (1 / 2) (planeWave κ xK (d m)) (planeWave κ xK (d ℓ)) =
      systemMatrix Γ κ xK d m ℓ := by
  have hm_cd : ContDiff ℝ 1 (planeWave κ xK (d m)) := contDiff_planeWave κ xK (d m)
  have hℓ_cd : ContDiff ℝ 1 (planeWave κ xK (d ℓ)) := contDiff_planeWave κ xK (d ℓ)
  have hM := intervalIntegrable_dg_term_uu hΓ hm_cd hℓ_cd
  have hS1 := intervalIntegrable_dg_term_nu hΓ hm_cd hℓ_cd
  have hS2 := intervalIntegrable_dg_term_un hΓ hm_cd hℓ_cd
  have hD := intervalIntegrable_dg_term_nn hΓ hm_cd hℓ_cd
  let F_M : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun x _ ↦ (κ : ℂ) ^ 2 * (planeWave κ xK (d m) x * star (planeWave κ xK (d ℓ) x))
  let F_S : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun x n ↦ Complex.I * (κ : ℂ) *
      (normalDeriv (planeWave κ xK (d m)) x n * star (planeWave κ xK (d ℓ) x) -
        planeWave κ xK (d m) x * star (normalDeriv (planeWave κ xK (d ℓ)) x n))
  let F_D : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun x n ↦ normalDeriv (planeWave κ xK (d m)) x n *
      star (normalDeriv (planeWave κ xK (d ℓ)) x n)
  have hM_int : ∀ seg ∈ Γ, IntervalIntegrable
      (fun t ↦ F_M (seg.curve t) (curveOutwardNormal seg.curve t) * (curveSpeed seg.curve t : ℂ))
      volume seg.a seg.b := by
    intro seg hseg
    have hcm := (hM seg hseg).const_mul ((κ : ℂ) ^ 2)
    have heq : (fun t ↦ (κ : ℂ) ^ 2 * (planeWave κ xK (d m) (seg.curve t) *
          star (planeWave κ xK (d ℓ) (seg.curve t)) * (curveSpeed seg.curve t : ℂ))) =
        fun t ↦ F_M (seg.curve t) (curveOutwardNormal seg.curve t) *
          (curveSpeed seg.curve t : ℂ) := by
      ext t
      simp [F_M, mul_assoc]
    rwa [heq] at hcm
  have hS_int : ∀ seg ∈ Γ, IntervalIntegrable
      (fun t ↦ F_S (seg.curve t) (curveOutwardNormal seg.curve t) * (curveSpeed seg.curve t : ℂ))
      volume seg.a seg.b := by
    intro seg hseg
    have hcs := ((hS1 seg hseg).sub (hS2 seg hseg)).const_mul (Complex.I * (κ : ℂ))
    have heq : (fun t ↦ Complex.I * (κ : ℂ) *
          (normalDeriv (planeWave κ xK (d m)) (seg.curve t) (curveOutwardNormal seg.curve t) *
            star (planeWave κ xK (d ℓ) (seg.curve t)) * (curveSpeed seg.curve t : ℂ) -
            planeWave κ xK (d m) (seg.curve t) *
              star (normalDeriv (planeWave κ xK (d ℓ)) (seg.curve t)
                (curveOutwardNormal seg.curve t)) * (curveSpeed seg.curve t : ℂ))) =
        fun t ↦ F_S (seg.curve t) (curveOutwardNormal seg.curve t) *
          (curveSpeed seg.curve t : ℂ) := by
      ext t
      simp only [F_S]
      ring
    rwa [heq] at hcs
  have hMS_int : ∀ seg ∈ Γ, IntervalIntegrable
      (fun t ↦ (F_M (seg.curve t) (curveOutwardNormal seg.curve t) +
          F_S (seg.curve t) (curveOutwardNormal seg.curve t)) *
        (curveSpeed seg.curve t : ℂ)) volume seg.a seg.b := by
    intro seg hseg
    have hadd := (hM_int seg hseg).add (hS_int seg hseg)
    have heq : (fun t ↦ F_M (seg.curve t) (curveOutwardNormal seg.curve t) *
            (curveSpeed seg.curve t : ℂ) +
          F_S (seg.curve t) (curveOutwardNormal seg.curve t) *
            (curveSpeed seg.curve t : ℂ)) =
        fun t ↦ (F_M (seg.curve t) (curveOutwardNormal seg.curve t) +
          F_S (seg.curve t) (curveOutwardNormal seg.curve t)) *
          (curveSpeed seg.curve t : ℂ) := by
      ext t
      ring
    rwa [heq] at hadd
  rw [systemMatrix_def]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
    massMatrix_apply, crossMatrix_apply, stiffnessMatrix_apply, smul_eq_mul]
  rw [star_boundaryLineIntegral]
  have hstar : (fun x n ↦ star (normalDeriv (planeWave κ xK (d ℓ)) x n *
      star (planeWave κ xK (d m) x))) =
      fun x n ↦ planeWave κ xK (d m) x * star (normalDeriv (planeWave κ xK (d ℓ)) x n) := by
    ext x n
    simp [mul_comm]
  rw [hstar, boundaryLineIntegral_sub Γ _ _ hS1 hS2, boundaryLineIntegral_const_mul,
    boundaryLineIntegral_const_mul, boundaryLineIntegral_add Γ F_M F_S hM_int hS_int,
    boundaryLineIntegral_add Γ (fun x n ↦ F_M x n + F_S x n) F_D hMS_int hD,
    singleElemDGForm_def, boundaryLineIntegral_const_mul]
  congr 1
  ext x n
  simp only [F_M, F_S, F_D]
  have hκC : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  have hhalf : ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) = 1 / 2 := by norm_num
  have hhalf' : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by norm_num
  rw [hhalf, hhalf']
  field_simp [hκC]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Left $\mathbb{C}$-linearity of `singleElemDGForm` over finite plane-wave combinations. -/
theorem singleElemDGForm_planeWaveComb_left {p : ℕ} {Γ : List BoundaryArc}
    (hΓ : IsRegularC1Boundary Γ) (κ δ : ℝ) (xK : EuclideanSpace ℝ (Fin 2))
    (d : Fin p → EuclideanSpace ℝ (Fin 2)) (α : Fin p → ℂ)
    {v : EuclideanSpace ℝ (Fin 2) → ℂ} (hv : ContDiff ℝ 1 v) :
    singleElemDGForm Γ κ δ (planeWaveComb κ xK d α) v =
      ∑ m : Fin p, α m * singleElemDGForm Γ κ δ (planeWave κ xK (d m)) v := by
  have hsum : ∀ m : Fin p,
      α m * singleElemDGForm Γ κ δ (planeWave κ xK (d m)) v =
        boundaryLineIntegral Γ (fun x n ↦ α m *
          (((1 - δ : ℝ) : ℂ) * planeWave κ xK (d m) x * star (normalDeriv v x n) +
            Complex.I * (κ : ℂ)⁻¹ * (δ : ℂ) * normalDeriv (planeWave κ xK (d m)) x n *
              star (normalDeriv v x n) -
            (δ : ℂ) * normalDeriv (planeWave κ xK (d m)) x n * star (v x) +
            Complex.I * (κ : ℂ) * ((1 - δ : ℝ) : ℂ) * planeWave κ xK (d m) x *
              star (v x))) := by
    intro m
    rw [singleElemDGForm_def, boundaryLineIntegral_const_mul]
  simp_rw [hsum]
  rw [boundaryLineIntegral_sum Finset.univ Γ _ fun m _ ↦ ?_]
  · rw [singleElemDGForm_def]
    congr 1
    ext x n
    have hdiff : ∀ m ∈ (Finset.univ : Finset (Fin p)),
        DifferentiableAt ℝ (fun y ↦ α m * planeWave κ xK (d m) y) x := fun m _ ↦
      ((contDiff_planeWave κ xK (d m)).differentiable one_ne_zero x).const_mul (α m)
    have hcomb_eq : planeWaveComb κ xK d α =
        fun y ↦ ∑ m : Fin p, α m * planeWave κ xK (d m) y := by
      ext y
      exact planeWaveComb_def κ xK d α y
    have hnd : normalDeriv (planeWaveComb κ xK d α) x n =
        ∑ m : Fin p, α m * normalDeriv (planeWave κ xK (d m)) x n := by
      rw [hcomb_eq, normalDeriv_sum Finset.univ _ hdiff]
      refine Finset.sum_congr rfl fun m _ ↦ normalDeriv_const_mul (α m)
        ((contDiff_planeWave κ xK (d m)).differentiable one_ne_zero x)
    rw [planeWaveComb_def, hnd]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  · intro seg hseg
    have hint := intervalIntegrable_singleElemDGForm_integrand hΓ κ δ
      (contDiff_planeWave κ xK (d m)) hv seg hseg
    have hcm := hint.const_mul (α m)
    have heq : (fun t ↦ α m *
          ((((1 - δ : ℝ) : ℂ) * planeWave κ xK (d m) (seg.curve t) *
              star (normalDeriv v (seg.curve t) (curveOutwardNormal seg.curve t)) +
              Complex.I * (κ : ℂ)⁻¹ * (δ : ℂ) *
                normalDeriv (planeWave κ xK (d m)) (seg.curve t) (curveOutwardNormal seg.curve t) *
                star (normalDeriv v (seg.curve t) (curveOutwardNormal seg.curve t)) -
              (δ : ℂ) *
                normalDeriv (planeWave κ xK (d m)) (seg.curve t) (curveOutwardNormal seg.curve t) *
                star (v (seg.curve t)) +
              Complex.I * (κ : ℂ) * ((1 - δ : ℝ) : ℂ) * planeWave κ xK (d m) (seg.curve t) *
                star (v (seg.curve t))) *
            (curveSpeed seg.curve t : ℂ))) =
        fun t ↦ (α m *
          (((1 - δ : ℝ) : ℂ) * planeWave κ xK (d m) (seg.curve t) *
              star (normalDeriv v (seg.curve t) (curveOutwardNormal seg.curve t)) +
              Complex.I * (κ : ℂ)⁻¹ * (δ : ℂ) *
                normalDeriv (planeWave κ xK (d m)) (seg.curve t) (curveOutwardNormal seg.curve t) *
                star (normalDeriv v (seg.curve t) (curveOutwardNormal seg.curve t)) -
              (δ : ℂ) *
                normalDeriv (planeWave κ xK (d m)) (seg.curve t) (curveOutwardNormal seg.curve t) *
                star (v (seg.curve t)) +
              Complex.I * (κ : ℂ) * ((1 - δ : ℝ) : ℂ) * planeWave κ xK (d m) (seg.curve t) *
                star (v (seg.curve t)))) *
          (curveSpeed seg.curve t : ℂ) := by
      ext t
      ring
    rwa [heq] at hcm

/-- Conjugate $\mathbb{C}$-linearity of `singleElemDGForm` in the second argument over finite
plane-wave combinations. -/
theorem singleElemDGForm_planeWaveComb_right {p : ℕ} {Γ : List BoundaryArc}
    (hΓ : IsRegularC1Boundary Γ) (κ δ : ℝ) (xK : EuclideanSpace ℝ (Fin 2))
    (d : Fin p → EuclideanSpace ℝ (Fin 2)) {u : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu : ContDiff ℝ 1 u) (β : Fin p → ℂ) :
    singleElemDGForm Γ κ δ u (planeWaveComb κ xK d β) =
      ∑ ℓ : Fin p, star (β ℓ) * singleElemDGForm Γ κ δ u (planeWave κ xK (d ℓ)) := by
  have hsum : ∀ ℓ : Fin p,
      star (β ℓ) * singleElemDGForm Γ κ δ u (planeWave κ xK (d ℓ)) =
        boundaryLineIntegral Γ (fun x n ↦ star (β ℓ) *
          (((1 - δ : ℝ) : ℂ) * u x *
              star (normalDeriv (planeWave κ xK (d ℓ)) x n) +
            Complex.I * (κ : ℂ)⁻¹ * (δ : ℂ) * normalDeriv u x n *
              star (normalDeriv (planeWave κ xK (d ℓ)) x n) -
            (δ : ℂ) * normalDeriv u x n * star (planeWave κ xK (d ℓ) x) +
            Complex.I * (κ : ℂ) * ((1 - δ : ℝ) : ℂ) * u x *
              star (planeWave κ xK (d ℓ) x))) := by
    intro ℓ
    rw [singleElemDGForm_def, boundaryLineIntegral_const_mul]
  simp_rw [hsum]
  rw [boundaryLineIntegral_sum Finset.univ Γ _ fun ℓ _ ↦ ?_]
  · rw [singleElemDGForm_def]
    congr 1
    ext x n
    have hdiff : ∀ ℓ ∈ (Finset.univ : Finset (Fin p)),
        DifferentiableAt ℝ (fun y ↦ β ℓ * planeWave κ xK (d ℓ) y) x := fun ℓ _ ↦
      ((contDiff_planeWave κ xK (d ℓ)).differentiable one_ne_zero x).const_mul (β ℓ)
    have hcomb_eq : planeWaveComb κ xK d β =
        fun y ↦ ∑ ℓ : Fin p, β ℓ * planeWave κ xK (d ℓ) y := by
      ext y
      exact planeWaveComb_def κ xK d β y
    have hnd : normalDeriv (planeWaveComb κ xK d β) x n =
        ∑ ℓ : Fin p, β ℓ * normalDeriv (planeWave κ xK (d ℓ)) x n := by
      rw [hcomb_eq, normalDeriv_sum Finset.univ _ hdiff]
      refine Finset.sum_congr rfl fun ℓ _ ↦ normalDeriv_const_mul (β ℓ)
        ((contDiff_planeWave κ xK (d ℓ)).differentiable one_ne_zero x)
    rw [planeWaveComb_def, hnd]
    simp only [star_sum, star_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    ring
  · intro seg hseg
    have hint := intervalIntegrable_singleElemDGForm_integrand hΓ κ δ hu
      (contDiff_planeWave κ xK (d ℓ)) seg hseg
    have hcm := hint.const_mul (star (β ℓ))
    have heq : (fun t ↦ star (β ℓ) *
          ((((1 - δ : ℝ) : ℂ) * u (seg.curve t) *
              star (normalDeriv (planeWave κ xK (d ℓ)) (seg.curve t)
                (curveOutwardNormal seg.curve t)) +
              Complex.I * (κ : ℂ)⁻¹ * (δ : ℂ) *
                normalDeriv u (seg.curve t) (curveOutwardNormal seg.curve t) *
                star (normalDeriv (planeWave κ xK (d ℓ)) (seg.curve t)
                  (curveOutwardNormal seg.curve t)) -
              (δ : ℂ) * normalDeriv u (seg.curve t) (curveOutwardNormal seg.curve t) *
                star (planeWave κ xK (d ℓ) (seg.curve t)) +
              Complex.I * (κ : ℂ) * ((1 - δ : ℝ) : ℂ) * u (seg.curve t) *
                star (planeWave κ xK (d ℓ) (seg.curve t))) *
            (curveSpeed seg.curve t : ℂ))) =
        fun t ↦ (star (β ℓ) *
          (((1 - δ : ℝ) : ℂ) * u (seg.curve t) *
              star (normalDeriv (planeWave κ xK (d ℓ)) (seg.curve t)
                (curveOutwardNormal seg.curve t)) +
              Complex.I * (κ : ℂ)⁻¹ * (δ : ℂ) *
                normalDeriv u (seg.curve t) (curveOutwardNormal seg.curve t) *
                star (normalDeriv (planeWave κ xK (d ℓ)) (seg.curve t)
                  (curveOutwardNormal seg.curve t)) -
              (δ : ℂ) * normalDeriv u (seg.curve t) (curveOutwardNormal seg.curve t) *
                star (planeWave κ xK (d ℓ) (seg.curve t)) +
              Complex.I * (κ : ℂ) * ((1 - δ : ℝ) : ℂ) * u (seg.curve t) *
                star (planeWave κ xK (d ℓ) (seg.curve t)))) *
          (curveSpeed seg.curve t : ℂ) := by
      ext t
      ring
    rwa [heq] at hcm

/-- Variational action of `singleElemDGForm` at $\delta = 1/2$ on a trial plane-wave combination
and a single plane-wave test function $\varphi_\ell$:
$-2 i \kappa \, \mathcal{A}_K(u_p, \varphi_\ell) = (\mathtt{SyS}^T \alpha)_\ell$. -/
theorem neg_two_I_mul_kappa_mul_singleElemDGForm_planeWaveComb_right {p : ℕ}
    {Γ : List BoundaryArc} (hΓ : IsRegularC1Boundary Γ) {κ : ℝ} (hκ : κ ≠ 0)
    (xK : EuclideanSpace ℝ (Fin 2)) (d : Fin p → EuclideanSpace ℝ (Fin 2))
    (α : Fin p → ℂ) (ℓ : Fin p) :
    -2 * Complex.I * (κ : ℂ) *
        singleElemDGForm Γ κ (1 / 2) (planeWaveComb κ xK d α) (planeWave κ xK (d ℓ)) =
      ((systemMatrix Γ κ xK d)ᵀ *ᵥ α) ℓ := by
  rw [singleElemDGForm_planeWaveComb_left hΓ κ (1 / 2) xK d α (contDiff_planeWave κ xK (d ℓ)),
    Finset.mul_sum]
  have hterm : ∀ m : Fin p,
      (-2 * Complex.I * (κ : ℂ)) *
          (α m * singleElemDGForm Γ κ (1 / 2) (planeWave κ xK (d m)) (planeWave κ xK (d ℓ))) =
        α m * (-2 * Complex.I * (κ : ℂ) *
          singleElemDGForm Γ κ (1 / 2) (planeWave κ xK (d m)) (planeWave κ xK (d ℓ))) :=
    fun m ↦ by ring
  simp_rw [hterm, neg_two_I_mul_kappa_mul_singleElemDGForm_planeWave hΓ hκ xK d _ ℓ]
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Matrix.transpose_apply, mul_comm]

/-- Full sesquilinear assembly of `singleElemDGForm` at $\delta = 1/2$:
$-2 i \kappa \, \mathcal{A}_K(u_p, v_p) = \overline{\beta} \cdot (\mathtt{SyS}^T \alpha)$. -/
theorem neg_two_I_mul_kappa_mul_singleElemDGForm_planeWaveComb {p : ℕ} {Γ : List BoundaryArc}
    (hΓ : IsRegularC1Boundary Γ) {κ : ℝ} (hκ : κ ≠ 0) (xK : EuclideanSpace ℝ (Fin 2))
    (d : Fin p → EuclideanSpace ℝ (Fin 2)) (α β : Fin p → ℂ) :
    -2 * Complex.I * (κ : ℂ) *
        singleElemDGForm Γ κ (1 / 2) (planeWaveComb κ xK d α) (planeWaveComb κ xK d β) =
      star β ⬝ᵥ ((systemMatrix Γ κ xK d)ᵀ *ᵥ α) := by
  rw [singleElemDGForm_planeWaveComb_right hΓ κ (1 / 2) xK d (contDiff_planeWaveComb κ xK d α) β,
    Finset.mul_sum]
  have hterm : ∀ ℓ : Fin p,
      (-2 * Complex.I * (κ : ℂ)) *
          (star (β ℓ) *
            singleElemDGForm Γ κ (1 / 2) (planeWaveComb κ xK d α) (planeWave κ xK (d ℓ))) =
        star (β ℓ) * (-2 * Complex.I * (κ : ℂ) *
          singleElemDGForm Γ κ (1 / 2) (planeWaveComb κ xK d α) (planeWave κ xK (d ℓ))) :=
    fun ℓ ↦ by ring
  simp_rw [hterm, neg_two_I_mul_kappa_mul_singleElemDGForm_planeWaveComb_right hΓ hκ xK d α]
  rfl

/-- Conjugate $\mathbb{C}$-linearity of `singleElemDGRHS` over finite plane-wave combinations when
the boundary integrand is interval integrable for every basis function. -/
theorem singleElemDGRHS_planeWaveComb {p : ℕ} {Γ : List BoundaryArc} (hΓ : IsRegularC1Boundary Γ)
    (κ δ : ℝ) {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ}
    (hg : ∀ seg ∈ Γ, ContinuousOn (fun t ↦ g (seg.curve t) (curveOutwardNormal seg.curve t))
      (Set.Icc seg.a seg.b))
    (xK : EuclideanSpace ℝ (Fin 2)) (d : Fin p → EuclideanSpace ℝ (Fin 2)) (β : Fin p → ℂ) :
    singleElemDGRHS Γ κ δ g (planeWaveComb κ xK d β) =
      ∑ ℓ : Fin p, star (β ℓ) * singleElemDGRHS Γ κ δ g (planeWave κ xK (d ℓ)) := by
  have hsum : ∀ ℓ : Fin p,
      star (β ℓ) * singleElemDGRHS Γ κ δ g (planeWave κ xK (d ℓ)) =
        boundaryLineIntegral Γ (fun x n ↦ star (β ℓ) *
          (Complex.I * (κ : ℂ)⁻¹ * (δ : ℂ) * g x n *
              star (normalDeriv (planeWave κ xK (d ℓ)) x n) +
            ((1 - δ : ℝ) : ℂ) * g x n * star (planeWave κ xK (d ℓ) x))) := by
    intro ℓ
    rw [singleElemDGRHS_def, boundaryLineIntegral_const_mul]
  simp_rw [hsum]
  rw [boundaryLineIntegral_sum Finset.univ Γ _ fun ℓ _ ↦ ?_]
  · rw [singleElemDGRHS_def]
    congr 1
    ext x n
    have hdiff : ∀ ℓ ∈ (Finset.univ : Finset (Fin p)),
        DifferentiableAt ℝ (fun y ↦ β ℓ * planeWave κ xK (d ℓ) y) x := fun ℓ _ ↦
      ((contDiff_planeWave κ xK (d ℓ)).differentiable one_ne_zero x).const_mul (β ℓ)
    have hcomb_eq : planeWaveComb κ xK d β =
        fun y ↦ ∑ ℓ : Fin p, β ℓ * planeWave κ xK (d ℓ) y := by
      ext y
      exact planeWaveComb_def κ xK d β y
    have hnd : normalDeriv (planeWaveComb κ xK d β) x n =
        ∑ ℓ : Fin p, β ℓ * normalDeriv (planeWave κ xK (d ℓ)) x n := by
      rw [hcomb_eq, normalDeriv_sum Finset.univ _ hdiff]
      refine Finset.sum_congr rfl fun ℓ _ ↦ normalDeriv_const_mul (β ℓ)
        ((contDiff_planeWave κ xK (d ℓ)).differentiable one_ne_zero x)
    rw [planeWaveComb_def, hnd]
    simp only [star_sum, star_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    ring
  · intro seg hseg
    have hint := intervalIntegrable_boundaryIntegrand (hΓ seg hseg)
      (fun x n ↦ Complex.I * (κ : ℂ)⁻¹ * (δ : ℂ) * g x n *
          star (normalDeriv (planeWave κ xK (d ℓ)) x n) +
        ((1 - δ : ℝ) : ℂ) * g x n * star (planeWave κ xK (d ℓ) x)) ?_
    · have hcm := hint.const_mul (star (β ℓ))
      have heq : (fun t ↦ star (β ℓ) *
            ((Complex.I * (κ : ℂ)⁻¹ * (δ : ℂ) * g (seg.curve t) (curveOutwardNormal seg.curve t) *
                star (normalDeriv (planeWave κ xK (d ℓ)) (seg.curve t)
                  (curveOutwardNormal seg.curve t)) +
              ((1 - δ : ℝ) : ℂ) * g (seg.curve t) (curveOutwardNormal seg.curve t) *
                star (planeWave κ xK (d ℓ) (seg.curve t))) *
              (curveSpeed seg.curve t : ℂ))) =
          fun t ↦ (star (β ℓ) *
            (Complex.I * (κ : ℂ)⁻¹ * (δ : ℂ) * g (seg.curve t) (curveOutwardNormal seg.curve t) *
                star (normalDeriv (planeWave κ xK (d ℓ)) (seg.curve t)
                  (curveOutwardNormal seg.curve t)) +
              ((1 - δ : ℝ) : ℂ) * g (seg.curve t) (curveOutwardNormal seg.curve t) *
                star (planeWave κ xK (d ℓ) (seg.curve t)))) *
            (curveSpeed seg.curve t : ℂ) := by
        ext t
        ring
      rwa [heq] at hcm
    · have hφ := (contDiff_planeWave κ xK (d ℓ) (k := 1)).continuous.comp_continuousOn
        (hΓ seg hseg).1
      have hφn := continuousOn_normalDeriv_of_contDiff (hΓ seg hseg)
        (contDiff_planeWave κ xK (d ℓ))
      exact ((continuousOn_const.mul (hg seg hseg)).mul hφn.star).add
        ((continuousOn_const.mul (hg seg hseg)).mul hφ.star)

/-- Exact equivalence between the single-element DG variational problem tested against all basis
plane waves $\varphi_\ell$ and the matrix equation $\mathtt{SyS}^T \alpha = \mathbf{f}$
(`\label{eq_A}` ↔ `\label{eq:systemlinear}`). -/
theorem singleElemDGForm_planeWaveComb_eq_singleElemDGRHS_iff {p : ℕ} {Γ : List BoundaryArc}
    (hΓ : IsRegularC1Boundary Γ) {κ : ℝ} (hκ : κ ≠ 0)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ)
    (xK : EuclideanSpace ℝ (Fin 2)) (d : Fin p → EuclideanSpace ℝ (Fin 2)) (α : Fin p → ℂ) :
    (∀ ℓ : Fin p,
        singleElemDGForm Γ κ (1 / 2) (planeWaveComb κ xK d α) (planeWave κ xK (d ℓ)) =
          singleElemDGRHS Γ κ (1 / 2) g (planeWave κ xK (d ℓ))) ↔
      (systemMatrix Γ κ xK d)ᵀ *ᵥ α = singleElemRHSVec Γ κ (1 / 2) g xK d := by
  have hscale : -2 * Complex.I * (κ : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) ?_
    exact Complex.ofReal_ne_zero.mpr hκ
  constructor
  · intro h
    ext ℓ
    rw [← neg_two_I_mul_kappa_mul_singleElemDGForm_planeWaveComb_right hΓ hκ xK d α ℓ,
      singleElemRHSVec_apply, h ℓ]
  · intro h ℓ
    have hℓ := congr_fun h ℓ
    rw [← neg_two_I_mul_kappa_mul_singleElemDGForm_planeWaveComb_right hΓ hκ xK d α ℓ,
      singleElemRHSVec_apply] at hℓ
    exact mul_left_cancel₀ hscale hℓ

/-- The transpose of `systemMatrix` is Hermitian and shares the same spectral condition number. -/
theorem isHermitian_systemMatrix_transpose {p : ℕ} (Γ : List BoundaryArc) (κ : ℝ)
    (xK : EuclideanSpace ℝ (Fin 2)) (d : Fin p → EuclideanSpace ℝ (Fin 2)) :
    (systemMatrix Γ κ xK d)ᵀ.IsHermitian := by
  ext m ℓ
  simp [Matrix.conjTranspose_apply, (isHermitian_systemMatrix Γ κ xK d).apply]

private def conjEuclideanVec {n 𝕜 : Type*} [RCLike 𝕜]
    (v : EuclideanSpace 𝕜 n) : EuclideanSpace 𝕜 n :=
  WithLp.toLp 2 fun i ↦ star (v.ofLp i)

private lemma norm_conjEuclideanVec {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    (v : EuclideanSpace 𝕜 n) : ‖conjEuclideanVec v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ‖star (v.ofLp i)‖ ^ 2 = ‖v.ofLp i‖ ^ 2
  rw [norm_star]

private lemma transpose_toEuclideanLin_apply {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) (v : EuclideanSpace 𝕜 n) :
    (Aᵀ).toEuclideanLin v = conjEuclideanVec (Aᴴ.toEuclideanLin (conjEuclideanVec v)) := by
  apply WithLp.ofLp_injective 2
  ext i
  change (Aᵀ *ᵥ v.ofLp) i = star ((Aᴴ *ᵥ (fun j ↦ star (v.ofLp j))) i)
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.conjTranspose_apply,
    star_sum, star_mul, star_star]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Transposition preserves the Euclidean $\ell_2$ operator norm of matrices over `RCLike 𝕜`. -/
theorem l2_opNorm_transpose {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) : ‖Aᵀ‖ = ‖A‖ := by
  have hle : ∀ B : Matrix n n 𝕜, ‖Bᵀ‖ ≤ ‖B‖ := by
    intro B
    change ‖(Bᵀ).toEuclideanLin.toContinuousLinearMap‖ ≤ ‖B‖
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun v ↦ ?_
    change ‖(Bᵀ).toEuclideanLin v‖ ≤ ‖B‖ * ‖v‖
    rw [transpose_toEuclideanLin_apply, norm_conjEuclideanVec]
    have hmul := Bᴴ.l2_opNorm_mulVec (conjEuclideanVec v)
    rw [Matrix.l2_opNorm_conjTranspose, norm_conjEuclideanVec] at hmul
    exact hmul
  exact le_antisymm (hle A) (by simpa [Matrix.transpose_transpose] using hle Aᵀ)

/-- Transposition preserves `Matrix.l2CondNumber` over `RCLike 𝕜`. -/
theorem l2CondNumber_transpose {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) : (Aᵀ).l2CondNumber = A.l2CondNumber := by
  rw [Matrix.l2CondNumber_def, Matrix.l2CondNumber_def, ← Matrix.transpose_nonsing_inv,
    l2_opNorm_transpose, l2_opNorm_transpose]

/-- Exact Trefftz flux consistency identity: subtracting $\ell_K(\nabla u \cdot \mathbf{n} +
i \kappa u, v)$ from $\mathcal{A}_K(u, v)$ cancels all $\delta$-dependent penalty terms and
leaves the Green boundary flux $\int_{\partial K} (u \, \overline{\nabla v \cdot \mathbf{n}} -
(\nabla u \cdot \mathbf{n}) \, \overline{v}) \, ds$. -/
theorem singleElemDGForm_sub_singleElemDGRHS_robinBoundaryData {Γ : List BoundaryArc}
    (hΓ : IsRegularC1Boundary Γ) {κ : ℝ} (hκ : κ ≠ 0) (δ : ℝ)
    {u v : EuclideanSpace ℝ (Fin 2) → ℂ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    singleElemDGForm Γ κ δ u v - singleElemDGRHS Γ κ δ (robinBoundaryData κ u) v =
      boundaryLineIntegral Γ fun x n ↦
        u x * star (normalDeriv v x n) - normalDeriv u x n * star (v x) := by
  have hint_A := intervalIntegrable_singleElemDGForm_integrand hΓ κ δ hu hv
  have hint_L : ∀ seg ∈ Γ, IntervalIntegrable
      (fun t ↦ (Complex.I * (κ : ℂ)⁻¹ * (δ : ℂ) *
            robinBoundaryData κ u (seg.curve t) (curveOutwardNormal seg.curve t) *
            star (normalDeriv v (seg.curve t) (curveOutwardNormal seg.curve t)) +
          ((1 - δ : ℝ) : ℂ) *
            robinBoundaryData κ u (seg.curve t) (curveOutwardNormal seg.curve t) *
            star (v (seg.curve t))) *
        (curveSpeed seg.curve t : ℂ)) volume seg.a seg.b := by
    intro seg hseg
    refine intervalIntegrable_boundaryIntegrand (hΓ seg hseg)
      (fun x n ↦ Complex.I * (κ : ℂ)⁻¹ * (δ : ℂ) * robinBoundaryData κ u x n *
          star (normalDeriv v x n) +
        ((1 - δ : ℝ) : ℂ) * robinBoundaryData κ u x n * star (v x)) ?_
    have hu_c := hu.continuous.comp_continuousOn (hΓ seg hseg).1
    have hv_c := hv.continuous.comp_continuousOn (hΓ seg hseg).1
    have hun_c := continuousOn_normalDeriv_of_contDiff (hΓ seg hseg) hu
    have hvn_c := continuousOn_normalDeriv_of_contDiff (hΓ seg hseg) hv
    have hg_c : ContinuousOn
        (fun t ↦ robinBoundaryData κ u (seg.curve t) (curveOutwardNormal seg.curve t))
        (Set.Icc seg.a seg.b) := by
      have heq : (fun t ↦ robinBoundaryData κ u (seg.curve t) (curveOutwardNormal seg.curve t)) =
          fun t ↦ normalDeriv u (seg.curve t) (curveOutwardNormal seg.curve t) +
            Complex.I * (κ : ℂ) * u (seg.curve t) :=
        funext fun t ↦ robinBoundaryData_def _ _ _ _
      rw [heq]
      exact hun_c.add (continuousOn_const.mul hu_c)
    exact ((continuousOn_const.mul hg_c).mul hvn_c.star).add
      ((continuousOn_const.mul hg_c).mul hv_c.star)
  rw [singleElemDGForm_def, singleElemDGRHS_def, boundaryLineIntegral_sub Γ _ _ hint_A hint_L]
  congr 1
  ext x n
  rw [robinBoundaryData_def]
  have hκC : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  push_cast
  field_simp [hκC]
  ring_nf
  rw [Complex.I_sq]
  ring

end Papers.arxiv_2509_14500
