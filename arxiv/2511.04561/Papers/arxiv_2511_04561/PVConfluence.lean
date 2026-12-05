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

public import PaperLib.AlgebraicGeometry.ProjectiveBundle.RuledLattice
public import Papers.arxiv_2511_04561.ConnectionSplitting
public import Papers.arxiv_2511_04561.HorizontalSections

import all Papers.arxiv_2511_04561.HorizontalSections
import all Papers.arxiv_2511_04561.PVNormalForm
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.LinearCombination

/-!
# Riccati Foliations, PV Normal Form, Okamoto Divisor, and Confluence (`Sections 2.1–2.3`)

Formalization of Sections 2.1–2.3 (`\label{riccati}`, `\label{secnormform}`, `\label{Confl}`),
Proposition 2.1 (both on rational sections and on local holomorphic Riccati solutions under
arbitrary `HolomorphicGaugeEquiv`), and Theorem 2.2 (`\label{confl}`) of Mattia Morbello's paper
`arXiv:2511.04561` under standard Lean axioms. Corollary 2.3 (`\label{okmodsp}`) on the genuine
8-point blow-up `Bl₈(𝔽₂) \ Ok^V` is formalized in `OkamotoSurface.lean`.
-/

public section

open Complex Filter Function Matrix OnePoint Polynomial Set Topology
open scoped ContDiff Manifold MatrixGroups

namespace Papers.arxiv_2511_04561

/-! ### 2. Riccati Foliation and Elementary Transformations (`Section 2.1`, `Proposition 2.1`) -/

section RiccatiFoliation

/-- Riccati differential expression `ω₁₂ y² + (ω₁₁ - ω₂₂) y - ω₂₁` (`Section 2.1`). -/
noncomputable def riccatiForm (Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) (y : RatFunc ℂ) :
    RatFunc ℂ :=
  Ω 0 1 * y ^ 2 + (Ω 0 0 - Ω 1 1) * y - Ω 1 0

theorem riccatiForm_def (Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) (y : RatFunc ℂ) :
    riccatiForm Ω y = Ω 0 1 * y ^ 2 + (Ω 0 0 - Ω 1 1) * y - Ω 1 0 := by rfl

/-- **Section 2.1 (Derivation of the Riccati equation from horizontal sections).**
If `(y₁, y₂)` is horizontal for `d + Ω` with `y₁ ≠ 0`, then `y = y₂ / y₁` satisfies
`dy = riccatiForm Ω y`. (Corrects the `main.tex` line 575 matrix typo.) -/
theorem riccati_of_horizontal (Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ))
    {y₁ y₂ : RatFunc ℂ} (hy₁ : y₁ ≠ 0)
    (h1 : ratFuncDeriv y₁ + Ω 0 0 * y₁ + Ω 0 1 * y₂ = 0)
    (h2 : ratFuncDeriv y₂ + Ω 1 0 * y₁ + Ω 1 1 * y₂ = 0) :
    ratFuncDeriv (y₂ / y₁) = riccatiForm Ω (y₂ / y₁) := by
  rw [ratFuncDeriv_div, show ratFuncDeriv y₁ = -(Ω 0 0 * y₁ + Ω 0 1 * y₂) by linear_combination h1,
    show ratFuncDeriv y₂ = -(Ω 1 0 * y₁ + Ω 1 1 * y₂) by linear_combination h2, riccatiForm_def]
  field_simp; ring

/-- Fractional linear map `y ↦ (G₁₀ + G₁₁ y) / (G₀₀ + G₀₁ y)` on `ℙ¹`-fibers. -/
noncomputable def fracLinear (G : GL (Fin 2) (RatFunc ℂ)) (y : RatFunc ℂ) : RatFunc ℂ :=
  ((G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 1 0 +
    (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 1 1 * y) /
  ((G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 0 +
    (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 1 * y)

theorem fracLinear_inv_cancel (G : GL (Fin 2) (RatFunc ℂ)) {y : RatFunc ℂ}
    (hden : (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 0 +
      (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 1 * y ≠ 0) :
    fracLinear G⁻¹ (fracLinear G y) = y := by
  have hgg : (((G⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ))) *
      (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) = 1 :=
    congrArg (fun x : GL (Fin 2) (RatFunc ℂ) ↦
      (x : Matrix (Fin 2) (Fin 2) (RatFunc ℂ))) (inv_mul_cancel G)
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) ↦ M 0 0) hgg
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) ↦ M 0 1) hgg
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) ↦ M 1 0) hgg
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) ↦ M 1 1) hgg
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, Matrix.one_apply_ne,
    ne_eq, Fin.reduceEq, not_false_eq_true] at h00 h01 h10 h11
  simp only [fracLinear]
  have hden' : (((G⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 0 +
      ((G⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 1 *
        (((G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 1 0 +
          (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 1 1 * y) /
        ((G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 0 +
          (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 1 * y))) =
      1 / ((G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 0 +
        (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 1 * y) := by
    rw [eq_div_iff hden, add_mul, mul_assoc, div_mul_cancel₀ _ hden]
    linear_combination h00 + y * h01
  rw [hden', div_eq_iff (one_div_ne_zero hden)]
  calc
    ((G⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 1 0 +
        ((G⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 1 1 *
          (((G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 1 0 +
            (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 1 1 * y) /
          ((G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 0 +
            (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 1 * y))
      = ((((G⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 1 0 +
          ((G⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 1 1 *
            (((G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 1 0 +
              (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 1 1 * y) /
            ((G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 0 +
              (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 1 * y))) *
        ((G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 0 +
          (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 1 * y)) *
        (1 / ((G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 0 +
          (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 1 * y)) := by
          rw [mul_assoc, mul_one_div_cancel hden, mul_one]
    _ = y * (1 / ((G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 0 +
          (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 1 * y)) := by
          congr 1
          rw [add_mul, mul_assoc, div_mul_cancel₀ _ hden]
          linear_combination h10 + y * h11

/-- **Proposition 2.1 (Gauge equivalence induces equivalence of Riccati foliations).** -/
theorem riccati_gaugeTransform_equiv (G : GL (Fin 2) (RatFunc ℂ))
    (Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) {y' : RatFunc ℂ}
    (hden : (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 0 +
      (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 1 * y' ≠ 0)
    (hsol : ratFuncDeriv y' = riccatiForm (gaugeTransform G Ω) y') :
    ratFuncDeriv (fracLinear G y') = riccatiForm Ω (fracLinear G y') := by
  set Ω' := gaugeTransform G Ω
  set u := (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 0 +
    (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 1 * y'
  set v := (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 1 0 +
    (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 1 1 * y'
  set lam := Ω' 0 0 + Ω' 0 1 * y'
  have hGΩ : (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) * Ω' =
      Ω * (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) + ratFuncMatrixDeriv G := by
    have hgg : (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) *
        (((G⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ))) = 1 :=
      congrArg (fun x : GL (Fin 2) (RatFunc ℂ) ↦
        (x : Matrix (Fin 2) (Fin 2) (RatFunc ℂ))) (mul_inv_cancel G)
    dsimp only [Ω']
    rw [gaugeTransform_def, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hgg,
      Matrix.one_mul, ← Matrix.mul_assoc, hgg, Matrix.one_mul]
  have hGΩ_e : ∀ i j, ((G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) * Ω') i j =
      (Ω * (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) + ratFuncMatrixDeriv G) i j :=
    fun i j ↦ congrArg (fun M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) ↦ M i j) hGΩ
  have hy' : ratFuncDeriv y' + Ω' 1 0 + Ω' 1 1 * y' = lam * y' := by
    rw [hsol, riccatiForm_def]; dsimp only [lam]; ring
  have hdu : ratFuncDeriv u + Ω 0 0 * u + Ω 0 1 * v = lam * u := by
    have h00 := hGΩ_e 0 0; have h01 := hGΩ_e 0 1
    simp only [Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_two,
      ratFuncMatrixDeriv_apply] at h00 h01
    dsimp only [u, v, lam]; rw [ratFuncDeriv_add, ratFuncDeriv_mul]
    linear_combination (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 1 * hy' - h00 - y' * h01
  have hdv : ratFuncDeriv v + Ω 1 0 * u + Ω 1 1 * v = lam * v := by
    have h10 := hGΩ_e 1 0; have h11 := hGΩ_e 1 1
    simp only [Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_two,
      ratFuncMatrixDeriv_apply] at h10 h11
    dsimp only [u, v, lam]; rw [ratFuncDeriv_add, ratFuncDeriv_mul]
    linear_combination (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 1 1 * hy' - h10 - y' * h11
  change ratFuncDeriv (v / u) = riccatiForm Ω (v / u)
  rw [ratFuncDeriv_div, riccatiForm_def,
    show ratFuncDeriv u = lam * u - Ω 0 0 * u - Ω 0 1 * v by linear_combination hdu,
    show ratFuncDeriv v = lam * v - Ω 1 0 * u - Ω 1 1 * v by linear_combination hdv]
  field_simp [hden]; ring

/-- **Proposition 2.1 (Holomorphic case on `E = O ⊕ O(2)`).** Any `G` satisfying `IsAutO0O2 G`
acts on the Riccati foliation by a globally regular affine-linear fiber biholomorphism. -/
theorem riccati_holomorphicGaugeEquivO0O2 {G : GL (Fin 2) (RatFunc ℂ)}
    (hG : IsAutO0O2 G) (Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) (y' : RatFunc ℂ) :
    ratFuncDeriv y' = riccatiForm (gaugeTransform G Ω) y' ↔
      ratFuncDeriv (fracLinear G y') = riccatiForm Ω (fracLinear G y') := by
  obtain ⟨a, d, c, -, hGmat⟩ := (isAutO0O2_def G).mp hG
  have hden : (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 0 +
      (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 1 * y' ≠ 0 := by
    rw [hGmat]; simp [ratFunc_C_ne_zero a.ne_zero]
  have hGinv_den : (((G⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 0 +
      ((G⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 1 *
        fracLinear G y') ≠ 0 := by
    have hgg : (((G⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ))) *
        (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) = 1 :=
      congrArg (fun x : GL (Fin 2) (RatFunc ℂ) ↦
        (x : Matrix (Fin 2) (Fin 2) (RatFunc ℂ))) (inv_mul_cancel G)
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) ↦ M 0 1) hgg
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) ↦ M 0 0) hgg
    rw [hGmat] at h01 h00
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq,
      Matrix.one_apply_ne, ne_eq, Fin.reduceEq, not_false_eq_true] at h01 h00
    rw [mul_zero, zero_add] at h01
    have h01z : ((G⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 1 = 0 :=
      (mul_eq_zero.mp h01).resolve_right (ratFunc_C_ne_zero d.ne_zero)
    rw [h01z, zero_mul, add_zero] at h00 ⊢
    exact left_ne_zero_of_mul_eq_one h00
  refine ⟨riccati_gaugeTransform_equiv G Ω hden, fun h ↦ ?_⟩
  have hinv := riccati_gaugeTransform_equiv G⁻¹ (gaugeTransform G Ω) hGinv_den
  rw [← gaugeTransform_mul, mul_inv_cancel, gaugeTransform_one] at hinv
  have hback := hinv h; rwa [fracLinear_inv_cancel G hden] at hback

/-- Exact equivalence between `MeromorphicGaugeEquivConn` on `Rank2MeromorphicConnection` and
`MeromorphicGaugeEquiv` on `Rank2ConnP1`. -/
theorem meromorphicGaugeEquivConn_iff (C C' : Rank2MeromorphicConnection) :
    MeromorphicGaugeEquivConn C C' ↔
      MeromorphicGaugeEquiv (meromorphicToRank2ConnP1 C) (meromorphicToRank2ConnP1 C') := by
  rw [meromorphicGaugeEquivConn_def]
  constructor
  · rintro ⟨Ψ₀, _, _, h0, _⟩
    exact ⟨Ψ₀⁻¹, by
      change gaugeTransform Ψ₀⁻¹ C.omega0 = C'.omega0
      rw [h0, ← gaugeTransform_mul, mul_inv_cancel, gaugeTransform_one]⟩
  · rintro ⟨G, hG⟩; change gaugeTransform G C.omega0 = C'.omega0 at hG
    have h0 : C.omega0 = gaugeTransform G⁻¹ C'.omega0 := by
      rw [← hG, ← gaugeTransform_mul, mul_inv_cancel, gaugeTransform_one]
    refine ⟨G⁻¹, C'.bundle.cocycle * G⁻¹ * C.bundle.cocycle⁻¹, by group, h0, ?_⟩
    have h1 : C.omegaInf = gaugeTransform C.bundle.cocycle⁻¹ C.omega0 := by
      rw [C.compat, ← gaugeTransform_mul, mul_inv_cancel, gaugeTransform_one]
    rw [h1, h0, C'.compat, ← gaugeTransform_mul, ← gaugeTransform_mul, mul_assoc]

/-- Transport of `MeromorphicGaugeEquiv` across `rank2ConnP1ToMeromorphic`. -/
theorem meromorphicGaugeEquiv_iff_conn (c₁ c₂ : Rank2ConnP1) :
    MeromorphicGaugeEquiv c₁ c₂ ↔
      MeromorphicGaugeEquivConn (rank2ConnP1ToMeromorphic c₁) (rank2ConnP1ToMeromorphic c₂) := by
  rw [meromorphicGaugeEquivConn_iff, meromorphicToRank2ConnP1_rank2ConnP1ToMeromorphic,
    meromorphicToRank2ConnP1_rank2ConnP1ToMeromorphic]

/-- Pointwise Riccati differential RHS `A₀₁(z) y² + (A₀₀(z) - A₁₁(z)) y - A₁₀(z)` on `ℂ`,
matching `Y' = -A Y` for `y = Y₁ / Y₀` (`Section 2.1`, `main.tex` line 575). -/
def riccatiEval (A : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (z y : ℂ) : ℂ :=
  A z 0 1 * y ^ 2 + (A z 0 0 - A z 1 1) * y - A z 1 0

/-- Local holomorphic solution `y'(z) = riccatiEval A z (y z)` of the Riccati foliation on an open
set `U ⊆ ℂ` (`Section 2.1`). -/
def IsLocalRiccatiSol (A : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (U : Set ℂ) (y : ℂ → ℂ) : Prop :=
  ∀ z ∈ U, HasDerivAt y (riccatiEval A z (y z)) z

/-- Projectivization of a local holomorphic horizontal section `Y` (`Y₀ ≠ 0` on `U`) gives a local
holomorphic Riccati solution `y = Y₁ / Y₀`. -/
theorem isLocalRiccatiSol_of_horizontal {A : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {U : Set ℂ}
    {Y : ℂ → Fin 2 → ℂ} (hY : IsHorizontalSectionOn A U Y) (hY0 : ∀ z ∈ U, Y z 0 ≠ 0) :
    IsLocalRiccatiSol A U (fun z ↦ Y z 1 / Y z 0) := fun z hz ↦ by
  have hd0 := hY z hz 0; have hd1 := hY z hz 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hd0 hd1
  refine (hd1.div hd0 (hY0 z hz)).congr_deriv ?_
  rw [riccatiEval]; field_simp [hY0 z hz]; ring

/-- **Local existence of Riccati solutions (non-vacuity on arbitrary holomorphic connections):**
around every non-polar point `x₀ ∈ U` and every initial fiber value `y₀ : ℂ`, there is an open
ball `Metric.ball x₀ r ⊆ U` (`0 < r`) carrying a local holomorphic Riccati solution `y` with
`y x₀ = y₀`. -/
theorem exists_localRiccatiSol_on_ball {U : Set ℂ} (hU : IsOpen U) {x₀ : ℂ} (hx₀ : x₀ ∈ U)
    {A : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hA : ∀ z ∈ U, ∀ i j, DifferentiableAt ℂ (fun w ↦ A w i j) z) (y₀ : ℂ) :
    ∃ (r : ℝ) (y : ℂ → ℂ), 0 < r ∧ Metric.ball x₀ r ⊆ U ∧
      IsLocalRiccatiSol A (Metric.ball x₀ r) y ∧ y x₀ = y₀ := by
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  obtain ⟨Y, hY, hY0⟩ := exists_fundamentalMatrixOn_starConvex Metric.isOpen_ball
    (Metric.mem_ball_self hr₁) ((convex_ball x₀ r₁).starConvex (Metric.mem_ball_self hr₁))
    (fun z hz ↦ hA z (hball₁ hz))
  let v : Fin 2 → ℂ := ![1, y₀]
  let Yvec : ℂ → Fin 2 → ℂ := fun z ↦ Y z *ᵥ v
  have hYvec : IsHorizontalSectionOn A (Metric.ball x₀ r₁) Yvec := fun z hz i ↦ by
    have hfun : (fun w ↦ Yvec w i) = fun w ↦ Y w i 0 * v 0 + Y w i 1 * v 1 :=
      funext fun w ↦ by
        simp only [Yvec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hfun]
    refine (((hY.1 z hz i 0).mul_const _).add ((hY.1 z hz i 1).mul_const _)).congr_deriv ?_
    simp only [Yvec, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hYvec0 : Yvec x₀ 0 = 1 := by simp [Yvec, hY0, v]
  have hYvec1 : Yvec x₀ 1 = y₀ := by simp [Yvec, hY0, v]
  have hcont : ContinuousAt (fun w ↦ Yvec w 0) x₀ :=
    (hYvec x₀ (Metric.mem_ball_self hr₁) 0).continuousAt
  obtain ⟨r₂, hr₂, hne0⟩ := Metric.eventually_nhds_iff.mp
    (hcont.eventually_ne (by rw [hYvec0]; exact one_ne_zero))
  refine ⟨min r₁ r₂, fun z ↦ Yvec z 1 / Yvec z 0, lt_min hr₁ hr₂,
    (Metric.ball_subset_ball (min_le_left r₁ r₂)).trans hball₁,
    isLocalRiccatiSol_of_horizontal
      (fun z hz ↦ hYvec z (Metric.ball_subset_ball (min_le_left r₁ r₂) hz))
      (fun z hz ↦ hne0 (lt_of_lt_of_le hz (min_le_right r₁ r₂))), ?_⟩
  change Yvec x₀ 1 / Yvec x₀ 0 = y₀
  rw [hYvec0, hYvec1, div_one]

/-- Non-vacuity of local holomorphic Riccati solutions on every generic Painlevé V connection
`pvConnO0O2Meromorphic κ t q pHat` around every non-polar point `x₀ ∉ {0, 1, q}`. -/
theorem exists_localRiccatiSol_pvConnO0O2 (κ : SpectralData) (t : ℂˣ)
    (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat x₀ y₀ : ℂ)
    (hx₀ : (x₀ : OnePoint ℂ) ∉ (pvConnO0O2Meromorphic κ t q pHat).divisor.support) :
    ∃ (r : ℝ) (y : ℂ → ℂ), 0 < r ∧
      (∀ z ∈ Metric.ball x₀ r,
        (z : OnePoint ℂ) ∉ (pvConnO0O2Meromorphic κ t q pHat).divisor.support) ∧
      IsLocalRiccatiSol (evalConnMatrix (pvConnO0O2Meromorphic κ t q pHat).omega0)
        (Metric.ball x₀ r) y ∧ y x₀ = y₀ := by
  let C := pvConnO0O2Meromorphic κ t q pHat
  let U : Set ℂ := {z : ℂ | (z : OnePoint ℂ) ∉ C.divisor.support}
  have hfin : ({z : ℂ | (z : OnePoint ℂ) ∈ C.divisor.support}).Finite :=
    (C.divisor.support.finite_toSet.preimage
      (fun _ _ _ _ h ↦ OnePoint.coe_eq_coe.mp h))
  have hU : IsOpen U := hfin.isClosed.isOpen_compl
  obtain ⟨r, y, hr, hsub, hsol, hy0⟩ := exists_localRiccatiSol_on_ball hU hx₀
    (fun z hz i j ↦ evalConnMatrix_differentiableAt_of_notMem_support C hz i j) y₀
  exact ⟨r, y, hr, fun z hz ↦ hsub hz, hsol, hy0⟩

/-- Pointwise Möbius fiber action `y ↦ (P(z)₁₀ + P(z)₁₁ y) / (P(z)₀₀ + P(z)₀₁ y)`. -/
noncomputable def fracLinearEval (P : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (z y : ℂ) : ℂ :=
  (P z 1 0 + P z 1 1 * y) / (P z 0 0 + P z 0 1 * y)

private theorem isRegAt_of_isRegularOnU0 {r : RatFunc ℂ} (hr : IsRegularOnU0 r) (z : ℂ) :
    IsRegAt z r := by
  rw [isRegularOnU0_def] at hr; rcases hr with ⟨p, rfl⟩; exact isRegAt_poly z p

private theorem hasDerivAt_eval_of_isRegularOnU0 {r : RatFunc ℂ} (hr : IsRegularOnU0 r) (z : ℂ) :
    HasDerivAt (fun w ↦ r.eval (RingHom.id ℂ) w) ((ratFuncDeriv r).eval (RingHom.id ℂ) z) z := by
  rw [isRegularOnU0_def] at hr; rcases hr with ⟨p, rfl⟩
  have hfun : (fun w ↦ (algebraMap ℂ[X] (RatFunc ℂ) p).eval (RingHom.id ℂ) w) =
      fun w ↦ p.eval w := funext fun w ↦ by rw [RatFunc.eval_algebraMap]; simp
  have hd : ratFuncDeriv (algebraMap ℂ[X] (RatFunc ℂ) p) =
      algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.derivative p) := by
    rw [← div_one (algebraMap ℂ[X] (RatFunc ℂ) p), ← map_one (algebraMap ℂ[X] (RatFunc ℂ)),
      ratFuncDeriv_div_poly _ _ one_ne_zero]; simp
  rw [hfun, hd, RatFunc.eval_algebraMap]; simpa using p.hasDerivAt z

private theorem isRegAt_omega0_of_notMem_support (C : Rank2MeromorphicConnection)
    {z : ℂ} (hz : (z : OnePoint ℂ) ∉ C.divisor.support) (i j : Fin 2) :
    IsRegAt z (C.omega0 i j) := by
  have hb := C.pole_bound_finite z i j
  rw [Finsupp.notMem_support_iff.mp hz] at hb
  have h0 := (le_ratFuncOneForm_order_iff_poleOrder_le _ (z : OnePoint ℂ) 0).mp (by simpa using hb)
  exact (ratFuncPoleOrder_coe_eq_zero_iff _ z).mp (Nat.eq_zero_of_le_zero h0)

private theorem riccati_local_forward {C C' : Rank2MeromorphicConnection}
    (Φ : Rank2BundleIso C.bundle C'.bundle)
    (h0 : C.omega0 = gaugeTransform Φ.mat0 C'.omega0)
    {U : Set ℂ} (hU_C : ∀ z ∈ U, (z : OnePoint ℂ) ∉ C.divisor.support)
    (hU_C' : ∀ z ∈ U, (z : OnePoint ℂ) ∉ C'.divisor.support)
    {y : ℂ → ℂ} (hy : IsLocalRiccatiSol (evalConnMatrix C.omega0) U y)
    (hden : ∀ z ∈ U, evalConnMatrix Φ.mat0 z 0 0 + evalConnMatrix Φ.mat0 z 0 1 * y z ≠ 0) :
    IsLocalRiccatiSol (evalConnMatrix C'.omega0) U
      (fun z ↦ fracLinearEval (evalConnMatrix Φ.mat0) z (y z)) := by
  intro z hz
  have hP_reg : ∀ i j, IsRegAt z ((Φ.mat0 : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) :=
    fun i j ↦ isRegAt_of_isRegularOnU0 (Φ.mat0_mem i j) z
  have hA_reg : ∀ i j, IsRegAt z (C.omega0 i j) := isRegAt_omega0_of_notMem_support C (hU_C z hz)
  have hA'_reg : ∀ i j, IsRegAt z (C'.omega0 i j) :=
    isRegAt_omega0_of_notMem_support C' (hU_C' z hz)
  have hGΩ : (Φ.mat0 : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) * C.omega0 =
      C'.omega0 * (Φ.mat0 : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) + ratFuncMatrixDeriv Φ.mat0 := by
    rw [h0, gaugeTransform_def, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      gl_mul_inv Φ.mat0, Matrix.one_mul, ← Matrix.mul_assoc, gl_mul_inv Φ.mat0, Matrix.one_mul]
  have hrel : ∀ i j,
      (evalConnMatrix Φ.mat0 z * evalConnMatrix C.omega0 z) i j =
        (evalConnMatrix C'.omega0 z * evalConnMatrix Φ.mat0 z +
          evalConnMatrix (ratFuncMatrixDeriv Φ.mat0) z) i j := fun i j ↦ by
    have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) ↦
      (M i j).eval (RingHom.id ℂ) z) hGΩ
    have hL : (((Φ.mat0 : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) * C.omega0) i j).eval
        (RingHom.id ℂ) z = (evalConnMatrix Φ.mat0 z * evalConnMatrix C.omega0 z) i j := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two, evalConnMatrix_apply]
      rw [eval_add_of_isRegAt (isRegAt_mul (hP_reg i 0) (hA_reg 0 j))
            (isRegAt_mul (hP_reg i 1) (hA_reg 1 j)),
        eval_mul_of_isRegAt (hP_reg i 0) (hA_reg 0 j),
        eval_mul_of_isRegAt (hP_reg i 1) (hA_reg 1 j)]
    have hR : ((C'.omega0 * (Φ.mat0 : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) +
        ratFuncMatrixDeriv Φ.mat0) i j).eval (RingHom.id ℂ) z =
        (evalConnMatrix C'.omega0 z * evalConnMatrix Φ.mat0 z +
          evalConnMatrix (ratFuncMatrixDeriv Φ.mat0) z) i j := by
      simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, evalConnMatrix_apply,
        ratFuncMatrixDeriv_apply]
      rw [eval_add_of_isRegAt (isRegAt_add (isRegAt_mul (hA'_reg i 0) (hP_reg 0 j))
            (isRegAt_mul (hA'_reg i 1) (hP_reg 1 j))) (isRegAt_deriv (hP_reg i j)),
        eval_add_of_isRegAt (isRegAt_mul (hA'_reg i 0) (hP_reg 0 j))
          (isRegAt_mul (hA'_reg i 1) (hP_reg 1 j)),
        eval_mul_of_isRegAt (hA'_reg i 0) (hP_reg 0 j),
        eval_mul_of_isRegAt (hA'_reg i 1) (hP_reg 1 j)]
    rw [← hL, ← hR, hij]
  have hP00 := hasDerivAt_eval_of_isRegularOnU0 (Φ.mat0_mem 0 0) z
  have hP01 := hasDerivAt_eval_of_isRegularOnU0 (Φ.mat0_mem 0 1) z
  have hP10 := hasDerivAt_eval_of_isRegularOnU0 (Φ.mat0_mem 1 0) z
  have hP11 := hasDerivAt_eval_of_isRegularOnU0 (Φ.mat0_mem 1 1) z
  have hu : HasDerivAt (fun w ↦ evalConnMatrix Φ.mat0 w 0 0 + evalConnMatrix Φ.mat0 w 0 1 * y w)
      (evalConnMatrix (ratFuncMatrixDeriv Φ.mat0) z 0 0 +
        (evalConnMatrix (ratFuncMatrixDeriv Φ.mat0) z 0 1 * y z +
          evalConnMatrix Φ.mat0 z 0 1 * riccatiEval (evalConnMatrix C.omega0) z (y z))) z := by
    simpa only [evalConnMatrix_apply, ratFuncMatrixDeriv_apply] using
      hP00.fun_add (hP01.fun_mul (hy z hz))
  have hv : HasDerivAt (fun w ↦ evalConnMatrix Φ.mat0 w 1 0 + evalConnMatrix Φ.mat0 w 1 1 * y w)
      (evalConnMatrix (ratFuncMatrixDeriv Φ.mat0) z 1 0 +
        (evalConnMatrix (ratFuncMatrixDeriv Φ.mat0) z 1 1 * y z +
          evalConnMatrix Φ.mat0 z 1 1 * riccatiEval (evalConnMatrix C.omega0) z (y z))) z := by
    simpa only [evalConnMatrix_apply, ratFuncMatrixDeriv_apply] using
      hP10.fun_add (hP11.fun_mul (hy z hz))
  refine (hv.div hu (hden z hz)).congr_deriv ?_
  have h00 := hrel 0 0; have h01 := hrel 0 1; have h10 := hrel 1 0; have h11 := hrel 1 1
  simp only [Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  set d00 := evalConnMatrix (ratFuncMatrixDeriv Φ.mat0) z 0 0
  set d01 := evalConnMatrix (ratFuncMatrixDeriv Φ.mat0) z 0 1
  set d10 := evalConnMatrix (ratFuncMatrixDeriv Φ.mat0) z 1 0
  set d11 := evalConnMatrix (ratFuncMatrixDeriv Φ.mat0) z 1 1
  have hd00 : d00 = evalConnMatrix Φ.mat0 z 0 0 * evalConnMatrix C.omega0 z 0 0 +
      evalConnMatrix Φ.mat0 z 0 1 * evalConnMatrix C.omega0 z 1 0 -
      (evalConnMatrix C'.omega0 z 0 0 * evalConnMatrix Φ.mat0 z 0 0 +
        evalConnMatrix C'.omega0 z 0 1 * evalConnMatrix Φ.mat0 z 1 0) := by linear_combination -h00
  have hd01 : d01 = evalConnMatrix Φ.mat0 z 0 0 * evalConnMatrix C.omega0 z 0 1 +
      evalConnMatrix Φ.mat0 z 0 1 * evalConnMatrix C.omega0 z 1 1 -
      (evalConnMatrix C'.omega0 z 0 0 * evalConnMatrix Φ.mat0 z 0 1 +
        evalConnMatrix C'.omega0 z 0 1 * evalConnMatrix Φ.mat0 z 1 1) := by linear_combination -h01
  have hd10 : d10 = evalConnMatrix Φ.mat0 z 1 0 * evalConnMatrix C.omega0 z 0 0 +
      evalConnMatrix Φ.mat0 z 1 1 * evalConnMatrix C.omega0 z 1 0 -
      (evalConnMatrix C'.omega0 z 1 0 * evalConnMatrix Φ.mat0 z 0 0 +
        evalConnMatrix C'.omega0 z 1 1 * evalConnMatrix Φ.mat0 z 1 0) := by linear_combination -h10
  have hd11 : d11 = evalConnMatrix Φ.mat0 z 1 0 * evalConnMatrix C.omega0 z 0 1 +
      evalConnMatrix Φ.mat0 z 1 1 * evalConnMatrix C.omega0 z 1 1 -
      (evalConnMatrix C'.omega0 z 1 0 * evalConnMatrix Φ.mat0 z 0 1 +
        evalConnMatrix C'.omega0 z 1 1 * evalConnMatrix Φ.mat0 z 1 1) := by linear_combination -h11
  simp only [riccatiEval, fracLinearEval]
  rw [hd00, hd01, hd10, hd11]
  have hd := hden z hz; field_simp [hd]; ring

private theorem fracLinearEval_inv_cancel {C C' : Rank2MeromorphicConnection}
    (Φ : Rank2BundleIso C.bundle C'.bundle) {z y : ℂ}
    (hden : evalConnMatrix Φ.mat0 z 0 0 + evalConnMatrix Φ.mat0 z 0 1 * y ≠ 0) :
    (evalConnMatrix Φ.symm.mat0 z 0 0 +
      evalConnMatrix Φ.symm.mat0 z 0 1 * fracLinearEval (evalConnMatrix Φ.mat0) z y ≠ 0) ∧
    fracLinearEval (evalConnMatrix Φ.symm.mat0) z
      (fracLinearEval (evalConnMatrix Φ.mat0) z y) = y := by
  have hP_reg : ∀ i j, IsRegAt z ((Φ.mat0 : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) :=
    fun i j ↦ isRegAt_of_isRegularOnU0 (Φ.mat0_mem i j) z
  have hPi_reg : ∀ i j, IsRegAt z ((Φ.symm.mat0 : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) := by
    intro i j; rw [Rank2BundleIso.symm_mat0]; exact isRegAt_of_isRegularOnU0 (Φ.mat0_inv_mem i j) z
  have hmul : evalConnMatrix Φ.symm.mat0 z * evalConnMatrix Φ.mat0 z = 1 := by
    ext i j
    have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) ↦
      (M i j).eval (RingHom.id ℂ) z) (gl_inv_mul Φ.mat0)
    have hL : (((Φ.symm.mat0 : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) *
        (Φ.mat0 : Matrix (Fin 2) (Fin 2) (RatFunc ℂ))) i j).eval (RingHom.id ℂ) z =
        (evalConnMatrix Φ.symm.mat0 z * evalConnMatrix Φ.mat0 z) i j := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two, evalConnMatrix_apply]
      rw [eval_add_of_isRegAt (isRegAt_mul (hPi_reg i 0) (hP_reg 0 j))
            (isRegAt_mul (hPi_reg i 1) (hP_reg 1 j)),
        eval_mul_of_isRegAt (hPi_reg i 0) (hP_reg 0 j),
        eval_mul_of_isRegAt (hPi_reg i 1) (hP_reg 1 j)]
    rw [← hL, Rank2BundleIso.symm_mat0, hij]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  have h00 := congrFun (congrFun hmul 0) 0; have h01 := congrFun (congrFun hmul 0) 1
  have h10 := congrFun (congrFun hmul 1) 0; have h11 := congrFun (congrFun hmul 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, Matrix.one_apply_ne,
    ne_eq, Fin.reduceEq, not_false_eq_true] at h00 h01 h10 h11
  have hden' : evalConnMatrix Φ.symm.mat0 z 0 0 +
      evalConnMatrix Φ.symm.mat0 z 0 1 * fracLinearEval (evalConnMatrix Φ.mat0) z y =
      1 / (evalConnMatrix Φ.mat0 z 0 0 + evalConnMatrix Φ.mat0 z 0 1 * y) := by
    rw [fracLinearEval, eq_div_iff hden, add_mul, mul_assoc, div_mul_cancel₀ _ hden]
    linear_combination h00 + y * h01
  refine ⟨by rw [hden']; exact one_div_ne_zero hden, ?_⟩
  rw [fracLinearEval, hden', div_eq_iff (one_div_ne_zero hden)]
  have hnum : (evalConnMatrix Φ.symm.mat0 z 1 0 +
      evalConnMatrix Φ.symm.mat0 z 1 1 * fracLinearEval (evalConnMatrix Φ.mat0) z y) *
      (evalConnMatrix Φ.mat0 z 0 0 + evalConnMatrix Φ.mat0 z 0 1 * y) = y := by
    rw [fracLinearEval, add_mul, mul_assoc, div_mul_cancel₀ _ hden]
    linear_combination h10 + y * h11
  rw [mul_one_div, eq_div_iff hden]; exact hnum

/-- **Proposition 2.1 (`main.tex` lines 577–579, local holomorphic Riccati foliation invariance):**
for an arbitrary holomorphic bundle isomorphism `Φ : E ≅ E'` intertwining connections `C` and `C'`
(`C.omega0 = gaugeTransform Φ.mat0 C'.omega0`), the fiber Möbius map `fracLinearEval` yields an
exact biconditional on local holomorphic Riccati solutions over any open set `U ⊆ ℂ` disjoint from
poles where the denominator is nonzero. -/
theorem riccati_holomorphicGaugeEquiv_local {C C' : Rank2MeromorphicConnection}
    (Φ : Rank2BundleIso C.bundle C'.bundle)
    (h0 : C.omega0 = gaugeTransform Φ.mat0 C'.omega0)
    {U : Set ℂ} (hU : IsOpen U)
    (hU_C : ∀ z ∈ U, (z : OnePoint ℂ) ∉ C.divisor.support)
    (hU_C' : ∀ z ∈ U, (z : OnePoint ℂ) ∉ C'.divisor.support)
    {y : ℂ → ℂ}
    (hden : ∀ z ∈ U, evalConnMatrix Φ.mat0 z 0 0 + evalConnMatrix Φ.mat0 z 0 1 * y z ≠ 0) :
    IsLocalRiccatiSol (evalConnMatrix C.omega0) U y ↔
      IsLocalRiccatiSol (evalConnMatrix C'.omega0) U
        (fun z ↦ fracLinearEval (evalConnMatrix Φ.mat0) z (y z)) := by
  refine ⟨fun hy ↦ riccati_local_forward Φ h0 hU_C hU_C' hy hden, fun hy' ↦ ?_⟩
  have hback := riccati_local_forward Φ.symm
    (by rw [Rank2BundleIso.symm_mat0]; exact gaugeTransform_inv_eq h0)
    hU_C' hU_C hy' (fun z hz ↦ (fracLinearEval_inv_cancel Φ (hden z hz)).1)
  intro z hz
  have h1 := (hback z hz).congr_of_eventuallyEq (f₁ := y) (by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact (fracLinearEval_inv_cancel Φ (hden w hw)).2.symm)
  exact h1.congr_deriv (by dsimp only; rw [(fracLinearEval_inv_cancel Φ (hden z hz)).2])

/-- **Proposition 2.1 packaged directly on `HolomorphicGaugeEquiv C C'`.** -/
theorem prop_2_1_riccati_holomorphicGaugeEquiv {C C' : Rank2MeromorphicConnection}
    (h : HolomorphicGaugeEquiv C C') :
    ∃ Φ : Rank2BundleIso C.bundle C'.bundle,
      ∀ {U : Set ℂ}, IsOpen U → (∀ z ∈ U, (z : OnePoint ℂ) ∉ C.divisor.support) →
        ∀ {y : ℂ → ℂ},
          (∀ z ∈ U, evalConnMatrix Φ.mat0 z 0 0 + evalConnMatrix Φ.mat0 z 0 1 * y z ≠ 0) →
          (IsLocalRiccatiSol (evalConnMatrix C.omega0) U y ↔
            IsLocalRiccatiSol (evalConnMatrix C'.omega0) U
              (fun z ↦ fracLinearEval (evalConnMatrix Φ.mat0) z (y z))) := by
  rw [holomorphicGaugeEquiv_def] at h
  rcases h with ⟨hD, Φ, h0, _⟩
  exact ⟨Φ, fun {_U} hU hU_C {_y} hden ↦
    riccati_holomorphicGaugeEquiv_local Φ h0 hU hU_C (fun z hz ↦ hD ▸ hU_C z hz) hden⟩

/-- **Erratum witness (`main.tex` line 575 matrix typo):** the literal matrix
`!![ω₁₁, ω₁₂; ω₁₂, ω₁₂]` printed at `main.tex:575` yields a different Riccati 1-form from
`main.tex:575`'s own RHS whenever `(ω₂₁, ω₂₂) ≠ (ω₁₂, ω₁₂)`. -/
theorem riccati_line575_typo_counterexample :
    let Ω_literal : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) := !![0, 0; 0, 0]
    let Ω_true : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) := !![0, 0; 1, 0]
    riccatiForm Ω_literal 0 = 0 ∧ riccatiForm Ω_true 0 = -1 ∧
      riccatiForm Ω_literal 0 ≠ riccatiForm Ω_true 0 := by
  refine ⟨by simp [riccatiForm], by simp [riccatiForm], ?_⟩
  simp [riccatiForm]

/-- Projectivized elementary transformation `elm⁺_{x₀}[y₁ : y₂] = [(x - x₀) y₁ : y₂]`
(`main.tex` line 599). -/
noncomputable def elmPlusProj (x₀ : ℂ) (y : RatFunc ℂ × RatFunc ℂ) : RatFunc ℂ × RatFunc ℂ :=
  ((RatFunc.X - RatFunc.C x₀) * y.1, y.2)

/-- Induced action `y ↦ y / (X - x₀)` on the affine coordinate `y = y₂ / y₁`. -/
noncomputable def elmPlusAffine (x₀ : ℂ) (y : RatFunc ℂ) : RatFunc ℂ :=
  y / (RatFunc.X - RatFunc.C x₀)

theorem elmPlusProj_ratio (x₀ : ℂ) (y₁ y₂ : RatFunc ℂ) :
    (elmPlusProj x₀ (y₁, y₂)).2 / (elmPlusProj x₀ (y₁, y₂)).1 =
      elmPlusAffine x₀ (y₂ / y₁) := by
  simp only [elmPlusProj, elmPlusAffine]; rw [div_div, mul_comm]

theorem elmPlusProj_eval_at_center (x₀ : ℂ) {y₁ y₂ : RatFunc ℂ} (hy₁ : IsRegAt x₀ y₁) :
    ((elmPlusProj x₀ (y₁, y₂)).1).eval (RingHom.id ℂ) x₀ = 0 :=
  eval_X_sub_C_mul_of_isRegAt hy₁

/-- Intersection bilinear form on the `m`-fold blow-up of a ruled surface with minimal section
self-intersection `-n`, built on `AlgebraicGeometry.ProjectiveBundle.ruledIntersectBilinForm n`. -/
def ruledBlowupForm (n : ℤ) (m : ℕ) : LinearMap.BilinForm ℤ ((ℤ × ℤ) × (Fin m → ℤ)) :=
  LinearMap.mk₂ ℤ
    (fun x y ↦ AlgebraicGeometry.ProjectiveBundle.ruledIntersectBilinForm n x.1 y.1 -
      ∑ i : Fin m, x.2 i * y.2 i)
    (fun _ _ _ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply,
        Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring)
    (fun r x y ↦ by
      simp only [AlgebraicGeometry.ProjectiveBundle.ruledIntersectBilinForm_apply,
        Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      ring)
    (fun _ _ _ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply, mul_add,
        Finset.sum_add_distrib]; ring)
    (fun r x y ↦ by
      simp only [AlgebraicGeometry.ProjectiveBundle.ruledIntersectBilinForm_apply,
        Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum]
      ring)

@[simp] theorem ruledBlowupForm_apply (n : ℤ) (m : ℕ) (x y : (ℤ × ℤ) × (Fin m → ℤ)) :
    ruledBlowupForm n m x y =
      AlgebraicGeometry.ProjectiveBundle.ruledIntersectBilinForm n x.1 y.1 -
        ∑ i : Fin m, x.2 i * y.2 i := by rfl

/-- Minimal section class `C₀ = ((1, 0), 0)` of self-intersection `-n`. -/
def ruledBlowupNegSec (m : ℕ) : (ℤ × ℤ) × (Fin m → ℤ) :=
  (AlgebraicGeometry.ProjectiveBundle.ruledSectionClass, 0)

theorem ruledBlowupNegSec_def (m : ℕ) :
    ruledBlowupNegSec m = (AlgebraicGeometry.ProjectiveBundle.ruledSectionClass, 0) := by rfl

@[simp] theorem ruledBlowupNegSec_fst (m : ℕ) :
    (ruledBlowupNegSec m).1 = AlgebraicGeometry.ProjectiveBundle.ruledSectionClass := by rfl

@[simp] theorem ruledBlowupNegSec_snd (m : ℕ) : (ruledBlowupNegSec m).2 = 0 := by rfl

/-- Ruling fiber class `F = ((0, 1), 0)` of self-intersection `0`. -/
def ruledBlowupFiber (m : ℕ) : (ℤ × ℤ) × (Fin m → ℤ) :=
  (AlgebraicGeometry.ProjectiveBundle.ruledFibreClass, 0)

theorem ruledBlowupFiber_def (m : ℕ) :
    ruledBlowupFiber m = (AlgebraicGeometry.ProjectiveBundle.ruledFibreClass, 0) := by rfl

@[simp] theorem ruledBlowupFiber_fst (m : ℕ) :
    (ruledBlowupFiber m).1 = AlgebraicGeometry.ProjectiveBundle.ruledFibreClass := by rfl

@[simp] theorem ruledBlowupFiber_snd (m : ℕ) : (ruledBlowupFiber m).2 = 0 := by rfl

/-- The `i`-th exceptional class `E_i = (0, Pi.single i 1)` of self-intersection `-1`. -/
def ruledBlowupExc (m : ℕ) (i : Fin m) : (ℤ × ℤ) × (Fin m → ℤ) := (0, Pi.single i 1)

theorem ruledBlowupExc_def (m : ℕ) (i : Fin m) :
    ruledBlowupExc m i = (0, Pi.single i 1) := by rfl

@[simp] theorem ruledBlowupExc_fst (m : ℕ) (i : Fin m) : (ruledBlowupExc m i).1 = 0 := by rfl

@[simp] theorem ruledBlowupExc_snd (m : ℕ) (i : Fin m) :
    (ruledBlowupExc m i).2 = Pi.single i 1 := by rfl

/-- Canonical class `K_{n, g, m} = -2 C₀ + (2g - 2 - n) F + ∑ E_i`. -/
def ruledBlowupCanonical (n : ℤ) (g m : ℕ) : (ℤ × ℤ) × (Fin m → ℤ) :=
  ((-2, 2 * (g : ℤ) - 2 - n), fun _ ↦ 1)

theorem ruledBlowupCanonical_def (n : ℤ) (g m : ℕ) :
    ruledBlowupCanonical n g m = ((-2, 2 * (g : ℤ) - 2 - n), fun _ ↦ 1) := by rfl

@[simp] theorem ruledBlowupCanonical_fst (n : ℤ) (g m : ℕ) :
    (ruledBlowupCanonical n g m).1 = (-2, 2 * (g : ℤ) - 2 - n) := by rfl

@[simp] theorem ruledBlowupCanonical_snd (n : ℤ) (g m : ℕ) :
    (ruledBlowupCanonical n g m).2 = fun _ ↦ 1 := by rfl

theorem ruledBlowupForm_negSec_self (n : ℤ) (m : ℕ) :
    ruledBlowupForm n m (ruledBlowupNegSec m) (ruledBlowupNegSec m) = -n := by
  simp [AlgebraicGeometry.ProjectiveBundle.ruledIntersectBilinForm_apply,
    AlgebraicGeometry.ProjectiveBundle.ruledSectionClass_def]

theorem ruledBlowupForm_fiber_self (n : ℤ) (m : ℕ) :
    ruledBlowupForm n m (ruledBlowupFiber m) (ruledBlowupFiber m) = 0 := by
  simp [AlgebraicGeometry.ProjectiveBundle.ruledIntersectBilinForm_apply,
    AlgebraicGeometry.ProjectiveBundle.ruledFibreClass_def]

theorem ruledBlowupForm_exc_self (n : ℤ) (m : ℕ) (i : Fin m) :
    ruledBlowupForm n m (ruledBlowupExc m i) (ruledBlowupExc m i) = -1 := by
  simp [Pi.single_apply]

theorem ruledBlowupForm_canonical_self (n : ℤ) (g m : ℕ) :
    ruledBlowupForm n m (ruledBlowupCanonical n g m) (ruledBlowupCanonical n g m) =
      8 * (1 - (g : ℤ)) - (m : ℤ) := by
  simp [AlgebraicGeometry.ProjectiveBundle.ruledIntersectBilinForm_apply]; ring

/-- **Section 2.1 (Hirzebruch birational flip `𝔽_k ⇢ 𝔽_{k+1}` on Picard lattices).**
Canonical-preserving lattice isometry `Pic(Bl₁(𝔽_k)) ≃ Pic(Bl₁(𝔽_{k+1}))` sending
`s_∞ - E ↦ s'_∞`, `F - E ↦ E'`, and `K_{k, 0, 1} ↦ K_{k + 1, 0, 1}`. -/
def hirzebruchFlipIsometry (k : ℤ) :
    (ruledBlowupForm k 1).IsometryEquiv (ruledBlowupForm (k + 1) 1) where
  toFun x := ((x.1.1, x.1.2 + x.1.1 + x.2 0), fun _ ↦ -x.1.1 - x.2 0)
  invFun x := ((x.1.1, x.1.2 + x.2 0), fun _ ↦ -x.1.1 - x.2 0)
  left_inv x := Prod.ext (Prod.ext rfl (by ring)) (funext fun j ↦ by
    rw [Subsingleton.elim j 0]; ring)
  right_inv x := Prod.ext (Prod.ext rfl (by ring)) (funext fun j ↦ by
    rw [Subsingleton.elim j 0]; ring)
  map_add' x y := Prod.ext
    (Prod.ext rfl (by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring))
    (funext fun _ ↦ by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring)
  map_smul' r x := Prod.ext
    (Prod.ext rfl (by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring))
    (funext fun _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)
  map_app' x y := by
    simp only [ruledBlowupForm_apply,
      AlgebraicGeometry.ProjectiveBundle.ruledIntersectBilinForm_apply, Fin.sum_univ_one]; ring

theorem hirzebruchFlipIsometry_apply (k : ℤ) (x : (ℤ × ℤ) × (Fin 1 → ℤ)) :
    hirzebruchFlipIsometry k x = ((x.1.1, x.1.2 + x.1.1 + x.2 0), fun _ ↦ -x.1.1 - x.2 0) := by
  rfl

theorem hirzebruchFlipIsometry_strictNegSec (k : ℤ) :
    hirzebruchFlipIsometry k (ruledBlowupNegSec 1 - ruledBlowupExc 1 0) =
      ruledBlowupNegSec 1 := by
  rw [hirzebruchFlipIsometry_apply]
  refine Prod.ext (Prod.ext ?_ ?_) (funext fun j ↦ ?_)
  · simp [ruledBlowupNegSec_def, ruledBlowupExc_def]
  · simp [ruledBlowupNegSec_def, ruledBlowupExc_def]
  · rw [Subsingleton.elim j 0]
    simp [ruledBlowupNegSec_def, ruledBlowupExc_def]

theorem hirzebruchFlipIsometry_strictFiber (k : ℤ) :
    hirzebruchFlipIsometry k (ruledBlowupFiber 1 - ruledBlowupExc 1 0) =
      ruledBlowupExc 1 0 := by
  rw [hirzebruchFlipIsometry_apply]
  refine Prod.ext (Prod.ext ?_ ?_) (funext fun j ↦ ?_)
  · simp [ruledBlowupFiber_def, ruledBlowupExc_def]
  · simp [ruledBlowupFiber_def, ruledBlowupExc_def]
  · rw [Subsingleton.elim j 0]
    simp [ruledBlowupFiber_def, ruledBlowupExc_def]

theorem hirzebruchFlipIsometry_canonical (k : ℤ) :
    hirzebruchFlipIsometry k (ruledBlowupCanonical k 0 1) =
      ruledBlowupCanonical (k + 1) 0 1 := by
  rw [hirzebruchFlipIsometry_apply]
  refine Prod.ext (Prod.ext ?_ ?_) (funext fun j ↦ ?_)
  · simp [ruledBlowupCanonical_def]
  · simp [ruledBlowupCanonical_def]; ring
  · rw [Subsingleton.elim j 0]
    simp [ruledBlowupCanonical_def]

end RiccatiFoliation

/-! ### 3. Normal Form, Apparent Singularity, Invariant Curves, and Okamoto Divisor (`Sec 2.2`) -/

section NormalFormAndOkamoto

/-- Ohyama (2006) parameter `θ = κ₁ - 1` (`Section 2.2`, line 638). -/
def ohyamaTheta (κ : SpectralData) : ℂ := κ.κ₁ - 1

theorem kappaOne_eq_ohyamaTheta_add_one (κ : SpectralData) : κ.κ₁ = ohyamaTheta κ + 1 := by
  simp [ohyamaTheta]

/-- Explicit elementary transformation `diag(1, -1 / (X (X - 1)²))` from Ohyama's connection on
`O(-1) ⊕ O` to `O ⊕ O(2)` (`Section 2.2`, lines 641–645). -/
noncomputable def ohyamaGauge : GL (Fin 2) (RatFunc ℂ) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![1, 0; 0, -1 / (RatFunc.X * (RatFunc.X - 1) ^ 2)]
    (by
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_mul, zero_mul, sub_zero]
      exact div_ne_zero (neg_ne_zero.mpr one_ne_zero)
        (mul_ne_zero RatFunc.X_ne_zero (pow_ne_zero 2 ratFunc_X_sub_one_ne_zero)))

/-- Ohyama's connection matrix on `O(-1) ⊕ O` with constant `(0, 1)` entry `-1`. -/
noncomputable def ohyamaOmegaZero (κ : SpectralData) (t : ℂˣ)
    (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) :=
  !![0, -1;
     -pvOmegaZero κ t q pHat 1 0 / (RatFunc.X * (RatFunc.X - 1) ^ 2),
     pvOmegaZero κ t q pHat 1 1 + 1 / RatFunc.X + 2 / (RatFunc.X - 1)]

/-- Applying `ohyamaGauge` to `ohyamaOmegaZero` recovers `pvOmegaZero` (`lines 640–646`). -/
theorem gaugeTransform_ohyamaGauge_eq_pvOmegaZero (κ : SpectralData) (t : ℂˣ)
    (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) :
    gaugeTransform ohyamaGauge (ohyamaOmegaZero κ t q pHat) = pvOmegaZero κ t q pHat := by
  have hx0 : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  have hx1 : (RatFunc.X : RatFunc ℂ) - 1 ≠ 0 := ratFunc_X_sub_one_ne_zero
  have hinv : (((ohyamaGauge⁻¹ : GL (Fin 2) (RatFunc ℂ)) :
      Matrix (Fin 2) (Fin 2) (RatFunc ℂ))) =
      !![1, 0; 0, -RatFunc.X * (RatFunc.X - 1) ^ 2] := by
    let B : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) := !![1, 0; 0, -RatFunc.X * (RatFunc.X - 1) ^ 2]
    have hmul : B * (ohyamaGauge : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [B, ohyamaGauge, Matrix.mul_apply, Fin.sum_univ_two]; field_simp
    have hdetB : B.det ≠ 0 := by rw [Matrix.det_fin_two]; simp [B, hx0, hx1]
    exact congrArg (fun x : GL (Fin 2) (RatFunc ℂ) ↦
      (x : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)))
      (inv_eq_of_mul_eq_one_left (Units.ext hmul :
        Matrix.GeneralLinearGroup.mkOfDetNeZero B hdetB * ohyamaGauge = 1))
  rw [gaugeTransform_def, hinv]; ext i j
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl <;>
    simp only [ohyamaGauge, ohyamaOmegaZero, Matrix.GeneralLinearGroup.val_mkOfDetNeZero,
      Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ratFuncMatrixDeriv_apply,
      ratFuncDeriv_one, ratFuncDeriv_zero, pvOmegaZero_zero_zero, pvOmegaZero_zero_one_eq,
      mul_zero, zero_mul, add_zero, zero_add]
  · field_simp
  · field_simp
  · rw [ratFuncDeriv_div, ratFuncDeriv_neg, ratFuncDeriv_one, ratFuncDeriv_mul, ratFuncDeriv_X,
      ratFuncDeriv_pow, ratFuncDeriv_sub, ratFuncDeriv_X, ratFuncDeriv_one]
    simp only [neg_zero, zero_mul, one_mul, Nat.cast_ofNat, sub_zero, mul_one, zero_sub]
    field_simp
    norm_num; ring

/-- A connection matrix `Ω` is pole-free at `a : ℂ` if every entry is regular at `a`. -/
def IsPoleFreeAt (Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) (a : ℂ) : Prop :=
  ∀ i j : Fin 2, IsRegAt a (Ω i j)

/-- **Section 2.2 (Apparent singularity, line 649).** `a : ℂ` is apparent if some meromorphic
gauge transformation removes its pole at `a`. -/
def IsApparentSingularity (Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) (a : ℂ) : Prop :=
  ∃ G : GL (Fin 2) (RatFunc ℂ), IsPoleFreeAt (gaugeTransform G Ω) a

theorem pvOmegaZero_isApparentSingularity_q (κ : SpectralData) (t : ℂˣ)
    (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) :
    IsApparentSingularity (pvOmegaZero κ t q pHat) q.1 := by
  refine ⟨apparentGauge q pHat, fun i j ↦ ?_⟩
  have hq : (pvConnO0O1 κ t q pHat).polarDivisor (q.1 : OnePoint ℂ) = 0 := by
    rw [pvConnO0O1_polarDivisor, pvCanonicalDivisor_of_ne q.2.1 q.2.2]
  rw [Rank2ConnP1.polarDivisor_apply, Rank2ConnP1.poleOrderAt_coe] at hq
  rw [← pvConnO0O1_omegaZero κ t q pHat]
  exact (ratFuncPoleOrder_coe_eq_zero_iff _ q.1).mp
    (Nat.eq_zero_of_le_zero (le_trans
      (Finset.le_sup (f := fun ij : Fin 2 × Fin 2 ↦
        ratFuncPoleOrder ((pvConnO0O1 κ t q pHat).omegaZero ij.1 ij.2) (q.1 : OnePoint ℂ))
        (Finset.mem_univ (i, j)))
      (le_of_eq hq)))

/-- Residual matrix at `x = q` has eigenvalues `{0, -1}` and eigenvector `(1, pHat)`
(`main.tex` line 679). -/
theorem pvOmegaZero_res_q_eigen (κ : SpectralData) (t : ℂˣ)
    (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) :
    let R := connResAt (pvOmegaZero κ t q pHat) (q.1 : OnePoint ℂ)
    R.mulVec ![1, pHat] = (0 : ℂ) • ![1, pHat] ∧
    R.mulVec ![0, 1] = (-1 : ℂ) • ![0, 1] ∧
    Matrix.trace R = 0 + (-1 : ℂ) ∧ R.det = 0 * (-1 : ℂ) := by
  intro R; rw [show R = !![0, 0; pHat, -1] from pvOmegaZero_res_q κ t q pHat]
  refine ⟨?_, ?_, by simp [Matrix.trace_fin_two], by simp [Matrix.det_fin_two]⟩
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **Section 2.2 (Diagonalization at `x = 0`, lines 655–656).** -/
theorem res_zero_diag {κ₀ : ℂ} (hκ₀ : κ₀ ≠ 0) :
    (!![0, 1; 0, -κ₀] : Matrix (Fin 2) (Fin 2) ℂ) =
      !![1, -1 / κ₀; 0, 1] * !![0, 0; 0, -κ₀] * !![1, 1 / κ₀; 0, 1] ∧
    (!![0, 1; 0, -κ₀] : Matrix (Fin 2) (Fin 2) ℂ).mulVec ![1, 0] = (0 : ℂ) • ![1, 0] ∧
    (!![0, 1; 0, -κ₀] : Matrix (Fin 2) (Fin 2) ℂ).mulVec ![1, -κ₀] = (-κ₀) • ![1, -κ₀] := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; field_simp
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **Section 2.2 (Riccati invariant curves at `x = 0`, lines 658–660).**
The `x⁻¹` residue of `riccatiForm (pvOmegaZero κ t q pHat) (RatFunc.C y)` at `x = 0` is
`y * (y + κ.κ₀)` (correcting the stray minus sign in `main.tex` line 659). -/
theorem pvOmegaZero_riccati_res_zero (κ : SpectralData) (t : ℂˣ)
    (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat y : ℂ) :
    ((RatFunc.X - RatFunc.C 0) *
      riccatiForm (pvOmegaZero κ t q pHat) (RatFunc.C y)).eval (RingHom.id ℂ) 0 =
      y * (y + κ.κ₀) ∧
    (y * (y + κ.κ₀) = 0 ↔ y = 0 ∨ y = -κ.κ₀) := by
  have hq0 : q.1 ≠ 0 := q.2.1
  have hx0 : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  have hx1 : (RatFunc.X : RatFunc ℂ) - 1 ≠ 0 := ratFunc_X_sub_one_ne_zero
  have hxq : (RatFunc.X : RatFunc ℂ) - RatFunc.C q.1 ≠ 0 := ratFunc_X_sub_C_ne_zero q.1
  refine ⟨?_, by rw [mul_eq_zero, add_eq_zero_iff_eq_neg]⟩
  let P : ℂ[X] :=
    Polynomial.C (y ^ 2) * (Polynomial.X - Polynomial.C q.1) -
      Polynomial.C y *
        (((Polynomial.C (t : ℂ) - Polynomial.C κ.κ₁ * (Polynomial.X - 1)) * Polynomial.X -
          Polynomial.C κ.κ₀ * (Polynomial.X - 1) ^ 2) * (Polynomial.X - Polynomial.C q.1) -
          Polynomial.X * (Polynomial.X - 1) ^ 2) -
      ((-Polynomial.C κ.rhoV * Polynomial.X + Polynomial.C (hatK κ t q pHat)) *
        (Polynomial.X - Polynomial.C q.1) + Polynomial.C pHat) *
        Polynomial.X * (Polynomial.X - 1) ^ 2
  have hEq : (RatFunc.X - RatFunc.C 0) * riccatiForm (pvOmegaZero κ t q pHat) (RatFunc.C y) =
      algebraMap ℂ[X] (RatFunc ℂ) P /
        algebraMap ℂ[X] (RatFunc ℂ)
          ((Polynomial.X - 1) ^ 2 * (Polynomial.X - Polynomial.C q.1)) := by
    rw [riccatiForm_def, pvOmegaZero_zero_zero, pvOmegaZero_zero_one_eq, pvOmegaZero_one_zero,
      pvOmegaZero_one_one]
    simp only [P, map_zero, sub_zero, zero_sub, map_add, map_sub, map_mul, map_neg, map_pow,
      map_one, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    field_simp; ring
  rw [(ratFunc_eval_eq_div_of_ne_zero (z := 0) hEq (by simp [hq0])).2]
  simp only [P, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  field_simp [hq0]; ring

/-- Non-zero Riccati invariant curve `y(x) = -(t - κ₁ (x - 1)) / (x - 2)` near `x = 1`. -/
noncomputable def invCurveOne (κ : SpectralData) (t : ℂˣ) (x : ℂ) : ℂ :=
  -((t : ℂ) - κ.κ₁ * (x - 1)) / (x - 2)

/-- **Section 2.2 (Order-2 Taylor expansion at `x = 1`, lines 665–668).** -/
theorem invCurveOne_taylor_order_two (κ : SpectralData) (t : ℂˣ) :
    (∀ x y : ℂ, x ≠ 2 →
      ((x - 2) * y ^ 2 + ((t : ℂ) - κ.κ₁ * (x - 1)) * y = 0 ↔
        y = 0 ∨ y = invCurveOne κ t x)) ∧
    (∀ x : ℂ, x ≠ 2 →
      invCurveOne κ t x - ((t : ℂ) + ((t : ℂ) - κ.κ₁) * (x - 1)) =
        -(((t : ℂ) - κ.κ₁) * (x - 1) ^ 2) / (x - 2)) ∧
    invCurveOne κ t 1 = (t : ℂ) ∧
    HasDerivAt (invCurveOne κ t) ((t : ℂ) - κ.κ₁) 1 := by
  refine ⟨fun x y hx2 ↦ ?_, fun x hx2 ↦ ?_, by rw [invCurveOne]; norm_num, ?_⟩
  · have hne : x - 2 ≠ 0 := sub_ne_zero.mpr hx2
    rw [show (x - 2) * y ^ 2 + ((t : ℂ) - κ.κ₁ * (x - 1)) * y =
      y * ((x - 2) * y + ((t : ℂ) - κ.κ₁ * (x - 1))) by ring, mul_eq_zero, invCurveOne]
    exact ⟨fun h ↦ h.imp id (fun h' ↦ by rw [eq_div_iff hne]; linear_combination h'),
      fun h ↦ h.imp id (fun h' ↦ by rw [h']; field_simp [hne]; ring)⟩
  · have hne : x - 2 ≠ 0 := sub_ne_zero.mpr hx2
    rw [invCurveOne]; field_simp [hne]; ring
  · have hnum : HasDerivAt (fun x : ℂ ↦ -((t : ℂ) - κ.κ₁ * (x - 1))) κ.κ₁ 1 := by
      have h1 := ((((hasDerivAt_id (1 : ℂ)).sub_const 1).const_mul κ.κ₁).const_sub (t : ℂ)).neg
      exact h1.congr_deriv (by ring)
    exact (hnum.div ((hasDerivAt_id 1).sub_const 2) (by norm_num : (1 : ℂ) - 2 ≠ 0)).congr_deriv
      (by ring)

/-- First `x = ∞` Riccati root `β_+ = -(κ₀ + κ₁ - 1 - κInf) / 2`. -/
noncomputable def inftyBranchPlus (κ : SpectralData) : ℂ := -(κ.κ₀ + κ.κ₁ - 1 - κ.κInf) / 2

/-- Second `x = ∞` Riccati root `β_- = -(κ₀ + κ₁ - 1 + κInf) / 2`. -/
noncomputable def inftyBranchMinus (κ : SpectralData) : ℂ := -(κ.κ₀ + κ.κ₁ - 1 + κ.κInf) / 2

theorem pvOmegaZero_res_infty_eigen (κ : SpectralData) (β : ℂ) :
    β ^ 2 + (κ.κ₀ + κ.κ₁ - 1) * β + κ.rhoV =
      (β - inftyBranchPlus κ) * (β - inftyBranchMinus κ) ∧
    (β ^ 2 + (κ.κ₀ + κ.κ₁ - 1) * β + κ.rhoV = 0 ↔
      β = inftyBranchPlus κ ∨ β = inftyBranchMinus κ) := by
  have hfac : β ^ 2 + (κ.κ₀ + κ.κ₁ - 1) * β + κ.rhoV =
      (β - inftyBranchPlus κ) * (β - inftyBranchMinus κ) := by
    rw [rhoV_def, inftyBranchPlus, inftyBranchMinus]; ring
  exact ⟨hfac, by rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]⟩

/-! #### Okamoto Divisor `Ok^V` in `Pic(Bl₈(𝔽₂))` (`Section 2.2`, lines 674–678) -/

/-- Canonical equivalence identifying `(ℤ × ℤ) × (Fin 8 → ℤ)` with `ℤ × ℤ × (Fin 8 → ℤ)`. -/
def bl8F2LatticeEquiv : ((ℤ × ℤ) × (Fin 8 → ℤ)) ≃ (ℤ × ℤ × (Fin 8 → ℤ)) :=
  Equiv.prodAssoc ℤ ℤ (Fin 8 → ℤ)

/-- Intersection bilinear form on `Pic(Bl₈(𝔽₂))` (`0,1 ↦ P₀±`, `2,3 ↦ P_∞±`, `4,5 ↦ P_{1,0}±`,
`6,7 ↦ P_{1,1}±`). -/
abbrev bl8F2Form : LinearMap.BilinForm ℤ ((ℤ × ℤ) × (Fin 8 → ℤ)) := ruledBlowupForm 2 8

/-- Strict transform `[s̃_∞]` in `Bl₈(𝔽₂)`. -/
def okSectionInf : (ℤ × ℤ) × (Fin 8 → ℤ) := ruledBlowupNegSec 8
/-- Strict transform `[F̃₀] = F - E₀ - E₁` in `Bl₈(𝔽₂)`. -/
def okFiberZero : (ℤ × ℤ) × (Fin 8 → ℤ) :=
  ruledBlowupFiber 8 - ruledBlowupExc 8 0 - ruledBlowupExc 8 1
/-- Strict transform `[F̃_∞] = F - E₂ - E₃` in `Bl₈(𝔽₂)`. -/
def okFiberInfty : (ℤ × ℤ) × (Fin 8 → ℤ) :=
  ruledBlowupFiber 8 - ruledBlowupExc 8 2 - ruledBlowupExc 8 3
/-- Strict transform `[F̃₁] = F - E₄ - E₅` in `Bl₈(𝔽₂)`. -/
def okFiberOne : (ℤ × ℤ) × (Fin 8 → ℤ) :=
  ruledBlowupFiber 8 - ruledBlowupExc 8 4 - ruledBlowupExc 8 5
/-- Strict transform `[Ẽ_{1,0}⁺] = E₄ - E₆` in `Bl₈(𝔽₂)`. -/
def okExcOnePlus : (ℤ × ℤ) × (Fin 8 → ℤ) :=
  ruledBlowupExc 8 4 - ruledBlowupExc 8 6
/-- Strict transform `[Ẽ_{1,0}⁻] = E₅ - E₇` in `Bl₈(𝔽₂)`. -/
def okExcOneMinus : (ℤ × ℤ) × (Fin 8 → ℤ) :=
  ruledBlowupExc 8 5 - ruledBlowupExc 8 7

/-- The six irreducible `(-2)`-components of `Ok^V` indexed by `Fin 6`. -/
def okComponent : Fin 6 → (ℤ × ℤ) × (Fin 8 → ℤ)
  | 0 => okSectionInf
  | 1 => okFiberZero
  | 2 => okFiberInfty
  | 3 => okFiberOne
  | 4 => okExcOnePlus
  | 5 => okExcOneMinus

/-- Anticanonical affine `D₅⁽¹⁾` Okamoto divisor
`Ok^V = 2[s̃_∞] + [F̃₀] + 2[F̃₁] + [F̃_∞] + [Ẽ_{1,0}⁺] + [Ẽ_{1,0}⁻] = -K_{Bl₈(𝔽₂)}`. -/
def okamotoDivisorPV : (ℤ × ℤ) × (Fin 8 → ℤ) :=
  (2 : ℤ) • okSectionInf + okFiberZero + (2 : ℤ) • okFiberOne + okFiberInfty +
    okExcOnePlus + okExcOneMinus

/-- Literal `main.tex` line 676 sum (missing the coefficient `2` on `[F̃₁]`; same support). -/
def okamotoDivisorPVPaper : (ℤ × ℤ) × (Fin 8 → ℤ) :=
  (2 : ℤ) • okSectionInf + okFiberZero + okFiberOne + okFiberInfty +
    okExcOnePlus + okExcOneMinus

theorem okamotoDivisorPV_def :
    okamotoDivisorPV = (2 : ℤ) • okSectionInf + okFiberZero + (2 : ℤ) • okFiberOne +
      okFiberInfty + okExcOnePlus + okExcOneMinus := by rfl

theorem okamotoDivisorPVPaper_def :
    okamotoDivisorPVPaper = (2 : ℤ) • okSectionInf + okFiberZero + okFiberOne +
      okFiberInfty + okExcOnePlus + okExcOneMinus := by rfl

/-- **Affine `D₅⁽¹⁾` intersection matrix** of the six `(-2)`-components of `Ok^V` in `Bl₈(𝔽₂)`. -/
theorem okamoto_D5_cartan :
    Matrix.of (fun i j : Fin 6 ↦ bl8F2Form (okComponent i) (okComponent j)) =
      !![-2,  1,  1,  1,  0,  0;
          1, -2,  0,  0,  0,  0;
          1,  0, -2,  0,  0,  0;
          1,  0,  0, -2,  1,  1;
          0,  0,  0,  1, -2,  0;
          0,  0,  0,  1,  0, -2] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [bl8F2Form, okComponent, okSectionInf, okFiberZero, okFiberInfty, okFiberOne,
      okExcOnePlus, okExcOneMinus, Fin.sum_univ_eight,
      AlgebraicGeometry.ProjectiveBundle.ruledIntersectBilinForm_apply,
      AlgebraicGeometry.ProjectiveBundle.ruledSectionClass_def,
      AlgebraicGeometry.ProjectiveBundle.ruledFibreClass_def]

theorem okamotoDivisorPV_eq_neg_canonical :
    okamotoDivisorPV = -ruledBlowupCanonical 2 0 8 ∧
    bl8F2Form okamotoDivisorPV okamotoDivisorPV = 0 ∧
    ∀ i : Fin 6, bl8F2Form okamotoDivisorPV (okComponent i) = 0 := by
  have heq : okamotoDivisorPV = -ruledBlowupCanonical 2 0 8 := by
    refine Prod.ext (Prod.ext ?_ ?_) (funext fun j ↦ ?_)
    · simp [okamotoDivisorPV, okSectionInf, okFiberZero, okFiberOne, okFiberInfty,
        okExcOnePlus, okExcOneMinus,
        AlgebraicGeometry.ProjectiveBundle.ruledSectionClass_def,
        AlgebraicGeometry.ProjectiveBundle.ruledFibreClass_def]
    · simp [okamotoDivisorPV, okSectionInf, okFiberZero, okFiberOne, okFiberInfty,
        okExcOnePlus, okExcOneMinus,
        AlgebraicGeometry.ProjectiveBundle.ruledSectionClass_def,
        AlgebraicGeometry.ProjectiveBundle.ruledFibreClass_def]
    · fin_cases j <;> simp [okamotoDivisorPV, okSectionInf, okFiberZero, okFiberOne, okFiberInfty,
        okExcOnePlus, okExcOneMinus]
  refine ⟨heq, ?_, fun i ↦ ?_⟩
  · rw [heq, map_neg, map_neg, LinearMap.neg_apply, neg_neg,
      ruledBlowupForm_canonical_self]; norm_num
  · rw [heq]; fin_cases i <;>
      simp [bl8F2Form, okComponent, okSectionInf, okFiberZero, okFiberInfty, okFiberOne,
        okExcOnePlus, okExcOneMinus, Pi.single_apply,
        AlgebraicGeometry.ProjectiveBundle.ruledIntersectBilinForm_apply,
        AlgebraicGeometry.ProjectiveBundle.ruledSectionClass_def,
        AlgebraicGeometry.ProjectiveBundle.ruledFibreClass_def]

/-- Erratum witness for `main.tex` line 676 (`okamotoDivisorPVPaper² = -2 ≠ 0`). -/
theorem okamotoDivisorPVPaper_ne_neg_canonical :
    okamotoDivisorPV - okamotoDivisorPVPaper = okFiberOne ∧
    bl8F2Form okamotoDivisorPVPaper okamotoDivisorPVPaper = -2 ∧
    okamotoDivisorPVPaper ≠ -ruledBlowupCanonical 2 0 8 := by
  have hdiff : okamotoDivisorPV - okamotoDivisorPVPaper = okFiberOne := by
    simp only [okamotoDivisorPV, okamotoDivisorPVPaper, two_zsmul]; abel
  have hsq : bl8F2Form okamotoDivisorPVPaper okamotoDivisorPVPaper = -2 := by
    simp [bl8F2Form, okamotoDivisorPVPaper, okSectionInf, okFiberZero, okFiberOne, okFiberInfty,
      okExcOnePlus, okExcOneMinus, Pi.single_apply,
      AlgebraicGeometry.ProjectiveBundle.ruledIntersectBilinForm_apply,
      AlgebraicGeometry.ProjectiveBundle.ruledSectionClass_def,
      AlgebraicGeometry.ProjectiveBundle.ruledFibreClass_def]
  refine ⟨hdiff, hsq, fun h ↦ ?_⟩
  rw [h, map_neg, map_neg, LinearMap.neg_apply, neg_neg,
    ruledBlowupForm_canonical_self] at hsq; norm_num at hsq

theorem okamoto_green_curves_pairing :
    ∀ idx ∈ ({0, 1, 2, 3, 6, 7} : Finset (Fin 8)),
      bl8F2Form (ruledBlowupExc 8 idx) (ruledBlowupExc 8 idx) = -1 ∧
      bl8F2Form (ruledBlowupExc 8 idx) okamotoDivisorPV = 1 := by
  intro idx _; rw [okamotoDivisorPV_eq_neg_canonical.1]
  refine ⟨ruledBlowupForm_exc_self 2 8 idx, ?_⟩
  fin_cases idx <;> simp [bl8F2Form, Pi.single_apply]

end NormalFormAndOkamoto

/-! ### 4. Confluence of Singularities and Okamoto Moduli Space (`Section 2.3`) -/

section ConfluenceAndModuli

/-- Pointwise evaluation of `K̂(q, pHat)` on `ℂ × ℂ`. -/
noncomputable def hatKFun (κ : SpectralData) (t : ℂˣ) (q pHat : ℂ) : ℂ :=
  pHat ^ 2 / (q * (q - 1) ^ 2) +
    (κ.κ₀ * (q - 1) ^ 2 + κ.κ₁ * q * (q - 1) - (t : ℂ) * q) * pHat / (q * (q - 1) ^ 2) +
    κ.rhoV * q

theorem hatKFun_eq_hatK (κ : SpectralData) (t : ℂˣ) (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) :
    hatKFun κ t q.1 pHat = hatK κ t q pHat := by rw [hatKFun, hatK_eq]

/-- Pointwise evaluation of `Ω₀(x; t, q, pHat)` for any `q, pHat, x : ℂ`. -/
noncomputable def pvOmegaZeroFun (κ : SpectralData) (t : ℂˣ) (q pHat x : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => 1 / (x - 1) ^ 2 - 1 / (x - 1) + 1 / x
    | 1, 0 => -κ.rhoV * x + pHat / (x - q) + hatKFun κ t q pHat
    | 1, 1 => (t : ℂ) / (x - 1) ^ 2 - κ.κ₁ / (x - 1) - κ.κ₀ / x - 1 / (x - q)

theorem pvOmegaZeroFun_eq_eval (κ : SpectralData) (t : ℂˣ)
    (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat x : ℂ) :
    pvOmegaZeroFun κ t q.1 pHat x = pvOmegaZeroEval κ t q pHat x := by
  ext i j; rw [pvOmegaZeroEval_def]
  fin_cases i <;> fin_cases j <;> simp [pvOmegaZeroFun, hatKFun_eq_hatK]

private theorem eq_zero_of_tendsto_simplePole {a c L L₀ : ℂ} {f g : ℂ → ℂ}
    (hf : Tendsto f (𝓝[≠] a) (𝓝 L)) (hg : Tendsto g (𝓝[≠] a) (𝓝 L₀))
    (heq : ∀ᶠ z in 𝓝[≠] a, f z = c / (z - a) + g z) : c = 0 := by
  have hsub : Tendsto (fun z ↦ (z - a) * (f z - g z)) (𝓝[≠] a) (𝓝 ((a - a) * (L - L₀))) :=
    ((continuous_id.sub continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
      (hf.sub hg)
  rw [sub_self, zero_mul] at hsub
  have hcongr : (fun z ↦ (z - a) * (f z - g z)) =ᶠ[𝓝[≠] a] fun _ ↦ c := by
    filter_upwards [heq, self_mem_nhdsWithin] with z hz hza
    rw [hz, add_sub_cancel_right, mul_div_cancel₀ _ (sub_ne_zero.mpr hza)]
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hcongr.symm) hsub

private theorem eq_zero_of_tendsto_doublePole {a c₂ c₁ L L₀ : ℂ} {f g : ℂ → ℂ}
    (hf : Tendsto f (𝓝[≠] a) (𝓝 L)) (hg : Tendsto g (𝓝[≠] a) (𝓝 L₀))
    (heq : ∀ᶠ z in 𝓝[≠] a, f z = c₂ / (z - a) ^ 2 + c₁ / (z - a) + g z) :
    c₂ = 0 ∧ c₁ = 0 := by
  have hc₂ : c₂ = 0 := by
    have hsub : Tendsto (fun z ↦ (z - a) ^ 2 * (f z - g z)) (𝓝[≠] a)
        (𝓝 ((a - a) ^ 2 * (L - L₀))) :=
      (((continuous_id.sub continuous_const).pow 2).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).mul (hf.sub hg)
    rw [sub_self, zero_pow two_ne_zero, zero_mul] at hsub
    have hcongr : (fun z ↦ (z - a) ^ 2 * (f z - g z)) =ᶠ[𝓝[≠] a] fun z ↦ c₂ + c₁ * (z - a) := by
      filter_upwards [heq, self_mem_nhdsWithin] with z hz hza
      have hne : z - a ≠ 0 := sub_ne_zero.mpr hza; rw [hz]; field_simp [hne]; ring
    have hlim : Tendsto (fun z ↦ c₂ + c₁ * (z - a)) (𝓝[≠] a) (𝓝 c₂) := by
      have hsub' : Tendsto (fun z : ℂ ↦ z - a) (𝓝[≠] a) (𝓝 (a - a)) :=
        ((continuous_id.sub continuous_const).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hsub')
    exact tendsto_nhds_unique (hlim.congr' hcongr.symm) hsub
  refine ⟨hc₂, eq_zero_of_tendsto_simplePole hf hg ?_⟩
  filter_upwards [heq] with z hz; rw [hz, hc₂, zero_div, zero_add]

private theorem eq_zero_of_tendsto_linear_cocompact {c L L₀ : ℂ} {f g : ℂ → ℂ}
    (hf : Tendsto f (cocompact ℂ) (𝓝 L)) (hg : Tendsto g (cocompact ℂ) (𝓝 L₀))
    (heq : ∀ᶠ z in cocompact ℂ, f z = c * z + g z) : c = 0 := by
  have hinv : Tendsto (fun z : ℂ ↦ z⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  have hsub : Tendsto (fun z ↦ z⁻¹ * (f z - g z)) (cocompact ℂ) (𝓝 (0 * (L - L₀))) :=
    hinv.mul (hf.sub hg)
  rw [zero_mul] at hsub
  have hne0 : ∀ᶠ z : ℂ in cocompact ℂ, z ≠ 0 :=
    Filter.mem_cocompact.mpr ⟨{0}, isCompact_singleton, fun z hz ↦ by simpa using hz⟩
  have hcongr : (fun z ↦ z⁻¹ * (f z - g z)) =ᶠ[cocompact ℂ] fun _ ↦ c := by
    filter_upwards [heq, hne0] with z hz hz0
    rw [hz, add_sub_cancel_right, ← mul_assoc, mul_comm z⁻¹ c, mul_assoc, inv_mul_cancel₀ hz0,
      mul_one]
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hcongr.symm) hsub

/-- Exact Laurent decomposition of `hatKFun κ t q (α q + β)` around `q = 0`. -/
theorem hatKFun_laurent_zero (κ : SpectralData) (t : ℂˣ) (α β : ℂ) {q : ℂ}
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    hatKFun κ t q (α * q + β) =
      β * (β + κ.κ₀) / q +
        ((α ^ 2 * q + 2 * α * β + β ^ 2 * (2 - q) + κ.κ₀ * α * (q - 1) ^ 2 +
          (κ.κ₁ * (q - 1) - (t : ℂ)) * (α * q + β)) / (q - 1) ^ 2 + κ.rhoV * q) := by
  have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  rw [hatKFun]; field_simp [hq0, hq1']; ring

private theorem hatKFun_zero_asymp (κ : SpectralData) (t : ℂˣ) (α β : ℂ) :
    ∃ g : ℂ → ℂ,
      Tendsto g (𝓝[≠] 0) (𝓝 (2 * α * β + 2 * β ^ 2 + κ.κ₀ * α - (κ.κ₁ + (t : ℂ)) * β)) ∧
      ∀ᶠ q in 𝓝[≠] (0 : ℂ), hatKFun κ t q (α * q + β) = β * (β + κ.κ₀) / q + g q := by
  let g : ℂ → ℂ := fun q ↦
    (α ^ 2 * q + 2 * α * β + β ^ 2 * (2 - q) + κ.κ₀ * α * (q - 1) ^ 2 +
      (κ.κ₁ * (q - 1) - (t : ℂ)) * (α * q + β)) / (q - 1) ^ 2 + κ.rhoV * q
  have hcont : ContinuousAt g 0 := by
    dsimp only [g]
    have hden : ((0 : ℂ) - 1) ^ 2 ≠ 0 := by norm_num
    fun_prop (disch := assumption)
  have hg0 : g 0 = 2 * α * β + 2 * β ^ 2 + κ.κ₀ * α - (κ.κ₁ + (t : ℂ)) * β := by simp [g]; ring
  refine ⟨g, hg0 ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  have hne1 : ∀ᶠ q in 𝓝[≠] (0 : ℂ), q ≠ 1 :=
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (0 : ℂ) ≠ 1))
  filter_upwards [self_mem_nhdsWithin, hne1] with q hq0 hq1
  exact hatKFun_laurent_zero κ t α β hq0 hq1

/-- **Theorem 2.2 (Case `a = 0`, `\label{confl}`).** Along `pHat(q) = α q + β`, `hatKFun` has a
finite limit as `q → 0` iff `β = 0 ∨ β = -κ₀`. -/
theorem confl_zero_tendsto_iff (κ : SpectralData) (t : ℂˣ) (α β : ℂ) :
    (∃ L : ℂ, Tendsto (fun q ↦ hatKFun κ t q (α * q + β)) (𝓝[≠] 0) (𝓝 L)) ↔
      β = 0 ∨ β = -κ.κ₀ := by
  obtain ⟨g, hg, hev⟩ := hatKFun_zero_asymp κ t α β
  refine ⟨fun ⟨L, hL⟩ ↦ ?_, fun hβ ↦ ?_⟩
  · have hres := eq_zero_of_tendsto_simplePole hL hg (by simpa only [sub_zero] using hev)
    rwa [mul_eq_zero, add_eq_zero_iff_eq_neg] at hres
  · have hres : β * (β + κ.κ₀) = 0 := by rcases hβ with rfl | rfl <;> ring
    refine ⟨_, hg.congr' ?_⟩
    filter_upwards [hev] with q hq; rw [hq, hres, zero_div, zero_add]

theorem confl_zero_tendsto_plus (κ : SpectralData) (t : ℂˣ) (α : ℂ) :
    Tendsto (fun q ↦ hatKFun κ t q (α * q)) (𝓝[≠] 0) (𝓝 (κ.κ₀ * α)) := by
  obtain ⟨g, hg, hev⟩ := hatKFun_zero_asymp κ t α 0
  rw [show 2 * α * 0 + 2 * 0 ^ 2 + κ.κ₀ * α - (κ.κ₁ + (t : ℂ)) * 0 = κ.κ₀ * α by ring] at hg
  refine hg.congr' ?_; filter_upwards [hev] with q hq; simpa using hq.symm

theorem confl_zero_tendsto_minus (κ : SpectralData) (t : ℂˣ) (α : ℂ) :
    Tendsto (fun q ↦ hatKFun κ t q (α * q - κ.κ₀)) (𝓝[≠] 0)
      (𝓝 (2 * κ.κ₀ ^ 2 + (-α + (t : ℂ) + κ.κ₁) * κ.κ₀)) := by
  obtain ⟨g, hg, hev⟩ := hatKFun_zero_asymp κ t α (-κ.κ₀)
  rw [show 2 * α * (-κ.κ₀) + 2 * (-κ.κ₀) ^ 2 + κ.κ₀ * α - (κ.κ₁ + (t : ℂ)) * (-κ.κ₀) =
    2 * κ.κ₀ ^ 2 + (-α + (t : ℂ) + κ.κ₁) * κ.κ₀ by ring] at hg
  refine hg.congr' ?_
  filter_upwards [hev] with q hq
  rw [show (-κ.κ₀) * (-κ.κ₀ + κ.κ₀) = 0 by ring, zero_div, zero_add] at hq
  simpa only [sub_eq_add_neg] using hq.symm

/-- Exact Laurent decomposition of `hatKFun κ t q (α (q - 1)² + β (q - 1) + γ)` around `q = 1`. -/
theorem hatKFun_laurent_one (κ : SpectralData) (t : ℂˣ) (α β γ : ℂ) {q : ℂ}
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    hatKFun κ t q (α * (q - 1) ^ 2 + β * (q - 1) + γ) =
      γ * (γ - (t : ℂ)) / (q - 1) ^ 2 +
        (-γ ^ 2 + (2 * β + κ.κ₁) * γ - (t : ℂ) * β) / (q - 1) +
        (((β ^ 2 + (2 * γ - (t : ℂ)) * α + (κ.κ₁ - 2 * γ) * β + γ ^ 2 + κ.κ₀ * γ) +
          (2 * α * β + (κ.κ₁ - (t : ℂ)) * α + (κ.κ₀ + κ.κ₁) * β) * (q - 1) +
          (α ^ 2 + (κ.κ₀ + κ.κ₁) * α) * (q - 1) ^ 2) / q + κ.rhoV * q) := by
  have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  rw [hatKFun]; field_simp [hq0, hq1']; ring

private theorem hatKFun_one_asymp (κ : SpectralData) (t : ℂˣ) (α β γ : ℂ) :
    ∃ g : ℂ → ℂ,
      Tendsto g (𝓝[≠] 1)
        (𝓝 (β ^ 2 + (2 * γ - (t : ℂ)) * α + (κ.κ₁ - 2 * γ) * β + γ ^ 2 + κ.κ₀ * γ + κ.rhoV)) ∧
      ∀ᶠ q in 𝓝[≠] (1 : ℂ),
        hatKFun κ t q (α * (q - 1) ^ 2 + β * (q - 1) + γ) =
          γ * (γ - (t : ℂ)) / (q - 1) ^ 2 +
            (-γ ^ 2 + (2 * β + κ.κ₁) * γ - (t : ℂ) * β) / (q - 1) + g q := by
  let g : ℂ → ℂ := fun q ↦
    ((β ^ 2 + (2 * γ - (t : ℂ)) * α + (κ.κ₁ - 2 * γ) * β + γ ^ 2 + κ.κ₀ * γ) +
      (2 * α * β + (κ.κ₁ - (t : ℂ)) * α + (κ.κ₀ + κ.κ₁) * β) * (q - 1) +
      (α ^ 2 + (κ.κ₀ + κ.κ₁) * α) * (q - 1) ^ 2) / q + κ.rhoV * q
  have hcont : ContinuousAt g 1 := by
    dsimp only [g]
    have hden : (1 : ℂ) ≠ 0 := one_ne_zero
    fun_prop (disch := assumption)
  have hg1 : g 1 = β ^ 2 + (2 * γ - (t : ℂ)) * α + (κ.κ₁ - 2 * γ) * β +
      γ ^ 2 + κ.κ₀ * γ + κ.rhoV := by simp [g]
  refine ⟨g, hg1 ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  have hne0 : ∀ᶠ q in 𝓝[≠] (1 : ℂ), q ≠ 0 :=
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (1 : ℂ) ≠ 0))
  filter_upwards [self_mem_nhdsWithin, hne0] with q hq1 hq0
  exact hatKFun_laurent_one κ t α β γ hq0 hq1

/-- **Theorem 2.2 (Case `a = 1`, `\label{confl}`).** Along `pHat(q) = α(q - 1)² + β(q - 1) + γ`,
`hatKFun` has a finite limit as `q → 1` iff `(β, γ) = (0, 0) ∨ (β, γ) = (t - κ₁, t)`. -/
theorem confl_one_tendsto_iff (κ : SpectralData) (t : ℂˣ) (α β γ : ℂ) :
    (∃ L : ℂ, Tendsto (fun q ↦ hatKFun κ t q (α * (q - 1) ^ 2 + β * (q - 1) + γ))
      (𝓝[≠] 1) (𝓝 L)) ↔
      (β = 0 ∧ γ = 0) ∨ (β = (t : ℂ) - κ.κ₁ ∧ γ = (t : ℂ)) := by
  obtain ⟨g, hg, hev⟩ := hatKFun_one_asymp κ t α β γ
  refine ⟨fun ⟨L, hL⟩ ↦ ?_, fun hbg ↦ ?_⟩
  · obtain ⟨hc₂, hc₁⟩ := eq_zero_of_tendsto_doublePole hL hg hev
    rcases mul_eq_zero.mp hc₂ with rfl | hγt
    · left
      simp only [zero_pow two_ne_zero, neg_zero, mul_zero, add_zero, zero_sub, neg_eq_zero] at hc₁
      exact ⟨(mul_eq_zero.mp hc₁).resolve_left t.ne_zero, rfl⟩
    · right; have hγ : γ = (t : ℂ) := sub_eq_zero.mp hγt; subst hγ
      exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp (show (t : ℂ) * (β - ((t : ℂ) - κ.κ₁)) = 0 by
        linear_combination hc₁)).resolve_left t.ne_zero), rfl⟩
  · have hz : γ * (γ - (t : ℂ)) = 0 ∧ -γ ^ 2 + (2 * β + κ.κ₁) * γ - (t : ℂ) * β = 0 := by
      rcases hbg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> ring
    refine ⟨_, hg.congr' ?_⟩
    filter_upwards [hev] with q hq; rw [hq, hz.1, hz.2, zero_div, zero_div, zero_add, zero_add]

theorem confl_one_tendsto_plus (κ : SpectralData) (t : ℂˣ) (α : ℂ) :
    Tendsto (fun q ↦ hatKFun κ t q (α * (q - 1) ^ 2)) (𝓝[≠] 1) (𝓝 (-(t : ℂ) * α + κ.rhoV)) := by
  obtain ⟨g, hg, hev⟩ := hatKFun_one_asymp κ t α 0 0
  rw [show 0 ^ 2 + (2 * 0 - (t : ℂ)) * α + (κ.κ₁ - 2 * 0) * 0 + 0 ^ 2 + κ.κ₀ * 0 + κ.rhoV =
    -(t : ℂ) * α + κ.rhoV by ring] at hg
  refine hg.congr' ?_; filter_upwards [hev] with q hq; simpa using hq.symm

theorem confl_one_tendsto_minus (κ : SpectralData) (t : ℂˣ) (α : ℂ) :
    Tendsto (fun q ↦ hatKFun κ t q (α * (q - 1) ^ 2 + ((t : ℂ) - κ.κ₁) * (q - 1) + (t : ℂ)))
      (𝓝[≠] 1) (𝓝 ((t : ℂ) * α + (κ.κ₀ + κ.κ₁) * (t : ℂ) + κ.rhoV)) := by
  obtain ⟨g, hg, hev⟩ := hatKFun_one_asymp κ t α ((t : ℂ) - κ.κ₁) (t : ℂ)
  rw [show ((t : ℂ) - κ.κ₁) ^ 2 + (2 * (t : ℂ) - (t : ℂ)) * α +
      (κ.κ₁ - 2 * (t : ℂ)) * ((t : ℂ) - κ.κ₁) + (t : ℂ) ^ 2 + κ.κ₀ * (t : ℂ) + κ.rhoV =
    (t : ℂ) * α + (κ.κ₀ + κ.κ₁) * (t : ℂ) + κ.rhoV by ring] at hg
  refine hg.congr' ?_; filter_upwards [hev] with q hq
  rw [show (t : ℂ) * ((t : ℂ) - (t : ℂ)) = 0 by ring,
    show -(t : ℂ) ^ 2 + (2 * ((t : ℂ) - κ.κ₁) + κ.κ₁) * (t : ℂ) -
      (t : ℂ) * ((t : ℂ) - κ.κ₁) = 0 by ring, zero_div, zero_div, zero_add, zero_add] at hq
  exact hq.symm

/-- **Erratum counterexample (`main.tex` lines 699–700)**: at `(-κ₁, t)`, `Res_{q=1} hatK = -t² ≠ 0`
and `hatKFun` has no finite limit as `q → 1`. -/
theorem confl_one_paper_typo_counterexample (κ : SpectralData) (t : ℂˣ) (α : ℂ) :
    (-(t : ℂ) ^ 2 + (2 * (-κ.κ₁) + κ.κ₁) * (t : ℂ) - (t : ℂ) * (-κ.κ₁) = -(t : ℂ) ^ 2) ∧
    -(t : ℂ) ^ 2 ≠ 0 ∧
    ¬ ∃ L : ℂ, Tendsto (fun q ↦ hatKFun κ t q (α * (q - 1) ^ 2 + (-κ.κ₁) * (q - 1) + (t : ℂ)))
      (𝓝[≠] 1) (𝓝 L) := by
  refine ⟨by ring, neg_ne_zero.mpr (pow_ne_zero 2 t.ne_zero), ?_⟩
  rw [confl_one_tendsto_iff]
  rintro (⟨-, h0⟩ | ⟨hβ, -⟩)
  · exact t.ne_zero h0
  · exact t.ne_zero (by linear_combination -hβ)

/-- Asymptotic decomposition of `(pvOmegaZeroFun κ t q (β q² + α q + γ) x) 1 0` as `q → ∞`. -/
theorem pvOmegaZeroFun_one_zero_asymp_infty (κ : SpectralData) (t : ℂˣ) (α β γ x : ℂ) :
    let c₁ : ℂ := β ^ 2 + (κ.κ₀ + κ.κ₁ - 1) * β + κ.rhoV
    let L₀ : ℂ := -(κ.rhoV + β) * x + 2 * (β ^ 2 + (κ.κ₀ + κ.κ₁) * β) +
      (2 * β + κ.κ₀ + κ.κ₁ - 1) * α - (2 * κ.κ₀ + κ.κ₁ + (t : ℂ)) * β
    ∃ g : ℂ → ℂ, Tendsto g (cocompact ℂ) (𝓝 L₀) ∧
      ∀ᶠ q in cocompact ℂ,
        pvOmegaZeroFun κ t q (β * q ^ 2 + α * q + γ) x 1 0 = c₁ * q + g q := by
  intro c₁ L₀
  let d₃ : ℂ := 2 * (β ^ 2 + (κ.κ₀ + κ.κ₁) * β) + (2 * β + κ.κ₀ + κ.κ₁) * α -
    (2 * κ.κ₀ + κ.κ₁ + (t : ℂ)) * β
  let d₂ : ℂ := α ^ 2 + 2 * β * γ - (β ^ 2 + (κ.κ₀ + κ.κ₁) * β) +
    (κ.κ₀ + κ.κ₁) * γ - (2 * κ.κ₀ + κ.κ₁ + (t : ℂ)) * α + κ.κ₀ * β
  let d₁ : ℂ := 2 * α * γ - (2 * κ.κ₀ + κ.κ₁ + (t : ℂ)) * γ + κ.κ₀ * α
  let d₀ : ℂ := γ ^ 2 + κ.κ₀ * γ
  let g : ℂ → ℂ := fun q ↦
    -κ.rhoV * x + ((α + β * x) + γ * q⁻¹) / (x * q⁻¹ - 1) +
      (d₃ + d₂ * q⁻¹ + d₁ * q⁻¹ ^ 2 + d₀ * q⁻¹ ^ 3) / (1 - q⁻¹) ^ 2
  refine ⟨g, ?_, ?_⟩
  · have hinv : Tendsto (fun q : ℂ ↦ q⁻¹) (cocompact ℂ) (𝓝 0) := by
      rw [← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_cobounded
    let h : ℂ → ℂ := fun w ↦
      -κ.rhoV * x + ((α + β * x) + γ * w) / (x * w - 1) +
        (d₃ + d₂ * w + d₁ * w ^ 2 + d₀ * w ^ 3) / (1 - w) ^ 2
    have hcont : ContinuousAt h 0 := by
      dsimp only [h]
      have h1 : x * (0 : ℂ) - 1 ≠ 0 := by norm_num
      have h2 : (1 - (0 : ℂ)) ^ 2 ≠ 0 := by norm_num
      fun_prop (disch := assumption)
    have hh0 : h 0 = L₀ := by
      simp only [h, L₀, d₃, mul_zero, add_zero, zero_sub, zero_pow two_ne_zero,
        zero_pow (by norm_num : 3 ≠ 0), sub_zero, one_pow, div_one, div_neg]; ring
    exact hh0 ▸ (hcont.tendsto.comp hinv)
  · have hcomp : IsCompact ({0, 1, x} : Set ℂ) :=
      (isCompact_singleton.insert 1).insert 0
    filter_upwards [Filter.mem_cocompact.mpr ⟨{0, 1, x}, hcomp, Subset.rfl⟩] with q hq
    have hq0 : q ≠ 0 := fun h ↦ hq (Or.inl h)
    have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ hq (Or.inr (Or.inl h)))
    have hxq : x - q ≠ 0 := sub_ne_zero.mpr (fun h ↦ hq (Or.inr (Or.inr h.symm)))
    have h1q : (1 : ℂ) - q⁻¹ ≠ 0 := fun h ↦ hq1 (by field_simp [hq0] at h; linear_combination h)
    have hxq' : x * q⁻¹ - 1 ≠ 0 := fun h ↦ hxq (by field_simp [hq0] at h; linear_combination h)
    simp only [pvOmegaZeroFun, Matrix.of_apply, hatKFun, g, c₁, d₃, d₂, d₁, d₀]
    field_simp [hq0, hq1, hxq, h1q, hxq']; ring

/-- **Theorem 2.2 (Case `a = ∞`, `\label{confl}`).** Along `pHat(q) = β q² + α q + γ`,
`(pvOmegaZeroFun 1 0)` has a finite limit as `q → ∞` iff `β = β_+ ∨ β = β_-`. -/
theorem confl_infty_tendsto_iff (κ : SpectralData) (t : ℂˣ) (α β γ x : ℂ) :
    (∃ L : ℂ, Tendsto (fun q ↦ pvOmegaZeroFun κ t q (β * q ^ 2 + α * q + γ) x 1 0)
      (cocompact ℂ) (𝓝 L)) ↔
      β = inftyBranchPlus κ ∨ β = inftyBranchMinus κ := by
  obtain ⟨g, hg, hev⟩ := pvOmegaZeroFun_one_zero_asymp_infty κ t α β γ x
  refine ⟨fun ⟨L, hL⟩ ↦ (pvOmegaZero_res_infty_eigen κ β).2.mp
    (eq_zero_of_tendsto_linear_cocompact hL hg hev), fun hβ ↦ ?_⟩
  have hc₁ := (pvOmegaZero_res_infty_eigen κ β).2.mpr hβ
  refine ⟨_, hg.congr' ?_⟩; filter_upwards [hev] with q hq; rw [hq, hc₁, zero_mul, zero_add]

theorem confl_infty_tendsto_plus (κ : SpectralData) (t : ℂˣ) (α γ x : ℂ) :
    Tendsto (fun q ↦ pvOmegaZeroFun κ t q (inftyBranchPlus κ * q ^ 2 + α * q + γ) x 1 0)
      (cocompact ℂ)
      (𝓝 (-(κ.rhoV + inftyBranchPlus κ) * x + κ.κInf * α - 2 * κ.rhoV +
        (2 - 2 * κ.κ₀ - κ.κ₁ - (t : ℂ)) * inftyBranchPlus κ)) := by
  obtain ⟨g, hg, hev⟩ := pvOmegaZeroFun_one_zero_asymp_infty κ t α (inftyBranchPlus κ) γ x
  have hc₁ := (pvOmegaZero_res_infty_eigen κ (inftyBranchPlus κ)).2.mpr (Or.inl rfl)
  have hlin : 2 * inftyBranchPlus κ + κ.κ₀ + κ.κ₁ - 1 = κ.κInf := by
    rw [inftyBranchPlus]; ring
  have hlim : -(κ.rhoV + inftyBranchPlus κ) * x +
      2 * (inftyBranchPlus κ ^ 2 + (κ.κ₀ + κ.κ₁) * inftyBranchPlus κ) +
      (2 * inftyBranchPlus κ + κ.κ₀ + κ.κ₁ - 1) * α -
      (2 * κ.κ₀ + κ.κ₁ + (t : ℂ)) * inftyBranchPlus κ =
      -(κ.rhoV + inftyBranchPlus κ) * x + κ.κInf * α - 2 * κ.rhoV +
        (2 - 2 * κ.κ₀ - κ.κ₁ - (t : ℂ)) * inftyBranchPlus κ := by
    linear_combination 2 * hc₁ + α * hlin
  rw [hlim] at hg
  refine hg.congr' ?_; filter_upwards [hev] with q hq; rw [hq, hc₁, zero_mul, zero_add]

theorem confl_infty_tendsto_minus (κ : SpectralData) (t : ℂˣ) (α γ x : ℂ) :
    Tendsto (fun q ↦ pvOmegaZeroFun κ t q (inftyBranchMinus κ * q ^ 2 + α * q + γ) x 1 0)
      (cocompact ℂ)
      (𝓝 (-(κ.rhoV + inftyBranchMinus κ) * x - κ.κInf * α - 2 * κ.rhoV +
        (2 - 2 * κ.κ₀ - κ.κ₁ - (t : ℂ)) * inftyBranchMinus κ)) := by
  obtain ⟨g, hg, hev⟩ := pvOmegaZeroFun_one_zero_asymp_infty κ t α (inftyBranchMinus κ) γ x
  have hc₁ := (pvOmegaZero_res_infty_eigen κ (inftyBranchMinus κ)).2.mpr (Or.inr rfl)
  have hlin : 2 * inftyBranchMinus κ + κ.κ₀ + κ.κ₁ - 1 = -κ.κInf := by
    rw [inftyBranchMinus]; ring
  have hlim : -(κ.rhoV + inftyBranchMinus κ) * x +
      2 * (inftyBranchMinus κ ^ 2 + (κ.κ₀ + κ.κ₁) * inftyBranchMinus κ) +
      (2 * inftyBranchMinus κ + κ.κ₀ + κ.κ₁ - 1) * α -
      (2 * κ.κ₀ + κ.κ₁ + (t : ℂ)) * inftyBranchMinus κ =
      -(κ.rhoV + inftyBranchMinus κ) * x - κ.κInf * α - 2 * κ.rhoV +
        (2 - 2 * κ.κ₀ - κ.κ₁ - (t : ℂ)) * inftyBranchMinus κ := by
    linear_combination 2 * hc₁ + α * hlin
  rw [hlim] at hg
  refine hg.congr' ?_; filter_upwards [hev] with q hq; rw [hq, hc₁, zero_mul, zero_add]

end ConfluenceAndModuli

end Papers.arxiv_2511_04561
