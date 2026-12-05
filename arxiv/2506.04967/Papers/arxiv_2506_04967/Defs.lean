module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudianor O. Alves, Rui Ding, Chao Ji,
   "Existence and multiplicity of normalized solutions for the generalized
   Kadomtsev-Petviashvili equation in $\mathbb{R}^2$", arXiv:2506.04967,
   https://arxiv.org/abs/2506.04967. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.PlanarAnisotropicEmbedding.BubbleSplitting
public import PaperLib.Analysis.Sobolev.PlanarAnisotropicEmbedding.CombinedFunctional
public import PaperLib.Analysis.Sobolev.PlanarAnisotropicEmbedding.Scaling
public import PaperLib.Analysis.Variational.SphereMinimax

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Functional Setting and Gagliardo--Nirenberg Inequality (`arXiv:2506.04967v1`, Section 2)

Formalizes the functional setting of Section 2 of Alves, Ding, and Ji
(`arXiv:2506.04967v1`) on the canonical planar anisotropic Kadomtsev--Petviashvili Hilbert space
`TauCeti.PlanarKPEnergy`:

* Homogeneous norm `homoNorm` (`\eqref{Norma0}`) and $L^2$-constraint sphere `sphere` (`S(a)`).
* Pure-power and combined-power nonlinearities and energy functionals (`powerNonlin`,
  `powerEnergy`, `combinedNonlin`, `combinedEnergy`).
* Weak stationary solutions (`IsWeakSolution`), normalized solutions (`IsNormalizedSolution`),
  constrained tangent space and restricted Fr\'echet derivative (`sphereTangent`, `sphereDeriv`,
  `sphereMultiplier`), constrained Palais--Smale sequences (`IsSpherePSSeq`), and normalized
  ground state solutions (`IsNormalizedGroundState`).
* Homogeneous $L^6(\mathbb{R}^2)$ Sobolev constant `sobolevConst` (`\eqref{S}`) and **Lemma 2.1**
  (`\label{L1}`, `\eqref{Gagliardo}`): the KP Gagliardo--Nirenberg inequality (`gnBeta`, `gnConst`,
  `gagliardo_nirenberg`).
-/

public section

noncomputable section

namespace Papers.arxiv_2506_04967

open Filter MeasureTheory Metric Set PlanarKP TauCeti TauCeti.PlanarKPEnergy Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Real

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-! ### Homogeneous seminorm and $L^2$-constraint sphere $S(a)$ -/

/-- The homogeneous anisotropic KP norm `‖u‖₀ = (∫ (|u_x|² + |D_x⁻¹ u_y|²))^{1/2}`
(`\eqref{Norma0}`, line 343). -/
def homoNorm (u : PlanarKPEnergy) : ℝ :=
  Real.sqrt (homoNormSq u)

/-- Definitional unfolding lemma for `homoNorm`. -/
theorem homoNorm_def (u : PlanarKPEnergy) : homoNorm u = Real.sqrt (homoNormSq u) := by rfl

/-- `homoNorm` vanishes at `0`. -/
@[simp] theorem homoNorm_zero : homoNorm 0 = 0 := by
  simp [homoNorm_def]

/-- Nonnegativity of `homoNorm u`. -/
theorem homoNorm_nonneg (u : PlanarKPEnergy) : 0 ≤ homoNorm u :=
  Real.sqrt_nonneg _

/-- Squaring `homoNorm u` recovers `homoNormSq u`. -/
@[simp] theorem sq_homoNorm (u : PlanarKPEnergy) : homoNorm u ^ 2 = homoNormSq u :=
  Real.sq_sqrt (homoNormSq_nonneg u)

/-- Real-power square `(homoNorm u) ^ (2 : ℝ)` equals `homoNormSq u`. -/
theorem homoNorm_rpow_two (u : PlanarKPEnergy) : homoNorm u ^ (2 : ℝ) = homoNormSq u := by
  rw [Real.rpow_two, sq_homoNorm]

/-- Strict positivity of `homoNorm u` for nonzero `u : PlanarKPEnergy`. -/
theorem homoNorm_pos_of_ne_zero {u : PlanarKPEnergy} (hu : u ≠ 0) : 0 < homoNorm u :=
  Real.sqrt_pos_of_pos (homoNormSq_pos_of_ne_zero hu)

/-- `homoNorm u = 0` if and only if `u = 0`. -/
@[simp] theorem homoNorm_eq_zero_iff (u : PlanarKPEnergy) : homoNorm u = 0 ↔ u = 0 := by
  rw [homoNorm_def, Real.sqrt_eq_zero (homoNormSq_nonneg u), homoNormSq_eq_zero_iff]

/-- Scalar-multiplication homogeneity `homoNorm (c • u) = |c| * homoNorm u`. -/
theorem homoNorm_smul (c : ℝ) (u : PlanarKPEnergy) : homoNorm (c • u) = |c| * homoNorm u := by
  rw [homoNorm_def, homoNorm_def, homoNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Negation invariance of `homoNorm`. -/
@[simp] theorem homoNorm_neg (u : PlanarKPEnergy) : homoNorm (-u) = homoNorm u := by
  simpa using homoNorm_smul (-1) u

/-- Spatial translation invariance of `homoNorm`. -/
@[simp] theorem homoNorm_translate (z : E₂) (u : PlanarKPEnergy) :
    homoNorm (translate z u) = homoNorm u := by
  rw [homoNorm_def, homoNorm_def, homoNormSq_translate]

/-- Anisotropic scaling covariance `homoNorm (kpScale u t) = exp (2 / 3 * t) * homoNorm u`. -/
theorem homoNorm_kpScale (u : PlanarKPEnergy) (t : ℝ) :
    homoNorm (kpScale u t) = Real.exp (2 / 3 * t) * homoNorm u := by
  rw [homoNorm_def, homoNorm_def, homoNormSq_kpScale, Real.sqrt_mul (Real.exp_pos _).le]
  congr 1
  exact (Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le).mpr <| by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

/-- Continuity of `homoNorm` on `PlanarKPEnergy`. -/
theorem continuous_homoNorm : Continuous homoNorm :=
  Real.continuous_sqrt.comp continuous_homoNormSq

/-- Norm decomposition `‖u‖ ^ 2 = ‖u.val‖ ^ 2 + homoNorm u ^ 2` (`\eqref{Norma}`). -/
theorem norm_sq_eq_val_sq_add_homoNorm_sq (u : PlanarKPEnergy) :
    ‖u‖ ^ 2 = ‖u.val‖ ^ 2 + homoNorm u ^ 2 := by
  rw [sq_homoNorm, norm_sq_eq_val_add_homoNormSq]

/-- Identity `∫_{ℝ²} |u|² = ‖u.val‖²` for `u : PlanarKPEnergy`. -/
theorem integral_abs_rpow_two_val (u : PlanarKPEnergy) :
    (∫ z : E₂, |u.val z| ^ (2 : ℝ)) = ‖u.val‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [Real.rpow_two, sq_abs, RCLike.inner_apply, conj_trivial, sq]

/-- The prescribed-$L^2$-norm sphere `S(a) = {u ∈ X : ∫_{ℝ²} |u|² dx dy = a²}` (line 199). -/
def sphere (a : ℝ) : Set PlanarKPEnergy :=
  {u : PlanarKPEnergy | (∫ z : E₂, |u.val z| ^ (2 : ℝ)) = a ^ 2}

/-- Definitional unfolding lemma for `sphere`. -/
theorem sphere_def (a : ℝ) :
    sphere a = {u : PlanarKPEnergy | (∫ z : E₂, |u.val z| ^ (2 : ℝ)) = a ^ 2} := by rfl

/-- Membership characterization for `sphere a`. -/
@[simp] theorem mem_sphere_iff {a : ℝ} {u : PlanarKPEnergy} :
    u ∈ sphere a ↔ (∫ z : E₂, |u.val z| ^ (2 : ℝ)) = a ^ 2 := by rfl

/-- Membership in `sphere a` in terms of `‖u.val‖ ^ 2 = a ^ 2`. -/
theorem mem_sphere_iff_norm_val_sq {a : ℝ} {u : PlanarKPEnergy} :
    u ∈ sphere a ↔ ‖u.val‖ ^ 2 = a ^ 2 := by
  rw [mem_sphere_iff, integral_abs_rpow_two_val]

/-- For `0 ≤ a`, `u ∈ sphere a` if and only if `‖u.val‖ = a`. -/
theorem mem_sphere_iff_norm_val {a : ℝ} (ha : 0 ≤ a) {u : PlanarKPEnergy} :
    u ∈ sphere a ↔ ‖u.val‖ = a := by
  rw [mem_sphere_iff_norm_val_sq]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg u.val], fun h ↦ by rw [h]⟩

/-- Every `u ∈ sphere a` (`0 ≤ a`) has `‖u.val‖ = a`. -/
theorem norm_val_of_mem_sphere {a : ℝ} (ha : 0 ≤ a) {u : PlanarKPEnergy} (hu : u ∈ sphere a) :
    ‖u.val‖ = a :=
  (mem_sphere_iff_norm_val ha).mp hu

/-- Identification of `sphere a` (`0 ≤ a`) with `Variational.linearSphere valCLM a`. -/
theorem sphere_eq_linearSphere {a : ℝ} (ha : 0 ≤ a) :
    sphere a = Variational.linearSphere valCLM a := by
  ext u
  rw [mem_sphere_iff_norm_val ha, Variational.mem_linearSphere_iff, valCLM_apply]

/-- `sphere a` is closed in `PlanarKPEnergy`. -/
theorem isClosed_sphere (a : ℝ) : IsClosed (sphere a) := by
  have heq : sphere a = {u : PlanarKPEnergy | ‖valCLM u‖ ^ 2 = a ^ 2} := by
    ext u
    rw [mem_sphere_iff_norm_val_sq, mem_ofPred_eq, valCLM_apply]
  rw [heq]
  exact isClosed_eq ((valCLM.continuous.norm).pow 2) continuous_const

/-- For `0 < a`, every element of `sphere a` is nonzero. -/
theorem ne_zero_of_mem_sphere {a : ℝ} (ha : 0 < a) {u : PlanarKPEnergy} (hu : u ∈ sphere a) :
    u ≠ 0 := by
  intro rfl
  have h0 := norm_val_of_mem_sphere ha.le hu
  rw [val_zero, norm_zero] at h0
  exact ha.ne h0

/-- For `0 < a`, every element of `sphere a` has `u.val ≠ 0`. -/
theorem val_ne_zero_of_mem_sphere {a : ℝ} (ha : 0 < a) {u : PlanarKPEnergy} (hu : u ∈ sphere a) :
    u.val ≠ 0 := by
  intro h0
  have hn := norm_val_of_mem_sphere ha.le hu
  rw [h0, norm_zero] at hn
  exact ha.ne hn

/-- Nonemptiness of `sphere a` for `0 < a`. -/
theorem sphere_nonempty {a : ℝ} (ha : 0 < a) : (sphere a).Nonempty := by
  obtain ⟨u₀, _, hval_pos, _⟩ := exists_nonzero_ofCompactSupport
  refine ⟨(a / ‖u₀.val‖) • u₀, ?_⟩
  rw [mem_sphere_iff_norm_val ha.le, val_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos ha hval_pos), div_mul_cancel₀ _ hval_pos.ne']

/-- Anisotropic scaling `kpScale` preserves `sphere a` (`\eqref{CONV0}`). -/
theorem kpScale_mem_sphere {a : ℝ} {u : PlanarKPEnergy} (hu : u ∈ sphere a) (t : ℝ) :
    kpScale u t ∈ sphere a := by
  rw [mem_sphere_iff_norm_val_sq] at hu ⊢
  rw [norm_kpScale_val, hu]

/-- Spatial translation `translate z` preserves `sphere a`. -/
theorem translate_mem_sphere {a : ℝ} {u : PlanarKPEnergy} (hu : u ∈ sphere a) (z : E₂) :
    translate z u ∈ sphere a := by
  rw [mem_sphere_iff_norm_val_sq] at hu ⊢
  rw [norm_val_translate, hu]

/-! ### Nonlinearities, energy functionals, and weak/normalized solutions -/

/-- Pure-power nonlinearity `f(t) = |t| ^ (q - 2) * t` (Theorems 1.1--1.3). -/
def powerNonlin (q t : ℝ) : ℝ :=
  |t| ^ (q - 2) * t

/-- Definitional unfolding lemma for `powerNonlin`. -/
theorem powerNonlin_def (q t : ℝ) : powerNonlin q t = |t| ^ (q - 2) * t := by rfl

/-- `powerNonlin q 0 = 0`. -/
@[simp] theorem powerNonlin_zero (q : ℝ) : powerNonlin q 0 = 0 := by
  simp [powerNonlin_def]

/-- Bridge identifying `powerNonlin q` with `kpCombinedNonlin 1 0 q q`. -/
theorem powerNonlin_eq_kpCombinedNonlin (q : ℝ) :
    powerNonlin q = kpCombinedNonlin 1 0 q q := by
  ext t; simp [powerNonlin_def, kpCombinedNonlin_def]

/-- Pure-power energy functional `J(u) = (1 / 2) * ‖u‖₀² - (1 / q) * ∫ |u|^q`
(lines 359, 577). -/
def powerEnergy (q : ℝ) (u : PlanarKPEnergy) : ℝ :=
  (1 / 2 : ℝ) * homoNormSq u - (1 / q) * ∫ z : E₂, |u.val z| ^ q

/-- Definitional unfolding lemma for `powerEnergy`. -/
theorem powerEnergy_def (q : ℝ) (u : PlanarKPEnergy) :
    powerEnergy q u = (1 / 2 : ℝ) * homoNormSq u - (1 / q) * ∫ z : E₂, |u.val z| ^ q := by rfl

/-- `powerEnergy q 0 = 0` for `0 < q`. -/
@[simp] theorem powerEnergy_zero {q : ℝ} (hq : 0 < q) : powerEnergy q 0 = 0 := by
  simp [powerEnergy_def, Real.zero_rpow hq.ne']

/-- Bridge identifying `powerEnergy q` (`2 < q < 6`) with `kpCombinedFunctional 1 0 q q`. -/
theorem powerEnergy_eq_kpCombinedFunctional {q : ℝ} (hq2 : 2 < q) (hq6 : q < 6) :
    powerEnergy q = kpCombinedFunctional 1 0 q q := by
  ext u
  rw [powerEnergy_def, kpCombinedFunctional_def,
    (integrable_kpCombinedPotential (c₁ := 1) (c₂ := 0) hq2 le_rfl hq6 u).2]
  ring

/-- Spatial translation invariance of `powerEnergy q`. -/
theorem powerEnergy_translate (q : ℝ) (z : E₂) (u : PlanarKPEnergy) :
    powerEnergy q (translate z u) = powerEnergy q u := by
  rw [powerEnergy_def, powerEnergy_def, homoNormSq_translate, integral_abs_rpow_translate]

/-- Anisotropic scaling formula for `powerEnergy q (kpScale u t)` (`2 ≤ q ≤ 6`, line 573). -/
theorem powerEnergy_kpScale {q : ℝ} (hq2 : 2 ≤ q) (hq6 : q ≤ 6) (u : PlanarKPEnergy) (t : ℝ) :
    powerEnergy q (kpScale u t) =
      (1 / 2 : ℝ) * Real.exp (4 / 3 * t) * homoNormSq u -
        (1 / q) * Real.exp ((q - 2) * t) * ∫ z : E₂, |u.val z| ^ q := by
  rw [powerEnergy_def, homoNormSq_kpScale, integral_abs_rpow_kpScale hq2 hq6 u t]
  ring

/-- Combined-power nonlinearity `f(t) = μ * |t| ^ (q - 2) * t + |t| ^ (p - 2) * t`
(Theorem 1.4, line 305). -/
def combinedNonlin (μ q p t : ℝ) : ℝ :=
  μ * |t| ^ (q - 2) * t + |t| ^ (p - 2) * t

/-- Definitional unfolding lemma for `combinedNonlin`. -/
theorem combinedNonlin_def (μ q p t : ℝ) :
    combinedNonlin μ q p t = μ * |t| ^ (q - 2) * t + |t| ^ (p - 2) * t := by rfl

/-- `combinedNonlin μ q p 0 = 0`. -/
@[simp] theorem combinedNonlin_zero (μ q p : ℝ) : combinedNonlin μ q p 0 = 0 := by
  simp [combinedNonlin_def]

/-- Bridge identifying `combinedNonlin μ q p` with `kpCombinedNonlin μ 1 q p`. -/
theorem combinedNonlin_eq_kpCombinedNonlin (μ q p : ℝ) :
    combinedNonlin μ q p = kpCombinedNonlin μ 1 q p := by
  ext t; simp [combinedNonlin_def, kpCombinedNonlin_def, mul_assoc]

/-- Combined-power energy functional
`J_μ(u) = (1 / 2) * ‖u‖₀² - (μ / q) * ∫ |u|^q - (1 / p) * ∫ |u|^p` (line 989). -/
def combinedEnergy (μ q p : ℝ) (u : PlanarKPEnergy) : ℝ :=
  (1 / 2 : ℝ) * homoNormSq u -
    (μ / q) * (∫ z : E₂, |u.val z| ^ q) -
    (1 / p) * ∫ z : E₂, |u.val z| ^ p

/-- Definitional unfolding lemma for `combinedEnergy`. -/
theorem combinedEnergy_def (μ q p : ℝ) (u : PlanarKPEnergy) :
    combinedEnergy μ q p u =
      (1 / 2 : ℝ) * homoNormSq u -
        (μ / q) * (∫ z : E₂, |u.val z| ^ q) -
        (1 / p) * ∫ z : E₂, |u.val z| ^ p := by rfl

/-- `combinedEnergy μ q p 0 = 0` for `0 < q` and `0 < p`. -/
@[simp] theorem combinedEnergy_zero (μ : ℝ) {q p : ℝ} (hq : 0 < q) (hp : 0 < p) :
    combinedEnergy μ q p 0 = 0 := by
  simp [combinedEnergy_def, Real.zero_rpow hq.ne', Real.zero_rpow hp.ne']

/-- Bridge identifying `combinedEnergy μ q p` (`2 < q ≤ p < 6`) with
`kpCombinedFunctional μ 1 q p`. -/
theorem combinedEnergy_eq_kpCombinedFunctional (μ : ℝ) {q p : ℝ} (hq : 2 < q) (hqp : q ≤ p)
    (hp : p < 6) :
    combinedEnergy μ q p = kpCombinedFunctional μ 1 q p := by
  ext u
  rw [combinedEnergy_def, kpCombinedFunctional_def,
    (integrable_kpCombinedPotential (c₁ := μ) (c₂ := 1) hq hqp hp u).2]
  ring

/-- Spatial translation invariance of `combinedEnergy μ q p`. -/
theorem combinedEnergy_translate (μ q p : ℝ) (z : E₂) (u : PlanarKPEnergy) :
    combinedEnergy μ q p (translate z u) = combinedEnergy μ q p u := by
  rw [combinedEnergy_def, combinedEnergy_def, homoNormSq_translate,
    integral_abs_rpow_translate, integral_abs_rpow_translate]

/-- Anisotropic scaling formula for `combinedEnergy μ q p (kpScale u t)` (line 1139). -/
theorem combinedEnergy_kpScale (μ : ℝ) {q p : ℝ} (hq : 2 ≤ q) (hqp : q ≤ p) (hp : p ≤ 6)
    (u : PlanarKPEnergy) (t : ℝ) :
    combinedEnergy μ q p (kpScale u t) =
      (1 / 2 : ℝ) * Real.exp (4 / 3 * t) * homoNormSq u -
        (μ / q) * Real.exp ((q - 2) * t) * (∫ z : E₂, |u.val z| ^ q) -
        (1 / p) * Real.exp ((p - 2) * t) * ∫ z : E₂, |u.val z| ^ p := by
  rw [combinedEnergy_def, homoNormSq_kpScale,
    integral_abs_rpow_kpScale hq (hqp.trans hp) u t,
    integral_abs_rpow_kpScale (hq.trans hqp) hp u t]
  ring

/-- Weak stationary solution of `(-u_{xx} + D_x⁻² u_{yy} + λ u - f(u))_x = 0` in `X`
(Section 2, line 351):
`⟨u, φ⟩₀ - λ ∫ u φ - ∫ f(u) φ = 0` for all `φ ∈ X`. -/
def IsWeakSolution (f : ℝ → ℝ) (u : PlanarKPEnergy) (lam : ℝ) : Prop :=
  ∀ φ : PlanarKPEnergy,
    homoInner u φ - lam * (∫ z : E₂, u.val z * φ.val z) - ∫ z : E₂, f (u.val z) * φ.val z = 0

/-- Definitional unfolding equivalence for `IsWeakSolution`. -/
theorem isWeakSolution_def (f : ℝ → ℝ) (u : PlanarKPEnergy) (lam : ℝ) :
    IsWeakSolution f u lam ↔
      ∀ φ : PlanarKPEnergy,
        homoInner u φ - lam * (∫ z : E₂, u.val z * φ.val z) -
          ∫ z : E₂, f (u.val z) * φ.val z = 0 := by rfl

/-- Identity `∫_{ℝ²} u φ = ⟪u.val, φ.val⟫_ℝ`. -/
theorem integral_val_mul_val (u φ : PlanarKPEnergy) :
    (∫ z : E₂, u.val z * φ.val z) = ⟪u.val, φ.val⟫_ℝ := by
  rw [L2.inner_def]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp [mul_comm]

/-- `IsWeakSolution` written with `L²` inner product `⟪u.val, φ.val⟫_ℝ`. -/
theorem isWeakSolution_iff_inner (f : ℝ → ℝ) (u : PlanarKPEnergy) (lam : ℝ) :
    IsWeakSolution f u lam ↔
      ∀ φ : PlanarKPEnergy,
        homoInner u φ - lam * ⟪u.val, φ.val⟫_ℝ - ∫ z : E₂, f (u.val z) * φ.val z = 0 := by
  simp_rw [isWeakSolution_def, integral_val_mul_val]

/-- `IsWeakSolution` written in component `dx` and `antiderivDy` inner products, matching
`PlanarKP.pohozaev_identity_of_weak`. -/
theorem isWeakSolution_iff_dx_antiderivDy (f : ℝ → ℝ) (u : PlanarKPEnergy) (lam : ℝ) :
    IsWeakSolution f u lam ↔
      ∀ φ : PlanarKPEnergy,
        ⟪u.dx, φ.dx⟫_ℝ + ⟪u.antiderivDy, φ.antiderivDy⟫_ℝ - lam * ⟪u.val, φ.val⟫_ℝ -
          ∫ z : E₂, f (u.val z) * φ.val z = 0 := by
  simp_rw [isWeakSolution_iff_inner, homoInner_def]

/-- Normalized weak solution `(u, λ) ∈ S(a) × ℝ` of problem `\eqref{Equation}`
(lines 146--151, 349--352). -/
def IsNormalizedSolution (f : ℝ → ℝ) (a : ℝ) (u : PlanarKPEnergy) (lam : ℝ) : Prop :=
  u ∈ sphere a ∧ IsWeakSolution f u lam

/-- Equivalence unfolding `IsNormalizedSolution`. -/
@[simp] theorem isNormalizedSolution_iff (f : ℝ → ℝ) (a : ℝ) (u : PlanarKPEnergy) (lam : ℝ) :
    IsNormalizedSolution f a u lam ↔ u ∈ sphere a ∧ IsWeakSolution f u lam := by rfl

/-! ### Tangent space of $S(a)$, restricted derivative, Palais--Smale sequences, ground states -/

/-- Tangent subspace `T_u S(a) = {v ∈ X : ⟨u, v⟩_{L²} = 0}` at `u : PlanarKPEnergy`. -/
def sphereTangent (u : PlanarKPEnergy) : Submodule ℝ PlanarKPEnergy :=
  LinearMap.ker (kpValDual u : PlanarKPEnergy →ₗ[ℝ] ℝ)

/-- Definitional unfolding lemma for `sphereTangent`. -/
theorem sphereTangent_def (u : PlanarKPEnergy) :
    sphereTangent u = LinearMap.ker (kpValDual u : PlanarKPEnergy →ₗ[ℝ] ℝ) := by rfl

/-- Membership in `sphereTangent u` is `L²`-orthogonality `⟪u.val, v.val⟫_ℝ = 0`. -/
@[simp] theorem mem_sphereTangent_iff {u v : PlanarKPEnergy} :
    v ∈ sphereTangent u ↔ ⟪u.val, v.val⟫_ℝ = 0 := by
  rw [sphereTangent_def, LinearMap.mem_ker]
  change kpValDual u v = 0 ↔ _
  rw [kpValDual_apply]

/-- Restricted Fr\'echet derivative `(J|_{S(a)})'(u)` on `T_u S(a)` (line 355). -/
def sphereDeriv (J : PlanarKPEnergy → ℝ) (u : PlanarKPEnergy) : sphereTangent u →L[ℝ] ℝ :=
  (fderiv ℝ J u).comp (sphereTangent u).subtypeL

/-- Definitional unfolding lemma for `sphereDeriv`. -/
theorem sphereDeriv_def (J : PlanarKPEnergy → ℝ) (u : PlanarKPEnergy) :
    sphereDeriv J u = (fderiv ℝ J u).comp (sphereTangent u).subtypeL := by rfl

/-- Evaluation of `sphereDeriv J u` on `v : sphereTangent u`. -/
@[simp] theorem sphereDeriv_apply (J : PlanarKPEnergy → ℝ) (u : PlanarKPEnergy)
    (v : sphereTangent u) :
    sphereDeriv J u v = fderiv ℝ J u v.1 := by rfl

/-- Willem's canonical sphere Lagrange multiplier at `u : PlanarKPEnergy`. -/
def sphereMultiplier (J : PlanarKPEnergy → ℝ) (u : PlanarKPEnergy) : ℝ :=
  Variational.lagrangeMultiplier (fderiv ℝ J u) (kpValDual u)

/-- Definitional unfolding lemma for `sphereMultiplier`. -/
theorem sphereMultiplier_def (J : PlanarKPEnergy → ℝ) (u : PlanarKPEnergy) :
    sphereMultiplier J u = Variational.lagrangeMultiplier (fderiv ℝ J u) (kpValDual u) := by rfl

/-- For `u ∈ sphere a` (`0 < a`), the constraint differential `kpValDual u` is nonzero. -/
theorem kpValDual_ne_zero_of_mem_sphere {a : ℝ} (ha : 0 < a) {u : PlanarKPEnergy}
    (hu : u ∈ sphere a) : kpValDual u ≠ 0 := by
  intro h0
  have hev := DFunLike.congr_fun h0 u
  rw [kpValDual_apply, real_inner_self_eq_norm_sq, norm_val_of_mem_sphere ha.le hu,
    zero_apply] at hev
  exact (sq_pos_of_pos ha).ne' hev

/-- Willem's multiplier identity (Willem, Proposition 5.12): for `u ∈ sphere a` (`0 < a`),
`‖fderiv ℝ J u - sphereMultiplier J u • kpValDual u‖ = ‖sphereDeriv J u‖`. -/
theorem norm_fderiv_sub_sphereMultiplier_eq {a : ℝ} (ha : 0 < a) {u : PlanarKPEnergy}
    (hu : u ∈ sphere a) (J : PlanarKPEnergy → ℝ) :
    ‖fderiv ℝ J u - sphereMultiplier J u • kpValDual u‖ = ‖sphereDeriv J u‖ :=
  Variational.norm_sub_lagrangeMultiplier_smul_eq (kpValDual_ne_zero_of_mem_sphere ha hu)

/-- Upper bound `‖sphereDeriv J u‖ ≤ ‖fderiv ℝ J u - lam • kpValDual u‖` for any `lam : ℝ`. -/
theorem norm_sphereDeriv_le_sub_smul (J : PlanarKPEnergy → ℝ) (u : PlanarKPEnergy) (lam : ℝ) :
    ‖sphereDeriv J u‖ ≤ ‖fderiv ℝ J u - lam • kpValDual u‖ :=
  Variational.norm_ker_subtypeL_le_norm_sub_smul (fderiv ℝ J u) (kpValDual u) lam

/-- Error bound between `fderiv ℝ J u u` and `sphereMultiplier J u * a ^ 2` on `sphere a`
(`\eqref{lambdan}`, line 751). -/
theorem abs_fderiv_self_sub_sphereMultiplier_mul_sq_le {a : ℝ} (ha : 0 < a) {u : PlanarKPEnergy}
    (hu : u ∈ sphere a) (J : PlanarKPEnergy → ℝ) :
    |fderiv ℝ J u u - sphereMultiplier J u * a ^ 2| ≤ ‖sphereDeriv J u‖ * ‖u‖ := by
  have hnorm := norm_fderiv_sub_sphereMultiplier_eq ha hu J
  have hop := (fderiv ℝ J u - sphereMultiplier J u • kpValDual u).le_opNorm u
  rw [hnorm, sub_apply, smul_apply, smul_eq_mul, kpValDual_apply, real_inner_self_eq_norm_sq,
    norm_val_of_mem_sphere ha.le hu, Real.norm_eq_abs] at hop
  exact hop

/-- Vanishing of `sphereDeriv J u` at `u ∈ sphere a` (`0 < a`) is equivalent to the Lagrange
multiplier equation `fderiv ℝ J u - lam • kpValDual u = 0`. -/
theorem sphereDeriv_eq_zero_iff_exists_smul {a : ℝ} (ha : 0 < a) {u : PlanarKPEnergy}
    (hu : u ∈ sphere a) (J : PlanarKPEnergy → ℝ) :
    sphereDeriv J u = 0 ↔ ∃ lam : ℝ, fderiv ℝ J u - lam • kpValDual u = 0 := by
  constructor
  · intro h0
    refine ⟨sphereMultiplier J u, norm_eq_zero.mp ?_⟩
    rw [norm_fderiv_sub_sphereMultiplier_eq ha hu J, h0, norm_zero]
  · rintro ⟨lam, hlam⟩
    refine norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))
    exact (norm_sphereDeriv_le_sub_smul J u lam).trans (by rw [hlam, norm_zero])

/-- Equivalence between `fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) u - lam • kpValDual u = 0`
and `IsWeakSolution (kpCombinedNonlin c₁ c₂ q p) u lam`. -/
theorem fderiv_kpCombinedFunctional_sub_smul_eq_zero_iff (c₁ c₂ : ℝ) {q p : ℝ} (hq : 2 < q)
    (hqp : q ≤ p) (hp : p < 6) (u : PlanarKPEnergy) (lam : ℝ) :
    fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) u - lam • kpValDual u = 0 ↔
      IsWeakSolution (kpCombinedNonlin c₁ c₂ q p) u lam := by
  rw [ContinuousLinearMap.ext_iff, isWeakSolution_iff_inner]
  refine forall_congr' fun φ ↦ ?_
  rw [sub_apply, smul_apply, smul_eq_mul, zero_apply,
    fderiv_kpCombinedFunctional_apply c₁ c₂ hq hqp hp, kpValDual_apply]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Critical-point equivalence on `sphere a` for `kpCombinedFunctional c₁ c₂ q p`. -/
theorem sphereDeriv_kpCombinedFunctional_eq_zero_iff (c₁ c₂ : ℝ) {q p a : ℝ} (hq : 2 < q)
    (hqp : q ≤ p) (hp : p < 6) (ha : 0 < a) {u : PlanarKPEnergy} (hu : u ∈ sphere a) :
    sphereDeriv (kpCombinedFunctional c₁ c₂ q p) u = 0 ↔
      ∃ lam : ℝ, IsNormalizedSolution (kpCombinedNonlin c₁ c₂ q p) a u lam := by
  rw [sphereDeriv_eq_zero_iff_exists_smul ha hu]
  refine exists_congr fun lam ↦ ?_
  rw [fderiv_kpCombinedFunctional_sub_smul_eq_zero_iff c₁ c₂ hq hqp hp,
    isNormalizedSolution_iff, and_iff_right hu]

/-- Critical-point equivalence on `sphere a` for `powerEnergy q` (`2 < q < 6`). -/
theorem sphereDeriv_powerEnergy_eq_zero_iff {q a : ℝ} (hq2 : 2 < q) (hq6 : q < 6) (ha : 0 < a)
    {u : PlanarKPEnergy} (hu : u ∈ sphere a) :
    sphereDeriv (powerEnergy q) u = 0 ↔
      ∃ lam : ℝ, IsNormalizedSolution (powerNonlin q) a u lam := by
  rw [powerEnergy_eq_kpCombinedFunctional hq2 hq6, powerNonlin_eq_kpCombinedNonlin]
  exact sphereDeriv_kpCombinedFunctional_eq_zero_iff 1 0 hq2 le_rfl hq6 ha hu

/-- Critical-point equivalence on `sphere a` for `combinedEnergy μ q p` (`2 < q ≤ p < 6`). -/
theorem sphereDeriv_combinedEnergy_eq_zero_iff (μ : ℝ) {q p a : ℝ} (hq : 2 < q) (hqp : q ≤ p)
    (hp : p < 6) (ha : 0 < a) {u : PlanarKPEnergy} (hu : u ∈ sphere a) :
    sphereDeriv (combinedEnergy μ q p) u = 0 ↔
      ∃ lam : ℝ, IsNormalizedSolution (combinedNonlin μ q p) a u lam := by
  rw [combinedEnergy_eq_kpCombinedFunctional μ hq hqp hp, combinedNonlin_eq_kpCombinedNonlin]
  exact sphereDeriv_kpCombinedFunctional_eq_zero_iff μ 1 hq hqp hp ha hu

/-- Constrained Palais--Smale sequence `(u_n) ⊂ S(a)` for `J|_{S(a)}` at level `c`
(Sections 4--5). -/
def IsSpherePSSeq (J : PlanarKPEnergy → ℝ) (a c : ℝ) (u : ℕ → PlanarKPEnergy) : Prop :=
  (∀ n, u n ∈ sphere a) ∧
    Tendsto (fun n ↦ J (u n)) atTop (𝓝 c) ∧
    Tendsto (fun n ↦ ‖sphereDeriv J (u n)‖) atTop (𝓝 0)

/-- Equivalence unfolding `IsSpherePSSeq`. -/
@[simp] theorem isSpherePSSeq_iff (J : PlanarKPEnergy → ℝ) (a c : ℝ) (u : ℕ → PlanarKPEnergy) :
    IsSpherePSSeq J a c u ↔
      (∀ n, u n ∈ sphere a) ∧
        Tendsto (fun n ↦ J (u n)) atTop (𝓝 c) ∧
        Tendsto (fun n ↦ ‖sphereDeriv J (u n)‖) atTop (𝓝 0) := by rfl

/-- Normalized ground state solution on `S(a)` (Section 2, lines 353--360):
`u` solves problem `\eqref{Equation}` for some multiplier `λ ∈ ℝ`, satisfies `(J|_{S(a)})'(u) = 0`,
and minimizes `J` among all constrained critical points on `S(a)`. -/
def IsNormalizedGroundState (f : ℝ → ℝ) (J : PlanarKPEnergy → ℝ) (a : ℝ)
    (u : PlanarKPEnergy) : Prop :=
  (∃ lam : ℝ, IsNormalizedSolution f a u lam) ∧
    sphereDeriv J u = 0 ∧
    ∀ w ∈ sphere a, sphereDeriv J w = 0 → J u ≤ J w

/-- Equivalence unfolding `IsNormalizedGroundState`. -/
@[simp] theorem isNormalizedGroundState_iff (f : ℝ → ℝ) (J : PlanarKPEnergy → ℝ) (a : ℝ)
    (u : PlanarKPEnergy) :
    IsNormalizedGroundState f J a u ↔
      (∃ lam : ℝ, IsNormalizedSolution f a u lam) ∧
        sphereDeriv J u = 0 ∧
        ∀ w ∈ sphere a, sphereDeriv J w = 0 → J u ≤ J w := by rfl

/-- Infimum characterization `J(u) = inf {J(w) : w ∈ S(a) ∧ (J|_{S(a)})'(w) = 0}`
matching line 355 verbatim, together with `BddBelow` and nonemptiness of the critical value set. -/
theorem IsNormalizedGroundState.sInf_eq {f : ℝ → ℝ} {J : PlanarKPEnergy → ℝ} {a : ℝ}
    {u : PlanarKPEnergy} (hg : IsNormalizedGroundState f J a u) :
    let S := J '' {w ∈ sphere a | sphereDeriv J w = 0}
    S.Nonempty ∧ BddBelow S ∧ J u = sInf S := by
  rcases hg with ⟨⟨_, hu_mem, _⟩, hcrit, hmin⟩
  have hleast : IsLeast (J '' {w ∈ sphere a | sphereDeriv J w = 0}) (J u) := by
    refine ⟨⟨u, ⟨hu_mem, hcrit⟩, rfl⟩, ?_⟩
    rintro _ ⟨w, ⟨hw_mem, hw_crit⟩, rfl⟩
    exact hmin w hw_mem hw_crit
  exact ⟨⟨J u, hleast.1⟩, hleast.bddBelow, hleast.csInf_eq.symm⟩

/-! ### Homogeneous $L^6$ Sobolev constant `\eqref{S}` and Lemma 2.1 -/

/-- The homogeneous $L^6(\mathbb{R}^2)$ Sobolev constant `S > 0` of `\eqref{S}` (lines 346--348):
`|u|_6 ≤ S * ‖u‖₀` for all `u ∈ X`. -/
def sobolevConst : ℝ :=
  exists_norm_lpSix_le_homoNorm.choose

/-- Positivity `0 < sobolevConst` of the Sobolev constant in `\eqref{S}`. -/
theorem sobolevConst_pos : 0 < sobolevConst :=
  exists_norm_lpSix_le_homoNorm.choose_spec.1

/-- Equation `\eqref{S}` (lines 346--348): `|u|_6 ≤ S * ‖u‖₀` for all `u ∈ X`. -/
theorem norm_lpSix_le_sobolevConst_mul_homoNorm (u : PlanarKPEnergy) :
    ‖lpSixCLM u‖ ≤ sobolevConst * homoNorm u :=
  exists_norm_lpSix_le_homoNorm.choose_spec.2 u

/-- Integral form of `\eqref{S}`: `∫ |u|^6 ≤ S^6 * ‖u‖₀^6`. -/
theorem integral_abs_rpow_six_le_sobolevConst (u : PlanarKPEnergy) :
    (∫ z : E₂, |u.val z| ^ (6 : ℝ)) ≤ sobolevConst ^ 6 * (homoNormSq u) ^ 3 :=
  integral_abs_rpow_six_le exists_norm_lpSix_le_homoNorm.choose_spec.2 u

/-- The Gagliardo--Nirenberg interpolation exponent `β_q = 3 / 2 - 3 / q` (Lemma 2.1, line 370). -/
def gnBeta (q : ℝ) : ℝ :=
  3 / 2 - 3 / q

/-- Definitional unfolding lemma for `gnBeta`. -/
theorem gnBeta_def (q : ℝ) : gnBeta q = 3 / 2 - 3 / q := by rfl

/-- `gnBeta 2 = 0`. -/
@[simp] theorem gnBeta_two : gnBeta 2 = 0 := by
  norm_num [gnBeta_def]

/-- `gnBeta (10 / 3) = 3 / 5` ($L^2$-critical KP-II exponent). -/
@[simp] theorem gnBeta_ten_thirds : gnBeta (10 / 3) = 3 / 5 := by
  norm_num [gnBeta_def]

/-- `gnBeta 6 = 1` (Sobolev-critical KP-II exponent). -/
@[simp] theorem gnBeta_six : gnBeta 6 = 1 := by
  norm_num [gnBeta_def]

/-- Algebraic formula `q * gnBeta q = (3 * q - 6) / 2` for `q ≠ 0`. -/
theorem mul_gnBeta {q : ℝ} (hq : q ≠ 0) : q * gnBeta q = (3 * q - 6) / 2 := by
  rw [gnBeta_def]; field_simp [hq]; ring

/-- Algebraic formula `(1 - gnBeta q) * q = (6 - q) / 2` for `q ≠ 0`. -/
theorem one_sub_gnBeta_mul {q : ℝ} (hq : q ≠ 0) : (1 - gnBeta q) * q = (6 - q) / 2 := by
  rw [gnBeta_def]; field_simp [hq]; ring

/-- In the $L^2$-subcritical range `0 < q < 10 / 3`, `q * gnBeta q < 2`. -/
theorem mul_gnBeta_lt_two_of_lt_ten_thirds {q : ℝ} (hq0 : 0 < q) (hq : q < 10 / 3) :
    q * gnBeta q < 2 := by
  rw [mul_gnBeta hq0.ne']; linarith

/-- In the $L^2$-supercritical range `10 / 3 < q`, `2 < q * gnBeta q`. -/
theorem two_lt_mul_gnBeta_of_ten_thirds_lt {q : ℝ} (hq : 10 / 3 < q) :
    2 < q * gnBeta q := by
  have hq0 : (0 : ℝ) < q := by linarith
  rw [mul_gnBeta hq0.ne']; linarith

/-- Positivity `0 < q * gnBeta q` for `2 < q`. -/
theorem mul_gnBeta_pos_of_two_lt {q : ℝ} (hq : 2 < q) : 0 < q * gnBeta q := by
  have hq0 : (0 : ℝ) < q := by linarith
  rw [mul_gnBeta hq0.ne']; linarith

/-- The Gagliardo--Nirenberg constant `C_q = S ^ (q * β_q) > 0` (Lemma 2.1, line 379). -/
def gnConst (q : ℝ) : ℝ :=
  sobolevConst ^ (q * gnBeta q)

/-- Definitional unfolding lemma for `gnConst`. -/
theorem gnConst_def (q : ℝ) : gnConst q = sobolevConst ^ (q * gnBeta q) := by rfl

/-- Positivity `0 < gnConst q`. -/
theorem gnConst_pos (q : ℝ) : 0 < gnConst q :=
  Real.rpow_pos_of_pos sobolevConst_pos _

/-- **Lemma 2.1** (`\label{L1}`, `\eqref{Gagliardo}`, lines 365--380):
For any `q ∈ [2, 6]`, setting `β = 3 / 2 - 3 / q` (`gnBeta q`) and `C_q = S ^ (q * β) > 0`
(`gnConst q`), every `u ∈ X` satisfies
`∫_{ℝ²} |u|^q dx dy ≤ C_q * |u|_2^{(1 - β) q} * (∫ (|u_x|² + |D_x⁻¹ u_y|²))^{q β / 2}`. -/
theorem gagliardo_nirenberg {q : ℝ} (hq : q ∈ Icc (2 : ℝ) 6) (u : PlanarKPEnergy) :
    (∫ z : E₂, |u.val z| ^ q) ≤
      gnConst q * ‖u.val‖ ^ ((1 - gnBeta q) * q) * (homoNormSq u) ^ (q * gnBeta q / 2) :=
  (kp_gagliardo_nirenberg sobolevConst_pos exists_norm_lpSix_le_homoNorm.choose_spec.2 hq).2 u

/-- Equivalent form of **Lemma 2.1** in terms of `homoNorm u = ‖u‖₀`. -/
theorem gagliardo_nirenberg_homoNorm {q : ℝ} (hq : q ∈ Icc (2 : ℝ) 6) (u : PlanarKPEnergy) :
    (∫ z : E₂, |u.val z| ^ q) ≤
      gnConst q * ‖u.val‖ ^ ((1 - gnBeta q) * q) * homoNorm u ^ (q * gnBeta q) := by
  refine (gagliardo_nirenberg hq u).trans_eq ?_
  congr 1
  rw [← sq_homoNorm u, ← Real.rpow_natCast (homoNorm u) 2,
    ← Real.rpow_mul (homoNorm_nonneg u)]
  congr 1
  ring

/-- Specialization of **Lemma 2.1** on the sphere `S(a)` (`0 ≤ a`). -/
theorem gagliardo_nirenberg_of_mem_sphere {q a : ℝ} (hq : q ∈ Icc (2 : ℝ) 6) (ha : 0 ≤ a)
    {u : PlanarKPEnergy} (hu : u ∈ sphere a) :
    (∫ z : E₂, |u.val z| ^ q) ≤
      gnConst q * a ^ ((1 - gnBeta q) * q) * homoNorm u ^ (q * gnBeta q) := by
  simpa [norm_val_of_mem_sphere ha hu] using gagliardo_nirenberg_homoNorm hq u

/-! ### Augmented scaling $C^1$ regularity and tangent-derivative transfer -/

/-- `kpScale` preserves the `L²` inner product on `val`. -/
theorem inner_kpScale_val (u v : PlanarKPEnergy) (t : ℝ) :
    ⟪(kpScale u t).val, (kpScale v t).val⟫_ℝ = ⟪u.val, v.val⟫_ℝ := by
  have h1 := norm_add_sq_real (kpScale u t).val (kpScale v t).val
  have h2 := norm_add_sq_real u.val v.val
  have hadd : ‖(kpScale u t).val + (kpScale v t).val‖ = ‖u.val + v.val‖ := by
    rw [← val_add, ← kpScale_add_left, norm_kpScale_val, val_add]
  rw [hadd, norm_kpScale_val, norm_kpScale_val] at h1
  linarith

/-- $C^1$ regularity of `homoNormSq` on `PlanarKPEnergy`. -/
theorem contDiff_homoNormSq : ContDiff ℝ 1 homoNormSq := by
  have heq : homoNormSq = fun u : PlanarKPEnergy ↦ ‖dxCLM u‖ ^ 2 + ‖antiderivDyCLM u‖ ^ 2 := by
    ext u; rw [homoNormSq_def, dxCLM_apply, antiderivDyCLM_apply]
  rw [heq]
  exact (((contDiff_norm_sq ℝ).comp dxCLM.contDiff).of_le le_top).add
    (((contDiff_norm_sq ℝ).comp antiderivDyCLM.contDiff).of_le le_top)

/-- $C^1$ regularity of `u ↦ ∫_{ℝ²} |u.val z| ^ r` on `PlanarKPEnergy` for `2 < r < 6`. -/
theorem contDiff_integral_abs_rpow {r : ℝ} (hr2 : 2 < r) (hr6 : r < 6) :
    ContDiff ℝ 1 (fun u : PlanarKPEnergy ↦ ∫ z : E₂, |u.val z| ^ r) := by
  have hr0 : r ≠ 0 := by linarith
  have heq : (fun u : PlanarKPEnergy ↦ ∫ z : E₂, |u.val z| ^ r) =
      fun u ↦ r * ((1 / 2 : ℝ) * homoNormSq u - kpCombinedFunctional 1 0 r r u) := by
    ext u
    rw [kpCombinedFunctional_def,
      (integrable_kpCombinedPotential (c₁ := 1) (c₂ := 0) hr2 le_rfl hr6 u).2]
    field_simp [hr0]; ring
  rw [heq]
  exact contDiff_const.mul ((contDiff_const.mul contDiff_homoNormSq).sub
    (contDiff_kpCombinedFunctional 1 0 hr2 le_rfl hr6))

/-- Joint $C^1$ regularity of `(u, t) ↦ kpCombinedFunctional c₁ c₂ q p (kpScale u t)` on
`PlanarKPEnergy × ℝ` for `2 < q ≤ p < 6` (`\tilde{J}` in Sections 4--5). -/
theorem contDiff_kpCombinedFunctional_kpScale (c₁ c₂ : ℝ) {q p : ℝ} (hq : 2 < q) (hqp : q ≤ p)
    (hp : p < 6) :
    ContDiff ℝ 1
      (fun x : PlanarKPEnergy × ℝ ↦ kpCombinedFunctional c₁ c₂ q p (kpScale x.1 x.2)) := by
  have heq : (fun x : PlanarKPEnergy × ℝ ↦ kpCombinedFunctional c₁ c₂ q p (kpScale x.1 x.2)) =
      fun x : PlanarKPEnergy × ℝ ↦
        (1 / 2 : ℝ) * Real.exp (4 / 3 * x.2) * homoNormSq x.1 -
          (c₁ / q) * Real.exp ((q - 2) * x.2) * (∫ z : E₂, |x.1.val z| ^ q) -
          (c₂ / p) * Real.exp ((p - 2) * x.2) * ∫ z : E₂, |x.1.val z| ^ p := by
    ext ⟨u, t⟩
    rw [kpCombinedFunctional_def,
      (integrable_kpCombinedPotential (c₁ := c₁) (c₂ := c₂) hq hqp hp (kpScale u t)).2,
      homoNormSq_kpScale, integral_abs_rpow_kpScale hq.le (hqp.trans hp.le) u t,
      integral_abs_rpow_kpScale (hq.trans_le hqp).le hp.le u t]
    ring
  rw [heq]
  have hexp (c : ℝ) : ContDiff ℝ 1 (fun x : PlanarKPEnergy × ℝ ↦ Real.exp (c * x.2)) :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)).of_le le_top
  exact (((contDiff_const.mul (hexp (4 / 3))).mul (contDiff_homoNormSq.comp contDiff_fst)).sub
    ((contDiff_const.mul (hexp (q - 2))).mul
      ((contDiff_integral_abs_rpow hq (hqp.trans_lt hp)).comp contDiff_fst))).sub
    ((contDiff_const.mul (hexp (p - 2))).mul
      ((contDiff_integral_abs_rpow (hq.trans_le hqp) hp).comp contDiff_fst))

/-- Transfer bound from the augmented slice tangent derivative at `(v, s)` to
`sphereDeriv J (kpScale v s)` (used to pass `(v_n, s_n)` with `s_n → 0` to `u_n = kpScale v_n s_n`).
-/
theorem norm_sphereDeriv_kpScale_le {J : PlanarKPEnergy → ℝ} {v : PlanarKPEnergy} {s : ℝ}
    (hJ : DifferentiableAt ℝ J (kpScale v s)) :
    ‖sphereDeriv J (kpScale v s)‖ ≤
      max 1 (Real.exp (2 / 3 * (-s))) *
        ‖(fderiv ℝ (fun x ↦ J (kpScale x s)) v).comp (sphereTangent v).subtypeL‖ := by
  have hmax0 : 0 ≤ max 1 (Real.exp (2 / 3 * (-s))) := le_trans zero_le_one (le_max_left _ _)
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hmax0 (norm_nonneg _)) fun w ↦ ?_
  let h : PlanarKPEnergy := kpScale w.1 (-s)
  have hh_mem : h ∈ sphereTangent v := by
    rw [mem_sphereTangent_iff, ← inner_kpScale_val v h s, kpScale_neg_kpScale]
    exact mem_sphereTangent_iff.mp w.2
  have hchain : fderiv ℝ (fun x ↦ J (kpScale x s)) v h = fderiv ℝ J (kpScale v s) w.1 := by
    have hJd : HasFDerivAt J (fderiv ℝ J (kpScale v s)) (kpScaleCLE s v) := by
      simpa only [← kpScale_def] using hJ.hasFDerivAt
    have hf : HasFDerivAt (fun x ↦ J (kpScale x s))
        ((fderiv ℝ J (kpScale v s)).comp (kpScaleCLE s : PlanarKPEnergy →L[ℝ] PlanarKPEnergy)) v :=
      (hJd.comp v (kpScaleCLE s).hasFDerivAt).congr_of_eventuallyEq
        (.of_forall fun x ↦ congrArg J (kpScale_def x s))
    rw [hf.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ← kpScale_def h s, kpScale_neg_kpScale]
  have h_op := ((fderiv ℝ (fun x ↦ J (kpScale x s)) v).comp
    (sphereTangent v).subtypeL).le_opNorm ⟨h, hh_mem⟩
  have hh_norm : ‖(⟨h, hh_mem⟩ : sphereTangent v)‖ ≤ max 1 (Real.exp (2 / 3 * (-s))) * ‖w‖ :=
    norm_kpScale_le w.1 (-s)
  calc ‖sphereDeriv J (kpScale v s) w‖
      = ‖((fderiv ℝ (fun x ↦ J (kpScale x s)) v).comp (sphereTangent v).subtypeL) ⟨h, hh_mem⟩‖ := by
        rw [sphereDeriv_apply, ← hchain]; rfl
    _ ≤ ‖(fderiv ℝ (fun x ↦ J (kpScale x s)) v).comp (sphereTangent v).subtypeL‖ *
          ‖(⟨h, hh_mem⟩ : sphereTangent v)‖ := h_op
    _ ≤ ‖(fderiv ℝ (fun x ↦ J (kpScale x s)) v).comp (sphereTangent v).subtypeL‖ *
          (max 1 (Real.exp (2 / 3 * (-s))) * ‖w‖) :=
        mul_le_mul_of_nonneg_left hh_norm (norm_nonneg _)
    _ = max 1 (Real.exp (2 / 3 * (-s))) *
          ‖(fderiv ℝ (fun x ↦ J (kpScale x s)) v).comp (sphereTangent v).subtypeL‖ * ‖w‖ := by ring

end Papers.arxiv_2506_04967
