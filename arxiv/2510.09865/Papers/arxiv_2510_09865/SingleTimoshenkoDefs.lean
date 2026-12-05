module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fredy Maglorio Sobrado Suárez, Gilson Tumelero, Jackson Luchesi, Marieli Musial Tumelero, and
Santos Richard Wieller Sanguino Bejarano, "Analyticity for Double Wall Carbon Nanotubes Modeled as
Timoshenko Beams with Kelvin-Voigt and Intermediate Damping", arXiv:2510.09865 (v1),
https://arxiv.org/abs/2510.09865v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2510_09865.Defs

/-!
# Single Timoshenko Beam System: Coefficients, Operators, and Phase Space

Defines the physical parameter carrier, 1D Dirichlet and zero-mean Neumann Laplacian fractional
powers and spatial derivatives, four-component energy Hilbert space $\mathcal{H}_1$, shear strain,
mechanical energy functional, component coercivity bounds, and completeness for the single
Timoshenko beam system on $(0, l)$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_09865.TimoshenkoCoefficients`, `TimoshenkoCoefficients.unit`,
  `TimoshenkoCoefficients.physical`.
* `Papers.arxiv_2510_09865.timoshenkoDirichletOp`, `timoshenkoNeumannOp`,
  `timoshenkoDirichletRpow`, `timoshenkoNeumannRpow`, `timoshenkoDirichletDeriv`,
  `timoshenkoNeumannDeriv`.
* `Papers.arxiv_2510_09865.timoshenko_gap_pos`, `neumann_dom_mono`,
  `timoshenko_mem_dirichletOp_iff_rpow_one`, `timoshenko_mem_neumannOp_iff_rpow_one`.
* `Papers.arxiv_2510_09865.TimoshenkoPhaseSpace`, `timoshenkoShear`, `timoshenkoEnergy`,
  `timoshenko_inner_eq`, `timoshenko_norm_sq_eq`, `timoshenkoEnergy_eq`,
  `instCompleteSpaceTimoshenkoPhaseSpace`.

## Source correspondence

* `NanoarXiv10102025.tex` (`arXiv:2510.09865v1`), Section 6:
  `\label{TEq1.1}`,
  `\label{TNORM}`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_09865

open Filter IntervalLaplacian Set Topology
open scoped InnerProductSpace LinearPMap NNReal Real

/-! ### 1. Coefficients and 1D Laplacian Operators -/

/-- Positive physical coefficients $(l, b_1, \kappa_1, \rho_1, \rho_2, \gamma_1, \gamma_2)$ for the
single Timoshenko beam system on $(0, l)$. -/
@[ext]
structure TimoshenkoCoefficients where
  /-- Length $l > 0$ of the spatial interval $(0, l)$. -/
  l : ℝ
  /-- Bending stiffness $b_1 > 0$. -/
  b₁ : ℝ
  /-- Shear stiffness $\kappa_1 > 0$. -/
  κ₁ : ℝ
  /-- Transverse mass density $\rho_1 > 0$. -/
  ρ₁ : ℝ
  /-- Rotational mass moment of inertia $\rho_2 > 0$. -/
  ρ₂ : ℝ
  /-- Kelvin–Voigt shear damping coefficient $\gamma_1 > 0$. -/
  γ₁ : ℝ
  /-- Fractional rotational damping coefficient $\gamma_2 > 0$. -/
  γ₂ : ℝ
  /-- Positivity of the beam length $l$. -/
  hl : 0 < l
  /-- Positivity of the bending stiffness $b_1$. -/
  hb₁ : 0 < b₁
  /-- Positivity of the shear stiffness $\kappa_1$. -/
  hκ₁ : 0 < κ₁
  /-- Positivity of the transverse mass density $\rho_1$. -/
  hρ₁ : 0 < ρ₁
  /-- Positivity of the rotational mass moment of inertia $\rho_2$. -/
  hρ₂ : 0 < ρ₂
  /-- Positivity of the shear damping coefficient $\gamma_1$. -/
  hγ₁ : 0 < γ₁
  /-- Positivity of the rotational damping coefficient $\gamma_2$. -/
  hγ₂ : 0 < γ₂

namespace TimoshenkoCoefficients

/-- Unit-coefficient Timoshenko parameter tuple on $(0, 1)$. -/
def unit : TimoshenkoCoefficients :=
  ⟨1, 1, 1, 1, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

/-- Asymmetric Timoshenko parameter tuple with distinct positive coefficients on $(0, \pi)$. -/
def physical : TimoshenkoCoefficients :=
  ⟨Real.pi, 3, 7, 13, 17, 29, 31, Real.pi_pos, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

end TimoshenkoCoefficients

/-- Self-adjoint Dirichlet Laplacian $A = -\partial_{xx}$ on $L^2(0, l; \mathbb{C})$ for $q$. -/
abbrev timoshenkoDirichletOp (q : TimoshenkoCoefficients) :
    intervalL2 0 q.l →ₗ.[ℂ] intervalL2 0 q.l := dirichletLaplacian1D 0 q.l q.hl

/-- Self-adjoint zero-mean Neumann Laplacian $A_* = -\partial_{xx}$ on $L^2_*(0, l; \mathbb{C})$.
-/
abbrev timoshenkoNeumannOp (q : TimoshenkoCoefficients) :
    intervalZeroMeanL2 0 q.l q.hl →ₗ.[ℂ] intervalZeroMeanL2 0 q.l q.hl :=
  neumannZeroMeanLaplacian1D 0 q.l q.hl

/-- Fractional power $A^\sigma$ of the Dirichlet Laplacian on $(0, l)$ for $q$. -/
abbrev timoshenkoDirichletRpow (q : TimoshenkoCoefficients) (σ : ℝ) :
    intervalL2 0 q.l →ₗ.[ℂ] intervalL2 0 q.l :=
  (timoshenkoDirichletOp q).rpow (isSelfAdjoint_dirichletLaplacian1D 0 q.l q.hl)
    (isNonnegative_dirichletLaplacian1D 0 q.l q.hl) σ

/-- Fractional power $A_*^\sigma$ of the zero-mean Neumann Laplacian on $(0, l)$ for $q$. -/
abbrev timoshenkoNeumannRpow (q : TimoshenkoCoefficients) (σ : ℝ) :
    intervalZeroMeanL2 0 q.l q.hl →ₗ.[ℂ] intervalZeroMeanL2 0 q.l q.hl :=
  (timoshenkoNeumannOp q).rpow (isSelfAdjoint_neumannZeroMeanLaplacian1D 0 q.l q.hl)
    (isNonnegative_neumannZeroMeanLaplacian1D 0 q.l q.hl) σ

/-- Spatial derivative $\partial_x : \mathrm{dom}(A^{1/2}) \to L^2_*(0, l; \mathbb{C})$ for $q$.
-/
abbrev timoshenkoDirichletDeriv (q : TimoshenkoCoefficients) :
    (timoshenkoDirichletRpow q (1 / 2)).domain →ₗ[ℂ] intervalZeroMeanL2 0 q.l q.hl :=
  dirichletDeriv1D 0 q.l q.hl

/-- Spatial derivative $\partial_x : \mathrm{dom}(A_*^{1/2}) \to L^2(0, l; \mathbb{C})$ for $q$. -/
abbrev timoshenkoNeumannDeriv (q : TimoshenkoCoefficients) :
    (timoshenkoNeumannRpow q (1 / 2)).domain →ₗ[ℂ] intervalL2 0 q.l :=
  neumannZeroMeanDeriv1D 0 q.l q.hl

/-- Positivity of the spectral gap $(\pi / (l - 0))^2$ on $(0, q.l)$. -/
theorem timoshenko_gap_pos (q : TimoshenkoCoefficients) :
    0 < (Real.pi / (q.l - 0)) ^ 2 := by
  have h : 0 < q.l - 0 := sub_pos.mpr q.hl; positivity

/-- Domain monotonicity $\mathrm{dom}(A_*^{\sigma_2}) \le \mathrm{dom}(A_*^{\sigma_1})$ for
$\sigma_1 \le \sigma_2$. -/
theorem neumann_dom_mono (q : TimoshenkoCoefficients) {σ₁ σ₂ : ℝ} (h : σ₁ ≤ σ₂) :
    (timoshenkoNeumannRpow q σ₂).domain ≤ (timoshenkoNeumannRpow q σ₁).domain :=
  LinearPMap.rpow_domain_le_of_le_of_spectralGap
    (isSelfAdjoint_neumannZeroMeanLaplacian1D 0 q.l q.hl)
    (isNonnegative_neumannZeroMeanLaplacian1D 0 q.l q.hl) (timoshenko_gap_pos q)
    (spectralGap_neumannZeroMeanLaplacian1D 0 q.l q.hl) h

/-- Domain equivalence $\mathrm{dom}(A) = \mathrm{dom}(A^1)$ for `timoshenkoDirichletOp`. -/
theorem timoshenko_mem_dirichletOp_iff_rpow_one (q : TimoshenkoCoefficients)
    (x : intervalL2 0 q.l) :
    x ∈ (timoshenkoDirichletOp q).domain ↔ x ∈ (timoshenkoDirichletRpow q 1).domain := by
  have h := (LinearPMap.ext_iff.mp (LinearPMap.rpow_one
    (isSelfAdjoint_dirichletLaplacian1D 0 q.l q.hl)
    (isNonnegative_dirichletLaplacian1D 0 q.l q.hl))).1
  exact ⟨fun hx ↦ h.symm ▸ hx, fun hx ↦ h ▸ hx⟩

/-- Domain equivalence $\mathrm{dom}(A_*) = \mathrm{dom}(A_*^1)$ for `timoshenkoNeumannOp`. -/
theorem timoshenko_mem_neumannOp_iff_rpow_one (q : TimoshenkoCoefficients)
    (x : intervalZeroMeanL2 0 q.l q.hl) :
    x ∈ (timoshenkoNeumannOp q).domain ↔ x ∈ (timoshenkoNeumannRpow q 1).domain := by
  have h := (LinearPMap.ext_iff.mp (LinearPMap.rpow_one
    (isSelfAdjoint_neumannZeroMeanLaplacian1D 0 q.l q.hl)
    (isNonnegative_neumannZeroMeanLaplacian1D 0 q.l q.hl))).1
  exact ⟨fun hx ↦ h.symm ▸ hx, fun hx ↦ h ▸ hx⟩

/-! ### 2. Single-Beam Phase Space $\mathcal{H}_1$ and Inner-Product Structure -/

/-- Four-component state vector $U = (u, \tilde{u}, v, \tilde{v}) \in \mathcal{H}_1 =
\mathrm{dom}(A^{1/2}) \times L^2(0, l) \times \mathrm{dom}(A_*^{1/2}) \times L^2_*(0, l)$. -/
@[ext]
structure TimoshenkoPhaseSpace (q : TimoshenkoCoefficients) where
  /-- Transverse displacement $u \in \mathrm{dom}(A^{1/2})$. -/
  u : (timoshenkoDirichletRpow q (1 / 2)).domain
  /-- Transverse velocity $\tilde{u} \in L^2(0, l)$. -/
  uDot : intervalL2 0 q.l
  /-- Cross-sectional rotation $v \in \mathrm{dom}(A_*^{1/2})$. -/
  v : (timoshenkoNeumannRpow q (1 / 2)).domain
  /-- Angular velocity $\tilde{v} \in L^2_*(0, l)$. -/
  vDot : intervalZeroMeanL2 0 q.l q.hl

namespace TimoshenkoPhaseSpace

variable {q : TimoshenkoCoefficients}

/-- Zero state vector in `TimoshenkoPhaseSpace q`. -/
instance instZero : Zero (TimoshenkoPhaseSpace q) := ⟨⟨0, 0, 0, 0⟩⟩

/-- Pointwise addition on `TimoshenkoPhaseSpace q`. -/
instance instAdd : Add (TimoshenkoPhaseSpace q) :=
  ⟨fun U V ↦ ⟨U.u + V.u, U.uDot + V.uDot, U.v + V.v, U.vDot + V.vDot⟩⟩

/-- Pointwise negation on `TimoshenkoPhaseSpace q`. -/
instance instNeg : Neg (TimoshenkoPhaseSpace q) := ⟨fun U ↦ ⟨-U.u, -U.uDot, -U.v, -U.vDot⟩⟩

/-- Pointwise subtraction on `TimoshenkoPhaseSpace q`. -/
instance instSub : Sub (TimoshenkoPhaseSpace q) :=
  ⟨fun U V ↦ ⟨U.u - V.u, U.uDot - V.uDot, U.v - V.v, U.vDot - V.vDot⟩⟩

/-- Complex scalar multiplication on `TimoshenkoPhaseSpace q`. -/
instance instSMulComplex : SMul ℂ (TimoshenkoPhaseSpace q) :=
  ⟨fun c U ↦ ⟨c • U.u, c • U.uDot, c • U.v, c • U.vDot⟩⟩

@[simp, grind =] lemma zero_u : (0 : TimoshenkoPhaseSpace q).u = 0 := by rfl
@[simp, grind =] lemma zero_uDot : (0 : TimoshenkoPhaseSpace q).uDot = 0 := by rfl
@[simp, grind =] lemma zero_v : (0 : TimoshenkoPhaseSpace q).v = 0 := by rfl
@[simp, grind =] lemma zero_vDot : (0 : TimoshenkoPhaseSpace q).vDot = 0 := by rfl
@[simp, grind =] lemma add_u (U V : TimoshenkoPhaseSpace q) : (U + V).u = U.u + V.u := by rfl
@[simp, grind =] lemma add_uDot (U V : TimoshenkoPhaseSpace q) :
    (U + V).uDot = U.uDot + V.uDot := by rfl
@[simp, grind =] lemma add_v (U V : TimoshenkoPhaseSpace q) : (U + V).v = U.v + V.v := by rfl
@[simp, grind =] lemma add_vDot (U V : TimoshenkoPhaseSpace q) :
    (U + V).vDot = U.vDot + V.vDot := by rfl
@[simp, grind =] lemma neg_u (U : TimoshenkoPhaseSpace q) : (-U).u = -U.u := by rfl
@[simp, grind =] lemma neg_uDot (U : TimoshenkoPhaseSpace q) : (-U).uDot = -U.uDot := by rfl
@[simp, grind =] lemma neg_v (U : TimoshenkoPhaseSpace q) : (-U).v = -U.v := by rfl
@[simp, grind =] lemma neg_vDot (U : TimoshenkoPhaseSpace q) : (-U).vDot = -U.vDot := by rfl
@[simp, grind =] lemma sub_u (U V : TimoshenkoPhaseSpace q) : (U - V).u = U.u - V.u := by rfl
@[simp, grind =] lemma sub_uDot (U V : TimoshenkoPhaseSpace q) :
    (U - V).uDot = U.uDot - V.uDot := by rfl
@[simp, grind =] lemma sub_v (U V : TimoshenkoPhaseSpace q) : (U - V).v = U.v - V.v := by rfl
@[simp, grind =] lemma sub_vDot (U V : TimoshenkoPhaseSpace q) :
    (U - V).vDot = U.vDot - V.vDot := by rfl
@[simp, grind =] lemma smul_u (c : ℂ) (U : TimoshenkoPhaseSpace q) :
    (c • U).u = c • U.u := by rfl
@[simp, grind =] lemma smul_uDot (c : ℂ) (U : TimoshenkoPhaseSpace q) :
    (c • U).uDot = c • U.uDot := by rfl
@[simp, grind =] lemma smul_v (c : ℂ) (U : TimoshenkoPhaseSpace q) :
    (c • U).v = c • U.v := by rfl
@[simp, grind =] lemma smul_vDot (c : ℂ) (U : TimoshenkoPhaseSpace q) :
    (c • U).vDot = c • U.vDot := by rfl

/-- Additive commutative group structure on `TimoshenkoPhaseSpace q`. -/
instance instAddCommGroup : AddCommGroup (TimoshenkoPhaseSpace q) where
  add_assoc _ _ _ := by refine TimoshenkoPhaseSpace.ext ?_ ?_ ?_ ?_ <;> simp [add_assoc]
  zero_add _ := by refine TimoshenkoPhaseSpace.ext ?_ ?_ ?_ ?_ <;> simp
  add_zero _ := by refine TimoshenkoPhaseSpace.ext ?_ ?_ ?_ ?_ <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by refine TimoshenkoPhaseSpace.ext ?_ ?_ ?_ ?_ <;> simp
  add_comm _ _ := by refine TimoshenkoPhaseSpace.ext ?_ ?_ ?_ ?_ <;> simp [add_comm]
  sub_eq_add_neg _ _ := by refine TimoshenkoPhaseSpace.ext ?_ ?_ ?_ ?_ <;> simp [sub_eq_add_neg]

/-- Complex vector-space module structure on `TimoshenkoPhaseSpace q`. -/
instance instModuleComplex : Module ℂ (TimoshenkoPhaseSpace q) where
  one_smul _ := by refine TimoshenkoPhaseSpace.ext ?_ ?_ ?_ ?_ <;> simp
  mul_smul _ _ _ := by refine TimoshenkoPhaseSpace.ext ?_ ?_ ?_ ?_ <;> simp [mul_smul]
  smul_zero _ := by refine TimoshenkoPhaseSpace.ext ?_ ?_ ?_ ?_ <;> simp
  smul_add _ _ _ := by refine TimoshenkoPhaseSpace.ext ?_ ?_ ?_ ?_ <;> simp [smul_add]
  add_smul _ _ _ := by refine TimoshenkoPhaseSpace.ext ?_ ?_ ?_ ?_ <;> simp [add_smul]
  zero_smul _ := by refine TimoshenkoPhaseSpace.ext ?_ ?_ ?_ ?_ <;> simp

end TimoshenkoPhaseSpace

/-- Shear strain $u_x - v \in L^2_*(0, l; \mathbb{C})$ on `TimoshenkoPhaseSpace q`. -/
def timoshenkoShear (q : TimoshenkoCoefficients) :
    TimoshenkoPhaseSpace q →ₗ[ℂ] intervalZeroMeanL2 0 q.l q.hl where
  toFun U := timoshenkoDirichletDeriv q U.u - (U.v : intervalZeroMeanL2 0 q.l q.hl)
  map_add' _ _ := by simp [map_add]; abel
  map_smul' _ _ := by simp [map_smul, smul_sub]

@[simp, grind =]
theorem timoshenkoShear_apply (q : TimoshenkoCoefficients) (U : TimoshenkoPhaseSpace q) :
    timoshenkoShear q U =
      timoshenkoDirichletDeriv q U.u - (U.v : intervalZeroMeanL2 0 q.l q.hl) := by rfl

theorem timoshenkoShear_def (q : TimoshenkoCoefficients) :
    (timoshenkoShear q : TimoshenkoPhaseSpace q → intervalZeroMeanL2 0 q.l q.hl) =
      fun U ↦ timoshenkoDirichletDeriv q U.u - (U.v : intervalZeroMeanL2 0 q.l q.hl) := by rfl

private lemma re_inner_self_c {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E) :
    (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm

/-- Energy inner-product core on `TimoshenkoPhaseSpace q`. -/
@[instance_reducible]
def timoshenkoCore (q : TimoshenkoCoefficients) :
    InnerProductSpace.Core ℂ (TimoshenkoPhaseSpace q) where
  inner U₁ U₂ :=
    (q.ρ₁ : ℂ) * ⟪U₁.uDot, U₂.uDot⟫_ℂ + (q.ρ₂ : ℂ) * ⟪U₁.vDot, U₂.vDot⟫_ℂ +
    (q.κ₁ : ℂ) * ⟪timoshenkoShear q U₁, timoshenkoShear q U₂⟫_ℂ +
    (q.b₁ : ℂ) * ⟪timoshenkoNeumannRpow q (1 / 2) U₁.v, timoshenkoNeumannRpow q (1 / 2) U₂.v⟫_ℂ
  conj_inner_symm U₁ U₂ := by
    simp only [map_add, map_mul, Complex.conj_ofReal]
    rw [inner_conj_symm U₁.uDot U₂.uDot, inner_conj_symm U₁.vDot U₂.vDot,
      inner_conj_symm (timoshenkoShear q U₁) (timoshenkoShear q U₂),
      inner_conj_symm (timoshenkoNeumannRpow q (1 / 2) U₁.v)
        (timoshenkoNeumannRpow q (1 / 2) U₂.v)]
  add_left U₁ U₂ U₃ := by
    simp only [TimoshenkoPhaseSpace.add_uDot, TimoshenkoPhaseSpace.add_vDot,
      TimoshenkoPhaseSpace.add_v, (timoshenkoShear q).map_add,
      (timoshenkoNeumannRpow q (1 / 2)).map_add, inner_add_left]; ring
  smul_left U₁ U₂ c := by
    simp only [TimoshenkoPhaseSpace.smul_uDot, TimoshenkoPhaseSpace.smul_vDot,
      TimoshenkoPhaseSpace.smul_v, (timoshenkoShear q).map_smul,
      (timoshenkoNeumannRpow q (1 / 2)).map_smul]
    rw [inner_smul_left (𝕜 := ℂ) U₁.uDot U₂.uDot c, inner_smul_left (𝕜 := ℂ) U₁.vDot U₂.vDot c,
      inner_smul_left (𝕜 := ℂ) (timoshenkoShear q U₁) (timoshenkoShear q U₂) c,
      inner_smul_left (𝕜 := ℂ) (timoshenkoNeumannRpow q (1 / 2) U₁.v)
        (timoshenkoNeumannRpow q (1 / 2) U₂.v) c]; ring
  re_inner_nonneg U := by
    simp only [RCLike.re_to_complex, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, re_inner_self_c]
    have := q.hρ₁.le; have := q.hρ₂.le; have := q.hκ₁.le; have := q.hb₁.le; positivity
  definite U hU := by
    have hre : RCLike.re ((q.ρ₁ : ℂ) * ⟪U.uDot, U.uDot⟫_ℂ + (q.ρ₂ : ℂ) * ⟪U.vDot, U.vDot⟫_ℂ +
        (q.κ₁ : ℂ) * ⟪timoshenkoShear q U, timoshenkoShear q U⟫_ℂ +
        (q.b₁ : ℂ) * ⟪timoshenkoNeumannRpow q (1 / 2) U.v,
          timoshenkoNeumannRpow q (1 / 2) U.v⟫_ℂ) = 0 := by rw [hU]; rfl
    simp only [RCLike.re_to_complex, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, re_inner_self_c] at hre
    have h1 := mul_nonneg q.hρ₁.le (sq_nonneg ‖U.uDot‖)
    have h2 := mul_nonneg q.hρ₂.le (sq_nonneg ‖U.vDot‖)
    have h3 := mul_nonneg q.hκ₁.le (sq_nonneg ‖timoshenkoShear q U‖)
    have h4 := mul_nonneg q.hb₁.le (sq_nonneg ‖timoshenkoNeumannRpow q (1 / 2) U.v‖)
    have huDot : U.uDot = 0 := norm_eq_zero.1 <| sq_eq_zero_iff.1 <|
      (mul_eq_zero.1 (by linarith)).resolve_left q.hρ₁.ne'
    have hvDot : U.vDot = 0 := norm_eq_zero.1 <| sq_eq_zero_iff.1 <|
      (mul_eq_zero.1 (by linarith)).resolve_left q.hρ₂.ne'
    have hsh : timoshenkoShear q U = 0 := norm_eq_zero.1 <| sq_eq_zero_iff.1 <|
      (mul_eq_zero.1 (by linarith)).resolve_left q.hκ₁.ne'
    have hAv : timoshenkoNeumannRpow q (1 / 2) U.v = 0 := norm_eq_zero.1 <| sq_eq_zero_iff.1 <|
      (mul_eq_zero.1 (by linarith)).resolve_left q.hb₁.ne'
    have hv : U.v = 0 := (neumannZeroMeanDeriv1D_bijective 0 q.l q.hl).1 <|
      (norm_eq_zero.1 (by rw [norm_neumannZeroMeanDeriv1D, hAv, norm_zero])).trans (map_zero _).symm
    have hdu : timoshenkoDirichletDeriv q U.u = 0 := by
      rw [timoshenkoShear_apply, hv, Submodule.coe_zero, sub_zero] at hsh; exact hsh
    exact TimoshenkoPhaseSpace.ext
      ((dirichletDeriv1D_bijective 0 q.l q.hl).1 (hdu.trans (map_zero _).symm)) huDot hv hvDot

/-- Normed additive commutative group structure on `TimoshenkoPhaseSpace q`. -/
instance instNormedAddCommGroupTimoshenkoPhaseSpace (q : TimoshenkoCoefficients) :
    NormedAddCommGroup (TimoshenkoPhaseSpace q) := (timoshenkoCore q).toNormedAddCommGroup

/-- Complex inner-product space structure on `TimoshenkoPhaseSpace q`. -/
instance instInnerProductSpaceTimoshenkoPhaseSpace (q : TimoshenkoCoefficients) :
    InnerProductSpace ℂ (TimoshenkoPhaseSpace q) :=
  InnerProductSpace.ofCore (timoshenkoCore q).toCore

/-- Explicit formula for the energy inner product on `TimoshenkoPhaseSpace q`. -/
theorem timoshenko_inner_eq {q : TimoshenkoCoefficients} (U₁ U₂ : TimoshenkoPhaseSpace q) :
    ⟪U₁, U₂⟫_ℂ =
      (q.ρ₁ : ℂ) * ⟪U₁.uDot, U₂.uDot⟫_ℂ + (q.ρ₂ : ℂ) * ⟪U₁.vDot, U₂.vDot⟫_ℂ +
      (q.κ₁ : ℂ) * ⟪timoshenkoShear q U₁, timoshenkoShear q U₂⟫_ℂ +
      (q.b₁ : ℂ) *
        ⟪timoshenkoNeumannRpow q (1 / 2) U₁.v, timoshenkoNeumannRpow q (1 / 2) U₂.v⟫_ℂ := by rfl

/-- Explicit squared energy norm identity on `TimoshenkoPhaseSpace q`. -/
theorem timoshenko_norm_sq_eq {q : TimoshenkoCoefficients} (U : TimoshenkoPhaseSpace q) :
    ‖U‖ ^ 2 = q.ρ₁ * ‖U.uDot‖ ^ 2 + q.ρ₂ * ‖U.vDot‖ ^ 2 + q.κ₁ * ‖timoshenkoShear q U‖ ^ 2 +
      q.b₁ * ‖timoshenkoNeumannRpow q (1 / 2) U.v‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), timoshenko_inner_eq]
  simp only [RCLike.re_to_complex, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, re_inner_self_c]

/-- Total mechanical energy functional $\mathfrak{E}_1(U) = \frac{1}{2} \|U\|_{\mathcal{H}_1}^2$.
-/
def timoshenkoEnergy (q : TimoshenkoCoefficients) (U : TimoshenkoPhaseSpace q) : ℝ :=
  (1 / 2 : ℝ) * ‖U‖ ^ 2

@[simp, grind =]
theorem timoshenkoEnergy_apply (q : TimoshenkoCoefficients) (U : TimoshenkoPhaseSpace q) :
    timoshenkoEnergy q U = (1 / 2 : ℝ) * ‖U‖ ^ 2 := by rfl

theorem timoshenkoEnergy_def (q : TimoshenkoCoefficients) :
    timoshenkoEnergy q = fun U : TimoshenkoPhaseSpace q ↦ (1 / 2 : ℝ) * ‖U‖ ^ 2 := by rfl

/-- Expanded four-term mechanical energy formula on `TimoshenkoPhaseSpace q`. -/
theorem timoshenkoEnergy_eq (q : TimoshenkoCoefficients) (U : TimoshenkoPhaseSpace q) :
    timoshenkoEnergy q U = (1 / 2 : ℝ) * (
      q.ρ₁ * ‖U.uDot‖ ^ 2 + q.ρ₂ * ‖U.vDot‖ ^ 2 + q.κ₁ * ‖timoshenkoShear q U‖ ^ 2 +
      q.b₁ * ‖timoshenkoNeumannRpow q (1 / 2) U.v‖ ^ 2) := by
  rw [timoshenkoEnergy_apply, timoshenko_norm_sq_eq]

/-! ### 3. Component Coercivity Bounds and Completeness of $\mathcal{H}_1$ -/

section ComponentBoundsAndCompleteness

variable {q : TimoshenkoCoefficients}

private lemma le_sqrt_inv_mul {c x y : ℝ} (hc : 0 < c) (hy : 0 ≤ y) (h : c * x ^ 2 ≤ y ^ 2) :
    x ≤ Real.sqrt c⁻¹ * y := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) hy) ?_
  rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hc.le)]
  exact (eq_inv_mul_iff_mul_eq₀ hc.ne' |>.mpr rfl).le.trans
    (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hc.le))

/-- Coercivity bound on the transverse velocity norm $\|u_t\| \le \rho_1^{-1/2} \|U\|$. -/
theorem timoshenko_norm_uDot_le (U : TimoshenkoPhaseSpace q) :
    ‖U.uDot‖ ≤ Real.sqrt q.ρ₁⁻¹ * ‖U‖ := by
  refine le_sqrt_inv_mul q.hρ₁ (norm_nonneg _) ?_; rw [timoshenko_norm_sq_eq]
  linarith [mul_nonneg q.hρ₂.le (sq_nonneg ‖U.vDot‖),
    mul_nonneg q.hκ₁.le (sq_nonneg ‖timoshenkoShear q U‖),
    mul_nonneg q.hb₁.le (sq_nonneg ‖timoshenkoNeumannRpow q (1 / 2) U.v‖)]

/-- Coercivity bound on the angular velocity norm $\|v_t\| \le \rho_2^{-1/2} \|U\|$. -/
theorem timoshenko_norm_vDot_le (U : TimoshenkoPhaseSpace q) :
    ‖U.vDot‖ ≤ Real.sqrt q.ρ₂⁻¹ * ‖U‖ := by
  refine le_sqrt_inv_mul q.hρ₂ (norm_nonneg _) ?_; rw [timoshenko_norm_sq_eq]
  linarith [mul_nonneg q.hρ₁.le (sq_nonneg ‖U.uDot‖),
    mul_nonneg q.hκ₁.le (sq_nonneg ‖timoshenkoShear q U‖),
    mul_nonneg q.hb₁.le (sq_nonneg ‖timoshenkoNeumannRpow q (1 / 2) U.v‖)]

/-- Coercivity bound on the shear strain norm $\|u_x - v\| \le \kappa_1^{-1/2} \|U\|$. -/
theorem timoshenko_norm_shear_le (U : TimoshenkoPhaseSpace q) :
    ‖timoshenkoShear q U‖ ≤ Real.sqrt q.κ₁⁻¹ * ‖U‖ := by
  refine le_sqrt_inv_mul q.hκ₁ (norm_nonneg _) ?_; rw [timoshenko_norm_sq_eq]
  linarith [mul_nonneg q.hρ₁.le (sq_nonneg ‖U.uDot‖), mul_nonneg q.hρ₂.le (sq_nonneg ‖U.vDot‖),
    mul_nonneg q.hb₁.le (sq_nonneg ‖timoshenkoNeumannRpow q (1 / 2) U.v‖)]

/-- Coercivity bound on the rotation half-power norm $\|A_*^{1/2} v\| \le b_1^{-1/2} \|U\|$. -/
theorem timoshenko_norm_neumannHalf_v_le (U : TimoshenkoPhaseSpace q) :
    ‖timoshenkoNeumannRpow q (1 / 2) U.v‖ ≤ Real.sqrt q.b₁⁻¹ * ‖U‖ := by
  refine le_sqrt_inv_mul q.hb₁ (norm_nonneg _) ?_; rw [timoshenko_norm_sq_eq]
  linarith [mul_nonneg q.hρ₁.le (sq_nonneg ‖U.uDot‖), mul_nonneg q.hρ₂.le (sq_nonneg ‖U.vDot‖),
    mul_nonneg q.hκ₁.le (sq_nonneg ‖timoshenkoShear q U‖)]

/-- Poincaré coercivity bound on the rotation $L^2$-norm $\|v\|$. -/
theorem timoshenko_norm_v_le (U : TimoshenkoPhaseSpace q) :
    ‖(U.v : intervalZeroMeanL2 0 q.l q.hl)‖ ≤ ((q.l / Real.pi) * Real.sqrt q.b₁⁻¹) * ‖U‖ := by
  have hp := norm_le_mul_norm_neumannZeroMeanDeriv1D 0 q.l q.hl U.v
  rw [sub_zero, norm_neumannZeroMeanDeriv1D] at hp
  exact hp.trans <| (mul_le_mul_of_nonneg_left (timoshenko_norm_neumannHalf_v_le U)
    (div_nonneg q.hl.le Real.pi_pos.le)).trans_eq (by ring)

/-- Coercivity bound on the displacement half-power norm $\|A^{1/2} u\|$. -/
theorem timoshenko_norm_dirichletHalf_u_le (U : TimoshenkoPhaseSpace q) :
    ‖timoshenkoDirichletRpow q (1 / 2) U.u‖ ≤
      (Real.sqrt q.κ₁⁻¹ + (q.l / Real.pi) * Real.sqrt q.b₁⁻¹) * ‖U‖ := by
  rw [← norm_dirichletDeriv1D 0 q.l q.hl U.u]
  have hsp : timoshenkoDirichletDeriv q U.u =
      timoshenkoShear q U + (U.v : intervalZeroMeanL2 0 q.l q.hl) := by
    rw [timoshenkoShear_apply]; abel
  linarith [hsp ▸ norm_add_le (timoshenkoShear q U) (U.v : intervalZeroMeanL2 0 q.l q.hl),
    timoshenko_norm_shear_le U, timoshenko_norm_v_le U]

/-- Poincaré coercivity bound on the displacement $L^2$-norm $\|u\|$. -/
theorem timoshenko_norm_u_le (U : TimoshenkoPhaseSpace q) :
    ‖(U.u : intervalL2 0 q.l)‖ ≤
      ((q.l / Real.pi) * (Real.sqrt q.κ₁⁻¹ + (q.l / Real.pi) * Real.sqrt q.b₁⁻¹)) * ‖U‖ := by
  have hp := norm_le_mul_norm_dirichletDeriv1D 0 q.l q.hl U.u
  rw [sub_zero, norm_dirichletDeriv1D] at hp
  exact hp.trans <| (mul_le_mul_of_nonneg_left (timoshenko_norm_dirichletHalf_u_le U)
    (div_nonneg q.hl.le Real.pi_pos.le)).trans_eq (by ring)

/-- Upper comparison of $\|U\|_{\mathcal{H}_1}^2$ by component velocity and derivative norms. -/
theorem timoshenko_norm_sq_le_components (U : TimoshenkoPhaseSpace q) :
    ‖U‖ ^ 2 ≤ q.ρ₁ * ‖U.uDot‖ ^ 2 + q.ρ₂ * ‖U.vDot‖ ^ 2 +
      2 * q.κ₁ * ‖timoshenkoDirichletDeriv q U.u‖ ^ 2 +
      (q.b₁ + 2 * q.κ₁ * (q.l / Real.pi) ^ 2) * ‖timoshenkoNeumannDeriv q U.v‖ ^ 2 := by
  have htri : ‖timoshenkoShear q U‖ ≤
      ‖timoshenkoDirichletDeriv q U.u‖ + (q.l / Real.pi) * ‖timoshenkoNeumannDeriv q U.v‖ := by
    have hp := norm_le_mul_norm_neumannZeroMeanDeriv1D 0 q.l q.hl U.v; rw [sub_zero] at hp
    rw [timoshenkoShear_apply]; exact (norm_sub_le _ _).trans (add_le_add le_rfl hp)
  have hsh : ‖timoshenkoShear q U‖ ^ 2 ≤ 2 * ‖timoshenkoDirichletDeriv q U.u‖ ^ 2 +
      2 * (q.l / Real.pi) ^ 2 * ‖timoshenkoNeumannDeriv q U.v‖ ^ 2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
      sq_nonneg (‖timoshenkoDirichletDeriv q U.u‖ -
        (q.l / Real.pi) * ‖timoshenkoNeumannDeriv q U.v‖)]
  rw [timoshenko_norm_sq_eq, ← norm_neumannZeroMeanDeriv1D 0 q.l q.hl U.v]
  nlinarith [mul_le_mul_of_nonneg_left hsh q.hκ₁.le]

private lemma cauchySeq_map_le {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {f : ℕ → α} (g : α → β) {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ n m, dist (g (f n)) (g (f m)) ≤ C * dist (f n) (f m))
    (hf : CauchySeq f) : CauchySeq (fun n ↦ g (f n)) := by
  rw [Metric.cauchySeq_iff] at hf ⊢; intro ε hε
  by_cases hC0 : C = 0
  · exact ⟨0, fun n _ m _ ↦ (hg n m).trans_lt (by rw [hC0, zero_mul]; exact hε)⟩
  · have hCp := lt_of_le_of_ne hC (Ne.symm hC0)
    obtain ⟨N, hN⟩ := hf (ε / C) (div_pos hε hCp)
    exact ⟨N, fun n hn m hm ↦ (hg n m).trans_lt <|
      (mul_lt_mul_of_pos_left (hN n hn m hm) hCp).trans_eq (mul_div_cancel₀ ε hC0)⟩

/-- Completeness of the Hilbert phase space `TimoshenkoPhaseSpace q`. -/
instance instCompleteSpaceTimoshenkoPhaseSpace (q : TimoshenkoCoefficients) :
    CompleteSpace (TimoshenkoPhaseSpace q) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  obtain ⟨uDotL, huDotL⟩ := cauchySeq_tendsto_of_complete <|
    cauchySeq_map_le (·.uDot) (Real.sqrt_nonneg _) (fun n m ↦ by
      simpa only [dist_eq_norm, ← TimoshenkoPhaseSpace.sub_uDot] using
        timoshenko_norm_uDot_le (f n - f m)) hf
  obtain ⟨vDotL, hvDotL⟩ := cauchySeq_tendsto_of_complete <|
    cauchySeq_map_le (·.vDot) (Real.sqrt_nonneg _) (fun n m ↦ by
      simpa only [dist_eq_norm, ← TimoshenkoPhaseSpace.sub_vDot] using
        timoshenko_norm_vDot_le (f n - f m)) hf
  obtain ⟨duL, hduL⟩ := cauchySeq_tendsto_of_complete <|
    cauchySeq_map_le (fun U : TimoshenkoPhaseSpace q ↦ timoshenkoDirichletDeriv q U.u)
      (C := Real.sqrt q.κ₁⁻¹ + (q.l / Real.pi) * Real.sqrt q.b₁⁻¹)
      (by have := q.hl.le; positivity) (fun n m ↦ by
        simpa only [dist_eq_norm, ← map_sub, ← TimoshenkoPhaseSpace.sub_u, norm_dirichletDeriv1D]
          using timoshenko_norm_dirichletHalf_u_le (f n - f m)) hf
  obtain ⟨nvL, hnvL⟩ := cauchySeq_tendsto_of_complete <|
    cauchySeq_map_le (fun U : TimoshenkoPhaseSpace q ↦ timoshenkoNeumannDeriv q U.v)
      (Real.sqrt_nonneg _) (fun n m ↦ by
        simpa only [dist_eq_norm, ← map_sub, ← TimoshenkoPhaseSpace.sub_v,
          norm_neumannZeroMeanDeriv1D] using timoshenko_norm_neumannHalf_v_le (f n - f m)) hf
  obtain ⟨uL, huL⟩ := (dirichletDeriv1D_bijective 0 q.l q.hl).2 duL
  obtain ⟨vL, hvL⟩ := (neumannZeroMeanDeriv1D_bijective 0 q.l q.hl).2 nvL
  let U : TimoshenkoPhaseSpace q := ⟨uL, uDotL, vL, vDotL⟩
  refine ⟨U, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have h1 := (tendsto_iff_norm_sub_tendsto_zero.mp huDotL).pow 2
  have h2 := (tendsto_iff_norm_sub_tendsto_zero.mp hvDotL).pow 2
  have h3 := (tendsto_iff_norm_sub_tendsto_zero.mp hduL).pow 2
  have h4 := (tendsto_iff_norm_sub_tendsto_zero.mp hnvL).pow 2
  have hbound : Tendsto (fun n ↦ q.ρ₁ * ‖(f n).uDot - uDotL‖ ^ 2 +
      q.ρ₂ * ‖(f n).vDot - vDotL‖ ^ 2 + 2 * q.κ₁ * ‖timoshenkoDirichletDeriv q (f n).u - duL‖ ^ 2 +
      (q.b₁ + 2 * q.κ₁ * (q.l / Real.pi) ^ 2) *
        ‖timoshenkoNeumannDeriv q (f n).v - nvL‖ ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow two_ne_zero, mul_zero, add_zero] using
      (((h1.const_mul _).add (h2.const_mul _)).add (h3.const_mul _)).add (h4.const_mul _)
  have hsq : Tendsto (fun n ↦ ‖f n - U‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound (fun _ ↦ sq_nonneg _)
      fun n ↦ by
        have hc := timoshenko_norm_sq_le_components (f n - U)
        rw [TimoshenkoPhaseSpace.sub_uDot, TimoshenkoPhaseSpace.sub_vDot,
          TimoshenkoPhaseSpace.sub_u, TimoshenkoPhaseSpace.sub_v,
          map_sub (timoshenkoDirichletDeriv q), (timoshenkoNeumannDeriv q).map_sub] at hc
        simpa only [U, huL, hvL] using hc
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt

end ComponentBoundsAndCompleteness

end Papers.arxiv_2510_09865
