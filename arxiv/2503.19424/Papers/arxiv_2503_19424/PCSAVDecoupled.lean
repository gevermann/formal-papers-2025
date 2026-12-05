module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruonan Cao, Nianyu Yi, "A linear,
   unconditionally stable, second order decoupled method for the Ericksen-Leslie model with SAV
   approach", arXiv:2503.19424, https://arxiv.org/abs/2503.19424. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_19424.PCSAVScheme

/-!
# Decoupled Implementation of the PCSAV Scheme

Formalization of Section 2.4 (`\label{sec:PCSAV.1}`, `\eqref{Kn+1}`–`\eqref{Bn+1}`) of Cao–Yi
(`arXiv:2503.19424`): splitting of the coupled BDF2 PCSAV system `Scheme 2.1` into five
decoupled linear subproblems (`\eqref{PCSAV Subproblem 1}`–`\eqref{PCSAV Subproblem 6}`,
`\eqref{2stwhat}`–`\eqref{2stwbre}`, `\eqref{2stK^n+1}`–`\eqref{Bn+1}`), positivity of the
scalar SAV coefficient $A^{n+1} > 0$, unique solvability of $A^{n+1} K^{n+1} = B^{n+1}$, and
exact algebraic equivalence between the decoupled subproblems and the coupled step `IsPCSAVStep`.

## Main declarations

- `Papers.arxiv_2503_19424.recombineVec`, `Papers.arxiv_2503_19424.recombineScalar`,
  `Papers.arxiv_2503_19424.qFromDirector`: linear SAV splitting ansätze (`\eqref{hatbreve}`,
  `\eqref{eqw}`, `\eqref{q2stPCSAV}`).
- `Papers.arxiv_2503_19424.pcsavCoeffA`, `Papers.arxiv_2503_19424.pcsavCoeffB`,
  `Papers.arxiv_2503_19424.IsPCSAVDecoupledStep`: decoupled subproblems Steps 1–5
  (`\eqref{PCSAV Subproblem 1}`–`\eqref{Bn+1}`).
- `Papers.arxiv_2503_19424.pcsav_director_decoupled_term_nonneg`,
  `Papers.arxiv_2503_19424.pcsav_velocity_decoupled_term_nonneg`,
  `Papers.arxiv_2503_19424.pcsav_coeffA_pos`,
  `Papers.arxiv_2503_19424.pcsav_existsUnique_kNext`: positivity of $A^{n+1}$ and unique
  solvability of $A^{n+1} K^{n+1} = B^{n+1}$.
- `Papers.arxiv_2503_19424.pcsav_pressure_poisson_hat`,
  `Papers.arxiv_2503_19424.pcsav_pressure_poisson_breve`: pressure Poisson equations
  (`\eqref{BDFphat}`, `\eqref{BDFpbreve}`).
- `Papers.arxiv_2503_19424.pcsav_decoupled_implies_coupled`: recombination equivalence from
  `IsPCSAVDecoupledStep` to `IsPCSAVStep`.

## Source correspondence

- `review1_SAVFEM4NLCF.tex` (`arXiv:2503.19424`), Section 2.4:
  - Splitting ansätze `\eqref{hatbreve}`, `\eqref{eqw}`, `\eqref{q2stPCSAV}`:
    `recombineVec`, `recombineScalar`, `qFromDirector`.
  - Steps 1–5 `\eqref{PCSAV Subproblem 1}`–`\eqref{Bn+1}`: `IsPCSAVDecoupledStep`,
    `pcsavCoeffA`, `pcsavCoeffB`.
  - Pressure Poisson equations `\eqref{BDFphat}`–`\eqref{BDFpbreve}`:
    `pcsav_pressure_poisson_hat`, `pcsav_pressure_poisson_breve`.
  - Unique solvability proof (`A^{n+1} > 0`): `pcsav_wBreve_inner_identity`,
    `pcsav_dBreve_wBreve_inner_identity`, `pcsav_director_decoupled_term_nonneg`,
    `pcsav_velocity_decoupled_term_nonneg`, `pcsav_coeffA_pos`, `pcsav_existsUnique_kNext`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2503_19424

open MeasureTheory Set Filter
open scoped ContDiff RealInnerProductSpace Topology

section LinearRecombination

variable {d : ℕ}

/-- Linear SAV splitting ansatz $\phi^{n+1} = \hat{\phi}^{n+1} + K^{n+1} \breve{\phi}^{n+1}$
(`\eqref{hatbreve}`, `\eqref{eqw}`) for vector fields. -/
def recombineVec (vHat vBreve : SpaceVec d → SpaceVec d) (k : ℝ)
    (x : SpaceVec d) : SpaceVec d :=
  vHat x + k • vBreve x

/-- Linear SAV splitting ansatz $p^{n+1} = \hat{p}^{n+1} + K^{n+1} \breve{p}^{n+1}$
(`\eqref{hatbreve}`) for scalar fields. -/
def recombineScalar (pHat pBreve : SpaceVec d → ℝ) (k : ℝ) (x : SpaceVec d) : ℝ :=
  pHat x + k * pBreve x

/-- Direct update of $q^{n+1}$ from $\mathbf{d}^{n+1}$ (`\eqref{q2stPCSAV}`):
$q^{n+1} = \frac{4}{3}q^n - \frac{1}{3}q^{n-1} +
\frac{2}{3\varepsilon^2}(\tilde{\mathbf{d}}^{n+1})^t
(3\mathbf{d}^{n+1} - 4\mathbf{d}^n + \mathbf{d}^{n-1})$.
-/
def qFromDirector (ε : ℝ) (qPrev qCurr : SpaceVec d → ℝ)
    (dPrev dCurr dNext : SpaceVec d → SpaceVec d) (x : SpaceVec d) : ℝ :=
  (4 / 3 : ℝ) * qCurr x - (1 / 3 : ℝ) * qPrev x +
    (2 / (3 * ε ^ 2)) * ⟪extrap2Vec dPrev dCurr x, bdf2DiffVec dNext dCurr dPrev x⟫

/-- Unfolding lemma for `recombineVec`. -/
theorem recombineVec_def (vHat vBreve : SpaceVec d → SpaceVec d) (k : ℝ) (x : SpaceVec d) :
    recombineVec vHat vBreve k x = vHat x + k • vBreve x := rfl

/-- Unfolding lemma for `recombineScalar`. -/
theorem recombineScalar_def (pHat pBreve : SpaceVec d → ℝ) (k : ℝ) (x : SpaceVec d) :
    recombineScalar pHat pBreve k x = pHat x + k * pBreve x := rfl

/-- Unfolding lemma for `qFromDirector`. -/
theorem qFromDirector_def (ε : ℝ) (qPrev qCurr : SpaceVec d → ℝ)
    (dPrev dCurr dNext : SpaceVec d → SpaceVec d) (x : SpaceVec d) :
    qFromDirector ε qPrev qCurr dPrev dCurr dNext x =
      (4 / 3 : ℝ) * qCurr x - (1 / 3 : ℝ) * qPrev x +
        (2 / (3 * ε ^ 2)) * ⟪extrap2Vec dPrev dCurr x, bdf2DiffVec dNext dCurr dPrev x⟫ := rfl

/-- Divergence of a scalar gradient equals the scalar Laplacian:
$\nabla \cdot (\nabla \phi) = \Delta \phi$. -/
theorem divVec_gradScalar_eq_laplacianScalar (φ : SpaceVec d → ℝ) (x : SpaceVec d) :
    divVec (gradScalar φ) x = laplacianScalar φ x := rfl

/-- Linearity of `bdf2DiffVec` under `recombineVec`. -/
theorem bdf2DiffVec_recombineVec (vHat vBreve vCurr vPrev : SpaceVec d → SpaceVec d)
    (k : ℝ) (x : SpaceVec d) :
    bdf2DiffVec (recombineVec vHat vBreve k) vCurr vPrev x =
      bdf2DiffVec vHat vCurr vPrev x + (3 * k) • vBreve x := by
  simp only [bdf2DiffVec_def, recombineVec_def]
  module

/-- Linearity of `gradScalar` under `recombineScalar`. -/
theorem gradScalar_recombineScalar {pHat pBreve : SpaceVec d → ℝ}
    (hpHat : ContDiff ℝ 1 pHat) (hpBreve : ContDiff ℝ 1 pBreve) (k : ℝ) (x : SpaceVec d) :
    gradScalar (recombineScalar pHat pBreve k) x =
      gradScalar pHat x + k • gradScalar pBreve x := by
  ext j
  simp only [gradScalar_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  change (fderiv ℝ (fun y ↦ pHat y + k * pBreve y) x) (basisVec d j) = _
  have h1 := hpHat.differentiable one_ne_zero x
  have h2 := hpBreve.differentiable one_ne_zero x
  rw [fderiv_fun_add h1 (h2.const_mul k), (h2.hasFDerivAt.const_mul k).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]

/-- Linearity of `divVec` under `recombineVec`. -/
theorem divVec_recombineVec {vHat vBreve : SpaceVec d → SpaceVec d}
    (hvHat : ContDiff ℝ 1 vHat) (hvBreve : ContDiff ℝ 1 vBreve) (k : ℝ) (x : SpaceVec d) :
    divVec (recombineVec vHat vBreve k) x =
      divVec vHat x + k * divVec vBreve x := by
  simp only [divVec_def, gradVec_apply, recombineVec_def, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  have hcomp : ∀ (v : SpaceVec d → SpaceVec d), ContDiff ℝ 1 v → ∀ i : Fin d,
      DifferentiableAt ℝ (fun y ↦ v y i) x := fun v hv i ↦
    ((EuclideanSpace.proj i : SpaceVec d →L[ℝ] ℝ).contDiff.comp hv).differentiable one_ne_zero x
  have hterm : ∀ i : Fin d,
      (fderiv ℝ (fun y ↦ vHat y i + k * vBreve y i) x) (basisVec d i) =
        (fderiv ℝ (fun y ↦ vHat y i) x) (basisVec d i) +
          k * (fderiv ℝ (fun y ↦ vBreve y i) x) (basisVec d i) := by
    intro i
    have h1 := hcomp vHat hvHat i
    have h2 := hcomp vBreve hvBreve i
    rw [fderiv_fun_add h1 (h2.const_mul k), (h2.hasFDerivAt.const_mul k).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Linearity of `laplacianVec` under `recombineVec`. -/
theorem laplacianVec_recombineVec {vHat vBreve : SpaceVec d → SpaceVec d}
    (hvHat : ContDiff ℝ 2 vHat) (hvBreve : ContDiff ℝ 2 vBreve) (k : ℝ) (x : SpaceVec d) :
    laplacianVec (recombineVec vHat vBreve k) x =
      laplacianVec vHat x + k • laplacianVec vBreve x := by
  ext i
  simp only [laplacianVec_apply, laplacianScalar_def, recombineVec_def, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  have h1 : ContDiff ℝ 2 (fun y ↦ vHat y i) :=
    (EuclideanSpace.proj i : SpaceVec d →L[ℝ] ℝ).contDiff.comp hvHat
  have h2 : ContDiff ℝ 2 (fun y ↦ vBreve y i) :=
    (EuclideanSpace.proj i : SpaceVec d →L[ℝ] ℝ).contDiff.comp hvBreve
  have hterm : ∀ j : Fin d,
      (fderiv ℝ (fun y ↦ (fderiv ℝ (fun z ↦ vHat z i + k * vBreve z i) y) (basisVec d j)) x)
        (basisVec d j) =
      (fderiv ℝ (fun y ↦ (fderiv ℝ (fun z ↦ vHat z i) y) (basisVec d j)) x) (basisVec d j) +
        k * (fderiv ℝ (fun y ↦ (fderiv ℝ (fun z ↦ vBreve z i) y) (basisVec d j)) x)
          (basisVec d j) := by
    intro j
    have hd1 : Differentiable ℝ (fun z ↦ vHat z i) := h1.differentiable two_ne_zero
    have hd2 : Differentiable ℝ (fun z ↦ vBreve z i) := h2.differentiable two_ne_zero
    have hinner : (fun y ↦ (fderiv ℝ (fun z ↦ vHat z i + k * vBreve z i) y) (basisVec d j)) =
        fun y ↦ (fderiv ℝ (fun z ↦ vHat z i) y) (basisVec d j) +
          k * (fderiv ℝ (fun z ↦ vBreve z i) y) (basisVec d j) := by
      ext y
      rw [fderiv_fun_add (hd1 y) ((hd2 y).const_mul k), ((hd2 y).hasFDerivAt.const_mul k).fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul]
    have hg1 : DifferentiableAt ℝ
        (fun y ↦ (fderiv ℝ (fun z ↦ vHat z i) y) (basisVec d j)) x :=
      (((h1.fderiv_right (m := 1) (by norm_num)).clm_apply
        (contDiff_const (c := basisVec d j))).differentiable one_ne_zero x)
    have hg2 : DifferentiableAt ℝ
        (fun y ↦ (fderiv ℝ (fun z ↦ vBreve z i) y) (basisVec d j)) x :=
      (((h2.fderiv_right (m := 1) (by norm_num)).clm_apply
        (contDiff_const (c := basisVec d j))).differentiable one_ne_zero x)
    rw [hinner, fderiv_fun_add hg1 (hg2.const_mul k), (hg2.hasFDerivAt.const_mul k).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Linearity of `convectVec` in its second argument under `recombineVec`. -/
theorem convectVec_recombineVec_right (u vHat vBreve : SpaceVec d → SpaceVec d)
    (hvHat : ContDiff ℝ 1 vHat) (hvBreve : ContDiff ℝ 1 vBreve) (k : ℝ) (x : SpaceVec d) :
    convectVec u (recombineVec vHat vBreve k) x =
      convectVec u vHat x + k • convectVec u vBreve x := by
  ext i
  simp only [convectVec_apply, gradVec_apply, recombineVec, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  have hcomp : ∀ (v : SpaceVec d → SpaceVec d), ContDiff ℝ 1 v →
      DifferentiableAt ℝ (fun y ↦ v y i) x := fun v hv ↦
    ((EuclideanSpace.proj i : SpaceVec d →L[ℝ] ℝ).contDiff.comp hv).differentiable one_ne_zero x
  have h1 := hcomp vHat hvHat
  have h2 := hcomp vBreve hvBreve
  rw [fderiv_fun_add h1 (h2.const_mul k), (h2.hasFDerivAt.const_mul k).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Linearity of `convectVec` in its first argument under `recombineVec`. -/
theorem convectVec_recombineVec_left (uHat uBreve dField : SpaceVec d → SpaceVec d)
    (k : ℝ) (x : SpaceVec d) :
    convectVec (recombineVec uHat uBreve k) dField x =
      convectVec uHat dField x + k • convectVec uBreve dField x := by
  ext i
  simp only [convectVec_apply, recombineVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

end LinearRecombination

section DecoupledSubproblems

variable {d : ℕ} (Ω : Set (SpaceVec d))

/-- Scalar SAV linear system coefficient $A^{n+1}$ (`\eqref{An+1}`). -/
def pcsavCoeffA (dt T tNext : ℝ)
    (uPrev uCurr dPrev dCurr wPrev wCurr uStarBreve wBreve : SpaceVec d → SpaceVec d) : ℝ :=
  (3 / (2 * dt) + 1 / T) * (savExp tNext T) ^ 2 -
    l2InnerVec Ω (convectVec (extrap2Vec uPrev uCurr) (extrap2Vec dPrev dCurr)) wBreve +
    l2InnerVec Ω (convectVec uStarBreve (extrap2Vec dPrev dCurr)) (extrap2Vec wPrev wCurr)

/-- Scalar SAV linear system right-hand side $B^{n+1}$ (`\eqref{Bn+1}`). -/
def pcsavCoeffB (dt T tNext : ℝ)
    (uPrev uCurr dPrev dCurr wPrev wCurr : SpaceVec d → SpaceVec d)
    (sPrev sCurr : ℝ)
    (uStarHat wHat : SpaceVec d → SpaceVec d) : ℝ :=
  (2 * sCurr / dt - sPrev / (2 * dt)) * savExp tNext T +
    l2InnerVec Ω (convectVec (extrap2Vec uPrev uCurr) (extrap2Vec dPrev dCurr)) wHat -
    l2InnerVec Ω (convectVec uStarHat (extrap2Vec dPrev dCurr)) (extrap2Vec wPrev wCurr)

/-- Unfolding lemma for `pcsavCoeffA`. -/
theorem pcsavCoeffA_def (dt T tNext : ℝ)
    (uPrev uCurr dPrev dCurr wPrev wCurr uStarBreve wBreve : SpaceVec d → SpaceVec d) :
    pcsavCoeffA Ω dt T tNext uPrev uCurr dPrev dCurr wPrev wCurr uStarBreve wBreve =
      (3 / (2 * dt) + 1 / T) * (savExp tNext T) ^ 2 -
        l2InnerVec Ω (convectVec (extrap2Vec uPrev uCurr) (extrap2Vec dPrev dCurr)) wBreve +
        l2InnerVec Ω (convectVec uStarBreve (extrap2Vec dPrev dCurr)) (extrap2Vec wPrev wCurr) :=
  rfl

/-- Unfolding lemma for `pcsavCoeffB`. -/
theorem pcsavCoeffB_def (dt T tNext : ℝ)
    (uPrev uCurr dPrev dCurr wPrev wCurr : SpaceVec d → SpaceVec d)
    (sPrev sCurr : ℝ)
    (uStarHat wHat : SpaceVec d → SpaceVec d) :
    pcsavCoeffB Ω dt T tNext uPrev uCurr dPrev dCurr wPrev wCurr sPrev sCurr uStarHat wHat =
      (2 * sCurr / dt - sPrev / (2 * dt)) * savExp tNext T +
        l2InnerVec Ω (convectVec (extrap2Vec uPrev uCurr) (extrap2Vec dPrev dCurr)) wHat -
        l2InnerVec Ω (convectVec uStarHat (extrap2Vec dPrev dCurr)) (extrap2Vec wPrev wCurr) := rfl

/-- Decoupled PCSAV subproblems Steps 1–5 (`\eqref{PCSAV Subproblem 1}`–`\eqref{Bn+1}`). -/
def IsPCSAVDecoupledStep (D : GaussGreenBundle d) (dt ν lam γ ε T tNext : ℝ)
    (uPrev uCurr dPrev dCurr : SpaceVec d → SpaceVec d)
    (pCurr : SpaceVec d → ℝ)
    (qPrev qCurr : SpaceVec d → ℝ)
    (wPrev wCurr : SpaceVec d → SpaceVec d)
    (sPrev sCurr : ℝ)
    (dHat dBreve uStarHat uStarBreve uHat uBreve : SpaceVec d → SpaceVec d)
    (pHat pBreve : SpaceVec d → ℝ)
    (wHat wBreve : SpaceVec d → SpaceVec d)
    (kNext : ℝ) : Prop :=
  let uTil := extrap2Vec uPrev uCurr
  let dTil := extrap2Vec dPrev dCurr
  let wTil := extrap2Vec wPrev wCurr
  (∀ x ∈ Ω,
    (1 / (2 * dt)) • bdf2DiffVec dHat dCurr dPrev x - γ • laplacianVec dHat x +
      ((γ / 3) * (4 * qCurr x - qPrev x)) • dTil x +
      ((2 * γ / (3 * ε ^ 2)) * ⟪dTil x, bdf2DiffVec dHat dCurr dPrev x⟫) • dTil x = 0) ∧
  (∀ x ∈ Ω,
    (3 / (2 * dt)) • dBreve x + convectVec uTil dTil x - γ • laplacianVec dBreve x +
      ((2 * γ / ε ^ 2) * ⟪dTil x, dBreve x⟫) • dTil x = 0) ∧
  ((∀ x ∈ Ω,
    (1 / (2 * dt)) • bdf2DiffVec uStarHat uCurr uPrev x + convectVec uTil uStarHat x +
      (1 / 2 : ℝ) • (divVec uTil x • uStarHat x) - ν • laplacianVec uStarHat x +
      gradScalar pCurr x = 0) ∧
    (∀ x ∈ frontier Ω, uStarHat x = 0)) ∧
  ((∀ x ∈ Ω,
    (3 / (2 * dt)) • uStarBreve x + convectVec uTil uStarBreve x +
      (1 / 2 : ℝ) • (divVec uTil x • uStarBreve x) - ν • laplacianVec uStarBreve x =
      lam • gradVecTransposeMul dTil wTil x) ∧
    (∀ x ∈ frontier Ω, uStarBreve x = 0)) ∧
  ((∀ x ∈ Ω,
    (3 : ℝ) • uHat x - (3 : ℝ) • uStarHat x +
      (2 * dt) • gradScalar (fun y ↦ pHat y - pCurr y + ν * divVec uStarHat y) x = 0) ∧
    (∀ x ∈ Ω, divVec uHat x = 0) ∧
    (∀ x ∈ frontier Ω, ∑ i : Fin d, uHat x i * D.outwardNormal x i = 0)) ∧
  ((∀ x ∈ Ω,
    (3 : ℝ) • uBreve x - (3 : ℝ) • uStarBreve x +
      (2 * dt) • gradScalar (fun y ↦ pBreve y + ν * divVec uStarBreve y) x = 0) ∧
    (∀ x ∈ Ω, divVec uBreve x = 0) ∧
    (∀ x ∈ frontier Ω, ∑ i : Fin d, uBreve x i * D.outwardNormal x i = 0)) ∧
  (∀ x ∈ Ω,
    wHat x = -(1 / γ) • ((1 / (2 * dt)) • bdf2DiffVec dHat dCurr dPrev x)) ∧
  (∀ x ∈ Ω,
    wBreve x = -(1 / γ) • ((3 / (2 * dt)) • dBreve x + convectVec uTil dTil x)) ∧
  pcsavCoeffA Ω dt T tNext uPrev uCurr dPrev dCurr wPrev wCurr uStarBreve wBreve * kNext =
    pcsavCoeffB Ω dt T tNext uPrev uCurr dPrev dCurr wPrev wCurr sPrev sCurr uStarHat wHat

/-- Pressure Poisson equation `\eqref{BDFphat}` obtained by taking the divergence of
`\eqref{PCSAV Subproblem 5}` on an open domain $\Omega$. -/
theorem pcsav_pressure_poisson_hat (hΩ : IsOpen Ω)
    {dt ν : ℝ} (hdt : dt ≠ 0)
    {uStarHat uHat : SpaceVec d → SpaceVec d} {pCurr pHat : SpaceVec d → ℝ}
    (heq : ∀ x ∈ Ω,
      (3 : ℝ) • uHat x - (3 : ℝ) • uStarHat x +
        (2 * dt) • gradScalar (fun y ↦ pHat y - pCurr y + ν * divVec uStarHat y) x = 0)
    (hdiv : ∀ x ∈ Ω, divVec uHat x = 0)
    (huHat : ContDiff ℝ 1 uHat) (huStarHat : ContDiff ℝ 3 uStarHat)
    (hpHat : ContDiff ℝ 2 pHat) (hpCurr : ContDiff ℝ 2 pCurr)
    {x : SpaceVec d} (hx : x ∈ Ω) :
    laplacianScalar (fun y ↦ pHat y - pCurr y) x =
      (3 / (2 * dt)) * divVec uStarHat x -
        divVec (gradScalar (fun y ↦ ν * divVec uStarHat y)) x := by
  have h2dt : 2 * dt ≠ 0 := mul_ne_zero two_ne_zero hdt
  have hdiv_cd : ContDiff ℝ 2 (divVec uStarHat) := by
    have hvi : ∀ i : Fin d, ContDiff ℝ 3 (fun y ↦ uStarHat y i) :=
      fun i ↦ (EuclideanSpace.proj i : SpaceVec d →L[ℝ] ℝ).contDiff.comp huStarHat
    have hgrad : ∀ i : Fin d, ContDiff ℝ 2 (fun y ↦ gradVec uStarHat y i i) :=
      fun i ↦ ((hvi i).fderiv_right (m := 2) (by norm_num)).clm_apply
        (contDiff_const (c := basisVec d i))
    exact ContDiff.sum fun i _ ↦ hgrad i
  have hg_cd : ContDiff ℝ 1 (gradScalar (fun y ↦ pHat y - pCurr y + ν * divVec uStarHat y)) := by
    have hphi : ContDiff ℝ 2 (fun y ↦ pHat y - pCurr y + ν * divVec uStarHat y) :=
      (hpHat.sub hpCurr).add (hdiv_cd.const_smul ν)
    exact (EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff.comp
      (contDiff_pi.mpr fun j ↦
        ((hphi.fderiv_right (m := 1) (by norm_num)).clm_apply
          (contDiff_const (c := basisVec d j))))
  have hdiv0 : divVec (fun y ↦ (3 : ℝ) • uHat y - (3 : ℝ) • uStarHat y +
      (2 * dt) • gradScalar (fun z ↦ pHat z - pCurr z + ν * divVec uStarHat z) y) x = 0 := by
    change ∑ j : Fin d, (fderiv ℝ (fun y ↦ ((3 : ℝ) • uHat y - (3 : ℝ) • uStarHat y +
        (2 * dt) • gradScalar (fun z ↦ pHat z - pCurr z + ν * divVec uStarHat z) y) j) x)
      (basisVec d j) = 0
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hev : (fun y ↦ ((3 : ℝ) • uHat y - (3 : ℝ) • uStarHat y +
        (2 * dt) • gradScalar (fun z ↦ pHat z - pCurr z + ν * divVec uStarHat z) y) j) =ᶠ[nhds x]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      simp [heq y hy]
    rw [hev.fderiv_eq]
    simp
  have hlin : divVec (fun y ↦ (3 : ℝ) • uHat y - (3 : ℝ) • uStarHat y +
      (2 * dt) • gradScalar (fun z ↦ pHat z - pCurr z + ν * divVec uStarHat z) y) x =
      3 * divVec uHat x - 3 * divVec uStarHat x +
        (2 * dt) * (laplacianScalar (fun z ↦ pHat z - pCurr z) x +
          divVec (gradScalar (fun z ↦ ν * divVec uStarHat z)) x) := by
    simp only [divVec_def, gradVec_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]
    have hcomp : ∀ (v : SpaceVec d → SpaceVec d), ContDiff ℝ 1 v → ∀ j : Fin d,
        DifferentiableAt ℝ (fun y ↦ v y j) x := fun v hv j ↦
      ((EuclideanSpace.proj j : SpaceVec d →L[ℝ] ℝ).contDiff.comp hv).differentiable one_ne_zero x
    have hterm : ∀ j : Fin d,
        (fderiv ℝ (fun y ↦ 3 * uHat y j - 3 * uStarHat y j +
          (2 * dt) * (gradScalar (fun z ↦ pHat z - pCurr z + ν * divVec uStarHat z) y) j) x)
          (basisVec d j) =
        3 * (fderiv ℝ (fun y ↦ uHat y j) x) (basisVec d j) -
          3 * (fderiv ℝ (fun y ↦ uStarHat y j) x) (basisVec d j) +
          (2 * dt) * ((fderiv ℝ (fun y ↦ (gradScalar (fun z ↦ pHat z - pCurr z) y) j) x)
              (basisVec d j) +
            (fderiv ℝ (fun y ↦ (gradScalar (fun z ↦ ν * divVec uStarHat z) y) j) x)
              (basisVec d j)) := by
      intro j
      have h1 := hcomp uHat huHat j
      have h2 := hcomp uStarHat (huStarHat.of_le (by norm_num)) j
      have h3 := hcomp _ hg_cd j
      have h12 : DifferentiableAt ℝ (fun y ↦ 3 * uHat y j - 3 * uStarHat y j) x :=
        (h1.const_mul 3).sub (h2.const_mul 3)
      have hg_split :
          (fun y ↦ (gradScalar (fun z ↦ pHat z - pCurr z + ν * divVec uStarHat z) y) j) =
          fun y ↦ (gradScalar (fun z ↦ pHat z - pCurr z) y) j +
            (gradScalar (fun z ↦ ν * divVec uStarHat z) y) j := by
        ext y
        simp only [gradScalar_apply]
        have hnu : Differentiable ℝ (fun z ↦ ν * divVec uStarHat z) :=
          (hdiv_cd.const_smul ν).differentiable two_ne_zero
        rw [fderiv_fun_add ((hpHat.sub hpCurr).differentiable two_ne_zero y) (hnu y)]
        simp only [add_apply]
      have ha : DifferentiableAt ℝ (fun y ↦ (gradScalar (fun z ↦ pHat z - pCurr z) y) j) x := by
        have hcd : ContDiff ℝ 1 (gradScalar (fun z ↦ pHat z - pCurr z)) :=
          (EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff.comp
            (contDiff_pi.mpr fun k ↦
              (((hpHat.sub hpCurr).fderiv_right (m := 1) (by norm_num)).clm_apply
                (contDiff_const (c := basisVec d k))))
        exact hcomp _ hcd j
      have hb :
          DifferentiableAt ℝ (fun y ↦ (gradScalar (fun z ↦ ν * divVec uStarHat z) y) j) x := by
        have hcd : ContDiff ℝ 1 (gradScalar (fun z ↦ ν * divVec uStarHat z)) :=
          (EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff.comp
            (contDiff_pi.mpr fun k ↦
              (((hdiv_cd.const_smul ν).fderiv_right (m := 1) (by norm_num)).clm_apply
                (contDiff_const (c := basisVec d k))))
        exact hcomp _ hcd j
      rw [fderiv_fun_add h12 (h3.const_mul (2 * dt)),
        fderiv_fun_sub (h1.const_mul 3) (h2.const_mul 3),
        (h1.hasFDerivAt.const_mul 3).fderiv, (h2.hasFDerivAt.const_mul 3).fderiv,
        (h3.hasFDerivAt.const_mul (2 * dt)).fderiv, hg_split, fderiv_fun_add ha hb]
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ hterm j) ?_
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  rw [hlin, hdiv x hx, mul_zero, zero_sub] at hdiv0
  have hmul : (1 / (2 * dt)) *
      (-(3 * divVec uStarHat x) +
        (2 * dt) * (laplacianScalar (fun z ↦ pHat z - pCurr z) x +
          divVec (gradScalar (fun z ↦ ν * divVec uStarHat z)) x)) = 0 := by
    rw [hdiv0, mul_zero]
  have hc1 : (1 / (2 * dt)) * ((2 * dt) * (laplacianScalar (fun z ↦ pHat z - pCurr z) x +
      divVec (gradScalar (fun z ↦ ν * divVec uStarHat z)) x)) =
      laplacianScalar (fun z ↦ pHat z - pCurr z) x +
        divVec (gradScalar (fun z ↦ ν * divVec uStarHat z)) x := by field_simp
  have hc2 : (1 / (2 * dt)) * (-(3 * divVec uStarHat x)) = -(3 / (2 * dt)) * divVec uStarHat x := by
    field_simp
  linear_combination hmul - hc1 - hc2

/-- Pressure Poisson equation `\eqref{BDFpbreve}` obtained by taking the divergence of
`\eqref{PCSAV Subproblem 6}` on an open domain $\Omega$. -/
theorem pcsav_pressure_poisson_breve (hΩ : IsOpen Ω)
    {dt ν : ℝ} (hdt : dt ≠ 0)
    {uStarBreve uBreve : SpaceVec d → SpaceVec d} {pBreve : SpaceVec d → ℝ}
    (heq : ∀ x ∈ Ω,
      (3 : ℝ) • uBreve x - (3 : ℝ) • uStarBreve x +
        (2 * dt) • gradScalar (fun y ↦ pBreve y + ν * divVec uStarBreve y) x = 0)
    (hdiv : ∀ x ∈ Ω, divVec uBreve x = 0)
    (huBreve : ContDiff ℝ 1 uBreve) (huStarBreve : ContDiff ℝ 3 uStarBreve)
    (hpBreve : ContDiff ℝ 2 pBreve)
    {x : SpaceVec d} (hx : x ∈ Ω) :
    laplacianScalar pBreve x =
      (3 / (2 * dt)) * divVec uStarBreve x -
        divVec (gradScalar (fun y ↦ ν * divVec uStarBreve y)) x := by
  have hp0 : ContDiff ℝ 2 (fun _ : SpaceVec d ↦ (0 : ℝ)) := contDiff_const
  have h := pcsav_pressure_poisson_hat Ω hΩ hdt
    (uStarHat := uStarBreve) (uHat := uBreve) (pCurr := fun _ ↦ 0) (pHat := pBreve)
    (fun y hy ↦ by simpa using heq y hy) hdiv huBreve huStarBreve hpBreve hp0 hx
  simpa using h

/-- Identity for $-\left(\tilde{\mathbf{u}}^{n+1}\cdot\nabla\tilde{\mathbf{d}}^{n+1},
\breve{\mathbf{w}}^{n+1}\right)$ in Section 2.4 (`\eqref{2stwbre}`). -/
theorem pcsav_wBreve_inner_identity
    {dt γ : ℝ} (hdt : dt ≠ 0) (hγ : γ ≠ 0)
    {uPrev uCurr dPrev dCurr dBreve wBreve : SpaceVec d → SpaceVec d}
    (hwBreve : ∀ x ∈ Ω,
      wBreve x = -(1 / γ) • ((3 / (2 * dt)) • dBreve x +
        convectVec (extrap2Vec uPrev uCurr) (extrap2Vec dPrev dCurr) x))
    (hint_w_sq : IntegrableOn (fun x ↦ ‖wBreve x‖ ^ 2) Ω)
    (hint_db_w : IntegrableOn (fun x ↦ ⟪dBreve x, wBreve x⟫) Ω)
    (hint_conv_w : IntegrableOn
      (fun x ↦ ⟪convectVec (extrap2Vec uPrev uCurr) (extrap2Vec dPrev dCurr) x, wBreve x⟫) Ω) :
    -l2InnerVec Ω (convectVec (extrap2Vec uPrev uCurr) (extrap2Vec dPrev dCurr)) wBreve =
      γ * l2NormSqVec Ω wBreve + (3 / (2 * dt)) * l2InnerVec Ω dBreve wBreve := by
  let uTil := extrap2Vec uPrev uCurr
  let dTil := extrap2Vec dPrev dCurr
  have h2dt : 2 * dt ≠ 0 := mul_ne_zero two_ne_zero hdt
  have hpt : ∀ x ∈ Ω,
      γ * ‖wBreve x‖ ^ 2 + (3 / (2 * dt)) * ⟪dBreve x, wBreve x⟫ +
        ⟪convectVec uTil dTil x, wBreve x⟫ = 0 := by
    intro x hx
    have h0 : ⟪wBreve x, wBreve x⟫ =
        ⟪-(1 / γ) • ((3 / (2 * dt)) • dBreve x + convectVec uTil dTil x), wBreve x⟫ :=
      congrArg (fun z ↦ ⟪z, wBreve x⟫) (hwBreve x hx)
    rw [real_inner_self_eq_norm_sq, inner_smul_left, inner_add_left, inner_smul_left,
      RCLike.conj_to_real, RCLike.conj_to_real] at h0
    have hmul : γ * (‖wBreve x‖ ^ 2 -
        -(1 / γ) * ((3 / (2 * dt)) * ⟪dBreve x, wBreve x⟫ +
          ⟪convectVec uTil dTil x, wBreve x⟫)) = 0 := by
      rw [sub_eq_zero.mpr h0, mul_zero]
    have hc : γ * (1 / γ) = 1 := by field_simp
    linear_combination hmul - ((3 / (2 * dt)) * ⟪dBreve x, wBreve x⟫ +
      ⟪convectVec uTil dTil x, wBreve x⟫) * hc
  have h0 : ∫ x in Ω,
      ((γ * ‖wBreve x‖ ^ 2 + (3 / (2 * dt)) * ⟪dBreve x, wBreve x⟫) +
        ⟪convectVec uTil dTil x, wBreve x⟫) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero hpt
  have h12 : IntegrableOn
      (fun x ↦ γ * ‖wBreve x‖ ^ 2 + (3 / (2 * dt)) * ⟪dBreve x, wBreve x⟫) Ω :=
    (hint_w_sq.const_mul γ).add (hint_db_w.const_mul (3 / (2 * dt)))
  rw [integral_add h12 hint_conv_w,
    integral_add (hint_w_sq.const_mul γ) (hint_db_w.const_mul (3 / (2 * dt))),
    integral_const_mul, integral_const_mul] at h0
  simp only [← l2NormSqVec_def, ← l2InnerVec_def] at h0
  linarith

/-- Identity for $(\breve{\mathbf{d}}^{n+1}, \breve{\mathbf{w}}^{n+1})$ in Section 2.4. -/
theorem pcsav_dBreve_wBreve_inner_identity
    {D : GaussGreenBundle d} (hGG : IsGaussGreenBoundaryDomain Ω D)
    {dt γ ε : ℝ} (hγ : γ ≠ 0)
    {uPrev uCurr dPrev dCurr dBreve wBreve : SpaceVec d → SpaceVec d}
    (hdBreve_eq : ∀ x ∈ Ω,
      (3 / (2 * dt)) • dBreve x +
        convectVec (extrap2Vec uPrev uCurr) (extrap2Vec dPrev dCurr) x -
        γ • laplacianVec dBreve x +
        ((2 * γ / ε ^ 2) * ⟪extrap2Vec dPrev dCurr x, dBreve x⟫) •
          extrap2Vec dPrev dCurr x = 0)
    (hwBreve_eq : ∀ x ∈ Ω,
      wBreve x = -(1 / γ) • ((3 / (2 * dt)) • dBreve x +
        convectVec (extrap2Vec uPrev uCurr) (extrap2Vec dPrev dCurr) x))
    (hdBreve : ContDiff ℝ 2 dBreve)
    (hbnd_dn : ∀ x ∈ frontier Ω,
      ∑ i : Fin d, (∑ j : Fin d, gradVec dBreve x i j * D.outwardNormal x j) * dBreve x i = 0)
    (hint_db_w : IntegrableOn (fun x ↦ ⟪dBreve x, wBreve x⟫) Ω)
    (hint_lap_db : IntegrableOn (fun x ↦ ⟪-laplacianVec dBreve x, dBreve x⟫) Ω)
    (hint_grad_db : IntegrableOn (fun x ↦ ∑ i, ∑ j, gradVec dBreve x i j ^ 2) Ω)
    (hint_proj_sq : IntegrableOn
      (fun x ↦ ⟪extrap2Vec dPrev dCurr x, dBreve x⟫ ^ 2) Ω) :
    l2InnerVec Ω dBreve wBreve =
      l2NormSqMat Ω (gradVec dBreve) +
        (2 / ε ^ 2) * l2NormSqScalar Ω (fun x ↦ ⟪extrap2Vec dPrev dCurr x, dBreve x⟫) := by
  let uTil := extrap2Vec uPrev uCurr
  let dTil := extrap2Vec dPrev dCurr
  have hlap := l2InnerVec_neg_laplacianVec_eq_l2InnerMat_gradVec hGG hdBreve
    (hdBreve.of_le one_le_two) hint_lap_db (by simpa [sq] using hint_grad_db) hbnd_dn
  rw [l2InnerMat_self] at hlap
  have hpt : ∀ x ∈ Ω,
      ⟪dBreve x, wBreve x⟫ -
        (⟪-laplacianVec dBreve x, dBreve x⟫ + (2 / ε ^ 2) * ⟪dTil x, dBreve x⟫ ^ 2) = 0 := by
    intro x hx
    have h1 := hdBreve_eq x hx
    have h2 := hwBreve_eq x hx
    have hw_rel : γ • wBreve x =
        -((3 / (2 * dt)) • dBreve x + convectVec uTil dTil x) := by
      rw [h2, smul_smul]
      have hc : γ * -(1 / γ) = -1 := by field_simp
      rw [hc, neg_one_smul]
    have hw_eq : γ • wBreve x =
        γ • (-laplacianVec dBreve x) + ((2 * γ / ε ^ 2) * ⟪dTil x, dBreve x⟫) • dTil x := by
      calc γ • wBreve x
        _ = -((3 / (2 * dt)) • dBreve x + convectVec uTil dTil x) := hw_rel
        _ = ((3 / (2 * dt)) • dBreve x + convectVec uTil dTil x - γ • laplacianVec dBreve x +
              ((2 * γ / ε ^ 2) * ⟪dTil x, dBreve x⟫) • dTil x) -
            ((3 / (2 * dt)) • dBreve x + convectVec uTil dTil x) := by rw [h1, zero_sub]
        _ = γ • (-laplacianVec dBreve x) + ((2 * γ / ε ^ 2) * ⟪dTil x, dBreve x⟫) • dTil x := by
            module
    have hin : ⟪dBreve x, γ • wBreve x⟫ =
        ⟪dBreve x, γ • (-laplacianVec dBreve x) +
          ((2 * γ / ε ^ 2) * ⟪dTil x, dBreve x⟫) • dTil x⟫ :=
      congrArg (fun z ↦ ⟪dBreve x, z⟫) hw_eq
    rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (x := dBreve x) (y := dTil x)] at hin
    have h_inner_eq : ⟪dBreve x, wBreve x⟫ =
        ⟪-laplacianVec dBreve x, dBreve x⟫ + (2 / ε ^ 2) * ⟪dTil x, dBreve x⟫ ^ 2 := by
      apply mul_left_cancel₀ hγ
      calc γ * ⟪dBreve x, wBreve x⟫
        _ = γ * ⟪dBreve x, -laplacianVec dBreve x⟫ +
              (2 * γ / ε ^ 2) * ⟪dBreve x, dTil x⟫ * ⟪dBreve x, dTil x⟫ := hin
        _ = γ * (⟪-laplacianVec dBreve x, dBreve x⟫ + (2 / ε ^ 2) * ⟪dTil x, dBreve x⟫ ^ 2) := by
            rw [real_inner_comm (x := dBreve x) (y := -laplacianVec dBreve x),
              real_inner_comm (x := dBreve x) (y := dTil x)]; ring
    exact sub_eq_zero.mpr h_inner_eq
  have h0 : ∫ x in Ω,
      (⟪dBreve x, wBreve x⟫ -
        (⟪-laplacianVec dBreve x, dBreve x⟫ + (2 / ε ^ 2) * ⟪dTil x, dBreve x⟫ ^ 2)) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero hpt
  have hadd_int : IntegrableOn
      (fun x ↦ ⟪-laplacianVec dBreve x, dBreve x⟫ +
        (2 / ε ^ 2) * ⟪dTil x, dBreve x⟫ ^ 2) Ω :=
    hint_lap_db.add (hint_proj_sq.const_mul (2 / ε ^ 2))
  rw [integral_sub hint_db_w hadd_int,
    integral_add hint_lap_db (hint_proj_sq.const_mul (2 / ε ^ 2)),
    integral_const_mul] at h0
  rw [← l2InnerVec_def, ← l2InnerVec_def, ← l2NormSqScalar_def, hlap] at h0
  linarith

/-- Nonnegativity of the director decoupled contribution
$-\left(\tilde{\mathbf{u}}^{n+1}\cdot\nabla\tilde{\mathbf{d}}^{n+1},
\breve{\mathbf{w}}^{n+1}\right) \ge 0$ in Section 2.4. -/
theorem pcsav_director_decoupled_term_nonneg
    {D : GaussGreenBundle d} (hGG : IsGaussGreenBoundaryDomain Ω D)
    {dt γ ε : ℝ} (hdt : 0 < dt) (hγ : 0 < γ)
    {uPrev uCurr dPrev dCurr dBreve wBreve : SpaceVec d → SpaceVec d}
    (hdBreve_eq : ∀ x ∈ Ω,
      (3 / (2 * dt)) • dBreve x +
        convectVec (extrap2Vec uPrev uCurr) (extrap2Vec dPrev dCurr) x -
        γ • laplacianVec dBreve x +
        ((2 * γ / ε ^ 2) * ⟪extrap2Vec dPrev dCurr x, dBreve x⟫) •
          extrap2Vec dPrev dCurr x = 0)
    (hwBreve_eq : ∀ x ∈ Ω,
      wBreve x = -(1 / γ) • ((3 / (2 * dt)) • dBreve x +
        convectVec (extrap2Vec uPrev uCurr) (extrap2Vec dPrev dCurr) x))
    (hdBreve : ContDiff ℝ 2 dBreve)
    (hbnd_dn : ∀ x ∈ frontier Ω,
      ∑ i : Fin d, (∑ j : Fin d, gradVec dBreve x i j * D.outwardNormal x j) * dBreve x i = 0)
    (hint_w_sq : IntegrableOn (fun x ↦ ‖wBreve x‖ ^ 2) Ω)
    (hint_db_w : IntegrableOn (fun x ↦ ⟪dBreve x, wBreve x⟫) Ω)
    (hint_conv_w : IntegrableOn
      (fun x ↦ ⟪convectVec (extrap2Vec uPrev uCurr) (extrap2Vec dPrev dCurr) x, wBreve x⟫) Ω)
    (hint_lap_db : IntegrableOn (fun x ↦ ⟪-laplacianVec dBreve x, dBreve x⟫) Ω)
    (hint_grad_db : IntegrableOn (fun x ↦ ∑ i, ∑ j, gradVec dBreve x i j ^ 2) Ω)
    (hint_proj_sq : IntegrableOn
      (fun x ↦ ⟪extrap2Vec dPrev dCurr x, dBreve x⟫ ^ 2) Ω) :
    0 ≤ -l2InnerVec Ω (convectVec (extrap2Vec uPrev uCurr) (extrap2Vec dPrev dCurr)) wBreve := by
  have h1 := pcsav_wBreve_inner_identity Ω hdt.ne' hγ.ne' hwBreve_eq
    hint_w_sq hint_db_w hint_conv_w
  have h2 := pcsav_dBreve_wBreve_inner_identity Ω hGG hγ.ne' hdBreve_eq hwBreve_eq
    hdBreve hbnd_dn hint_db_w hint_lap_db hint_grad_db hint_proj_sq
  have hn1 : 0 ≤ γ * l2NormSqVec Ω wBreve :=
    mul_nonneg hγ.le (l2NormSqVec_nonneg Ω wBreve)
  have hn2 : 0 ≤ (3 / (2 * dt)) * l2NormSqMat Ω (gradVec dBreve) :=
    mul_nonneg (by positivity) (l2NormSqMat_nonneg Ω (gradVec dBreve))
  have hn3 : 0 ≤ (3 / (2 * dt)) * ((2 / ε ^ 2) *
      l2NormSqScalar Ω (fun x ↦ ⟪extrap2Vec dPrev dCurr x, dBreve x⟫)) :=
    mul_nonneg (by positivity) (mul_nonneg (by positivity) (l2NormSqScalar_nonneg Ω _))
  rw [h1, h2]
  linarith

/-- Nonnegativity of the velocity decoupled contribution
$\left(\breve{\mathbf{u}}_*^{n+1}\cdot\nabla\tilde{\mathbf{d}}^{n+1},
\tilde{\mathbf{w}}^{n+1}\right) =
\frac{3}{2\lambda\Delta t}\|\breve{\mathbf{u}}_*^{n+1}\|^2 +
\frac{\nu}{\lambda}\|\nabla\breve{\mathbf{u}}_*^{n+1}\|^2 \ge 0$ in Section 2.4. -/
theorem pcsav_velocity_decoupled_term_nonneg
    {D : GaussGreenBundle d} (hGG : IsGaussGreenBoundaryDomain Ω D)
    {dt ν lam : ℝ} (hdt : 0 < dt) (hν : 0 ≤ ν) (hlam : 0 < lam)
    {uPrev uCurr dPrev dCurr wPrev wCurr uStarBreve : SpaceVec d → SpaceVec d}
    (huStarBreve_eq : ∀ x ∈ Ω,
      (3 / (2 * dt)) • uStarBreve x +
        convectVec (extrap2Vec uPrev uCurr) uStarBreve x +
        (1 / 2 : ℝ) • (divVec (extrap2Vec uPrev uCurr) x • uStarBreve x) -
        ν • laplacianVec uStarBreve x =
      lam • gradVecTransposeMul (extrap2Vec dPrev dCurr) (extrap2Vec wPrev wCurr) x)
    (hbnd_uStarBreve : ∀ x ∈ frontier Ω, uStarBreve x = 0)
    (huStarBreve : ContDiff ℝ 2 uStarBreve)
    (huCurr : ContDiff ℝ 1 uCurr) (huPrev : ContDiff ℝ 1 uPrev)
    (hint_us_sq : IntegrableOn (fun x ↦ ‖uStarBreve x‖ ^ 2) Ω)
    (hint_conv_us : IntegrableOn
      (fun x ↦ ⟪convectVec (extrap2Vec uPrev uCurr) uStarBreve x, uStarBreve x⟫) Ω)
    (hint_div_us : IntegrableOn
      (fun x ↦ ⟪divVec (extrap2Vec uPrev uCurr) x • uStarBreve x, uStarBreve x⟫) Ω)
    (hint_lap_us : IntegrableOn (fun x ↦ ⟪-laplacianVec uStarBreve x, uStarBreve x⟫) Ω)
    (hint_grad_us : IntegrableOn (fun x ↦ ∑ i, ∑ j, gradVec uStarBreve x i j ^ 2) Ω)
    (hint_stress_us : IntegrableOn
      (fun x ↦ ⟪gradVecTransposeMul (extrap2Vec dPrev dCurr) (extrap2Vec wPrev wCurr) x,
        uStarBreve x⟫) Ω) :
    0 ≤ l2InnerVec Ω (convectVec uStarBreve (extrap2Vec dPrev dCurr))
      (extrap2Vec wPrev wCurr) := by
  let uTil := extrap2Vec uPrev uCurr
  let dTil := extrap2Vec dPrev dCurr
  let wTil := extrap2Vec wPrev wCurr
  have huTil_cd : ContDiff ℝ 1 uTil := (huCurr.const_smul (2 : ℝ)).sub huPrev
  have hskew := l2InnerVec_convectVec_skew hGG huTil_cd (huStarBreve.of_le one_le_two)
    hint_conv_us hint_div_us hbnd_uStarBreve
  have hlap := l2InnerVec_neg_laplacianVec_eq_l2InnerMat_gradVec hGG huStarBreve
    (huStarBreve.of_le one_le_two) hint_lap_us (by simpa [sq] using hint_grad_us)
    (fun x hx ↦ by simp [hbnd_uStarBreve x hx])
  rw [l2InnerMat_self] at hlap
  have hpt : ∀ x ∈ Ω,
      (3 / (2 * dt)) * ‖uStarBreve x‖ ^ 2 +
        (⟪convectVec uTil uStarBreve x, uStarBreve x⟫ +
          (1 / 2 : ℝ) * ⟪divVec uTil x • uStarBreve x, uStarBreve x⟫) +
        ν * ⟪-laplacianVec uStarBreve x, uStarBreve x⟫ -
        lam * ⟪gradVecTransposeMul dTil wTil x, uStarBreve x⟫ = 0 := by
    intro x hx
    have h0 : ⟪(3 / (2 * dt)) • uStarBreve x + convectVec uTil uStarBreve x +
        (1 / 2 : ℝ) • (divVec uTil x • uStarBreve x) - ν • laplacianVec uStarBreve x,
        uStarBreve x⟫ =
        ⟪lam • gradVecTransposeMul dTil wTil x, uStarBreve x⟫ :=
      congrArg (fun z ↦ ⟪z, uStarBreve x⟫) (huStarBreve_eq x hx)
    have hneg : -(ν • laplacianVec uStarBreve x) = ν • (-laplacianVec uStarBreve x) := by
      rw [← smul_neg]
    rw [sub_eq_add_neg _ (ν • laplacianVec uStarBreve x), hneg,
      inner_add_left, inner_add_left, inner_add_left,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
      RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq] at h0
    simp only [real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith
  have h0 : ∫ x in Ω,
      ((3 / (2 * dt)) * ‖uStarBreve x‖ ^ 2 +
        (⟪convectVec uTil uStarBreve x, uStarBreve x⟫ +
          (1 / 2 : ℝ) * ⟪divVec uTil x • uStarBreve x, uStarBreve x⟫) +
        ν * ⟪-laplacianVec uStarBreve x, uStarBreve x⟫ -
        lam * ⟪gradVecTransposeMul dTil wTil x, uStarBreve x⟫) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero hpt
  have hconv_tot : IntegrableOn
      (fun x ↦ ⟪convectVec uTil uStarBreve x, uStarBreve x⟫ +
        (1 / 2 : ℝ) * ⟪divVec uTil x • uStarBreve x, uStarBreve x⟫) Ω :=
    hint_conv_us.add (hint_div_us.const_mul (1 / 2 : ℝ))
  have h12 : IntegrableOn
      (fun x ↦ (3 / (2 * dt)) * ‖uStarBreve x‖ ^ 2 +
        (⟪convectVec uTil uStarBreve x, uStarBreve x⟫ +
          (1 / 2 : ℝ) * ⟪divVec uTil x • uStarBreve x, uStarBreve x⟫)) Ω :=
    (hint_us_sq.const_mul (3 / (2 * dt))).add hconv_tot
  have h123 : IntegrableOn
      (fun x ↦ (3 / (2 * dt)) * ‖uStarBreve x‖ ^ 2 +
        (⟪convectVec uTil uStarBreve x, uStarBreve x⟫ +
          (1 / 2 : ℝ) * ⟪divVec uTil x • uStarBreve x, uStarBreve x⟫) +
        ν * ⟪-laplacianVec uStarBreve x, uStarBreve x⟫) Ω :=
    h12.add (hint_lap_us.const_mul ν)
  rw [integral_sub h123 (hint_stress_us.const_mul lam),
    integral_add h12 (hint_lap_us.const_mul ν),
    integral_add (hint_us_sq.const_mul (3 / (2 * dt))) hconv_tot,
    integral_add hint_conv_us (hint_div_us.const_mul (1 / 2 : ℝ)),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at h0
  simp only [← l2NormSqVec_def, ← l2InnerVec_def] at h0
  rw [hskew, add_zero, hlap] at h0
  have hadj := l2InnerVec_convectVec_eq Ω uStarBreve dTil wTil
  have hn1 : 0 ≤ (3 / (2 * dt)) * l2NormSqVec Ω uStarBreve :=
    mul_nonneg (by positivity) (l2NormSqVec_nonneg Ω uStarBreve)
  have hn2 : 0 ≤ ν * l2NormSqMat Ω (gradVec uStarBreve) :=
    mul_nonneg hν (l2NormSqMat_nonneg Ω (gradVec uStarBreve))
  have hlam_prod : 0 ≤ lam * l2InnerVec Ω (convectVec uStarBreve dTil) wTil := by
    rw [hadj]; linarith
  exact nonneg_of_mul_nonneg_right hlam_prod hlam

/-- Positivity of $A^{n+1} > 0$ (`\eqref{An+1}`) in Section 2.4. -/
theorem pcsav_coeffA_pos
    {D : GaussGreenBundle d} (hGG : IsGaussGreenBoundaryDomain Ω D)
    {dt ν lam γ ε T tNext : ℝ}
    (hdt : 0 < dt) (hν : 0 ≤ ν) (hlam : 0 < lam) (hγ : 0 < γ) (hT : 0 < T)
    {uPrev uCurr dPrev dCurr wPrev wCurr dBreve wBreve uStarBreve : SpaceVec d → SpaceVec d}
    (hdBreve_eq : ∀ x ∈ Ω,
      (3 / (2 * dt)) • dBreve x +
        convectVec (extrap2Vec uPrev uCurr) (extrap2Vec dPrev dCurr) x -
        γ • laplacianVec dBreve x +
        ((2 * γ / ε ^ 2) * ⟪extrap2Vec dPrev dCurr x, dBreve x⟫) •
          extrap2Vec dPrev dCurr x = 0)
    (hwBreve_eq : ∀ x ∈ Ω,
      wBreve x = -(1 / γ) • ((3 / (2 * dt)) • dBreve x +
        convectVec (extrap2Vec uPrev uCurr) (extrap2Vec dPrev dCurr) x))
    (huStarBreve_eq : ∀ x ∈ Ω,
      (3 / (2 * dt)) • uStarBreve x +
        convectVec (extrap2Vec uPrev uCurr) uStarBreve x +
        (1 / 2 : ℝ) • (divVec (extrap2Vec uPrev uCurr) x • uStarBreve x) -
        ν • laplacianVec uStarBreve x =
      lam • gradVecTransposeMul (extrap2Vec dPrev dCurr) (extrap2Vec wPrev wCurr) x)
    (hbnd_dn : ∀ x ∈ frontier Ω,
      ∑ i : Fin d, (∑ j : Fin d, gradVec dBreve x i j * D.outwardNormal x j) * dBreve x i = 0)
    (hbnd_uStarBreve : ∀ x ∈ frontier Ω, uStarBreve x = 0)
    (hdBreve : ContDiff ℝ 2 dBreve)
    (huStarBreve : ContDiff ℝ 2 uStarBreve)
    (huCurr : ContDiff ℝ 1 uCurr) (huPrev : ContDiff ℝ 1 uPrev)
    (hint_w_sq : IntegrableOn (fun x ↦ ‖wBreve x‖ ^ 2) Ω)
    (hint_db_w : IntegrableOn (fun x ↦ ⟪dBreve x, wBreve x⟫) Ω)
    (hint_conv_w : IntegrableOn
      (fun x ↦ ⟪convectVec (extrap2Vec uPrev uCurr) (extrap2Vec dPrev dCurr) x, wBreve x⟫) Ω)
    (hint_lap_db : IntegrableOn (fun x ↦ ⟪-laplacianVec dBreve x, dBreve x⟫) Ω)
    (hint_grad_db : IntegrableOn (fun x ↦ ∑ i, ∑ j, gradVec dBreve x i j ^ 2) Ω)
    (hint_proj_sq : IntegrableOn
      (fun x ↦ ⟪extrap2Vec dPrev dCurr x, dBreve x⟫ ^ 2) Ω)
    (hint_us_sq : IntegrableOn (fun x ↦ ‖uStarBreve x‖ ^ 2) Ω)
    (hint_conv_us : IntegrableOn
      (fun x ↦ ⟪convectVec (extrap2Vec uPrev uCurr) uStarBreve x, uStarBreve x⟫) Ω)
    (hint_div_us : IntegrableOn
      (fun x ↦ ⟪divVec (extrap2Vec uPrev uCurr) x • uStarBreve x, uStarBreve x⟫) Ω)
    (hint_lap_us : IntegrableOn (fun x ↦ ⟪-laplacianVec uStarBreve x, uStarBreve x⟫) Ω)
    (hint_grad_us : IntegrableOn (fun x ↦ ∑ i, ∑ j, gradVec uStarBreve x i j ^ 2) Ω)
    (hint_stress_us : IntegrableOn
      (fun x ↦ ⟪gradVecTransposeMul (extrap2Vec dPrev dCurr) (extrap2Vec wPrev wCurr) x,
        uStarBreve x⟫) Ω) :
    0 < pcsavCoeffA Ω dt T tNext uPrev uCurr dPrev dCurr wPrev wCurr uStarBreve wBreve := by
  have hd_nonneg := pcsav_director_decoupled_term_nonneg Ω hGG hdt hγ
    hdBreve_eq hwBreve_eq hdBreve hbnd_dn
    hint_w_sq hint_db_w hint_conv_w hint_lap_db hint_grad_db hint_proj_sq
  have hu_nonneg := pcsav_velocity_decoupled_term_nonneg Ω hGG hdt hν hlam
    huStarBreve_eq hbnd_uStarBreve huStarBreve huCurr huPrev
    hint_us_sq hint_conv_us hint_div_us hint_lap_us hint_grad_us hint_stress_us
  have hexp_pos : 0 < (savExp tNext T) ^ 2 := sq_pos_of_pos (savExp_pos tNext T)
  have hlead_pos : 0 < (3 / (2 * dt) + 1 / T) * (savExp tNext T) ^ 2 :=
    mul_pos (by positivity) hexp_pos
  simp only [pcsavCoeffA]
  linarith

/-- Unique solvability of the scalar SAV equation $A^{n+1} K^{n+1} = B^{n+1}$ (`\eqref{2stK^n+1}`)
whenever $A^{n+1} \neq 0$. -/
theorem pcsav_existsUnique_kNext
    {dt T tNext : ℝ}
    {uPrev uCurr dPrev dCurr wPrev wCurr uStarHat uStarBreve wHat wBreve : SpaceVec d → SpaceVec d}
    {sPrev sCurr : ℝ}
    (hA : pcsavCoeffA Ω dt T tNext uPrev uCurr dPrev dCurr wPrev wCurr uStarBreve wBreve ≠ 0) :
    ∃! kNext : ℝ,
      pcsavCoeffA Ω dt T tNext uPrev uCurr dPrev dCurr wPrev wCurr uStarBreve wBreve * kNext =
        pcsavCoeffB Ω dt T tNext uPrev uCurr dPrev dCurr wPrev wCurr sPrev sCurr uStarHat wHat := by
  refine ⟨pcsavCoeffB Ω dt T tNext uPrev uCurr dPrev dCurr wPrev wCurr sPrev sCurr uStarHat wHat /
      pcsavCoeffA Ω dt T tNext uPrev uCurr dPrev dCurr wPrev wCurr uStarBreve wBreve,
    mul_div_cancel₀ _ hA, ?_⟩
  intro y hy
  rw [eq_div_iff hA]
  linarith

/-- Exact recombination equivalence: any solution of the decoupled subproblems
`IsPCSAVDecoupledStep` (`\eqref{PCSAV Subproblem 1}`–`\eqref{Bn+1}`) recombines via
`\eqref{hatbreve}`, `\eqref{eqw}`, `\eqref{q2stPCSAV}`, `\eqref{2stseq}` to satisfy the coupled
`IsPCSAVStep` (`Scheme 2.1`, `\eqref{eq:2stPCSAV2}`–`\eqref{eq:nabu0}`). -/
theorem pcsav_decoupled_implies_coupled
    {D : GaussGreenBundle d}
    {dt ν lam γ ε T tNext : ℝ} (hdt : dt ≠ 0) (hγ : γ ≠ 0)
    {uPrev uCurr dPrev dCurr : SpaceVec d → SpaceVec d}
    {pCurr : SpaceVec d → ℝ}
    {qPrev qCurr : SpaceVec d → ℝ}
    {wPrev wCurr : SpaceVec d → SpaceVec d}
    {sPrev sCurr : ℝ}
    {dHat dBreve uStarHat uStarBreve uHat uBreve : SpaceVec d → SpaceVec d}
    {pHat pBreve : SpaceVec d → ℝ}
    {wHat wBreve : SpaceVec d → SpaceVec d}
    {kNext : ℝ}
    (hdec : IsPCSAVDecoupledStep Ω D dt ν lam γ ε T tNext
      uPrev uCurr dPrev dCurr pCurr qPrev qCurr wPrev wCurr sPrev sCurr
      dHat dBreve uStarHat uStarBreve uHat uBreve pHat pBreve wHat wBreve kNext)
    (hdHat : ContDiff ℝ 2 dHat) (hdBreve : ContDiff ℝ 2 dBreve)
    (huStarHat : ContDiff ℝ 2 uStarHat) (huStarBreve : ContDiff ℝ 2 uStarBreve)
    (huHat : ContDiff ℝ 1 uHat) (huBreve : ContDiff ℝ 1 uBreve)
    (hpHat : ContDiff ℝ 1 pHat) (hpBreve : ContDiff ℝ 1 pBreve)
    (hpCurr : ContDiff ℝ 1 pCurr)
    (hint_conv_wHat : IntegrableOn
      (fun x ↦ ⟪convectVec (extrap2Vec uPrev uCurr) (extrap2Vec dPrev dCurr) x, wHat x⟫) Ω)
    (hint_conv_wBreve : IntegrableOn
      (fun x ↦ ⟪convectVec (extrap2Vec uPrev uCurr) (extrap2Vec dPrev dCurr) x, wBreve x⟫) Ω)
    (hint_usHat_wTil : IntegrableOn
      (fun x ↦ ⟪convectVec uStarHat (extrap2Vec dPrev dCurr) x, extrap2Vec wPrev wCurr x⟫) Ω)
    (hint_usBreve_wTil : IntegrableOn
      (fun x ↦ ⟪convectVec uStarBreve (extrap2Vec dPrev dCurr) x, extrap2Vec wPrev wCurr x⟫) Ω) :
    IsPCSAVStep Ω D dt ν lam γ ε T tNext
      uPrev uCurr dPrev dCurr pCurr qPrev qCurr wPrev wCurr sPrev sCurr
      (recombineVec uStarHat uStarBreve kNext)
      (recombineVec uHat uBreve kNext)
      (recombineVec dHat dBreve kNext)
      (recombineScalar pHat pBreve kNext)
      (qFromDirector ε qPrev qCurr dPrev dCurr (recombineVec dHat dBreve kNext))
      (recombineVec wHat wBreve kNext)
      (savExp tNext T * kNext) := by
  obtain ⟨hd1, hd2, ⟨huS1, hbndS1⟩, ⟨huS2, hbndS2⟩, ⟨hu1, hdiv1, hbnd1⟩,
    ⟨hu2, hdiv2, hbnd2⟩, hw1, hw2, hk⟩ := hdec
  let uTil := extrap2Vec uPrev uCurr
  let dTil := extrap2Vec dPrev dCurr
  let wTil := extrap2Vec wPrev wCurr
  let dNext := recombineVec dHat dBreve kNext
  let uStar := recombineVec uStarHat uStarBreve kNext
  let uNext := recombineVec uHat uBreve kNext
  let pNext := recombineScalar pHat pBreve kNext
  let wNext := recombineVec wHat wBreve kNext
  let sNext := savExp tNext T * kNext
  let qNext := qFromDirector ε qPrev qCurr dPrev dCurr dNext
  have h2dt : 2 * dt ≠ 0 := mul_ne_zero two_ne_zero hdt
  have hα : sNext / savExp tNext T = kNext := by
    simp only [sNext]
    exact mul_div_cancel_left₀ kNext (savExp_ne_zero tNext T)
  have heq_d : ∀ x ∈ Ω,
      (1 / (2 * dt)) • bdf2DiffVec dNext dCurr dPrev x +
        (sNext / savExp tNext T) • convectVec uTil dTil x + γ • wNext x = 0 := by
    intro x hx
    rw [hα]
    have hbd : bdf2DiffVec dNext dCurr dPrev x =
        bdf2DiffVec dHat dCurr dPrev x + (3 * kNext) • dBreve x :=
      bdf2DiffVec_recombineVec dHat dBreve dCurr dPrev kNext x
    have hw_comb : γ • wNext x =
        -((1 / (2 * dt)) • bdf2DiffVec dHat dCurr dPrev x +
          kNext • ((3 / (2 * dt)) • dBreve x + convectVec uTil dTil x)) := by
      simp only [wNext, recombineVec, hw1 x hx, hw2 x hx]
      have hc : γ * (1 / γ) = 1 := by field_simp
      calc γ • (-(1 / γ) • ((1 / (2 * dt)) • bdf2DiffVec dHat dCurr dPrev x) +
            kNext • (-(1 / γ) • ((3 / (2 * dt)) • dBreve x + convectVec uTil dTil x)))
        _ = -(γ * (1 / γ)) • ((1 / (2 * dt)) • bdf2DiffVec dHat dCurr dPrev x) -
              (kNext * (γ * (1 / γ))) • ((3 / (2 * dt)) • dBreve x + convectVec uTil dTil x) := by
            module
        _ = -((1 / (2 * dt)) • bdf2DiffVec dHat dCurr dPrev x +
              kNext • ((3 / (2 * dt)) • dBreve x + convectVec uTil dTil x)) := by
            rw [hc]; module
    rw [hbd, hw_comb]
    have hsc : (1 / (2 * dt)) • ((3 * kNext) • dBreve x) =
        kNext • ((3 / (2 * dt)) • dBreve x) := by
      rw [smul_smul, smul_smul]
      congr 1; ring
    rw [smul_add, hsc]
    module
  refine ⟨heq_d, ?_, ?_, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    have h1 := hd1 x hx
    have h2 := hd2 x hx
    have heq_d_x := heq_d x hx
    rw [hα] at heq_d_x
    have hw_from_d : γ • wNext x =
        -((1 / (2 * dt)) • bdf2DiffVec dNext dCurr dPrev x +
          kNext • convectVec uTil dTil x) := by
      calc γ • wNext x
        _ = ((1 / (2 * dt)) • bdf2DiffVec dNext dCurr dPrev x +
              kNext • convectVec uTil dTil x + γ • wNext x) -
            ((1 / (2 * dt)) • bdf2DiffVec dNext dCurr dPrev x +
              kNext • convectVec uTil dTil x) := by module
        _ = -((1 / (2 * dt)) • bdf2DiffVec dNext dCurr dPrev x +
              kNext • convectVec uTil dTil x) := by rw [heq_d_x, zero_sub]
    have hlap_comb : laplacianVec dNext x =
        laplacianVec dHat x + kNext • laplacianVec dBreve x :=
      laplacianVec_recombineVec hdHat hdBreve kNext x
    have hbd_comb : bdf2DiffVec dNext dCurr dPrev x =
        bdf2DiffVec dHat dCurr dPrev x + (3 * kNext) • dBreve x :=
      bdf2DiffVec_recombineVec dHat dBreve dCurr dPrev kNext x
    have h_inner_comb : ⟪dTil x, bdf2DiffVec dNext dCurr dPrev x⟫ =
        ⟪dTil x, bdf2DiffVec dHat dCurr dPrev x⟫ +
          (3 * kNext) * ⟪dTil x, dBreve x⟫ := by
      rw [hbd_comb, inner_add_right, real_inner_smul_right]
    have hq_expand : (γ * qNext x) • dTil x =
        (((γ / 3) * (4 * qCurr x - qPrev x)) • dTil x +
          ((2 * γ / (3 * ε ^ 2)) * ⟪dTil x, bdf2DiffVec dHat dCurr dPrev x⟫) • dTil x) +
        kNext • (((2 * γ / ε ^ 2) * ⟪dTil x, dBreve x⟫) • dTil x) := by
      have h_ic : ⟪extrap2Vec dPrev dCurr x, bdf2DiffVec dNext dCurr dPrev x⟫ =
          ⟪dTil x, bdf2DiffVec dHat dCurr dPrev x⟫ +
            (3 * kNext) * ⟪dTil x, dBreve x⟫ := h_inner_comb
      simp only [qNext, qFromDirector, h_ic, smul_smul, ← add_smul]
      congr 1; ring
    have hcomb_eq : (1 / (2 * dt)) • bdf2DiffVec dNext dCurr dPrev x +
        kNext • convectVec uTil dTil x - γ • laplacianVec dNext x +
        (γ * qNext x) • dTil x = 0 := by
      calc (1 / (2 * dt)) • bdf2DiffVec dNext dCurr dPrev x +
            kNext • convectVec uTil dTil x - γ • laplacianVec dNext x +
            (γ * qNext x) • dTil x
        _ = ((1 / (2 * dt)) • bdf2DiffVec dHat dCurr dPrev x - γ • laplacianVec dHat x +
              ((γ / 3) * (4 * qCurr x - qPrev x)) • dTil x +
              ((2 * γ / (3 * ε ^ 2)) * ⟪dTil x, bdf2DiffVec dHat dCurr dPrev x⟫) • dTil x) +
            kNext • ((3 / (2 * dt)) • dBreve x + convectVec uTil dTil x -
              γ • laplacianVec dBreve x +
              ((2 * γ / ε ^ 2) * ⟪dTil x, dBreve x⟫) • dTil x) := by
            rw [hbd_comb, hlap_comb, hq_expand]
            have hsc : (1 / (2 * dt)) • ((3 * kNext) • dBreve x) =
                kNext • ((3 / (2 * dt)) • dBreve x) := by
              rw [smul_smul, smul_smul]; congr 1; ring
            rw [smul_add, hsc]
            module
        _ = 0 + kNext • 0 := by rw [h1, h2]
        _ = 0 := by simp
    have hγw : γ • wNext x = γ • (-laplacianVec dNext x + qNext x • dTil x) := by
      calc γ • wNext x
        _ = -((1 / (2 * dt)) • bdf2DiffVec dNext dCurr dPrev x +
              kNext • convectVec uTil dTil x) := hw_from_d
        _ = ((1 / (2 * dt)) • bdf2DiffVec dNext dCurr dPrev x +
              kNext • convectVec uTil dTil x - γ • laplacianVec dNext x +
              (γ * qNext x) • dTil x) -
            ((1 / (2 * dt)) • bdf2DiffVec dNext dCurr dPrev x +
              kNext • convectVec uTil dTil x) := by rw [hcomb_eq, zero_sub]
        _ = γ • (-laplacianVec dNext x + qNext x • dTil x) := by module
    exact smul_right_injective (SpaceVec d) hγ hγw
  · intro x _
    simp only [qFromDirector, bdf2DiffScalarField_def, inner_smul_right]
    field_simp
    ring
  · intro x hx
    rw [hα]
    have hbd : bdf2DiffVec uStar uCurr uPrev x =
        bdf2DiffVec uStarHat uCurr uPrev x + (3 * kNext) • uStarBreve x :=
      bdf2DiffVec_recombineVec uStarHat uStarBreve uCurr uPrev kNext x
    have hconv : convectVec uTil uStar x =
        convectVec uTil uStarHat x + kNext • convectVec uTil uStarBreve x :=
      convectVec_recombineVec_right uTil uStarHat uStarBreve
        (huStarHat.of_le one_le_two) (huStarBreve.of_le one_le_two) kNext x
    have hlap : laplacianVec uStar x =
        laplacianVec uStarHat x + kNext • laplacianVec uStarBreve x :=
      laplacianVec_recombineVec huStarHat huStarBreve kNext x
    have h1 := huS1 x hx
    have h2 := huS2 x hx
    have hsc : (1 / (2 * dt)) • ((3 * kNext) • uStarBreve x) =
        kNext • ((3 / (2 * dt)) • uStarBreve x) := by
      rw [smul_smul, smul_smul]; congr 1; ring
    have hdiv_smul : (1 / 2 : ℝ) • (divVec uTil x • uStar x) =
        (1 / 2 : ℝ) • (divVec uTil x • uStarHat x) +
          kNext • ((1 / 2 : ℝ) • (divVec uTil x • uStarBreve x)) := by
      simp only [uStar, recombineVec]; module
    calc (1 / (2 * dt)) • bdf2DiffVec uStar uCurr uPrev x + convectVec uTil uStar x +
          (1 / 2 : ℝ) • (divVec uTil x • uStar x) - ν • laplacianVec uStar x +
          gradScalar pCurr x
      _ = ((1 / (2 * dt)) • bdf2DiffVec uStarHat uCurr uPrev x + convectVec uTil uStarHat x +
            (1 / 2 : ℝ) • (divVec uTil x • uStarHat x) - ν • laplacianVec uStarHat x +
            gradScalar pCurr x) +
          kNext • ((3 / (2 * dt)) • uStarBreve x + convectVec uTil uStarBreve x +
            (1 / 2 : ℝ) • (divVec uTil x • uStarBreve x) - ν • laplacianVec uStarBreve x) := by
          rw [hbd, hconv, hlap, smul_add, hsc, hdiv_smul]
          module
      _ = 0 + kNext • (lam • gradVecTransposeMul dTil wTil x) := by rw [h1, h2]
      _ = (lam * kNext) • gradVecTransposeMul dTil wTil x := by module
  · intro x hx
    simp only [recombineVec, hbndS1 x hx, hbndS2 x hx, smul_zero, add_zero]
  · intro x hx
    have h1 := hu1 x hx
    have h2 := hu2 x hx
    have hdiv_cd1 : ContDiff ℝ 1 (divVec uStarHat) := contDiff_divVec huStarHat
    have hdiv_cd2 : ContDiff ℝ 1 (divVec uStarBreve) := contDiff_divVec huStarBreve
    have hgrad_comb :
        gradScalar (fun y ↦ pNext y - pCurr y + ν * divVec uStar y) x =
          gradScalar (fun y ↦ pHat y - pCurr y + ν * divVec uStarHat y) x +
            kNext • gradScalar (fun y ↦ pBreve y + ν * divVec uStarBreve y) x := by
      have heq_fn : (fun y ↦ pNext y - pCurr y + ν * divVec uStar y) =
          recombineScalar (fun y ↦ pHat y - pCurr y + ν * divVec uStarHat y)
            (fun y ↦ pBreve y + ν * divVec uStarBreve y) kNext := by
        ext y
        simp only [pNext, uStar, recombineScalar,
          divVec_recombineVec (huStarHat.of_le one_le_two) (huStarBreve.of_le one_le_two) kNext y]
        ring
      rw [heq_fn]
      exact gradScalar_recombineScalar ((hpHat.sub hpCurr).add (hdiv_cd1.const_smul ν))
        (hpBreve.add (hdiv_cd2.const_smul ν)) kNext x
    have hmul : (1 / (2 * dt)) •
        (((3 : ℝ) • uHat x - (3 : ℝ) • uStarHat x +
            (2 * dt) • gradScalar (fun y ↦ pHat y - pCurr y + ν * divVec uStarHat y) x) +
          kNext • ((3 : ℝ) • uBreve x - (3 : ℝ) • uStarBreve x +
            (2 * dt) • gradScalar (fun y ↦ pBreve y + ν * divVec uStarBreve y) x)) = 0 := by
      rw [h1, h2]; simp
    have hsc : (1 / (2 * dt)) • ((2 * dt) •
        (gradScalar (fun y ↦ pHat y - pCurr y + ν * divVec uStarHat y) x +
          kNext • gradScalar (fun y ↦ pBreve y + ν * divVec uStarBreve y) x)) =
        gradScalar (fun y ↦ pHat y - pCurr y + ν * divVec uStarHat y) x +
          kNext • gradScalar (fun y ↦ pBreve y + ν * divVec uStarBreve y) x := by
      rw [smul_smul]
      have hc : (1 / (2 * dt)) * (2 * dt) = 1 := by field_simp
      rw [hc, one_smul]
    rw [hgrad_comb, ← hsc]
    calc (1 / (2 * dt)) • ((3 : ℝ) • uNext x - (3 : ℝ) • uStar x) +
          (1 / (2 * dt)) • ((2 * dt) •
            (gradScalar (fun y ↦ pHat y - pCurr y + ν * divVec uStarHat y) x +
              kNext • gradScalar (fun y ↦ pBreve y + ν * divVec uStarBreve y) x))
      _ = (1 / (2 * dt)) •
            (((3 : ℝ) • uHat x - (3 : ℝ) • uStarHat x +
                (2 * dt) • gradScalar (fun y ↦ pHat y - pCurr y + ν * divVec uStarHat y) x) +
              kNext • ((3 : ℝ) • uBreve x - (3 : ℝ) • uStarBreve x +
                (2 * dt) • gradScalar (fun y ↦ pBreve y + ν * divVec uStarBreve y) x)) := by
          simp only [uNext, uStar, recombineVec]
          rw [← smul_add]
          congr 1
          module
      _ = 0 := hmul
  · intro x hx
    rw [divVec_recombineVec huHat huBreve kNext x, hdiv1 x hx, hdiv2 x hx, mul_zero, add_zero]
  · intro x hx
    simp only [recombineVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hsum : ∑ i : Fin d, (uHat x i + kNext * uBreve x i) * D.outwardNormal x i =
        (∑ i : Fin d, uHat x i * D.outwardNormal x i) +
          kNext * ∑ i : Fin d, uBreve x i * D.outwardNormal x i := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, hbnd1 x hx, hbnd2 x hx, mul_zero, add_zero]
  · have h_lhs : (1 / (2 * dt)) * bdf2DiffReal sNext sCurr sPrev =
        (3 / (2 * dt)) * savExp tNext T * kNext -
          (2 * sCurr / dt - sPrev / (2 * dt)) := by
      simp only [sNext, bdf2DiffReal_def]
      field_simp
      ring
    have hw_comb_int : l2InnerVec Ω (convectVec uTil dTil) wNext =
        l2InnerVec Ω (convectVec uTil dTil) wHat +
          kNext * l2InnerVec Ω (convectVec uTil dTil) wBreve := by
      simp only [l2InnerVec_def, wNext, recombineVec]
      have hpt : ∀ x, ⟪convectVec uTil dTil x, wHat x + kNext • wBreve x⟫ =
          ⟪convectVec uTil dTil x, wHat x⟫ +
            kNext * ⟪convectVec uTil dTil x, wBreve x⟫ := fun x ↦ by
        rw [inner_add_right, real_inner_smul_right]
      simp_rw [hpt]
      rw [integral_add hint_conv_wHat (hint_conv_wBreve.const_mul kNext), integral_const_mul]
    have hus_comb_int : l2InnerVec Ω (convectVec uStar dTil) wTil =
        l2InnerVec Ω (convectVec uStarHat dTil) wTil +
          kNext * l2InnerVec Ω (convectVec uStarBreve dTil) wTil := by
      simp only [l2InnerVec_def, uStar]
      have hpt : ∀ x, ⟪convectVec (recombineVec uStarHat uStarBreve kNext) dTil x, wTil x⟫ =
          ⟪convectVec uStarHat dTil x, wTil x⟫ +
            kNext * ⟪convectVec uStarBreve dTil x, wTil x⟫ := fun x ↦ by
        rw [convectVec_recombineVec_left, inner_add_left, inner_smul_left, RCLike.conj_to_real]
      simp_rw [hpt]
      rw [integral_add hint_usHat_wTil (hint_usBreve_wTil.const_mul kNext), integral_const_mul]
    have hmul : (1 / savExp tNext T) *
        (pcsavCoeffA Ω dt T tNext uPrev uCurr dPrev dCurr wPrev wCurr uStarBreve wBreve * kNext -
          pcsavCoeffB Ω dt T tNext uPrev uCurr dPrev dCurr wPrev wCurr sPrev sCurr uStarHat wHat) =
        0 := by
      rw [sub_eq_zero.mpr hk, mul_zero]
    have hexp_ne := savExp_ne_zero tNext T
    have hc1 : (1 / savExp tNext T) * ((3 / (2 * dt) + 1 / T) * (savExp tNext T) ^ 2 * kNext) =
        (3 / (2 * dt)) * savExp tNext T * kNext + sNext / T := by
      simp only [sNext]; field_simp
    have hc2 : (1 / savExp tNext T) * ((2 * sCurr / dt - sPrev / (2 * dt)) * savExp tNext T) =
        2 * sCurr / dt - sPrev / (2 * dt) := by
      field_simp
    have hexp_inv : savExp tNext T * (savExp tNext T)⁻¹ = 1 := mul_inv_cancel₀ hexp_ne
    simp only [pcsavCoeffA, pcsavCoeffB] at hmul
    rw [h_lhs, hw_comb_int, hus_comb_int]
    dsimp only [uTil, dTil, wTil] at hmul ⊢
    linear_combination hmul - hc1 - hc2 + (4 * dt⁻¹ * sCurr - dt⁻¹ * sPrev) * hexp_inv

end DecoupledSubproblems

end Papers.arxiv_2503_19424
