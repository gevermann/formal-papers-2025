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

public import Papers.arxiv_2503_19424.ContinuousModel

/-!
# PCSAV Semi-Discrete Scheme and Unconditional Energy Stability

Formalization of Section 2.2 (`Scheme 2.1`, `\eqref{eq:2stPCSAV2}`–`\eqref{eq:nabu0}`) and
Section 2.3 (`Theorem 2.1`, `\eqref{2stenergy}`, `\eqref{gh-eq}`) of Cao–Yi (`arXiv:2503.19424`):
second-order BDF2 pressure-correction scalar auxiliary variable (PCSAV) time-stepping scheme
for the penalized Ericksen–Leslie nematic liquid crystal model and its unconditional discrete
energy dissipation law.

## Main declarations

- `Papers.arxiv_2503_19424.extrap2Vec`, `Papers.arxiv_2503_19424.extrap2ScalarField`,
  `Papers.arxiv_2503_19424.extrap2Real`, `Papers.arxiv_2503_19424.bdf2DiffVec`,
  `Papers.arxiv_2503_19424.bdf2DiffScalarField`, `Papers.arxiv_2503_19424.bdf2DiffReal`:
  second-order extrapolation and BDF2 backward-difference operators.
- `Papers.arxiv_2503_19424.initQ`, `Papers.arxiv_2503_19424.initS`,
  `Papers.arxiv_2503_19424.initW`: initial SAV auxiliary variables (`\eqref{inidatadis}`,
  `\eqref{initial05}`).
- `Papers.arxiv_2503_19424.IsPCSAVStep`: coupled BDF2 PCSAV semi-discrete step
  (`Scheme 2.1`, `\eqref{eq:2stPCSAV2}`–`\eqref{eq:nabu0}`).
- `Papers.arxiv_2503_19424.gStep`, `Papers.arxiv_2503_19424.hField`,
  `Papers.arxiv_2503_19424.pcsavDiscreteEnergy`: rotational pressure-correction auxiliary
  variables `{g^n, H^n}` (`\eqref{gh-eq}`) and discrete modified energy `W*` (`\eqref{2stenergy}`).
- `Papers.arxiv_2503_19424.pcsav_energy_stability`: unconditional discrete energy stability
  (`Theorem 2.1`, `\eqref{2stenergy}`).

## Source correspondence

- `review1_SAVFEM4NLCF.tex` (`arXiv:2503.19424`), Sections 2.2–2.3:
  - Scheme 2.1: `IsPCSAVStep`.
  - Theorem 2.1: `pcsav_director_energy_identity` (`\eqref{ep2}`),
    `pcsav_velocity_bdf2_split` (`\eqref{ep32}`), `pcsav_pressure_projection_identity`
    (`\eqref{ep34}`–`\eqref{ep35}`), `pcsav_velocity_energy_identity` (`\eqref{ep5}`),
    `pcsav_sav_energy_identity` (`\eqref{ep6}`), `pcsav_energy_stability` (`\eqref{2stenergy}`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2503_19424

open MeasureTheory Set Filter
open scoped ContDiff RealInnerProductSpace Topology

section DiscretizationOperators

variable {d : ℕ}

/-- Second-order linear extrapolation $\tilde{v}^{n+1} = 2v^n - v^{n-1}$ for vector fields. -/
def extrap2Vec (vPrev vCurr : SpaceVec d → SpaceVec d) (x : SpaceVec d) : SpaceVec d :=
  (2 : ℝ) • vCurr x - vPrev x

lemma extrap2Vec_def (vPrev vCurr : SpaceVec d → SpaceVec d) (x : SpaceVec d) :
    extrap2Vec vPrev vCurr x = (2 : ℝ) • vCurr x - vPrev x := rfl

/-- Second-order linear extrapolation $\tilde{q}^{n+1} = 2q^n - q^{n-1}$ for scalar fields. -/
def extrap2ScalarField (qPrev qCurr : SpaceVec d → ℝ) (x : SpaceVec d) : ℝ :=
  2 * qCurr x - qPrev x

lemma extrap2ScalarField_def (qPrev qCurr : SpaceVec d → ℝ) (x : SpaceVec d) :
    extrap2ScalarField qPrev qCurr x = 2 * qCurr x - qPrev x := rfl

/-- Second-order linear extrapolation $\tilde{s}^{n+1} = 2s^n - s^{n-1}$ for scalars. -/
def extrap2Real (sPrev sCurr : ℝ) : ℝ :=
  2 * sCurr - sPrev

lemma extrap2Real_def (sPrev sCurr : ℝ) :
    extrap2Real sPrev sCurr = 2 * sCurr - sPrev := rfl

/-- Unscaled BDF2 backward difference $3v^{n+1} - 4v^n + v^{n-1}$ for vector fields. -/
def bdf2DiffVec (vNext vCurr vPrev : SpaceVec d → SpaceVec d) (x : SpaceVec d) : SpaceVec d :=
  (3 : ℝ) • vNext x - (4 : ℝ) • vCurr x + vPrev x

lemma bdf2DiffVec_def (vNext vCurr vPrev : SpaceVec d → SpaceVec d) (x : SpaceVec d) :
    bdf2DiffVec vNext vCurr vPrev x = (3 : ℝ) • vNext x - (4 : ℝ) • vCurr x + vPrev x := rfl

/-- Unscaled BDF2 backward difference $3q^{n+1} - 4q^n + q^{n-1}$ for scalar fields. -/
def bdf2DiffScalarField (qNext qCurr qPrev : SpaceVec d → ℝ) (x : SpaceVec d) : ℝ :=
  3 * qNext x - 4 * qCurr x + qPrev x

lemma bdf2DiffScalarField_def (qNext qCurr qPrev : SpaceVec d → ℝ) (x : SpaceVec d) :
    bdf2DiffScalarField qNext qCurr qPrev x = 3 * qNext x - 4 * qCurr x + qPrev x := rfl

/-- Unscaled BDF2 backward difference $3s^{n+1} - 4s^n + s^{n-1}$ for scalars. -/
def bdf2DiffReal (sNext sCurr sPrev : ℝ) : ℝ :=
  3 * sNext - 4 * sCurr + sPrev

lemma bdf2DiffReal_def (sNext sCurr sPrev : ℝ) :
    bdf2DiffReal sNext sCurr sPrev = 3 * sNext - 4 * sCurr + sPrev := rfl

/-- Initial auxiliary scalar field $q^k = \frac{1}{\varepsilon^2}(\|d^k\|^2 - 1)$
(`\eqref{inidatadis}`, `\eqref{initial05}`). -/
def initQ (ε : ℝ) (dField : SpaceVec d → SpaceVec d) (x : SpaceVec d) : ℝ :=
  (1 / ε ^ 2) * (‖dField x‖ ^ 2 - 1)

/-- Initial scalar auxiliary variable $s^k = \exp(-t^k / T)$ (`\eqref{inidatadis}`). -/
def initS (t T : ℝ) : ℝ :=
  savExp t T

/-- Initial chemical potential $w^k = -\Delta d^k + q^k d^k$ (`\eqref{initial05}`). -/
def initW (dField : SpaceVec d → SpaceVec d) (qField : SpaceVec d → ℝ)
    (x : SpaceVec d) : SpaceVec d :=
  -laplacianVec dField x + qField x • dField x

/-- Second-order gradient of `bdf2DiffVec` equals the BDF2 combination of component gradients. -/
theorem gradVec_bdf2DiffVec
    {vNext vCurr vPrev : SpaceVec d → SpaceVec d}
    (hvNext : ContDiff ℝ 1 vNext) (hvCurr : ContDiff ℝ 1 vCurr) (hvPrev : ContDiff ℝ 1 vPrev)
    (x : SpaceVec d) (i j : Fin d) :
    gradVec (bdf2DiffVec vNext vCurr vPrev) x i j =
      3 * gradVec vNext x i j - 4 * gradVec vCurr x i j + gradVec vPrev x i j := by
  have hvi : ∀ (v : SpaceVec d → SpaceVec d), ContDiff ℝ 1 v →
      DifferentiableAt ℝ (fun y ↦ v y i) x := fun v hv ↦
    ((EuclideanSpace.proj i : SpaceVec d →L[ℝ] ℝ).contDiff.comp hv).differentiable one_ne_zero x
  have h1 := hvi vNext hvNext
  have h2 := hvi vCurr hvCurr
  have h3 := hvi vPrev hvPrev
  simp only [gradVec_apply, bdf2DiffVec, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul]
  have h12 : DifferentiableAt ℝ (fun y ↦ 3 * vNext y i - 4 * vCurr y i) x :=
    (h1.const_mul 3).sub (h2.const_mul 4)
  have hf1 : fderiv ℝ (fun y ↦ 3 * vNext y i - 4 * vCurr y i) x =
      (3 : ℝ) • fderiv ℝ (fun y ↦ vNext y i) x - (4 : ℝ) • fderiv ℝ (fun y ↦ vCurr y i) x := by
    rw [fderiv_fun_sub (h1.const_mul 3) (h2.const_mul 4),
      (h1.hasFDerivAt.const_mul 3).fderiv, (h2.hasFDerivAt.const_mul 4).fderiv]
  rw [fderiv_fun_add h12 h3, hf1]
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]

/-- `ContDiff ℝ 1` closure of `bdf2DiffVec`. -/
theorem contDiff_bdf2DiffVec
    {vNext vCurr vPrev : SpaceVec d → SpaceVec d}
    (hvNext : ContDiff ℝ 1 vNext) (hvCurr : ContDiff ℝ 1 vCurr) (hvPrev : ContDiff ℝ 1 vPrev) :
    ContDiff ℝ 1 (bdf2DiffVec vNext vCurr vPrev) := by
  have heq : bdf2DiffVec vNext vCurr vPrev =
      (3 : ℝ) • vNext - (4 : ℝ) • vCurr + vPrev := rfl
  rw [heq]
  exact ((hvNext.const_smul (3 : ℝ)).sub (hvCurr.const_smul (4 : ℝ))).add hvPrev

/-- Divergence of `bdf2DiffVec` equals the BDF2 combination of divergences. -/
theorem divVec_bdf2DiffVec
    {vNext vCurr vPrev : SpaceVec d → SpaceVec d}
    (hvNext : ContDiff ℝ 1 vNext) (hvCurr : ContDiff ℝ 1 vCurr) (hvPrev : ContDiff ℝ 1 vPrev)
    (x : SpaceVec d) :
    divVec (bdf2DiffVec vNext vCurr vPrev) x =
      3 * divVec vNext x - 4 * divVec vCurr x + divVec vPrev x := by
  simp only [divVec_def, gradVec_bdf2DiffVec hvNext hvCurr hvPrev, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- `ContDiff ℝ 1` closure of `divVec` for a `ContDiff ℝ 2` vector field. -/
theorem contDiff_divVec {v : SpaceVec d → SpaceVec d} (hv : ContDiff ℝ 2 v) :
    ContDiff ℝ 1 (divVec v) := by
  have hvi : ∀ i : Fin d, ContDiff ℝ 2 (fun y ↦ v y i) :=
    fun i ↦ (EuclideanSpace.proj i : SpaceVec d →L[ℝ] ℝ).contDiff.comp hv
  have hgrad : ∀ i : Fin d, ContDiff ℝ 1 (fun y ↦ gradVec v y i i) :=
    fun i ↦ ((hvi i).fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiff_const (c := basisVec d i))
  exact ContDiff.sum fun i _ ↦ hgrad i

/-- Gradient BDF2 inner-product identity `\eqref{ep1}` for vector fields. -/
theorem l2InnerMat_gradVec_bdf2DiffVec_self (Ω : Set (SpaceVec d))
    {dNext dCurr dPrev : SpaceVec d → SpaceVec d}
    (hdNext : ContDiff ℝ 1 dNext) (hdCurr : ContDiff ℝ 1 dCurr) (hdPrev : ContDiff ℝ 1 dPrev)
    (hint1 : IntegrableOn (fun x ↦ ∑ i, ∑ j, gradVec dNext x i j ^ 2) Ω)
    (hint2 : IntegrableOn (fun x ↦ ∑ i, ∑ j, gradVec (extrap2Vec dCurr dNext) x i j ^ 2) Ω)
    (hint0 : IntegrableOn (fun x ↦ ∑ i, ∑ j, gradVec dCurr x i j ^ 2) Ω)
    (hint01 : IntegrableOn (fun x ↦ ∑ i, ∑ j, gradVec (extrap2Vec dPrev dCurr) x i j ^ 2) Ω)
    (hintd : IntegrableOn
      (fun x ↦ ∑ i, ∑ j,
        (gradVec dNext x i j - 2 * gradVec dCurr x i j + gradVec dPrev x i j) ^ 2) Ω) :
    l2InnerMat Ω (gradVec dNext) (gradVec (bdf2DiffVec dNext dCurr dPrev)) =
      (1 / 2 : ℝ) *
        (l2NormSqMat Ω (gradVec dNext) + l2NormSqMat Ω (gradVec (extrap2Vec dCurr dNext)) -
          l2NormSqMat Ω (gradVec dCurr) - l2NormSqMat Ω (gradVec (extrap2Vec dPrev dCurr)) +
          l2NormSqMat Ω (fun x i j ↦ gradVec dNext x i j - 2 * gradVec dCurr x i j +
            gradVec dPrev x i j)) := by
  have hex2 : ∀ x i j, gradVec (extrap2Vec dCurr dNext) x i j =
      2 * gradVec dNext x i j - gradVec dCurr x i j := by
    intro x i j
    have hvi : ∀ (v : SpaceVec d → SpaceVec d), ContDiff ℝ 1 v →
        DifferentiableAt ℝ (fun y ↦ v y i) x := fun v hv ↦
      ((EuclideanSpace.proj i : SpaceVec d →L[ℝ] ℝ).contDiff.comp hv).differentiable one_ne_zero x
    simp only [gradVec_apply, extrap2Vec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [fderiv_fun_sub ((hvi dNext hdNext).const_mul 2) (hvi dCurr hdCurr),
      ((hvi dNext hdNext).hasFDerivAt.const_mul 2).fderiv]
    simp only [sub_apply, smul_apply, smul_eq_mul]
  have hex01 : ∀ x i j, gradVec (extrap2Vec dPrev dCurr) x i j =
      2 * gradVec dCurr x i j - gradVec dPrev x i j := by
    intro x i j
    have hvi : ∀ (v : SpaceVec d → SpaceVec d), ContDiff ℝ 1 v →
        DifferentiableAt ℝ (fun y ↦ v y i) x := fun v hv ↦
      ((EuclideanSpace.proj i : SpaceVec d →L[ℝ] ℝ).contDiff.comp hv).differentiable one_ne_zero x
    simp only [gradVec_apply, extrap2Vec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [fderiv_fun_sub ((hvi dCurr hdCurr).const_mul 2) (hvi dPrev hdPrev),
      ((hvi dCurr hdCurr).hasFDerivAt.const_mul 2).fderiv]
    simp only [sub_apply, smul_apply, smul_eq_mul]
  have h1 : l2InnerMat Ω
      (fun x i j ↦ 3 * gradVec dNext x i j - 4 * gradVec dCurr x i j + gradVec dPrev x i j)
      (gradVec dNext) =
      (1 / 2 : ℝ) *
        (l2NormSqMat Ω (gradVec dNext) +
          l2NormSqMat Ω (fun x i j ↦ 2 * gradVec dNext x i j - gradVec dCurr x i j) -
          l2NormSqMat Ω (gradVec dCurr) -
          l2NormSqMat Ω (fun x i j ↦ 2 * gradVec dCurr x i j - gradVec dPrev x i j) +
          l2NormSqMat Ω (fun x i j ↦ gradVec dNext x i j - 2 * gradVec dCurr x i j +
            gradVec dPrev x i j)) :=
    l2InnerMat_bdf2_self Ω hint1
      (by simpa only [hex2] using hint2) hint0 (by simpa only [hex01] using hint01) hintd
  have hcongr1 : gradVec (bdf2DiffVec dNext dCurr dPrev) =
      fun x i j ↦ 3 * gradVec dNext x i j - 4 * gradVec dCurr x i j + gradVec dPrev x i j := by
    ext x i j; exact gradVec_bdf2DiffVec hdNext hdCurr hdPrev x i j
  have hcongr2 : gradVec (extrap2Vec dCurr dNext) =
      fun x i j ↦ 2 * gradVec dNext x i j - gradVec dCurr x i j := by
    ext x i j; exact hex2 x i j
  have hcongr01 : gradVec (extrap2Vec dPrev dCurr) =
      fun x i j ↦ 2 * gradVec dCurr x i j - gradVec dPrev x i j := by
    ext x i j; exact hex01 x i j
  rw [l2InnerMat_comm, hcongr1, hcongr2, hcongr01]
  exact h1

end DiscretizationOperators

section PCSAVSchemeSection

variable {d : ℕ} (Ω : Set (SpaceVec d))

/-- Coupled BDF2 PCSAV semi-discrete scheme (`Scheme 2.1`,
`\eqref{eq:2stPCSAV2}`–`\eqref{eq:nabu0}`). Given states at steps $n-1$ and $n$, characterizes a
step-`n+1` solution
$(\mathbf{u}_*^{n+1}, \mathbf{u}^{n+1}, \mathbf{d}^{n+1}, p^{n+1}, q^{n+1}, \mathbf{w}^{n+1},
s^{n+1})$. -/
def IsPCSAVStep (D : GaussGreenBundle d) (dt ν lam γ ε T tNext : ℝ)
    (uPrev uCurr dPrev dCurr : SpaceVec d → SpaceVec d)
    (pCurr : SpaceVec d → ℝ)
    (qPrev qCurr : SpaceVec d → ℝ)
    (wPrev wCurr : SpaceVec d → SpaceVec d)
    (sPrev sCurr : ℝ)
    (uStar uNext dNext : SpaceVec d → SpaceVec d)
    (pNext qNext : SpaceVec d → ℝ)
    (wNext : SpaceVec d → SpaceVec d)
    (sNext : ℝ) : Prop :=
  let uTil := extrap2Vec uPrev uCurr
  let dTil := extrap2Vec dPrev dCurr
  let wTil := extrap2Vec wPrev wCurr
  let α := sNext / savExp tNext T
  (∀ x ∈ Ω,
    (1 / (2 * dt)) • bdf2DiffVec dNext dCurr dPrev x + α • convectVec uTil dTil x +
      γ • wNext x = 0) ∧
  (∀ x ∈ Ω, wNext x = -laplacianVec dNext x + qNext x • dTil x) ∧
  (∀ x ∈ Ω,
    (1 / (2 * dt)) * bdf2DiffScalarField qNext qCurr qPrev x =
      (2 / ε ^ 2) * ⟪dTil x, (1 / (2 * dt)) • bdf2DiffVec dNext dCurr dPrev x⟫) ∧
  ((∀ x ∈ Ω,
    (1 / (2 * dt)) • bdf2DiffVec uStar uCurr uPrev x + convectVec uTil uStar x +
      (1 / 2 : ℝ) • (divVec uTil x • uStar x) - ν • laplacianVec uStar x +
      gradScalar pCurr x = (lam * α) • gradVecTransposeMul dTil wTil x) ∧
    (∀ x ∈ frontier Ω, uStar x = 0)) ∧
  (∀ x ∈ Ω,
    (1 / (2 * dt)) • ((3 : ℝ) • uNext x - (3 : ℝ) • uStar x) +
      gradScalar (fun y ↦ pNext y - pCurr y + ν * divVec uStar y) x = 0) ∧
  ((∀ x ∈ Ω, divVec uNext x = 0) ∧
    (∀ x ∈ frontier Ω, ∑ i : Fin d, uNext x i * D.outwardNormal x i = 0)) ∧
  (1 / (2 * dt)) * bdf2DiffReal sNext sCurr sPrev =
    -(sNext / T) + (1 / savExp tNext T) *
      (l2InnerVec Ω (convectVec uTil dTil) wNext -
        l2InnerVec Ω (convectVec uStar dTil) wTil)

/-- Rotational pressure-correction auxiliary field
$g^{n+1} = \nu \nabla \cdot \mathbf{u}_*^{n+1} + g^n$ (`\eqref{gh-eq}`). -/
def gStep (ν : ℝ) (uStar : SpaceVec d → SpaceVec d) (gCurr : SpaceVec d → ℝ)
    (x : SpaceVec d) : ℝ :=
  ν * divVec uStar x + gCurr x

lemma gStep_def (ν : ℝ) (uStar : SpaceVec d → SpaceVec d) (gCurr : SpaceVec d → ℝ)
    (x : SpaceVec d) :
    gStep ν uStar gCurr x = ν * divVec uStar x + gCurr x := rfl

/-- Auxiliary pressure field $H^n = p^n + g^n$ (`\eqref{gh-eq}`). -/
def hField (pField gField : SpaceVec d → ℝ) (x : SpaceVec d) : ℝ :=
  pField x + gField x

lemma hField_def (pField gField : SpaceVec d → ℝ) (x : SpaceVec d) :
    hField pField gField x = pField x + gField x := rfl

/-- Discrete modified energy
$W^*(\mathbf{u}^n, \mathbf{d}^n, q^n, p^n, s^n)$ (`\eqref{2stenergy}`). -/
def pcsavDiscreteEnergy (dt ν lam ε : ℝ)
    (uPrev uCurr dPrev dCurr : SpaceVec d → SpaceVec d)
    (qPrev qCurr : SpaceVec d → ℝ)
    (sPrev sCurr : ℝ)
    (gCurr hCurr : SpaceVec d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * l2NormSqVec Ω uCurr +
    (1 / 2 : ℝ) * l2NormSqVec Ω (extrap2Vec uPrev uCurr) +
    (2 / 3 : ℝ) * dt ^ 2 * l2NormSqVec Ω (gradScalar hCurr) +
    ν⁻¹ * dt * l2NormSqScalar Ω gCurr +
    (lam / 2) * l2NormSqMat Ω (gradVec dCurr) +
    (lam / 2) * l2NormSqMat Ω (gradVec (extrap2Vec dPrev dCurr)) +
    (lam * ε ^ 2 / 4) * l2NormSqScalar Ω qCurr +
    (lam * ε ^ 2 / 4) * l2NormSqScalar Ω (extrap2ScalarField qPrev qCurr) +
    (lam / 2) * sCurr ^ 2 +
    (lam / 2) * (extrap2Real sPrev sCurr) ^ 2

lemma pcsavDiscreteEnergy_def (dt ν lam ε : ℝ)
    (uPrev uCurr dPrev dCurr : SpaceVec d → SpaceVec d)
    (qPrev qCurr : SpaceVec d → ℝ)
    (sPrev sCurr : ℝ)
    (gCurr hCurr : SpaceVec d → ℝ) :
    pcsavDiscreteEnergy Ω dt ν lam ε uPrev uCurr dPrev dCurr qPrev qCurr sPrev sCurr gCurr hCurr =
      (1 / 2 : ℝ) * l2NormSqVec Ω uCurr +
        (1 / 2 : ℝ) * l2NormSqVec Ω (extrap2Vec uPrev uCurr) +
        (2 / 3 : ℝ) * dt ^ 2 * l2NormSqVec Ω (gradScalar hCurr) +
        ν⁻¹ * dt * l2NormSqScalar Ω gCurr +
        (lam / 2) * l2NormSqMat Ω (gradVec dCurr) +
        (lam / 2) * l2NormSqMat Ω (gradVec (extrap2Vec dPrev dCurr)) +
        (lam * ε ^ 2 / 4) * l2NormSqScalar Ω qCurr +
        (lam * ε ^ 2 / 4) * l2NormSqScalar Ω (extrap2ScalarField qPrev qCurr) +
        (lam / 2) * sCurr ^ 2 +
        (lam / 2) * (extrap2Real sPrev sCurr) ^ 2 := rfl

/-- Director-field energy identity `\eqref{ep2}` in the proof of `Theorem 2.1`. -/
theorem pcsav_director_energy_identity
    {D : GaussGreenBundle d} (hGG : IsGaussGreenBoundaryDomain Ω D)
    {dt lam γ ε T tNext : ℝ} (hdt : dt ≠ 0) (hε : ε ≠ 0)
    {uPrev uCurr dPrev dCurr dNext wNext : SpaceVec d → SpaceVec d}
    {qPrev qCurr qNext : SpaceVec d → ℝ} {sNext : ℝ}
    (heq_d : ∀ x ∈ Ω,
      (1 / (2 * dt)) • bdf2DiffVec dNext dCurr dPrev x +
        (sNext / savExp tNext T) • convectVec (extrap2Vec uPrev uCurr) (extrap2Vec dPrev dCurr) x +
        γ • wNext x = 0)
    (heq_w : ∀ x ∈ Ω,
      wNext x = -laplacianVec dNext x + qNext x • extrap2Vec dPrev dCurr x)
    (heq_q : ∀ x ∈ Ω,
      (1 / (2 * dt)) * bdf2DiffScalarField qNext qCurr qPrev x =
        (2 / ε ^ 2) *
          ⟪extrap2Vec dPrev dCurr x, (1 / (2 * dt)) • bdf2DiffVec dNext dCurr dPrev x⟫)
    (hdNext : ContDiff ℝ 2 dNext)
    (hdCurr : ContDiff ℝ 1 dCurr) (hdPrev : ContDiff ℝ 1 dPrev)
    (hbnd_dn : ∀ x ∈ frontier Ω,
      ∑ i : Fin d, (∑ j : Fin d, gradVec dNext x i j * D.outwardNormal x j) *
        bdf2DiffVec dNext dCurr dPrev x i = 0)
    (hint_bd_w : IntegrableOn (fun x ↦ ⟪bdf2DiffVec dNext dCurr dPrev x, wNext x⟫) Ω)
    (hint_conv_w : IntegrableOn
      (fun x ↦ ⟪convectVec (extrap2Vec uPrev uCurr) (extrap2Vec dPrev dCurr) x, wNext x⟫) Ω)
    (hint_w_sq : IntegrableOn (fun x ↦ ‖wNext x‖ ^ 2) Ω)
    (hint_d_lap1 : IntegrableOn
      (fun x ↦ ⟪-laplacianVec dNext x, bdf2DiffVec dNext dCurr dPrev x⟫) Ω)
    (hint_d_lap2 : IntegrableOn
      (fun x ↦ ∑ i, ∑ j, gradVec dNext x i j * gradVec (bdf2DiffVec dNext dCurr dPrev) x i j) Ω)
    (hint_qd : IntegrableOn
      (fun x ↦ qNext x * ⟪extrap2Vec dPrev dCurr x, bdf2DiffVec dNext dCurr dPrev x⟫) Ω)
    (hint_bq_q : IntegrableOn (fun x ↦ bdf2DiffScalarField qNext qCurr qPrev x * qNext x) Ω)
    (hint_gd1 : IntegrableOn (fun x ↦ ∑ i, ∑ j, gradVec dNext x i j ^ 2) Ω)
    (hint_gd2 : IntegrableOn (fun x ↦ ∑ i, ∑ j, gradVec (extrap2Vec dCurr dNext) x i j ^ 2) Ω)
    (hint_gd0 : IntegrableOn (fun x ↦ ∑ i, ∑ j, gradVec dCurr x i j ^ 2) Ω)
    (hint_gd01 : IntegrableOn (fun x ↦ ∑ i, ∑ j, gradVec (extrap2Vec dPrev dCurr) x i j ^ 2) Ω)
    (hint_gdd : IntegrableOn
      (fun x ↦ ∑ i, ∑ j,
        (gradVec dNext x i j - 2 * gradVec dCurr x i j + gradVec dPrev x i j) ^ 2) Ω)
    (hint_q1 : IntegrableOn (fun x ↦ (qNext x) ^ 2) Ω)
    (hint_q2 : IntegrableOn (fun x ↦ (extrap2ScalarField qCurr qNext x) ^ 2) Ω)
    (hint_q0 : IntegrableOn (fun x ↦ (qCurr x) ^ 2) Ω)
    (hint_q01 : IntegrableOn (fun x ↦ (extrap2ScalarField qPrev qCurr x) ^ 2) Ω)
    (hint_qd2 : IntegrableOn (fun x ↦ (qNext x - 2 * qCurr x + qPrev x) ^ 2) Ω) :
    2 * dt * lam * γ * l2NormSqVec Ω wNext +
      2 * dt * lam * (sNext / savExp tNext T) *
        l2InnerVec Ω (convectVec (extrap2Vec uPrev uCurr) (extrap2Vec dPrev dCurr)) wNext +
      (lam / 2) *
        (l2NormSqMat Ω (gradVec dNext) + l2NormSqMat Ω (gradVec (extrap2Vec dCurr dNext)) -
          l2NormSqMat Ω (gradVec dCurr) - l2NormSqMat Ω (gradVec (extrap2Vec dPrev dCurr))) +
      (lam * ε ^ 2 / 4) *
        (l2NormSqScalar Ω qNext + l2NormSqScalar Ω (extrap2ScalarField qCurr qNext) -
          l2NormSqScalar Ω qCurr - l2NormSqScalar Ω (extrap2ScalarField qPrev qCurr)) +
      (lam / 2) *
        l2NormSqMat Ω (fun x i j ↦ gradVec dNext x i j - 2 * gradVec dCurr x i j +
          gradVec dPrev x i j) +
      (lam * ε ^ 2 / 4) * l2NormSqScalar Ω (fun x ↦ qNext x - 2 * qCurr x + qPrev x) = 0 := by
  let uTil := extrap2Vec uPrev uCurr
  let dTil := extrap2Vec dPrev dCurr
  let bd := bdf2DiffVec dNext dCurr dPrev
  let bq := bdf2DiffScalarField qNext qCurr qPrev
  let α := sNext / savExp tNext T
  have h2dt : 2 * dt ≠ 0 := mul_ne_zero two_ne_zero hdt
  have hd_int : lam * l2InnerVec Ω bd wNext +
      2 * dt * lam * α * l2InnerVec Ω (convectVec uTil dTil) wNext +
      2 * dt * lam * γ * l2NormSqVec Ω wNext = 0 := by
    have hpt : ∀ x ∈ Ω,
        lam * ⟪bd x, wNext x⟫ + 2 * dt * lam * α * ⟪convectVec uTil dTil x, wNext x⟫ +
          2 * dt * lam * γ * ‖wNext x‖ ^ 2 = 0 := by
      intro x hx
      have h0 :
          ⟪(1 / (2 * dt)) • bd x + α • convectVec uTil dTil x + γ • wNext x, wNext x⟫ = 0 := by
        rw [heq_d x hx, inner_zero_left]
      rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
        RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq] at h0
      have hmul : (2 * dt * lam) *
          ((1 / (2 * dt)) * ⟪bd x, wNext x⟫ + α * ⟪convectVec uTil dTil x, wNext x⟫ +
            γ * ‖wNext x‖ ^ 2) = 0 := by rw [h0, mul_zero]
      have hcancel : (2 * dt * lam) * (1 / (2 * dt)) = lam := by field_simp
      linear_combination hmul - ⟪bd x, wNext x⟫ * hcancel
    have hint0 : ∫ x in Ω,
        ((lam * ⟪bd x, wNext x⟫ + 2 * dt * lam * α * ⟪convectVec uTil dTil x, wNext x⟫) +
          2 * dt * lam * γ * ‖wNext x‖ ^ 2) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero hpt
    have h12 : IntegrableOn
        (fun x ↦ lam * ⟪bd x, wNext x⟫ + 2 * dt * lam * α * ⟪convectVec uTil dTil x, wNext x⟫) Ω :=
      (hint_bd_w.const_mul lam).add (hint_conv_w.const_mul (2 * dt * lam * α))
    rw [integral_add h12 (hint_w_sq.const_mul (2 * dt * lam * γ)),
      integral_add (hint_bd_w.const_mul lam) (hint_conv_w.const_mul (2 * dt * lam * α)),
      integral_const_mul, integral_const_mul, integral_const_mul] at hint0
    simp only [← l2InnerVec_def, ← l2NormSqVec_def] at hint0
    exact hint0
  have hd_lap := l2InnerVec_neg_laplacianVec_eq_l2InnerMat_gradVec hGG hdNext
    (contDiff_bdf2DiffVec (hdNext.of_le one_le_two) hdCurr hdPrev)
    hint_d_lap1 hint_d_lap2 hbnd_dn
  have hw_int : l2InnerVec Ω bd wNext =
      l2InnerMat Ω (gradVec dNext) (gradVec bd) +
        l2InnerScalar Ω qNext (fun x ↦ ⟪dTil x, bd x⟫) := by
    have hpt : ∀ x ∈ Ω,
        ⟪bd x, wNext x⟫ -
          (⟪-laplacianVec dNext x, bd x⟫ + qNext x * ⟪dTil x, bd x⟫) = 0 := by
      intro x hx
      rw [heq_w x hx, inner_add_right, real_inner_smul_right,
        real_inner_comm (x := bd x) (y := -laplacianVec dNext x),
        real_inner_comm (x := bd x) (y := dTil x), sub_self]
    have h0 : ∫ x in Ω,
        (⟪bd x, wNext x⟫ - (⟪-laplacianVec dNext x, bd x⟫ + qNext x * ⟪dTil x, bd x⟫)) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero hpt
    have hadd_int :
        (∫ x in Ω, (⟪-laplacianVec dNext x, bd x⟫ + qNext x * ⟪dTil x, bd x⟫)) =
          (∫ x in Ω, ⟪-laplacianVec dNext x, bd x⟫) + (∫ x in Ω, qNext x * ⟪dTil x, bd x⟫) :=
      integral_add hint_d_lap1 hint_qd
    have hsub_int :
        (∫ x in Ω, (⟪bd x, wNext x⟫ - (⟪-laplacianVec dNext x, bd x⟫ + qNext x * ⟪dTil x, bd x⟫))) =
          (∫ x in Ω, ⟪bd x, wNext x⟫) -
            (∫ x in Ω, (⟪-laplacianVec dNext x, bd x⟫ + qNext x * ⟪dTil x, bd x⟫)) :=
      integral_sub hint_bd_w (hint_d_lap1.add hint_qd)
    rw [hsub_int, hadd_int] at h0
    rw [← l2InnerVec_def, ← l2InnerVec_def, ← l2InnerScalar_def, hd_lap] at h0
    linarith
  have hq_int : (lam * ε ^ 2 / 2) * l2InnerScalar Ω bq qNext =
      lam * l2InnerScalar Ω qNext (fun x ↦ ⟪dTil x, bd x⟫) := by
    have hpt : ∀ x ∈ Ω,
        (lam * ε ^ 2 / 2) * (bq x * qNext x) - lam * (qNext x * ⟪dTil x, bd x⟫) = 0 := by
      intro x hx
      have hq := heq_q x hx
      rw [inner_smul_right] at hq
      have hmul : (dt * lam * ε ^ 2) * ((1 / (2 * dt)) * bq x) =
          (dt * lam * ε ^ 2) * ((2 / ε ^ 2) * ((1 / (2 * dt)) * ⟪dTil x, bd x⟫)) :=
        congrArg ((dt * lam * ε ^ 2) * ·) hq
      have hc1 : (dt * lam * ε ^ 2) * ((1 / (2 * dt)) * bq x) =
          (lam * ε ^ 2 / 2) * bq x := by field_simp
      have hc2 : (dt * lam * ε ^ 2) * ((2 / ε ^ 2) * ((1 / (2 * dt)) * ⟪dTil x, bd x⟫)) =
          lam * ⟪dTil x, bd x⟫ := by field_simp
      rw [hc1, hc2] at hmul
      linear_combination qNext x * hmul
    have h0 : ∫ x in Ω,
        ((lam * ε ^ 2 / 2) * (bq x * qNext x) - lam * (qNext x * ⟪dTil x, bd x⟫)) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero hpt
    rw [integral_sub (hint_bq_q.const_mul (lam * ε ^ 2 / 2)) (hint_qd.const_mul lam),
      integral_const_mul, integral_const_mul] at h0
    rw [← l2InnerScalar_def, ← l2InnerScalar_def] at h0
    linarith
  have hgrad_bdf2 := l2InnerMat_gradVec_bdf2DiffVec_self Ω (hdNext.of_le one_le_two) hdCurr hdPrev
    hint_gd1 hint_gd2 hint_gd0 hint_gd01 hint_gdd
  have hq_bdf2 := l2InnerScalar_bdf2_self Ω hint_q1 hint_q2 hint_q0 hint_q01 hint_qd2
  have hcomb : 2 * dt * lam * γ * l2NormSqVec Ω wNext +
      2 * dt * lam * α * l2InnerVec Ω (convectVec uTil dTil) wNext +
      lam * l2InnerMat Ω (gradVec dNext) (gradVec bd) +
      (lam * ε ^ 2 / 2) * l2InnerScalar Ω bq qNext = 0 := by
    linear_combination hd_int - lam * hw_int + hq_int
  have hbq_eq : bq = fun x ↦ 3 * qNext x - 4 * qCurr x + qPrev x := rfl
  have hexq1 : extrap2ScalarField qCurr qNext = fun x ↦ 2 * qNext x - qCurr x := rfl
  have hexq0 : extrap2ScalarField qPrev qCurr = fun x ↦ 2 * qCurr x - qPrev x := rfl
  rw [hbq_eq, hgrad_bdf2, hq_bdf2] at hcomb
  rw [hexq1, hexq0]
  dsimp only [α, uTil, dTil] at hcomb ⊢
  linarith

/-- BDF2 velocity splitting identity `\eqref{ep32}` in the proof of `Theorem 2.1`. -/
theorem pcsav_velocity_bdf2_split
    {D : GaussGreenBundle d} (hGG : IsGaussGreenBoundaryDomain Ω D)
    {dt ν : ℝ} (hdt : dt ≠ 0)
    {uPrev uCurr uStar uNext : SpaceVec d → SpaceVec d}
    {pCurr pNext : SpaceVec d → ℝ}
    (heq_u : ∀ x ∈ Ω,
      (1 / (2 * dt)) • ((3 : ℝ) • uNext x - (3 : ℝ) • uStar x) +
        gradScalar (fun y ↦ pNext y - pCurr y + ν * divVec uStar y) x = 0)
    (hdiv_u : ∀ x ∈ Ω, divVec uNext x = 0)
    (hdiv_uCurr : ∀ x ∈ Ω, divVec uCurr x = 0)
    (hdiv_uPrev : ∀ x ∈ Ω, divVec uPrev x = 0)
    (hbnd_u : ∀ x ∈ frontier Ω, ∑ i : Fin d, uNext x i * D.outwardNormal x i = 0)
    (hbnd_uCurr : ∀ x ∈ frontier Ω, ∑ i : Fin d, uCurr x i * D.outwardNormal x i = 0)
    (hbnd_uPrev : ∀ x ∈ frontier Ω, ∑ i : Fin d, uPrev x i * D.outwardNormal x i = 0)
    (huStar : ContDiff ℝ 2 uStar)
    (huNext : ContDiff ℝ 1 uNext) (huCurr : ContDiff ℝ 1 uCurr) (huPrev : ContDiff ℝ 1 uPrev)
    (hpNext : ContDiff ℝ 1 pNext) (hpCurr : ContDiff ℝ 1 pCurr)
    (hint_bu_us : IntegrableOn (fun x ↦ ⟪bdf2DiffVec uStar uCurr uPrev x, uStar x⟫) Ω)
    (hint_us_u : IntegrableOn (fun x ↦ ⟪uStar x - uNext x, uStar x⟫) Ω)
    (hint_bu_u : IntegrableOn (fun x ↦ ⟪bdf2DiffVec uNext uCurr uPrev x, uNext x⟫) Ω)
    (hint_bu_diff : IntegrableOn
      (fun x ↦ ⟪bdf2DiffVec uNext uCurr uPrev x, uStar x - uNext x⟫) Ω)
    (hint_bu_gphi : IntegrableOn
      (fun x ↦ ⟪bdf2DiffVec uNext uCurr uPrev x,
        gradScalar (fun y ↦ pNext y - pCurr y + ν * divVec uStar y) x⟫) Ω)
    (hint_phi_div : IntegrableOn
      (fun x ↦ (pNext x - pCurr x + ν * divVec uStar x) *
        divVec (bdf2DiffVec uNext uCurr uPrev) x) Ω)
    (hint_us_sq : IntegrableOn (fun x ↦ ‖uStar x‖ ^ 2) Ω)
    (hint_u1_sq : IntegrableOn (fun x ↦ ‖uNext x‖ ^ 2) Ω)
    (hint_us_u1_sq : IntegrableOn (fun x ↦ ‖uStar x - uNext x‖ ^ 2) Ω)
    (hint_u2_sq : IntegrableOn (fun x ↦ ‖extrap2Vec uCurr uNext x‖ ^ 2) Ω)
    (hint_u0_sq : IntegrableOn (fun x ↦ ‖uCurr x‖ ^ 2) Ω)
    (hint_u01_sq : IntegrableOn (fun x ↦ ‖extrap2Vec uPrev uCurr x‖ ^ 2) Ω)
    (hint_ud2_sq : IntegrableOn
      (fun x ↦ ‖uNext x - (2 : ℝ) • uCurr x + uPrev x‖ ^ 2) Ω) :
    l2InnerVec Ω (bdf2DiffVec uStar uCurr uPrev) uStar =
      (3 / 2 : ℝ) * (l2NormSqVec Ω uStar - l2NormSqVec Ω uNext +
        l2NormSqVec Ω (fun x ↦ uStar x - uNext x)) +
      (1 / 2 : ℝ) * l2NormSqVec Ω uNext +
      (1 / 2 : ℝ) * l2NormSqVec Ω (extrap2Vec uCurr uNext) -
      (1 / 2 : ℝ) * l2NormSqVec Ω uCurr -
      (1 / 2 : ℝ) * l2NormSqVec Ω (extrap2Vec uPrev uCurr) +
      (1 / 2 : ℝ) * l2NormSqVec Ω (fun x ↦ uNext x - (2 : ℝ) • uCurr x + uPrev x) := by
  let buStar := bdf2DiffVec uStar uCurr uPrev
  let buNext := bdf2DiffVec uNext uCurr uPrev
  let φ : SpaceVec d → ℝ := fun y ↦ pNext y - pCurr y + ν * divVec uStar y
  have h2dt : 2 * dt ≠ 0 := mul_ne_zero two_ne_zero hdt
  have hsplit : l2InnerVec Ω buStar uStar =
      3 * l2InnerVec Ω (fun x ↦ uStar x - uNext x) uStar +
        l2InnerVec Ω buNext uNext +
        l2InnerVec Ω buNext (fun x ↦ uStar x - uNext x) := by
    have hpt : ∀ x ∈ Ω,
        ⟪buStar x, uStar x⟫ -
          (3 * ⟪uStar x - uNext x, uStar x⟫ + ⟪buNext x, uNext x⟫ +
            ⟪buNext x, uStar x - uNext x⟫) = 0 := by
      intro x _
      have hvec : buStar x = (3 : ℝ) • (uStar x - uNext x) + buNext x := by
        simp only [buStar, buNext, bdf2DiffVec]; module
      have hvec2 : uStar x = uNext x + (uStar x - uNext x) := by abel
      calc ⟪buStar x, uStar x⟫ -
          (3 * ⟪uStar x - uNext x, uStar x⟫ + ⟪buNext x, uNext x⟫ +
            ⟪buNext x, uStar x - uNext x⟫)
        _ = ⟪(3 : ℝ) • (uStar x - uNext x) + buNext x, uStar x⟫ -
            (3 * ⟪uStar x - uNext x, uStar x⟫ + ⟪buNext x, uNext x⟫ +
              ⟪buNext x, uStar x - uNext x⟫) := by rw [hvec]
        _ = 3 * ⟪uStar x - uNext x, uStar x⟫ + ⟪buNext x, uNext x + (uStar x - uNext x)⟫ -
            (3 * ⟪uStar x - uNext x, uStar x⟫ + ⟪buNext x, uNext x⟫ +
              ⟪buNext x, uStar x - uNext x⟫) := by
            rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, ← hvec2]
        _ = 0 := by rw [inner_add_right]; ring
    have h0 : ∫ x in Ω,
        (⟪buStar x, uStar x⟫ -
          (3 * ⟪uStar x - uNext x, uStar x⟫ + ⟪buNext x, uNext x⟫ +
            ⟪buNext x, uStar x - uNext x⟫)) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero hpt
    have h12 : IntegrableOn
        (fun x ↦ 3 * ⟪uStar x - uNext x, uStar x⟫ + ⟪buNext x, uNext x⟫) Ω :=
      (hint_us_u.const_mul (3 : ℝ)).add hint_bu_u
    have h123 : IntegrableOn
        (fun x ↦ 3 * ⟪uStar x - uNext x, uStar x⟫ + ⟪buNext x, uNext x⟫ +
          ⟪buNext x, uStar x - uNext x⟫) Ω :=
      h12.add hint_bu_diff
    rw [integral_sub hint_bu_us h123, integral_add h12 hint_bu_diff,
      integral_add (hint_us_u.const_mul (3 : ℝ)) hint_bu_u, integral_const_mul] at h0
    simp only [← l2InnerVec_def] at h0
    linarith
  have hdiff_grad : l2InnerVec Ω buNext (fun x ↦ uStar x - uNext x) =
      (2 * dt / 3) * l2InnerVec Ω buNext (gradScalar φ) := by
    have hpt : ∀ x ∈ Ω,
        ⟪buNext x, uStar x - uNext x⟫ - (2 * dt / 3) * ⟪buNext x, gradScalar φ x⟫ = 0 := by
      intro x hx
      have h0 : ⟪buNext x,
          (1 / (2 * dt)) • ((3 : ℝ) • uNext x - (3 : ℝ) • uStar x) + gradScalar φ x⟫ = 0 := by
        rw [heq_u x hx, inner_zero_right]
      have hvec : (3 : ℝ) • uNext x - (3 : ℝ) • uStar x = -(3 : ℝ) • (uStar x - uNext x) := by
        module
      rw [hvec, inner_add_right, real_inner_smul_right, real_inner_smul_right] at h0
      have hmul : (2 * dt / 3) *
          ((1 / (2 * dt)) * (-3 * ⟪buNext x, uStar x - uNext x⟫) +
            ⟪buNext x, gradScalar φ x⟫) = 0 := by rw [h0, mul_zero]
      have hc : (2 * dt / 3) * ((1 / (2 * dt)) * (-3 : ℝ)) = -1 := by field_simp
      linear_combination -hmul + ⟪buNext x, uStar x - uNext x⟫ * hc
    have h0 : ∫ x in Ω,
        (⟪buNext x, uStar x - uNext x⟫ - (2 * dt / 3) * ⟪buNext x, gradScalar φ x⟫) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero hpt
    rw [integral_sub hint_bu_diff (hint_bu_gphi.const_mul (2 * dt / 3)),
      integral_const_mul] at h0
    simp only [← l2InnerVec_def] at h0
    linarith
  have hφ_cd : ContDiff ℝ 1 φ :=
    (hpNext.sub hpCurr).add ((contDiff_divVec huStar).const_smul ν)
  have hφ_orth : l2InnerVec Ω buNext (gradScalar φ) = 0 := by
    rw [l2InnerVec_comm]
    have hibp := l2InnerVec_gradScalar_eq_neg_l2InnerScalar_divVec hGG hφ_cd
      (contDiff_bdf2DiffVec huNext huCurr huPrev)
      (by simpa [real_inner_comm] using hint_bu_gphi) hint_phi_div
      (fun x hx ↦ by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, bdf2DiffVec,
          PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        have h1 := hbnd_u x hx
        have h2 := hbnd_uCurr x hx
        have h3 := hbnd_uPrev x hx
        have hsum : ∑ i : Fin d, (3 * uNext x i - 4 * uCurr x i + uPrev x i) *
            D.outwardNormal x i =
            3 * (∑ i : Fin d, uNext x i * D.outwardNormal x i) -
            4 * (∑ i : Fin d, uCurr x i * D.outwardNormal x i) +
            (∑ i : Fin d, uPrev x i * D.outwardNormal x i) := by
          simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        simp_rw [mul_comm ((D.outwardNormal x).ofLp _)
          (3 * (uNext x).ofLp _ - 4 * (uCurr x).ofLp _ + (uPrev x).ofLp _)]
        rw [hsum, h1, h2, h3]
        ring)
    have hdiv0 : l2InnerScalar Ω φ (divVec buNext) = 0 := by
      simp only [l2InnerScalar_def]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        simp [buNext, divVec_bdf2DiffVec huNext huCurr huPrev,
          hdiv_u x hx, hdiv_uCurr x hx, hdiv_uPrev x hx]
    rw [hibp, hdiv0, neg_zero]
  have hsub_us := l2InnerVec_sub_self Ω hint_us_sq hint_u1_sq hint_us_u1_sq
  have hbdf2_u := l2InnerVec_bdf2_self Ω hint_u1_sq hint_u2_sq hint_u0_sq hint_u01_sq hint_ud2_sq
  rw [hφ_orth, mul_zero] at hdiff_grad
  dsimp only [buStar, buNext] at hsplit hdiff_grad
  have hbu_eq : bdf2DiffVec uNext uCurr uPrev =
      fun x ↦ (3 : ℝ) • uNext x - (4 : ℝ) • uCurr x + uPrev x := rfl
  have hex1_eq : extrap2Vec uCurr uNext = fun x ↦ (2 : ℝ) • uNext x - uCurr x := rfl
  have hex0_eq : extrap2Vec uPrev uCurr = fun x ↦ (2 : ℝ) • uCurr x - uPrev x := rfl
  rw [hbu_eq] at hsplit hdiff_grad
  rw [hex1_eq, hex0_eq]
  linear_combination hsplit + 3 * hsub_us + hbdf2_u + hdiff_grad

/-- Rotational pressure-correction projection identities `\eqref{ep34}` and `\eqref{ep35}` in the
proof of `Theorem 2.1`. -/
theorem pcsav_pressure_projection_identity
    {D : GaussGreenBundle d} (hGG : IsGaussGreenBoundaryDomain Ω D)
    {dt ν : ℝ} (hdt : dt ≠ 0) (hν : ν ≠ 0)
    {uStar uNext : SpaceVec d → SpaceVec d}
    {pCurr pNext gCurr : SpaceVec d → ℝ}
    (heq_u : ∀ x ∈ Ω,
      (1 / (2 * dt)) • ((3 : ℝ) • uNext x - (3 : ℝ) • uStar x) +
        gradScalar (fun y ↦ pNext y - pCurr y + ν * divVec uStar y) x = 0)
    (hdiv_u : ∀ x ∈ Ω, divVec uNext x = 0)
    (hbnd_uNext : ∀ x ∈ frontier Ω, ∑ i : Fin d, uNext x i * D.outwardNormal x i = 0)
    (hbnd_uStar : ∀ x ∈ frontier Ω, uStar x = 0)
    (huStar : ContDiff ℝ 2 uStar) (huNext : ContDiff ℝ 1 uNext)
    (hpCurr : ContDiff ℝ 1 pCurr) (hpNext : ContDiff ℝ 1 pNext) (hgCurr : ContDiff ℝ 1 gCurr)
    (hint_u1 : IntegrableOn (fun x ↦ ‖uNext x‖ ^ 2) Ω)
    (hint_us : IntegrableOn (fun x ↦ ‖uStar x‖ ^ 2) Ω)
    (hint_gh1 : IntegrableOn (fun x ↦ ‖gradScalar (hField pNext (gStep ν uStar gCurr)) x‖ ^ 2) Ω)
    (hint_gh0 : IntegrableOn (fun x ↦ ‖gradScalar (hField pCurr gCurr) x‖ ^ 2) Ω)
    (hint_u1_gh1 : IntegrableOn
      (fun x ↦ ⟪uNext x, gradScalar (hField pNext (gStep ν uStar gCurr)) x⟫) Ω)
    (hint_us_gh0 : IntegrableOn (fun x ↦ ⟪uStar x, gradScalar (hField pCurr gCurr) x⟫) Ω)
    (hint_us_gp0 : IntegrableOn (fun x ↦ ⟪uStar x, gradScalar pCurr x⟫) Ω)
    (hint_us_gg0 : IntegrableOn (fun x ↦ ⟪uStar x, gradScalar gCurr x⟫) Ω)
    (hint_h1_div1 : IntegrableOn
      (fun x ↦ hField pNext (gStep ν uStar gCurr) x * divVec uNext x) Ω)
    (hint_g0_divus : IntegrableOn (fun x ↦ gCurr x * divVec uStar x) Ω)
    (hint_g1_sq : IntegrableOn (fun x ↦ (gStep ν uStar gCurr x) ^ 2) Ω)
    (hint_g0_sq : IntegrableOn (fun x ↦ (gCurr x) ^ 2) Ω)
    (hint_divus_sq : IntegrableOn (fun x ↦ (divVec uStar x) ^ 2) Ω)
    (hint_curl_us : IntegrableOn
      (fun x ↦ (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        (gradVec uStar x j i - gradVec uStar x i j) ^ 2) Ω)
    (hint_grad_us : IntegrableOn (fun x ↦ ∑ i : Fin d, ∑ j : Fin d, (gradVec uStar x i j) ^ 2) Ω) :
    (3 / 2 : ℝ) * l2NormSqVec Ω uNext +
      (2 / 3 : ℝ) * dt ^ 2 * l2NormSqVec Ω (gradScalar (hField pNext (gStep ν uStar gCurr))) =
    (3 / 2 : ℝ) * l2NormSqVec Ω uStar +
      (2 / 3 : ℝ) * dt ^ 2 * l2NormSqVec Ω (gradScalar (hField pCurr gCurr)) +
      2 * dt * l2InnerVec Ω uStar (gradScalar pCurr) +
      dt * ν⁻¹ * l2NormSqScalar Ω gCurr -
      dt * ν⁻¹ * l2NormSqScalar Ω (gStep ν uStar gCurr) +
      dt * ν * l2NormSqMat Ω (gradVec uStar) -
      dt * ν * curlNormSq Ω uStar := by
  let gNext := gStep ν uStar gCurr
  let hNext := hField pNext gNext
  let hCurr := hField pCurr gCurr
  have hdiv_cd : ContDiff ℝ 1 (divVec uStar) := contDiff_divVec huStar
  have hgNext_cd : ContDiff ℝ 1 gNext :=
    (hdiv_cd.const_smul ν).add hgCurr
  have hhNext_cd : ContDiff ℝ 1 hNext := hpNext.add hgNext_cd
  have hhCurr_cd : ContDiff ℝ 1 hCurr := hpCurr.add hgCurr
  have hvec_eq : ∀ x ∈ Ω,
      uNext x + ((2 * dt / 3) • gradScalar hNext x) =
        uStar x + ((2 * dt / 3) • gradScalar hCurr x) := by
    intro x hx
    have hdiff_p : ∀ y, hNext y - hCurr y = pNext y - pCurr y + ν * divVec uStar y := by
      intro y; simp only [hNext, hCurr, gNext, hField, gStep]; ring
    have hgrad_h : gradScalar hNext x - gradScalar hCurr x =
        gradScalar (fun y ↦ pNext y - pCurr y + ν * divVec uStar y) x := by
      ext j
      simp only [gradScalar_apply, PiLp.sub_apply]
      have heq_fun : (fun y ↦ pNext y - pCurr y + ν * divVec uStar y) =
          fun y ↦ hNext y - hCurr y := funext fun y ↦ (hdiff_p y).symm
      rw [heq_fun, fderiv_fun_sub (hhNext_cd.differentiable one_ne_zero x)
        (hhCurr_cd.differentiable one_ne_zero x)]
      simp only [sub_apply]
    have h0 := heq_u x hx
    rw [← hgrad_h] at h0
    have hmul : ((2 * dt / 3) • ((1 / (2 * dt)) • ((3 : ℝ) • uNext x - (3 : ℝ) • uStar x) +
        (gradScalar hNext x - gradScalar hCurr x))) = 0 := by rw [h0, smul_zero]
    rw [smul_add, smul_smul] at hmul
    have hc : (2 * dt / 3) * (1 / (2 * dt)) = 1 / 3 := by field_simp
    rw [hc] at hmul
    have h1 : (1 / 3 : ℝ) • ((3 : ℝ) • uNext x - (3 : ℝ) • uStar x) = uNext x - uStar x := by
      module
    rw [h1] at hmul
    calc uNext x + (2 * dt / 3) • gradScalar hNext x
      _ = (uNext x - uStar x + ((2 * dt / 3) • gradScalar hNext x -
            (2 * dt / 3) • gradScalar hCurr x)) +
          (uStar x + (2 * dt / 3) • gradScalar hCurr x) := by module
      _ = 0 + (uStar x + (2 * dt / 3) • gradScalar hCurr x) := by
          rw [← smul_sub, hmul]
      _ = uStar x + (2 * dt / 3) • gradScalar hCurr x := zero_add _
  have hsq_eq :
      l2NormSqVec Ω uNext + (4 * dt / 3) * l2InnerVec Ω uNext (gradScalar hNext) +
        (4 / 9 : ℝ) * dt ^ 2 * l2NormSqVec Ω (gradScalar hNext) =
      l2NormSqVec Ω uStar + (4 * dt / 3) * l2InnerVec Ω uStar (gradScalar hCurr) +
        (4 / 9 : ℝ) * dt ^ 2 * l2NormSqVec Ω (gradScalar hCurr) := by
    have hpt : ∀ x ∈ Ω,
        (‖uNext x‖ ^ 2 + (4 * dt / 3) * ⟪uNext x, gradScalar hNext x⟫ +
          (4 / 9 : ℝ) * dt ^ 2 * ‖gradScalar hNext x‖ ^ 2) -
        (‖uStar x‖ ^ 2 + (4 * dt / 3) * ⟪uStar x, gradScalar hCurr x⟫ +
          (4 / 9 : ℝ) * dt ^ 2 * ‖gradScalar hCurr x‖ ^ 2) = 0 := by
      intro x hx
      have hnorm : ‖uNext x + (2 * dt / 3) • gradScalar hNext x‖ ^ 2 =
          ‖uStar x + (2 * dt / 3) • gradScalar hCurr x‖ ^ 2 := by
        rw [hvec_eq x hx]
      have hcomm1 : ⟪gradScalar hNext x, uNext x⟫ = ⟪uNext x, gradScalar hNext x⟫ :=
        real_inner_comm _ _
      have hcomm2 : ⟪gradScalar hCurr x, uStar x⟫ = ⟪uStar x, gradScalar hCurr x⟫ :=
        real_inner_comm _ _
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        inner_add_left, inner_add_right, inner_add_right,
        inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hcomm1, hcomm2] at hnorm
      linarith
    have h0 : ∫ x in Ω,
        ((‖uNext x‖ ^ 2 + (4 * dt / 3) * ⟪uNext x, gradScalar hNext x⟫ +
          (4 / 9 : ℝ) * dt ^ 2 * ‖gradScalar hNext x‖ ^ 2) -
        (‖uStar x‖ ^ 2 + (4 * dt / 3) * ⟪uStar x, gradScalar hCurr x⟫ +
          (4 / 9 : ℝ) * dt ^ 2 * ‖gradScalar hCurr x‖ ^ 2)) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero hpt
    have hL1 : IntegrableOn
        (fun x ↦ ‖uNext x‖ ^ 2 + (4 * dt / 3) * ⟪uNext x, gradScalar hNext x⟫) Ω :=
      hint_u1.add (hint_u1_gh1.const_mul (4 * dt / 3))
    have hL : IntegrableOn
        (fun x ↦ ‖uNext x‖ ^ 2 + (4 * dt / 3) * ⟪uNext x, gradScalar hNext x⟫ +
          (4 / 9 : ℝ) * dt ^ 2 * ‖gradScalar hNext x‖ ^ 2) Ω :=
      hL1.add (hint_gh1.const_mul ((4 / 9 : ℝ) * dt ^ 2))
    have hR1 : IntegrableOn
        (fun x ↦ ‖uStar x‖ ^ 2 + (4 * dt / 3) * ⟪uStar x, gradScalar hCurr x⟫) Ω :=
      hint_us.add (hint_us_gh0.const_mul (4 * dt / 3))
    have hR : IntegrableOn
        (fun x ↦ ‖uStar x‖ ^ 2 + (4 * dt / 3) * ⟪uStar x, gradScalar hCurr x⟫ +
          (4 / 9 : ℝ) * dt ^ 2 * ‖gradScalar hCurr x‖ ^ 2) Ω :=
      hR1.add (hint_gh0.const_mul ((4 / 9 : ℝ) * dt ^ 2))
    rw [integral_sub hL hR, integral_add hL1 (hint_gh1.const_mul ((4 / 9 : ℝ) * dt ^ 2)),
      integral_add hint_u1 (hint_u1_gh1.const_mul (4 * dt / 3)),
      integral_add hR1 (hint_gh0.const_mul ((4 / 9 : ℝ) * dt ^ 2)),
      integral_add hint_us (hint_us_gh0.const_mul (4 * dt / 3)),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at h0
    simp only [← l2NormSqVec_def, ← l2InnerVec_def] at h0
    linarith
  have hu1_orth : l2InnerVec Ω uNext (gradScalar hNext) = 0 := by
    rw [l2InnerVec_comm]
    have hibp := l2InnerVec_gradScalar_eq_neg_l2InnerScalar_divVec hGG hhNext_cd huNext
      (by simpa [real_inner_comm] using hint_u1_gh1) hint_h1_div1
      (fun x hx ↦ by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        simp_rw [mul_comm ((D.outwardNormal x).ofLp _) ((uNext x).ofLp _)]
        rw [hbnd_uNext x hx, mul_zero])
    have hdiv0 : l2InnerScalar Ω hNext (divVec uNext) = 0 := by
      simp only [l2InnerScalar_def]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [hdiv_u x hx]
    rw [hibp, hdiv0, neg_zero]
  have hus_split : l2InnerVec Ω uStar (gradScalar hCurr) =
      l2InnerVec Ω uStar (gradScalar pCurr) + l2InnerVec Ω uStar (gradScalar gCurr) := by
    have hpt : ∀ x ∈ Ω,
        ⟪uStar x, gradScalar hCurr x⟫ -
          (⟪uStar x, gradScalar pCurr x⟫ + ⟪uStar x, gradScalar gCurr x⟫) = 0 := by
      intro x _
      have hg : gradScalar hCurr x = gradScalar pCurr x + gradScalar gCurr x := by
        ext j
        simp only [gradScalar_apply, PiLp.add_apply]
        have heq_f : hCurr = fun y ↦ pCurr y + gCurr y := rfl
        rw [heq_f, fderiv_fun_add (hpCurr.differentiable one_ne_zero x)
          (hgCurr.differentiable one_ne_zero x)]
        simp only [add_apply]
      rw [hg, inner_add_right, sub_self]
    have h0 : ∫ x in Ω,
        (⟪uStar x, gradScalar hCurr x⟫ -
          (⟪uStar x, gradScalar pCurr x⟫ + ⟪uStar x, gradScalar gCurr x⟫)) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero hpt
    have hrhs : IntegrableOn
        (fun x ↦ ⟪uStar x, gradScalar pCurr x⟫ + ⟪uStar x, gradScalar gCurr x⟫) Ω :=
      hint_us_gp0.add hint_us_gg0
    rw [integral_sub hint_us_gh0 hrhs, integral_add hint_us_gp0 hint_us_gg0] at h0
    simp only [← l2InnerVec_def] at h0
    linarith
  have hus_g0 : l2InnerVec Ω uStar (gradScalar gCurr) =
      -l2InnerScalar Ω gCurr (divVec uStar) := by
    rw [l2InnerVec_comm]
    exact l2InnerVec_gradScalar_eq_neg_l2InnerScalar_divVec hGG hgCurr (huStar.of_le one_le_two)
      (by simpa [real_inner_comm] using hint_us_gg0) hint_g0_divus
      (fun x hx ↦ by simp [hbnd_uStar x hx])
  have hg_ident : (4 * dt / 3) * l2InnerVec Ω uStar (gradScalar gCurr) =
      (2 * dt / 3) * ν⁻¹ * l2NormSqScalar Ω gCurr -
        (2 * dt / 3) * ν⁻¹ * l2NormSqScalar Ω gNext +
        (2 * dt / 3) * ν * l2NormSqScalar Ω (divVec uStar) := by
    rw [hus_g0]
    have hg_sub : l2InnerScalar Ω (fun x ↦ gNext x - gCurr x) gCurr =
        (1 / 2 : ℝ) * (l2NormSqScalar Ω gNext - l2NormSqScalar Ω gCurr -
          l2NormSqScalar Ω (fun x ↦ gNext x - gCurr x)) := by
      have hsub := l2InnerScalar_sub_self Ω hint_g1_sq hint_g0_sq
        (by
          have heq : (fun x ↦ (gNext x - gCurr x) ^ 2) =
              fun x ↦ ν ^ 2 * (divVec uStar x) ^ 2 := by
            ext x; simp only [gNext, gStep]; ring
          rw [heq]; exact hint_divus_sq.const_mul (ν ^ 2))
      have hrel : l2InnerScalar Ω (fun x ↦ gNext x - gCurr x) gNext -
          l2InnerScalar Ω (fun x ↦ gNext x - gCurr x) gCurr =
          l2NormSqScalar Ω (fun x ↦ gNext x - gCurr x) := by
        have hpt : ∀ x, (gNext x - gCurr x) * gNext x - (gNext x - gCurr x) * gCurr x =
            (gNext x - gCurr x) ^ 2 := fun x ↦ by ring
        simp only [l2InnerScalar_def, l2NormSqScalar_def]
        have hint_a : IntegrableOn (fun x ↦ (gNext x - gCurr x) * gNext x) Ω := by
          have heq : (fun x ↦ (gNext x - gCurr x) * gNext x) =
              fun x ↦ (1 / 2 : ℝ) * ((gNext x) ^ 2 - (gCurr x) ^ 2 + (gNext x - gCurr x) ^ 2) := by
            ext x; ring
          rw [heq]
          exact ((hint_g1_sq.sub hint_g0_sq).add (by
            have heq2 : (fun x ↦ (gNext x - gCurr x) ^ 2) =
                fun x ↦ ν ^ 2 * (divVec uStar x) ^ 2 := by
              ext x; simp only [gNext, gStep]; ring
            rw [heq2]; exact hint_divus_sq.const_mul (ν ^ 2))).const_mul (1 / 2 : ℝ)
        have hint_b : IntegrableOn (fun x ↦ (gNext x - gCurr x) * gCurr x) Ω := by
          have heq : (fun x ↦ (gNext x - gCurr x) * gCurr x) =
              fun x ↦ (gNext x - gCurr x) * gNext x - (gNext x - gCurr x) ^ 2 := by
            ext x; ring
          rw [heq]
          exact hint_a.sub (by
            have heq2 : (fun x ↦ (gNext x - gCurr x) ^ 2) =
                fun x ↦ ν ^ 2 * (divVec uStar x) ^ 2 := by
              ext x; simp only [gNext, gStep]; ring
            rw [heq2]; exact hint_divus_sq.const_mul (ν ^ 2))
        rw [← integral_sub hint_a hint_b]
        simp_rw [hpt]
      linarith
    have hdiv_rel : l2InnerScalar Ω gCurr (divVec uStar) =
        ν⁻¹ * l2InnerScalar Ω (fun x ↦ gNext x - gCurr x) gCurr := by
      have hpt : ∀ x, gCurr x * divVec uStar x = ν⁻¹ * ((gNext x - gCurr x) * gCurr x) := by
        intro x
        simp only [gNext, gStep]
        field_simp
        ring
      simp only [l2InnerScalar_def, hpt, integral_const_mul]
    have hdiff_norm : l2NormSqScalar Ω (fun x ↦ gNext x - gCurr x) =
        ν ^ 2 * l2NormSqScalar Ω (divVec uStar) := by
      have hpt : ∀ x, (gNext x - gCurr x) ^ 2 = ν ^ 2 * (divVec uStar x) ^ 2 := by
        intro x; simp only [gNext, gStep]; ring
      simp only [l2NormSqScalar_def, hpt, integral_const_mul]
    rw [hdiv_rel, hg_sub, hdiff_norm]
    field_simp
    ring
  have hcurl := curlNormSq_add_divVec_normSq_eq_gradVec_normSq hGG huStar
    hint_curl_us hint_divus_sq hint_grad_us hbnd_uStar
  rw [hu1_orth, mul_zero, add_zero, hus_split, mul_add, hg_ident] at hsq_eq
  dsimp only [hNext, hCurr, gNext] at hsq_eq ⊢
  linear_combination (3 / 2 : ℝ) * hsq_eq + (dt * ν) * hcurl

/-- Velocity-pressure energy identity `\eqref{ep5}` in the proof of `Theorem 2.1`. -/
theorem pcsav_velocity_energy_identity
    {D : GaussGreenBundle d} (hGG : IsGaussGreenBoundaryDomain Ω D)
    {dt ν lam : ℝ} (hdt : dt ≠ 0) (hν : ν ≠ 0)
    {uPrev uCurr uStar uNext dPrev dCurr wPrev wCurr : SpaceVec d → SpaceVec d}
    {pCurr pNext gCurr : SpaceVec d → ℝ} {α : ℝ}
    (heq_uStar : ∀ x ∈ Ω,
      (1 / (2 * dt)) • bdf2DiffVec uStar uCurr uPrev x +
        convectVec (extrap2Vec uPrev uCurr) uStar x +
        (1 / 2 : ℝ) • (divVec (extrap2Vec uPrev uCurr) x • uStar x) -
        ν • laplacianVec uStar x + gradScalar pCurr x =
      (lam * α) • gradVecTransposeMul (extrap2Vec dPrev dCurr) (extrap2Vec wPrev wCurr) x)
    (hbnd_uStar : ∀ x ∈ frontier Ω, uStar x = 0)
    (heq_uNext : ∀ x ∈ Ω,
      (1 / (2 * dt)) • ((3 : ℝ) • uNext x - (3 : ℝ) • uStar x) +
        gradScalar (fun y ↦ pNext y - pCurr y + ν * divVec uStar y) x = 0)
    (hdiv_uNext : ∀ x ∈ Ω, divVec uNext x = 0)
    (hdiv_uCurr : ∀ x ∈ Ω, divVec uCurr x = 0)
    (hdiv_uPrev : ∀ x ∈ Ω, divVec uPrev x = 0)
    (hbnd_uNext : ∀ x ∈ frontier Ω, ∑ i : Fin d, uNext x i * D.outwardNormal x i = 0)
    (hbnd_uCurr : ∀ x ∈ frontier Ω, ∑ i : Fin d, uCurr x i * D.outwardNormal x i = 0)
    (hbnd_uPrev : ∀ x ∈ frontier Ω, ∑ i : Fin d, uPrev x i * D.outwardNormal x i = 0)
    (huStar : ContDiff ℝ 2 uStar)
    (huNext : ContDiff ℝ 1 uNext) (huCurr : ContDiff ℝ 1 uCurr) (huPrev : ContDiff ℝ 1 uPrev)
    (hpCurr : ContDiff ℝ 1 pCurr) (hpNext : ContDiff ℝ 1 pNext) (hgCurr : ContDiff ℝ 1 gCurr)
    (hint_bu_us : IntegrableOn (fun x ↦ ⟪bdf2DiffVec uStar uCurr uPrev x, uStar x⟫) Ω)
    (hint_conv_us : IntegrableOn
      (fun x ↦ ⟪convectVec (extrap2Vec uPrev uCurr) uStar x, uStar x⟫) Ω)
    (hint_div_us : IntegrableOn
      (fun x ↦ ⟪divVec (extrap2Vec uPrev uCurr) x • uStar x, uStar x⟫) Ω)
    (hint_lap_us : IntegrableOn (fun x ↦ ⟪-laplacianVec uStar x, uStar x⟫) Ω)
    (hint_grad_us : IntegrableOn (fun x ↦ ∑ i, ∑ j, gradVec uStar x i j ^ 2) Ω)
    (hint_gp0_us : IntegrableOn (fun x ↦ ⟪gradScalar pCurr x, uStar x⟫) Ω)
    (hint_stress_us : IntegrableOn
      (fun x ↦ ⟪gradVecTransposeMul (extrap2Vec dPrev dCurr) (extrap2Vec wPrev wCurr) x,
        uStar x⟫) Ω)
    (hint_us_u : IntegrableOn (fun x ↦ ⟪uStar x - uNext x, uStar x⟫) Ω)
    (hint_bu_u : IntegrableOn (fun x ↦ ⟪bdf2DiffVec uNext uCurr uPrev x, uNext x⟫) Ω)
    (hint_bu_diff : IntegrableOn
      (fun x ↦ ⟪bdf2DiffVec uNext uCurr uPrev x, uStar x - uNext x⟫) Ω)
    (hint_bu_gphi : IntegrableOn
      (fun x ↦ ⟪bdf2DiffVec uNext uCurr uPrev x,
        gradScalar (fun y ↦ pNext y - pCurr y + ν * divVec uStar y) x⟫) Ω)
    (hint_phi_div : IntegrableOn
      (fun x ↦ (pNext x - pCurr x + ν * divVec uStar x) *
        divVec (bdf2DiffVec uNext uCurr uPrev) x) Ω)
    (hint_us_sq : IntegrableOn (fun x ↦ ‖uStar x‖ ^ 2) Ω)
    (hint_u1_sq : IntegrableOn (fun x ↦ ‖uNext x‖ ^ 2) Ω)
    (hint_us_u1_sq : IntegrableOn (fun x ↦ ‖uStar x - uNext x‖ ^ 2) Ω)
    (hint_u2_sq : IntegrableOn (fun x ↦ ‖extrap2Vec uCurr uNext x‖ ^ 2) Ω)
    (hint_u0_sq : IntegrableOn (fun x ↦ ‖uCurr x‖ ^ 2) Ω)
    (hint_u01_sq : IntegrableOn (fun x ↦ ‖extrap2Vec uPrev uCurr x‖ ^ 2) Ω)
    (hint_ud2_sq : IntegrableOn
      (fun x ↦ ‖uNext x - (2 : ℝ) • uCurr x + uPrev x‖ ^ 2) Ω)
    (hint_gh1 : IntegrableOn (fun x ↦ ‖gradScalar (hField pNext (gStep ν uStar gCurr)) x‖ ^ 2) Ω)
    (hint_gh0 : IntegrableOn (fun x ↦ ‖gradScalar (hField pCurr gCurr) x‖ ^ 2) Ω)
    (hint_u1_gh1 : IntegrableOn
      (fun x ↦ ⟪uNext x, gradScalar (hField pNext (gStep ν uStar gCurr)) x⟫) Ω)
    (hint_us_gh0 : IntegrableOn (fun x ↦ ⟪uStar x, gradScalar (hField pCurr gCurr) x⟫) Ω)
    (hint_us_gp0 : IntegrableOn (fun x ↦ ⟪uStar x, gradScalar pCurr x⟫) Ω)
    (hint_us_gg0 : IntegrableOn (fun x ↦ ⟪uStar x, gradScalar gCurr x⟫) Ω)
    (hint_h1_div1 : IntegrableOn
      (fun x ↦ hField pNext (gStep ν uStar gCurr) x * divVec uNext x) Ω)
    (hint_g0_divus : IntegrableOn (fun x ↦ gCurr x * divVec uStar x) Ω)
    (hint_g1_sq : IntegrableOn (fun x ↦ (gStep ν uStar gCurr x) ^ 2) Ω)
    (hint_g0_sq : IntegrableOn (fun x ↦ (gCurr x) ^ 2) Ω)
    (hint_divus_sq : IntegrableOn (fun x ↦ (divVec uStar x) ^ 2) Ω)
    (hint_curl_us : IntegrableOn
      (fun x ↦ (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        (gradVec uStar x j i - gradVec uStar x i j) ^ 2) Ω) :
    (1 / 2 : ℝ) * l2NormSqVec Ω uNext +
      (1 / 2 : ℝ) * l2NormSqVec Ω (extrap2Vec uCurr uNext) +
      (2 / 3 : ℝ) * dt ^ 2 * l2NormSqVec Ω (gradScalar (hField pNext (gStep ν uStar gCurr))) +
      dt * ν⁻¹ * l2NormSqScalar Ω (gStep ν uStar gCurr) +
      (3 / 2 : ℝ) * l2NormSqVec Ω (fun x ↦ uStar x - uNext x) +
      dt * ν * l2NormSqMat Ω (gradVec uStar) +
      dt * ν * curlNormSq Ω uStar +
      (1 / 2 : ℝ) * l2NormSqVec Ω (fun x ↦ uNext x - (2 : ℝ) • uCurr x + uPrev x) =
    (1 / 2 : ℝ) * l2NormSqVec Ω uCurr +
      (1 / 2 : ℝ) * l2NormSqVec Ω (extrap2Vec uPrev uCurr) +
      (2 / 3 : ℝ) * dt ^ 2 * l2NormSqVec Ω (gradScalar (hField pCurr gCurr)) +
      dt * ν⁻¹ * l2NormSqScalar Ω gCurr +
      2 * dt * lam * α *
        l2InnerVec Ω (convectVec uStar (extrap2Vec dPrev dCurr)) (extrap2Vec wPrev wCurr) := by
  let uTil := extrap2Vec uPrev uCurr
  let dTil := extrap2Vec dPrev dCurr
  let wTil := extrap2Vec wPrev wCurr
  let buStar := bdf2DiffVec uStar uCurr uPrev
  have huTil_cd : ContDiff ℝ 1 uTil :=
    (huCurr.const_smul (2 : ℝ)).sub huPrev
  have hskew := l2InnerVec_convectVec_skew hGG huTil_cd (huStar.of_le one_le_two)
    hint_conv_us hint_div_us hbnd_uStar
  have hlap := l2InnerVec_neg_laplacianVec_eq_l2InnerMat_gradVec hGG huStar
    (huStar.of_le one_le_two) hint_lap_us (by simpa [sq] using hint_grad_us)
    (fun x hx ↦ by simp [hbnd_uStar x hx])
  rw [l2InnerMat_self] at hlap
  have hm_int : l2InnerVec Ω buStar uStar +
      2 * dt * ν * l2NormSqMat Ω (gradVec uStar) +
      2 * dt * l2InnerVec Ω (gradScalar pCurr) uStar =
      2 * dt * lam * α * l2InnerVec Ω (gradVecTransposeMul dTil wTil) uStar := by
    have hpt : ∀ x ∈ Ω,
        ⟪buStar x, uStar x⟫ +
          2 * dt * (⟪convectVec uTil uStar x, uStar x⟫ +
            (1 / 2 : ℝ) * ⟪divVec uTil x • uStar x, uStar x⟫) +
          2 * dt * ν * ⟪-laplacianVec uStar x, uStar x⟫ +
          2 * dt * ⟪gradScalar pCurr x, uStar x⟫ -
          2 * dt * lam * α * ⟪gradVecTransposeMul dTil wTil x, uStar x⟫ = 0 := by
      intro x hx
      have h0 : ⟪(1 / (2 * dt)) • buStar x + convectVec uTil uStar x +
          (1 / 2 : ℝ) • (divVec uTil x • uStar x) - ν • laplacianVec uStar x +
          gradScalar pCurr x, uStar x⟫ =
          ⟪(lam * α) • gradVecTransposeMul dTil wTil x, uStar x⟫ :=
        congrArg (fun z ↦ ⟪z, uStar x⟫) (heq_uStar x hx)
      have hneg : -(ν • laplacianVec uStar x) = ν • (-laplacianVec uStar x) := by
        rw [← smul_neg]
      rw [sub_eq_add_neg _ (ν • laplacianVec uStar x), hneg,
        inner_add_left, inner_add_left, inner_add_left, inner_add_left,
        inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
        RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real,
        RCLike.conj_to_real, RCLike.conj_to_real] at h0
      have hmul : (2 * dt) *
          ((1 / (2 * dt)) * ⟪buStar x, uStar x⟫ + ⟪convectVec uTil uStar x, uStar x⟫ +
            (1 / 2 : ℝ) * ⟪divVec uTil x • uStar x, uStar x⟫ +
            ν * ⟪-laplacianVec uStar x, uStar x⟫ + ⟪gradScalar pCurr x, uStar x⟫ -
            lam * α * ⟪gradVecTransposeMul dTil wTil x, uStar x⟫) = 0 := by
        simp only [inner_smul_left, RCLike.conj_to_real]
        have hsub0 := sub_eq_zero.mpr h0
        rw [hsub0, mul_zero]
      field_simp at hmul
      linear_combination hmul
    have hint0 : ∫ x in Ω,
        (⟪buStar x, uStar x⟫ +
          2 * dt * (⟪convectVec uTil uStar x, uStar x⟫ +
            (1 / 2 : ℝ) * ⟪divVec uTil x • uStar x, uStar x⟫) +
          2 * dt * ν * ⟪-laplacianVec uStar x, uStar x⟫ +
          2 * dt * ⟪gradScalar pCurr x, uStar x⟫ -
          2 * dt * lam * α * ⟪gradVecTransposeMul dTil wTil x, uStar x⟫) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero hpt
    dsimp only [buStar, dTil, wTil] at hint0
    have hconv_tot : IntegrableOn
        (fun x ↦ 2 * dt * (⟪convectVec uTil uStar x, uStar x⟫ +
          (1 / 2 : ℝ) * ⟪divVec uTil x • uStar x, uStar x⟫)) Ω :=
      (hint_conv_us.add (hint_div_us.const_mul (1 / 2 : ℝ))).const_mul (2 * dt)
    have h12 : IntegrableOn
        (fun x ↦ ⟪bdf2DiffVec uStar uCurr uPrev x, uStar x⟫ +
          2 * dt * (⟪convectVec uTil uStar x, uStar x⟫ +
            (1 / 2 : ℝ) * ⟪divVec uTil x • uStar x, uStar x⟫)) Ω :=
      hint_bu_us.add hconv_tot
    have h123 : IntegrableOn
        (fun x ↦ ⟪bdf2DiffVec uStar uCurr uPrev x, uStar x⟫ +
          2 * dt * (⟪convectVec uTil uStar x, uStar x⟫ +
            (1 / 2 : ℝ) * ⟪divVec uTil x • uStar x, uStar x⟫) +
          2 * dt * ν * ⟪-laplacianVec uStar x, uStar x⟫) Ω :=
      h12.add (hint_lap_us.const_mul (2 * dt * ν))
    have h1234 : IntegrableOn
        (fun x ↦ ⟪bdf2DiffVec uStar uCurr uPrev x, uStar x⟫ +
          2 * dt * (⟪convectVec uTil uStar x, uStar x⟫ +
            (1 / 2 : ℝ) * ⟪divVec uTil x • uStar x, uStar x⟫) +
          2 * dt * ν * ⟪-laplacianVec uStar x, uStar x⟫ +
          2 * dt * ⟪gradScalar pCurr x, uStar x⟫) Ω :=
      h123.add (hint_gp0_us.const_mul (2 * dt))
    rw [integral_sub h1234 (hint_stress_us.const_mul (2 * dt * lam * α)),
      integral_add h123 (hint_gp0_us.const_mul (2 * dt)),
      integral_add h12 (hint_lap_us.const_mul (2 * dt * ν)),
      integral_add hint_bu_us hconv_tot,
      integral_const_mul, integral_add hint_conv_us (hint_div_us.const_mul (1 / 2 : ℝ)),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hint0
    simp only [← l2InnerVec_def] at hint0
    rw [hskew, mul_zero, add_zero, hlap] at hint0
    linarith
  have hsplit := pcsav_velocity_bdf2_split Ω hGG hdt heq_uNext hdiv_uNext hdiv_uCurr hdiv_uPrev
    hbnd_uNext hbnd_uCurr hbnd_uPrev huStar huNext huCurr huPrev hpNext hpCurr
    hint_bu_us hint_us_u hint_bu_u hint_bu_diff hint_bu_gphi hint_phi_div
    hint_us_sq hint_u1_sq hint_us_u1_sq hint_u2_sq hint_u0_sq hint_u01_sq hint_ud2_sq
  have hproj := pcsav_pressure_projection_identity Ω hGG hdt hν heq_uNext hdiv_uNext
    hbnd_uNext hbnd_uStar huStar huNext hpCurr hpNext hgCurr
    hint_u1_sq hint_us_sq hint_gh1 hint_gh0 hint_u1_gh1 hint_us_gh0 hint_us_gp0 hint_us_gg0
    hint_h1_div1 hint_g0_divus hint_g1_sq hint_g0_sq hint_divus_sq hint_curl_us hint_grad_us
  have hadj := l2InnerVec_convectVec_eq Ω uStar dTil wTil
  have hgp_symm : l2InnerVec Ω uStar (gradScalar pCurr) = l2InnerVec Ω (gradScalar pCurr) uStar :=
    l2InnerVec_comm Ω uStar (gradScalar pCurr)
  dsimp only [buStar, dTil, wTil] at hm_int hsplit hadj
  linear_combination hm_int - hsplit + hproj +
    (2 * dt) * hgp_symm - (2 * dt * lam * α) * hadj

/-- Auxiliary variable $s^{n+1}$ energy identity `\eqref{ep6}` in the proof of `Theorem 2.1`. -/
theorem pcsav_sav_energy_identity
    {dt lam T tNext : ℝ} (hdt : dt ≠ 0)
    {uPrev uCurr uStar dPrev dCurr wPrev wCurr wNext : SpaceVec d → SpaceVec d}
    {sPrev sCurr sNext : ℝ}
    (heq_s : (1 / (2 * dt)) * bdf2DiffReal sNext sCurr sPrev =
      -(sNext / T) + (1 / savExp tNext T) *
        (l2InnerVec Ω (convectVec (extrap2Vec uPrev uCurr) (extrap2Vec dPrev dCurr)) wNext -
          l2InnerVec Ω (convectVec uStar (extrap2Vec dPrev dCurr)) (extrap2Vec wPrev wCurr))) :
    (lam / 2) * sNext ^ 2 + (lam / 2) * (extrap2Real sCurr sNext) ^ 2 -
      (lam / 2) * sCurr ^ 2 - (lam / 2) * (extrap2Real sPrev sCurr) ^ 2 +
      (lam / 2) * (sNext - 2 * sCurr + sPrev) ^ 2 =
    -(2 * lam * dt / T) * sNext ^ 2 +
      2 * dt * lam * (sNext / savExp tNext T) *
        l2InnerVec Ω (convectVec (extrap2Vec uPrev uCurr) (extrap2Vec dPrev dCurr)) wNext -
      2 * dt * lam * (sNext / savExp tNext T) *
        l2InnerVec Ω (convectVec uStar (extrap2Vec dPrev dCurr)) (extrap2Vec wPrev wCurr) := by
  have h2dt : 2 * dt ≠ 0 := mul_ne_zero two_ne_zero hdt
  have hmul : (2 * dt * lam * sNext) * ((1 / (2 * dt)) * bdf2DiffReal sNext sCurr sPrev) =
      (2 * dt * lam * sNext) * (-(sNext / T) + (1 / savExp tNext T) *
        (l2InnerVec Ω (convectVec (extrap2Vec uPrev uCurr) (extrap2Vec dPrev dCurr)) wNext -
          l2InnerVec Ω (convectVec uStar (extrap2Vec dPrev dCurr)) (extrap2Vec wPrev wCurr))) :=
    congrArg ((2 * dt * lam * sNext) * ·) heq_s
  have hc : (2 * dt * lam * sNext) * ((1 / (2 * dt)) * bdf2DiffReal sNext sCurr sPrev) =
      lam * ((3 * sNext - 4 * sCurr + sPrev) * sNext) := by
    simp only [bdf2DiffReal]; field_simp
  have hb := scalar_bdf2_mul_self sNext sCurr sPrev
  rw [hc, hb] at hmul
  simp only [extrap2Real]
  have hrhs : (2 * dt * lam * sNext) * (-(sNext / T) + (1 / savExp tNext T) *
      (l2InnerVec Ω (convectVec (extrap2Vec uPrev uCurr) (extrap2Vec dPrev dCurr)) wNext -
        l2InnerVec Ω (convectVec uStar (extrap2Vec dPrev dCurr)) (extrap2Vec wPrev wCurr))) =
      -(2 * lam * dt / T) * sNext ^ 2 +
        2 * dt * lam * (sNext / savExp tNext T) *
          l2InnerVec Ω (convectVec (extrap2Vec uPrev uCurr) (extrap2Vec dPrev dCurr)) wNext -
        2 * dt * lam * (sNext / savExp tNext T) *
          l2InnerVec Ω (convectVec uStar (extrap2Vec dPrev dCurr)) (extrap2Vec wPrev wCurr) := by
    ring
  rw [hrhs] at hmul
  linarith

/-- **Theorem 2.1 (`\label{pcsavthm}`, `\eqref{2stenergy}`)**: Unconditional discrete energy
dissipation law for the PCSAV semi-discrete scheme `Scheme 2.1`
(`\eqref{eq:2stPCSAV2}`–`\eqref{eq:nabu0}`):
$$W^*(\mathbf{u}^{n+1}, \mathbf{d}^{n+1}, q^{n+1}, p^{n+1}, s^{n+1}) -
W^*(\mathbf{u}^n, \mathbf{d}^n, q^n, p^n, s^n) \leq
-2\Delta t \lambda \gamma \|\mathbf{w}^{n+1}\|^2 -
\nu \Delta t \|\nabla \mathbf{u}_*^{n+1}\|^2 -
\nu \Delta t \|\nabla \times \mathbf{u}_*^{n+1}\|^2 -
\frac{2\Delta t}{T}\lambda |s^{n+1}|^2.$$ -/
theorem pcsav_energy_stability
    {D : GaussGreenBundle d} (hGG : IsGaussGreenBoundaryDomain Ω D)
    {dt ν lam γ ε T tNext : ℝ} (hdt : dt ≠ 0) (hν : ν ≠ 0) (hlam : 0 ≤ lam) (hε : ε ≠ 0)
    {uPrev uCurr dPrev dCurr : SpaceVec d → SpaceVec d}
    {pCurr : SpaceVec d → ℝ}
    {qPrev qCurr : SpaceVec d → ℝ}
    {wPrev wCurr : SpaceVec d → SpaceVec d}
    {sPrev sCurr : ℝ}
    {uStar uNext dNext : SpaceVec d → SpaceVec d}
    {pNext qNext : SpaceVec d → ℝ}
    {wNext : SpaceVec d → SpaceVec d}
    {sNext : ℝ}
    {gCurr : SpaceVec d → ℝ}
    (hstep : IsPCSAVStep Ω D dt ν lam γ ε T tNext
      uPrev uCurr dPrev dCurr pCurr qPrev qCurr wPrev wCurr sPrev sCurr
      uStar uNext dNext pNext qNext wNext sNext)
    (hdiv_uCurr : ∀ x ∈ Ω, divVec uCurr x = 0)
    (hdiv_uPrev : ∀ x ∈ Ω, divVec uPrev x = 0)
    (hbnd_uCurr : ∀ x ∈ frontier Ω, ∑ i : Fin d, uCurr x i * D.outwardNormal x i = 0)
    (hbnd_uPrev : ∀ x ∈ frontier Ω, ∑ i : Fin d, uPrev x i * D.outwardNormal x i = 0)
    (hbnd_dn : ∀ x ∈ frontier Ω,
      ∑ i : Fin d, (∑ j : Fin d, gradVec dNext x i j * D.outwardNormal x j) *
        bdf2DiffVec dNext dCurr dPrev x i = 0)
    (huStar : ContDiff ℝ 2 uStar)
    (huNext : ContDiff ℝ 1 uNext) (huCurr : ContDiff ℝ 1 uCurr) (huPrev : ContDiff ℝ 1 uPrev)
    (hdNext : ContDiff ℝ 2 dNext) (hdCurr : ContDiff ℝ 1 dCurr) (hdPrev : ContDiff ℝ 1 dPrev)
    (hpCurr : ContDiff ℝ 1 pCurr) (hpNext : ContDiff ℝ 1 pNext) (hgCurr : ContDiff ℝ 1 gCurr)
    (hint_bd_w : IntegrableOn (fun x ↦ ⟪bdf2DiffVec dNext dCurr dPrev x, wNext x⟫) Ω)
    (hint_conv_w : IntegrableOn
      (fun x ↦ ⟪convectVec (extrap2Vec uPrev uCurr) (extrap2Vec dPrev dCurr) x, wNext x⟫) Ω)
    (hint_w_sq : IntegrableOn (fun x ↦ ‖wNext x‖ ^ 2) Ω)
    (hint_d_lap1 : IntegrableOn
      (fun x ↦ ⟪-laplacianVec dNext x, bdf2DiffVec dNext dCurr dPrev x⟫) Ω)
    (hint_d_lap2 : IntegrableOn
      (fun x ↦ ∑ i, ∑ j, gradVec dNext x i j * gradVec (bdf2DiffVec dNext dCurr dPrev) x i j) Ω)
    (hint_qd : IntegrableOn
      (fun x ↦ qNext x * ⟪extrap2Vec dPrev dCurr x, bdf2DiffVec dNext dCurr dPrev x⟫) Ω)
    (hint_bq_q : IntegrableOn (fun x ↦ bdf2DiffScalarField qNext qCurr qPrev x * qNext x) Ω)
    (hint_gd1 : IntegrableOn (fun x ↦ ∑ i, ∑ j, gradVec dNext x i j ^ 2) Ω)
    (hint_gd2 : IntegrableOn (fun x ↦ ∑ i, ∑ j, gradVec (extrap2Vec dCurr dNext) x i j ^ 2) Ω)
    (hint_gd0 : IntegrableOn (fun x ↦ ∑ i, ∑ j, gradVec dCurr x i j ^ 2) Ω)
    (hint_gd01 : IntegrableOn (fun x ↦ ∑ i, ∑ j, gradVec (extrap2Vec dPrev dCurr) x i j ^ 2) Ω)
    (hint_gdd : IntegrableOn
      (fun x ↦ ∑ i, ∑ j,
        (gradVec dNext x i j - 2 * gradVec dCurr x i j + gradVec dPrev x i j) ^ 2) Ω)
    (hint_q1 : IntegrableOn (fun x ↦ (qNext x) ^ 2) Ω)
    (hint_q2 : IntegrableOn (fun x ↦ (extrap2ScalarField qCurr qNext x) ^ 2) Ω)
    (hint_q0 : IntegrableOn (fun x ↦ (qCurr x) ^ 2) Ω)
    (hint_q01 : IntegrableOn (fun x ↦ (extrap2ScalarField qPrev qCurr x) ^ 2) Ω)
    (hint_qd2 : IntegrableOn (fun x ↦ (qNext x - 2 * qCurr x + qPrev x) ^ 2) Ω)
    (hint_bu_us : IntegrableOn (fun x ↦ ⟪bdf2DiffVec uStar uCurr uPrev x, uStar x⟫) Ω)
    (hint_conv_us : IntegrableOn
      (fun x ↦ ⟪convectVec (extrap2Vec uPrev uCurr) uStar x, uStar x⟫) Ω)
    (hint_div_us : IntegrableOn
      (fun x ↦ ⟪divVec (extrap2Vec uPrev uCurr) x • uStar x, uStar x⟫) Ω)
    (hint_lap_us : IntegrableOn (fun x ↦ ⟪-laplacianVec uStar x, uStar x⟫) Ω)
    (hint_grad_us : IntegrableOn (fun x ↦ ∑ i, ∑ j, gradVec uStar x i j ^ 2) Ω)
    (hint_gp0_us : IntegrableOn (fun x ↦ ⟪gradScalar pCurr x, uStar x⟫) Ω)
    (hint_stress_us : IntegrableOn
      (fun x ↦ ⟪gradVecTransposeMul (extrap2Vec dPrev dCurr) (extrap2Vec wPrev wCurr) x,
        uStar x⟫) Ω)
    (hint_us_u : IntegrableOn (fun x ↦ ⟪uStar x - uNext x, uStar x⟫) Ω)
    (hint_bu_u : IntegrableOn (fun x ↦ ⟪bdf2DiffVec uNext uCurr uPrev x, uNext x⟫) Ω)
    (hint_bu_diff : IntegrableOn
      (fun x ↦ ⟪bdf2DiffVec uNext uCurr uPrev x, uStar x - uNext x⟫) Ω)
    (hint_bu_gphi : IntegrableOn
      (fun x ↦ ⟪bdf2DiffVec uNext uCurr uPrev x,
        gradScalar (fun y ↦ pNext y - pCurr y + ν * divVec uStar y) x⟫) Ω)
    (hint_phi_div : IntegrableOn
      (fun x ↦ (pNext x - pCurr x + ν * divVec uStar x) *
        divVec (bdf2DiffVec uNext uCurr uPrev) x) Ω)
    (hint_us_sq : IntegrableOn (fun x ↦ ‖uStar x‖ ^ 2) Ω)
    (hint_u1_sq : IntegrableOn (fun x ↦ ‖uNext x‖ ^ 2) Ω)
    (hint_us_u1_sq : IntegrableOn (fun x ↦ ‖uStar x - uNext x‖ ^ 2) Ω)
    (hint_u2_sq : IntegrableOn (fun x ↦ ‖extrap2Vec uCurr uNext x‖ ^ 2) Ω)
    (hint_u0_sq : IntegrableOn (fun x ↦ ‖uCurr x‖ ^ 2) Ω)
    (hint_u01_sq : IntegrableOn (fun x ↦ ‖extrap2Vec uPrev uCurr x‖ ^ 2) Ω)
    (hint_ud2_sq : IntegrableOn
      (fun x ↦ ‖uNext x - (2 : ℝ) • uCurr x + uPrev x‖ ^ 2) Ω)
    (hint_gh1 : IntegrableOn (fun x ↦ ‖gradScalar (hField pNext (gStep ν uStar gCurr)) x‖ ^ 2) Ω)
    (hint_gh0 : IntegrableOn (fun x ↦ ‖gradScalar (hField pCurr gCurr) x‖ ^ 2) Ω)
    (hint_u1_gh1 : IntegrableOn
      (fun x ↦ ⟪uNext x, gradScalar (hField pNext (gStep ν uStar gCurr)) x⟫) Ω)
    (hint_us_gh0 : IntegrableOn (fun x ↦ ⟪uStar x, gradScalar (hField pCurr gCurr) x⟫) Ω)
    (hint_us_gp0 : IntegrableOn (fun x ↦ ⟪uStar x, gradScalar pCurr x⟫) Ω)
    (hint_us_gg0 : IntegrableOn (fun x ↦ ⟪uStar x, gradScalar gCurr x⟫) Ω)
    (hint_h1_div1 : IntegrableOn
      (fun x ↦ hField pNext (gStep ν uStar gCurr) x * divVec uNext x) Ω)
    (hint_g0_divus : IntegrableOn (fun x ↦ gCurr x * divVec uStar x) Ω)
    (hint_g1_sq : IntegrableOn (fun x ↦ (gStep ν uStar gCurr x) ^ 2) Ω)
    (hint_g0_sq : IntegrableOn (fun x ↦ (gCurr x) ^ 2) Ω)
    (hint_divus_sq : IntegrableOn (fun x ↦ (divVec uStar x) ^ 2) Ω)
    (hint_curl_us : IntegrableOn
      (fun x ↦ (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        (gradVec uStar x j i - gradVec uStar x i j) ^ 2) Ω) :
    pcsavDiscreteEnergy Ω dt ν lam ε uCurr uNext dCurr dNext qCurr qNext sCurr sNext
        (gStep ν uStar gCurr) (hField pNext (gStep ν uStar gCurr)) -
      pcsavDiscreteEnergy Ω dt ν lam ε uPrev uCurr dPrev dCurr qPrev qCurr sPrev sCurr
        gCurr (hField pCurr gCurr) ≤
    -2 * dt * lam * γ * l2NormSqVec Ω wNext -
      ν * dt * l2NormSqMat Ω (gradVec uStar) -
      ν * dt * curlNormSq Ω uStar -
      (2 * dt / T) * lam * sNext ^ 2 := by
  obtain ⟨heq_d, heq_w, heq_q, ⟨heq_uStar, hbnd_uStar⟩, heq_uNext,
    ⟨hdiv_uNext, hbnd_uNext⟩, heq_s⟩ := hstep
  have hep2 := pcsav_director_energy_identity Ω hGG (lam := lam) hdt hε heq_d heq_w heq_q
    hdNext hdCurr hdPrev hbnd_dn
    hint_bd_w hint_conv_w hint_w_sq hint_d_lap1 hint_d_lap2 hint_qd hint_bq_q
    hint_gd1 hint_gd2 hint_gd0 hint_gd01 hint_gdd
    hint_q1 hint_q2 hint_q0 hint_q01 hint_qd2
  have hep5 := pcsav_velocity_energy_identity Ω hGG hdt hν heq_uStar hbnd_uStar
    heq_uNext hdiv_uNext hdiv_uCurr hdiv_uPrev hbnd_uNext hbnd_uCurr hbnd_uPrev
    huStar huNext huCurr huPrev hpCurr hpNext hgCurr
    hint_bu_us hint_conv_us hint_div_us hint_lap_us hint_grad_us hint_gp0_us hint_stress_us
    hint_us_u hint_bu_u hint_bu_diff hint_bu_gphi hint_phi_div
    hint_us_sq hint_u1_sq hint_us_u1_sq hint_u2_sq hint_u0_sq hint_u01_sq hint_ud2_sq
    hint_gh1 hint_gh0 hint_u1_gh1 hint_us_gh0 hint_us_gp0 hint_us_gg0
    hint_h1_div1 hint_g0_divus hint_g1_sq hint_g0_sq hint_divus_sq hint_curl_us
  have hep6 := pcsav_sav_energy_identity Ω (lam := lam) hdt heq_s
  have hnonneg1 : 0 ≤ (lam / 2) *
      l2NormSqMat Ω (fun x i j ↦ gradVec dNext x i j - 2 * gradVec dCurr x i j +
        gradVec dPrev x i j) :=
    mul_nonneg (by positivity) (l2NormSqMat_nonneg Ω _)
  have hnonneg2 : 0 ≤ (lam * ε ^ 2 / 4) *
      l2NormSqScalar Ω (fun x ↦ qNext x - 2 * qCurr x + qPrev x) :=
    mul_nonneg (by positivity) (l2NormSqScalar_nonneg Ω _)
  have hnonneg3 : 0 ≤ (3 / 2 : ℝ) * l2NormSqVec Ω (fun x ↦ uStar x - uNext x) :=
    mul_nonneg (by positivity) (l2NormSqVec_nonneg Ω _)
  have hnonneg4 : 0 ≤ (1 / 2 : ℝ) *
      l2NormSqVec Ω (fun x ↦ uNext x - (2 : ℝ) • uCurr x + uPrev x) :=
    mul_nonneg (by positivity) (l2NormSqVec_nonneg Ω _)
  have hnonneg5 : 0 ≤ (lam / 2) * (sNext - 2 * sCurr + sPrev) ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  have hcomb :
      (pcsavDiscreteEnergy Ω dt ν lam ε uCurr uNext dCurr dNext qCurr qNext sCurr sNext
          (gStep ν uStar gCurr) (hField pNext (gStep ν uStar gCurr)) -
        pcsavDiscreteEnergy Ω dt ν lam ε uPrev uCurr dPrev dCurr qPrev qCurr sPrev sCurr
          gCurr (hField pCurr gCurr)) +
      2 * dt * lam * γ * l2NormSqVec Ω wNext +
      ν * dt * l2NormSqMat Ω (gradVec uStar) +
      ν * dt * curlNormSq Ω uStar +
      (2 * dt / T) * lam * sNext ^ 2 +
      (lam / 2) *
        l2NormSqMat Ω (fun x i j ↦ gradVec dNext x i j - 2 * gradVec dCurr x i j +
          gradVec dPrev x i j) +
      (lam * ε ^ 2 / 4) * l2NormSqScalar Ω (fun x ↦ qNext x - 2 * qCurr x + qPrev x) +
      (3 / 2 : ℝ) * l2NormSqVec Ω (fun x ↦ uStar x - uNext x) +
      (1 / 2 : ℝ) * l2NormSqVec Ω (fun x ↦ uNext x - (2 : ℝ) • uCurr x + uPrev x) +
      (lam / 2) * (sNext - 2 * sCurr + sPrev) ^ 2 = 0 := by
    simp only [pcsavDiscreteEnergy]
    linear_combination hep2 + hep5 + hep6
  linarith

end PCSAVSchemeSection

end Papers.arxiv_2503_19424
