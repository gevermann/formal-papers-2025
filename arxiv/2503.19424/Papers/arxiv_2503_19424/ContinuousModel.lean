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

public import Papers.arxiv_2503_19424.Operators
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Continuous Ericksen–Leslie Formulations, Energy Dissipation Laws, and First-Step Scheme

Continuous PDE formulations from Sections 1–3 of `arXiv:2503.19424` (simplified Ericksen–Leslie
`\eqref{eq:SEL-1}`–`\eqref{eq:SEL-4}`, Ginzburg–Landau penalized Ericksen–Leslie
`\eqref{eq:PEL-1}`–`\eqref{eq:PEL-3}`, auxiliary variable form `\eqref{eq:EL-1}`–`\eqref{eq:EL-4}`,
SAV reformulation `\eqref{eq:sav-1}`–`\eqref{eq:sav-5}`, and ECT-SAV reformulation
`\eqref{eq:ECTPCSAV-NS1}`–`\eqref{eq:ECTPCSAV-drdt}`), their equivalences and continuous energy
dissipation laws, and the backward-Euler first-step initialization scheme `\eqref{initial01}`–
`\eqref{initial04}` with discrete energy dissipation `\eqref{1stenergy}` (Remark 2.1).

## Main declarations

- `Papers.arxiv_2503_19424.glPotential`, `Papers.arxiv_2503_19424.glPenaltyForce`,
  `Papers.arxiv_2503_19424.glPenaltyForceEuler`, `Papers.arxiv_2503_19424.savExp`:
  Ginzburg–Landau potential $F_\varepsilon$, penalty force $f_\varepsilon$, first-step linearized
  force $f_\varepsilon^0$, and exponential weight $\exp(-t/T)$.
- `Papers.arxiv_2503_19424.simplifiedEnergy`, `Papers.arxiv_2503_19424.penalizedEnergy`,
  `Papers.arxiv_2503_19424.penalizedEnergyQ`, `Papers.arxiv_2503_19424.savModifiedEnergy`:
  continuous energies $W_s$, $W$, and $\tilde{W}$.
- `Papers.arxiv_2503_19424.IsSimplifiedEricksenLeslie`,
  `Papers.arxiv_2503_19424.IsPenalizedEricksenLeslie`,
  `Papers.arxiv_2503_19424.IsAuxiliaryEricksenLeslie`,
  `Papers.arxiv_2503_19424.IsSAVEricksenLeslie`,
  `Papers.arxiv_2503_19424.IsECTSAVEricksenLeslie`:
  continuous PDE formulations and equivalence theorems.
- `Papers.arxiv_2503_19424.penalizedEricksenLeslie_spatial_dissipation`,
  `Papers.arxiv_2503_19424.savEricksenLeslie_spatial_dissipation`:
  continuous spatial energy dissipation identities `\eqref{edl4mEL}` and Section 2.
- `Papers.arxiv_2503_19424.IsFirstStepScheme`,
  `Papers.arxiv_2503_19424.firstStep_penalty_identity`,
  `Papers.arxiv_2503_19424.firstStep_energy_dissipation`:
  first-step backward-Euler initialization `\eqref{initial01}`–`\eqref{initial04}` and energy
  dissipation inequality `\eqref{1stenergy}` (Remark 2.1).

## Source correspondence

- `review1_SAVFEM4NLCF.tex` (`arXiv:2503.19424`), Sections 1–3:
  - Simplified model `\eqref{eq:SEL-1}`–`\eqref{eq:SEL-4}`: `IsSimplifiedEricksenLeslie`.
  - Modified model `\eqref{eq:PEL-1}`–`\eqref{eq:PEL-3}` & energy law `\eqref{edl4mEL}`:
    `IsPenalizedEricksenLeslie`, `penalizedEnergy`, `penalizedEricksenLeslie_spatial_dissipation`.
  - Auxiliary & SAV systems `\eqref{eq:EL-1}`–`\eqref{eq:EL-4}`,
    `\eqref{eq:sav-1}`–`\eqref{eq:sav-5}`:
    `IsAuxiliaryEricksenLeslie`, `IsSAVEricksenLeslie`, `penalized_iff_auxiliary`,
    `auxiliary_iff_sav`, `savEricksenLeslie_spatial_dissipation`.
  - ECT-SAV system `\eqref{eq:ECTPCSAV-NS1}`–`\eqref{eq:ECTPCSAV-drdt}`:
    `IsECTSAVEricksenLeslie`, `sav_iff_ect_sav`.
  - Remark 2.1 first-step scheme `\eqref{initial01}`–`\eqref{initial04}` and `\eqref{1stenergy}`:
    `IsFirstStepScheme`, `firstStep_penalty_identity`, `firstStep_energy_dissipation`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2503_19424

open MeasureTheory Set Filter
open scoped ContDiff RealInnerProductSpace Topology

section PotentialsAndEnergies

variable {d : ℕ}

/-- Ginzburg–Landau penalty potential
$F_\varepsilon(d) = \frac{1}{4\varepsilon^2}(\|d\|^2 - 1)^2$. -/
def glPotential (ε : ℝ) (v : SpaceVec d) : ℝ :=
  (1 / (4 * ε ^ 2)) * (‖v‖ ^ 2 - 1) ^ 2

lemma glPotential_def (ε : ℝ) (v : SpaceVec d) :
    glPotential ε v = (1 / (4 * ε ^ 2)) * (‖v‖ ^ 2 - 1) ^ 2 := rfl

lemma glPotential_nonneg (ε : ℝ) (v : SpaceVec d) : 0 ≤ glPotential ε v := by
  rw [glPotential_def]
  positivity

/-- Ginzburg–Landau penalty force $f_\varepsilon(d) = \frac{1}{\varepsilon^2}(\|d\|^2 - 1) d$. -/
def glPenaltyForce (ε : ℝ) (v : SpaceVec d) : SpaceVec d :=
  ((1 / ε ^ 2) * (‖v‖ ^ 2 - 1)) • v

lemma glPenaltyForce_def (ε : ℝ) (v : SpaceVec d) :
    glPenaltyForce ε v = ((1 / ε ^ 2) * (‖v‖ ^ 2 - 1)) • v := rfl

/-- First-step semi-implicit Ginzburg–Landau force
$f_\varepsilon^0(d^1, d^0) = \frac{1}{\varepsilon^2}\|d^1\|^2 d^1 - \frac{1}{\varepsilon^2} d^0$
(`Remark 2.1`). -/
def glPenaltyForceEuler (ε : ℝ) (v₁ v₀ : SpaceVec d) : SpaceVec d :=
  ((1 / ε ^ 2) * ‖v₁‖ ^ 2) • v₁ - (1 / ε ^ 2) • v₀

lemma glPenaltyForceEuler_def (ε : ℝ) (v₁ v₀ : SpaceVec d) :
    glPenaltyForceEuler ε v₁ v₀ =
      ((1 / ε ^ 2) * ‖v₁‖ ^ 2) • v₁ - (1 / ε ^ 2) • v₀ := rfl

/-- Exponential SAV weight $\exp(-t / T)$. -/
def savExp (t T : ℝ) : ℝ := Real.exp (-t / T)

lemma savExp_def (t T : ℝ) : savExp t T = Real.exp (-t / T) := rfl

theorem savExp_pos (t T : ℝ) : 0 < savExp t T := Real.exp_pos _

theorem savExp_ne_zero (t T : ℝ) : savExp t T ≠ 0 := (savExp_pos t T).ne'

theorem hasDerivAt_savExp (t T : ℝ) :
    HasDerivAt (fun τ ↦ savExp τ T) (-(1 / T) * savExp t T) t := by
  have h1 : HasDerivAt (fun τ ↦ -τ / T) (-1 / T) t := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id t).neg.div_const T)
  exact h1.exp.congr_deriv (by simp [savExp_def]; ring)

theorem deriv_savExp (t T : ℝ) :
    deriv (fun τ ↦ savExp τ T) t = -(savExp t T / T) := by
  rw [(hasDerivAt_savExp t T).deriv]
  ring

variable (Ω : Set (SpaceVec d))

/-- Kinetic energy $W_{\mathrm{kin}}(u) = \frac{1}{2}\|u\|_{L^2(\Omega)}^2$. -/
def kineticEnergy (u : SpaceVec d → SpaceVec d) : ℝ :=
  (1 / 2 : ℝ) * l2NormSqVec Ω u

/-- Elastic energy $W_{\mathrm{ela}}(d) = \frac{\lambda}{2}\|\nabla d\|_{L^2(\Omega)}^2$. -/
def elasticEnergy (lam : ℝ) (dField : SpaceVec d → SpaceVec d) : ℝ :=
  (lam / 2 : ℝ) * l2NormSqMat Ω (gradVec dField)

/-- Penalty energy $W_{\mathrm{pen}}(d) = \lambda \int_\Omega F_\varepsilon(d(x))\,dx$. -/
def penaltyEnergy (lam ε : ℝ) (dField : SpaceVec d → SpaceVec d) : ℝ :=
  lam * ∫ x in Ω, glPotential ε (dField x)

/-- Total energy of the simplified Ericksen–Leslie system
$W_s(u, d) = \frac{1}{2}\|u\|_{L^2(\Omega)}^2 + \frac{\lambda}{2}\|\nabla d\|_{L^2(\Omega)}^2$. -/
def simplifiedEnergy (lam : ℝ) (u dField : SpaceVec d → SpaceVec d) : ℝ :=
  kineticEnergy Ω u + elasticEnergy Ω lam dField

/-- Total energy of the penalized Ericksen–Leslie system (`\eqref{edl4mEL}`)
$W(u, d) = \frac{1}{2}\|u\|_{L^2(\Omega)}^2 + \frac{\lambda}{2}\|\nabla d\|_{L^2(\Omega)}^2 +
\lambda \int_\Omega F_\varepsilon(d(x))\,dx$. -/
def penalizedEnergy (lam ε : ℝ) (u dField : SpaceVec d → SpaceVec d) : ℝ :=
  kineticEnergy Ω u + elasticEnergy Ω lam dField + penaltyEnergy Ω lam ε dField

/-- Auxiliary-variable energy form (`\eqref{energy_q}`)
$W_q(u, d, q) = \frac{1}{2}\|u\|_{L^2(\Omega)}^2 + \frac{\lambda}{2}\|\nabla d\|_{L^2(\Omega)}^2 +
\frac{\lambda\varepsilon^2}{4}\|q\|_{L^2(\Omega)}^2$. -/
def penalizedEnergyQ (lam ε : ℝ) (u dField : SpaceVec d → SpaceVec d) (q : SpaceVec d → ℝ) : ℝ :=
  kineticEnergy Ω u + elasticEnergy Ω lam dField + (lam * ε ^ 2 / 4) * l2NormSqScalar Ω q

/-- When $q(x) = \frac{1}{\varepsilon^2}(\|d(x)\|^2 - 1)$ and $\varepsilon \neq 0$,
`penalizedEnergyQ` equals `penalizedEnergy`. -/
theorem penalizedEnergyQ_eq_penalizedEnergy {lam ε : ℝ} (hε : ε ≠ 0)
    (u dField : SpaceVec d → SpaceVec d) :
    penalizedEnergyQ Ω lam ε u dField (fun x ↦ (1 / ε ^ 2) * (‖dField x‖ ^ 2 - 1)) =
      penalizedEnergy Ω lam ε u dField := by
  simp only [penalizedEnergyQ, penalizedEnergy, penaltyEnergy, glPotential_def, l2NormSqScalar_def]
  have hpt : ∀ x, ((1 / ε ^ 2) * (‖dField x‖ ^ 2 - 1)) ^ 2 =
      (1 / ε ^ 2) * (4 * ((1 / (4 * ε ^ 2)) * (‖dField x‖ ^ 2 - 1) ^ 2)) := by
    intro x
    field_simp
  simp_rw [hpt, integral_const_mul]
  field_simp

/-- SAV modified continuous energy
$\tilde{W}(u, d, q, s) = \frac{1}{2}\|u\|_{L^2(\Omega)}^2 +
\frac{\lambda}{2}\|\nabla d\|_{L^2(\Omega)}^2 +
\frac{\lambda\varepsilon^2}{4}\|q\|_{L^2(\Omega)}^2 + \frac{\lambda}{2} s^2$. -/
def savModifiedEnergy (lam ε : ℝ) (u dField : SpaceVec d → SpaceVec d)
    (q : SpaceVec d → ℝ) (s : ℝ) : ℝ :=
  penalizedEnergyQ Ω lam ε u dField q + (lam / 2) * s ^ 2

end PotentialsAndEnergies

section ContinuousSystems

variable {d : ℕ} (Ω : Set (SpaceVec d))

/-- Pointwise time derivative $\partial_t f(t, x)$ of a scalar field. -/
def dtScalar (f : ℝ → SpaceVec d → ℝ) (t : ℝ) (x : SpaceVec d) : ℝ :=
  deriv (fun τ ↦ f τ x) t

lemma dtScalar_def (f : ℝ → SpaceVec d → ℝ) (t : ℝ) (x : SpaceVec d) :
    dtScalar f t x = deriv (fun τ ↦ f τ x) t := rfl

/-- Pointwise time derivative $\partial_t u(t, x)$ of a vector field. -/
def dtVec (u : ℝ → SpaceVec d → SpaceVec d) (t : ℝ) (x : SpaceVec d) : SpaceVec d :=
  WithLp.toLp 2 fun i : Fin d ↦ deriv (fun τ ↦ u τ x i) t

lemma dtVec_def (u : ℝ → SpaceVec d → SpaceVec d) (t : ℝ) (x : SpaceVec d) :
    dtVec u t x = WithLp.toLp 2 fun i : Fin d ↦ deriv (fun τ ↦ u τ x i) t := rfl

/-- Simplified Ericksen–Leslie system (`\eqref{eq:SEL-1}`–`\eqref{eq:SEL-4}`). -/
def IsSimplifiedEricksenLeslie (ν lam γ : ℝ)
    (u dField : ℝ → SpaceVec d → SpaceVec d) (p : ℝ → SpaceVec d → ℝ) (t : ℝ) : Prop :=
  ∀ x ∈ Ω,
    dtVec dField t x + convectVec (u t) (dField t) x -
        γ • laplacianVec (dField t) x -
        (γ * gradVecFrobNormSq (dField t) x) • dField t x = 0 ∧
    dtVec u t x + convectVec (u t) (u t) x - ν • laplacianVec (u t) x +
        gradScalar (p t) x + lam • divMat (ericksenStress (dField t)) x = 0 ∧
    divVec (u t) x = 0 ∧
    ‖dField t x‖ = 1

/-- Ginzburg–Landau penalized Ericksen–Leslie system (`\eqref{eq:PEL-1}`–`\eqref{eq:PEL-3}`). -/
def IsPenalizedEricksenLeslie (ν lam γ ε : ℝ)
    (u dField : ℝ → SpaceVec d → SpaceVec d) (p : ℝ → SpaceVec d → ℝ) (t : ℝ) : Prop :=
  ∀ x ∈ Ω,
    dtVec dField t x + convectVec (u t) (dField t) x +
        γ • (-laplacianVec (dField t) x + glPenaltyForce ε (dField t x)) = 0 ∧
    dtVec u t x + convectVec (u t) (u t) x - ν • laplacianVec (u t) x +
        gradScalar (p t) x + lam • divMat (ericksenStress (dField t)) x = 0 ∧
    divVec (u t) x = 0

/-- Auxiliary variable form `\eqref{eq:EL-1}`–`\eqref{eq:EL-4}` with
$w = -\Delta d + f_\varepsilon(d)$ and modified pressure
$p_{\mathrm{aux}} = p + \lambda(\frac{1}{2}|\nabla d|^2 + F_\varepsilon(d))$. -/
def IsAuxiliaryEricksenLeslie (ν lam γ ε : ℝ)
    (u dField w : ℝ → SpaceVec d → SpaceVec d) (pAux : ℝ → SpaceVec d → ℝ) (t : ℝ) : Prop :=
  ∀ x ∈ Ω,
    dtVec dField t x + convectVec (u t) (dField t) x + γ • w t x = 0 ∧
    w t x = -laplacianVec (dField t) x + glPenaltyForce ε (dField t x) ∧
    dtVec u t x + convectVec (u t) (u t) x - ν • laplacianVec (u t) x +
        gradScalar (pAux t) x - lam • gradVecTransposeMul (dField t) (w t) x = 0 ∧
    divVec (u t) x = 0

/-- Equivalence between `IsPenalizedEricksenLeslie` (`\eqref{eq:PEL-1}`–`\eqref{eq:PEL-3}`) and
`IsAuxiliaryEricksenLeslie` (`\eqref{eq:EL-1}`–`\eqref{eq:EL-4}`) via the elastic tensor
decomposition `\eqref{elastic_tensor}`. -/
theorem penalized_iff_auxiliary {ν lam γ ε : ℝ}
    {u dField : ℝ → SpaceVec d → SpaceVec d} {p : ℝ → SpaceVec d → ℝ} {t : ℝ}
    (hd : ContDiff ℝ 2 (dField t)) (hp : Differentiable ℝ (p t)) :
    IsPenalizedEricksenLeslie Ω ν lam γ ε u dField p t ↔
      IsAuxiliaryEricksenLeslie Ω ν lam γ ε u dField
        (fun τ x ↦ -laplacianVec (dField τ) x + glPenaltyForce ε (dField τ x))
        (fun τ x ↦ p τ x + lam * ((1 / 2 : ℝ) * gradVecFrobNormSq (dField τ) x +
          glPotential ε (dField τ x))) t := by
  have hdi : ∀ i : Fin d, ContDiff ℝ 2 (fun y ↦ dField t y i) :=
    fun i ↦ (EuclideanSpace.proj i : SpaceVec d →L[ℝ] ℝ).contDiff.comp hd
  have hgrad_cd : ∀ i j : Fin d, ContDiff ℝ 1 (fun y ↦ gradVec (dField t) y i j) :=
    fun i j ↦ ((hdi i).fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiff_const (c := basisVec d j))
  have hfrob_diff : Differentiable ℝ (fun y ↦ (1 / 2 : ℝ) * gradVecFrobNormSq (dField t) y) :=
    (ContDiff.const_smul (1 / 2 : ℝ) (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
      (hgrad_cd i j).pow 2)).differentiable one_ne_zero
  have hpot_diff : Differentiable ℝ (fun y ↦ glPotential ε (dField t y)) := by
    have hnorm : ContDiff ℝ 1 (fun y ↦ ‖dField t y‖ ^ 2) := by
      have heq : (fun y ↦ ‖dField t y‖ ^ 2) = fun y ↦ ∑ i : Fin d, (dField t y i) ^ 2 := by
        ext y; simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]
      rw [heq]
      exact ContDiff.sum fun i _ ↦ ((hdi i).of_le one_le_two).pow 2
    exact (ContDiff.const_smul (1 / (4 * ε ^ 2))
      ((hnorm.sub contDiff_const).pow 2)).differentiable one_ne_zero
  have hgrad_pAux : ∀ x,
      gradScalar (fun y ↦ p t y + lam * ((1 / 2 : ℝ) * gradVecFrobNormSq (dField t) y +
        glPotential ε (dField t y))) x =
      gradScalar (p t) x +
        lam • (gradScalar (fun y ↦ (1 / 2 : ℝ) * gradVecFrobNormSq (dField t) y) x +
          gradScalar (fun y ↦ glPotential ε (dField t y)) x) := by
    intro x
    ext j
    simp only [gradScalar_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hsum_diff : DifferentiableAt ℝ
        (fun y ↦ (1 / 2 : ℝ) * gradVecFrobNormSq (dField t) y + glPotential ε (dField t y)) x :=
      (hfrob_diff x).add (hpot_diff x)
    have hcmul : fderiv ℝ
        (fun y ↦ lam * ((1 / 2 : ℝ) * gradVecFrobNormSq (dField t) y +
          glPotential ε (dField t y))) x =
        lam • fderiv ℝ
          (fun y ↦ (1 / 2 : ℝ) * gradVecFrobNormSq (dField t) y +
            glPotential ε (dField t y)) x :=
      (hsum_diff.hasFDerivAt.const_mul lam).fderiv
    rw [fderiv_fun_add (hp x) (hsum_diff.const_mul lam), hcmul,
      fderiv_fun_add (hfrob_diff x) (hpot_diff x)]
    simp only [add_apply, smul_apply, smul_eq_mul]
  have hstress : ∀ x,
      gradScalar (p t) x + lam • divMat (ericksenStress (dField t)) x =
      gradScalar (fun y ↦ p t y + lam * ((1 / 2 : ℝ) * gradVecFrobNormSq (dField t) y +
        glPotential ε (dField t y))) x -
        lam • gradVecTransposeMul (dField t)
          (fun y ↦ -laplacianVec (dField t) y + glPenaltyForce ε (dField t y)) x := by
    intro x
    rw [hgrad_pAux x, divMat_ericksenStress hd x]
    simp only [glPotential_def, glPenaltyForce_def]
    rw [gradScalar_ginzburgLandauPotential ε (hd.of_le one_le_two) x]
    ext j
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
      gradVecTransposeMul_apply, Finset.mul_sum]
    simp only [Finset.mul_sum, mul_sub, mul_add, Finset.sum_add_distrib]
    ring
  constructor
  · intro h x hx
    obtain ⟨h1, h2, h3⟩ := h x hx
    refine ⟨h1, rfl, ?_, h3⟩
    dsimp only
    rw [sub_eq_add_neg,
      add_assoc (dtVec u t x + convectVec (u t) (u t) x - ν • laplacianVec (u t) x),
      ← sub_eq_add_neg, ← hstress x, ← add_assoc]
    exact h2
  · intro h x hx
    obtain ⟨h1, _, h2, h3⟩ := h x hx
    refine ⟨h1, ?_, h3⟩
    dsimp only at h2
    rw [sub_eq_add_neg,
      add_assoc (dtVec u t x + convectVec (u t) (u t) x - ν • laplacianVec (u t) x),
      ← sub_eq_add_neg, ← hstress x, ← add_assoc] at h2
    exact h2

/-- SAV reformulation `\eqref{eq:sav-1}`–`\eqref{eq:sav-5}` of the Ericksen–Leslie system. -/
def IsSAVEricksenLeslie (ν lam γ ε T : ℝ)
    (u dField w : ℝ → SpaceVec d → SpaceVec d)
    (p q : ℝ → SpaceVec d → ℝ) (s : ℝ → ℝ) (t : ℝ) : Prop :=
  (∀ x ∈ Ω,
    dtVec dField t x + (s t / savExp t T) • convectVec (u t) (dField t) x + γ • w t x = 0 ∧
    w t x = -laplacianVec (dField t) x + q t x • dField t x ∧
    dtScalar q t x = (2 / ε ^ 2) * ⟪dField t x, dtVec dField t x⟫ ∧
    dtVec u t x + convectVec (u t) (u t) x + (1 / 2 : ℝ) • (divVec (u t) x • u t x) -
        ν • laplacianVec (u t) x + gradScalar (p t) x =
      (lam * (s t / savExp t T)) • gradVecTransposeMul (dField t) (w t) x ∧
    divVec (u t) x = 0) ∧
  deriv s t = -(s t / T) +
    (1 / savExp t T) *
      (l2InnerVec Ω (convectVec (u t) (dField t)) (w t) -
        l2InnerVec Ω (gradVecTransposeMul (dField t) (w t)) (u t))

/-- Equivalence between `IsAuxiliaryEricksenLeslie` (`\eqref{eq:EL-1}`–`\eqref{eq:EL-4}`) and
`IsSAVEricksenLeslie` (`\eqref{eq:sav-1}`–`\eqref{eq:sav-5}`) along the exact SAV trajectory
$q(\tau, x) = \frac{1}{\varepsilon^2}(\|d(\tau, x)\|^2 - 1)$ and $s(\tau) = \exp(-\tau/T)$. -/
theorem auxiliary_iff_sav {ν lam γ ε T : ℝ}
    {u dField w : ℝ → SpaceVec d → SpaceVec d} {p : ℝ → SpaceVec d → ℝ} {t : ℝ}
    (hd_t : ∀ x ∈ Ω, ∀ i : Fin d, DifferentiableAt ℝ (fun τ ↦ dField τ x i) t) :
    IsAuxiliaryEricksenLeslie Ω ν lam γ ε u dField w p t ↔
      IsSAVEricksenLeslie Ω ν lam γ ε T u dField w p
        (fun τ x ↦ (1 / ε ^ 2) * (‖dField τ x‖ ^ 2 - 1)) (fun τ ↦ savExp τ T) t := by
  have hratio : savExp t T / savExp t T = 1 := div_self (savExp_ne_zero t T)
  have hdt_q : ∀ x ∈ Ω,
      dtScalar (fun τ y ↦ (1 / ε ^ 2) * (‖dField τ y‖ ^ 2 - 1)) t x =
        (2 / ε ^ 2) * ⟪dField t x, dtVec dField t x⟫ := by
    intro x hx
    simp only [dtScalar, dtVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have hnorm : ∀ τ, ‖dField τ x‖ ^ 2 - 1 = (∑ i : Fin d, (dField τ x i) ^ 2) - 1 := fun τ ↦ by
      simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]
    simp_rw [hnorm]
    have hsum : HasDerivAt (fun τ ↦ ∑ i : Fin d, (dField τ x i) ^ 2)
        (∑ i : Fin d, 2 * dField t x i * deriv (fun τ ↦ dField τ x i) t) t := by
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin d)),
          HasDerivAt (fun τ ↦ (dField τ x i) ^ 2)
            (2 * dField t x i * deriv (fun τ ↦ dField τ x i) t) t := by
        intro i _
        have hp := (hd_t x hx i).hasDerivAt.mul (hd_t x hx i).hasDerivAt
        have heq_sq : (fun τ ↦ (dField τ x i) ^ 2) = fun τ ↦ dField τ x i * dField τ x i := by
          ext τ; ring
        rw [heq_sq]
        exact hp.congr_deriv (by ring)
      exact HasDerivAt.fun_sum hterm
    have htot := ((hsum.sub_const 1).const_mul (1 / ε ^ 2))
    rw [htot.deriv]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hs_eq : deriv (fun τ ↦ savExp τ T) t = -(savExp t T / T) +
      (1 / savExp t T) *
        (l2InnerVec Ω (convectVec (u t) (dField t)) (w t) -
          l2InnerVec Ω (gradVecTransposeMul (dField t) (w t)) (u t)) := by
    rw [deriv_savExp t T, l2InnerVec_convectVec_eq Ω (u t) (dField t) (w t), sub_self, mul_zero,
      add_zero]
  constructor
  · intro h
    refine ⟨fun x hx ↦ ?_, hs_eq⟩
    obtain ⟨h1, h2, h3, h4⟩ := h x hx
    refine ⟨?_, ?_, hdt_q x hx, ?_, h4⟩
    · simpa [hratio] using h1
    · simpa [glPenaltyForce_def] using h2
    · dsimp only
      rw [hratio, mul_one, h4, zero_smul, smul_zero, add_zero]
      exact sub_eq_zero.mp h3
  · intro ⟨h, _⟩ x hx
    obtain ⟨h1, h2, _, h3, h4⟩ := h x hx
    refine ⟨?_, ?_, ?_, h4⟩
    · simpa [hratio] using h1
    · simpa [glPenaltyForce_def] using h2
    · dsimp only at h3
      rw [hratio, mul_one, h4, zero_smul, smul_zero, add_zero] at h3
      exact sub_eq_zero.mpr h3

/-- ECT-SAV reformulation `\eqref{eq:ECTPCSAV-NS1}`–`\eqref{eq:ECTPCSAV-drdt}` with explicit
convection scaling in the momentum equation. -/
def IsECTSAVEricksenLeslie (ν lam γ ε T : ℝ)
    (u dField w : ℝ → SpaceVec d → SpaceVec d)
    (p q : ℝ → SpaceVec d → ℝ) (s : ℝ → ℝ) (t : ℝ) : Prop :=
  (∀ x ∈ Ω,
    dtVec dField t x + (s t / savExp t T) • convectVec (u t) (dField t) x + γ • w t x = 0 ∧
    w t x = -laplacianVec (dField t) x + q t x • dField t x ∧
    dtScalar q t x = (2 / ε ^ 2) * ⟪dField t x, dtVec dField t x⟫ ∧
    dtVec u t x + (s t / savExp t T) • convectVec (u t) (u t) x -
        ν • laplacianVec (u t) x + gradScalar (p t) x =
      (lam * (s t / savExp t T)) • gradVecTransposeMul (dField t) (w t) x ∧
    divVec (u t) x = 0) ∧
  deriv s t = -(s t / T) +
    (1 / savExp t T) *
      (l2InnerVec Ω (convectVec (u t) (dField t)) (w t) -
        l2InnerVec Ω (gradVecTransposeMul (dField t) (w t)) (u t)) +
    (1 / (lam * savExp t T)) * l2InnerVec Ω (convectVec (u t) (u t)) (u t)

/-- Equivalence between `IsSAVEricksenLeslie` and `IsECTSAVEricksenLeslie` along the
exact SAV branch $s(t) = \exp(-t/T)$ on any Gauss–Green domain with homogeneous velocity boundary
data `u t|_{\partial\Omega} = 0`. -/
theorem sav_iff_ect_sav {D : GaussGreenBundle d} (hGG : IsGaussGreenBoundaryDomain Ω D)
    {ν lam γ ε T : ℝ}
    {u dField w : ℝ → SpaceVec d → SpaceVec d}
    {p q : ℝ → SpaceVec d → ℝ} {t : ℝ}
    (hu : ContDiff ℝ 1 (u t))
    (hint1 : IntegrableOn (fun x ↦ ⟪convectVec (u t) (u t) x, u t x⟫) Ω)
    (hint2 : IntegrableOn (fun x ↦ ⟪divVec (u t) x • u t x, u t x⟫) Ω)
    (hbnd : ∀ x ∈ frontier Ω, u t x = 0) :
    IsSAVEricksenLeslie Ω ν lam γ ε T u dField w p q (fun τ ↦ savExp τ T) t ↔
      IsECTSAVEricksenLeslie Ω ν lam γ ε T u dField w p q (fun τ ↦ savExp τ T) t := by
  have hratio : savExp t T / savExp t T = 1 := div_self (savExp_ne_zero t T)
  have hskew := l2InnerVec_convectVec_skew hGG hu hu hint1 hint2 hbnd
  have hconv0 : (∀ x ∈ Ω, divVec (u t) x = 0) →
      l2InnerVec Ω (convectVec (u t) (u t)) (u t) = 0 := by
    intro hdiv
    have hdiv_int : l2InnerVec Ω (fun x ↦ divVec (u t) x • u t x) (u t) = 0 := by
      simp only [l2InnerVec_def]
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      simp [hdiv x hx]
    rw [hdiv_int, mul_zero, add_zero] at hskew
    exact hskew
  constructor
  · intro ⟨hpde, hs⟩
    have hdiv : ∀ x ∈ Ω, divVec (u t) x = 0 := fun x hx ↦ (hpde x hx).2.2.2.2
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hpde x hx
      refine ⟨h1, h2, h3, ?_, h5⟩
      simpa [hratio, h5] using h4
    · rw [hs, hconv0 hdiv, mul_zero, add_zero]
  · intro ⟨hpde, hs⟩
    have hdiv : ∀ x ∈ Ω, divVec (u t) x = 0 := fun x hx ↦ (hpde x hx).2.2.2.2
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hpde x hx
      refine ⟨h1, h2, h3, ?_, h5⟩
      simpa [hratio, h5] using h4
    · rw [hconv0 hdiv, mul_zero, add_zero] at hs
      exact hs

/-- Continuous spatial energy dissipation identity (`\eqref{edl4mEL}`) for the auxiliary
Ericksen–Leslie formulation:
$(\partial_t u, u)_{L^2(\Omega)} + \lambda(\nabla \partial_t d, \nabla d)_{L^2(\Omega)} +
\lambda(f_\varepsilon(d), \partial_t d)_{L^2(\Omega)} =
-\nu\|\nabla u\|_{L^2(\Omega)}^2 - \lambda\gamma\|w\|_{L^2(\Omega)}^2$. -/
theorem auxiliaryEricksenLeslie_spatial_dissipation
    {D : GaussGreenBundle d} (hGG : IsGaussGreenBoundaryDomain Ω D)
    {ν lam γ ε : ℝ}
    {u dField w : ℝ → SpaceVec d → SpaceVec d} {pAux : ℝ → SpaceVec d → ℝ} {t : ℝ}
    (hpde : IsAuxiliaryEricksenLeslie Ω ν lam γ ε u dField w pAux t)
    (hu : ContDiff ℝ 2 (u t))
    (hd : ContDiff ℝ 2 (dField t))
    (hpAux : ContDiff ℝ 1 (pAux t))
    (hdt_d : ContDiff ℝ 1 (dtVec dField t))
    (hbnd_u : ∀ x ∈ frontier Ω, u t x = 0)
    (hbnd_dn : ∀ x ∈ frontier Ω,
      ∑ i : Fin d, (∑ j : Fin d, gradVec (dField t) x i j * D.outwardNormal x j) *
        dtVec dField t x i = 0)
    (hint_u_lap1 : IntegrableOn (fun x ↦ ⟪-laplacianVec (u t) x, u t x⟫) Ω)
    (hint_u_lap2 : IntegrableOn (fun x ↦ ∑ i, ∑ j, gradVec (u t) x i j ^ 2) Ω)
    (hint_u_conv1 : IntegrableOn (fun x ↦ ⟪convectVec (u t) (u t) x, u t x⟫) Ω)
    (hint_u_conv2 : IntegrableOn (fun x ↦ ⟪divVec (u t) x • u t x, u t x⟫) Ω)
    (hint_p1 : IntegrableOn (fun x ↦ ⟪gradScalar (pAux t) x, u t x⟫) Ω)
    (hint_p2 : IntegrableOn (fun x ↦ pAux t x * divVec (u t) x) Ω)
    (hint_d_lap1 : IntegrableOn (fun x ↦ ⟪-laplacianVec (dField t) x, dtVec dField t x⟫) Ω)
    (hint_d_lap2 : IntegrableOn
      (fun x ↦ ∑ i, ∑ j, gradVec (dField t) x i j * gradVec (dtVec dField t) x i j) Ω)
    (hint_dt_u : IntegrableOn (fun x ↦ ⟪dtVec u t x, u t x⟫) Ω)
    (hint_stress_u : IntegrableOn (fun x ↦ ⟪gradVecTransposeMul (dField t) (w t) x, u t x⟫) Ω)
    (hint_dt_w : IntegrableOn (fun x ↦ ⟪dtVec dField t x, w t x⟫) Ω)
    (hint_conv_w : IntegrableOn (fun x ↦ ⟪convectVec (u t) (dField t) x, w t x⟫) Ω)
    (hint_w_sq : IntegrableOn (fun x ↦ ‖w t x‖ ^ 2) Ω)
    (hint_pen : IntegrableOn
      (fun x ↦ ⟪glPenaltyForce ε (dField t x), dtVec dField t x⟫) Ω) :
    l2InnerVec Ω (dtVec u t) (u t) +
      lam * l2InnerMat Ω (gradVec (dField t)) (gradVec (dtVec dField t)) +
      lam * l2InnerVec Ω (fun x ↦ glPenaltyForce ε (dField t x)) (dtVec dField t) =
    -ν * l2NormSqMat Ω (gradVec (u t)) - lam * γ * l2NormSqVec Ω (w t) := by
  have hu_lap : l2InnerVec Ω (fun x ↦ -laplacianVec (u t) x) (u t) =
      l2NormSqMat Ω (gradVec (u t)) := by
    have h := l2InnerVec_neg_laplacianVec_eq_l2InnerMat_gradVec hGG hu (hu.of_le one_le_two)
      hint_u_lap1 (by simpa [sq] using hint_u_lap2) (fun x hx ↦ by simp [hbnd_u x hx])
    rw [l2InnerMat_self] at h
    exact h
  have hu_conv : l2InnerVec Ω (convectVec (u t) (u t)) (u t) = 0 := by
    have h := l2InnerVec_convectVec_skew hGG (hu.of_le one_le_two) (hu.of_le one_le_two)
      hint_u_conv1 hint_u_conv2 hbnd_u
    have hdiv_int : l2InnerVec Ω (fun x ↦ divVec (u t) x • u t x) (u t) = 0 := by
      simp only [l2InnerVec_def]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [(hpde x hx).2.2.2]
    rw [hdiv_int, mul_zero, add_zero] at h
    exact h
  have hp_grad : l2InnerVec Ω (gradScalar (pAux t)) (u t) = 0 := by
    have h := l2InnerVec_gradScalar_eq_neg_l2InnerScalar_divVec hGG hpAux (hu.of_le one_le_two)
      hint_p1 hint_p2 (fun x hx ↦ by simp [hbnd_u x hx])
    have hdiv_int : l2InnerScalar Ω (pAux t) (divVec (u t)) = 0 := by
      simp only [l2InnerScalar_def]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [(hpde x hx).2.2.2]
    rw [h, hdiv_int, neg_zero]
  have hd_lap : l2InnerVec Ω (fun x ↦ -laplacianVec (dField t) x) (dtVec dField t) =
      l2InnerMat Ω (gradVec (dField t)) (gradVec (dtVec dField t)) :=
    l2InnerVec_neg_laplacianVec_eq_l2InnerMat_gradVec hGG hd hdt_d
      hint_d_lap1 hint_d_lap2 hbnd_dn
  have hm_int : l2InnerVec Ω (dtVec u t) (u t) +
      ν * l2NormSqMat Ω (gradVec (u t)) -
      lam * l2InnerVec Ω (gradVecTransposeMul (dField t) (w t)) (u t) = 0 := by
    have hpt : ∀ x ∈ Ω,
        ⟪dtVec u t x, u t x⟫ + ⟪convectVec (u t) (u t) x, u t x⟫ +
          ν * ⟪-laplacianVec (u t) x, u t x⟫ + ⟪gradScalar (pAux t) x, u t x⟫ -
          lam * ⟪gradVecTransposeMul (dField t) (w t) x, u t x⟫ = 0 := by
      intro x hx
      have hm := (hpde x hx).2.2.1
      have h0 : ⟪dtVec u t x + convectVec (u t) (u t) x - ν • laplacianVec (u t) x +
          gradScalar (pAux t) x - lam • gradVecTransposeMul (dField t) (w t) x, u t x⟫ = 0 := by
        rw [hm, inner_zero_left]
      have hneg : -(ν • laplacianVec (u t) x) = ν • (-laplacianVec (u t) x) := by
        rw [← smul_neg]
      rw [sub_eq_add_neg _ (ν • laplacianVec (u t) x), hneg, inner_sub_left, inner_add_left,
        inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
        RCLike.conj_to_real, RCLike.conj_to_real] at h0
      exact h0
    have hint0 : ∫ x in Ω,
        (⟪dtVec u t x, u t x⟫ + ⟪convectVec (u t) (u t) x, u t x⟫ +
          ν * ⟪-laplacianVec (u t) x, u t x⟫ + ⟪gradScalar (pAux t) x, u t x⟫ -
          lam * ⟪gradVecTransposeMul (dField t) (w t) x, u t x⟫) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero hpt
    have h12 : IntegrableOn (fun x ↦ ⟪dtVec u t x, u t x⟫ + ⟪convectVec (u t) (u t) x, u t x⟫) Ω :=
      hint_dt_u.add hint_u_conv1
    have h123 : IntegrableOn (fun x ↦ ⟪dtVec u t x, u t x⟫ + ⟪convectVec (u t) (u t) x, u t x⟫ +
        ν * ⟪-laplacianVec (u t) x, u t x⟫) Ω := h12.add (hint_u_lap1.const_mul ν)
    have h1234 : IntegrableOn (fun x ↦ ⟪dtVec u t x, u t x⟫ + ⟪convectVec (u t) (u t) x, u t x⟫ +
        ν * ⟪-laplacianVec (u t) x, u t x⟫ + ⟪gradScalar (pAux t) x, u t x⟫) Ω := h123.add hint_p1
    rw [integral_sub h1234 (hint_stress_u.const_mul lam),
      integral_add h123 hint_p1, integral_add h12 (hint_u_lap1.const_mul ν),
      integral_add hint_dt_u hint_u_conv1, integral_const_mul, integral_const_mul] at hint0
    rw [← l2InnerVec_def, ← l2InnerVec_def, ← l2InnerVec_def, ← l2InnerVec_def, ← l2InnerVec_def,
      hu_conv, hu_lap, hp_grad] at hint0
    linarith
  have hd_int : l2InnerVec Ω (dtVec dField t) (w t) +
      l2InnerVec Ω (convectVec (u t) (dField t)) (w t) +
      γ * l2NormSqVec Ω (w t) = 0 := by
    have hpt : ∀ x ∈ Ω,
        ⟪dtVec dField t x, w t x⟫ + ⟪convectVec (u t) (dField t) x, w t x⟫ +
          γ * ‖w t x‖ ^ 2 = 0 := by
      intro x hx
      have heq := (hpde x hx).1
      have h0 : ⟪dtVec dField t x + convectVec (u t) (dField t) x + γ • w t x, w t x⟫ = 0 := by
        rw [heq, inner_zero_left]
      rw [inner_add_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq] at h0
      exact h0
    have hint0 : ∫ x in Ω,
        ((⟪dtVec dField t x, w t x⟫ + ⟪convectVec (u t) (dField t) x, w t x⟫) +
          γ * ‖w t x‖ ^ 2) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero hpt
    have h12_int :
        (∫ x in Ω, (⟪dtVec dField t x, w t x⟫ + ⟪convectVec (u t) (dField t) x, w t x⟫)) =
          (∫ x in Ω, ⟪dtVec dField t x, w t x⟫) +
            (∫ x in Ω, ⟪convectVec (u t) (dField t) x, w t x⟫) :=
      integral_add hint_dt_w hint_conv_w
    have h123_int :
        (∫ x in Ω, ((⟪dtVec dField t x, w t x⟫ + ⟪convectVec (u t) (dField t) x, w t x⟫) +
            γ * ‖w t x‖ ^ 2)) =
          (∫ x in Ω, (⟪dtVec dField t x, w t x⟫ + ⟪convectVec (u t) (dField t) x, w t x⟫)) +
            (∫ x in Ω, γ * ‖w t x‖ ^ 2) :=
      integral_add (hint_dt_w.add hint_conv_w) (hint_w_sq.const_mul γ)
    rw [h123_int, h12_int, integral_const_mul] at hint0
    rw [← l2InnerVec_def, ← l2InnerVec_def, ← l2NormSqVec_def] at hint0
    exact hint0
  have hw_int : l2InnerVec Ω (dtVec dField t) (w t) =
      l2InnerMat Ω (gradVec (dField t)) (gradVec (dtVec dField t)) +
        l2InnerVec Ω (fun x ↦ glPenaltyForce ε (dField t x)) (dtVec dField t) := by
    have hpt : ∀ x ∈ Ω,
        ⟪dtVec dField t x, w t x⟫ -
          (⟪-laplacianVec (dField t) x, dtVec dField t x⟫ +
            ⟪glPenaltyForce ε (dField t x), dtVec dField t x⟫) = 0 := by
      intro x hx
      rw [(hpde x hx).2.1, inner_add_right,
        real_inner_comm (x := dtVec dField t x) (y := -laplacianVec (dField t) x),
        real_inner_comm (x := dtVec dField t x) (y := glPenaltyForce ε (dField t x)), sub_self]
    have h0 : ∫ x in Ω,
        (⟪dtVec dField t x, w t x⟫ -
          (⟪-laplacianVec (dField t) x, dtVec dField t x⟫ +
            ⟪glPenaltyForce ε (dField t x), dtVec dField t x⟫)) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero hpt
    have hadd_int :
        (∫ x in Ω, (⟪-laplacianVec (dField t) x, dtVec dField t x⟫ +
            ⟪glPenaltyForce ε (dField t x), dtVec dField t x⟫)) =
          (∫ x in Ω, ⟪-laplacianVec (dField t) x, dtVec dField t x⟫) +
            (∫ x in Ω, ⟪glPenaltyForce ε (dField t x), dtVec dField t x⟫) :=
      integral_add hint_d_lap1 hint_pen
    have hsub_int :
        (∫ x in Ω, (⟪dtVec dField t x, w t x⟫ -
            (⟪-laplacianVec (dField t) x, dtVec dField t x⟫ +
              ⟪glPenaltyForce ε (dField t x), dtVec dField t x⟫))) =
          (∫ x in Ω, ⟪dtVec dField t x, w t x⟫) -
            (∫ x in Ω, (⟪-laplacianVec (dField t) x, dtVec dField t x⟫ +
              ⟪glPenaltyForce ε (dField t x), dtVec dField t x⟫)) :=
      integral_sub hint_dt_w (hint_d_lap1.add hint_pen)
    rw [hsub_int, hadd_int] at h0
    rw [← l2InnerVec_def, ← l2InnerVec_def, ← l2InnerVec_def, hd_lap] at h0
    linarith
  have hadj := l2InnerVec_convectVec_eq Ω (u t) (dField t) (w t)
  linear_combination hm_int + lam * hd_int - lam * hw_int - lam * hadj

/-- Continuous spatial energy dissipation identity (Section 2) for the SAV reformulation
`\eqref{eq:sav-1}`–`\eqref{eq:sav-5}`:
$(\partial_t u, u)_{L^2(\Omega)} + \lambda(\nabla \partial_t d, \nabla d)_{L^2(\Omega)} +
\frac{\lambda\varepsilon^2}{2}(\partial_t q, q)_{L^2(\Omega)} + \lambda s \frac{ds}{dt} =
-\nu\|\nabla u\|_{L^2(\Omega)}^2 - \lambda\gamma\|w\|_{L^2(\Omega)}^2 -
\frac{\lambda}{T} s^2$. -/
theorem savEricksenLeslie_spatial_dissipation
    {D : GaussGreenBundle d} (hGG : IsGaussGreenBoundaryDomain Ω D)
    {ν lam γ ε T : ℝ} (hε : ε ≠ 0)
    {u dField w : ℝ → SpaceVec d → SpaceVec d}
    {p q : ℝ → SpaceVec d → ℝ} {s : ℝ → ℝ} {t : ℝ}
    (hpde : IsSAVEricksenLeslie Ω ν lam γ ε T u dField w p q s t)
    (hu : ContDiff ℝ 2 (u t))
    (hd : ContDiff ℝ 2 (dField t))
    (hp : ContDiff ℝ 1 (p t))
    (hdt_d : ContDiff ℝ 1 (dtVec dField t))
    (hbnd_u : ∀ x ∈ frontier Ω, u t x = 0)
    (hbnd_dn : ∀ x ∈ frontier Ω,
      ∑ i : Fin d, (∑ j : Fin d, gradVec (dField t) x i j * D.outwardNormal x j) *
        dtVec dField t x i = 0)
    (hint_u_lap1 : IntegrableOn (fun x ↦ ⟪-laplacianVec (u t) x, u t x⟫) Ω)
    (hint_u_lap2 : IntegrableOn (fun x ↦ ∑ i, ∑ j, gradVec (u t) x i j ^ 2) Ω)
    (hint_u_conv1 : IntegrableOn (fun x ↦ ⟪convectVec (u t) (u t) x, u t x⟫) Ω)
    (hint_u_conv2 : IntegrableOn (fun x ↦ ⟪divVec (u t) x • u t x, u t x⟫) Ω)
    (hint_p1 : IntegrableOn (fun x ↦ ⟪gradScalar (p t) x, u t x⟫) Ω)
    (hint_p2 : IntegrableOn (fun x ↦ p t x * divVec (u t) x) Ω)
    (hint_d_lap1 : IntegrableOn (fun x ↦ ⟪-laplacianVec (dField t) x, dtVec dField t x⟫) Ω)
    (hint_d_lap2 : IntegrableOn
      (fun x ↦ ∑ i, ∑ j, gradVec (dField t) x i j * gradVec (dtVec dField t) x i j) Ω)
    (hint_dt_u : IntegrableOn (fun x ↦ ⟪dtVec u t x, u t x⟫) Ω)
    (hint_stress_u : IntegrableOn (fun x ↦ ⟪gradVecTransposeMul (dField t) (w t) x, u t x⟫) Ω)
    (hint_dt_w : IntegrableOn (fun x ↦ ⟪dtVec dField t x, w t x⟫) Ω)
    (hint_conv_w : IntegrableOn (fun x ↦ ⟪convectVec (u t) (dField t) x, w t x⟫) Ω)
    (hint_w_sq : IntegrableOn (fun x ↦ ‖w t x‖ ^ 2) Ω)
    (hint_dtq_q : IntegrableOn (fun x ↦ dtScalar q t x * q t x) Ω)
    (hint_qd : IntegrableOn (fun x ↦ q t x * ⟪dField t x, dtVec dField t x⟫) Ω) :
    l2InnerVec Ω (dtVec u t) (u t) +
      lam * l2InnerMat Ω (gradVec (dField t)) (gradVec (dtVec dField t)) +
      (lam * ε ^ 2 / 2) * l2InnerScalar Ω (dtScalar q t) (q t) +
      lam * s t * deriv s t =
    -ν * l2NormSqMat Ω (gradVec (u t)) -
      lam * γ * l2NormSqVec Ω (w t) -
      (lam / T) * (s t) ^ 2 := by
  obtain ⟨hpde_x, hs_eq⟩ := hpde
  let α : ℝ := s t / savExp t T
  have hu_lap : l2InnerVec Ω (fun x ↦ -laplacianVec (u t) x) (u t) =
      l2NormSqMat Ω (gradVec (u t)) := by
    have h := l2InnerVec_neg_laplacianVec_eq_l2InnerMat_gradVec hGG hu (hu.of_le one_le_two)
      hint_u_lap1 (by simpa [sq] using hint_u_lap2) (fun x hx ↦ by simp [hbnd_u x hx])
    rw [l2InnerMat_self] at h
    exact h
  have hu_conv : l2InnerVec Ω (convectVec (u t) (u t)) (u t) = 0 := by
    have h := l2InnerVec_convectVec_skew hGG (hu.of_le one_le_two) (hu.of_le one_le_two)
      hint_u_conv1 hint_u_conv2 hbnd_u
    have hdiv_int : l2InnerVec Ω (fun x ↦ divVec (u t) x • u t x) (u t) = 0 := by
      simp only [l2InnerVec_def]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [(hpde_x x hx).2.2.2.2]
    rw [hdiv_int, mul_zero, add_zero] at h
    exact h
  have hp_grad : l2InnerVec Ω (gradScalar (p t)) (u t) = 0 := by
    have h := l2InnerVec_gradScalar_eq_neg_l2InnerScalar_divVec hGG hp (hu.of_le one_le_two)
      hint_p1 hint_p2 (fun x hx ↦ by simp [hbnd_u x hx])
    have hdiv_int : l2InnerScalar Ω (p t) (divVec (u t)) = 0 := by
      simp only [l2InnerScalar_def]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [(hpde_x x hx).2.2.2.2]
    rw [h, hdiv_int, neg_zero]
  have hd_lap : l2InnerVec Ω (fun x ↦ -laplacianVec (dField t) x) (dtVec dField t) =
      l2InnerMat Ω (gradVec (dField t)) (gradVec (dtVec dField t)) :=
    l2InnerVec_neg_laplacianVec_eq_l2InnerMat_gradVec hGG hd hdt_d
      hint_d_lap1 hint_d_lap2 hbnd_dn
  have hm_int : l2InnerVec Ω (dtVec u t) (u t) +
      ν * l2NormSqMat Ω (gradVec (u t)) -
      lam * α * l2InnerVec Ω (gradVecTransposeMul (dField t) (w t)) (u t) = 0 := by
    have hpt : ∀ x ∈ Ω,
        ⟪dtVec u t x, u t x⟫ + ⟪convectVec (u t) (u t) x, u t x⟫ +
          ν * ⟪-laplacianVec (u t) x, u t x⟫ + ⟪gradScalar (p t) x, u t x⟫ -
          lam * α * ⟪gradVecTransposeMul (dField t) (w t) x, u t x⟫ = 0 := by
      intro x hx
      obtain ⟨_, _, _, hm, hdiv⟩ := hpde_x x hx
      have hdiv0 : (1 / 2 : ℝ) • (divVec (u t) x • u t x) = 0 := by simp [hdiv]
      have hneg : -(ν • laplacianVec (u t) x) = ν • (-laplacianVec (u t) x) := by
        rw [← smul_neg]
      have h0 : ⟪dtVec u t x + convectVec (u t) (u t) x +
          (1 / 2 : ℝ) • (divVec (u t) x • u t x) - ν • laplacianVec (u t) x +
          gradScalar (p t) x, u t x⟫ =
          ⟪(lam * α) • gradVecTransposeMul (dField t) (w t) x, u t x⟫ :=
        congrArg (fun z ↦ ⟪z, u t x⟫) hm
      rw [hdiv0, add_zero, sub_eq_add_neg _ (ν • laplacianVec (u t) x), hneg,
        inner_add_left, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
        RCLike.conj_to_real, RCLike.conj_to_real] at h0
      linarith
    have hint0 : ∫ x in Ω,
        (⟪dtVec u t x, u t x⟫ + ⟪convectVec (u t) (u t) x, u t x⟫ +
          ν * ⟪-laplacianVec (u t) x, u t x⟫ + ⟪gradScalar (p t) x, u t x⟫ -
          lam * α * ⟪gradVecTransposeMul (dField t) (w t) x, u t x⟫) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero hpt
    have h12 : IntegrableOn (fun x ↦ ⟪dtVec u t x, u t x⟫ + ⟪convectVec (u t) (u t) x, u t x⟫) Ω :=
      hint_dt_u.add hint_u_conv1
    have h123 : IntegrableOn (fun x ↦ ⟪dtVec u t x, u t x⟫ + ⟪convectVec (u t) (u t) x, u t x⟫ +
        ν * ⟪-laplacianVec (u t) x, u t x⟫) Ω := h12.add (hint_u_lap1.const_mul ν)
    have h1234 : IntegrableOn (fun x ↦ ⟪dtVec u t x, u t x⟫ + ⟪convectVec (u t) (u t) x, u t x⟫ +
        ν * ⟪-laplacianVec (u t) x, u t x⟫ + ⟪gradScalar (p t) x, u t x⟫) Ω := h123.add hint_p1
    rw [integral_sub h1234 (hint_stress_u.const_mul (lam * α)),
      integral_add h123 hint_p1, integral_add h12 (hint_u_lap1.const_mul ν),
      integral_add hint_dt_u hint_u_conv1, integral_const_mul, integral_const_mul] at hint0
    rw [← l2InnerVec_def, ← l2InnerVec_def, ← l2InnerVec_def, ← l2InnerVec_def, ← l2InnerVec_def,
      hu_conv, hu_lap, hp_grad] at hint0
    linarith
  have hd_int : l2InnerVec Ω (dtVec dField t) (w t) +
      α * l2InnerVec Ω (convectVec (u t) (dField t)) (w t) +
      γ * l2NormSqVec Ω (w t) = 0 := by
    have hpt : ∀ x ∈ Ω,
        ⟪dtVec dField t x, w t x⟫ + α * ⟪convectVec (u t) (dField t) x, w t x⟫ +
          γ * ‖w t x‖ ^ 2 = 0 := by
      intro x hx
      have heq := (hpde_x x hx).1
      have h0 : ⟪dtVec dField t x + α • convectVec (u t) (dField t) x + γ • w t x, w t x⟫ = 0 := by
        rw [heq, inner_zero_left]
      rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
        RCLike.conj_to_real, RCLike.conj_to_real, real_inner_self_eq_norm_sq] at h0
      exact h0
    have hint0 : ∫ x in Ω,
        ((⟪dtVec dField t x, w t x⟫ + α * ⟪convectVec (u t) (dField t) x, w t x⟫) +
          γ * ‖w t x‖ ^ 2) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero hpt
    have h12_int :
        (∫ x in Ω, (⟪dtVec dField t x, w t x⟫ + α * ⟪convectVec (u t) (dField t) x, w t x⟫)) =
          (∫ x in Ω, ⟪dtVec dField t x, w t x⟫) +
            (∫ x in Ω, α * ⟪convectVec (u t) (dField t) x, w t x⟫) :=
      integral_add hint_dt_w (hint_conv_w.const_mul α)
    have h123_int :
        (∫ x in Ω, ((⟪dtVec dField t x, w t x⟫ + α * ⟪convectVec (u t) (dField t) x, w t x⟫) +
            γ * ‖w t x‖ ^ 2)) =
          (∫ x in Ω, (⟪dtVec dField t x, w t x⟫ + α * ⟪convectVec (u t) (dField t) x, w t x⟫)) +
            (∫ x in Ω, γ * ‖w t x‖ ^ 2) :=
      integral_add (hint_dt_w.add (hint_conv_w.const_mul α)) (hint_w_sq.const_mul γ)
    rw [h123_int, h12_int, integral_const_mul, integral_const_mul] at hint0
    rw [← l2InnerVec_def, ← l2InnerVec_def, ← l2NormSqVec_def] at hint0
    exact hint0
  have hw_int : l2InnerVec Ω (dtVec dField t) (w t) =
      l2InnerMat Ω (gradVec (dField t)) (gradVec (dtVec dField t)) +
        l2InnerScalar Ω (q t) (fun x ↦ ⟪dField t x, dtVec dField t x⟫) := by
    have hpt : ∀ x ∈ Ω,
        ⟪dtVec dField t x, w t x⟫ -
          (⟪-laplacianVec (dField t) x, dtVec dField t x⟫ +
            q t x * ⟪dField t x, dtVec dField t x⟫) = 0 := by
      intro x hx
      rw [(hpde_x x hx).2.1, inner_add_right, real_inner_smul_right,
        real_inner_comm (x := dtVec dField t x) (y := -laplacianVec (dField t) x),
        real_inner_comm (x := dtVec dField t x) (y := dField t x), sub_self]
    have h0 : ∫ x in Ω,
        (⟪dtVec dField t x, w t x⟫ -
          (⟪-laplacianVec (dField t) x, dtVec dField t x⟫ +
            q t x * ⟪dField t x, dtVec dField t x⟫)) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero hpt
    have hadd_int :
        (∫ x in Ω, (⟪-laplacianVec (dField t) x, dtVec dField t x⟫ +
            q t x * ⟪dField t x, dtVec dField t x⟫)) =
          (∫ x in Ω, ⟪-laplacianVec (dField t) x, dtVec dField t x⟫) +
            (∫ x in Ω, q t x * ⟪dField t x, dtVec dField t x⟫) :=
      integral_add hint_d_lap1 hint_qd
    have hsub_int :
        (∫ x in Ω, (⟪dtVec dField t x, w t x⟫ -
            (⟪-laplacianVec (dField t) x, dtVec dField t x⟫ +
              q t x * ⟪dField t x, dtVec dField t x⟫))) =
          (∫ x in Ω, ⟪dtVec dField t x, w t x⟫) -
            (∫ x in Ω, (⟪-laplacianVec (dField t) x, dtVec dField t x⟫ +
              q t x * ⟪dField t x, dtVec dField t x⟫)) :=
      integral_sub hint_dt_w (hint_d_lap1.add hint_qd)
    rw [hsub_int, hadd_int] at h0
    rw [← l2InnerVec_def, ← l2InnerVec_def, ← l2InnerScalar_def, hd_lap] at h0
    linarith
  have hq_int : (lam * ε ^ 2 / 2) * l2InnerScalar Ω (dtScalar q t) (q t) =
      lam * l2InnerScalar Ω (q t) (fun x ↦ ⟪dField t x, dtVec dField t x⟫) := by
    have hpt : ∀ x ∈ Ω,
        dtScalar q t x * q t x - (2 / ε ^ 2) * (q t x * ⟪dField t x, dtVec dField t x⟫) = 0 := by
      intro x hx
      rw [(hpde_x x hx).2.2.1]
      ring
    have hsub : ∫ x in Ω,
        (dtScalar q t x * q t x - (2 / ε ^ 2) * (q t x * ⟪dField t x, dtVec dField t x⟫)) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero hpt
    rw [integral_sub hint_dtq_q (hint_qd.const_mul (2 / ε ^ 2)), integral_const_mul] at hsub
    rw [← l2InnerScalar_def, ← l2InnerScalar_def] at hsub
    have hmul : (lam * ε ^ 2 / 2) *
        (l2InnerScalar Ω (dtScalar q t) (q t) -
          2 / ε ^ 2 * l2InnerScalar Ω (q t) fun x ↦ ⟪dField t x, dtVec dField t x⟫) = 0 := by
      rw [hsub, mul_zero]
    have hcoeff : (lam * ε ^ 2 / 2) * (2 / ε ^ 2) = lam := by field_simp
    linear_combination hmul +
      (l2InnerScalar Ω (q t) fun x ↦ ⟪dField t x, dtVec dField t x⟫) * hcoeff
  have hs_int : lam * s t * deriv s t = -(lam / T) * (s t) ^ 2 +
      lam * α * (l2InnerVec Ω (convectVec (u t) (dField t)) (w t) -
        l2InnerVec Ω (gradVecTransposeMul (dField t) (w t)) (u t)) := by
    rw [hs_eq]
    dsimp only [α]
    ring
  linear_combination hm_int + lam * hd_int - lam * hw_int + hq_int + hs_int

end ContinuousSystems

section FirstStepRemark

variable {d : ℕ} (Ω : Set (SpaceVec d))

/-- First-step backward-Euler initialization scheme (`Remark 2.1`, `\eqref{initial01}`–
`\eqref{initial04}`) computing $(u^1, p^1, d^1)$ from $(u^0, d^0)$ with time step $\Delta t$,
together with homogeneous Dirichlet velocity boundary conditions $u^1|_{\partial\Omega} = 0$ and
homogeneous Neumann director boundary conditions
$\partial_{\mathbf{n}} d^1|_{\partial\Omega} = 0$. -/
def IsFirstStepScheme (D : GaussGreenBundle d)
    (dt ν lam γ ε : ℝ)
    (u₀ d₀ u₁ d₁ : SpaceVec d → SpaceVec d) (p₁ : SpaceVec d → ℝ) : Prop :=
  (∀ x ∈ Ω,
    (1 / dt) • (d₁ x - d₀ x) + convectVec u₁ d₀ x -
        γ • (laplacianVec d₁ x - glPenaltyForceEuler ε (d₁ x) (d₀ x)) = 0 ∧
    (1 / dt) • (u₁ x - u₀ x) + convectVec u₀ u₁ x - ν • laplacianVec u₁ x +
        gradScalar p₁ x +
        (lam / γ) • gradVecTransposeMul d₀
          (fun y ↦ (1 / dt) • (d₁ y - d₀ y) + convectVec u₁ d₀ y) x = 0 ∧
    divVec u₁ x = 0 ∧
    divVec u₀ x = 0) ∧
  (∀ x ∈ frontier Ω, u₁ x = 0) ∧
  (∀ x ∈ frontier Ω,
    ∑ i : Fin d, (∑ j : Fin d, gradVec d₁ x i j * D.outwardNormal x j) *
      (d₁ x i - d₀ x i) = 0)

/-- Pointwise algebraic identity underlying `\eqref{1stenergyeq2}` in Remark 2.1:
$\frac{1}{\varepsilon^2} \langle \|a\|^2 a - b, a - b \rangle =
F_\varepsilon(a) - F_\varepsilon(b) +
\frac{1}{4\varepsilon^2}(\|a\|^2 - \|b\|^2)^2 +
\frac{1}{2\varepsilon^2}(\|a\|^2 + 1)\|a - b\|^2$. -/
theorem pointwise_firstStep_penalty_identity (ε : ℝ) (a b : SpaceVec d) :
    ⟪glPenaltyForceEuler ε a b, a - b⟫ =
      glPotential ε a - glPotential ε b +
        (1 / (4 * ε ^ 2)) * (‖a‖ ^ 2 - ‖b‖ ^ 2) ^ 2 +
        (1 / (2 * ε ^ 2)) * ((‖a‖ ^ 2 + 1) * ‖a - b‖ ^ 2) := by
  have ha : ⟪a, a - b⟫ = (1 / 2 : ℝ) * (‖a‖ ^ 2 - ‖b‖ ^ 2 + ‖a - b‖ ^ 2) := by
    rw [real_inner_comm]
    exact inner_sub_self_real a b
  have hab : ⟪b, a - b⟫ = (1 / 2 : ℝ) * (‖a‖ ^ 2 - ‖b‖ ^ 2 - ‖a - b‖ ^ 2) := by
    have h1 := norm_sub_sq_real a b
    have h2 : ⟪b, a - b⟫ = ⟪a, b⟫ - ‖b‖ ^ 2 := by
      rw [inner_sub_right, real_inner_comm (x := b) (y := a), real_inner_self_eq_norm_sq]
    linarith
  rw [glPenaltyForceEuler_def, glPotential_def, glPotential_def,
    inner_sub_left, inner_smul_left, inner_smul_left,
    RCLike.conj_to_real, RCLike.conj_to_real, ha, hab]
  ring

/-- Integrated Ginzburg–Landau penalty decomposition (`\eqref{1stenergyeq2}`, Remark 2.1):
$\lambda (f_\varepsilon^0(d^1, d^0), d^1 - d^0)_{L^2(\Omega)} =
\lambda \int_\Omega F_\varepsilon(d^1)\,dx - \lambda \int_\Omega F_\varepsilon(d^0)\,dx +
\frac{\lambda}{2\varepsilon^2} \int_\Omega (\|d^1\|^2 + 1)\|d^1 - d^0\|^2\,dx +
\frac{\lambda}{4\varepsilon^2} \int_\Omega (\|d^1\|^2 - \|d^0\|^2)^2\,dx$. -/
theorem firstStep_penalty_identity (lam ε : ℝ) (d₁ d₀ : SpaceVec d → SpaceVec d)
    (hF₁ : IntegrableOn (fun x ↦ glPotential ε (d₁ x)) Ω)
    (hF₀ : IntegrableOn (fun x ↦ glPotential ε (d₀ x)) Ω)
    (hdiff_sq : IntegrableOn (fun x ↦ (1 / (4 * ε ^ 2)) * (‖d₁ x‖ ^ 2 - ‖d₀ x‖ ^ 2) ^ 2) Ω)
    (hstep_sq : IntegrableOn
      (fun x ↦ (1 / (2 * ε ^ 2)) * ((‖d₁ x‖ ^ 2 + 1) * ‖d₁ x - d₀ x‖ ^ 2)) Ω) :
    lam * l2InnerVec Ω (fun x ↦ glPenaltyForceEuler ε (d₁ x) (d₀ x)) (fun x ↦ d₁ x - d₀ x) =
      lam * (∫ x in Ω, glPotential ε (d₁ x)) -
        lam * (∫ x in Ω, glPotential ε (d₀ x)) +
        (lam / (2 * ε ^ 2)) * (∫ x in Ω, (‖d₁ x‖ ^ 2 + 1) * ‖d₁ x - d₀ x‖ ^ 2) +
        (lam / (4 * ε ^ 2)) * (∫ x in Ω, (‖d₁ x‖ ^ 2 - ‖d₀ x‖ ^ 2) ^ 2) := by
  simp only [l2InnerVec_def, pointwise_firstStep_penalty_identity]
  have h12 : IntegrableOn (fun x ↦ glPotential ε (d₁ x) - glPotential ε (d₀ x)) Ω :=
    hF₁.sub hF₀
  have h123 : IntegrableOn (fun x ↦ glPotential ε (d₁ x) - glPotential ε (d₀ x) +
      (1 / (4 * ε ^ 2)) * (‖d₁ x‖ ^ 2 - ‖d₀ x‖ ^ 2) ^ 2) Ω := h12.add hdiff_sq
  rw [integral_add h123 hstep_sq, integral_add h12 hdiff_sq, integral_sub hF₁ hF₀,
    integral_const_mul, integral_const_mul]
  ring

/-- First-step discrete energy dissipation inequality (`\eqref{1stenergy}`, Remark 2.1):
$W(u^1, d^1) - W(u^0, d^0) \le -\Delta t \nu \|\nabla u^1\|_{L^2(\Omega)}^2 -
\frac{1}{2}\|u^1 - u^0\|_{L^2(\Omega)}^2 -
\frac{\lambda}{2}\|\nabla d^1 - \nabla d^0\|_{L^2(\Omega)}^2 -
\frac{\lambda}{2\varepsilon^2} \int_\Omega (\|d^1\|^2 + 1)\|d^1 - d^0\|^2\,dx$
for positive parameters $\Delta t, \nu, \lambda, \gamma > 0$ and $\varepsilon \neq 0$. -/
theorem firstStep_energy_dissipation
    {D : GaussGreenBundle d} (hGG : IsGaussGreenBoundaryDomain Ω D)
    {dt ν lam γ ε : ℝ} (hdt : 0 < dt) (hlam : 0 < lam) (hγ : 0 < γ) (hε : ε ≠ 0)
    {u₀ d₀ u₁ d₁ : SpaceVec d → SpaceVec d} {p₁ : SpaceVec d → ℝ}
    (hstep : IsFirstStepScheme Ω D dt ν lam γ ε u₀ d₀ u₁ d₁ p₁)
    (hu₀ : ContDiff ℝ 1 u₀) (hu₁ : ContDiff ℝ 2 u₁)
    (hd₁ : ContDiff ℝ 2 d₁) (hd₀ : ContDiff ℝ 1 d₀) (hp₁ : ContDiff ℝ 1 p₁)
    (hint_u1 : IntegrableOn (fun x ↦ ‖u₁ x‖ ^ 2) Ω)
    (hint_u0 : IntegrableOn (fun x ↦ ‖u₀ x‖ ^ 2) Ω)
    (hint_u10 : IntegrableOn (fun x ↦ ‖u₁ x - u₀ x‖ ^ 2) Ω)
    (hint_gd1 : IntegrableOn (fun x ↦ ∑ i, ∑ j, gradVec d₁ x i j ^ 2) Ω)
    (hint_gd0 : IntegrableOn (fun x ↦ ∑ i, ∑ j, gradVec d₀ x i j ^ 2) Ω)
    (hint_gd10 : IntegrableOn (fun x ↦ ∑ i, ∑ j, (gradVec d₁ x i j - gradVec d₀ x i j) ^ 2) Ω)
    (hint_u_lap1 : IntegrableOn (fun x ↦ ⟪-laplacianVec u₁ x, u₁ x⟫) Ω)
    (hint_u_lap2 : IntegrableOn (fun x ↦ ∑ i, ∑ j, gradVec u₁ x i j ^ 2) Ω)
    (hint_u_conv1 : IntegrableOn (fun x ↦ ⟪convectVec u₀ u₁ x, u₁ x⟫) Ω)
    (hint_u_conv2 : IntegrableOn (fun x ↦ ⟪divVec u₀ x • u₁ x, u₁ x⟫) Ω)
    (hint_p1 : IntegrableOn (fun x ↦ ⟪gradScalar p₁ x, u₁ x⟫) Ω)
    (hint_p2 : IntegrableOn (fun x ↦ p₁ x * divVec u₁ x) Ω)
    (hint_d_lap1 : IntegrableOn (fun x ↦ ⟪-laplacianVec d₁ x, d₁ x - d₀ x⟫) Ω)
    (hint_d_lap2 : IntegrableOn
      (fun x ↦ ∑ i, ∑ j, gradVec d₁ x i j * gradVec (fun y ↦ d₁ y - d₀ y) x i j) Ω)
    (hint_xi_sq : IntegrableOn
      (fun x ↦ ‖(1 / dt) • (d₁ x - d₀ x) + convectVec u₁ d₀ x‖ ^ 2) Ω)
    (hint_pen : IntegrableOn
      (fun x ↦ ⟪glPenaltyForceEuler ε (d₁ x) (d₀ x), d₁ x - d₀ x⟫) Ω)
    (hint_F₁ : IntegrableOn (fun x ↦ glPotential ε (d₁ x)) Ω)
    (hint_F₀ : IntegrableOn (fun x ↦ glPotential ε (d₀ x)) Ω)
    (hint_diff_sq : IntegrableOn (fun x ↦ (1 / (4 * ε ^ 2)) * (‖d₁ x‖ ^ 2 - ‖d₀ x‖ ^ 2) ^ 2) Ω)
    (hint_step_sq : IntegrableOn
      (fun x ↦ (1 / (2 * ε ^ 2)) * ((‖d₁ x‖ ^ 2 + 1) * ‖d₁ x - d₀ x‖ ^ 2)) Ω) :
    penalizedEnergy Ω lam ε u₁ d₁ - penalizedEnergy Ω lam ε u₀ d₀ ≤
      -dt * ν * l2NormSqMat Ω (gradVec u₁) -
        (1 / 2 : ℝ) * l2NormSqVec Ω (fun x ↦ u₁ x - u₀ x) -
        (lam / 2 : ℝ) * l2NormSqMat Ω (fun x i j ↦ gradVec d₁ x i j - gradVec d₀ x i j) -
        (lam / (2 * ε ^ 2)) * (∫ x in Ω, (‖d₁ x‖ ^ 2 + 1) * ‖d₁ x - d₀ x‖ ^ 2) := by
  obtain ⟨hseq, hbnd_u, hbnd_d⟩ := hstep
  let ξ : SpaceVec d → SpaceVec d := fun x ↦ (1 / dt) • (d₁ x - d₀ x) + convectVec u₁ d₀ x
  have hu_lap : l2InnerVec Ω (fun x ↦ -laplacianVec u₁ x) u₁ = l2NormSqMat Ω (gradVec u₁) := by
    have h := l2InnerVec_neg_laplacianVec_eq_l2InnerMat_gradVec hGG hu₁ (hu₁.of_le one_le_two)
      hint_u_lap1 (by simpa [sq] using hint_u_lap2) (fun x hx ↦ by simp [hbnd_u x hx])
    rw [l2InnerMat_self] at h
    exact h
  have hu_conv : l2InnerVec Ω (convectVec u₀ u₁) u₁ = 0 := by
    have h := l2InnerVec_convectVec_skew hGG hu₀ (hu₁.of_le one_le_two)
      hint_u_conv1 hint_u_conv2 hbnd_u
    have hdiv0 : l2InnerVec Ω (fun x ↦ divVec u₀ x • u₁ x) u₁ = 0 := by
      simp only [l2InnerVec_def]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [(hseq x hx).2.2.2]
    rw [hdiv0, mul_zero, add_zero] at h
    exact h
  have hp_grad : l2InnerVec Ω (gradScalar p₁) u₁ = 0 := by
    have h := l2InnerVec_gradScalar_eq_neg_l2InnerScalar_divVec hGG hp₁ (hu₁.of_le one_le_two)
      hint_p1 hint_p2 (fun x hx ↦ by simp [hbnd_u x hx])
    have hdiv0 : l2InnerScalar Ω p₁ (divVec u₁) = 0 := by
      simp only [l2InnerScalar_def]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [(hseq x hx).2.2.1]
    rw [h, hdiv0, neg_zero]
  have hd_lap : l2InnerVec Ω (fun x ↦ -laplacianVec d₁ x) (fun x ↦ d₁ x - d₀ x) =
      l2InnerMat Ω (gradVec d₁) (fun x i j ↦ gradVec d₁ x i j - gradVec d₀ x i j) := by
    have h := l2InnerVec_neg_laplacianVec_eq_l2InnerMat_gradVec hGG hd₁
      ((hd₁.of_le one_le_two).sub hd₀) hint_d_lap1 hint_d_lap2 hbnd_d
    have hgrad_sub : gradVec (fun y ↦ d₁ y - d₀ y) =
        fun x i j ↦ gradVec d₁ x i j - gradVec d₀ x i j := by
      ext x i j
      simp only [gradVec_apply, PiLp.sub_apply]
      have hd1i : DifferentiableAt ℝ (fun y ↦ d₁ y i) x :=
        ((EuclideanSpace.proj i : SpaceVec d →L[ℝ] ℝ).contDiff.comp hd₁).differentiable
          (by norm_num) x
      have hd0i : DifferentiableAt ℝ (fun y ↦ d₀ y i) x :=
        ((EuclideanSpace.proj i : SpaceVec d →L[ℝ] ℝ).contDiff.comp hd₀).differentiable
          one_ne_zero x
      have hfd : fderiv ℝ (fun y ↦ d₁ y i - d₀ y i) x =
          fderiv ℝ (fun y ↦ d₁ y i) x - fderiv ℝ (fun y ↦ d₀ y i) x :=
        (hd1i.hasFDerivAt.sub hd0i.hasFDerivAt).fderiv
      rw [hfd]
      simp
    rw [hgrad_sub] at h
    exact h
  have hcombined :
      (lam / γ) * dt * l2NormSqVec Ω ξ +
      lam * l2InnerMat Ω (gradVec d₁) (fun x i j ↦ gradVec d₁ x i j - gradVec d₀ x i j) +
      lam * l2InnerVec Ω (fun x ↦ glPenaltyForceEuler ε (d₁ x) (d₀ x)) (fun x ↦ d₁ x - d₀ x) +
      l2InnerVec Ω (fun x ↦ u₁ x - u₀ x) u₁ +
      dt * ν * l2NormSqMat Ω (gradVec u₁) = 0 := by
    have hpt : ∀ x ∈ Ω,
        (lam / γ) * dt * ‖ξ x‖ ^ 2 +
        lam * ⟪-laplacianVec d₁ x, d₁ x - d₀ x⟫ +
        lam * ⟪glPenaltyForceEuler ε (d₁ x) (d₀ x), d₁ x - d₀ x⟫ +
        ⟪u₁ x - u₀ x, u₁ x⟫ +
        dt * ⟪convectVec u₀ u₁ x, u₁ x⟫ +
        dt * ν * ⟪-laplacianVec u₁ x, u₁ x⟫ +
        dt * ⟪gradScalar p₁ x, u₁ x⟫ +
        (lam / γ) * dt * (⟪gradVecTransposeMul d₀ ξ x, u₁ x⟫ -
          ⟪convectVec u₁ d₀ x, ξ x⟫) = 0 := by
      intro x hx
      obtain ⟨heq_d, heq_u, _, _⟩ := hseq x hx
      have h0d : ⟪ξ x - γ • (laplacianVec d₁ x - glPenaltyForceEuler ε (d₁ x) (d₀ x)),
          (lam / γ) • (d₁ x - d₀ x)⟫ = 0 := by
        change ⟪(1 / dt) • (d₁ x - d₀ x) + convectVec u₁ d₀ x -
          γ • (laplacianVec d₁ x - glPenaltyForceEuler ε (d₁ x) (d₀ x)),
          (lam / γ) • (d₁ x - d₀ x)⟫ = 0
        rw [heq_d, inner_zero_left]
      have h0u : ⟪(1 / dt) • (u₁ x - u₀ x) + convectVec u₀ u₁ x - ν • laplacianVec u₁ x +
          gradScalar p₁ x + (lam / γ) • gradVecTransposeMul d₀ ξ x, dt • u₁ x⟫ = 0 := by
        change ⟪(1 / dt) • (u₁ x - u₀ x) + convectVec u₀ u₁ x - ν • laplacianVec u₁ x +
          gradScalar p₁ x + (lam / γ) • gradVecTransposeMul d₀
            (fun y ↦ (1 / dt) • (d₁ y - d₀ y) + convectVec u₁ d₀ y) x, dt • u₁ x⟫ = 0
        rw [heq_u, inner_zero_left]
      have hξ_def : dt • ξ x = (d₁ x - d₀ x) + dt • convectVec u₁ d₀ x := by
        dsimp only [ξ]
        rw [smul_add, smul_smul, mul_one_div_cancel hdt.ne', one_smul]
      have hξ_norm : ⟪ξ x, (d₁ x - d₀ x)⟫ + dt * ⟪convectVec u₁ d₀ x, ξ x⟫ = dt * ‖ξ x‖ ^ 2 := by
        have h1 : ⟪ξ x, (d₁ x - d₀ x) + dt • convectVec u₁ d₀ x⟫ = ⟪ξ x, dt • ξ x⟫ :=
          congrArg (⟪ξ x, ·⟫) hξ_def.symm
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, real_inner_comm (x := convectVec u₁ d₀ x)] at h1
        exact h1
      have hneg_d : -(γ • (laplacianVec d₁ x - glPenaltyForceEuler ε (d₁ x) (d₀ x))) =
          γ • ((-laplacianVec d₁ x) + glPenaltyForceEuler ε (d₁ x) (d₀ x)) := by
        rw [← smul_neg]
        congr 1
        abel
      simp only [sub_eq_add_neg _ (γ • _), hneg_d, inner_add_left, inner_smul_left,
        real_inner_smul_right, RCLike.conj_to_real] at h0d
      have hneg_u : -(ν • laplacianVec u₁ x) = ν • (-laplacianVec u₁ x) := by
        rw [← smul_neg]
      simp only [sub_eq_add_neg _ (ν • laplacianVec u₁ x), hneg_u,
        inner_add_left, inner_smul_left, real_inner_smul_right, RCLike.conj_to_real] at h0u
      have hdt_cancel : dt * (1 / dt) = 1 := mul_one_div_cancel hdt.ne'
      have hd_scaled : (lam / γ) * ⟪ξ x, d₁ x - d₀ x⟫ +
          lam * ⟪-laplacianVec d₁ x, d₁ x - d₀ x⟫ +
          lam * ⟪glPenaltyForceEuler ε (d₁ x) (d₀ x), d₁ x - d₀ x⟫ = 0 := by
        calc (lam / γ) * ⟪ξ x, d₁ x - d₀ x⟫ +
            lam * ⟪-laplacianVec d₁ x, d₁ x - d₀ x⟫ +
            lam * ⟪glPenaltyForceEuler ε (d₁ x) (d₀ x), d₁ x - d₀ x⟫
          _ = (lam / γ) * ⟪ξ x, d₁ x - d₀ x⟫ +
              γ * ((lam / γ) * ⟪-laplacianVec d₁ x, d₁ x - d₀ x⟫ +
                (lam / γ) * ⟪glPenaltyForceEuler ε (d₁ x) (d₀ x), d₁ x - d₀ x⟫) := by
            field_simp [hγ.ne']
            ring
          _ = 0 := h0d
      have hu_scaled : ⟪u₁ x - u₀ x, u₁ x⟫ + dt * ⟪convectVec u₀ u₁ x, u₁ x⟫ +
          dt * ν * ⟪-laplacianVec u₁ x, u₁ x⟫ + dt * ⟪gradScalar p₁ x, u₁ x⟫ +
          (lam / γ) * dt * ⟪gradVecTransposeMul d₀ ξ x, u₁ x⟫ = 0 := by
        calc ⟪u₁ x - u₀ x, u₁ x⟫ + dt * ⟪convectVec u₀ u₁ x, u₁ x⟫ +
            dt * ν * ⟪-laplacianVec u₁ x, u₁ x⟫ + dt * ⟪gradScalar p₁ x, u₁ x⟫ +
            (lam / γ) * dt * ⟪gradVecTransposeMul d₀ ξ x, u₁ x⟫
          _ = (1 / dt) * (dt * ⟪u₁ x - u₀ x, u₁ x⟫) + dt * ⟪convectVec u₀ u₁ x, u₁ x⟫ +
              ν * (dt * ⟪-laplacianVec u₁ x, u₁ x⟫) + dt * ⟪gradScalar p₁ x, u₁ x⟫ +
              (lam / γ) * (dt * ⟪gradVecTransposeMul d₀ ξ x, u₁ x⟫) := by
            calc ⟪u₁ x - u₀ x, u₁ x⟫ + dt * ⟪convectVec u₀ u₁ x, u₁ x⟫ +
                dt * ν * ⟪-laplacianVec u₁ x, u₁ x⟫ + dt * ⟪gradScalar p₁ x, u₁ x⟫ +
                (lam / γ) * dt * ⟪gradVecTransposeMul d₀ ξ x, u₁ x⟫
              _ = (dt * (1 / dt)) * ⟪u₁ x - u₀ x, u₁ x⟫ + dt * ⟪convectVec u₀ u₁ x, u₁ x⟫ +
                  dt * ν * ⟪-laplacianVec u₁ x, u₁ x⟫ + dt * ⟪gradScalar p₁ x, u₁ x⟫ +
                  (lam / γ) * dt * ⟪gradVecTransposeMul d₀ ξ x, u₁ x⟫ := by
                rw [hdt_cancel, one_mul]
              _ = (1 / dt) * (dt * ⟪u₁ x - u₀ x, u₁ x⟫) + dt * ⟪convectVec u₀ u₁ x, u₁ x⟫ +
                  ν * (dt * ⟪-laplacianVec u₁ x, u₁ x⟫) + dt * ⟪gradScalar p₁ x, u₁ x⟫ +
                  (lam / γ) * (dt * ⟪gradVecTransposeMul d₀ ξ x, u₁ x⟫) := by ring
          _ = 0 := h0u
      calc (lam / γ) * dt * ‖ξ x‖ ^ 2 +
          lam * ⟪-laplacianVec d₁ x, d₁ x - d₀ x⟫ +
          lam * ⟪glPenaltyForceEuler ε (d₁ x) (d₀ x), d₁ x - d₀ x⟫ +
          ⟪u₁ x - u₀ x, u₁ x⟫ +
          dt * ⟪convectVec u₀ u₁ x, u₁ x⟫ +
          dt * ν * ⟪-laplacianVec u₁ x, u₁ x⟫ +
          dt * ⟪gradScalar p₁ x, u₁ x⟫ +
          (lam / γ) * dt * (⟪gradVecTransposeMul d₀ ξ x, u₁ x⟫ -
            ⟪convectVec u₁ d₀ x, ξ x⟫)
        _ = (lam / γ) * (dt * ‖ξ x‖ ^ 2 - ⟪ξ x, d₁ x - d₀ x⟫ - dt * ⟪convectVec u₁ d₀ x, ξ x⟫) +
            ((lam / γ) * ⟪ξ x, d₁ x - d₀ x⟫ + lam * ⟪-laplacianVec d₁ x, d₁ x - d₀ x⟫ +
              lam * ⟪glPenaltyForceEuler ε (d₁ x) (d₀ x), d₁ x - d₀ x⟫) +
            (⟪u₁ x - u₀ x, u₁ x⟫ + dt * ⟪convectVec u₀ u₁ x, u₁ x⟫ +
              dt * ν * ⟪-laplacianVec u₁ x, u₁ x⟫ + dt * ⟪gradScalar p₁ x, u₁ x⟫ +
              (lam / γ) * dt * ⟪gradVecTransposeMul d₀ ξ x, u₁ x⟫) := by ring
        _ = 0 := by rw [← hξ_norm, hd_scaled, hu_scaled]; ring
    have hint0 : ∫ x in Ω,
        ((lam / γ) * dt * ‖ξ x‖ ^ 2 +
          lam * ⟪-laplacianVec d₁ x, d₁ x - d₀ x⟫ +
          lam * ⟪glPenaltyForceEuler ε (d₁ x) (d₀ x), d₁ x - d₀ x⟫ +
          ⟪u₁ x - u₀ x, u₁ x⟫ +
          dt * ⟪convectVec u₀ u₁ x, u₁ x⟫ +
          dt * ν * ⟪-laplacianVec u₁ x, u₁ x⟫ +
          dt * ⟪gradScalar p₁ x, u₁ x⟫ +
          (lam / γ) * dt * (⟪gradVecTransposeMul d₀ ξ x, u₁ x⟫ -
            ⟪convectVec u₁ d₀ x, ξ x⟫)) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero hpt
    have hint_u10_inner : IntegrableOn (fun x ↦ ⟪u₁ x - u₀ x, u₁ x⟫) Ω := by
      have heq_f : (fun x ↦ ⟪u₁ x - u₀ x, u₁ x⟫) =
          fun x ↦ (1 / 2 : ℝ) * (‖u₁ x‖ ^ 2 - ‖u₀ x‖ ^  2 + ‖u₁ x - u₀ x‖ ^ 2) := by
        ext x; exact inner_sub_self_real (u₁ x) (u₀ x)
      rw [heq_f]
      exact ((hint_u1.sub hint_u0).add hint_u10).const_mul (1 / 2 : ℝ)
    have hint_adj : IntegrableOn (fun x ↦ ⟪gradVecTransposeMul d₀ ξ x, u₁ x⟫ -
        ⟪convectVec u₁ d₀ x, ξ x⟫) Ω := by
      have heq0 : (fun x ↦ ⟪gradVecTransposeMul d₀ ξ x, u₁ x⟫ - ⟪convectVec u₁ d₀ x, ξ x⟫) = 0 := by
        ext x; simp [inner_convectVec_eq_inner_gradVecTransposeMul, real_inner_comm]
      rw [heq0]
      exact integrableOn_zero
    have hint_xi_sq' : IntegrableOn (fun x ↦ ‖ξ x‖ ^ 2) Ω := hint_xi_sq
    have h1 := (hint_xi_sq'.const_mul ((lam / γ) * dt)).add (hint_d_lap1.const_mul lam)
    have h2 := h1.add (hint_pen.const_mul lam)
    have h3 := h2.add hint_u10_inner
    have h4 := h3.add (hint_u_conv1.const_mul dt)
    have h5 := h4.add (hint_u_lap1.const_mul (dt * ν))
    have h6 := h5.add (hint_p1.const_mul dt)
    have hint12 :
        (∫ x in Ω, ((lam / γ) * dt * ‖ξ x‖ ^ 2 +
          lam * ⟪-laplacianVec d₁ x, d₁ x - d₀ x⟫)) =
        (∫ x in Ω, (lam / γ) * dt * ‖ξ x‖ ^ 2) +
          ∫ x in Ω, lam * ⟪-laplacianVec d₁ x, d₁ x - d₀ x⟫ :=
      integral_add (hint_xi_sq'.const_mul ((lam / γ) * dt)) (hint_d_lap1.const_mul lam)
    have hint123 :
        (∫ x in Ω, (((lam / γ) * dt * ‖ξ x‖ ^ 2 +
            lam * ⟪-laplacianVec d₁ x, d₁ x - d₀ x⟫) +
          lam * ⟪glPenaltyForceEuler ε (d₁ x) (d₀ x), d₁ x - d₀ x⟫)) =
        (∫ x in Ω, ((lam / γ) * dt * ‖ξ x‖ ^ 2 +
            lam * ⟪-laplacianVec d₁ x, d₁ x - d₀ x⟫)) +
          ∫ x in Ω, lam * ⟪glPenaltyForceEuler ε (d₁ x) (d₀ x), d₁ x - d₀ x⟫ :=
      integral_add h1 (hint_pen.const_mul lam)
    have hint1234 :
        (∫ x in Ω, ((((lam / γ) * dt * ‖ξ x‖ ^ 2 +
              lam * ⟪-laplacianVec d₁ x, d₁ x - d₀ x⟫) +
            lam * ⟪glPenaltyForceEuler ε (d₁ x) (d₀ x), d₁ x - d₀ x⟫) +
          ⟪u₁ x - u₀ x, u₁ x⟫)) =
        (∫ x in Ω, (((lam / γ) * dt * ‖ξ x‖ ^ 2 +
              lam * ⟪-laplacianVec d₁ x, d₁ x - d₀ x⟫) +
            lam * ⟪glPenaltyForceEuler ε (d₁ x) (d₀ x), d₁ x - d₀ x⟫)) +
          ∫ x in Ω, ⟪u₁ x - u₀ x, u₁ x⟫ :=
      integral_add h2 hint_u10_inner
    have hint12345 :
        (∫ x in Ω, (((((lam / γ) * dt * ‖ξ x‖ ^ 2 +
                lam * ⟪-laplacianVec d₁ x, d₁ x - d₀ x⟫) +
              lam * ⟪glPenaltyForceEuler ε (d₁ x) (d₀ x), d₁ x - d₀ x⟫) +
            ⟪u₁ x - u₀ x, u₁ x⟫) +
          dt * ⟪convectVec u₀ u₁ x, u₁ x⟫)) =
        (∫ x in Ω, ((((lam / γ) * dt * ‖ξ x‖ ^ 2 +
                lam * ⟪-laplacianVec d₁ x, d₁ x - d₀ x⟫) +
              lam * ⟪glPenaltyForceEuler ε (d₁ x) (d₀ x), d₁ x - d₀ x⟫) +
            ⟪u₁ x - u₀ x, u₁ x⟫)) +
          ∫ x in Ω, dt * ⟪convectVec u₀ u₁ x, u₁ x⟫ :=
      integral_add h3 (hint_u_conv1.const_mul dt)
    have hint123456 :
        (∫ x in Ω, ((((((lam / γ) * dt * ‖ξ x‖ ^ 2 +
                  lam * ⟪-laplacianVec d₁ x, d₁ x - d₀ x⟫) +
                lam * ⟪glPenaltyForceEuler ε (d₁ x) (d₀ x), d₁ x - d₀ x⟫) +
              ⟪u₁ x - u₀ x, u₁ x⟫) +
            dt * ⟪convectVec u₀ u₁ x, u₁ x⟫) +
          dt * ν * ⟪-laplacianVec u₁ x, u₁ x⟫)) =
        (∫ x in Ω, (((((lam / γ) * dt * ‖ξ x‖ ^ 2 +
                  lam * ⟪-laplacianVec d₁ x, d₁ x - d₀ x⟫) +
                lam * ⟪glPenaltyForceEuler ε (d₁ x) (d₀ x), d₁ x - d₀ x⟫) +
              ⟪u₁ x - u₀ x, u₁ x⟫) +
            dt * ⟪convectVec u₀ u₁ x, u₁ x⟫)) +
          ∫ x in Ω, dt * ν * ⟪-laplacianVec u₁ x, u₁ x⟫ :=
      integral_add h4 (hint_u_lap1.const_mul (dt * ν))
    have hint1234567 :
        (∫ x in Ω, (((((((lam / γ) * dt * ‖ξ x‖ ^ 2 +
                    lam * ⟪-laplacianVec d₁ x, d₁ x - d₀ x⟫) +
                  lam * ⟪glPenaltyForceEuler ε (d₁ x) (d₀ x), d₁ x - d₀ x⟫) +
                ⟪u₁ x - u₀ x, u₁ x⟫) +
              dt * ⟪convectVec u₀ u₁ x, u₁ x⟫) +
            dt * ν * ⟪-laplacianVec u₁ x, u₁ x⟫) +
          dt * ⟪gradScalar p₁ x, u₁ x⟫)) =
        (∫ x in Ω, ((((((lam / γ) * dt * ‖ξ x‖ ^ 2 +
                    lam * ⟪-laplacianVec d₁ x, d₁ x - d₀ x⟫) +
                  lam * ⟪glPenaltyForceEuler ε (d₁ x) (d₀ x), d₁ x - d₀ x⟫) +
                ⟪u₁ x - u₀ x, u₁ x⟫) +
              dt * ⟪convectVec u₀ u₁ x, u₁ x⟫) +
            dt * ν * ⟪-laplacianVec u₁ x, u₁ x⟫)) +
          ∫ x in Ω, dt * ⟪gradScalar p₁ x, u₁ x⟫ :=
      integral_add h5 (hint_p1.const_mul dt)
    have hint_tot :
        (∫ x in Ω, ((((((((lam / γ) * dt * ‖ξ x‖ ^ 2 +
                      lam * ⟪-laplacianVec d₁ x, d₁ x - d₀ x⟫) +
                    lam * ⟪glPenaltyForceEuler ε (d₁ x) (d₀ x), d₁ x - d₀ x⟫) +
                  ⟪u₁ x - u₀ x, u₁ x⟫) +
                dt * ⟪convectVec u₀ u₁ x, u₁ x⟫) +
              dt * ν * ⟪-laplacianVec u₁ x, u₁ x⟫) +
            dt * ⟪gradScalar p₁ x, u₁ x⟫) +
          (lam / γ) * dt * (⟪gradVecTransposeMul d₀ ξ x, u₁ x⟫ -
            ⟪convectVec u₁ d₀ x, ξ x⟫))) =
        (∫ x in Ω, (((((((lam / γ) * dt * ‖ξ x‖ ^ 2 +
                      lam * ⟪-laplacianVec d₁ x, d₁ x - d₀ x⟫) +
                    lam * ⟪glPenaltyForceEuler ε (d₁ x) (d₀ x), d₁ x - d₀ x⟫) +
                  ⟪u₁ x - u₀ x, u₁ x⟫) +
                dt * ⟪convectVec u₀ u₁ x, u₁ x⟫) +
              dt * ν * ⟪-laplacianVec u₁ x, u₁ x⟫) +
            dt * ⟪gradScalar p₁ x, u₁ x⟫)) +
          ∫ x in Ω, (lam / γ) * dt * (⟪gradVecTransposeMul d₀ ξ x, u₁ x⟫ -
            ⟪convectVec u₁ d₀ x, ξ x⟫) :=
      integral_add h6 (hint_adj.const_mul ((lam / γ) * dt))
    rw [hint_tot, hint1234567, hint123456, hint12345, hint1234, hint123, hint12,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hint0
    have hadj_int :
        ∫ x in Ω, (⟪gradVecTransposeMul d₀ ξ x, u₁ x⟫ - ⟪convectVec u₁ d₀ x, ξ x⟫) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ by
        simp [inner_convectVec_eq_inner_gradVecTransposeMul, real_inner_comm]
    rw [hadj_int, mul_zero, add_zero] at hint0
    simp only [← l2NormSqVec_def, ← l2InnerVec_def] at hint0
    rw [hd_lap, hu_conv, hu_lap, hp_grad] at hint0
    linarith
  have hu_id := l2InnerVec_sub_self Ω hint_u1 hint_u0 hint_u10
  have hd_id :
      l2InnerMat Ω (gradVec d₁) (fun x i j ↦ gradVec d₁ x i j - gradVec d₀ x i j) =
        (1 / 2 : ℝ) * (l2NormSqMat Ω (gradVec d₁) - l2NormSqMat Ω (gradVec d₀) +
          l2NormSqMat Ω (fun x i j ↦ gradVec d₁ x i j - gradVec d₀ x i j)) := by
    have hpt : ∀ x,
        (∑ i : Fin d, ∑ j : Fin d, gradVec d₁ x i j * (gradVec d₁ x i j - gradVec d₀ x i j)) =
        (1 / 2 : ℝ) * ((∑ i, ∑ j, gradVec d₁ x i j ^ 2) -
          (∑ i, ∑ j, gradVec d₀ x i j ^ 2) +
          (∑ i, ∑ j, (gradVec d₁ x i j - gradVec d₀ x i j) ^ 2)) := by
      intro x
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    simp only [l2InnerMat_def, l2NormSqMat_def, hpt]
    have hsub_int :
        (∫ x in Ω, ((∑ i, ∑ j, gradVec d₁ x i j ^ 2) - ∑ i, ∑ j, gradVec d₀ x i j ^ 2)) =
          (∫ x in Ω, ∑ i, ∑ j, gradVec d₁ x i j ^ 2) -
            (∫ x in Ω, ∑ i, ∑ j, gradVec d₀ x i j ^ 2) :=
      integral_sub hint_gd1 hint_gd0
    have hadd_int :
        (∫ x in Ω, (((∑ i, ∑ j, gradVec d₁ x i j ^ 2) - ∑ i, ∑ j, gradVec d₀ x i j ^ 2) +
            ∑ i, ∑ j, (gradVec d₁ x i j - gradVec d₀ x i j) ^ 2)) =
          (∫ x in Ω, ((∑ i, ∑ j, gradVec d₁ x i j ^ 2) - ∑ i, ∑ j, gradVec d₀ x i j ^ 2)) +
            (∫ x in Ω, ∑ i, ∑ j, (gradVec d₁ x i j - gradVec d₀ x i j) ^ 2) :=
      integral_add (hint_gd1.sub hint_gd0) hint_gd10
    rw [integral_const_mul, hadd_int, hsub_int]
  have hp_id := firstStep_penalty_identity Ω lam ε d₁ d₀ hint_F₁ hint_F₀ hint_diff_sq hint_step_sq
  have hnonneg1 : 0 ≤ (lam / γ) * dt * l2NormSqVec Ω ξ :=
    mul_nonneg (mul_nonneg (div_nonneg hlam.le hγ.le) hdt.le) (l2NormSqVec_nonneg Ω ξ)
  have hnonneg2 : 0 ≤ (lam / (4 * ε ^ 2)) * (∫ x in Ω, (‖d₁ x‖ ^ 2 - ‖d₀ x‖ ^ 2) ^ 2) :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [hu_id, hd_id, hp_id] at hcombined
  simp only [penalizedEnergy, kineticEnergy, elasticEnergy, penaltyEnergy]
  linarith

end FirstStepRemark

end Papers.arxiv_2503_19424
