module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Diemen Delgado-Cano, Erick Kracht, Urban Fasel, and Benjamin Herrmann, "SINDy on slow manifolds",
arXiv:2507.00747v1 (2025-07-01), https://arxiv.org/abs/2507.00747. Original paper copyright (c)
2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Autoencoder Latent-Dynamics Chain-Rule Witness and Repaired Statement

Compiling counterexample on a smooth diffeomorphism together with the repaired chain-rule theorem
for Section 2.1, Eq. `\eqref{autoencoder}` (line 118) of Delgado-Cano, Kracht, Fasel, and
Herrmann, *SINDy on slow manifolds* (`arXiv:2507.00747v1`).

## Main declarations

- `scalarCubicShift`, `scalarCubicShiftHomeo`, `cubicAutoencoderE`, `cubicAutoencoderD`,
  `cubicAutoencoderFtilde`, `cubicAutoencoderTrajectory`, `hasDerivAt_cubicAutoencoder_comp`,
  `cubicAutoencoder_naive_rhs_eq`, `not_hasDerivAt_autoencoder_naive`,
  `exists_autoencoder_diffeo_not_hasDerivAt_naive`, `hasDerivAt_autoencoder_repaired`,
  `hasDerivAt_autoencoder_linear`.

## Source correspondence

- `manuscript_arxiv.tex`, Section 2.1, Eq. `\eqref{autoencoder}`,
  line 118.
-/

@[expose] public section

namespace Papers.arxiv_2507_00747

open scoped ContDiff

section Erratum1

/-! ### Erratum 1: Nonlinear autoencoder latent dynamics -/

/-- The scalar cubic shift $x \mapsto x + x^3$ on $\mathbb{R}$. -/
def scalarCubicShift (x : ℝ) : ℝ :=
  x + x ^ 3

/-- Definitional unfolding of `scalarCubicShift`. -/
theorem scalarCubicShift_def (x : ℝ) : scalarCubicShift x = x + x ^ 3 :=
  rfl

@[simp, grind =]
theorem scalarCubicShift_apply (x : ℝ) : scalarCubicShift x = x + x ^ 3 :=
  rfl

/-- Evaluation of `scalarCubicShift` at `0`. -/
theorem scalarCubicShift_zero : scalarCubicShift 0 = 0 := by
  simp [scalarCubicShift]

/-- The scalar cubic shift is $C^\infty$-smooth on $\mathbb{R}$. -/
theorem contDiff_scalarCubicShift : ContDiff ℝ ∞ scalarCubicShift := by
  change ContDiff ℝ ∞ (fun x : ℝ ↦ x + x ^ 3)
  fun_prop

/-- Derivative of `scalarCubicShift` at `x`: $(x + x^3)' = 1 + 3x^2$. -/
theorem hasDerivAt_scalarCubicShift (x : ℝ) :
    HasDerivAt scalarCubicShift (1 + 3 * x ^ 2) x := by
  have hx : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
  have hx3 : HasDerivAt (fun t : ℝ ↦ t ^ 3) ((3 : ℕ) * x ^ (3 - 1)) x :=
    hasDerivAt_pow 3 x
  have hsum : HasDerivAt (fun t : ℝ ↦ t + t ^ 3) (1 + 3 * x ^ 2) x :=
    hx.fun_add (by convert hx3 using 2)
  exact hsum

/-- The scalar cubic shift is strictly monotone on $\mathbb{R}$. -/
theorem strictMono_scalarCubicShift : StrictMono scalarCubicShift := by
  refine strictMono_of_deriv_pos ?_
  intro x
  rw [(hasDerivAt_scalarCubicShift x).deriv]
  positivity

/-- The scalar cubic shift is surjective on $\mathbb{R}$ by the intermediate value theorem. -/
theorem surjective_scalarCubicShift : Function.Surjective scalarCubicShift := by
  intro y
  let M : ℝ := |y| + 1
  have hM0 : 0 ≤ M := by positivity
  have hle : -M ≤ M := by linarith
  have hcont : ContinuousOn scalarCubicShift (Set.Icc (-M) M) :=
    contDiff_scalarCubicShift.continuous.continuousOn
  have hlo : scalarCubicShift (-M) ≤ y := by
    have hM3 : 0 ≤ M ^ 3 := pow_nonneg hM0 3
    have hyM : -M ≤ y := by
      have h1 : -|y| ≤ y := neg_abs_le y
      linarith
    simp only [scalarCubicShift_apply]
    have hneg : (-M) ^ 3 = -(M ^ 3) := by ring
    linarith
  have hhi : y ≤ scalarCubicShift M := by
    have hM3 : 0 ≤ M ^ 3 := pow_nonneg hM0 3
    have hyM : y ≤ M := by
      have h1 : y ≤ |y| := le_abs_self y
      linarith
    simp only [scalarCubicShift_apply]
    linarith
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hle hcont ⟨hlo, hhi⟩
  exact ⟨x, hx⟩

/-- Homeomorphism $\mathbb{R} \simeq_t \mathbb{R}$ induced by `scalarCubicShift`. -/
noncomputable def scalarCubicShiftHomeo : ℝ ≃ₜ ℝ :=
  (strictMono_scalarCubicShift.orderIsoOfSurjective scalarCubicShift
    surjective_scalarCubicShift).toHomeomorph

@[simp, grind =]
theorem scalarCubicShiftHomeo_apply (x : ℝ) :
    scalarCubicShiftHomeo x = scalarCubicShift x :=
  rfl

@[simp]
theorem scalarCubicShiftHomeo_symm_zero : scalarCubicShiftHomeo.symm 0 = 0 := by
  apply scalarCubicShiftHomeo.injective
  simp

/-- The inverse of `scalarCubicShiftHomeo` is $C^\infty$-smooth on $\mathbb{R}$. -/
theorem contDiff_scalarCubicShift_symm :
    ContDiff ℝ ∞ (scalarCubicShiftHomeo.symm : ℝ → ℝ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  set x : ℝ := scalarCubicShiftHomeo.symm z
  have hx_eq : scalarCubicShift x = z := scalarCubicShiftHomeo.apply_symm_apply z
  let c : ℝ := 1 + 3 * x ^ 2
  have hc : c ≠ 0 := by positivity
  let f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc)
  have hf' : HasFDerivAt scalarCubicShift (f' : ℝ →L[ℝ] ℝ) x := by
    have hd := (hasDerivAt_scalarCubicShift x).hasFDerivAt
    convert hd using 1
    apply ContinuousLinearMap.ext_ring
    simp [f', c]
  have hcont : ContDiffAt ℝ ∞ scalarCubicShift x :=
    contDiff_scalarCubicShift.contDiffAt
  have hstrict : HasStrictFDerivAt scalarCubicShift (f' : ℝ →L[ℝ] ℝ) x :=
    hcont.hasStrictFDerivAt hf' (by simp)
  let φ := hstrict.toOpenPartialHomeomorph scalarCubicShift
  have hz_tgt : z ∈ φ.target := by
    rw [← hx_eq]
    exact hstrict.image_mem_toOpenPartialHomeomorph_target
  have hsymm : φ.symm z = x := by
    rw [← hx_eq]
    exact φ.left_inv hstrict.mem_toOpenPartialHomeomorph_source
  have hφ_symm : ContDiffAt ℝ ∞ φ.symm z := by
    refine φ.contDiffAt_symm (f₀' := f') hz_tgt ?_ ?_
    · rw [hsymm]
      exact hf'
    · rw [hsymm]
      exact hcont
  refine hφ_symm.congr_of_eventuallyEq ?_
  filter_upwards [φ.open_target.mem_nhds hz_tgt] with y hy
  apply scalarCubicShiftHomeo.injective
  rw [scalarCubicShiftHomeo.apply_symm_apply y]
  exact (φ.right_inv hy).symm

/-- Explicit $C^\infty$ nonlinear encoder $\mathcal{E}(q) = (q_0 + q_0^3)$ on `Fin 1 → ℝ`. -/
def cubicAutoencoderE (q : Fin 1 → ℝ) (_ : Fin 1) : ℝ :=
  scalarCubicShift (q 0)

/-- Definitional unfolding of `cubicAutoencoderE`. -/
theorem cubicAutoencoderE_def (q : Fin 1 → ℝ) (i : Fin 1) :
    cubicAutoencoderE q i = q 0 + (q 0) ^ 3 :=
  rfl

@[simp, grind =]
theorem cubicAutoencoderE_apply (q : Fin 1 → ℝ) (i : Fin 1) :
    cubicAutoencoderE q i = q 0 + (q 0) ^ 3 :=
  rfl

/-- Explicit continuous $C^\infty$ inverse decoder $\mathcal{D}$ for `cubicAutoencoderE`. -/
noncomputable def cubicAutoencoderD (z : Fin 1 → ℝ) (_ : Fin 1) : ℝ :=
  scalarCubicShiftHomeo.symm (z 0)

/-- Definitional unfolding of `cubicAutoencoderD`. -/
theorem cubicAutoencoderD_def (z : Fin 1 → ℝ) (i : Fin 1) :
    cubicAutoencoderD z i = scalarCubicShiftHomeo.symm (z 0) :=
  rfl

@[simp, grind =]
theorem cubicAutoencoderD_apply (z : Fin 1 → ℝ) (i : Fin 1) :
    cubicAutoencoderD z i = scalarCubicShiftHomeo.symm (z 0) :=
  rfl

@[simp]
theorem cubicAutoencoderE_zero : cubicAutoencoderE 0 = 0 := by
  ext i
  simp

@[simp]
theorem cubicAutoencoderD_zero : cubicAutoencoderD 0 = 0 := by
  ext i
  simp

/-- `cubicAutoencoderD` is a left inverse to `cubicAutoencoderE`. -/
theorem cubicAutoencoderD_leftInverse :
    Function.LeftInverse cubicAutoencoderD cubicAutoencoderE := by
  intro q
  ext i
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  have h : scalarCubicShiftHomeo.symm (scalarCubicShift (q 0)) = q 0 := by
    simpa [scalarCubicShiftHomeo_apply] using scalarCubicShiftHomeo.symm_apply_apply (q 0)
  simpa [cubicAutoencoderD, cubicAutoencoderE] using h

/-- `cubicAutoencoderD` is a right inverse to `cubicAutoencoderE`. -/
theorem cubicAutoencoderD_rightInverse :
    Function.RightInverse cubicAutoencoderD cubicAutoencoderE := by
  intro z
  ext i
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  have h : scalarCubicShift (scalarCubicShiftHomeo.symm (z 0)) = z 0 :=
    scalarCubicShiftHomeo.apply_symm_apply (z 0)
  simpa [cubicAutoencoderD, cubicAutoencoderE] using h

/-- `cubicAutoencoderE` is bijective on `Fin 1 → ℝ`. -/
theorem bijective_cubicAutoencoderE : Function.Bijective cubicAutoencoderE :=
  Function.bijective_iff_has_inverse.mpr
    ⟨cubicAutoencoderD, cubicAutoencoderD_leftInverse, cubicAutoencoderD_rightInverse⟩

/-- `cubicAutoencoderD` is bijective on `Fin 1 → ℝ`. -/
theorem bijective_cubicAutoencoderD : Function.Bijective cubicAutoencoderD :=
  Function.bijective_iff_has_inverse.mpr
    ⟨cubicAutoencoderE, cubicAutoencoderD_rightInverse, cubicAutoencoderD_leftInverse⟩

/-- `cubicAutoencoderE` is $C^\infty$-smooth on `Fin 1 → ℝ`. -/
theorem contDiff_cubicAutoencoderE : ContDiff ℝ ∞ cubicAutoencoderE := by
  refine contDiff_pi.mpr fun _ ↦ ?_
  exact contDiff_scalarCubicShift.comp (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0)

/-- `cubicAutoencoderD` is $C^\infty$-smooth on `Fin 1 → ℝ`. -/
theorem contDiff_cubicAutoencoderD : ContDiff ℝ ∞ cubicAutoencoderD := by
  refine contDiff_pi.mpr fun _ ↦ ?_
  exact contDiff_scalarCubicShift_symm.comp (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0)

/-- `cubicAutoencoderD` is continuous on `Fin 1 → ℝ`. -/
theorem continuous_cubicAutoencoderD : Continuous cubicAutoencoderD :=
  contDiff_cubicAutoencoderD.continuous

/-- Constant full-state vector field $\tilde{F}(q) = 1$ on `Fin 1 → ℝ`. -/
def cubicAutoencoderFtilde (_ : Fin 1 → ℝ) (_ : Fin 1) : ℝ :=
  1

@[simp, grind =]
theorem cubicAutoencoderFtilde_apply (q : Fin 1 → ℝ) (i : Fin 1) :
    cubicAutoencoderFtilde q i = 1 :=
  rfl

/-- Trajectory $q(t) = (1 + t)$ solving $\dot{q} = \tilde{F}(q)$ on `Fin 1 → ℝ`. -/
def cubicAutoencoderTrajectory (t : ℝ) (_ : Fin 1) : ℝ :=
  1 + t

@[simp, grind =]
theorem cubicAutoencoderTrajectory_apply (t : ℝ) (i : Fin 1) :
    cubicAutoencoderTrajectory t i = 1 + t :=
  rfl

/-- `cubicAutoencoderTrajectory` solves $\dot{q}(t) = \tilde{F}(q(t))$ for all $t \in \mathbb{R}$.
-/
theorem hasDerivAt_cubicAutoencoderTrajectory (t : ℝ) :
    HasDerivAt cubicAutoencoderTrajectory
      (cubicAutoencoderFtilde (cubicAutoencoderTrajectory t)) t := by
  rw [hasDerivAt_pi]
  intro i
  simpa [cubicAutoencoderTrajectory, cubicAutoencoderFtilde] using
    (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)

/-- At $t = 0$, the encoded trajectory $t \mapsto \mathcal{E}(q(t))$ has time derivative `4`. -/
theorem hasDerivAt_cubicAutoencoder_comp :
    HasDerivAt (cubicAutoencoderE ∘ cubicAutoencoderTrajectory) (fun _ ↦ 4) 0 := by
  rw [hasDerivAt_pi]
  intro i
  have hq : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hasDerivAt_id 0)
  have hcomp := (hasDerivAt_scalarCubicShift (1 + 0)).comp (0 : ℝ) hq
  have heval : (1 + 3 * (1 + (0 : ℝ)) ^ 2) * 1 = 4 := by norm_num
  rw [heval] at hcomp
  exact hcomp

/-- At $t = 0$, the naive formula $\mathcal{E}(\tilde{F}(\mathcal{D}(\mathcal{E}(q(0)))))$
evaluates to `2`. -/
theorem cubicAutoencoder_naive_rhs_eq :
    cubicAutoencoderE
      (cubicAutoencoderFtilde (cubicAutoencoderD (cubicAutoencoderE
        (cubicAutoencoderTrajectory 0)))) =
      fun _ ↦ 2 := by
  ext i
  simp [cubicAutoencoderE, cubicAutoencoderFtilde, scalarCubicShift]
  norm_num

/-- Counterexample refuting the naive nonlinear autoencoder latent dynamics formula
$\dot{z} = \mathcal{E}(\tilde{F}(\mathcal{D}(z)))$ at $t = 0$. -/
theorem not_hasDerivAt_autoencoder_naive :
    ¬ HasDerivAt (cubicAutoencoderE ∘ cubicAutoencoderTrajectory)
      (cubicAutoencoderE
        (cubicAutoencoderFtilde (cubicAutoencoderD (cubicAutoencoderE
          (cubicAutoencoderTrajectory 0))))) 0 := by
  intro hnaive
  have heq := hasDerivAt_cubicAutoencoder_comp.unique hnaive
  rw [cubicAutoencoder_naive_rhs_eq] at heq
  have hval := congrFun heq 0
  norm_num at hval

/-- Existential witness that there exists an origin-preserving $C^\infty$ diffeomorphism autoencoder
$(E, D)$ on $\mathbb{R}^1$ and a trajectory solving $\dot{q} = \tilde{F}(q)$ for which the naive
formula $\dot{z} = E(\tilde{F}(D(z)))$ fails at $t = 0$. -/
theorem exists_autoencoder_diffeo_not_hasDerivAt_naive :
    ∃ (E D : (Fin 1 → ℝ) → (Fin 1 → ℝ)) (Ftilde : (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (q : ℝ → (Fin 1 → ℝ)),
      ContDiff ℝ ∞ E ∧ ContDiff ℝ ∞ D ∧ E 0 = 0 ∧ D 0 = 0 ∧
      Function.LeftInverse D E ∧ Function.RightInverse D E ∧
      (∀ t, HasDerivAt q (Ftilde (q t)) t) ∧
      ¬ HasDerivAt (E ∘ q) (E (Ftilde (D (E (q 0))))) 0 :=
  ⟨cubicAutoencoderE, cubicAutoencoderD, cubicAutoencoderFtilde, cubicAutoencoderTrajectory,
    contDiff_cubicAutoencoderE, contDiff_cubicAutoencoderD,
    cubicAutoencoderE_zero, cubicAutoencoderD_zero,
    cubicAutoencoderD_leftInverse, cubicAutoencoderD_rightInverse,
    hasDerivAt_cubicAutoencoderTrajectory, not_hasDerivAt_autoencoder_naive⟩

/-- Repaired latent dynamics formula for a differentiable autoencoder on real normed spaces: by the
chain rule,
$\frac{d}{dt}\mathcal{E}(q(t)) = D\mathcal{E}(q(t))[\tilde{F}(\mathcal{D}(\mathcal{E}(q(t))))]$.
-/
theorem hasDerivAt_autoencoder_repaired
    {E_q E_z : Type*} [NormedAddCommGroup E_q] [NormedSpace ℝ E_q]
    [NormedAddCommGroup E_z] [NormedSpace ℝ E_z]
    {E : E_q → E_z} {D : E_z → E_q}
    {Ftilde : E_q → E_q} {q : ℝ → E_q}
    {dE : E_q →L[ℝ] E_z} {t : ℝ}
    (hE : HasFDerivAt E dE (q t)) (hDE : D (E (q t)) = q t)
    (hq : HasDerivAt q (Ftilde (q t)) t) :
    HasDerivAt (E ∘ q) (dE (Ftilde (D (E (q t))))) t := by
  rw [hDE]
  exact hE.comp_hasDerivAt t hq

/-- When the encoder is a continuous linear map $L$, its Fréchet derivative equals $L$, recovering
the linear Petrov–Galerkin latent dynamics formula $\dot{z} = L(\tilde{F}(D(L(q))))$. -/
theorem hasDerivAt_autoencoder_linear
    {E_q E_z : Type*} [NormedAddCommGroup E_q] [NormedSpace ℝ E_q]
    [NormedAddCommGroup E_z] [NormedSpace ℝ E_z]
    (L : E_q →L[ℝ] E_z) {D : E_z → E_q}
    {Ftilde : E_q → E_q} {q : ℝ → E_q} {t : ℝ}
    (hDE : D (L (q t)) = q t) (hq : HasDerivAt q (Ftilde (q t)) t) :
    HasDerivAt (L ∘ q) (L (Ftilde (D (L (q t))))) t :=
  hasDerivAt_autoencoder_repaired L.hasFDerivAt hDE hq

end Erratum1

end Papers.arxiv_2507_00747
