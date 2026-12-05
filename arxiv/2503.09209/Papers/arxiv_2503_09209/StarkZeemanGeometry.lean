module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Urs Frauenfelder, "Periodic orbits in
   time-dependent planar Stark-Zeeman systems", arXiv:2503.09209v1,
   https://arxiv.org/abs/2503.09209v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Papers.arxiv_2503_09209.LoopSpaces

import PaperLib.Analysis.SeveralComplexVariablesDbar.LeviProblem
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Stark-Zeeman Potentials, Magnetic Exactness, and Twisted Symplectic Forms

This module formalizes the geometric and analytic data of planar time-dependent Stark-Zeeman
systems from Section 2 of Urs Frauenfelder, *Periodic orbits in time-dependent planar Stark-Zeeman
systems* (`arXiv:2503.09209v1`), under standard Lean axioms.

It introduces the punctured domain $\mathfrak{Q} = \mathfrak{Q}_0 \setminus \{0\}$, smooth
time-periodic electric potentials $E$, the Stark-Zeeman potential $V_t(q) = E_t(q) - |q|^{-1}$
and Hamiltonian $H_t(q, p) = \frac{1}{2}|p|^2 + V_t(q)$, planar complex gradients $\nabla f$,
magnetic two-forms $\sigma = B\,dq_1 \wedge dq_2$ with global exactness $\sigma = dA$ on
arbitrary open subsets $\mathfrak{Q}_0 \subseteq \mathbb{C}$, the Liouville and twisted Liouville
`1`-forms $\lambda_A$, and the twisted symplectic `2`-form $\omega_\sigma = d\lambda_A$.

## Main declarations

* `Papers.arxiv_2503_09209.puncturedDomain`: $\mathfrak{Q} = \mathfrak{Q}_0 \setminus \{0\}$.
* `Papers.arxiv_2503_09209.IsSmoothElectricPotential`,
  `Papers.arxiv_2503_09209.electricPotentialAt`,
  `Papers.arxiv_2503_09209.starkZeemanPotential`,
  `Papers.arxiv_2503_09209.starkZeemanHamiltonian`: potentials and Hamiltonian.
* `Papers.arxiv_2503_09209.complexGrad`, `Papers.arxiv_2503_09209.conjComplexGrad`,
  `Papers.arxiv_2503_09209.complexGrad_starkZeemanPotential`: complex gradient calculus.
* `Papers.arxiv_2503_09209.complexVolumeForm`, `Papers.arxiv_2503_09209.magneticTwoForm`,
  `Papers.arxiv_2503_09209.oneFormRot`,
  `Papers.arxiv_2503_09209.exists_magneticPotential_of_isOpen`: planar forms and exactness.
* `Papers.arxiv_2503_09209.liouvilleOneForm`,
  `Papers.arxiv_2503_09209.standardSymplecticTwoForm`,
  `Papers.arxiv_2503_09209.twistedLiouvilleOneForm`,
  `Papers.arxiv_2503_09209.twistedSymplecticTwoForm`,
  `Papers.arxiv_2503_09209.extDeriv_twistedLiouvilleOneForm`: twisted cotangent symplectic
  geometry.

## Source correspondence

* Section 2 (`\label{stark}`, lines 73–110 and 131): `puncturedDomain`,
  `IsSmoothElectricPotential`, `electricPotentialAt`, `starkZeemanPotential`,
  `starkZeemanHamiltonian`, `complexGrad`, `complexGrad_starkZeemanPotential`,
  `complexVolumeForm`, `magneticTwoForm`, `oneFormRot`, `exists_magneticPotential_of_isOpen`,
  `liouvilleOneForm`, `standardSymplecticTwoForm`, `twistedLiouvilleOneForm`,
  `twistedSymplecticTwoForm`, and `extDeriv_twistedLiouvilleOneForm`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex ComplexConjugate Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Interval Manifold

namespace Papers.arxiv_2503_09209

/-- The punctured configuration domain $\mathfrak{Q} = \mathfrak{Q}_0 \setminus \{0\}$. -/
def puncturedDomain (Q₀ : Set ℂ) : Set ℂ :=
  Q₀ \ {0}

/-- Defining formula for `puncturedDomain`. -/
theorem puncturedDomain_def (Q₀ : Set ℂ) : puncturedDomain Q₀ = Q₀ \ {0} := rfl

@[simp, grind =]
theorem mem_puncturedDomain_iff {Q₀ : Set ℂ} {q : ℂ} :
    q ∈ puncturedDomain Q₀ ↔ q ∈ Q₀ ∧ q ≠ 0 := by
  simp [puncturedDomain_def]

theorem puncturedDomain_subset (Q₀ : Set ℂ) : puncturedDomain Q₀ ⊆ Q₀ :=
  sdiff_subset

theorem isOpen_puncturedDomain {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀) :
    IsOpen (puncturedDomain Q₀) :=
  hQ₀.sdiff isClosed_singleton

/-- Smoothness of a time-periodic electric potential $E : \mathfrak{Q}_0 \times S^1 \to \mathbb{R}$
on `Q₀ ×ˢ univ`. -/
def IsSmoothElectricPotential (Q₀ : Set ℂ) (E : ℂ → UnitAddCircle → ℝ) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ) ∞ (uncurry E) (Q₀ ×ˢ univ)

/-- Defining formula for `IsSmoothElectricPotential`. -/
theorem isSmoothElectricPotential_def (Q₀ : Set ℂ) (E : ℂ → UnitAddCircle → ℝ) :
    IsSmoothElectricPotential Q₀ E =
      ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ) ∞ (uncurry E) (Q₀ ×ˢ univ) := rfl

/-- On an open domain `Q₀ ⊆ ℂ`, manifold smoothness of `E : ℂ → UnitAddCircle → ℝ` on
`Q₀ ×ˢ univ` is equivalent to `ContDiffOn ℝ ∞` of the lifted map `(q, t) ↦ E q t` on
`Q₀ ×ˢ univ`. -/
theorem isSmoothElectricPotential_iff_contDiffOn {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    (E : ℂ → UnitAddCircle → ℝ) :
    IsSmoothElectricPotential Q₀ E ↔
      ContDiffOn ℝ ∞ (fun p : ℂ × ℝ ↦ E p.1 p.2) (Q₀ ×ˢ univ) := by
  rw [isSmoothElectricPotential_def, ← contMDiffOn_iff_contDiffOn]
  have hopen_c : IsOpen (Q₀ ×ˢ (univ : Set UnitAddCircle)) := hQ₀.prod isOpen_univ
  have hopen_r : IsOpen (Q₀ ×ˢ (univ : Set ℝ)) := hQ₀.prod isOpen_univ
  constructor
  · intro hE p hp
    have hp' : (p.1, (p.2 : UnitAddCircle)) ∈ Q₀ ×ˢ (univ : Set UnitAddCircle) := ⟨hp.1, trivial⟩
    have hAt : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ) ∞ (uncurry E)
        (p.1, (p.2 : UnitAddCircle)) :=
      (hE _ hp').contMDiffAt (hopen_c.mem_nhds hp')
    have hfst : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ) ∞ (fun q : ℂ × ℝ ↦ q.1) p :=
      contDiff_fst.contMDiff.contMDiffAt
    have hsnd : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ) ∞ (fun q : ℂ × ℝ ↦ (q.2 : UnitAddCircle)) p :=
      (AddCircle.contMDiff_coe (1 : ℝ) ∞).contMDiffAt.comp p contDiff_snd.contMDiff.contMDiffAt
    exact (hAt.comp p (hfst.prodMk hsnd)).contMDiffWithinAt
  · intro hE p hp
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective p.2
    have hpt : (p.1, t) ∈ Q₀ ×ˢ (univ : Set ℝ) := ⟨hp.1, trivial⟩
    have hAt_r : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun q : ℂ × ℝ ↦ E q.1 q.2) (p.1, t) :=
      (hE _ hpt).contMDiffAt (hopen_r.mem_nhds hpt)
    have hpair : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) ∞ (fun q : ℂ × ℝ ↦ q) :=
      contMDiff_fst.prodMk_space contMDiff_snd
    have hAt_prod : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (uncurry E ∘ Prod.map id ((↑) : ℝ → UnitAddCircle)) (p.1, t) := by
      change ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        ((fun q : ℂ × ℝ ↦ E q.1 q.2) ∘ fun q : ℂ × ℝ ↦ q) (p.1, t)
      exact hAt_r.comp (p.1, t) hpair.contMDiffAt
    have hAt_c : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ) ∞ (uncurry E)
        (p.1, (t : UnitAddCircle)) :=
      ((AddCircle.isLocalDiffeomorph_coe (1 : ℝ) ∞ t).contMDiffAt_comp_prodMap_iff le_rfl).mp
        hAt_prod
    rw [ht, Prod.mk.eta] at hAt_c
    exact hAt_c.contMDiffWithinAt

theorem IsSmoothElectricPotential.contDiffOn_at {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E) (t : UnitAddCircle) :
    ContDiffOn ℝ ∞ (fun q : ℂ ↦ E q t) Q₀ := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
  have hl := (isSmoothElectricPotential_iff_contDiffOn hQ₀ E).mp hE
  exact hl.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun q hq ↦ ⟨hq, trivial⟩

/-- The electric potential $E_t(q) = E(q, t)$ at fixed time $t \in S^1$. -/
def electricPotentialAt (E : ℂ → UnitAddCircle → ℝ) (t : UnitAddCircle) (q : ℂ) : ℝ :=
  E q t

/-- Defining formula for `electricPotentialAt`. -/
@[simp, grind =]
theorem electricPotentialAt_apply (E : ℂ → UnitAddCircle → ℝ) (t : UnitAddCircle) (q : ℂ) :
    electricPotentialAt E t q = E q t := rfl

/-- The time-dependent Stark-Zeeman potential $V_t(q) = E_t(q) - |q|^{-1}$. -/
noncomputable def starkZeemanPotential (E : ℂ → UnitAddCircle → ℝ) (t : UnitAddCircle)
    (q : ℂ) : ℝ :=
  E q t - ‖q‖⁻¹

/-- Defining formula for `starkZeemanPotential`. -/
theorem starkZeemanPotential_def (E : ℂ → UnitAddCircle → ℝ) (t : UnitAddCircle) (q : ℂ) :
    starkZeemanPotential E t q = E q t - ‖q‖⁻¹ := rfl

@[simp, grind =]
theorem starkZeemanPotential_apply (E : ℂ → UnitAddCircle → ℝ) (t : UnitAddCircle) (q : ℂ) :
    starkZeemanPotential E t q = E q t - ‖q‖⁻¹ := rfl

/-- The time-dependent Stark-Zeeman Hamiltonian $H_t(q, p) = \frac{1}{2}|p|^2 + V_t(q)$ on
$T^*\mathfrak{Q} \subseteq \mathbb{C} \times \mathbb{C}$. -/
noncomputable def starkZeemanHamiltonian (E : ℂ → UnitAddCircle → ℝ) (t : UnitAddCircle)
    (x : ℂ × ℂ) : ℝ :=
  ‖x.2‖ ^ 2 / 2 + starkZeemanPotential E t x.1

/-- Defining formula for `starkZeemanHamiltonian`. -/
theorem starkZeemanHamiltonian_def (E : ℂ → UnitAddCircle → ℝ) (t : UnitAddCircle)
    (x : ℂ × ℂ) :
    starkZeemanHamiltonian E t x = ‖x.2‖ ^ 2 / 2 + starkZeemanPotential E t x.1 := rfl

/-- Time derivative $\dot{E}_t(q) = \frac{\partial}{\partial t} E(q, t)$ of the electric
potential. -/
noncomputable def timeDerivElectric (E : ℂ → UnitAddCircle → ℝ) (t : ℝ) (q : ℂ) : ℝ :=
  deriv (fun s : ℝ ↦ E q (s : UnitAddCircle)) t

/-- Defining formula for `timeDerivElectric`. -/
theorem timeDerivElectric_def (E : ℂ → UnitAddCircle → ℝ) (t : ℝ) (q : ℂ) :
    timeDerivElectric E t q = deriv (fun s : ℝ ↦ E q (s : UnitAddCircle)) t := rfl

/-- `timeDerivElectric E t q` is `1`-periodic in `t`. -/
theorem periodic_timeDerivElectric (E : ℂ → UnitAddCircle → ℝ) (q : ℂ) :
    Periodic (fun t : ℝ ↦ timeDerivElectric E t q) 1 := by
  intro t
  simp only [timeDerivElectric_def]
  have hper : Periodic (fun s : ℝ ↦ E q (s : UnitAddCircle)) 1 := fun _ ↦ by simp
  have hcomp : (fun s : ℝ ↦ E q ((s + 1 : ℝ) : UnitAddCircle)) =
      fun s : ℝ ↦ E q (s : UnitAddCircle) := funext hper
  have hd : deriv (fun s : ℝ ↦ E q ((s + 1 : ℝ) : UnitAddCircle)) t =
      deriv (fun s : ℝ ↦ E q (s : UnitAddCircle)) (t + 1) :=
    deriv_comp_add_const (fun s : ℝ ↦ E q (s : UnitAddCircle)) 1 t
  rw [← hd, hcomp]

/-- The complex gradient $\nabla f(q) = \frac{\partial f}{\partial q_1}(q) +
i \frac{\partial f}{\partial q_2}(q)$ of a real-valued function $f : \mathbb{C} \to \mathbb{R}$. -/
noncomputable def complexGrad (f : ℂ → ℝ) (q : ℂ) : ℂ :=
  fderiv ℝ f q 1 + I * fderiv ℝ f q I

/-- Defining formula for `complexGrad`. -/
theorem complexGrad_def (f : ℂ → ℝ) (q : ℂ) :
    complexGrad f q = fderiv ℝ f q 1 + I * fderiv ℝ f q I := rfl

@[simp]
theorem complexGrad_re (f : ℂ → ℝ) (q : ℂ) :
    (complexGrad f q).re = fderiv ℝ f q 1 := by
  simp [complexGrad_def]

@[simp]
theorem complexGrad_im (f : ℂ → ℝ) (q : ℂ) :
    (complexGrad f q).im = fderiv ℝ f q I := by
  simp [complexGrad_def]

/-- The conjugate complex gradient $\bar{\nabla} f(q) = \overline{\nabla f(q)} =
\frac{\partial f}{\partial q_1}(q) - i \frac{\partial f}{\partial q_2}(q)$. -/
noncomputable def conjComplexGrad (f : ℂ → ℝ) (q : ℂ) : ℂ :=
  conj (complexGrad f q)

/-- Defining formula for `conjComplexGrad`. -/
theorem conjComplexGrad_def (f : ℂ → ℝ) (q : ℂ) :
    conjComplexGrad f q = conj (complexGrad f q) := rfl

/-- Riesz representation of the real Fréchet derivative via the complex gradient:
$\mathrm{Re}(\bar{\nabla} f(q)\, v) = df(q)(v)$ and
$\mathrm{Re}(v\,\overline{\nabla f(q)}) = df(q)(v)$. -/
theorem re_conjComplexGrad_mul (f : ℂ → ℝ) (q v : ℂ) :
    (conjComplexGrad f q * v).re = fderiv ℝ f q v := by
  have hv : v = v.re • (1 : ℂ) + v.im • I := by
    apply Complex.ext <;> simp
  conv_rhs => rw [hv, map_add, map_smul, map_smul]
  simp only [conjComplexGrad_def, mul_re, conj_re, conj_im, complexGrad_re, complexGrad_im,
    smul_eq_mul]
  ring

theorem re_mul_conj_complexGrad (f : ℂ → ℝ) (q v : ℂ) :
    (v * conj (complexGrad f q)).re = fderiv ℝ f q v := by
  rw [mul_comm, ← conjComplexGrad_def, re_conjComplexGrad_mul]

theorem complexGrad_add {f g : ℂ → ℝ} {q : ℂ}
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) :
    complexGrad (f + g) q = complexGrad f q + complexGrad g q := by
  simp only [complexGrad_def, fderiv_add hf hg, add_apply, ofReal_add]
  ring

theorem complexGrad_sub {f g : ℂ → ℝ} {q : ℂ}
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) :
    complexGrad (f - g) q = complexGrad f q - complexGrad g q := by
  simp only [complexGrad_def, fderiv_sub hf hg, sub_apply, ofReal_sub]
  ring

lemma hasFDerivAt_inv_norm {q : ℂ} (hq : q ≠ 0) :
    HasFDerivAt (fun z : ℂ ↦ ‖z‖⁻¹) (-(‖q‖ ^ 3)⁻¹ • innerSL ℝ q) q := by
  have hsq_pos : 0 < ‖q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hq)
  have hd_norm : HasFDerivAt (fun z : ℂ ↦ ‖z‖) (‖q‖⁻¹ • innerSL ℝ q) q := by
    have h := ((hasStrictFDerivAt_norm_sq q).hasFDerivAt.sqrt hsq_pos.ne')
    have heq : (fun z : ℂ ↦ √(‖z‖ ^ 2)) = fun z : ℂ ↦ ‖z‖ := by
      ext z; exact Real.sqrt_sq (norm_nonneg z)
    rw [heq, Real.sqrt_sq (norm_nonneg q)] at h
    refine h.congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, Nat.cast_ofNat, nsmul_eq_mul]
    have hnorm : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
    field_simp [hnorm]
  have hd_inv := (hasDerivAt_inv (norm_ne_zero_iff.mpr hq)).comp_hasFDerivAt q hd_norm
  refine hd_inv.congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul]
  change -(‖q‖ ^ 2)⁻¹ * (‖q‖⁻¹ * (innerSL ℝ q) v) = -(‖q‖ ^ 3)⁻¹ * (innerSL ℝ q) v
  have hnorm : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  field_simp [hnorm]

private lemma complexGrad_neg_inv_norm {q : ℂ} (hq : q ≠ 0) :
    complexGrad (fun z : ℂ ↦ -‖z‖⁻¹) q = q / (‖q‖ : ℂ) ^ 3 := by
  have hd := (hasFDerivAt_inv_norm hq).neg
  have hf : fderiv ℝ (fun z : ℂ ↦ -‖z‖⁻¹) q = (‖q‖ ^ 3)⁻¹ • innerSL ℝ q := by
    change fderiv ℝ (-fun z : ℂ ↦ ‖z‖⁻¹) q = _
    rw [hd.fderiv]
    ext v; simp
  rw [complexGrad_def, hf]
  apply Complex.ext
  · have hdiv : (q / (‖q‖ : ℂ) ^ 3).re = q.re / ‖q‖ ^ 3 := by
      rw [← ofReal_pow, div_ofReal_re]
    rw [hdiv]
    simp only [smul_apply, innerSL_apply_apply, Complex.inner, one_re, one_im,
      mul_zero, add_zero, I_re, I_im, zero_mul, sub_self, smul_eq_mul, add_re, ofReal_re,
      mul_re, ofReal_im, conj_re, conj_im]
    ring
  · have hdiv : (q / (‖q‖ : ℂ) ^ 3).im = q.im / ‖q‖ ^ 3 := by
      rw [← ofReal_pow, div_ofReal_im]
    rw [hdiv]
    simp only [smul_apply, innerSL_apply_apply, Complex.inner, I_re, I_im, mul_zero,
      smul_eq_mul, add_im, ofReal_im, mul_im, ofReal_re, zero_add, mul_re, conj_re, conj_im]
    ring

/-- Formula for the complex gradient of the Stark-Zeeman potential:
$\nabla V_t(q) = \frac{q}{|q|^3} + \nabla E_t(q)$ for $q \in \mathfrak{Q}$. -/
theorem complexGrad_starkZeemanPotential {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    (t : UnitAddCircle) {q : ℂ} (hq : q ∈ puncturedDomain Q₀) :
    complexGrad (starkZeemanPotential E t) q =
      q / (‖q‖ : ℂ) ^ 3 + complexGrad (electricPotentialAt E t) q := by
  have hqQ₀ : q ∈ Q₀ := hq.1
  have hq0 : q ≠ 0 := hq.2
  have hdE : DifferentiableAt ℝ (electricPotentialAt E t) q :=
    ((hE.contDiffOn_at hQ₀ t).contDiffAt (hQ₀.mem_nhds hqQ₀)).differentiableAt (by simp)
  have hdN : DifferentiableAt ℝ (fun z : ℂ ↦ -‖z‖⁻¹) q :=
    (hasFDerivAt_inv_norm hq0).neg.differentiableAt
  have heq : starkZeemanPotential E t = electricPotentialAt E t + fun z : ℂ ↦ -‖z‖⁻¹ := by
    ext z; simp [sub_eq_add_neg]
  rw [heq, complexGrad_add hdE hdN, complexGrad_neg_inv_norm hq0, add_comm]

/-- Standard area two-form $dq_1 \wedge dq_2$ on $\mathbb{C}$, sending $(v_0, v_1)$ to
$\mathrm{Re}(v_0)\,\mathrm{Im}(v_1) - \mathrm{Im}(v_0)\,\mathrm{Re}(v_1)$. -/
noncomputable def complexVolumeForm : ℂ → ℂ [⋀^Fin 2]→L[ℝ] ℝ :=
  fun _ ↦ AlternatingMap.mkContinuous
    { toFun v := (v 0).re * (v 1).im - (v 0).im * (v 1).re
      map_update_add' m i x y := by fin_cases i <;> simp <;> ring
      map_update_smul' m i c x := by fin_cases i <;> simp <;> ring
      map_eq_zero_of_eq' v i j hv hij := by
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · dsimp at hv ⊢; rw [hv]; ring
        · dsimp at hv ⊢; rw [hv]; ring
        · exact (hij rfl).elim }
    2 fun v ↦ by
      simp only [Fin.prod_univ_two]
      change |(v 0).re * (v 1).im - (v 0).im * (v 1).re| ≤ 2 * (‖v 0‖ * ‖v 1‖)
      have h1 : |(v 0).re * (v 1).im| ≤ ‖v 0‖ * ‖v 1‖ := by
        rw [abs_mul]
        exact mul_le_mul (abs_re_le_norm _) (abs_im_le_norm _) (abs_nonneg _) (norm_nonneg _)
      have h2 : |(v 0).im * (v 1).re| ≤ ‖v 0‖ * ‖v 1‖ := by
        rw [abs_mul]
        exact mul_le_mul (abs_im_le_norm _) (abs_re_le_norm _) (abs_nonneg _) (norm_nonneg _)
      have hsub := abs_sub ((v 0).re * (v 1).im) ((v 0).im * (v 1).re)
      linarith

@[simp, grind =]
theorem complexVolumeForm_apply (q : ℂ) (v : Fin 2 → ℂ) :
    complexVolumeForm q v = (v 0).re * (v 1).im - (v 0).im * (v 1).re := rfl

/-- The magnetic two-form $\sigma = B\,dq_1 \wedge dq_2 \in \Omega^2(\mathfrak{Q}_0)$. -/
noncomputable def magneticTwoForm (B : ℂ → ℝ) : ℂ → ℂ [⋀^Fin 2]→L[ℝ] ℝ :=
  fun q ↦ B q • complexVolumeForm q

/-- Defining formula for `magneticTwoForm`. -/
theorem magneticTwoForm_def (B : ℂ → ℝ) (q : ℂ) :
    magneticTwoForm B q = B q • complexVolumeForm q := rfl

@[simp, grind =]
theorem magneticTwoForm_apply (B : ℂ → ℝ) (q : ℂ) (v : Fin 2 → ℂ) :
    magneticTwoForm B q v = B q * ((v 0).re * (v 1).im - (v 0).im * (v 1).re) := rfl

/-- Key planar identity connecting the magnetic two-form to the Euclidean inner product:
$\sigma_q(u, v) = \mathrm{Re}((B(q)\,i\,u)\,\bar{v})$. -/
theorem magneticTwoForm_eq_re_mul_conj (B : ℂ → ℝ) (q u v : ℂ) :
    magneticTwoForm B q ![u, v] = (((B q : ℂ) * I * u) * conj v).re := by
  simp only [magneticTwoForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_re, mul_im,
    ofReal_re, ofReal_im, I_re, I_im, conj_re, conj_im]
  ring

/-- Planar curl $\mathrm{rot}\,A(q) = \frac{\partial A_2}{\partial q_1}(q) -
\frac{\partial A_1}{\partial q_2}(q)$ of a `1`-form $A = A_1\,dq_1 + A_2\,dq_2$ on $\mathbb{C}$. -/
noncomputable def oneFormRot (A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ) (q : ℂ) : ℝ :=
  fderiv ℝ (fun z ↦ A z ![I]) q 1 - fderiv ℝ (fun z ↦ A z ![1]) q I

/-- Defining formula for `oneFormRot`. -/
theorem oneFormRot_def (A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ) (q : ℂ) :
    oneFormRot A q = fderiv ℝ (fun z ↦ A z ![I]) q 1 - fderiv ℝ (fun z ↦ A z ![1]) q I := rfl

/-- Evaluation of the exterior derivative of a `1`-form $A$ on $\mathbb{C}$ in terms of
`oneFormRot`: $dA_q(v_0, v_1) = (\mathrm{rot}\,A(q))\,dq_1 \wedge dq_2(v_0, v_1)$. -/
theorem extDeriv_oneForm_eq_oneFormRot {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {q : ℂ}
    (hA : DifferentiableAt ℝ A q) :
    extDeriv A q = oneFormRot A q • complexVolumeForm q := by
  ext v
  rw [extDeriv_apply hA, Fin.sum_univ_two]
  have hr0 : Fin.removeNth (0 : Fin 2) v = ![v 1] := funext fun i ↦ by fin_cases i; rfl
  have hr1 : Fin.removeNth (1 : Fin 2) v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
  rw [hr0, hr1]
  have hfun (w : ℂ) : (fun z : ℂ ↦ A z ![w]) =
      fun z : ℂ ↦ w.re * A z ![1] + w.im * A z ![I] := by
    ext z
    have hdecomp : ![w] = update ![(0 : ℂ)] 0 (w.re • (1 : ℂ) + w.im • I) := by
      ext i; fin_cases i; apply Complex.ext <;> simp
    rw [hdecomp, (A z).map_update_add, (A z).map_update_smul, (A z).map_update_smul]
    have u1 : update ![(0 : ℂ)] 0 1 = ![(1 : ℂ)] := funext fun i ↦ by fin_cases i; rfl
    have uI : update ![(0 : ℂ)] 0 I = ![I] := funext fun i ↦ by fin_cases i; rfl
    rw [u1, uI]; simp [smul_eq_mul]
  have hd1 : DifferentiableAt ℝ (fun z ↦ A z ![1]) q :=
    DifferentiableAt.continuousAlternatingMap_apply hA fun _ ↦ differentiableAt_const _
  have hdI : DifferentiableAt ℝ (fun z ↦ A z ![I]) q :=
    DifferentiableAt.continuousAlternatingMap_apply hA fun _ ↦ differentiableAt_const _
  have hfd (w u : ℂ) : fderiv ℝ (fun z ↦ A z ![w]) q u =
      w.re * (u.re * fderiv ℝ (fun z ↦ A z ![1]) q 1 + u.im * fderiv ℝ (fun z ↦ A z ![1]) q I) +
      w.im * (u.re * fderiv ℝ (fun z ↦ A z ![I]) q 1 + u.im * fderiv ℝ (fun z ↦ A z ![I]) q I) := by
    rw [hfun w]
    have hadd := fderiv_add (hd1.const_mul w.re) (hdI.const_mul w.im)
    have hmul1 := fderiv_const_mul hd1 w.re
    have hmul2 := fderiv_const_mul hdI w.im
    have hu : u = u.re • (1 : ℂ) + u.im • I := by apply Complex.ext <;> simp
    change fderiv ℝ ((fun z ↦ w.re * A z ![1]) + (fun z ↦ w.im * A z ![I])) q u = _
    rw [hadd, hmul1, hmul2]
    conv_lhs => rw [hu]
    simp only [add_apply, smul_apply, map_add, map_smul, smul_eq_mul]
    ring
  have hev0 := hfd (v 1) (v 0)
  have hev1 := hfd (v 0) (v 1)
  change (-1 : ℤ) ^ ((0 : Fin 2) : ℕ) • fderiv ℝ (fun z ↦ A z ![v 1]) q (v 0) +
      (-1 : ℤ) ^ ((1 : Fin 2) : ℕ) • fderiv ℝ (fun z ↦ A z ![v 0]) q (v 1) =
    oneFormRot A q * complexVolumeForm q v
  rw [hev0, hev1, oneFormRot_def, complexVolumeForm_apply]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul]
  ring

/-- Equivalence between $dA = \sigma = B\,dq_1 \wedge dq_2$ and $B = \mathrm{rot}\,A$ on an open
domain `Q₀ ⊆ ℂ`. -/
theorem extDeriv_eq_magneticTwoForm_iff_oneFormRot {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {B : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Q₀) :
    (∀ q ∈ Q₀, extDeriv A q = magneticTwoForm B q) ↔
      ∀ q ∈ Q₀, oneFormRot A q = B q := by
  constructor
  · intro h q hq
    have hdA : DifferentiableAt ℝ A q :=
      (hA.contDiffAt (hQ₀.mem_nhds hq)).differentiableAt (by simp)
    have hq_eq := congrArg (fun η : ℂ [⋀^Fin 2]→L[ℝ] ℝ ↦ η ![1, I]) (h q hq)
    rw [extDeriv_oneForm_eq_oneFormRot hdA] at hq_eq
    simpa [magneticTwoForm_apply, complexVolumeForm_apply] using hq_eq
  · intro h q hq
    have hdA : DifferentiableAt ℝ A q :=
      (hA.contDiffAt (hQ₀.mem_nhds hq)).differentiableAt (by simp)
    rw [extDeriv_oneForm_eq_oneFormRot hdA, h q hq, magneticTwoForm_def]

private noncomputable def mkRealOneForm (A₁ A₂ : ℂ → ℝ) : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ :=
  fun q ↦ ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1)
    (A₁ q • Complex.reCLM + A₂ q • Complex.imCLM)

private lemma contDiffOn_mkRealOneForm {Q₀ : Set ℂ} {A₁ A₂ : ℂ → ℝ}
    (h₁ : ContDiffOn ℝ ∞ A₁ Q₀) (h₂ : ContDiffOn ℝ ∞ A₂ Q₀) :
    ContDiffOn ℝ ∞ (mkRealOneForm A₁ A₂) Q₀ := by
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) (𝕜 := ℝ) (E := ℂ) (F := ℝ) :
    (ℂ →L[ℝ] ℝ) →L[ℝ] (ℂ [⋀^Fin 1]→L[ℝ] ℝ))
  exact L.contDiff.comp_contDiffOn ((h₁.smul contDiffOn_const).add (h₂.smul contDiffOn_const))

/-- **Global exactness of magnetic two-forms on arbitrary open subsets of $\mathbb{C}$**:
every smooth magnetic field $B \in C^\infty(\mathfrak{Q}_0, \mathbb{R})$ on an open set
$\mathfrak{Q}_0 \subseteq \mathbb{C}$ admits a smooth `1`-form potential
$A \in \Omega^1(\mathfrak{Q}_0)$ with $dA = \sigma = B\,dq_1 \wedge dq_2$. Proved under standard
Lean axioms via one-dimensional $\bar{\partial}$-exactness. -/
theorem exists_magneticPotential_of_isOpen {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} (hB : ContDiffOn ℝ ∞ B Q₀) :
    ∃ A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ,
      ContDiffOn ℝ ∞ A Q₀ ∧ ∀ q ∈ Q₀, extDeriv A q = magneticTwoForm B q := by
  let Ω : Set (Fin 1 → ℂ) := {z | z 0 ∈ Q₀}
  have hΩ_open : IsOpen Ω := hQ₀.preimage (continuous_apply 0)
  have hΩ_psc : Complex.IsPseudoconvex Ω := Complex.isPseudoconvex_of_isOpen_fin_one hΩ_open
  let f : Fin 1 → (Fin 1 → ℂ) → ℂ := fun _ z ↦ (B (z 0) / 2 : ℂ)
  have hf_sm : ∀ j : Fin 1, ContDiffOn ℝ ∞ (f j) Ω := fun _ ↦ by
    have hproj : ContDiff ℝ ∞ (fun z : Fin 1 → ℂ ↦ z 0) :=
      contDiff_apply ℝ (fun _ : Fin 1 ↦ ℂ) 0
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn
      (hB.comp hproj.contDiffOn (fun _ hz ↦ hz))).div_const 2
  obtain ⟨u, hu_sm, hu_dbar⟩ :=
    Complex.exists_contDiffOn_conjWirtingerDeriv_eq_of_isPseudoconvex hΩ_psc hf_sm
      (Complex.isDelBarClosedOn_of_subsingleton f Ω)
  let w : ℂ → ℂ := fun q ↦ u (fun _ ↦ q)
  have hw_sm : ContDiffOn ℝ ∞ w Q₀ :=
    hu_sm.comp (contDiff_pi.mpr fun _ ↦ contDiff_id).contDiffOn (fun _ hq ↦ hq)
  let A₁ : ℂ → ℝ := fun q ↦ (w q).im
  let A₂ : ℂ → ℝ := fun q ↦ (w q).re
  have hA_sm : ContDiffOn ℝ ∞ (mkRealOneForm A₁ A₂) Q₀ :=
    contDiffOn_mkRealOneForm (Complex.imCLM.contDiff.comp_contDiffOn hw_sm)
      (Complex.reCLM.contDiff.comp_contDiffOn hw_sm)
  refine ⟨mkRealOneForm A₁ A₂, hA_sm, ?_⟩
  rw [extDeriv_eq_magneticTwoForm_iff_oneFormRot hQ₀ hA_sm]
  intro q hq
  have hzΩ : (fun _ : Fin 1 ↦ q) ∈ Ω := hq
  have hdbar_q := hu_dbar (fun _ ↦ q) hzΩ 0
  have hsingle : (Pi.single (0 : Fin 1) (1 : ℂ)) = fun _ : Fin 1 ↦ (1 : ℂ) := by
    ext i; fin_cases i; simp
  have hIsingle : (I • fun _ : Fin 1 ↦ (1 : ℂ)) = fun _ : Fin 1 ↦ I := by
    ext i; fin_cases i; simp
  rw [TauCeti.conjWirtingerDeriv_apply, hsingle, hIsingle] at hdbar_q
  let Lc : ℂ →L[ℝ] (Fin 1 → ℂ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℂ
  have hdu : DifferentiableAt ℝ u (fun _ : Fin 1 ↦ q) :=
    (hu_sm.contDiffAt (hΩ_open.mem_nhds hzΩ)).differentiableAt (by simp)
  have hdw_eq : fderiv ℝ w q = (fderiv ℝ u (fun _ : Fin 1 ↦ q)).comp Lc :=
    (hdu.hasFDerivAt.comp q Lc.hasFDerivAt).fderiv
  have hdw1 : fderiv ℝ w q 1 = fderiv ℝ u (fun _ : Fin 1 ↦ q) (fun _ ↦ 1) := by rw [hdw_eq]; rfl
  have hdwI : fderiv ℝ w q I = fderiv ℝ u (fun _ : Fin 1 ↦ q) (fun _ ↦ I) := by rw [hdw_eq]; rfl
  rw [← hdw1, ← hdwI] at hdbar_q
  have hdbar_re := congrArg Complex.re hdbar_q
  have heval1 : (fun z ↦ mkRealOneForm A₁ A₂ z ![1]) = A₁ := by ext z; simp [mkRealOneForm]
  have hevalI : (fun z ↦ mkRealOneForm A₁ A₂ z ![I]) = A₂ := by ext z; simp [mkRealOneForm]
  have hdw : DifferentiableAt ℝ w q := hdu.comp q Lc.differentiableAt
  have hdA₂ : fderiv ℝ A₂ q 1 = (fderiv ℝ w q 1).re := by
    change fderiv ℝ (Complex.reCLM ∘ w) q 1 = _
    rw [(Complex.reCLM.hasFDerivAt.comp q hdw.hasFDerivAt).fderiv]; rfl
  have hdA₁ : fderiv ℝ A₁ q I = (fderiv ℝ w q I).im := by
    change fderiv ℝ (Complex.imCLM ∘ w) q I = _
    rw [(Complex.imCLM.hasFDerivAt.comp q hdw.hasFDerivAt).fderiv]; rfl
  rw [oneFormRot_def, hevalI, heval1, hdA₂, hdA₁]
  dsimp [f] at hdbar_re
  have hre_rhs : ((B q : ℂ) / 2).re = B q / 2 := by
    have : (2 : ℂ) = ((2 : ℝ) : ℂ) := rfl
    rw [this, div_ofReal_re, ofReal_re]
  rw [hre_rhs] at hdbar_re
  simp only [inv_re, re_ofNat, normSq_ofNat, inv_im, im_ofNat, neg_zero, zero_div, mul_re, add_re,
    I_re, I_im, zero_mul, one_mul, zero_sub, add_im, mul_im, zero_add, sub_zero] at hdbar_re
  linarith

/-- Footpoint projection $\pi : T^*\mathbb{C} = \mathbb{C} \times \mathbb{C} \to \mathbb{C}$,
$(q, p) \mapsto q$. -/
def cotangentProj (x : ℂ × ℂ) : ℂ :=
  x.1

@[simp, grind =]
theorem cotangentProj_apply (x : ℂ × ℂ) : cotangentProj x = x.1 := rfl

/-- Pullback $f^*\alpha$ of a `1`-form $\alpha$ along a differentiable map $f : E \to F$. -/
noncomputable def pullbackOneForm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (α : F → F [⋀^Fin 1]→L[ℝ] ℝ)
    (x : E) : E [⋀^Fin 1]→L[ℝ] ℝ :=
  (α (f x)).compContinuousLinearMap (fderiv ℝ f x)

/-- Pullback $f^*\eta$ of a `2`-form $\eta$ along a differentiable map $f : E \to F$. -/
noncomputable def pullbackTwoForm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (η : F → F [⋀^Fin 2]→L[ℝ] ℝ)
    (x : E) : E [⋀^Fin 2]→L[ℝ] ℝ :=
  (η (f x)).compContinuousLinearMap (fderiv ℝ f x)

@[simp, grind =]
theorem pullbackOneForm_cotangentProj_apply (A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ)
    (x : ℂ × ℂ) (v : Fin 1 → ℂ × ℂ) :
    pullbackOneForm cotangentProj A x v = A x.1 (fun i ↦ (v i).1) := by
  have hfd : fderiv ℝ cotangentProj x = ContinuousLinearMap.fst ℝ ℂ ℂ :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).fderiv
  simp only [pullbackOneForm, cotangentProj_apply, hfd,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rfl

@[simp, grind =]
theorem pullbackTwoForm_cotangentProj_apply (σ : ℂ → ℂ [⋀^Fin 2]→L[ℝ] ℝ)
    (x : ℂ × ℂ) (v : Fin 2 → ℂ × ℂ) :
    pullbackTwoForm cotangentProj σ x v = σ x.1 (fun i ↦ (v i).1) := by
  have hfd : fderiv ℝ cotangentProj x = ContinuousLinearMap.fst ℝ ℂ ℂ :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).fderiv
  simp only [pullbackTwoForm, cotangentProj_apply, hfd,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rfl

/-- The canonical Liouville `1`-form
$\lambda = p_1\,dq_1 + p_2\,dq_2 \in \Omega^1(T^*\mathbb{C})$. -/
noncomputable def liouvilleOneForm (x : ℂ × ℂ) : (ℂ × ℂ) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (ℂ × ℂ) ℝ (0 : Fin 1)
    ((innerSL ℝ x.2).comp (ContinuousLinearMap.fst ℝ ℂ ℂ))

@[simp, grind =]
theorem liouvilleOneForm_apply (x : ℂ × ℂ) (v : Fin 1 → ℂ × ℂ) :
    liouvilleOneForm x v = x.2.re * (v 0).1.re + x.2.im * (v 0).1.im := by
  have h : liouvilleOneForm x v = ((innerSL ℝ x.2).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) (v 0) :=
    ContinuousAlternatingMap.ofSubsingleton_apply_apply ℝ (ℂ × ℂ) ℝ (0 : Fin 1) _ v
  rw [h]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', innerSL_apply_apply,
    Complex.inner, mul_re, conj_re, conj_im]
  ring

/-- The standard symplectic `2`-form $\omega = dp_1 \wedge dq_1 + dp_2 \wedge dq_2 \in
\Omega^2(T^*\mathbb{C})$. -/
noncomputable def standardSymplecticTwoForm : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ :=
  fun _ ↦ AlternatingMap.mkContinuous
    { toFun v := ((v 0).2.re * (v 1).1.re - (v 1).2.re * (v 0).1.re) +
          ((v 0).2.im * (v 1).1.im - (v 1).2.im * (v 0).1.im)
      map_update_add' m i x y := by fin_cases i <;> simp <;> ring
      map_update_smul' m i c x := by fin_cases i <;> simp <;> ring
      map_eq_zero_of_eq' v i j hv hij := by
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · dsimp at hv ⊢; rw [hv]; ring
        · dsimp at hv ⊢; rw [hv]; ring
        · exact (hij rfl).elim }
    4 fun v ↦ by
      simp only [Fin.prod_univ_two]
      change |((v 0).2.re * (v 1).1.re - (v 1).2.re * (v 0).1.re) +
          ((v 0).2.im * (v 1).1.im - (v 1).2.im * (v 0).1.im)| ≤ 4 * (‖v 0‖ * ‖v 1‖)
      have h01 : ‖(v 0).1‖ ≤ ‖v 0‖ := norm_fst_le (v 0)
      have h02 : ‖(v 0).2‖ ≤ ‖v 0‖ := norm_snd_le (v 0)
      have h11 : ‖(v 1).1‖ ≤ ‖v 1‖ := norm_fst_le (v 1)
      have h12 : ‖(v 1).2‖ ≤ ‖v 1‖ := norm_snd_le (v 1)
      have b1 : |(v 0).2.re * (v 1).1.re| ≤ ‖v 0‖ * ‖v 1‖ := by
        rw [abs_mul]
        exact mul_le_mul ((abs_re_le_norm _).trans h02) ((abs_re_le_norm _).trans h11)
          (abs_nonneg _) (norm_nonneg _)
      have b2 : |(v 1).2.re * (v 0).1.re| ≤ ‖v 0‖ * ‖v 1‖ := by
        rw [abs_mul, mul_comm]
        exact mul_le_mul ((abs_re_le_norm _).trans h01) ((abs_re_le_norm _).trans h12)
          (abs_nonneg _) (norm_nonneg _)
      have b3 : |(v 0).2.im * (v 1).1.im| ≤ ‖v 0‖ * ‖v 1‖ := by
        rw [abs_mul]
        exact mul_le_mul ((abs_im_le_norm _).trans h02) ((abs_im_le_norm _).trans h11)
          (abs_nonneg _) (norm_nonneg _)
      have b4 : |(v 1).2.im * (v 0).1.im| ≤ ‖v 0‖ * ‖v 1‖ := by
        rw [abs_mul, mul_comm]
        exact mul_le_mul ((abs_im_le_norm _).trans h01) ((abs_im_le_norm _).trans h12)
          (abs_nonneg _) (norm_nonneg _)
      have s1 := abs_add_le
        ((v 0).2.re * (v 1).1.re - (v 1).2.re * (v 0).1.re)
        ((v 0).2.im * (v 1).1.im - (v 1).2.im * (v 0).1.im)
      have s2 := abs_sub ((v 0).2.re * (v 1).1.re) ((v 1).2.re * (v 0).1.re)
      have s3 := abs_sub ((v 0).2.im * (v 1).1.im) ((v 1).2.im * (v 0).1.im)
      linarith

@[simp, grind =]
theorem standardSymplecticTwoForm_apply (x : ℂ × ℂ) (v : Fin 2 → ℂ × ℂ) :
    standardSymplecticTwoForm x v =
      ((v 0).2.re * (v 1).1.re - (v 1).2.re * (v 0).1.re) +
        ((v 0).2.im * (v 1).1.im - (v 1).2.im * (v 0).1.im) := rfl

private lemma contDiff_liouvilleOneForm : ContDiff ℝ ∞ liouvilleOneForm := by
  let L1 : (ℂ →L[ℝ] ℝ) →L[ℝ] (ℂ × ℂ →L[ℝ] ℝ) :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).precomp ℝ
  let L2 : (ℂ × ℂ →L[ℝ] ℝ) →L[ℝ] ((ℂ × ℂ) [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) (𝕜 := ℝ) (E := ℂ × ℂ) (F := ℝ) :
      (ℂ × ℂ →L[ℝ] ℝ) →L[ℝ] ((ℂ × ℂ) [⋀^Fin 1]→L[ℝ] ℝ))
  have hmap : liouvilleOneForm = fun x : ℂ × ℂ ↦ L2 (L1 (innerSL ℝ x.2)) := rfl
  rw [hmap]
  exact L2.contDiff.comp (L1.contDiff.comp ((innerSL ℝ (E := ℂ)).contDiff.comp contDiff_snd))

/-- Exterior derivative of the Liouville `1`-form is the standard symplectic `2`-form:
$d\lambda = \omega$. -/
@[simp]
theorem extDeriv_liouvilleOneForm (x : ℂ × ℂ) :
    extDeriv liouvilleOneForm x = standardSymplecticTwoForm x := by
  have hd : DifferentiableAt ℝ liouvilleOneForm x :=
    contDiff_liouvilleOneForm.contDiffAt.differentiableAt (by simp)
  ext v
  rw [extDeriv_apply hd, Fin.sum_univ_two]
  have hr0 : Fin.removeNth (0 : Fin 2) v = ![v 1] := funext fun i ↦ by fin_cases i; rfl
  have hr1 : Fin.removeNth (1 : Fin 2) v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
  rw [hr0, hr1]
  have hf (w : ℂ × ℂ) : (fun y : ℂ × ℂ ↦ liouvilleOneForm y ![w]) =
      fun y : ℂ × ℂ ↦ ((innerSL ℝ w.1).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) y := by
    ext y
    simp only [liouvilleOneForm_apply, Matrix.cons_val_zero, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', innerSL_apply_apply, Complex.inner, mul_re, conj_re, conj_im]
    ring
  rw [hf (v 1), hf (v 0), ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv]
  change (-1 : ℤ) ^ ((0 : Fin 2) : ℕ) •
        ((innerSL ℝ (v 1).1).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) (v 0) +
      (-1 : ℤ) ^ ((1 : Fin 2) : ℕ) •
        ((innerSL ℝ (v 0).1).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) (v 1) =
    standardSymplecticTwoForm x v
  rw [standardSymplecticTwoForm_apply]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', innerSL_apply_apply,
    Complex.inner, mul_re, conj_re, conj_im]
  ring

/-- The magnetically twisted Liouville `1`-form
$\lambda_A = \lambda + \pi^* A \in \Omega^1(T^*\mathfrak{Q}_0)$. -/
noncomputable def twistedLiouvilleOneForm (A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ) :
    ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 1]→L[ℝ] ℝ :=
  fun x ↦ liouvilleOneForm x + pullbackOneForm cotangentProj A x

/-- Defining formula for `twistedLiouvilleOneForm`. -/
theorem twistedLiouvilleOneForm_def (A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ) (x : ℂ × ℂ) :
    twistedLiouvilleOneForm A x = liouvilleOneForm x + pullbackOneForm cotangentProj A x := rfl

/-- The magnetically twisted symplectic `2`-form
$\omega_\sigma = \omega + \pi^* \sigma \in \Omega^2(T^*\mathfrak{Q}_0)$. -/
noncomputable def twistedSymplecticTwoForm (B : ℂ → ℝ) :
    ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ :=
  fun x ↦ standardSymplecticTwoForm x + pullbackTwoForm cotangentProj (magneticTwoForm B) x

/-- Defining formula for `twistedSymplecticTwoForm`. -/
theorem twistedSymplecticTwoForm_def (B : ℂ → ℝ) (x : ℂ × ℂ) :
    twistedSymplecticTwoForm B x =
      standardSymplecticTwoForm x + pullbackTwoForm cotangentProj (magneticTwoForm B) x := rfl

@[simp, grind =]
theorem twistedSymplecticTwoForm_apply (B : ℂ → ℝ) (x : ℂ × ℂ) (v : Fin 2 → ℂ × ℂ) :
    twistedSymplecticTwoForm B x v =
      ((v 0).2.re * (v 1).1.re - (v 1).2.re * (v 0).1.re) +
        ((v 0).2.im * (v 1).1.im - (v 1).2.im * (v 0).1.im) +
        B x.1 * ((v 0).1.re * (v 1).1.im - (v 0).1.im * (v 1).1.re) := by
  simp [twistedSymplecticTwoForm_def]

/-- Exterior derivative of the twisted Liouville `1`-form:
$d\lambda_A = d\lambda + \pi^* dA = \omega + \pi^*\sigma = \omega_\sigma$ on
$T^*\mathfrak{Q}_0 = \mathfrak{Q}_0 \times \mathbb{C}$. -/
theorem extDeriv_twistedLiouvilleOneForm {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {B : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Q₀)
    (hdA : ∀ q ∈ Q₀, extDeriv A q = magneticTwoForm B q)
    {x : ℂ × ℂ} (hx : x ∈ Q₀ ×ˢ (univ : Set ℂ)) :
    extDeriv (twistedLiouvilleOneForm A) x = twistedSymplecticTwoForm B x := by
  have hx1 : x.1 ∈ Q₀ := hx.1
  have hA_diff : DifferentiableAt ℝ A x.1 :=
    (hA.contDiffAt (hQ₀.mem_nhds hx1)).differentiableAt (by simp)
  have hproj_smooth : ContDiffAt ℝ ∞ cotangentProj x :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).contDiff.contDiffAt
  have hliouv_diff : DifferentiableAt ℝ liouvilleOneForm x :=
    contDiff_liouvilleOneForm.contDiffAt.differentiableAt (by simp)
  have hfproj : fderiv ℝ cotangentProj = fun _ ↦ ContinuousLinearMap.fst ℝ ℂ ℂ := by
    funext y
    exact (ContinuousLinearMap.fst ℝ ℂ ℂ).fderiv
  have hpull_diff : DifferentiableAt ℝ (pullbackOneForm cotangentProj A) x := by
    refine DifferentiableAt.continuousAlternatingMapCompContinuousLinearMap ?_ ?_
    · exact hA_diff.comp x (hproj_smooth.differentiableAt (by simp))
    · change DifferentiableAt ℝ (fderiv ℝ cotangentProj) x
      rw [hfproj]
      exact differentiableAt_const _
  change extDeriv (fun y ↦ liouvilleOneForm y + pullbackOneForm cotangentProj A y) x = _
  rw [extDeriv_fun_add hliouv_diff hpull_diff, extDeriv_liouvilleOneForm]
  have hp := extDeriv_pullback (f := cotangentProj) (x := x) (r := ∞)
    hA_diff hproj_smooth (by simp)
  change standardSymplecticTwoForm x +
    extDeriv (fun y ↦ (A (cotangentProj y)).compContinuousLinearMap (fderiv ℝ cotangentProj y)) x =
      twistedSymplecticTwoForm B x
  rw [hp, twistedSymplecticTwoForm_def, pullbackTwoForm, cotangentProj_apply, hdA x.1 hx1]

end Papers.arxiv_2503_09209
