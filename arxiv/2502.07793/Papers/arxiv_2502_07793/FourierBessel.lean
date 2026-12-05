module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Rybkin, Oleksandr Bobrovnikov, Noah
   Palmer, Daniel Abramowicz, Efim Pelinovsky, "Separation of the initial conditions in the
   inverse problem for 1D non-linear tsunami wave run-up theory", arXiv:2502.07793,
   https://arxiv.org/abs/2502.07793. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BesselHankel.Inversion

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Forward Fourier–Bessel Hodograph Representation and Initial-Line Recovery

Formalizes the analytical forward Fourier–Bessel hodograph representations (`\eqref{psisol}` and
`\eqref{phisol}`) and initial-line `τ = 0` recovery (`\eqref{eq:hyp_proj}`) in Section 3 of
Alexei Rybkin, Oleksandr Bobrovnikov, Noah Palmer, Daniel Abramowicz,
and Efim Pelinovsky, *Separation of the initial conditions in the inverse problem for 1D non-linear
tsunami wave run-up theory* (`arXiv:2502.07793`), under standard Lean axioms:

1. **Quadratic-variable profiles and `s = r^2` Hankel bridge**: defines `psiProjQuad` and
   `phiProjQuad` (`\widehat{\psi}_{\mathrm{proj}}(\lambda) = \psi_{\mathrm{proj}}(\lambda^2)`,
   `\widehat{\varphi}_{\mathrm{proj}}(\lambda) = \varphi_{\mathrm{proj}}(\lambda^2)`) and proves
   the exact substitution identities `integral_psiProj_mul_besselJ` and
   `integral_phiProj_mul_besselJ` bridging the inner integrals on `(0, ∞)` to
   `MeasureTheory.besselHankelTransform2`.
2. **Forward Fourier–Bessel representations and `τ = 0` recovery**: defines `psiForward` and
   `phiForward`, relates them to `MeasureTheory.besselHankelTransform2`, and proves pointwise
   recovery `psiForward_zero` and `phiForward_zero` along the hodograph initial line `τ = 0`.

## Main declarations

* `Papers.arxiv_2502_07793.psiProjQuad`, `Papers.arxiv_2502_07793.phiProjQuad`,
  `Papers.arxiv_2502_07793.integral_psiProj_mul_besselJ`,
  `Papers.arxiv_2502_07793.integral_phiProj_mul_besselJ`.
* `Papers.arxiv_2502_07793.psiForward`, `Papers.arxiv_2502_07793.phiForward`,
  `Papers.arxiv_2502_07793.psiForward_eq_besselHankelTransform2`,
  `Papers.arxiv_2502_07793.phiForward_eq_besselHankelTransform2`,
  `Papers.arxiv_2502_07793.psiForward_eq_kernel_integral`,
  `Papers.arxiv_2502_07793.phiForward_eq_kernel_integral`,
  `Papers.arxiv_2502_07793.psiForward_zero`, `Papers.arxiv_2502_07793.phiForward_zero`.

## Source correspondence

Corresponds to Section 3 of `file_v6.tex`
(`arXiv:2502.07793`, lines 212–260):
* `\eqref{eq:hyp_proj}`, `\eqref{psisol}`, `\eqref{phisol}`: `psiProjQuad`, `phiProjQuad`,
  `psiForward`, `phiForward`, `psiForward_eq_besselHankelTransform2`,
  `phiForward_eq_besselHankelTransform2`, `psiForward_zero`, `phiForward_zero`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Nat Real

namespace Papers.arxiv_2502_07793

/-! ### 1. Quadratic-Variable Profiles and Inner `s = r^2` Hankel Bridge -/

/-- Quadratic-variable projected hodograph pressure profile `ψ̂_proj(r) = ψ_proj(r^2)`. -/
def psiProjQuad (ψ_proj : ℝ → ℝ) (r : ℝ) : ℝ :=
  ψ_proj (r ^ 2)

/-- Definitional unfolding of `psiProjQuad`. -/
theorem psiProjQuad_def (ψ_proj : ℝ → ℝ) (r : ℝ) :
    psiProjQuad ψ_proj r = ψ_proj (r ^ 2) := rfl

@[simp, grind =]
theorem psiProjQuad_apply (ψ_proj : ℝ → ℝ) (r : ℝ) :
    psiProjQuad ψ_proj r = ψ_proj (r ^ 2) := rfl

/-- Quadratic-variable projected hodograph velocity profile `φ̂_proj(r) = φ_proj(r^2)`. -/
def phiProjQuad (φ_proj : ℝ → ℝ) (r : ℝ) : ℝ :=
  φ_proj (r ^ 2)

/-- Definitional unfolding of `phiProjQuad`. -/
theorem phiProjQuad_def (φ_proj : ℝ → ℝ) (r : ℝ) :
    phiProjQuad φ_proj r = φ_proj (r ^ 2) := rfl

@[simp, grind =]
theorem phiProjQuad_apply (φ_proj : ℝ → ℝ) (r : ℝ) :
    phiProjQuad φ_proj r = φ_proj (r ^ 2) := rfl

private lemma image_sq_Ioi : (fun r : ℝ ↦ r ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
  ext s
  simp only [Set.mem_image, Set.mem_Ioi]
  refine ⟨fun ⟨r, hr, hrs⟩ ↦ hrs ▸ sq_pos_of_pos hr, fun hs ↦
    ⟨Real.sqrt s, Real.sqrt_pos.mpr hs, Real.sq_sqrt hs.le⟩⟩

private lemma injOn_sq_Ioi : Set.InjOn (fun r : ℝ ↦ r ^ 2) (Set.Ioi (0 : ℝ)) := fun u hu v hv h ↦ by
  have hu0 : 0 < u := Set.mem_Ioi.mp hu
  have hv0 : 0 < v := Set.mem_Ioi.mp hv
  nlinarith [sq_nonneg (u - v)]

private lemma integral_Ioi_rpow_half_mul_besselJ_sqrt (ν : ℝ) (g : ℝ → ℝ) (k : ℝ) :
    ∫ s in Set.Ioi (0 : ℝ), g s * s ^ (ν / 2) * Real.besselJ ν (2 * k * Real.sqrt s) =
      2 * MeasureTheory.besselHankelTransform2 ν (fun r ↦ g (r ^ 2)) k := by
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun r _ ↦ (hasDerivAt_pow 2 r).hasDerivWithinAt) injOn_sq_Ioi
    (fun s : ℝ ↦ g s * s ^ (ν / 2) * Real.besselJ ν (2 * k * Real.sqrt s))
  rw [image_sq_Ioi] at hsub
  rw [hsub, MeasureTheory.besselHankelTransform2_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr0 : 0 < r := Set.mem_Ioi.mp hr
  have hpow : (r ^ 2) ^ (ν / 2) * r = r ^ (ν + 1) := by
    rw [← Real.rpow_two r, ← Real.rpow_mul hr0.le, show 2 * (ν / 2) = ν by ring]
    nth_rw 2 [← Real.rpow_one r]
    rw [← Real.rpow_add hr0]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, smul_eq_mul,
    abs_of_pos (mul_pos two_pos hr0), Real.sqrt_sq hr0.le]
  linear_combination 2 * g (r ^ 2) * Real.besselJ ν (2 * k * r) * hpow

/-- Exact `s = r^2` substitution identity bridging the inner pressure integral on `(0, ∞)` to
`2 * MeasureTheory.besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k`. -/
theorem integral_psiProj_mul_besselJ (m : ℝ) (ψ_proj : ℝ → ℝ) (k : ℝ) :
    ∫ s in Set.Ioi (0 : ℝ),
        ψ_proj s * s ^ (1 / (2 * m)) * Real.besselJ (1 / m) (2 * k * Real.sqrt s) =
      2 * MeasureTheory.besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k := by
  rw [show 1 / (2 * m) = (1 / m) / 2 by rw [div_div, mul_comm m 2]]
  exact integral_Ioi_rpow_half_mul_besselJ_sqrt (1 / m) ψ_proj k

/-- Exact `s = r^2` substitution identity bridging the inner velocity integral on `(0, ∞)` to
`2 * MeasureTheory.besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k`. -/
theorem integral_phiProj_mul_besselJ (m : ℝ) (φ_proj : ℝ → ℝ) (k : ℝ) :
    ∫ s in Set.Ioi (0 : ℝ),
        φ_proj s * s ^ (1 / (2 * m) + 1 / 2) *
          Real.besselJ (1 / m + 1) (2 * k * Real.sqrt s) =
      2 * MeasureTheory.besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k := by
  rw [show 1 / (2 * m) + 1 / 2 = (1 / m + 1) / 2 by rw [add_div, div_div, mul_comm m 2]]
  exact integral_Ioi_rpow_half_mul_besselJ_sqrt (1 / m + 1) φ_proj k

private lemma integrableOn_rpow_quad_iff (ν : ℝ) (g : ℝ → ℝ) :
    IntegrableOn (fun r ↦ g (r ^ 2) * r ^ (2 * ν + 1)) (Set.Ioi 0) volume ↔
      IntegrableOn (fun s ↦ g s * s ^ ν) (Set.Ioi 0) volume := by
  have himg := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun r _ ↦ (hasDerivAt_pow 2 r).hasDerivWithinAt) injOn_sq_Ioi (fun s : ℝ ↦ g s * s ^ ν)
  rw [image_sq_Ioi] at himg
  rw [himg]
  have hcongr : IntegrableOn
        (fun x : ℝ ↦ |((2 : ℕ) : ℝ) * x ^ (2 - 1)| • (g (x ^ 2) * (x ^ 2) ^ ν))
        (Set.Ioi 0) volume ↔
      IntegrableOn (fun r : ℝ ↦ 2 * (g (r ^ 2) * r ^ (2 * ν + 1))) (Set.Ioi 0) volume := by
    refine integrableOn_congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
    have hr0 : 0 < r := Set.mem_Ioi.mp hr
    have hpow : r * (r ^ 2) ^ ν = r ^ (2 * ν + 1) := by
      rw [← Real.rpow_two r, ← Real.rpow_mul hr0.le]
      nth_rw 1 [← Real.rpow_one r]
      rw [← Real.rpow_add hr0, add_comm]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, smul_eq_mul,
      abs_of_pos (mul_pos two_pos hr0)]
    linear_combination 2 * g (r ^ 2) * hpow
  rw [hcongr]
  exact ⟨fun h ↦ h.const_mul (2 : ℝ),
    fun h ↦ (h.const_mul (2⁻¹ : ℝ)).congr (ae_of_all _ fun r ↦ by dsimp only; ring)⟩

/-- Equivalence of continuity of `psiProjQuad ψ_proj` and `ψ_proj` on `(0, ∞)`. -/
theorem continuousOn_psiProjQuad_iff {ψ_proj : ℝ → ℝ} :
    ContinuousOn (psiProjQuad ψ_proj) (Set.Ioi 0) ↔ ContinuousOn ψ_proj (Set.Ioi 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦
    h.comp (continuous_id.pow 2).continuousOn fun r hr ↦ sq_pos_of_pos (Set.mem_Ioi.mp hr)⟩
  refine (h.comp Real.continuous_sqrt.continuousOn fun s hs ↦
    Real.sqrt_pos.mpr (Set.mem_Ioi.mp hs)).congr fun s hs ↦ ?_
  simp [Real.sq_sqrt (Set.mem_Ioi.mp hs).le]

/-- Equivalence of continuity of `phiProjQuad φ_proj` and `φ_proj` on `(0, ∞)`. -/
theorem continuousOn_phiProjQuad_iff {φ_proj : ℝ → ℝ} :
    ContinuousOn (phiProjQuad φ_proj) (Set.Ioi 0) ↔ ContinuousOn φ_proj (Set.Ioi 0) :=
  continuousOn_psiProjQuad_iff

/-- Equivalence between Bessel-weighted `L¹` integrability of `psiProjQuad ψ_proj` and
power-weighted integrability of `ψ_proj` on `(0, ∞)`. -/
theorem integrableOn_psiProjQuad_iff (m : ℝ) (ψ_proj : ℝ → ℝ) :
    IntegrableOn (fun r ↦ psiProjQuad ψ_proj r * r ^ (2 * (1 / m) + 1)) (Set.Ioi 0) volume ↔
      IntegrableOn (fun s ↦ ψ_proj s * s ^ (1 / m)) (Set.Ioi 0) volume :=
  integrableOn_rpow_quad_iff (1 / m) ψ_proj

/-- Equivalence between Bessel-weighted `L¹` integrability of `phiProjQuad φ_proj` and
power-weighted integrability of `φ_proj` on `(0, ∞)`. -/
theorem integrableOn_phiProjQuad_iff (m : ℝ) (φ_proj : ℝ → ℝ) :
    IntegrableOn (fun r ↦ phiProjQuad φ_proj r * r ^ (2 * (1 / m + 1) + 1)) (Set.Ioi 0) volume ↔
      IntegrableOn (fun s ↦ φ_proj s * s ^ (1 / m + 1)) (Set.Ioi 0) volume :=
  integrableOn_rpow_quad_iff (1 / m + 1) φ_proj

/-! ### 2. Forward Fourier–Bessel Representations and `τ = 0` Recovery -/

/-- Forward Fourier–Bessel hodograph pressure representation `ψ(σ, τ)` for bay parameter `m` and
initial-line hodograph data `(ψ_proj, φ_proj)`. -/
def psiForward (m : ℝ) (ψ_proj φ_proj : ℝ → ℝ) (σ τ : ℝ) : ℝ :=
  let ω := Real.sqrt (m / (m + 1))
  2 * σ ^ (-1 / (2 * m)) *
    ∫ k in Set.Ioi (0 : ℝ),
      k *
        ((∫ s in Set.Ioi (0 : ℝ),
            ψ_proj s * s ^ (1 / (2 * m)) * Real.besselJ (1 / m) (2 * k * Real.sqrt s)) *
          Real.cos (ω * k * τ) -
        ω *
          (∫ s in Set.Ioi (0 : ℝ),
            φ_proj s * s ^ (1 / (2 * m) + 1 / 2) *
              Real.besselJ (1 / m + 1) (2 * k * Real.sqrt s)) *
          Real.sin (ω * k * τ)) *
        Real.besselJ (1 / m) (2 * k * Real.sqrt σ)

/-- Definitional unfolding of `psiForward`. -/
theorem psiForward_def (m : ℝ) (ψ_proj φ_proj : ℝ → ℝ) (σ τ : ℝ) :
    psiForward m ψ_proj φ_proj σ τ =
      let ω := Real.sqrt (m / (m + 1))
      2 * σ ^ (-1 / (2 * m)) *
        ∫ k in Set.Ioi (0 : ℝ),
          k *
            ((∫ s in Set.Ioi (0 : ℝ),
                ψ_proj s * s ^ (1 / (2 * m)) * Real.besselJ (1 / m) (2 * k * Real.sqrt s)) *
              Real.cos (ω * k * τ) -
            ω *
              (∫ s in Set.Ioi (0 : ℝ),
                φ_proj s * s ^ (1 / (2 * m) + 1 / 2) *
                  Real.besselJ (1 / m + 1) (2 * k * Real.sqrt s)) *
              Real.sin (ω * k * τ)) *
            Real.besselJ (1 / m) (2 * k * Real.sqrt σ) := rfl

/-- Forward Fourier–Bessel hodograph velocity representation `φ(σ, τ)` for bay parameter `m` and
initial-line hodograph data `(ψ_proj, φ_proj)`. -/
def phiForward (m : ℝ) (ψ_proj φ_proj : ℝ → ℝ) (σ τ : ℝ) : ℝ :=
  let ω := Real.sqrt (m / (m + 1))
  2 / ω * σ ^ (-1 / (2 * m) - 1 / 2) *
    ∫ k in Set.Ioi (0 : ℝ),
      k *
        ((∫ s in Set.Ioi (0 : ℝ),
            ψ_proj s * s ^ (1 / (2 * m)) * Real.besselJ (1 / m) (2 * k * Real.sqrt s)) *
          Real.sin (ω * k * τ) +
        ω *
          (∫ s in Set.Ioi (0 : ℝ),
            φ_proj s * s ^ (1 / (2 * m) + 1 / 2) *
              Real.besselJ (1 / m + 1) (2 * k * Real.sqrt s)) *
          Real.cos (ω * k * τ)) *
        Real.besselJ (1 / m + 1) (2 * k * Real.sqrt σ)

/-- Definitional unfolding of `phiForward`. -/
theorem phiForward_def (m : ℝ) (ψ_proj φ_proj : ℝ → ℝ) (σ τ : ℝ) :
    phiForward m ψ_proj φ_proj σ τ =
      let ω := Real.sqrt (m / (m + 1))
      2 / ω * σ ^ (-1 / (2 * m) - 1 / 2) *
        ∫ k in Set.Ioi (0 : ℝ),
          k *
            ((∫ s in Set.Ioi (0 : ℝ),
                ψ_proj s * s ^ (1 / (2 * m)) * Real.besselJ (1 / m) (2 * k * Real.sqrt s)) *
              Real.sin (ω * k * τ) +
            ω *
              (∫ s in Set.Ioi (0 : ℝ),
                φ_proj s * s ^ (1 / (2 * m) + 1 / 2) *
                  Real.besselJ (1 / m + 1) (2 * k * Real.sqrt s)) *
              Real.cos (ω * k * τ)) *
            Real.besselJ (1 / m + 1) (2 * k * Real.sqrt σ) := rfl

/-- Representation of `psiForward` in terms of `MeasureTheory.besselHankelTransform2` of
`psiProjQuad ψ_proj` and `phiProjQuad φ_proj`. -/
theorem psiForward_eq_besselHankelTransform2 (m : ℝ) (ψ_proj φ_proj : ℝ → ℝ) (σ τ : ℝ) :
    psiForward m ψ_proj φ_proj σ τ =
      let ω := Real.sqrt (m / (m + 1))
      4 * σ ^ (-1 / (2 * m)) *
        ∫ k in Set.Ioi (0 : ℝ),
          k *
            (MeasureTheory.besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k *
              Real.cos (ω * k * τ) -
            ω * MeasureTheory.besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k *
              Real.sin (ω * k * τ)) *
            Real.besselJ (1 / m) (2 * k * Real.sqrt σ) := by
  rw [psiForward_def]
  dsimp only
  set ω := Real.sqrt (m / (m + 1))
  have hint :
      ∫ k in Set.Ioi (0 : ℝ),
        k *
          ((∫ s in Set.Ioi (0 : ℝ),
              ψ_proj s * s ^ (1 / (2 * m)) * Real.besselJ (1 / m) (2 * k * Real.sqrt s)) *
            Real.cos (ω * k * τ) -
          ω *
            (∫ s in Set.Ioi (0 : ℝ),
              φ_proj s * s ^ (1 / (2 * m) + 1 / 2) *
                Real.besselJ (1 / m + 1) (2 * k * Real.sqrt s)) *
            Real.sin (ω * k * τ)) *
          Real.besselJ (1 / m) (2 * k * Real.sqrt σ) =
      2 * ∫ k in Set.Ioi (0 : ℝ),
        k *
          (MeasureTheory.besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k *
            Real.cos (ω * k * τ) -
          ω * MeasureTheory.besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k *
            Real.sin (ω * k * τ)) *
          Real.besselJ (1 / m) (2 * k * Real.sqrt σ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_
    rw [integral_psiProj_mul_besselJ, integral_phiProj_mul_besselJ]
    ring
  rw [hint]
  ring

/-- Representation of `phiForward` in terms of `MeasureTheory.besselHankelTransform2` of
`psiProjQuad ψ_proj` and `phiProjQuad φ_proj`. -/
theorem phiForward_eq_besselHankelTransform2 (m : ℝ) (ψ_proj φ_proj : ℝ → ℝ) (σ τ : ℝ) :
    phiForward m ψ_proj φ_proj σ τ =
      let ω := Real.sqrt (m / (m + 1))
      4 / ω * σ ^ (-1 / (2 * m) - 1 / 2) *
        ∫ k in Set.Ioi (0 : ℝ),
          k *
            (MeasureTheory.besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k *
              Real.sin (ω * k * τ) +
            ω * MeasureTheory.besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k *
              Real.cos (ω * k * τ)) *
            Real.besselJ (1 / m + 1) (2 * k * Real.sqrt σ) := by
  rw [phiForward_def]
  dsimp only
  set ω := Real.sqrt (m / (m + 1))
  have hint :
      ∫ k in Set.Ioi (0 : ℝ),
        k *
          ((∫ s in Set.Ioi (0 : ℝ),
              ψ_proj s * s ^ (1 / (2 * m)) * Real.besselJ (1 / m) (2 * k * Real.sqrt s)) *
            Real.sin (ω * k * τ) +
          ω *
            (∫ s in Set.Ioi (0 : ℝ),
              φ_proj s * s ^ (1 / (2 * m) + 1 / 2) *
                Real.besselJ (1 / m + 1) (2 * k * Real.sqrt s)) *
            Real.cos (ω * k * τ)) *
          Real.besselJ (1 / m + 1) (2 * k * Real.sqrt σ) =
      2 * ∫ k in Set.Ioi (0 : ℝ),
        k *
          (MeasureTheory.besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k *
            Real.sin (ω * k * τ) +
          ω * MeasureTheory.besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k *
            Real.cos (ω * k * τ)) *
          Real.besselJ (1 / m + 1) (2 * k * Real.sqrt σ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_
    rw [integral_psiProj_mul_besselJ, integral_phiProj_mul_besselJ]
    ring
  rw [hint]
  ring

/-- Kernel-inside-integral form of `psiForward`, absorbing `σ ^ (-1 / (2 * m))` into the spatial
Bessel kernel. -/
theorem psiForward_eq_kernel_integral (m : ℝ) (ψ_proj φ_proj : ℝ → ℝ) (σ τ : ℝ) :
    psiForward m ψ_proj φ_proj σ τ =
      let ω := Real.sqrt (m / (m + 1))
      4 * ∫ k in Set.Ioi (0 : ℝ),
        k *
          (MeasureTheory.besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k *
            Real.cos (ω * k * τ) -
          ω * MeasureTheory.besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k *
            Real.sin (ω * k * τ)) *
          (σ ^ (-1 / (2 * m)) * Real.besselJ (1 / m) (2 * k * Real.sqrt σ)) := by
  rw [psiForward_eq_besselHankelTransform2]
  dsimp only
  rw [mul_assoc, ← integral_const_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_
  ring

/-- Kernel-inside-integral form of `phiForward`, absorbing `σ ^ (-1 / (2 * m) - 1 / 2)` into the
spatial Bessel kernel. -/
theorem phiForward_eq_kernel_integral (m : ℝ) (ψ_proj φ_proj : ℝ → ℝ) (σ τ : ℝ) :
    phiForward m ψ_proj φ_proj σ τ =
      let ω := Real.sqrt (m / (m + 1))
      4 / ω * ∫ k in Set.Ioi (0 : ℝ),
        k *
          (MeasureTheory.besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k *
            Real.sin (ω * k * τ) +
          ω * MeasureTheory.besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k *
            Real.cos (ω * k * τ)) *
          (σ ^ (-1 / (2 * m) - 1 / 2) * Real.besselJ (1 / m + 1) (2 * k * Real.sqrt σ)) := by
  rw [phiForward_eq_besselHankelTransform2]
  dsimp only
  rw [mul_assoc, ← integral_const_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_
  ring

/-- Pointwise initial-line recovery `psiForward m ψ_proj φ_proj σ 0 = ψ_proj σ` for `0 < m` and
`0 < σ` via scale-`2` Bessel–Hankel inversion. -/
theorem psiForward_zero {m : ℝ} (hm : 0 < m) {ψ_proj : ℝ → ℝ} (φ_proj : ℝ → ℝ)
    (hψ_cont : ContinuousOn ψ_proj (Set.Ioi 0))
    (hψ_int : IntegrableOn (fun s ↦ ψ_proj s * s ^ (1 / m)) (Set.Ioi 0) volume)
    (hψ_L2 : MemLp (fun x : PosHalfLine ↦ (psiProjQuad ψ_proj x.val : ℂ)) 2
      (besselMeasure1DSub (2 * (1 / m) + 1)))
    (hHψ_int : IntegrableOn
      (fun k ↦ k ^ (1 / m + 1) * besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k)
      (Set.Ioi 0) volume)
    {σ : ℝ} (hσ : 0 < σ) :
    psiForward m ψ_proj φ_proj σ 0 = ψ_proj σ := by
  have hν : -1 / 2 ≤ 1 / m := by
    have : 0 < 1 / m := one_div_pos.mpr hm
    linarith
  have hfour := MeasureTheory.four_mul_integral_besselHankelTransform2 hν
    (continuousOn_psiProjQuad_iff.mpr hψ_cont)
    ((integrableOn_psiProjQuad_iff m ψ_proj).mpr hψ_int) hψ_L2 hHψ_int
    (Real.sqrt_pos.mpr hσ)
  rw [psiForward_eq_besselHankelTransform2]
  dsimp only
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, mul_one, sub_zero]
  rw [show 4 * σ ^ (-1 / (2 * m)) *
        ∫ k in Set.Ioi (0 : ℝ),
          k * besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k *
            Real.besselJ (1 / m) (2 * k * Real.sqrt σ) =
      σ ^ (-1 / (2 * m)) *
        (4 * ∫ k in Set.Ioi (0 : ℝ),
          k * besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k *
            Real.besselJ (1 / m) (2 * k * Real.sqrt σ)) by ring,
    hfour, psiProjQuad_apply, Real.sq_sqrt hσ.le, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hσ.le, show (1 / 2 : ℝ) * (1 / m) = 1 / (2 * m) by ring]
  have hcan : σ ^ (-1 / (2 * m)) * σ ^ (1 / (2 * m)) = 1 := by
    rw [← Real.rpow_add hσ, show -1 / (2 * m) + 1 / (2 * m) = 0 by ring, Real.rpow_zero]
  linear_combination ψ_proj σ * hcan

/-- Bounded-profile corollary of `psiForward_zero` on `(0, ∞)`. -/
theorem psiForward_zero_of_bound {m : ℝ} (hm : 0 < m) {ψ_proj : ℝ → ℝ} (φ_proj : ℝ → ℝ) {M : ℝ}
    (hψ_cont : ContinuousOn ψ_proj (Set.Ioi 0))
    (hψ_int : IntegrableOn (fun s ↦ ψ_proj s * s ^ (1 / m)) (Set.Ioi 0) volume)
    (hM : ∀ s ∈ Set.Ioi (0 : ℝ), |ψ_proj s| ≤ M)
    (hHψ_int : IntegrableOn
      (fun k ↦ k ^ (1 / m + 1) * besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k)
      (Set.Ioi 0) volume)
    {σ : ℝ} (hσ : 0 < σ) :
    psiForward m ψ_proj φ_proj σ 0 = ψ_proj σ := by
  have hg_int : IntegrableOn
      (fun r ↦ (psiProjQuad ψ_proj r : ℂ) * ((r ^ (2 * (1 / m) + 1) : ℝ) : ℂ))
      (Set.Ioi 0) volume := by
    refine ((integrableOn_psiProjQuad_iff m ψ_proj).mpr hψ_int).ofReal.congr_fun
      (fun r _ ↦ ?_) measurableSet_Ioi
    push_cast; rfl
  refine psiForward_zero hm φ_proj hψ_cont hψ_int
    (MeasureTheory.memLp_two_besselMeasure1DSub_of_integrableOn_of_bound (M := M) hg_int
      fun r hr ↦ ?_) hHψ_int hσ
  rw [Complex.norm_real, Real.norm_eq_abs, psiProjQuad_apply]
  exact hM (r ^ 2) (sq_pos_of_pos (Set.mem_Ioi.mp hr))

/-- Pointwise initial-line recovery `phiForward m ψ_proj φ_proj σ 0 = φ_proj σ` for `0 < m` and
`0 < σ` via scale-`2` Bessel–Hankel inversion. -/
theorem phiForward_zero {m : ℝ} (hm : 0 < m) (ψ_proj : ℝ → ℝ) {φ_proj : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ_proj (Set.Ioi 0))
    (hφ_int : IntegrableOn (fun s ↦ φ_proj s * s ^ (1 / m + 1)) (Set.Ioi 0) volume)
    (hφ_L2 : MemLp (fun x : PosHalfLine ↦ (phiProjQuad φ_proj x.val : ℂ)) 2
      (besselMeasure1DSub (2 * (1 / m + 1) + 1)))
    (hHφ_int : IntegrableOn
      (fun k ↦ k ^ (1 / m + 2) * besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k)
      (Set.Ioi 0) volume)
    {σ : ℝ} (hσ : 0 < σ) :
    phiForward m ψ_proj φ_proj σ 0 = φ_proj σ := by
  have hν : -1 / 2 ≤ 1 / m + 1 := by
    have : 0 < 1 / m := one_div_pos.mpr hm
    linarith
  have hHφ' : IntegrableOn
      (fun k ↦ k ^ ((1 / m + 1) + 1) * besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k)
      (Set.Ioi 0) volume :=
    hHφ_int.congr_fun (fun k _ ↦ by
      dsimp only; rw [show (1 / m + 1) + 1 = 1 / m + 2 by ring]) measurableSet_Ioi
  have hfour := MeasureTheory.four_mul_integral_besselHankelTransform2 hν
    (continuousOn_phiProjQuad_iff.mpr hφ_cont)
    ((integrableOn_phiProjQuad_iff m φ_proj).mpr hφ_int) hφ_L2 hHφ'
    (Real.sqrt_pos.mpr hσ)
  set ω := Real.sqrt (m / (m + 1))
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (div_pos hm (by linarith))
  rw [phiForward_eq_besselHankelTransform2]
  dsimp only
  simp only [mul_zero, Real.sin_zero, Real.cos_zero, zero_add, mul_one]
  have hpull :
      ∫ k in Set.Ioi (0 : ℝ),
        k * (ω * besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k) *
          Real.besselJ (1 / m + 1) (2 * k * Real.sqrt σ) =
      ω * ∫ k in Set.Ioi (0 : ℝ),
        k * besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k *
          Real.besselJ (1 / m + 1) (2 * k * Real.sqrt σ) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ by ring
  have hcancel :
      4 / ω * σ ^ (-1 / (2 * m) - 1 / 2) *
          (ω * ∫ k in Set.Ioi (0 : ℝ),
            k * besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k *
              Real.besselJ (1 / m + 1) (2 * k * Real.sqrt σ)) =
        σ ^ (-1 / (2 * m) - 1 / 2) *
          (4 * ∫ k in Set.Ioi (0 : ℝ),
            k * besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k *
              Real.besselJ (1 / m + 1) (2 * k * Real.sqrt σ)) := by
    rw [div_eq_mul_inv]
    linear_combination (4 * σ ^ (-1 / (2 * m) - 1 / 2) *
      ∫ k in Set.Ioi (0 : ℝ),
        k * besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k *
          Real.besselJ (1 / m + 1) (2 * k * Real.sqrt σ)) * inv_mul_cancel₀ hω_pos.ne'
  rw [hpull, hcancel, hfour, phiProjQuad_apply, Real.sq_sqrt hσ.le, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hσ.le, show (1 / 2 : ℝ) * (1 / m + 1) = 1 / (2 * m) + 1 / 2 by ring]
  have hcan : σ ^ (-1 / (2 * m) - 1 / 2) * σ ^ (1 / (2 * m) + 1 / 2) = 1 := by
    rw [← Real.rpow_add hσ, show (-1 / (2 * m) - 1 / 2) + (1 / (2 * m) + 1 / 2) = 0 by ring,
      Real.rpow_zero]
  linear_combination φ_proj σ * hcan

/-- Bounded-profile corollary of `phiForward_zero` on `(0, ∞)`. -/
theorem phiForward_zero_of_bound {m : ℝ} (hm : 0 < m) (ψ_proj : ℝ → ℝ) {φ_proj : ℝ → ℝ} {M : ℝ}
    (hφ_cont : ContinuousOn φ_proj (Set.Ioi 0))
    (hφ_int : IntegrableOn (fun s ↦ φ_proj s * s ^ (1 / m + 1)) (Set.Ioi 0) volume)
    (hM : ∀ s ∈ Set.Ioi (0 : ℝ), |φ_proj s| ≤ M)
    (hHφ_int : IntegrableOn
      (fun k ↦ k ^ (1 / m + 2) * besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k)
      (Set.Ioi 0) volume)
    {σ : ℝ} (hσ : 0 < σ) :
    phiForward m ψ_proj φ_proj σ 0 = φ_proj σ := by
  have hg_int : IntegrableOn
      (fun r ↦ (phiProjQuad φ_proj r : ℂ) * ((r ^ (2 * (1 / m + 1) + 1) : ℝ) : ℂ))
      (Set.Ioi 0) volume := by
    refine ((integrableOn_phiProjQuad_iff m φ_proj).mpr hφ_int).ofReal.congr_fun
      (fun r _ ↦ ?_) measurableSet_Ioi
    push_cast; rfl
  refine phiForward_zero hm ψ_proj hφ_cont hφ_int
    (MeasureTheory.memLp_two_besselMeasure1DSub_of_integrableOn_of_bound (M := M) hg_int
      fun r hr ↦ ?_) hHφ_int hσ
  rw [Complex.norm_real, Real.norm_eq_abs, phiProjQuad_apply]
  exact hM (r ^ 2) (sq_pos_of_pos (Set.mem_Ioi.mp hr))

end Papers.arxiv_2502_07793
