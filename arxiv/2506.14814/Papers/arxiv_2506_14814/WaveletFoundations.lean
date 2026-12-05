module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankita Yadav, Amit K. Verma,
   "Semi-orthogonal Tribonacci Wavelets and Numerical Solutions of Nonlinear Singular BVPs
   Arising in a Chemical Reaction", arXiv:2506.14814, https://arxiv.org/abs/2506.14814. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Orthogonal, Riesz, Dual, and Semi-orthogonal Wavelets on $L^2(\mathbb{R})$

This module formalizes the $L^2(\mathbb{R})$ wavelet foundations of Section 2.2 of Yadav and Verma
(`arXiv:2506.14814v1`) in Lean with standard axioms on the canonical Lebesgue Hilbert space
`MeasureTheory.Lp ℝ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)` and sequence space
`lp (fun _ : ℤ × ℤ ↦ ℝ) 2`.

We construct the dyadic dilation–translation operator `waveletAtom`, prove its $L^2(\mathbb{R})$
norm preservation and linearity, formalize orthogonal wavelets, R-functions (Riesz wavelet bases),
unique biorthogonal Riesz dual families, dual wavelets, wavelets, and semi-orthogonal wavelets, and
instantiate the entire hierarchy unconditionally on the Haar mother wavelet `haarMotherWavelet` and
its scaled semi-orthogonal counterpart `scaledHaarWavelet`.

## Main declarations

- `Papers.arxiv_2506_14814.waveletAtom`: dyadic dilation–translation atom
  $t \mapsto 2^{j/2}\psi(2^j t - k)$ in $L^2(\mathbb{R})$, with `waveletAtom_ae_eq` and
  `norm_waveletAtom`.
- `Papers.arxiv_2506_14814.IsOrthogonalWavelet`: orthonormal complete wavelet basis of
  $L^2(\mathbb{R})$, with Kronecker-delta inner products (`IsOrthogonalWavelet.inner_waveletAtom`)
  and unconditionally convergent series (`IsOrthogonalWavelet.hasSum_waveletSeries`).
- `Papers.arxiv_2506_14814.IsRFunction`: R-function generating a Riesz basis of $L^2(\mathbb{R})$,
  with iterated $\ell^2(\mathbb{Z}^2)$ norm identity (`lp_two_norm_sq_eq_tsum`) and existence and
  uniqueness of the biorthogonal dual family (`existsUnique_rieszDualFamily`).
- `Papers.arxiv_2506_14814.IsDualWavelet`, `Papers.arxiv_2506_14814.IsWavelet`: dual wavelet
  pair and general wavelet predicate, with dual uniqueness (`IsDualWavelet.eq_of_isDualWavelet`),
  symmetry (`IsDualWavelet.symm`), and self-duality of orthogonal wavelets
  (`IsOrthogonalWavelet.isDualWavelet_self`).
- `Papers.arxiv_2506_14814.IsSemiOrthogonalWavelet`: semi-orthogonal wavelet predicate requiring
  inter-scale orthogonality across distinct dilation levels $j \neq l$.
- `Papers.arxiv_2506_14814.haarMotherWavelet`: genuine Haar mother wavelet on $L^2(\mathbb{R})$,
  proved to satisfy `isOrthogonalWavelet_haarMotherWavelet`,
  `isSemiOrthogonalWavelet_haarMotherWavelet`, `isWavelet_haarMotherWavelet`, and
  `isRFunction_haarMotherWavelet`.
- `Papers.arxiv_2506_14814.scaledHaarWavelet`,
  `Papers.arxiv_2506_14814.scaledHaarMotherWavelet_not_selfDual`: non-orthonormal semi-orthogonal
  Riesz wavelet $2\psi_{\mathrm{Haar}}$ with Riesz bounds $C = D = 4$ and unique dual wavelet
  $\frac{1}{2}\psi_{\mathrm{Haar}}$, witnessing non-self-duality and the factor-$4$ discrepancy of
  un-dualized expansion coefficients.

## Source correspondence

- `arXiv:2506.14814v1`, Section 2.2:
  - Subsection 2.2.1: `IsOrthogonalWavelet`,
    `IsOrthogonalWavelet.inner_waveletAtom`, `IsOrthogonalWavelet.hasSum_waveletSeries`.
  - Definition 2.1: `IsRFunction`, `lp_two_norm_sq_eq_tsum`,
    `IsOrthogonalWavelet.isRFunction`.
  - Biorthogonal Riesz dual basis and Eq. `\eqref{series}`:
    `existsUnique_rieszDualFamily`.
  - Definition 2.2 and Eqs. `\eqref{dual}`–`\eqref{P3_L3}`:
    `IsDualWavelet`, `IsWavelet`, `IsDualWavelet.eq_of_isDualWavelet`,
    `hasSum_dualWaveletSeries_scaledHaarWavelet`.
  - Definition 2.3: `IsSemiOrthogonalWavelet`,
    `IsOrthogonalWavelet.isSemiOrthogonalWavelet`.

## Formalization Notes

In `arXiv:2506.14814v1`, Subsection 2.2.1, Eqs. `\eqref{dual}`–`\eqref{P3_L3}` use the overline
symbol $\overline{\psi}$ in place of Chui's tilde notation $\tilde{\psi}$ for the biorthogonal dual
wavelet: Eq. `\eqref{dual}` defines $\overline{\mathcal{W}_{j,k}(t)} :=
\overline{2^{j/2}\mathcal{W}(2^j t - k)}$ as complex conjugation of the primary atom, and Eqs.
`\eqref{P3_L2}`–`\eqref{P3_L3}` write the wavelet coefficients of a general (possibly
non-orthogonal) wavelet $\psi$ as $\rho_{j,k} = \langle g, \mathcal{W}_{j,k}\rangle$ rather than
$\rho_{j,k} = \langle g, \tilde{\mathcal{W}}_{j,k}\rangle$ against the dual wavelet
$\tilde{\psi}$. For a non-orthonormal Riesz wavelet over $\mathbb{R}$, complex conjugation fixes
$\psi$, whereas the unique biorthogonal dual wavelet $\tilde{\psi}$ differs from $\psi$:
`scaledHaarWavelet` ($\psi = 2\psi_{\mathrm{Haar}}$) satisfies `IsSemiOrthogonalWavelet` with Riesz
constants $C = D = 4$ and unique dual wavelet $\tilde{\psi} = \frac{1}{2}\psi_{\mathrm{Haar}}$, and
`scaledHaarMotherWavelet_not_selfDual` proves both `¬ IsDualWavelet scaledHaarWavelet
scaledHaarWavelet` and the failure of the un-dualized expansion of `haarMotherWavelet` (which
converges to $4\psi_{\mathrm{Haar}}$ rather than $\psi_{\mathrm{Haar}}$), while
`IsDualWavelet` and `hasSum_dualWaveletSeries_scaledHaarWavelet` formalize the repaired dual-wavelet
reconstruction formulas.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContinuousLinearMap

namespace Papers.arxiv_2506_14814

/-! ### Dyadic dilation–translation atoms on $L^2(\mathbb{R})$ -/

private noncomputable def dyadicAffine (j k : ℤ) (t : ℝ) : ℝ :=
  (2 : ℝ) ^ j * t - (k : ℝ)

private lemma dyadicAffine_eq_comp (j k : ℤ) :
    dyadicAffine j k = (fun u : ℝ ↦ u - (k : ℝ)) ∘ (((2 : ℝ) ^ j) • ·) := by
  ext t
  simp [dyadicAffine, smul_eq_mul]

private lemma measurePreserving_dyadicAffine (j k : ℤ) :
    MeasurePreserving (dyadicAffine j k) (volume : Measure ℝ)
      (ENNReal.ofReal ((2 : ℝ) ^ (-j)) • (volume : Measure ℝ)) := by
  have hj0 : (2 : ℝ) ^ j ≠ 0 := by positivity
  have hsmul : MeasurePreserving (((2 : ℝ) ^ j) • ·) (volume : Measure ℝ)
      (ENNReal.ofReal ((2 : ℝ) ^ (-j)) • (volume : Measure ℝ)) := by
    refine ⟨measurable_const_smul _, ?_⟩
    rw [Measure.map_addHaar_smul (volume : Measure ℝ) hj0]
    have hfin : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
    rw [hfin, pow_one, ← zpow_neg, abs_of_pos (by positivity)]
  have hsub : MeasurePreserving (fun u : ℝ ↦ u - (k : ℝ))
      (ENNReal.ofReal ((2 : ℝ) ^ (-j)) • (volume : Measure ℝ))
      (ENNReal.ofReal ((2 : ℝ) ^ (-j)) • (volume : Measure ℝ)) := by
    refine ⟨measurable_sub_const _, ?_⟩
    rw [Measure.map_smul _ (measurable_sub_const _).aemeasurable,
      (measurePreserving_sub_right (volume : Measure ℝ) (k : ℝ)).map_eq]
  rw [dyadicAffine_eq_comp]
  exact hsub.comp hsmul

private lemma quasiMeasurePreserving_dyadicAffine (j k : ℤ) :
    QuasiMeasurePreserving (dyadicAffine j k) (volume : Measure ℝ) (volume : Measure ℝ) := by
  rw [dyadicAffine_eq_comp]
  exact (measurePreserving_sub_right (volume : Measure ℝ) (k : ℝ)).quasiMeasurePreserving.comp
    (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (by positivity))

private lemma memLp_waveletAtomAux (ψ : Lp ℝ 2 (volume : Measure ℝ)) (j k : ℤ) :
    MemLp (fun t : ℝ ↦ (2 : ℝ) ^ ((j : ℝ) / 2) * ψ ((2 : ℝ) ^ j * t - (k : ℝ))) 2
      (volume : Measure ℝ) := by
  have h1 : MemLp ψ 2 (ENNReal.ofReal ((2 : ℝ) ^ (-j)) • (volume : Measure ℝ)) :=
    (Lp.memLp ψ).smul_measure ENNReal.ofReal_ne_top
  have h2 : MemLp (fun t : ℝ ↦ ψ ((2 : ℝ) ^ j * t - (k : ℝ))) 2 (volume : Measure ℝ) :=
    h1.comp_measurePreserving (measurePreserving_dyadicAffine j k)
  exact h2.const_mul ((2 : ℝ) ^ ((j : ℝ) / 2))

/-- Dyadic dilation–translation wavelet atom $t \mapsto 2^{j/2} \psi(2^j t - k)$ in
$L^2(\mathbb{R})$. -/
noncomputable def waveletAtom (ψ : Lp ℝ 2 (volume : Measure ℝ)) (j k : ℤ) :
    Lp ℝ 2 (volume : Measure ℝ) :=
  (memLp_waveletAtomAux ψ j k).toLp
    (fun t : ℝ ↦ (2 : ℝ) ^ ((j : ℝ) / 2) * ψ ((2 : ℝ) ^ j * t - (k : ℝ)))

/-- Almost-everywhere pointwise formula for `waveletAtom`. -/
theorem waveletAtom_ae_eq (ψ : Lp ℝ 2 (volume : Measure ℝ)) (j k : ℤ) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      waveletAtom ψ j k t = (2 : ℝ) ^ ((j : ℝ) / 2) * ψ ((2 : ℝ) ^ j * t - (k : ℝ)) :=
  MemLp.coeFn_toLp (memLp_waveletAtomAux ψ j k)

/-- At scale $j = 0$ and shift $k = 0$, `waveletAtom` is the identity on $L^2(\mathbb{R})$. -/
@[simp, grind =]
theorem waveletAtom_zero_zero (ψ : Lp ℝ 2 (volume : Measure ℝ)) :
    waveletAtom ψ 0 0 = ψ := by
  rw [Lp.ext_iff]
  filter_upwards [waveletAtom_ae_eq ψ 0 0] with t ht
  simp [ht]

/-- `waveletAtom` maps the zero function to zero at every scale and shift. -/
@[simp, grind =]
theorem waveletAtom_zero (j k : ℤ) :
    waveletAtom 0 j k = 0 := by
  rw [Lp.ext_iff]
  have h0 : ((0 : Lp ℝ 2 (volume : Measure ℝ)) : ℝ → ℝ) ∘ dyadicAffine j k =ᵐ[volume] 0 :=
    (Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)).comp_tendsto
      (quasiMeasurePreserving_dyadicAffine j k).tendsto_ae
  filter_upwards [waveletAtom_ae_eq 0 j k, h0, Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with t ht h0t
    hzt
  have h0t' : (0 : Lp ℝ 2 (volume : Measure ℝ)) ((2 : ℝ) ^ j * t - (k : ℝ)) = 0 := h0t
  simp only [Pi.zero_apply] at hzt
  rw [ht, h0t', mul_zero, hzt]

/-- `waveletAtom` preserves addition in $L^2(\mathbb{R})$. -/
@[simp, grind =]
theorem waveletAtom_add (ψ₁ ψ₂ : Lp ℝ 2 (volume : Measure ℝ)) (j k : ℤ) :
    waveletAtom (ψ₁ + ψ₂) j k = waveletAtom ψ₁ j k + waveletAtom ψ₂ j k := by
  rw [Lp.ext_iff]
  have hcomp : ((ψ₁ + ψ₂ : Lp ℝ 2 (volume : Measure ℝ)) : ℝ → ℝ) ∘ dyadicAffine j k =ᵐ[volume]
      (ψ₁ + ψ₂ : ℝ → ℝ) ∘ dyadicAffine j k :=
    (Lp.coeFn_add ψ₁ ψ₂).comp_tendsto (quasiMeasurePreserving_dyadicAffine j k).tendsto_ae
  filter_upwards [waveletAtom_ae_eq (ψ₁ + ψ₂) j k, waveletAtom_ae_eq ψ₁ j k,
    waveletAtom_ae_eq ψ₂ j k, Lp.coeFn_add (waveletAtom ψ₁ j k) (waveletAtom ψ₂ j k),
    hcomp] with t ht ht₁ ht₂ hadd hct
  have hct' : (ψ₁ + ψ₂ : Lp ℝ 2 (volume : Measure ℝ)) ((2 : ℝ) ^ j * t - (k : ℝ)) =
      ψ₁ ((2 : ℝ) ^ j * t - (k : ℝ)) + ψ₂ ((2 : ℝ) ^ j * t - (k : ℝ)) := hct
  change waveletAtom (ψ₁ + ψ₂) j k t = (waveletAtom ψ₁ j k + waveletAtom ψ₂ j k : Lp ℝ 2 volume) t
  rw [ht, hct', mul_add, ← ht₁, ← ht₂, hadd]
  rfl

/-- `waveletAtom` commutes with real scalar multiplication in $L^2(\mathbb{R})$. -/
@[simp, grind =]
theorem waveletAtom_smul (c : ℝ) (ψ : Lp ℝ 2 (volume : Measure ℝ)) (j k : ℤ) :
    waveletAtom (c • ψ) j k = c • waveletAtom ψ j k := by
  rw [Lp.ext_iff]
  have hcomp : ((c • ψ : Lp ℝ 2 (volume : Measure ℝ)) : ℝ → ℝ) ∘ dyadicAffine j k =ᵐ[volume]
      (c • (ψ : ℝ → ℝ)) ∘ dyadicAffine j k :=
    (Lp.coeFn_smul c ψ).comp_tendsto (quasiMeasurePreserving_dyadicAffine j k).tendsto_ae
  filter_upwards [waveletAtom_ae_eq (c • ψ) j k, waveletAtom_ae_eq ψ j k,
    Lp.coeFn_smul c (waveletAtom ψ j k), hcomp] with t ht ht₀ hsmul hct
  have hct' : (c • ψ : Lp ℝ 2 (volume : Measure ℝ)) ((2 : ℝ) ^ j * t - (k : ℝ)) =
      c * ψ ((2 : ℝ) ^ j * t - (k : ℝ)) := hct
  change waveletAtom (c • ψ) j k t = (c • waveletAtom ψ j k : Lp ℝ 2 volume) t
  rw [ht, hct', hsmul]
  simp only [Pi.smul_apply, smul_eq_mul, ht₀]
  ring

/-- `waveletAtom` preserves subtraction in $L^2(\mathbb{R})$. -/
@[simp, grind =]
theorem waveletAtom_sub (ψ₁ ψ₂ : Lp ℝ 2 (volume : Measure ℝ)) (j k : ℤ) :
    waveletAtom (ψ₁ - ψ₂) j k = waveletAtom ψ₁ j k - waveletAtom ψ₂ j k := by
  rw [sub_eq_add_neg, waveletAtom_add, ← neg_one_smul ℝ ψ₂, waveletAtom_smul, neg_one_smul,
    ← sub_eq_add_neg]

/-- Dyadic dilation and translation preserve the $L^2(\mathbb{R})$ norm. -/
theorem norm_waveletAtom (ψ : Lp ℝ 2 (volume : Measure ℝ)) (j k : ℤ) :
    ‖waveletAtom ψ j k‖ = ‖ψ‖ := by
  simp only [Lp.norm_def]
  congr 1
  rw [eLpNorm_congr_ae (waveletAtom_ae_eq ψ j k)]
  change eLpNorm (((2 : ℝ) ^ ((j : ℝ) / 2)) • (ψ ∘ dyadicAffine j k)) 2 volume =
    eLpNorm ψ 2 volume
  have hmeas : AEStronglyMeasurable ψ (ENNReal.ofReal ((2 : ℝ) ^ (-j)) • (volume : Measure ℝ)) :=
    ((Lp.memLp ψ).smul_measure ENNReal.ofReal_ne_top).aestronglyMeasurable
  rw [eLpNorm_const_smul,
    eLpNorm_comp_measurePreserving hmeas (measurePreserving_dyadicAffine j k),
    eLpNorm_smul_measure_of_ne_zero (by positivity) ψ 2 volume]
  have hscale : ‖(2 : ℝ) ^ ((j : ℝ) / 2)‖ₑ *
      ENNReal.ofReal ((2 : ℝ) ^ (-j)) ^ (1 / (2 : ℝ≥0∞)).toReal = 1 := by
    have hpos1 : 0 ≤ (2 : ℝ) ^ ((j : ℝ) / 2) := by positivity
    have hpos2 : 0 < (2 : ℝ) ^ (-j) := by positivity
    have htoReal : (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
    rw [Real.eNorm_of_nonneg hpos1, htoReal, ENNReal.ofReal_rpow_of_pos hpos2,
      ← ENNReal.ofReal_mul hpos1]
    have hmul : (2 : ℝ) ^ ((j : ℝ) / 2) * ((2 : ℝ) ^ (-j)) ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_intCast (2 : ℝ) (-j), ← Real.rpow_mul (by positivity),
        ← Real.rpow_add (by positivity)]
      have hexp : (j : ℝ) / 2 + ↑(-j) * (1 / 2 : ℝ) = 0 := by push_cast; ring
      rw [hexp, Real.rpow_zero]
    rw [hmul, ENNReal.ofReal_one]
  rw [smul_eq_mul, ← mul_assoc, hscale, one_mul]

/-! ### Orthogonal wavelets, R-functions, dual wavelets, and semi-orthogonal wavelets -/

/-- A function $\psi \in L^2(\mathbb{R})$ is an orthogonal wavelet if its dyadic dilation–shift
family $\{\psi_{j,k}\}_{j,k \in \mathbb{Z}}$ is orthonormal and has dense linear span in
$L^2(\mathbb{R})$. -/
@[expose]
def IsOrthogonalWavelet (ψ : Lp ℝ 2 (volume : Measure ℝ)) : Prop :=
  Orthonormal ℝ (fun p : ℤ × ℤ ↦ waveletAtom ψ p.1 p.2) ∧
    (Submodule.span ℝ (Set.range fun p : ℤ × ℤ ↦ waveletAtom ψ p.1 p.2)).topologicalClosure = ⊤

/-- Unfolding theorem for `IsOrthogonalWavelet`. -/
theorem isOrthogonalWavelet_def (ψ : Lp ℝ 2 (volume : Measure ℝ)) :
    IsOrthogonalWavelet ψ =
      (Orthonormal ℝ (fun p : ℤ × ℤ ↦ waveletAtom ψ p.1 p.2) ∧
        (Submodule.span ℝ
          (Set.range fun p : ℤ × ℤ ↦ waveletAtom ψ p.1 p.2)).topologicalClosure = ⊤) := by
  rfl

/-- Characterization of `IsOrthogonalWavelet`. -/
@[simp, grind =]
theorem isOrthogonalWavelet_iff (ψ : Lp ℝ 2 (volume : Measure ℝ)) :
    IsOrthogonalWavelet ψ ↔
      Orthonormal ℝ (fun p : ℤ × ℤ ↦ waveletAtom ψ p.1 p.2) ∧
        (Submodule.span ℝ
          (Set.range fun p : ℤ × ℤ ↦ waveletAtom ψ p.1 p.2)).topologicalClosure = ⊤ := by
  rfl

/-- Every orthogonal wavelet has unit $L^2(\mathbb{R})$ norm. -/
theorem IsOrthogonalWavelet.norm_eq_one {ψ : Lp ℝ 2 (volume : Measure ℝ)}
    (hψ : IsOrthogonalWavelet ψ) : ‖ψ‖ = 1 := by
  simpa [waveletAtom_zero_zero] using hψ.1.1 (0, 0)

/-- Kronecker-delta inner-product relation $\langle \psi_{j,k}, \psi_{l,m}\rangle =
\delta_{j,l}\delta_{k,m}$ for an orthogonal wavelet. -/
theorem IsOrthogonalWavelet.inner_waveletAtom {ψ : Lp ℝ 2 (volume : Measure ℝ)}
    (hψ : IsOrthogonalWavelet ψ) (j k l m : ℤ) :
    ⟪waveletAtom ψ j k, waveletAtom ψ l m⟫_ℝ = if j = l ∧ k = m then 1 else 0 := by
  have horth := orthonormal_iff_ite.mp hψ.1 (j, k) (l, m)
  simpa [Prod.mk.injEq] using horth

/-- Unconditionally convergent orthogonal wavelet series expansion in $L^2(\mathbb{R})$. -/
theorem IsOrthogonalWavelet.hasSum_waveletSeries {ψ : Lp ℝ 2 (volume : Measure ℝ)}
    (hψ : IsOrthogonalWavelet ψ) (g : Lp ℝ 2 (volume : Measure ℝ)) :
    HasSum (fun p : ℤ × ℤ ↦ ⟪waveletAtom ψ p.1 p.2, g⟫_ℝ • waveletAtom ψ p.1 p.2) g := by
  let b : HilbertBasis (ℤ × ℤ) ℝ (Lp ℝ 2 (volume : Measure ℝ)) :=
    HilbertBasis.mk hψ.1 hψ.2.ge
  have hb : ⇑b = fun p : ℤ × ℤ ↦ waveletAtom ψ p.1 p.2 := HilbertBasis.coe_mk hψ.1 hψ.2.ge
  have hrepr : ∀ p : ℤ × ℤ, b.repr g p = ⟪waveletAtom ψ p.1 p.2, g⟫_ℝ := fun p ↦ by
    rw [b.repr_apply_apply, hb]
  simpa [hb, hrepr] using b.hasSum_repr g

/-- A function $\psi \in L^2(\mathbb{R})$ is an R-function if its dyadic dilation–shift family has
dense linear span in $L^2(\mathbb{R})$ and satisfies two-sided Riesz frame/basis bounds over
$\ell^2(\mathbb{Z} \times \mathbb{Z})$. -/
@[expose]
def IsRFunction (ψ : Lp ℝ 2 (volume : Measure ℝ)) : Prop :=
  (Submodule.span ℝ (Set.range fun p : ℤ × ℤ ↦ waveletAtom ψ p.1 p.2)).topologicalClosure = ⊤ ∧
    ∃ C D : ℝ, 0 < C ∧ C ≤ D ∧ ∀ ρ : lp (fun _ : ℤ × ℤ ↦ ℝ) 2,
      ∃ s : Lp ℝ 2 (volume : Measure ℝ),
        HasSum (fun p : ℤ × ℤ ↦ (ρ p) • waveletAtom ψ p.1 p.2) s ∧
          C * ‖ρ‖ ^ 2 ≤ ‖s‖ ^ 2 ∧ ‖s‖ ^ 2 ≤ D * ‖ρ‖ ^ 2

/-- Unfolding theorem for `IsRFunction`. -/
theorem isRFunction_def (ψ : Lp ℝ 2 (volume : Measure ℝ)) :
    IsRFunction ψ =
      ((Submodule.span ℝ
          (Set.range fun p : ℤ × ℤ ↦ waveletAtom ψ p.1 p.2)).topologicalClosure = ⊤ ∧
        ∃ C D : ℝ, 0 < C ∧ C ≤ D ∧ ∀ ρ : lp (fun _ : ℤ × ℤ ↦ ℝ) 2,
          ∃ s : Lp ℝ 2 (volume : Measure ℝ),
            HasSum (fun p : ℤ × ℤ ↦ (ρ p) • waveletAtom ψ p.1 p.2) s ∧
              C * ‖ρ‖ ^ 2 ≤ ‖s‖ ^ 2 ∧ ‖s‖ ^ 2 ≤ D * ‖ρ‖ ^ 2) := by
  rfl

/-- Characterization of `IsRFunction`. -/
@[simp, grind =]
theorem isRFunction_iff (ψ : Lp ℝ 2 (volume : Measure ℝ)) :
    IsRFunction ψ ↔
      (Submodule.span ℝ
          (Set.range fun p : ℤ × ℤ ↦ waveletAtom ψ p.1 p.2)).topologicalClosure = ⊤ ∧
        ∃ C D : ℝ, 0 < C ∧ C ≤ D ∧ ∀ ρ : lp (fun _ : ℤ × ℤ ↦ ℝ) 2,
          ∃ s : Lp ℝ 2 (volume : Measure ℝ),
            HasSum (fun p : ℤ × ℤ ↦ (ρ p) • waveletAtom ψ p.1 p.2) s ∧
              C * ‖ρ‖ ^ 2 ≤ ‖s‖ ^ 2 ∧ ‖s‖ ^ 2 ≤ D * ‖ρ‖ ^ 2 := by
  rfl

/-- Squared norm on $\ell^2(\mathbb{Z} \times \mathbb{Z})$ equals the iterated doubly bi-infinite
series $\sum_{j \in \mathbb{Z}} \sum_{k \in \mathbb{Z}} |\rho_{j,k}|^2$. -/
theorem lp_two_norm_sq_eq_tsum (ρ : lp (fun _ : ℤ × ℤ ↦ ℝ) 2) :
    ‖ρ‖ ^ 2 = ∑' j : ℤ, ∑' k : ℤ, |ρ (j, k)| ^ 2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have htsum := lp.norm_rpow_eq_tsum hp ρ
  have htoReal : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  rw [htoReal, Real.rpow_two] at htsum
  have hfun : (fun p : ℤ × ℤ ↦ ‖ρ p‖ ^ (2 : ℝ)) = fun p : ℤ × ℤ ↦ |ρ p| ^ 2 := by
    ext p
    rw [Real.rpow_two, Real.norm_eq_abs]
  rw [hfun] at htsum
  have hsum : Summable (fun p : ℤ × ℤ ↦ |ρ p| ^ 2) := by
    have hm := lp.memℓp ρ
    rw [memℓp_gen_iff hp] at hm
    simpa [htoReal, Real.rpow_two, Real.norm_eq_abs] using hm
  rw [htsum, hsum.tsum_prod' fun j ↦ hsum.comp_injective (Prod.mk_right_injective j)]

/-- Every orthogonal wavelet is an R-function with tight Riesz bounds $C = D = 1$. -/
theorem IsOrthogonalWavelet.isRFunction {ψ : Lp ℝ 2 (volume : Measure ℝ)}
    (hψ : IsOrthogonalWavelet ψ) : IsRFunction ψ := by
  refine ⟨hψ.2, 1, 1, zero_lt_one, le_rfl, fun ρ ↦ ?_⟩
  let b : HilbertBasis (ℤ × ℤ) ℝ (Lp ℝ 2 (volume : Measure ℝ)) :=
    HilbertBasis.mk hψ.1 hψ.2.ge
  have hb : ⇑b = fun p : ℤ × ℤ ↦ waveletAtom ψ p.1 p.2 := HilbertBasis.coe_mk hψ.1 hψ.2.ge
  refine ⟨b.repr.symm ρ, ?_, ?_, ?_⟩
  · simpa [hb] using b.hasSum_repr_symm ρ
  · simp
  · simp

private lemma eq_zero_of_forall_inner_waveletAtom_eq_zero
    {ψ g : Lp ℝ 2 (volume : Measure ℝ)}
    (hspan : (Submodule.span ℝ
      (Set.range fun p : ℤ × ℤ ↦ waveletAtom ψ p.1 p.2)).topologicalClosure = ⊤)
    (hg : ∀ j k : ℤ, ⟪waveletAtom ψ j k, g⟫_ℝ = 0) : g = 0 := by
  let S := Submodule.span ℝ (Set.range fun p : ℤ × ℤ ↦ waveletAtom ψ p.1 p.2)
  have hgS : g ∈ Sᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨⟨j, k⟩, rfl⟩
      exact hg j k
    · exact inner_zero_left g
    · intro x y _ _ hx hy
      rw [inner_add_left, hx, hy, add_zero]
    · intro c x _ hx
      rw [inner_smul_left, hx, mul_zero]
  have hgCl : g ∈ S.topologicalClosureᗮ := by
    rwa [S.orthogonal_closure]
  rw [hspan, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hgCl
  exact hgCl

private noncomputable def rieszSynthesisCLM {ψ : Lp ℝ 2 (volume : Measure ℝ)}
    {C D : ℝ} (hC : 0 < C) (hCD : C ≤ D)
    (hR : ∀ ρ : lp (fun _ : ℤ × ℤ ↦ ℝ) 2, ∃ s : Lp ℝ 2 (volume : Measure ℝ),
      HasSum (fun p : ℤ × ℤ ↦ (ρ p) • waveletAtom ψ p.1 p.2) s ∧
        C * ‖ρ‖ ^ 2 ≤ ‖s‖ ^ 2 ∧ ‖s‖ ^ 2 ≤ D * ‖ρ‖ ^ 2) :
    lp (fun _ : ℤ × ℤ ↦ ℝ) 2 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) := by
  have hSumm : ∀ ρ : lp (fun _ : ℤ × ℤ ↦ ℝ) 2,
      HasSum (fun p : ℤ × ℤ ↦ (ρ p) • waveletAtom ψ p.1 p.2)
        (∑' p : ℤ × ℤ, (ρ p) • waveletAtom ψ p.1 p.2) := by
    intro ρ
    obtain ⟨s, hs, _, _⟩ := hR ρ
    exact hs.summable.hasSum
  let Tlin : lp (fun _ : ℤ × ℤ ↦ ℝ) 2 →ₗ[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
    { toFun := fun ρ ↦ ∑' p : ℤ × ℤ, (ρ p) • waveletAtom ψ p.1 p.2
      map_add' := fun ρ₁ ρ₂ ↦ by
        have h12 := (hSumm ρ₁).add (hSumm ρ₂)
        have hfun : (fun p : ℤ × ℤ ↦ ((ρ₁ + ρ₂) p) • waveletAtom ψ p.1 p.2) =
            fun p : ℤ × ℤ ↦ (ρ₁ p) • waveletAtom ψ p.1 p.2 + (ρ₂ p) • waveletAtom ψ p.1 p.2 :=
          funext fun p ↦ by simp [add_smul]
        rw [← hfun] at h12
        exact h12.tsum_eq
      map_smul' := fun c ρ ↦ by
        have hc := (hSumm ρ).const_smul c
        have hfun : (fun p : ℤ × ℤ ↦ ((c • ρ) p) • waveletAtom ψ p.1 p.2) =
            fun p : ℤ × ℤ ↦ c • ((ρ p) • waveletAtom ψ p.1 p.2) :=
          funext fun p ↦ by simp [mul_smul]
        rw [← hfun] at hc
        simpa using hc.tsum_eq }
  refine Tlin.mkContinuous (Real.sqrt D) fun ρ ↦ ?_
  obtain ⟨s, hs, _, hupper⟩ := hR ρ
  have hts : Tlin ρ = s := (hSumm ρ).unique hs
  rw [hts]
  have hD0 : 0 ≤ D := le_trans hC.le hCD
  rw [← Real.sqrt_sq (norm_nonneg s), ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg D)
    (norm_nonneg ρ)), mul_pow, Real.sq_sqrt hD0]
  exact Real.sqrt_le_sqrt hupper

private lemma rieszSynthesisCLM_hasSum {ψ : Lp ℝ 2 (volume : Measure ℝ)}
    {C D : ℝ} (hC : 0 < C) (hCD : C ≤ D)
    (hR : ∀ ρ : lp (fun _ : ℤ × ℤ ↦ ℝ) 2, ∃ s : Lp ℝ 2 (volume : Measure ℝ),
      HasSum (fun p : ℤ × ℤ ↦ (ρ p) • waveletAtom ψ p.1 p.2) s ∧
        C * ‖ρ‖ ^ 2 ≤ ‖s‖ ^ 2 ∧ ‖s‖ ^ 2 ≤ D * ‖ρ‖ ^ 2)
    (ρ : lp (fun _ : ℤ × ℤ ↦ ℝ) 2) :
    HasSum (fun p : ℤ × ℤ ↦ (ρ p) • waveletAtom ψ p.1 p.2)
      (rieszSynthesisCLM hC hCD hR ρ) := by
  obtain ⟨s, hs, _, _⟩ := hR ρ
  exact hs.summable.hasSum

private lemma rieszSynthesisCLM_single {ψ : Lp ℝ 2 (volume : Measure ℝ)}
    {C D : ℝ} (hC : 0 < C) (hCD : C ≤ D)
    (hR : ∀ ρ : lp (fun _ : ℤ × ℤ ↦ ℝ) 2, ∃ s : Lp ℝ 2 (volume : Measure ℝ),
      HasSum (fun p : ℤ × ℤ ↦ (ρ p) • waveletAtom ψ p.1 p.2) s ∧
        C * ‖ρ‖ ^ 2 ≤ ‖s‖ ^ 2 ∧ ‖s‖ ^ 2 ≤ D * ‖ρ‖ ^ 2)
    (p : ℤ × ℤ) :
    rieszSynthesisCLM hC hCD hR (lp.single (E := fun _ : ℤ × ℤ ↦ ℝ) 2 p (1 : ℝ)) =
      waveletAtom ψ p.1 p.2 := by
  classical
  let ep : lp (fun _ : ℤ × ℤ ↦ ℝ) 2 := lp.single (E := fun _ : ℤ × ℤ ↦ ℝ) 2 p (1 : ℝ)
  have hs := rieszSynthesisCLM_hasSum hC hCD hR ep
  have hite : HasSum (fun q : ℤ × ℤ ↦ if q = p then waveletAtom ψ p.1 p.2 else 0)
      (waveletAtom ψ p.1 p.2) := hasSum_ite_eq p (waveletAtom ψ p.1 p.2)
  have hfun : (fun q : ℤ × ℤ ↦ (ep q) • waveletAtom ψ q.1 q.2) =
      fun q : ℤ × ℤ ↦ if q = p then waveletAtom ψ p.1 p.2 else 0 := by
    refine funext fun q ↦ ?_
    by_cases hqp : q = p
    · subst hqp
      have h1 : ep q = (1 : ℝ) := lp.single_apply_self (E := fun _ : ℤ × ℤ ↦ ℝ) 2 q (1 : ℝ)
      simp [h1]
    · have h0 : ep q = (0 : ℝ) := lp.single_apply_ne (E := fun _ : ℤ × ℤ ↦ ℝ) 2 p (1 : ℝ) hqp
      simp [hqp, h0]
  rw [hfun] at hs
  exact hs.unique hite

private noncomputable def rieszSynthesisCLE {ψ : Lp ℝ 2 (volume : Measure ℝ)}
    (hspan : (Submodule.span ℝ
      (Set.range fun p : ℤ × ℤ ↦ waveletAtom ψ p.1 p.2)).topologicalClosure = ⊤)
    {C D : ℝ} (hC : 0 < C) (hCD : C ≤ D)
    (hR : ∀ ρ : lp (fun _ : ℤ × ℤ ↦ ℝ) 2, ∃ s : Lp ℝ 2 (volume : Measure ℝ),
      HasSum (fun p : ℤ × ℤ ↦ (ρ p) • waveletAtom ψ p.1 p.2) s ∧
        C * ‖ρ‖ ^ 2 ≤ ‖s‖ ^ 2 ∧ ‖s‖ ^ 2 ≤ D * ‖ρ‖ ^ 2) :
    lp (fun _ : ℤ × ℤ ↦ ℝ) 2 ≃L[ℝ] Lp ℝ 2 (volume : Measure ℝ) := by
  let T := rieszSynthesisCLM hC hCD hR
  have hlower : ∀ ρ : lp (fun _ : ℤ × ℤ ↦ ℝ) 2, ‖ρ‖ ≤ (Real.sqrt C)⁻¹ * ‖T ρ‖ := by
    intro ρ
    obtain ⟨s, hs, hlow, _⟩ := hR ρ
    have hts : T ρ = s := (rieszSynthesisCLM_hasSum hC hCD hR ρ).unique hs
    rw [hts]
    have hsq : Real.sqrt C * ‖ρ‖ ≤ ‖s‖ := by
      rw [← Real.sqrt_sq (norm_nonneg s), ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg C)
        (norm_nonneg ρ)), mul_pow, Real.sq_sqrt hC.le]
      exact Real.sqrt_le_sqrt hlow
    have hsqrtC : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
    exact (le_inv_mul_iff₀ hsqrtC).mpr hsq
  have hanti : AntilipschitzWith ⟨(Real.sqrt C)⁻¹, by positivity⟩ T :=
    T.antilipschitz_of_bound hlower
  have hdense : (LinearMap.range T.toLinearMap).topologicalClosure = ⊤ := by
    have hsub : Submodule.span ℝ (Set.range fun p : ℤ × ℤ ↦ waveletAtom ψ p.1 p.2) ≤
        LinearMap.range T.toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      exact ⟨lp.single 2 p (1 : ℝ), rieszSynthesisCLM_single hC hCD hR p⟩
    exact eq_top_iff.mpr (hspan.ge.trans (Submodule.topologicalClosure_mono hsub))
  have hbij : Function.Bijective T :=
    (T.bijective_iff_dense_range_and_antilipschitz).mpr ⟨hdense, _, hanti⟩
  exact ContinuousLinearEquiv.ofBijective T
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)

/-- Every R-function $\psi \in L^2(\mathbb{R})$ admits a unique biorthogonal dual family
$\{w^{j,k}\}_{j,k \in \mathbb{Z}}$ in $L^2(\mathbb{R})$ satisfying $\langle \psi_{j,k}, w^{l,m}
\rangle = \delta_{j,l}\delta_{k,m}$, and every $g \in L^2(\mathbb{R})$ expands unconditionally as
$g = \sum_{j,k} \langle \psi_{j,k}, g\rangle w^{j,k}$. -/
theorem existsUnique_rieszDualFamily {ψ : Lp ℝ 2 (volume : Measure ℝ)} (hψ : IsRFunction ψ) :
    ∃! dualFam : ℤ × ℤ → Lp ℝ 2 (volume : Measure ℝ),
      (∀ j k l m : ℤ,
        ⟪waveletAtom ψ j k, dualFam (l, m)⟫_ℝ = if j = l ∧ k = m then 1 else 0) ∧
      (∀ g : Lp ℝ 2 (volume : Measure ℝ),
        HasSum (fun p : ℤ × ℤ ↦ ⟪waveletAtom ψ p.1 p.2, g⟫_ℝ • dualFam p) g) := by
  classical
  rcases hψ with ⟨hspan, C, D, hC, hCD, hR⟩
  let e := rieszSynthesisCLE hspan hC hCD hR
  let S : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] lp (fun _ : ℤ × ℤ ↦ ℝ) 2 :=
    e.symm.toContinuousLinearMap
  let Sadj := ContinuousLinearMap.adjoint S
  let dualFam : ℤ × ℤ → Lp ℝ 2 (volume : Measure ℝ) :=
    fun p ↦ Sadj (lp.single (E := fun _ : ℤ × ℤ ↦ ℝ) 2 p (1 : ℝ))
  have he_single : ∀ p : ℤ × ℤ,
      e (lp.single (E := fun _ : ℤ × ℤ ↦ ℝ) 2 p (1 : ℝ)) = waveletAtom ψ p.1 p.2 :=
    rieszSynthesisCLM_single hC hCD hR
  have hbio : ∀ j k l m : ℤ,
      ⟪waveletAtom ψ j k, dualFam (l, m)⟫_ℝ = if j = l ∧ k = m then 1 else 0 := by
    intro j k l m
    change ⟪waveletAtom ψ j k, Sadj (lp.single (E := fun _ : ℤ × ℤ ↦ ℝ) 2 (l, m) (1 : ℝ))⟫_ℝ = _
    rw [← he_single (j, k), ContinuousLinearMap.adjoint_inner_right]
    have hSe : S (e (lp.single (E := fun _ : ℤ × ℤ ↦ ℝ) 2 (j, k) (1 : ℝ))) =
        lp.single (E := fun _ : ℤ × ℤ ↦ ℝ) 2 (j, k) (1 : ℝ) :=
      e.symm_apply_apply _
    rw [hSe, lp.inner_single_left, lp.single_apply, Pi.single_apply]
    simp [Prod.mk.injEq]
  have hexp : ∀ g : Lp ℝ 2 (volume : Measure ℝ),
      HasSum (fun p : ℤ × ℤ ↦ ⟪waveletAtom ψ p.1 p.2, g⟫_ℝ • dualFam p) g := by
    intro g
    let ρ : lp (fun _ : ℤ × ℤ ↦ ℝ) 2 := ContinuousLinearMap.adjoint e.toContinuousLinearMap g
    have hρ : ∀ p : ℤ × ℤ, ρ p = ⟪waveletAtom ψ p.1 p.2, g⟫_ℝ := by
      intro p
      have h1 : ⟪lp.single (E := fun _ : ℤ × ℤ ↦ ℝ) 2 p (1 : ℝ), ρ⟫_ℝ = ρ p := by
        rw [lp.inner_single_left]
        simp
      rw [← h1, ContinuousLinearMap.adjoint_inner_right]
      change ⟪e (lp.single (E := fun _ : ℤ × ℤ ↦ ℝ) 2 p (1 : ℝ)), g⟫_ℝ = _
      rw [he_single p]
    have hsingle : HasSum (fun p : ℤ × ℤ ↦ lp.single 2 p (ρ p)) ρ :=
      lp.hasSum_single ENNReal.ofNat_ne_top ρ
    have mapped := hsingle.mapL Sadj
    have hterm : (fun p : ℤ × ℤ ↦ Sadj (lp.single 2 p (ρ p))) =
        fun p : ℤ × ℤ ↦ ⟪waveletAtom ψ p.1 p.2, g⟫_ℝ • dualFam p := by
      refine funext fun p ↦ ?_
      have hsmul : lp.single (E := fun _ : ℤ × ℤ ↦ ℝ) 2 p (ρ p) =
          (ρ p) • lp.single 2 p (1 : ℝ) := by
        rw [← lp.single_smul, smul_eq_mul, mul_one]
      rw [hsmul, map_smul, hρ p]
    have hlim : Sadj ρ = g := by
      refine ext_inner_left ℝ fun x ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
      change ⟪e (e.symm x), g⟫_ℝ = ⟪x, g⟫_ℝ
      rw [e.apply_symm_apply]
    rwa [hterm, hlim] at mapped
  refine ⟨dualFam, ⟨hbio, hexp⟩, fun dualFam' ⟨hbio', _⟩ ↦ ?_⟩
  refine funext fun ⟨l, m⟩ ↦ ?_
  have hdiff : dualFam' (l, m) - dualFam (l, m) = 0 := by
    refine eq_zero_of_forall_inner_waveletAtom_eq_zero hspan fun j k ↦ ?_
    rw [inner_sub_right, hbio' j k l m, hbio j k l m, sub_self]
  exact sub_eq_zero.mp hdiff

/-- Two R-functions $\psi, \tilde{\psi} \in L^2(\mathbb{R})$ form a dual wavelet pair if their
dyadic dilation–shift families are mutually biorthogonal and generate dual unconditionally
convergent wavelet series expansions on $L^2(\mathbb{R})$. -/
@[expose]
def IsDualWavelet (ψ ψDual : Lp ℝ 2 (volume : Measure ℝ)) : Prop :=
  IsRFunction ψ ∧ IsRFunction ψDual ∧
    (∀ j k l m : ℤ,
      ⟪waveletAtom ψ j k, waveletAtom ψDual l m⟫_ℝ = if j = l ∧ k = m then 1 else 0) ∧
    (∀ g : Lp ℝ 2 (volume : Measure ℝ),
      HasSum (fun p : ℤ × ℤ ↦ ⟪waveletAtom ψ p.1 p.2, g⟫_ℝ • waveletAtom ψDual p.1 p.2) g) ∧
    (∀ g : Lp ℝ 2 (volume : Measure ℝ),
      HasSum (fun p : ℤ × ℤ ↦ ⟪waveletAtom ψDual p.1 p.2, g⟫_ℝ • waveletAtom ψ p.1 p.2) g)

/-- Unfolding theorem for `IsDualWavelet`. -/
theorem isDualWavelet_def (ψ ψDual : Lp ℝ 2 (volume : Measure ℝ)) :
    IsDualWavelet ψ ψDual =
      (IsRFunction ψ ∧ IsRFunction ψDual ∧
        (∀ j k l m : ℤ,
          ⟪waveletAtom ψ j k, waveletAtom ψDual l m⟫_ℝ = if j = l ∧ k = m then 1 else 0) ∧
        (∀ g : Lp ℝ 2 (volume : Measure ℝ),
          HasSum (fun p : ℤ × ℤ ↦ ⟪waveletAtom ψ p.1 p.2, g⟫_ℝ • waveletAtom ψDual p.1 p.2) g) ∧
        (∀ g : Lp ℝ 2 (volume : Measure ℝ),
          HasSum
            (fun p : ℤ × ℤ ↦ ⟪waveletAtom ψDual p.1 p.2, g⟫_ℝ • waveletAtom ψ p.1 p.2) g)) := by
  rfl

/-- Characterization of `IsDualWavelet`. -/
@[simp, grind =]
theorem isDualWavelet_iff (ψ ψDual : Lp ℝ 2 (volume : Measure ℝ)) :
    IsDualWavelet ψ ψDual ↔
      IsRFunction ψ ∧ IsRFunction ψDual ∧
        (∀ j k l m : ℤ,
          ⟪waveletAtom ψ j k, waveletAtom ψDual l m⟫_ℝ = if j = l ∧ k = m then 1 else 0) ∧
        (∀ g : Lp ℝ 2 (volume : Measure ℝ),
          HasSum (fun p : ℤ × ℤ ↦ ⟪waveletAtom ψ p.1 p.2, g⟫_ℝ • waveletAtom ψDual p.1 p.2) g) ∧
        (∀ g : Lp ℝ 2 (volume : Measure ℝ),
          HasSum
            (fun p : ℤ × ℤ ↦ ⟪waveletAtom ψDual p.1 p.2, g⟫_ℝ • waveletAtom ψ p.1 p.2) g) := by
  rfl

/-- An R-function $\psi \in L^2(\mathbb{R})$ is a wavelet if it admits a dual wavelet
$\tilde{\psi} \in L^2(\mathbb{R})$. -/
@[expose]
def IsWavelet (ψ : Lp ℝ 2 (volume : Measure ℝ)) : Prop :=
  IsRFunction ψ ∧ ∃ ψDual : Lp ℝ 2 (volume : Measure ℝ), IsDualWavelet ψ ψDual

/-- Unfolding theorem for `IsWavelet`. -/
theorem isWavelet_def (ψ : Lp ℝ 2 (volume : Measure ℝ)) :
    IsWavelet ψ =
      (IsRFunction ψ ∧ ∃ ψDual : Lp ℝ 2 (volume : Measure ℝ), IsDualWavelet ψ ψDual) := by
  rfl

/-- Characterization of `IsWavelet`. -/
@[simp, grind =]
theorem isWavelet_iff (ψ : Lp ℝ 2 (volume : Measure ℝ)) :
    IsWavelet ψ ↔
      IsRFunction ψ ∧ ∃ ψDual : Lp ℝ 2 (volume : Measure ℝ), IsDualWavelet ψ ψDual := by
  rfl

/-- Symmetry of the dual-wavelet relation on $L^2(\mathbb{R})$. -/
theorem IsDualWavelet.symm {ψ ψDual : Lp ℝ 2 (volume : Measure ℝ)}
    (h : IsDualWavelet ψ ψDual) : IsDualWavelet ψDual ψ := by
  rcases h with ⟨hψ, hDual, hbio, hexp1, hexp2⟩
  refine ⟨hDual, hψ, fun j k l m ↦ ?_, hexp2, hexp1⟩
  rw [real_inner_comm, hbio l m j k]
  have hiff : (l = j ∧ m = k) ↔ (j = l ∧ k = m) := by omega
  exact ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Uniqueness of the dual wavelet associated with a wavelet $\psi \in L^2(\mathbb{R})$. -/
theorem IsDualWavelet.eq_of_isDualWavelet {ψ ψ₁ ψ₂ : Lp ℝ 2 (volume : Measure ℝ)}
    (h₁ : IsDualWavelet ψ ψ₁) (h₂ : IsDualWavelet ψ ψ₂) : ψ₁ = ψ₂ := by
  have hdiff : ψ₁ - ψ₂ = 0 := by
    refine eq_zero_of_forall_inner_waveletAtom_eq_zero h₁.1.1 fun j k ↦ ?_
    rw [inner_sub_right, ← waveletAtom_zero_zero ψ₁, ← waveletAtom_zero_zero ψ₂,
      h₁.2.2.1 j k 0 0, h₂.2.2.1 j k 0 0, sub_self]
  exact sub_eq_zero.mp hdiff

/-- Two R-functions whose dyadic dilation–shift families are biorthogonal automatically form a dual
wavelet pair with unconditionally convergent dual series expansions. -/
theorem IsRFunction.isDualWavelet_of_biorthogonal {ψ ψDual : Lp ℝ 2 (volume : Measure ℝ)}
    (hψ : IsRFunction ψ) (hDual : IsRFunction ψDual)
    (hbio : ∀ j k l m : ℤ,
      ⟪waveletAtom ψ j k, waveletAtom ψDual l m⟫_ℝ = if j = l ∧ k = m then 1 else 0) :
    IsDualWavelet ψ ψDual := by
  obtain ⟨d₁, ⟨hd₁_bio, hd₁_exp⟩, _⟩ := existsUnique_rieszDualFamily hψ
  have hd₁_eq : (fun p : ℤ × ℤ ↦ waveletAtom ψDual p.1 p.2) = d₁ := by
    refine funext fun ⟨l, m⟩ ↦ ?_
    refine sub_eq_zero.mp (eq_zero_of_forall_inner_waveletAtom_eq_zero hψ.1 fun j k ↦ ?_)
    rw [inner_sub_right, hbio j k l m, hd₁_bio j k l m, sub_self]
  obtain ⟨d₂, ⟨hd₂_bio, hd₂_exp⟩, _⟩ := existsUnique_rieszDualFamily hDual
  have hd₂_eq : (fun p : ℤ × ℤ ↦ waveletAtom ψ p.1 p.2) = d₂ := by
    refine funext fun ⟨l, m⟩ ↦ ?_
    refine sub_eq_zero.mp (eq_zero_of_forall_inner_waveletAtom_eq_zero hDual.1 fun j k ↦ ?_)
    have hbio' : ⟪waveletAtom ψDual j k, waveletAtom ψ l m⟫_ℝ =
        if j = l ∧ k = m then 1 else 0 := by
      rw [real_inner_comm, hbio l m j k]
      have hiff : (l = j ∧ m = k) ↔ (j = l ∧ k = m) := by omega
      exact ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)
    rw [inner_sub_right, hbio', hd₂_bio j k l m, sub_self]
  refine ⟨hψ, hDual, hbio, ?_, ?_⟩
  · intro g
    simpa [← hd₁_eq] using hd₁_exp g
  · intro g
    simpa [← hd₂_eq] using hd₂_exp g

/-- Every orthogonal wavelet is self-dual. -/
theorem IsOrthogonalWavelet.isDualWavelet_self {ψ : Lp ℝ 2 (volume : Measure ℝ)}
    (hψ : IsOrthogonalWavelet ψ) : IsDualWavelet ψ ψ :=
  ⟨hψ.isRFunction, hψ.isRFunction, hψ.inner_waveletAtom, hψ.hasSum_waveletSeries,
    hψ.hasSum_waveletSeries⟩

/-- Every orthogonal wavelet is a wavelet. -/
theorem IsOrthogonalWavelet.isWavelet {ψ : Lp ℝ 2 (volume : Measure ℝ)}
    (hψ : IsOrthogonalWavelet ψ) : IsWavelet ψ :=
  ⟨hψ.isRFunction, ψ, hψ.isDualWavelet_self⟩

/-- A wavelet $\psi \in L^2(\mathbb{R})$ is semi-orthogonal if atoms at distinct dilation scales
$j \neq l$ are mutually orthogonal in $L^2(\mathbb{R})$. -/
@[expose]
def IsSemiOrthogonalWavelet (ψ : Lp ℝ 2 (volume : Measure ℝ)) : Prop :=
  IsWavelet ψ ∧ ∀ j k l m : ℤ, j ≠ l → ⟪waveletAtom ψ j k, waveletAtom ψ l m⟫_ℝ = 0

/-- Unfolding theorem for `IsSemiOrthogonalWavelet`. -/
theorem isSemiOrthogonalWavelet_def (ψ : Lp ℝ 2 (volume : Measure ℝ)) :
    IsSemiOrthogonalWavelet ψ =
      (IsWavelet ψ ∧ ∀ j k l m : ℤ, j ≠ l → ⟪waveletAtom ψ j k, waveletAtom ψ l m⟫_ℝ = 0) := by
  rfl

/-- Characterization of `IsSemiOrthogonalWavelet`. -/
@[simp, grind =]
theorem isSemiOrthogonalWavelet_iff (ψ : Lp ℝ 2 (volume : Measure ℝ)) :
    IsSemiOrthogonalWavelet ψ ↔
      IsWavelet ψ ∧ ∀ j k l m : ℤ, j ≠ l → ⟪waveletAtom ψ j k, waveletAtom ψ l m⟫_ℝ = 0 := by
  rfl

/-- Every orthogonal wavelet is semi-orthogonal. -/
theorem IsOrthogonalWavelet.isSemiOrthogonalWavelet {ψ : Lp ℝ 2 (volume : Measure ℝ)}
    (hψ : IsOrthogonalWavelet ψ) : IsSemiOrthogonalWavelet ψ := by
  refine ⟨hψ.isWavelet, fun j k l m hjl ↦ ?_⟩
  rw [hψ.inner_waveletAtom]
  simp [hjl]

/-! ### Dyadic intervals and the genuine Haar mother wavelet on $L^2(\mathbb{R})$ -/

private noncomputable def dyadicBox (j n : ℤ) : Set ℝ :=
  Set.Ico ((n : ℝ) * (2 : ℝ) ^ (-j)) (((n : ℝ) + 1) * (2 : ℝ) ^ (-j))

private lemma measurableSet_dyadicBox (j n : ℤ) : MeasurableSet (dyadicBox j n) :=
  measurableSet_Ico

private lemma volume_dyadicBox (j n : ℤ) :
    volume (dyadicBox j n) = ENNReal.ofReal ((2 : ℝ) ^ (-j)) := by
  rw [dyadicBox, Real.volume_Ico]
  ring_nf

private lemma volume_dyadicBox_ne_top (j n : ℤ) : volume (dyadicBox j n) ≠ ∞ := by
  rw [volume_dyadicBox]
  exact ENNReal.ofReal_ne_top

private lemma measureReal_dyadicBox (j n : ℤ) :
    (volume : Measure ℝ).real (dyadicBox j n) = (2 : ℝ) ^ (-j) := by
  rw [Measure.real, volume_dyadicBox, ENNReal.toReal_ofReal (by positivity)]

private noncomputable def dyadicBoxLp (j n : ℤ) : Lp ℝ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 (measurableSet_dyadicBox j n) (volume_dyadicBox_ne_top j n) (1 : ℝ)

private lemma dyadicBoxLp_ae_eq (j n : ℤ) :
    (dyadicBoxLp j n : ℝ → ℝ) =ᵐ[volume] (dyadicBox j n).indicator 1 :=
  indicatorConstLp_coeFn

private lemma dyadicBox_disjoint_of_ne {j a b : ℤ} (hab : a ≠ b) :
    Disjoint (dyadicBox j a) (dyadicBox j b) := by
  rw [Set.disjoint_iff]
  rintro x ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
  have hpos : 0 < (2 : ℝ) ^ (-j) := by positivity
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hle : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    have hbound : ((a : ℝ) + 1) * (2 : ℝ) ^ (-j) ≤ (b : ℝ) * (2 : ℝ) ^ (-j) :=
      mul_le_mul_of_nonneg_right hle hpos.le
    linarith
  · have hle : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    have hbound : ((b : ℝ) + 1) * (2 : ℝ) ^ (-j) ≤ (a : ℝ) * (2 : ℝ) ^ (-j) :=
      mul_le_mul_of_nonneg_right hle hpos.le
    linarith

private lemma dyadicBox_subset_or_disjoint {j l a m : ℤ} (hjl : j ≤ l) :
    dyadicBox l m ⊆ dyadicBox j a ∨ Disjoint (dyadicBox j a) (dyadicBox l m) := by
  let N : ℤ := (2 : ℤ) ^ (l - j).toNat
  have hN_cast : (N : ℝ) = (2 : ℝ) ^ (l - j) := by
    have hnonneg : 0 ≤ l - j := sub_nonneg.mpr hjl
    have h1 : ((l - j).toNat : ℤ) = l - j := Int.toNat_of_nonneg hnonneg
    dsimp [N]
    push_cast
    rw [← zpow_natCast (2 : ℝ) (l - j).toNat, h1]
  have hscale : (2 : ℝ) ^ (-j) = (N : ℝ) * (2 : ℝ) ^ (-l) := by
    rw [hN_cast, ← zpow_add₀ two_ne_zero]
    congr 1
    omega
  have hpos : 0 < (2 : ℝ) ^ (-l) := by positivity
  by_cases hmem : a * N ≤ m ∧ m < (a + 1) * N
  · left
    intro x ⟨hx1, hx2⟩
    have hm1 : (a : ℝ) * (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmem.1
    have hm2 : (m : ℝ) + 1 ≤ ((a : ℝ) + 1) * (N : ℝ) := by
      exact_mod_cast Int.add_one_le_iff.mpr hmem.2
    refine ⟨?_, ?_⟩
    · calc (a : ℝ) * (2 : ℝ) ^ (-j) = ((a : ℝ) * (N : ℝ)) * (2 : ℝ) ^ (-l) := by
            rw [hscale]; ring
        _ ≤ (m : ℝ) * (2 : ℝ) ^ (-l) := mul_le_mul_of_nonneg_right hm1 hpos.le
        _ ≤ x := hx1
    · calc x < ((m : ℝ) + 1) * (2 : ℝ) ^ (-l) := hx2
        _ ≤ (((a : ℝ) + 1) * (N : ℝ)) * (2 : ℝ) ^ (-l) :=
            mul_le_mul_of_nonneg_right hm2 hpos.le
        _ = ((a : ℝ) + 1) * (2 : ℝ) ^ (-j) := by rw [hscale]; ring
  · right
    rw [Set.disjoint_iff]
    rintro x ⟨⟨hja1, hja2⟩, ⟨hlm1, hlm2⟩⟩
    by_cases hlt : m < a * N
    · have hm : (m : ℝ) + 1 ≤ (a : ℝ) * (N : ℝ) := by
        exact_mod_cast Int.add_one_le_iff.mpr hlt
      have hb : ((m : ℝ) + 1) * (2 : ℝ) ^ (-l) ≤ (a : ℝ) * (2 : ℝ) ^ (-j) := by
        calc ((m : ℝ) + 1) * (2 : ℝ) ^ (-l) ≤ ((a : ℝ) * (N : ℝ)) * (2 : ℝ) ^ (-l) :=
              mul_le_mul_of_nonneg_right hm hpos.le
          _ = (a : ℝ) * (2 : ℝ) ^ (-j) := by rw [hscale]; ring
      linarith
    · have hge : (a + 1) * N ≤ m := by omega
      have hm : ((a : ℝ) + 1) * (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hge
      have hb : ((a : ℝ) + 1) * (2 : ℝ) ^ (-j) ≤ (m : ℝ) * (2 : ℝ) ^ (-l) := by
        calc ((a : ℝ) + 1) * (2 : ℝ) ^ (-j) = (((a : ℝ) + 1) * (N : ℝ)) * (2 : ℝ) ^ (-l) := by
              rw [hscale]; ring
          _ ≤ (m : ℝ) * (2 : ℝ) ^ (-l) := mul_le_mul_of_nonneg_right hm hpos.le
      linarith

private lemma dyadicBox_left_sub (j k : ℤ) :
    dyadicBox (j + 1) (2 * k) ⊆ dyadicBox j k := by
  rcases dyadicBox_subset_or_disjoint (j := j) (l := j + 1) (a := k) (m := 2 * k) (by omega) with
    hsub | hdisj
  · exact hsub
  · exfalso
    have hx : (k : ℝ) * (2 : ℝ) ^ (-j) ∈ dyadicBox j k ∩ dyadicBox (j + 1) (2 * k) := by
      have hp1 : 0 < (2 : ℝ) ^ (-j) := by positivity
      have hp2 : 0 < (2 : ℝ) ^ (-(j + 1)) := by positivity
      have heq : (k : ℝ) * (2 : ℝ) ^ (-j) = ((2 * k : ℤ) : ℝ) * (2 : ℝ) ^ (-(j + 1)) := by
        rw [zpow_neg, zpow_neg, zpow_add₀ two_ne_zero, zpow_one]
        push_cast
        ring
      refine ⟨⟨le_rfl, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    exact Set.disjoint_iff.mp hdisj hx

private lemma dyadicBox_right_sub (j k : ℤ) :
    dyadicBox (j + 1) (2 * k + 1) ⊆ dyadicBox j k := by
  rcases dyadicBox_subset_or_disjoint (j := j) (l := j + 1) (a := k) (m := 2 * k + 1)
    (by omega) with hsub | hdisj
  · exact hsub
  · exfalso
    have hx : ((2 * k + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-(j + 1)) ∈
        dyadicBox j k ∩ dyadicBox (j + 1) (2 * k + 1) := by
      have hp2 : 0 < (2 : ℝ) ^ (-(j + 1)) := by positivity
      have heq1 : (k : ℝ) * (2 : ℝ) ^ (-j) = ((2 * k : ℤ) : ℝ) * (2 : ℝ) ^ (-(j + 1)) := by
        rw [zpow_neg, zpow_neg, zpow_add₀ two_ne_zero, zpow_one]
        push_cast
        ring
      have heq2 : ((k : ℝ) + 1) * (2 : ℝ) ^ (-j) =
          (((2 * k + 1 : ℤ) : ℝ) + 1) * (2 : ℝ) ^ (-(j + 1)) := by
        rw [zpow_neg, zpow_neg, zpow_add₀ two_ne_zero, zpow_one]
        push_cast
        ring
      have hlt1 : ((2 * k : ℤ) : ℝ) * (2 : ℝ) ^ (-(j + 1)) <
          ((2 * k + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-(j + 1)) := by
        refine mul_lt_mul_of_pos_right ?_ hp2
        push_cast
        linarith
      refine ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, by linarith⟩⟩
    exact Set.disjoint_iff.mp hdisj hx

private lemma dyadicBox_union_halves (j k : ℤ) :
    dyadicBox j k = dyadicBox (j + 1) (2 * k) ∪ dyadicBox (j + 1) (2 * k + 1) := by
  ext x
  have heq1 : (k : ℝ) * (2 : ℝ) ^ (-j) = ((2 * k : ℤ) : ℝ) * (2 : ℝ) ^ (-(j + 1)) := by
    rw [zpow_neg, zpow_neg, zpow_add₀ two_ne_zero, zpow_one]
    push_cast
    ring
  have heq2 : (((2 * k : ℤ) : ℝ) + 1) * (2 : ℝ) ^ (-(j + 1)) =
      ((2 * k + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-(j + 1)) := by
    push_cast
    ring
  have heq3 : ((k : ℝ) + 1) * (2 : ℝ) ^ (-j) =
      (((2 * k + 1 : ℤ) : ℝ) + 1) * (2 : ℝ) ^ (-(j + 1)) := by
    rw [zpow_neg, zpow_neg, zpow_add₀ two_ne_zero, zpow_one]
    push_cast
    ring
  simp only [dyadicBox, Set.mem_Ico, Set.mem_union]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hmid : x < ((2 * k + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-(j + 1))
    · left
      exact ⟨by linarith, by linarith⟩
    · right
      exact ⟨by linarith, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hp : 0 < (2 : ℝ) ^ (-(j + 1)) := by positivity
      have hstep : (((2 * k : ℤ) : ℝ) + 1) * (2 : ℝ) ^ (-(j + 1)) <
          (((2 * k + 1 : ℤ) : ℝ) + 1) * (2 : ℝ) ^ (-(j + 1)) := by
        refine mul_lt_mul_of_pos_right ?_ hp
        push_cast
        linarith
      exact ⟨by linarith, by linarith⟩
    · have hp : 0 < (2 : ℝ) ^ (-(j + 1)) := by positivity
      have hstep : ((2 * k : ℤ) : ℝ) * (2 : ℝ) ^ (-(j + 1)) <
          ((2 * k + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-(j + 1)) := by
        refine mul_lt_mul_of_pos_right ?_ hp
        push_cast
        linarith
      exact ⟨by linarith, by linarith⟩

private lemma dyadicBoxLp_split (j k : ℤ) :
    dyadicBoxLp j k = dyadicBoxLp (j + 1) (2 * k) + dyadicBoxLp (j + 1) (2 * k + 1) := by
  rw [Lp.ext_iff]
  have hdisj := dyadicBox_disjoint_of_ne (j := j + 1) (a := 2 * k) (b := 2 * k + 1) (by omega)
  filter_upwards [dyadicBoxLp_ae_eq j k, dyadicBoxLp_ae_eq (j + 1) (2 * k),
    dyadicBoxLp_ae_eq (j + 1) (2 * k + 1),
    Lp.coeFn_add (dyadicBoxLp (j + 1) (2 * k)) (dyadicBoxLp (j + 1) (2 * k + 1))] with t ht ht1
    ht2 hadd
  rw [ht, hadd, Pi.add_apply, ht1, ht2, dyadicBox_union_halves j k,
    Set.indicator_union_of_disjoint hdisj]

private noncomputable def haarMotherFun (t : ℝ) : ℝ :=
  (Set.Ico (0 : ℝ) (1 / 2)).indicator 1 t - (Set.Ico (1 / 2 : ℝ) 1).indicator 1 t

private lemma memLp_haarMotherFun : MemLp haarMotherFun 2 (volume : Measure ℝ) := by
  have hμ1 : volume (Set.Ico (0 : ℝ) (1 / 2)) ≠ ∞ := by
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_ne_top
  have hμ2 : volume (Set.Ico (1 / 2 : ℝ) 1) ≠ ∞ := by
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_ne_top
  have h1 : MemLp ((Set.Ico (0 : ℝ) (1 / 2)).indicator (1 : ℝ → ℝ)) 2 volume :=
    memLp_indicator_const 2 measurableSet_Ico.nullMeasurableSet (1 : ℝ) (Or.inr hμ1)
  have h2 : MemLp ((Set.Ico (1 / 2 : ℝ) 1).indicator (1 : ℝ → ℝ)) 2 volume :=
    memLp_indicator_const 2 measurableSet_Ico.nullMeasurableSet (1 : ℝ) (Or.inr hμ2)
  exact h1.sub h2

/-- The Haar mother wavelet $\psi_{\mathrm{Haar}} = \mathbf{1}_{[0, 1/2)} - \mathbf{1}_{[1/2, 1)}$
in $L^2(\mathbb{R})$. -/
noncomputable def haarMotherWavelet : Lp ℝ 2 (volume : Measure ℝ) :=
  memLp_haarMotherFun.toLp haarMotherFun

/-- Almost-everywhere pointwise formula for `haarMotherWavelet`. -/
theorem haarMotherWavelet_ae_eq :
    ∀ᵐ t ∂(volume : Measure ℝ),
      haarMotherWavelet t =
        (Set.Ico (0 : ℝ) (1 / 2)).indicator 1 t - (Set.Ico (1 / 2 : ℝ) 1).indicator 1 t :=
  MemLp.coeFn_toLp memLp_haarMotherFun

private lemma waveletAtom_haarMotherWavelet_eq_dyadicBoxLp (j k : ℤ) :
    waveletAtom haarMotherWavelet j k =
      ((2 : ℝ) ^ ((j : ℝ) / 2)) •
        (dyadicBoxLp (j + 1) (2 * k) - dyadicBoxLp (j + 1) (2 * k + 1)) := by
  rw [Lp.ext_iff]
  have hcomp : ∀ᵐ t ∂(volume : Measure ℝ),
      haarMotherWavelet ((2 : ℝ) ^ j * t - (k : ℝ)) =
        haarMotherFun ((2 : ℝ) ^ j * t - (k : ℝ)) :=
    (quasiMeasurePreserving_dyadicAffine j k).tendsto_ae.eventually haarMotherWavelet_ae_eq
  let rhs := ((2 : ℝ) ^ ((j : ℝ) / 2)) •
    (dyadicBoxLp (j + 1) (2 * k) - dyadicBoxLp (j + 1) (2 * k + 1))
  filter_upwards [waveletAtom_ae_eq haarMotherWavelet j k, hcomp,
    Lp.coeFn_smul ((2 : ℝ) ^ ((j : ℝ) / 2))
      (dyadicBoxLp (j + 1) (2 * k) - dyadicBoxLp (j + 1) (2 * k + 1)),
    Lp.coeFn_sub (dyadicBoxLp (j + 1) (2 * k)) (dyadicBoxLp (j + 1) (2 * k + 1)),
    dyadicBoxLp_ae_eq (j + 1) (2 * k), dyadicBoxLp_ae_eq (j + 1) (2 * k + 1)] with t ht hct hsmul
    hsub ht1 ht2
  change waveletAtom haarMotherWavelet j k t = rhs t
  rw [ht, hct, hsmul, Pi.smul_apply, smul_eq_mul, hsub, Pi.sub_apply, ht1, ht2]
  congr 1
  have hpj : 0 < (2 : ℝ) ^ j := by positivity
  have hp1 : 0 < (2 : ℝ) ^ (-(j + 1)) := by positivity
  have hcancel : (2 : ℝ) ^ j * (2 : ℝ) ^ (-(j + 1)) = 1 / 2 := by
    rw [← zpow_add₀ two_ne_zero]
    have hexp : j + -(j + 1) = -1 := by omega
    rw [hexp]
    norm_num
  have ht_id : ((2 : ℝ) ^ j * t) * (2 * (2 : ℝ) ^ (-(j + 1))) = t := by
    linear_combination 2 * t * hcancel
  have hmem1 : ((2 : ℝ) ^ j * t - (k : ℝ) ∈ Set.Ico (0 : ℝ) (1 / 2)) ↔
      t ∈ dyadicBox (j + 1) (2 * k) := by
    simp only [dyadicBox, Set.mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      have hm1 := mul_le_mul_of_nonneg_right (by linarith : (k : ℝ) ≤ (2 : ℝ) ^ j * t)
        (by positivity : 0 ≤ 2 * (2 : ℝ) ^ (-(j + 1)))
      have hm2 := mul_lt_mul_of_pos_right (by linarith : (2 : ℝ) ^ j * t < (k : ℝ) + 1 / 2)
        (by positivity : 0 < 2 * (2 : ℝ) ^ (-(j + 1)))
      push_cast
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      have hm1 := mul_le_mul_of_nonneg_left h1 hpj.le
      have hm2 := mul_lt_mul_of_pos_left h2 hpj
      have hc1 : (2 : ℝ) ^ j * (((2 * k : ℤ) : ℝ) * (2 : ℝ) ^ (-(j + 1))) = (k : ℝ) := by
        push_cast; linear_combination 2 * (k : ℝ) * hcancel
      have hc2 : (2 : ℝ) ^ j * ((((2 * k : ℤ) : ℝ) + 1) * (2 : ℝ) ^ (-(j + 1))) =
          (k : ℝ) + 1 / 2 := by
        push_cast; linear_combination (2 * (k : ℝ) + 1) * hcancel
      exact ⟨by linarith, by linarith⟩
  have hmem2 : ((2 : ℝ) ^ j * t - (k : ℝ) ∈ Set.Ico (1 / 2 : ℝ) 1) ↔
      t ∈ dyadicBox (j + 1) (2 * k + 1) := by
    simp only [dyadicBox, Set.mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      have hm1 := mul_le_mul_of_nonneg_right (by linarith : (k : ℝ) + 1 / 2 ≤ (2 : ℝ) ^ j * t)
        (by positivity : 0 ≤ 2 * (2 : ℝ) ^ (-(j + 1)))
      have hm2 := mul_lt_mul_of_pos_right (by linarith : (2 : ℝ) ^ j * t < (k : ℝ) + 1)
        (by positivity : 0 < 2 * (2 : ℝ) ^ (-(j + 1)))
      push_cast
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      have hm1 := mul_le_mul_of_nonneg_left h1 hpj.le
      have hm2 := mul_lt_mul_of_pos_left h2 hpj
      have hc1 : (2 : ℝ) ^ j * (((2 * k + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-(j + 1))) =
          (k : ℝ) + 1 / 2 := by
        push_cast; linear_combination (2 * (k : ℝ) + 1) * hcancel
      have hc2 : (2 : ℝ) ^ j * ((((2 * k + 1 : ℤ) : ℝ) + 1) * (2 : ℝ) ^ (-(j + 1))) =
          (k : ℝ) + 1 := by
        push_cast; linear_combination (2 * (k : ℝ) + 2) * hcancel
      exact ⟨by linarith, by linarith⟩
  classical
  simp only [haarMotherFun, Set.indicator_apply, Pi.one_apply, hmem1, hmem2]

private lemma inner_dyadicBoxLp (j₁ n₁ j₂ n₂ : ℤ) :
    ⟪dyadicBoxLp j₁ n₁, dyadicBoxLp j₂ n₂⟫_ℝ =
      (volume : Measure ℝ).real (dyadicBox j₁ n₁ ∩ dyadicBox j₂ n₂) :=
  L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
    (measurableSet_dyadicBox j₁ n₁) (measurableSet_dyadicBox j₂ n₂)
    (volume_dyadicBox_ne_top j₁ n₁) (volume_dyadicBox_ne_top j₂ n₂)

/-- The Haar mother wavelet has unit $L^2(\mathbb{R})$ norm. -/
@[simp, grind =]
theorem norm_haarMotherWavelet : ‖haarMotherWavelet‖ = 1 := by
  have hsq : ⟪haarMotherWavelet, haarMotherWavelet⟫_ℝ = 1 := by
    rw [← waveletAtom_zero_zero haarMotherWavelet, waveletAtom_haarMotherWavelet_eq_dyadicBoxLp]
    simp only [Int.cast_zero, zero_div, Real.rpow_zero, one_smul, zero_add, mul_zero]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_dyadicBoxLp, inner_dyadicBoxLp,
      inner_dyadicBoxLp, inner_dyadicBoxLp]
    have hdisj := dyadicBox_disjoint_of_ne (j := 1) (a := 0) (b := 1) (by omega)
    rw [Set.inter_self, Set.inter_self, hdisj.inter_eq, hdisj.symm.inter_eq]
    simp [measureReal_dyadicBox]
    norm_num
  have hnorm : ‖haarMotherWavelet‖ ^ 2 = 1 := by
    rwa [← real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg haarMotherWavelet]

private lemma orthonormal_haarMotherWavelet :
    Orthonormal ℝ (fun p : ℤ × ℤ ↦ waveletAtom haarMotherWavelet p.1 p.2) := by
  refine ⟨fun ⟨j, k⟩ ↦ by rw [norm_waveletAtom, norm_haarMotherWavelet], ?_⟩
  have hlt_ortho : ∀ j k l m : ℤ, j < l →
      ⟪waveletAtom haarMotherWavelet j k, waveletAtom haarMotherWavelet l m⟫_ℝ = 0 := by
    intro j k l m hjl
    rw [waveletAtom_haarMotherWavelet_eq_dyadicBoxLp j k,
      waveletAtom_haarMotherWavelet_eq_dyadicBoxLp l m, inner_smul_left, inner_smul_right]
    suffices h : ⟪dyadicBoxLp (j + 1) (2 * k) - dyadicBoxLp (j + 1) (2 * k + 1),
        dyadicBoxLp (l + 1) (2 * m) - dyadicBoxLp (l + 1) (2 * m + 1)⟫_ℝ = 0 by
      simp [h]
    have hbox : ∀ a : ℤ,
        ⟪dyadicBoxLp (j + 1) a,
          dyadicBoxLp (l + 1) (2 * m) - dyadicBoxLp (l + 1) (2 * m + 1)⟫_ℝ = 0 := by
      intro a
      rw [inner_sub_right, inner_dyadicBoxLp, inner_dyadicBoxLp]
      rcases dyadicBox_subset_or_disjoint (j := j + 1) (l := l) (a := a) (m := m) (by omega) with
        hsub | hdisj
      · have hs1 : dyadicBox (l + 1) (2 * m) ⊆ dyadicBox (j + 1) a :=
          (dyadicBox_left_sub l m).trans hsub
        have hs2 : dyadicBox (l + 1) (2 * m + 1) ⊆ dyadicBox (j + 1) a :=
          (dyadicBox_right_sub l m).trans hsub
        rw [Set.inter_eq_right.mpr hs1, Set.inter_eq_right.mpr hs2, measureReal_dyadicBox,
          measureReal_dyadicBox, sub_self]
      · have hd1 : Disjoint (dyadicBox (j + 1) a) (dyadicBox (l + 1) (2 * m)) :=
          hdisj.mono_right (dyadicBox_left_sub l m)
        have hd2 : Disjoint (dyadicBox (j + 1) a) (dyadicBox (l + 1) (2 * m + 1)) :=
          hdisj.mono_right (dyadicBox_right_sub l m)
        rw [hd1.inter_eq, hd2.inter_eq]
        simp
    rw [inner_sub_left, hbox (2 * k), hbox (2 * k + 1), sub_self]
  rintro ⟨j, k⟩ ⟨l, m⟩ hne
  dsimp only
  rcases lt_trichotomy j l with hjl | rfl | hlj
  · exact hlt_ortho j k l m hjl
  · have hkm : k ≠ m := fun h ↦ hne (Prod.ext rfl h)
    rw [waveletAtom_haarMotherWavelet_eq_dyadicBoxLp j k,
      waveletAtom_haarMotherWavelet_eq_dyadicBoxLp j m, inner_smul_left, inner_smul_right]
    suffices h : ⟪dyadicBoxLp (j + 1) (2 * k) - dyadicBoxLp (j + 1) (2 * k + 1),
        dyadicBoxLp (j + 1) (2 * m) - dyadicBoxLp (j + 1) (2 * m + 1)⟫_ℝ = 0 by
      simp [h]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_dyadicBoxLp, inner_dyadicBoxLp,
      inner_dyadicBoxLp, inner_dyadicBoxLp]
    rw [(dyadicBox_disjoint_of_ne (by omega)).inter_eq,
      (dyadicBox_disjoint_of_ne (by omega)).inter_eq,
      (dyadicBox_disjoint_of_ne (by omega)).inter_eq,
      (dyadicBox_disjoint_of_ne (by omega)).inter_eq]
    simp
  · rw [real_inner_comm, hlt_ortho l m j k hlj]

private lemma dyadicBoxLp_mem_haarClosure (j n : ℤ) :
    dyadicBoxLp j n ∈
      (Submodule.span ℝ
        (Set.range fun p : ℤ × ℤ ↦ waveletAtom haarMotherWavelet p.1 p.2)).topologicalClosure := by
  let S := Submodule.span ℝ
    (Set.range fun p : ℤ × ℤ ↦ waveletAtom haarMotherWavelet p.1 p.2)
  let W := S.topologicalClosure
  have hstep : ∀ i m : ℤ, dyadicBoxLp i m - (1 / 2 : ℝ) • dyadicBoxLp (i - 1) (m / 2) ∈ W := by
    intro i m
    let q := m / 2
    have hsplit : dyadicBoxLp (i - 1) q = dyadicBoxLp i (2 * q) + dyadicBoxLp i (2 * q + 1) := by
      simpa [sub_add_cancel] using dyadicBoxLp_split (i - 1) q
    have hdiff_mem : dyadicBoxLp i (2 * q) - dyadicBoxLp i (2 * q + 1) ∈ W := by
      have hatom : waveletAtom haarMotherWavelet (i - 1) q ∈ W :=
        Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(i - 1, q), rfl⟩)
      have hsmul := W.smul_mem ((2 : ℝ) ^ (-(((i - 1 : ℤ) : ℝ) / 2))) hatom
      rw [waveletAtom_haarMotherWavelet_eq_dyadicBoxLp (i - 1) q, smul_smul] at hsmul
      have hmul : (2 : ℝ) ^ (-(((i - 1 : ℤ) : ℝ) / 2)) *
          (2 : ℝ) ^ (((i - 1 : ℤ) : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
      rw [hmul, one_smul] at hsmul
      simpa [sub_add_cancel] using hsmul
    change dyadicBoxLp i m - (1 / 2 : ℝ) • dyadicBoxLp (i - 1) q ∈ W
    have hmod : m = 2 * q ∨ m = 2 * q + 1 := by omega
    rcases hmod with hm | hm
    · rw [hm, hsplit]
      have heq : dyadicBoxLp i (2 * q) -
          (1 / 2 : ℝ) • (dyadicBoxLp i (2 * q) + dyadicBoxLp i (2 * q + 1)) =
          (1 / 2 : ℝ) • (dyadicBoxLp i (2 * q) - dyadicBoxLp i (2 * q + 1)) := by
        module
      rw [heq]
      exact W.smul_mem (1 / 2 : ℝ) hdiff_mem
    · rw [hm, hsplit]
      have heq : dyadicBoxLp i (2 * q + 1) -
          (1 / 2 : ℝ) • (dyadicBoxLp i (2 * q) + dyadicBoxLp i (2 * q + 1)) =
          (-1 / 2 : ℝ) • (dyadicBoxLp i (2 * q) - dyadicBoxLp i (2 * q + 1)) := by
        module
      rw [heq]
      exact W.smul_mem (-1 / 2 : ℝ) hdiff_mem
  have hiter : ∀ L : ℕ, ∃ q : ℤ,
      dyadicBoxLp j n - ((1 / 2 : ℝ) ^ L) • dyadicBoxLp (j - (L : ℤ)) q ∈ W := by
    intro L
    induction L with
    | zero =>
        refine ⟨n, ?_⟩
        simp
    | succ L ih =>
        rcases ih with ⟨q, hq⟩
        refine ⟨q / 2, ?_⟩
        have hs := W.smul_mem ((1 / 2 : ℝ) ^ L) (hstep (j - (L : ℤ)) q)
        have hadd := W.add_mem hq hs
        have hidx : j - (L : ℤ) - 1 = j - ((L + 1 : ℕ) : ℤ) := by omega
        have heq : (dyadicBoxLp j n - ((1 / 2 : ℝ) ^ L) • dyadicBoxLp (j - (L : ℤ)) q) +
            ((1 / 2 : ℝ) ^ L) • (dyadicBoxLp (j - (L : ℤ)) q -
              (1 / 2 : ℝ) • dyadicBoxLp (j - (L : ℤ) - 1) (q / 2)) =
            dyadicBoxLp j n -
              ((1 / 2 : ℝ) ^ (L + 1)) • dyadicBoxLp (j - (L : ℤ) - 1) (q / 2) := by
          rw [pow_succ]
          module
        rwa [heq, hidx] at hadd
  choose qF hqF using hiter
  have htend : Tendsto
      (fun L : ℕ ↦ dyadicBoxLp j n - ((1 / 2 : ℝ) ^ L) • dyadicBoxLp (j - (L : ℤ)) (qF L))
      atTop (𝓝 (dyadicBoxLp j n)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_sq : ∀ L : ℕ,
        ‖(dyadicBoxLp j n - ((1 / 2 : ℝ) ^ L) • dyadicBoxLp (j - (L : ℤ)) (qF L)) -
          dyadicBoxLp j n‖ ^ 2 = (2 : ℝ) ^ (-j) * (1 / 2 : ℝ) ^ L := by
      intro L
      rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
        ← real_inner_self_eq_norm_sq, inner_dyadicBoxLp, Set.inter_self, measureReal_dyadicBox]
      have hzpow : (2 : ℝ) ^ (-(j - (L : ℤ))) = (2 : ℝ) ^ (-j) * (2 : ℝ) ^ L := by
        have hexp : -(j - (L : ℤ)) = -j + (L : ℤ) := by omega
        rw [hexp, zpow_add₀ two_ne_zero, zpow_natCast]
      rw [hzpow]
      have hcancel : ((1 / 2 : ℝ) ^ L) ^ 2 * ((2 : ℝ) ^ (-j) * (2 : ℝ) ^ L) =
          (2 : ℝ) ^ (-j) * ((1 / 2 : ℝ) ^ L * ((1 / 2 : ℝ) * 2) ^ L) := by
        rw [mul_pow]
        ring
      rw [hcancel]
      norm_num
    have hsq0 : Tendsto (fun L : ℕ ↦ (2 : ℝ) ^ (-j) * (1 / 2 : ℝ) ^ L) atTop (𝓝 0) := by
      simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul ((2 : ℝ) ^ (-j))
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun L ↦ ?_
    simp only [Function.comp_apply, ← hnorm_sq L, Real.sqrt_sq (norm_nonneg _)]
  exact S.isClosed_topologicalClosure.mem_of_tendsto htend (Eventually.of_forall hqF)

private lemma mem_dyadicBox_floor (k : ℕ) (x : ℝ) :
    x ∈ dyadicBox (k : ℤ) ⌊x * (2 : ℝ) ^ k⌋ := by
  have hp : 0 < (2 : ℝ) ^ k := by positivity
  have hinv : ((2 : ℝ) ^ k)⁻¹ = (2 : ℝ) ^ (-(k : ℤ)) := by
    rw [zpow_neg, zpow_natCast]
  refine ⟨?_, ?_⟩
  · have h1 := Int.floor_le (x * (2 : ℝ) ^ k)
    have h2 := (mul_inv_le_iff₀ hp).mpr h1
    rwa [hinv] at h2
  · have h1 := Int.lt_floor_add_one (x * (2 : ℝ) ^ k)
    have h2 := (lt_mul_inv_iff₀ hp).mpr h1
    rwa [hinv] at h2

private lemma setIntegral_open_eq_zero_of_dyadicBox {g : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hgU : IntegrableOn g U volume)
    (hdyad : ∀ j n : ℤ, ∫ t in dyadicBox j n, g t ∂volume = 0) :
    ∫ t in U, g t ∂volume = 0 := by
  classical
  let G : Set (ℕ × ℤ) :=
    {p | dyadicBox p.1 p.2 ⊆ U ∧
      ∀ m < p.1, ∀ q : ℤ, dyadicBox p.1 p.2 ⊆ dyadicBox m q → ¬ dyadicBox m q ⊆ U}
  let fBox : G → Set ℝ := fun p ↦ dyadicBox (p.1.1 : ℤ) p.1.2
  have hcover : U = ⋃ p : G, fBox p := by
    ext x
    simp only [Set.mem_iUnion, fBox]
    constructor
    · intro hx
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU x hx
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
      have hex : ∃ m : ℕ, ∃ q : ℤ, x ∈ dyadicBox m q ∧ dyadicBox m q ⊆ U := by
        refine ⟨k, ⌊x * (2 : ℝ) ^ k⌋, mem_dyadicBox_floor k x, fun y hy ↦ hball ?_⟩
        rw [Metric.mem_ball, Real.dist_eq]
        have hxmem := mem_dyadicBox_floor k x
        have hlen : (2 : ℝ) ^ (-(k : ℤ)) = (1 / 2 : ℝ) ^ k := by
          rw [zpow_neg, zpow_natCast, one_div, inv_pow]
        rcases hy with ⟨hy1, hy2⟩
        rcases hxmem with ⟨hx1, hx2⟩
        rw [abs_lt]
        refine ⟨?_, ?_⟩ <;> linarith
      let k₀ := Nat.find hex
      obtain ⟨n₀, hxn₀, hsub₀⟩ := Nat.find_spec hex
      have hmemG : (k₀, n₀) ∈ G := by
        refine ⟨hsub₀, fun m hm q hsub hqU ↦ ?_⟩
        exact Nat.find_min hex hm ⟨q, hsub hxn₀, hqU⟩
      exact ⟨⟨(k₀, n₀), hmemG⟩, hxn₀⟩
    · rintro ⟨⟨p, hp⟩, hxp⟩
      exact hp.1 hxp
  have hdisj : Pairwise (fun p₁ p₂ : G ↦ Disjoint (fBox p₁) (fBox p₂)) := by
    intro p₁ p₂ hpne
    by_contra hnd
    rcases lt_trichotomy p₁.1.1 p₂.1.1 with hlt | heq | hgt
    · rcases dyadicBox_subset_or_disjoint (j := (p₁.1.1 : ℤ)) (l := (p₂.1.1 : ℤ))
        (a := p₁.1.2) (m := p₂.1.2) (by exact_mod_cast hlt.le) with hsub | hd
      · exact p₂.2.2 p₁.1.1 hlt p₁.1.2 hsub p₁.2.1
      · exact hnd hd
    · by_cases hn : p₁.1.2 = p₂.1.2
      · apply hpne
        ext1
        exact Prod.ext heq hn
      · simp only [fBox] at hnd
        rw [heq] at hnd
        exact hnd (dyadicBox_disjoint_of_ne hn)
    · rcases dyadicBox_subset_or_disjoint (j := (p₂.1.1 : ℤ)) (l := (p₁.1.1 : ℤ))
        (a := p₂.1.2) (m := p₁.1.2) (by exact_mod_cast hgt.le) with hsub | hd
      · exact p₁.2.2 p₂.1.1 hgt p₂.1.2 hsub p₂.2.1
      · exact hnd hd.symm
  have hmeas : ∀ p : G, MeasurableSet (fBox p) := fun p ↦ measurableSet_dyadicBox p.1.1 p.1.2
  have hgU' : IntegrableOn g (⋃ p : G, fBox p) volume := hcover ▸ hgU
  rw [hcover, integral_iUnion hmeas hdisj hgU']
  simp [fBox, hdyad]

private lemma span_haarMotherWavelet_topologicalClosure_eq_top :
    (Submodule.span ℝ
      (Set.range fun p : ℤ × ℤ ↦ waveletAtom haarMotherWavelet p.1 p.2)).topologicalClosure =
      ⊤ := by
  let S := Submodule.span ℝ
    (Set.range fun p : ℤ × ℤ ↦ waveletAtom haarMotherWavelet p.1 p.2)
  change S.topologicalClosure = ⊤
  rw [← S.orthogonal_orthogonal_eq_closure, Submodule.orthogonal_eq_top_iff, eq_bot_iff]
  intro g hg
  rw [Submodule.mem_bot]
  have hgW : g ∈ S.topologicalClosureᗮ := by rwa [S.orthogonal_closure]
  let gFun : ℝ → ℝ := g
  have hdyad : ∀ j n : ℤ, ∫ t in dyadicBox j n, gFun t ∂volume = 0 := by
    intro j n
    rw [← L2.inner_indicatorConstLp_one (measurableSet_dyadicBox j n)
      (volume_dyadicBox_ne_top j n) g]
    exact (Submodule.mem_orthogonal S.topologicalClosure g).mp hgW (dyadicBoxLp j n)
      (dyadicBoxLp_mem_haarClosure j n)
  have hg_loc : LocallyIntegrable gFun volume := (Lp.memLp g).locallyIntegrable one_le_two
  have hae : gFun =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero' hg_loc fun K hK ↦ ?_
    obtain ⟨R, hKR⟩ := hK.isBounded.subset_ball 0
    let M : ℝ := max R 0 + 1
    let B := Set.Ioo (-M) M
    have hKB : K ⊆ B := by
      intro x hx
      have hxb := hKR hx
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hxb
      rcases abs_lt.mp hxb with ⟨hx1, hx2⟩
      have hRM : R < M := lt_of_le_of_lt (le_max_left R 0) (lt_add_one _)
      exact ⟨by linarith, by linarith⟩
    have hB_int : Integrable gFun (volume.restrict B) :=
      (hg_loc.integrableOn_isCompact (isCompact_Icc (a := -M) (b := M))).mono_set
        Set.Ioo_subset_Icc_self
    have hU : ∫ t in Kᶜ, gFun t ∂(volume.restrict B) = 0 := by
      rw [Measure.restrict_restrict hK.isClosed.isOpen_compl.measurableSet]
      exact setIntegral_open_eq_zero_of_dyadicBox (hK.isClosed.isOpen_compl.inter isOpen_Ioo)
        (IntegrableOn.mono_set hB_int Set.inter_subset_right) hdyad
    have huniv : ∫ t, gFun t ∂(volume.restrict B) = 0 :=
      setIntegral_open_eq_zero_of_dyadicBox isOpen_Ioo hB_int hdyad
    have hadd := integral_add_compl hK.isClosed.measurableSet hB_int
    have hKB_int : ∫ t in K, gFun t ∂(volume.restrict B) = ∫ t in K, gFun t ∂volume := by
      rw [Measure.restrict_restrict hK.isClosed.measurableSet, Set.inter_eq_left.mpr hKB]
    linarith
  rw [Lp.ext_iff]
  exact hae.trans (Lp.coeFn_zero ℝ 2 volume).symm

/-- The Haar mother wavelet `haarMotherWavelet` is an orthogonal wavelet on $L^2(\mathbb{R})$. -/
theorem isOrthogonalWavelet_haarMotherWavelet : IsOrthogonalWavelet haarMotherWavelet :=
  ⟨orthonormal_haarMotherWavelet, span_haarMotherWavelet_topologicalClosure_eq_top⟩

/-- The Haar mother wavelet `haarMotherWavelet` is an R-function on $L^2(\mathbb{R})$. -/
theorem isRFunction_haarMotherWavelet : IsRFunction haarMotherWavelet :=
  isOrthogonalWavelet_haarMotherWavelet.isRFunction

/-- The Haar mother wavelet `haarMotherWavelet` is a wavelet on $L^2(\mathbb{R})$. -/
theorem isWavelet_haarMotherWavelet : IsWavelet haarMotherWavelet :=
  isOrthogonalWavelet_haarMotherWavelet.isWavelet

/-- The Haar mother wavelet `haarMotherWavelet` is a semi-orthogonal wavelet on
$L^2(\mathbb{R})$. -/
theorem isSemiOrthogonalWavelet_haarMotherWavelet :
    IsSemiOrthogonalWavelet haarMotherWavelet :=
  isOrthogonalWavelet_haarMotherWavelet.isSemiOrthogonalWavelet

/-! ### Non-self-dual scaled Haar semi-orthogonal wavelet (source discrepancy witness) -/

/-- Scaled Haar mother wavelet $2\psi_{\mathrm{Haar}} \in L^2(\mathbb{R})$, a genuine
non-orthonormal semi-orthogonal Riesz wavelet. -/
@[expose] noncomputable def scaledHaarWavelet : Lp ℝ 2 (volume : Measure ℝ) :=
  (2 : ℝ) • haarMotherWavelet

/-- Unfolding equation for `scaledHaarWavelet`. -/
theorem scaledHaarWavelet_def : scaledHaarWavelet = (2 : ℝ) • haarMotherWavelet := rfl

private lemma span_smul_haarMotherWavelet_eq_top {c : ℝ} (hc : c ≠ 0) :
    (Submodule.span ℝ
      (Set.range fun p : ℤ × ℤ ↦ waveletAtom (c • haarMotherWavelet) p.1 p.2)).topologicalClosure =
      ⊤ := by
  have hspan_eq : Submodule.span ℝ
      (Set.range fun p : ℤ × ℤ ↦ waveletAtom (c • haarMotherWavelet) p.1 p.2) =
      Submodule.span ℝ (Set.range fun p : ℤ × ℤ ↦ waveletAtom haarMotherWavelet p.1 p.2) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      dsimp only
      rw [waveletAtom_smul]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨p, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      dsimp only
      have hmem : waveletAtom (c • haarMotherWavelet) p.1 p.2 ∈
          Submodule.span ℝ
            (Set.range fun q : ℤ × ℤ ↦ waveletAtom (c • haarMotherWavelet) q.1 q.2) :=
        Submodule.subset_span ⟨p, rfl⟩
      have hsm := Submodule.smul_mem _ c⁻¹ hmem
      rwa [waveletAtom_smul, inv_smul_smul₀ hc] at hsm
  rw [hspan_eq, span_haarMotherWavelet_topologicalClosure_eq_top]

private lemma rieszBounds_smul_haarMotherWavelet (c : ℝ) (ρ : lp (fun _ : ℤ × ℤ ↦ ℝ) 2) :
    ∃ s : Lp ℝ 2 (volume : Measure ℝ),
      HasSum (fun p : ℤ × ℤ ↦ (ρ p) • waveletAtom (c • haarMotherWavelet) p.1 p.2) s ∧
        c ^ 2 * ‖ρ‖ ^ 2 ≤ ‖s‖ ^ 2 ∧ ‖s‖ ^ 2 ≤ c ^ 2 * ‖ρ‖ ^ 2 := by
  let b : HilbertBasis (ℤ × ℤ) ℝ (Lp ℝ 2 (volume : Measure ℝ)) :=
    HilbertBasis.mk isOrthogonalWavelet_haarMotherWavelet.1
      isOrthogonalWavelet_haarMotherWavelet.2.ge
  have hb : ⇑b = fun p : ℤ × ℤ ↦ waveletAtom haarMotherWavelet p.1 p.2 :=
    HilbertBasis.coe_mk isOrthogonalWavelet_haarMotherWavelet.1
      isOrthogonalWavelet_haarMotherWavelet.2.ge
  let s₀ := b.repr.symm ρ
  have hs₀ : HasSum (fun p : ℤ × ℤ ↦ (ρ p) • waveletAtom haarMotherWavelet p.1 p.2) s₀ := by
    simpa [hb] using b.hasSum_repr_symm ρ
  refine ⟨c • s₀, ?_, ?_, ?_⟩
  · have hc := hs₀.const_smul c
    have hfun : (fun p : ℤ × ℤ ↦ c • ((ρ p) • waveletAtom haarMotherWavelet p.1 p.2)) =
        fun p : ℤ × ℤ ↦ (ρ p) • waveletAtom (c • haarMotherWavelet) p.1 p.2 := by
      ext p
      rw [waveletAtom_smul, smul_comm]
    rwa [hfun] at hc
  · rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, LinearIsometryEquiv.norm_map]
  · rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, LinearIsometryEquiv.norm_map]

/-- Exact tight Riesz basis bounds $C = D = 4$ for `scaledHaarWavelet`. -/
theorem rieszBounds_scaledHaarWavelet (ρ : lp (fun _ : ℤ × ℤ ↦ ℝ) 2) :
    ∃ s : Lp ℝ 2 (volume : Measure ℝ),
      HasSum (fun p : ℤ × ℤ ↦ (ρ p) • waveletAtom scaledHaarWavelet p.1 p.2) s ∧
        4 * ‖ρ‖ ^ 2 ≤ ‖s‖ ^ 2 ∧ ‖s‖ ^ 2 ≤ 4 * ‖ρ‖ ^ 2 := by
  obtain ⟨s, hs, hlow, hupp⟩ := rieszBounds_smul_haarMotherWavelet 2 ρ
  exact ⟨s, hs, by linarith, by linarith⟩

/-- `scaledHaarWavelet` is an R-function on $L^2(\mathbb{R})$ (with Riesz constants $C = D = 4$). -/
theorem isRFunction_scaledHaarWavelet : IsRFunction scaledHaarWavelet :=
  ⟨span_smul_haarMotherWavelet_eq_top two_ne_zero, 4, 4, by norm_num, le_rfl,
    rieszBounds_scaledHaarWavelet⟩

private lemma isRFunction_half_haarMotherWavelet :
    IsRFunction ((1 / 2 : ℝ) • haarMotherWavelet) := by
  refine ⟨span_smul_haarMotherWavelet_eq_top (by norm_num), 1 / 4, 1 / 4, by norm_num, le_rfl,
    fun ρ ↦ ?_⟩
  obtain ⟨s, hs, hlow, hupp⟩ := rieszBounds_smul_haarMotherWavelet (1 / 2) ρ
  exact ⟨s, hs, by linarith, by linarith⟩

/-- The unique biorthogonal dual wavelet of `scaledHaarWavelet` is
$\frac{1}{2}\psi_{\mathrm{Haar}}$. -/
theorem isDualWavelet_scaledHaarWavelet :
    IsDualWavelet scaledHaarWavelet ((1 / 2 : ℝ) • haarMotherWavelet) := by
  refine isRFunction_scaledHaarWavelet.isDualWavelet_of_biorthogonal
    isRFunction_half_haarMotherWavelet fun j k l m ↦ ?_
  rw [scaledHaarWavelet, waveletAtom_smul, waveletAtom_smul, inner_smul_left, inner_smul_right,
    isOrthogonalWavelet_haarMotherWavelet.inner_waveletAtom]
  norm_num

/-- `scaledHaarWavelet` is a wavelet on $L^2(\mathbb{R})$. -/
theorem isWavelet_scaledHaarWavelet : IsWavelet scaledHaarWavelet :=
  ⟨isRFunction_scaledHaarWavelet, (1 / 2 : ℝ) • haarMotherWavelet,
    isDualWavelet_scaledHaarWavelet⟩

/-- `scaledHaarWavelet` is a semi-orthogonal wavelet on $L^2(\mathbb{R})$. -/
theorem isSemiOrthogonalWavelet_scaledHaarWavelet :
    IsSemiOrthogonalWavelet scaledHaarWavelet := by
  refine ⟨isWavelet_scaledHaarWavelet, fun j k l m hjl ↦ ?_⟩
  rw [scaledHaarWavelet, waveletAtom_smul, waveletAtom_smul, inner_smul_left, inner_smul_right,
    isSemiOrthogonalWavelet_haarMotherWavelet.2 j k l m hjl]
  simp

/-- Exact dual-wavelet reconstruction formula for `scaledHaarWavelet`: every $g \in L^2(\mathbb{R})$
expands in the primary atoms `waveletAtom scaledHaarWavelet` with coefficients inner-producted
against the dual wavelet $\frac{1}{2}\psi_{\mathrm{Haar}}$. -/
theorem hasSum_dualWaveletSeries_scaledHaarWavelet (g : Lp ℝ 2 (volume : Measure ℝ)) :
    HasSum
      (fun p : ℤ × ℤ ↦
        ⟪waveletAtom ((1 / 2 : ℝ) • haarMotherWavelet) p.1 p.2, g⟫_ℝ •
          waveletAtom scaledHaarWavelet p.1 p.2)
      g :=
  isDualWavelet_scaledHaarWavelet.2.2.2.2 g

/-- The un-dualized expansion of `haarMotherWavelet` with respect to `scaledHaarWavelet` converges
to $4\psi_{\mathrm{Haar}}$. -/
theorem hasSum_undualized_scaledHaarWavelet :
    HasSum
      (fun p : ℤ × ℤ ↦
        ⟪waveletAtom scaledHaarWavelet p.1 p.2, haarMotherWavelet⟫_ℝ •
          waveletAtom scaledHaarWavelet p.1 p.2)
      ((4 : ℝ) • haarMotherWavelet) := by
  have h4 := (isOrthogonalWavelet_haarMotherWavelet.hasSum_waveletSeries
    haarMotherWavelet).const_smul (4 : ℝ)
  refine h4.congr_fun fun p ↦ ?_
  rw [scaledHaarWavelet, waveletAtom_smul, inner_smul_left, smul_smul, smul_smul]
  norm_num
  ring_nf

/-- Counterexample showing that a real non-orthonormal semi-orthogonal Riesz wavelet need not be
self-dual and does not satisfy the un-dualized coefficient formula: `scaledHaarWavelet` is not dual
to itself, and its un-dualized series for `haarMotherWavelet` does not converge to
`haarMotherWavelet`. -/
theorem scaledHaarMotherWavelet_not_selfDual :
    ¬ IsDualWavelet scaledHaarWavelet scaledHaarWavelet ∧
      ¬ HasSum
        (fun p : ℤ × ℤ ↦
          ⟪waveletAtom scaledHaarWavelet p.1 p.2, haarMotherWavelet⟫_ℝ •
            waveletAtom scaledHaarWavelet p.1 p.2)
        haarMotherWavelet := by
  refine ⟨?_, ?_⟩
  · intro hself
    have heq := hself.eq_of_isDualWavelet isDualWavelet_scaledHaarWavelet
    have hnorm := congrArg norm heq
    rw [scaledHaarWavelet, norm_smul, norm_smul, norm_haarMotherWavelet] at hnorm
    norm_num at hnorm
  · intro hsum
    have heq := hasSum_undualized_scaledHaarWavelet.unique hsum
    have hnorm := congrArg norm heq
    rw [norm_smul, norm_haarMotherWavelet] at hnorm
    norm_num at hnorm

end Papers.arxiv_2506_14814
