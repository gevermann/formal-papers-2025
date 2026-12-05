module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haozhe Shu, Mingpei Lin, "Analysis of
   pitchfork bifurcations and symmetry breaking in the elliptic restricted three-body problem",
   arXiv:2503.17838, https://arxiv.org/abs/2503.17838. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17838.LinearModes
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Formal Multi-Index Expansions and Lindstedt-Poincaré Homological Solver

This module formalizes the formal multi-index trigonometric series expansions in Section 3
(`main.tex:231–261, 296–307`) and the complete order-by-order Lindstedt-Poincaré homological
linear solver in the Appendix (`main.tex:609–782`) of Haozhe Shu and
Mingpei Lin, *Analysis of pitchfork bifurcations and symmetry breaking in the elliptic restricted
three-body problem* (`arXiv:2503.17838`). All proofs hold under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_17838.OrderIndex`, `HarmonicIndex`, `totalOrder`, `harmonicOrder`,
  `harmonicFreq`: multi-index `(i, j, k, m)`, harmonic `(s, t, u, r)`, and complex harmonic
  frequency `\tilde{\omega}_{stur} = s \omega_0 + t \nu_0 + i u \lambda_0 + r`.
* `Papers.arxiv_2503_17838.FormalSeriesType1`, `FormalSeriesType2`, `FreqCorrectionSeries`,
  `IsInitializedS1`, `IsInitializedY2Z`, `IsInitializedZ2Y`: formal trigonometric expansions,
  finite-order
  partial sum evaluators (`evalXUpToN`, `evalYUpToN`, `evalZUpToN`), and initial conditions.
* `Papers.arxiv_2503_17838.homologicalInPlaneMat`, `det_homologicalInPlaneMat`,
  `homologicalNonSingularSol_spec`, `homologicalNonSingular_unique`,
  `activeOrder2Harmonics_nonresonant`: non-singular homological linear system and unconditional
  order-2 non-resonance for all `1 < c_2`.
* `Papers.arxiv_2503_17838.case1ReducedMat`, `det_case1ReducedMat`, `case1Sol_spec`,
  `case1Sol_unique`: resonant Case 1 (`(s, t, u, r) = (1, 0, 0, 0)`).
* `Papers.arxiv_2503_17838.case2Sol_spec`, `case2Sol_unique`: resonant Case 2
  (`(s, t, u, r) = (0, 1, 0, 0)`).
* `Papers.arxiv_2503_17838.case3ReducedMat`, `det_case3ReducedMat`, `case3Sol_spec`,
  `case3Sol_unique`: resonant Case 3 (`(s, t, u, r) = (0, 0, 1, 0)`).

## Source correspondence

* Multi-index series and initializations (`main.tex:231–261, 272–279, 289–307`): `OrderIndex`,
  `HarmonicIndex`, `FormalSeriesType1`, `FormalSeriesType2`, `FreqCorrectionSeries`,
  `IsInitializedS1`, `IsInitializedY2Z`, `IsInitializedZ2Y`.
* Non-singular homological system (`main.tex:624–645`):
  `harmonicFreq`, `homologicalInPlaneMat`, `det_homologicalInPlaneMat`,
  `homologicalNonSingularSol_spec`, `homologicalNonSingular_unique`,
  `activeOrder2Harmonics_nonresonant`.
* Resonant Case 1 `(1, 0, 0, 0)` (`main.tex:646–699`):
  `det_homologicalInPlaneMat_inPlaneFreq0`, `homologicalInPlaneMat_inPlaneFreq0_mulVec_eig`,
  `case1ReducedMat`, `det_case1ReducedMat`, `case1Sol_spec`, `case1Sol_unique`.
* Resonant Case 2 `(0, 1, 0, 0)` (`main.tex:700–722`):
  `det_homologicalInPlaneMat_outOfPlaneFreq0_ne_zero`, `case2Sol_spec`, `case2Sol_unique`.
* Resonant Case 3 `(0, 0, 1, 0)` (`main.tex:723–781`):
  `det_homologicalInPlaneMat_hyperbolicExp0`, `homologicalInPlaneMat_hyperbolicExp0_mulVec_eig`,
  `case3ReducedMat`, `det_case3ReducedMat`, `case3Sol_spec`, `case3Sol_unique`.

## Formalization Notes

In `main.tex:745–778` (Appendix Case 3), the right-hand sides write `+\Gamma_{ijk-1m}`,
`+\sqrt{-1}\kappa_2 \Gamma_{ijk-1m}`, and `+\eta \kappa_3 \Gamma_{ijk-1m}` for the `(n-1)`-st
order convolution `\Gamma_{ijk-1m}` of `\lambda^2`. Consistency with the left-hand side sign
convention `+2 \lambda_0 \lambda_{ijk-1m}` in `main.tex:735, 751` requires `-\Gamma_{ijk-1m}` on
the right-hand side; `case3SolY`, `case3SolLambda`, `case3SolZ`, `case3Sol_spec`, and
`case3Sol_unique` use this corrected sign.
-/

public section

namespace Papers.arxiv_2503_17838

open Matrix

/-! ### Multi-index types, harmonic indices, and complex harmonic frequencies -/

/-- Multi-index `(i, j, k, m)` of powers `\alpha_1^i \alpha_2^j \alpha_3^k e^m`. -/
abbrev OrderIndex : Type := ℕ × ℕ × ℕ × ℕ

/-- Integer harmonic quartet `(s, t, u, r)` of `s \theta_1 + t \theta_2 + u \theta_3 + r f`. -/
abbrev HarmonicIndex : Type := ℤ × ℤ × ℤ × ℤ

/-- Total perturbation order `i + j + k + m` of a multi-index `(i, j, k, m)`. -/
def totalOrder (idx : OrderIndex) : ℕ :=
  idx.1 + idx.2.1 + idx.2.2.1 + idx.2.2.2

theorem totalOrder_def (idx : OrderIndex) :
    totalOrder idx = idx.1 + idx.2.1 + idx.2.2.1 + idx.2.2.2 := by rfl

@[simp]
theorem totalOrder_apply (i j k m : ℕ) :
    totalOrder (i, j, k, m) = i + j + k + m := by rfl

/-- Total harmonic weight `|s| + |t| + |u| + |r|` of a harmonic quartet `(s, t, u, r)`. -/
def harmonicOrder (harm : HarmonicIndex) : ℕ :=
  harm.1.natAbs + harm.2.1.natAbs + harm.2.2.1.natAbs + harm.2.2.2.natAbs

theorem harmonicOrder_def (harm : HarmonicIndex) :
    harmonicOrder harm =
      harm.1.natAbs + harm.2.1.natAbs + harm.2.2.1.natAbs + harm.2.2.2.natAbs := by rfl

@[simp]
theorem harmonicOrder_apply (s t u r : ℤ) :
    harmonicOrder (s, t, u, r) = s.natAbs + t.natAbs + u.natAbs + r.natAbs := by rfl

/-- Complex harmonic frequency `\tilde{\omega}_{stur} = s \omega_0 + t \nu_0 + i u \lambda_0 + r`
associated with `(s, t, u, r)` at zeroth order. -/
noncomputable def harmonicFreq (c2 : ℝ) (s t u r : ℤ) : ℂ :=
  (s : ℂ) * (inPlaneFreq0 c2 : ℂ) + (t : ℂ) * (outOfPlaneFreq0 c2 : ℂ) +
    Complex.I * (u : ℂ) * (hyperbolicExp0 c2 : ℂ) + (r : ℂ)

theorem harmonicFreq_def (c2 : ℝ) (s t u r : ℤ) :
    harmonicFreq c2 s t u r =
      (s : ℂ) * (inPlaneFreq0 c2 : ℂ) + (t : ℂ) * (outOfPlaneFreq0 c2 : ℂ) +
        Complex.I * (u : ℂ) * (hyperbolicExp0 c2 : ℂ) + (r : ℂ) := by rfl

@[simp]
theorem harmonicFreq_zero (c2 : ℝ) : harmonicFreq c2 0 0 0 0 = 0 := by
  simp [harmonicFreq_def]

@[simp]
theorem harmonicFreq_one_zero_zero_zero (c2 : ℝ) :
    harmonicFreq c2 1 0 0 0 = (inPlaneFreq0 c2 : ℂ) := by
  simp [harmonicFreq_def]

@[simp]
theorem harmonicFreq_zero_one_zero_zero (c2 : ℝ) :
    harmonicFreq c2 0 1 0 0 = (outOfPlaneFreq0 c2 : ℂ) := by
  simp [harmonicFreq_def]

@[simp]
theorem harmonicFreq_zero_zero_one_zero (c2 : ℝ) :
    harmonicFreq c2 0 0 1 0 = Complex.I * (hyperbolicExp0 c2 : ℂ) := by
  simp [harmonicFreq_def]

@[simp]
theorem harmonicFreq_zero_zero_zero_one (c2 : ℝ) :
    harmonicFreq c2 0 0 0 1 = 1 := by
  simp [harmonicFreq_def]

theorem harmonicFreq_neg (c2 : ℝ) (s t u r : ℤ) :
    harmonicFreq c2 (-s) (-t) (-u) (-r) = -harmonicFreq c2 s t u r := by
  simp only [harmonicFreq_def, Int.cast_neg]
  ring

theorem harmonicFreq_add (c2 : ℝ) (h1 h2 : HarmonicIndex) :
    harmonicFreq c2 (h1.1 + h2.1) (h1.2.1 + h2.2.1)
        (h1.2.2.1 + h2.2.2.1) (h1.2.2.2 + h2.2.2.2) =
      harmonicFreq c2 h1.1 h1.2.1 h1.2.2.1 h1.2.2.2 +
        harmonicFreq c2 h2.1 h2.2.1 h2.2.2.1 h2.2.2.2 := by
  simp only [harmonicFreq_def, Int.cast_add]
  ring

/-! ### Formal multi-index trigonometric expansions and partial sum evaluators -/

/-- Type-1 formal multi-index trigonometric expansion (`\label{formal sol}`, `main.tex:232–240`)
with `cos` in `x` and `z`, and `sin` in `y`, used for `S_1`-breaking (`x \to z`). -/
structure FormalSeriesType1 where
  /-- Multi-index harmonic coefficient `x_{ijkm}^{stur}` of
  `\cos(s\theta_1 + t\theta_2 + u\theta_3 + r f)`. -/
  xCoeff : OrderIndex → HarmonicIndex → ℂ
  /-- Multi-index harmonic coefficient `y_{ijkm}^{stur}` of
  `\sin(s\theta_1 + t\theta_2 + u\theta_3 + r f)`. -/
  yCoeff : OrderIndex → HarmonicIndex → ℂ
  /-- Multi-index harmonic coefficient `z_{ijkm}^{stur}` of
  `\cos(s\theta_1 + t\theta_2 + u\theta_3 + r f)`. -/
  zCoeff : OrderIndex → HarmonicIndex → ℂ

/-- Type-2 formal multi-index trigonometric expansion (`\label{formal solution type2}`,
`main.tex:297–305`) with `cos` in `x`, and `sin` in `y` and `z`, used for `S_2`-breaking. -/
structure FormalSeriesType2 where
  /-- Multi-index harmonic coefficient `x_{ijkm}^{stur}` of
  `\cos(s\theta_1 + t\theta_2 + u\theta_3 + r f)`. -/
  xCoeff : OrderIndex → HarmonicIndex → ℂ
  /-- Multi-index harmonic coefficient `y_{ijkm}^{stur}` of
  `\sin(s\theta_1 + t\theta_2 + u\theta_3 + r f)`. -/
  yCoeff : OrderIndex → HarmonicIndex → ℂ
  /-- Multi-index harmonic coefficient `z_{ijkm}^{stur}` of
  `\sin(s\theta_1 + t\theta_2 + u\theta_3 + r f)`. -/
  zCoeff : OrderIndex → HarmonicIndex → ℂ

/-- Formal power-series expansions (`\label{frequency}`, `main.tex:242–249`) of the perturbed
frequencies `\omega, \nu, \lambda` and coupling correction `\Delta`. -/
structure FreqCorrectionSeries where
  /-- Multi-index coefficient `\omega_{ijkm}` of `\omega`. -/
  omegaCoeff : OrderIndex → ℂ
  /-- Multi-index coefficient `\nu_{ijkm}` of `\nu`. -/
  nuCoeff : OrderIndex → ℂ
  /-- Multi-index coefficient `\lambda_{ijkm}` of `\lambda`. -/
  lambdaCoeff : OrderIndex → ℂ
  /-- Multi-index coefficient `d_{ijkm}` of `\Delta`. -/
  dCoeff : OrderIndex → ℂ

/-- Finite box of multi-indices `(i, j, k, m)` of total order `i + j + k + m \le N`. -/
def orderIndicesUpTo (N : ℕ) : Finset OrderIndex :=
  (Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ
    Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter fun idx ↦ totalOrder idx ≤ N

theorem orderIndicesUpTo_def (N : ℕ) :
    orderIndicesUpTo N =
      (Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ
        Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter fun idx ↦ totalOrder idx ≤ N := by
  rfl

theorem mem_orderIndicesUpTo_iff (N : ℕ) (idx : OrderIndex) :
    idx ∈ orderIndicesUpTo N ↔ totalOrder idx ≤ N := by
  simp only [orderIndicesUpTo_def, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    totalOrder_def]
  constructor
  · exact fun h ↦ h.2
  · intro h; refine ⟨⟨?_, ?_, ?_, ?_⟩, h⟩ <;> omega

/-- Finite box of harmonics `(s, t, u, r)` with `|s| + |t| + |u| + |r| \le N`. -/
def harmonicsUpTo (N : ℕ) : Finset HarmonicIndex :=
  (Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ
    Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
    fun harm ↦ harmonicOrder harm ≤ N

theorem harmonicsUpTo_def (N : ℕ) :
    harmonicsUpTo N =
      (Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ
        Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
        fun harm ↦ harmonicOrder harm ≤ N := by rfl

theorem mem_harmonicsUpTo_iff (N : ℕ) (harm : HarmonicIndex) :
    harm ∈ harmonicsUpTo N ↔ harmonicOrder harm ≤ N := by
  simp only [harmonicsUpTo_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    harmonicOrder_def]
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, h⟩ <;> omega

/-- Amplitude-eccentricity monomial `\alpha_1^i \alpha_2^j \alpha_3^k e^m`. -/
noncomputable def monomialFactor (idx : OrderIndex) (α1 α2 : ℝ) (α3 : ℂ) (e : ℝ) : ℂ :=
  (α1 : ℂ) ^ idx.1 * (α2 : ℂ) ^ idx.2.1 * α3 ^ idx.2.2.1 * (e : ℂ) ^ idx.2.2.2

theorem monomialFactor_def (idx : OrderIndex) (α1 α2 : ℝ) (α3 : ℂ) (e : ℝ) :
    monomialFactor idx α1 α2 α3 e =
      (α1 : ℂ) ^ idx.1 * (α2 : ℂ) ^ idx.2.1 * α3 ^ idx.2.2.1 * (e : ℂ) ^ idx.2.2.2 := by rfl

@[simp]
theorem monomialFactor_apply (i j k m : ℕ) (α1 α2 : ℝ) (α3 : ℂ) (e : ℝ) :
    monomialFactor (i, j, k, m) α1 α2 α3 e =
      (α1 : ℂ) ^ i * (α2 : ℂ) ^ j * α3 ^ k * (e : ℂ) ^ m := by rfl

/-- Trigonometric phase `s \theta_1 + t \theta_2 + u \theta_3 + r f`. -/
noncomputable def harmonicPhase (harm : HarmonicIndex) (θ1 θ2 θ3 : ℂ) (f : ℝ) : ℂ :=
  (harm.1 : ℂ) * θ1 + (harm.2.1 : ℂ) * θ2 + (harm.2.2.1 : ℂ) * θ3 + (harm.2.2.2 : ℂ) * (f : ℂ)

theorem harmonicPhase_def (harm : HarmonicIndex) (θ1 θ2 θ3 : ℂ) (f : ℝ) :
    harmonicPhase harm θ1 θ2 θ3 f =
      (harm.1 : ℂ) * θ1 + (harm.2.1 : ℂ) * θ2 +
        (harm.2.2.1 : ℂ) * θ3 + (harm.2.2.2 : ℂ) * (f : ℂ) := by rfl

@[simp]
theorem harmonicPhase_apply (s t u r : ℤ) (θ1 θ2 θ3 : ℂ) (f : ℝ) :
    harmonicPhase (s, t, u, r) θ1 θ2 θ3 f =
      (s : ℂ) * θ1 + (t : ℂ) * θ2 + (u : ℂ) * θ3 + (r : ℂ) * (f : ℂ) := by rfl

/-- Finite-order partial sum of `x(f)` up to total order `N` for a Type-1 formal series. -/
noncomputable def FormalSeriesType1.evalXUpToN (S : FormalSeriesType1) (N : ℕ)
    (α1 α2 : ℝ) (α3 θ1 θ2 θ3 : ℂ) (e f : ℝ) : ℂ :=
  ∑ idx ∈ orderIndicesUpTo N,
    (∑ harm ∈ harmonicsUpTo (totalOrder idx),
      S.xCoeff idx harm * Complex.cos (harmonicPhase harm θ1 θ2 θ3 f)) *
    monomialFactor idx α1 α2 α3 e

/-- Finite-order partial sum of `y(f)` up to total order `N` for a Type-1 formal series. -/
noncomputable def FormalSeriesType1.evalYUpToN (S : FormalSeriesType1) (N : ℕ)
    (α1 α2 : ℝ) (α3 θ1 θ2 θ3 : ℂ) (e f : ℝ) : ℂ :=
  ∑ idx ∈ orderIndicesUpTo N,
    (∑ harm ∈ harmonicsUpTo (totalOrder idx),
      S.yCoeff idx harm * Complex.sin (harmonicPhase harm θ1 θ2 θ3 f)) *
    monomialFactor idx α1 α2 α3 e

/-- Finite-order partial sum of `z(f)` up to total order `N` for a Type-1 formal series. -/
noncomputable def FormalSeriesType1.evalZUpToN (S : FormalSeriesType1) (N : ℕ)
    (α1 α2 : ℝ) (α3 θ1 θ2 θ3 : ℂ) (e f : ℝ) : ℂ :=
  ∑ idx ∈ orderIndicesUpTo N,
    (∑ harm ∈ harmonicsUpTo (totalOrder idx),
      S.zCoeff idx harm * Complex.cos (harmonicPhase harm θ1 θ2 θ3 f)) *
    monomialFactor idx α1 α2 α3 e

/-- Finite-order partial sum of `x(f)` up to total order `N` for a Type-2 formal series. -/
noncomputable def FormalSeriesType2.evalXUpToN (S : FormalSeriesType2) (N : ℕ)
    (α1 α2 : ℝ) (α3 θ1 θ2 θ3 : ℂ) (e f : ℝ) : ℂ :=
  ∑ idx ∈ orderIndicesUpTo N,
    (∑ harm ∈ harmonicsUpTo (totalOrder idx),
      S.xCoeff idx harm * Complex.cos (harmonicPhase harm θ1 θ2 θ3 f)) *
    monomialFactor idx α1 α2 α3 e

/-- Finite-order partial sum of `y(f)` up to total order `N` for a Type-2 formal series. -/
noncomputable def FormalSeriesType2.evalYUpToN (S : FormalSeriesType2) (N : ℕ)
    (α1 α2 : ℝ) (α3 θ1 θ2 θ3 : ℂ) (e f : ℝ) : ℂ :=
  ∑ idx ∈ orderIndicesUpTo N,
    (∑ harm ∈ harmonicsUpTo (totalOrder idx),
      S.yCoeff idx harm * Complex.sin (harmonicPhase harm θ1 θ2 θ3 f)) *
    monomialFactor idx α1 α2 α3 e

/-- Finite-order partial sum of `z(f)` up to total order `N` for a Type-2 formal series. -/
noncomputable def FormalSeriesType2.evalZUpToN (S : FormalSeriesType2) (N : ℕ)
    (α1 α2 : ℝ) (α3 θ1 θ2 θ3 : ℂ) (e f : ℝ) : ℂ :=
  ∑ idx ∈ orderIndicesUpTo N,
    (∑ harm ∈ harmonicsUpTo (totalOrder idx),
      S.zCoeff idx harm * Complex.sin (harmonicPhase harm θ1 θ2 θ3 f)) *
    monomialFactor idx α1 α2 α3 e

/-- Finite-order partial sum of `\omega` up to total order `N`. -/
noncomputable def FreqCorrectionSeries.evalOmegaUpToN (F : FreqCorrectionSeries) (N : ℕ)
    (α1 α2 : ℝ) (α3 : ℂ) (e : ℝ) : ℂ :=
  ∑ idx ∈ orderIndicesUpTo N, F.omegaCoeff idx * monomialFactor idx α1 α2 α3 e

/-- Finite-order partial sum of `\nu` up to total order `N`. -/
noncomputable def FreqCorrectionSeries.evalNuUpToN (F : FreqCorrectionSeries) (N : ℕ)
    (α1 α2 : ℝ) (α3 : ℂ) (e : ℝ) : ℂ :=
  ∑ idx ∈ orderIndicesUpTo N, F.nuCoeff idx * monomialFactor idx α1 α2 α3 e

/-- Finite-order partial sum of `\lambda` up to total order `N`. -/
noncomputable def FreqCorrectionSeries.evalLambdaUpToN (F : FreqCorrectionSeries) (N : ℕ)
    (α1 α2 : ℝ) (α3 : ℂ) (e : ℝ) : ℂ :=
  ∑ idx ∈ orderIndicesUpTo N, F.lambdaCoeff idx * monomialFactor idx α1 α2 α3 e

/-- Finite-order partial sum of `\Delta` up to total order `N`. -/
noncomputable def FreqCorrectionSeries.evalDUpToN (F : FreqCorrectionSeries) (N : ℕ)
    (α1 α2 : ℝ) (α3 : ℂ) (e : ℝ) : ℂ :=
  ∑ idx ∈ orderIndicesUpTo N, F.dCoeff idx * monomialFactor idx α1 α2 α3 e

/-! ### Initialization conditions for `S_1` (`x \to z`) and `S_2` (`y \to z`, `z \to y`) -/

/-- Initialization predicate (`main.tex:227, 255–260`) binding a Type-1 formal series and
frequency/coupling expansion to the `S_1`-breaking modified linear solution. -/
structure IsInitializedS1 (c2 η : ℝ) (S : FormalSeriesType1)
    (F : FreqCorrectionSeries) : Prop where
  /-- Zeroth-order in-plane frequency `\omega_{0000} = \omega_0`. -/
  omega_zero : F.omegaCoeff (0, 0, 0, 0) = (inPlaneFreq0 c2 : ℂ)
  /-- Zeroth-order out-of-plane frequency `\nu_{0000} = \nu_0`. -/
  nu_zero : F.nuCoeff (0, 0, 0, 0) = (outOfPlaneFreq0 c2 : ℂ)
  /-- Zeroth-order hyperbolic exponent `\lambda_{0000} = \lambda_0`. -/
  lambda_zero : F.lambdaCoeff (0, 0, 0, 0) = (hyperbolicExp0 c2 : ℂ)
  /-- Zeroth-order bifurcation correction `d_{0000} = \nu_0^2 - \omega_0^2`. -/
  d_zero : F.dCoeff (0, 0, 0, 0) = (d0000S1 c2 : ℂ)
  /-- Order-1 `x`-coefficients: `x_{1000}^{1000} = x_{0010}^{0010} = 1`, all others `0`. -/
  x_order1 : ∀ idx harm, totalOrder idx = 1 →
    S.xCoeff idx harm =
      if (idx = (1, 0, 0, 0) ∧ harm = (1, 0, 0, 0)) ∨
        (idx = (0, 0, 1, 0) ∧ harm = (0, 0, 1, 0)) then 1 else 0
  /-- Order-1 `y`-coefficients: `y_{1000}^{1000} = \kappa_1`, `y_{0010}^{0010} = i\kappa_2`,
  all others `0`. -/
  y_order1 : ∀ idx harm, totalOrder idx = 1 →
    S.yCoeff idx harm =
      if idx = (1, 0, 0, 0) ∧ harm = (1, 0, 0, 0) then (kappa1 c2 : ℂ)
      else if idx = (0, 0, 1, 0) ∧ harm = (0, 0, 1, 0) then Complex.I * (kappa2 c2 : ℂ)
      else 0
  /-- Order-1 `z`-coefficients: `z_{1000}^{1000} = \eta`, `z_{0100}^{0100} = 1`,
  `z_{0010}^{0010} = \eta \kappa_3`, all others `0`. -/
  z_order1 : ∀ idx harm, totalOrder idx = 1 →
    S.zCoeff idx harm =
      if idx = (1, 0, 0, 0) ∧ harm = (1, 0, 0, 0) then (η : ℂ)
      else if idx = (0, 1, 0, 0) ∧ harm = (0, 1, 0, 0) then 1
      else if idx = (0, 0, 1, 0) ∧ harm = (0, 0, 1, 0) then (η : ℂ) * (kappa3S1 c2 : ℂ)
      else 0

theorem IsInitializedS1.x_1000_1000 {c2 η : ℝ} {S : FormalSeriesType1}
    {F : FreqCorrectionSeries} (h : IsInitializedS1 c2 η S F) :
    S.xCoeff (1, 0, 0, 0) (1, 0, 0, 0) = 1 := by
  simp [h.x_order1 (1, 0, 0, 0) (1, 0, 0, 0) rfl]

theorem IsInitializedS1.x_0010_0010 {c2 η : ℝ} {S : FormalSeriesType1}
    {F : FreqCorrectionSeries} (h : IsInitializedS1 c2 η S F) :
    S.xCoeff (0, 0, 1, 0) (0, 0, 1, 0) = 1 := by
  simp [h.x_order1 (0, 0, 1, 0) (0, 0, 1, 0) rfl]

theorem IsInitializedS1.y_1000_1000 {c2 η : ℝ} {S : FormalSeriesType1}
    {F : FreqCorrectionSeries} (h : IsInitializedS1 c2 η S F) :
    S.yCoeff (1, 0, 0, 0) (1, 0, 0, 0) = (kappa1 c2 : ℂ) := by
  simp [h.y_order1 (1, 0, 0, 0) (1, 0, 0, 0) rfl]

theorem IsInitializedS1.y_0010_0010 {c2 η : ℝ} {S : FormalSeriesType1}
    {F : FreqCorrectionSeries} (h : IsInitializedS1 c2 η S F) :
    S.yCoeff (0, 0, 1, 0) (0, 0, 1, 0) = Complex.I * (kappa2 c2 : ℂ) := by
  simp [h.y_order1 (0, 0, 1, 0) (0, 0, 1, 0) rfl]

theorem IsInitializedS1.z_1000_1000 {c2 η : ℝ} {S : FormalSeriesType1}
    {F : FreqCorrectionSeries} (h : IsInitializedS1 c2 η S F) :
    S.zCoeff (1, 0, 0, 0) (1, 0, 0, 0) = (η : ℂ) := by
  simp [h.z_order1 (1, 0, 0, 0) (1, 0, 0, 0) rfl]

theorem IsInitializedS1.z_0100_0100 {c2 η : ℝ} {S : FormalSeriesType1}
    {F : FreqCorrectionSeries} (h : IsInitializedS1 c2 η S F) :
    S.zCoeff (0, 1, 0, 0) (0, 1, 0, 0) = 1 := by
  simp [h.z_order1 (0, 1, 0, 0) (0, 1, 0, 0) rfl]

theorem IsInitializedS1.z_0010_0010 {c2 η : ℝ} {S : FormalSeriesType1}
    {F : FreqCorrectionSeries} (h : IsInitializedS1 c2 η S F) :
    S.zCoeff (0, 0, 1, 0) (0, 0, 1, 0) = (η : ℂ) * (kappa3S1 c2 : ℂ) := by
  simp [h.z_order1 (0, 0, 1, 0) (0, 0, 1, 0) rfl]

/-- Initialization predicate (`main.tex:272–279`) binding a Type-2 formal series and
frequency/coupling expansion to the `S_2`-breaking `y \to z` modified linear solution. -/
structure IsInitializedY2Z (c2 η : ℝ) (S : FormalSeriesType2)
    (F : FreqCorrectionSeries) : Prop where
  /-- Zeroth-order in-plane frequency `\omega_{0000} = \omega_0`. -/
  omega_zero : F.omegaCoeff (0, 0, 0, 0) = (inPlaneFreq0 c2 : ℂ)
  /-- Zeroth-order out-of-plane frequency `\nu_{0000} = \nu_0`. -/
  nu_zero : F.nuCoeff (0, 0, 0, 0) = (outOfPlaneFreq0 c2 : ℂ)
  /-- Zeroth-order hyperbolic exponent `\lambda_{0000} = \lambda_0`. -/
  lambda_zero : F.lambdaCoeff (0, 0, 0, 0) = (hyperbolicExp0 c2 : ℂ)
  /-- Zeroth-order bifurcation correction `d_{0000} = (\nu_0^2 - \omega_0^2) / \kappa_1`. -/
  d_zero : F.dCoeff (0, 0, 0, 0) = (d0000Y2Z c2 : ℂ)
  /-- Order-1 `x`-coefficients: `x_{1000}^{1000} = x_{0010}^{0010} = 1`, all others `0`. -/
  x_order1 : ∀ idx harm, totalOrder idx = 1 →
    S.xCoeff idx harm =
      if (idx = (1, 0, 0, 0) ∧ harm = (1, 0, 0, 0)) ∨
        (idx = (0, 0, 1, 0) ∧ harm = (0, 0, 1, 0)) then 1 else 0
  /-- Order-1 `y`-coefficients: `y_{1000}^{1000} = \kappa_1`, `y_{0010}^{0010} = i\kappa_2`,
  all others `0`. -/
  y_order1 : ∀ idx harm, totalOrder idx = 1 →
    S.yCoeff idx harm =
      if idx = (1, 0, 0, 0) ∧ harm = (1, 0, 0, 0) then (kappa1 c2 : ℂ)
      else if idx = (0, 0, 1, 0) ∧ harm = (0, 0, 1, 0) then Complex.I * (kappa2 c2 : ℂ)
      else 0
  /-- Order-1 `z`-coefficients: `z_{0100}^{0100} = 1`, `z_{1000}^{1000} = \eta`,
  `z_{0010}^{0010} = i \eta \kappa_3`, all others `0`. -/
  z_order1 : ∀ idx harm, totalOrder idx = 1 →
    S.zCoeff idx harm =
      if idx = (0, 1, 0, 0) ∧ harm = (0, 1, 0, 0) then 1
      else if idx = (1, 0, 0, 0) ∧ harm = (1, 0, 0, 0) then (η : ℂ)
      else if idx = (0, 0, 1, 0) ∧ harm = (0, 0, 1, 0) then
        Complex.I * (η : ℂ) * (kappa3Y2Z c2 : ℂ)
      else 0

/-- Initialization predicate (`main.tex:290–296`) binding a Type-2 formal series and
frequency/coupling expansion to the `S_2`-breaking `z \to y` modified linear solution. -/
structure IsInitializedZ2Y (c2 η : ℝ) (S : FormalSeriesType2)
    (F : FreqCorrectionSeries) : Prop where
  /-- Zeroth-order in-plane frequency `\omega_{0000} = \omega_0`. -/
  omega_zero : F.omegaCoeff (0, 0, 0, 0) = (inPlaneFreq0 c2 : ℂ)
  /-- Zeroth-order out-of-plane frequency `\nu_{0000} = \nu_0`. -/
  nu_zero : F.nuCoeff (0, 0, 0, 0) = (outOfPlaneFreq0 c2 : ℂ)
  /-- Zeroth-order hyperbolic exponent `\lambda_{0000} = \lambda_0`. -/
  lambda_zero : F.lambdaCoeff (0, 0, 0, 0) = (hyperbolicExp0 c2 : ℂ)
  /-- Zeroth-order bifurcation correction `d_{0000} = 1/(2\nu_0) - \nu_0/2`. -/
  d_zero : F.dCoeff (0, 0, 0, 0) = (d0000Z2Y c2 : ℂ)
  /-- Order-1 `x`-coefficients: `x_{1000}^{1000} = x_{0010}^{0010} = 1`, `x_{0100}^{0100} = \eta`,
  all others `0`. -/
  x_order1 : ∀ idx harm, totalOrder idx = 1 →
    S.xCoeff idx harm =
      if (idx = (1, 0, 0, 0) ∧ harm = (1, 0, 0, 0)) ∨
        (idx = (0, 0, 1, 0) ∧ harm = (0, 0, 1, 0)) then 1
      else if idx = (0, 1, 0, 0) ∧ harm = (0, 1, 0, 0) then (η : ℂ)
      else 0
  /-- Order-1 `y`-coefficients: `y_{1000}^{1000} = \kappa_1`, `y_{0100}^{0100} = \eta\kappa_3`,
  `y_{0010}^{0010} = i\kappa_2`, all others `0`. -/
  y_order1 : ∀ idx harm, totalOrder idx = 1 →
    S.yCoeff idx harm =
      if idx = (1, 0, 0, 0) ∧ harm = (1, 0, 0, 0) then (kappa1 c2 : ℂ)
      else if idx = (0, 1, 0, 0) ∧ harm = (0, 1, 0, 0) then (η : ℂ) * (kappa3Z2Y c2 : ℂ)
      else if idx = (0, 0, 1, 0) ∧ harm = (0, 0, 1, 0) then Complex.I * (kappa2 c2 : ℂ)
      else 0
  /-- Order-1 `z`-coefficients: `z_{0100}^{0100} = 1`, all others `0`. -/
  z_order1 : ∀ idx harm, totalOrder idx = 1 →
    S.zCoeff idx harm =
      if idx = (0, 1, 0, 0) ∧ harm = (0, 1, 0, 0) then 1 else 0

/-! ### Non-singular homological linear system (`\label{eq1}`–`\label{eq2}`, `main.tex:624–645`) -/

/-- In-plane `2 \times 2` homological coefficient matrix (`\label{eq1}`, `main.tex:626–629`)
for complex harmonic frequency `w = \tilde{\omega}_{stur}`. -/
def homologicalInPlaneMat (c2 : ℝ) (w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-w ^ 2 - 1 - 2 * (c2 : ℂ), -2 * w;
     -2 * w, -w ^ 2 + (c2 : ℂ) - 1]

theorem homologicalInPlaneMat_def (c2 : ℝ) (w : ℂ) :
    homologicalInPlaneMat c2 w =
      !![-w ^ 2 - 1 - 2 * (c2 : ℂ), -2 * w;
         -2 * w, -w ^ 2 + (c2 : ℂ) - 1] := by rfl

/-- Exact factored determinant of `homologicalInPlaneMat c2 w` for `1 < c_2`. -/
theorem det_homologicalInPlaneMat {c2 : ℝ} (hc2 : 1 < c2) (w : ℂ) :
    (homologicalInPlaneMat c2 w).det =
      (w ^ 2 - (inPlaneFreq0 c2 : ℂ) ^ 2) * (w ^ 2 + (hyperbolicExp0 c2 : ℂ) ^ 2) := by
  rw [homologicalInPlaneMat_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  calc (-w ^ 2 - 1 - 2 * (c2 : ℂ)) * (-w ^ 2 + (c2 : ℂ) - 1) - (-2 * w) * (-2 * w)
      = (w ^ 2 + 2 * (c2 : ℂ) + 1) * (w ^ 2 - (c2 : ℂ) + 1) - 4 * w ^ 2 := by ring
    _ = (w ^ 2 - (inPlaneFreq0 c2 : ℂ) ^ 2) * (w ^ 2 + (hyperbolicExp0 c2 : ℂ) ^ 2) :=
        inPlaneCharPoly_factor hc2 w

/-- Non-vanishing of `det (homologicalInPlaneMat c2 w)` away from the in-plane center and
hyperbolic eigenvalues `w^2 = \omega_0^2` and `w^2 = -\lambda_0^2`. -/
theorem det_homologicalInPlaneMat_ne_zero {c2 : ℝ} (hc2 : 1 < c2) {w : ℂ}
    (hw1 : w ^ 2 ≠ (inPlaneFreq0 c2 : ℂ) ^ 2) (hw2 : w ^ 2 ≠ -(hyperbolicExp0 c2 : ℂ) ^ 2) :
    (homologicalInPlaneMat c2 w).det ≠ 0 := by
  rw [det_homologicalInPlaneMat hc2]
  exact mul_ne_zero (sub_ne_zero.mpr hw1) (fun h ↦ hw2 (eq_neg_of_add_eq_zero_left h))

/-- Invertibility (`IsUnit` determinant) of `homologicalInPlaneMat c2 w` under non-resonance. -/
theorem isUnit_det_homologicalInPlaneMat {c2 : ℝ} (hc2 : 1 < c2) {w : ℂ}
    (hw1 : w ^ 2 ≠ (inPlaneFreq0 c2 : ℂ) ^ 2) (hw2 : w ^ 2 ≠ -(hyperbolicExp0 c2 : ℂ) ^ 2) :
    IsUnit (homologicalInPlaneMat c2 w).det :=
  Ne.isUnit (det_homologicalInPlaneMat_ne_zero hc2 hw1 hw2)

/-- Closed-form solution for `x_{ijkm}^{stur}` in the non-singular homological system. -/
noncomputable def homologicalNonSingularX (c2 : ℝ) (w p q : ℂ) : ℂ :=
  ((-w ^ 2 + (c2 : ℂ) - 1) * p + 2 * w * q) / (homologicalInPlaneMat c2 w).det

theorem homologicalNonSingularX_def (c2 : ℝ) (w p q : ℂ) :
    homologicalNonSingularX c2 w p q =
      ((-w ^ 2 + (c2 : ℂ) - 1) * p + 2 * w * q) / (homologicalInPlaneMat c2 w).det := by rfl

/-- Closed-form solution for `y_{ijkm}^{stur}` in the non-singular homological system. -/
noncomputable def homologicalNonSingularY (c2 : ℝ) (w p q : ℂ) : ℂ :=
  (2 * w * p + (-w ^ 2 - 1 - 2 * (c2 : ℂ)) * q) / (homologicalInPlaneMat c2 w).det

theorem homologicalNonSingularY_def (c2 : ℝ) (w p q : ℂ) :
    homologicalNonSingularY c2 w p q =
      (2 * w * p + (-w ^ 2 - 1 - 2 * (c2 : ℂ)) * q) / (homologicalInPlaneMat c2 w).det := by rfl

/-- Closed-form solution for `z_{ijkm}^{stur}` in the non-singular homological system. -/
noncomputable def homologicalNonSingularZ (c2 η d0000 : ℝ) (w p q τ : ℂ) : ℂ :=
  (τ + (η : ℂ) * (d0000 : ℂ) * homologicalNonSingularX c2 w p q) / ((c2 : ℂ) - w ^ 2)

theorem homologicalNonSingularZ_def (c2 η d0000 : ℝ) (w p q τ : ℂ) :
    homologicalNonSingularZ c2 η d0000 w p q τ =
      (τ + (η : ℂ) * (d0000 : ℂ) * homologicalNonSingularX c2 w p q) / ((c2 : ℂ) - w ^ 2) := by
  rfl

private lemma mulVec_fin2 (M : Matrix (Fin 2) (Fin 2) ℂ) (x y : ℂ) :
    M *ᵥ ![x, y] = ![M 0 0 * x + M 0 1 * y, M 1 0 * x + M 1 1 * y] := by
  ext i
  fin_cases i <;>
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma homologicalInPlane_solve {c2 : ℝ} {w : ℂ}
    (hdet : (homologicalInPlaneMat c2 w).det ≠ 0) (p q : ℂ) :
    homologicalInPlaneMat c2 w *ᵥ
      ![homologicalNonSingularX c2 w p q, homologicalNonSingularY c2 w p q] = ![p, q] := by
  have hdet_formula : (homologicalInPlaneMat c2 w).det =
      (-w ^ 2 - 1 - 2 * (c2 : ℂ)) * (-w ^ 2 + (c2 : ℂ) - 1) - 4 * w ^ 2 := by
    rw [homologicalInPlaneMat_def, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [mulVec_fin2]
  ext i
  fin_cases i
  · simp only [homologicalNonSingularX_def, homologicalNonSingularY_def,
      Matrix.cons_val_zero, Fin.zero_eta]
    field_simp [hdet]
    rw [hdet_formula, homologicalInPlaneMat_def]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · simp only [homologicalNonSingularX_def, homologicalNonSingularY_def,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.mk_one]
    field_simp [hdet]
    rw [hdet_formula, homologicalInPlaneMat_def]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

private lemma homologicalInPlane_unique {c2 : ℝ} {w : ℂ}
    (hdet : (homologicalInPlaneMat c2 w).det ≠ 0) {p q x y : ℂ}
    (hxy : homologicalInPlaneMat c2 w *ᵥ ![x, y] = ![p, q]) :
    x = homologicalNonSingularX c2 w p q ∧ y = homologicalNonSingularY c2 w p q := by
  have hdet_formula : (homologicalInPlaneMat c2 w).det =
      (-w ^ 2 - 1 - 2 * (c2 : ℂ)) * (-w ^ 2 + (c2 : ℂ) - 1) - 4 * w ^ 2 := by
    rw [homologicalInPlaneMat_def, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [mulVec_fin2] at hxy
  have h0 : (-w ^ 2 - 1 - 2 * (c2 : ℂ)) * x + (-2 * w) * y = p := by
    have := congr_fun hxy 0
    simp only [homologicalInPlaneMat_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
    exact this
  have h1 : (-2 * w) * x + (-w ^ 2 + (c2 : ℂ) - 1) * y = q := by
    have := congr_fun hxy 1
    simp only [homologicalInPlaneMat_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
    exact this
  refine ⟨?_, ?_⟩
  · rw [homologicalNonSingularX_def, eq_div_iff hdet]
    linear_combination (-w ^ 2 + (c2 : ℂ) - 1) * h0 + (2 * w) * h1 + x * hdet_formula
  · rw [homologicalNonSingularY_def, eq_div_iff hdet]
    linear_combination (2 * w) * h0 + (-w ^ 2 - 1 - 2 * (c2 : ℂ)) * h1 + y * hdet_formula

/-- Existence and exact verification of the closed-form solution `(x, y, z)` to the non-singular
homological system (`\label{eq1}`–`\label{eq2}`, `main.tex:625–644`). -/
theorem homologicalNonSingularSol_spec {c2 : ℝ} (hc2 : 1 < c2) (η d0000 : ℝ) {w : ℂ}
    (hw1 : w ^ 2 ≠ (inPlaneFreq0 c2 : ℂ) ^ 2) (hw2 : w ^ 2 ≠ -(hyperbolicExp0 c2 : ℂ) ^ 2)
    (hw3 : (c2 : ℂ) - w ^ 2 ≠ 0) (p q τ : ℂ) :
    let x := homologicalNonSingularX c2 w p q
    let y := homologicalNonSingularY c2 w p q
    let z := homologicalNonSingularZ c2 η d0000 w p q τ
    homologicalInPlaneMat c2 w *ᵥ ![x, y] = ![p, q] ∧
      ((c2 : ℂ) - w ^ 2) * z = τ + (η : ℂ) * (d0000 : ℂ) * x := by
  refine ⟨homologicalInPlane_solve (det_homologicalInPlaneMat_ne_zero hc2 hw1 hw2) p q, ?_⟩
  simp only [homologicalNonSingularZ_def]
  exact mul_div_cancel₀ _ hw3

/-- Uniqueness of `(x, y, z)` solving the non-singular homological system
(`\label{eq1}`–`\label{eq2}`). -/
theorem homologicalNonSingular_unique {c2 : ℝ} (hc2 : 1 < c2) (η d0000 : ℝ) {w : ℂ}
    (hw1 : w ^ 2 ≠ (inPlaneFreq0 c2 : ℂ) ^ 2) (hw2 : w ^ 2 ≠ -(hyperbolicExp0 c2 : ℂ) ^ 2)
    (hw3 : (c2 : ℂ) - w ^ 2 ≠ 0) {p q τ x y z : ℂ}
    (hxy : homologicalInPlaneMat c2 w *ᵥ ![x, y] = ![p, q])
    (hz : ((c2 : ℂ) - w ^ 2) * z = τ + (η : ℂ) * (d0000 : ℂ) * x) :
    x = homologicalNonSingularX c2 w p q ∧
      y = homologicalNonSingularY c2 w p q ∧
      z = homologicalNonSingularZ c2 η d0000 w p q τ := by
  obtain ⟨hx, hy⟩ := homologicalInPlane_unique (det_homologicalInPlaneMat_ne_zero hc2 hw1 hw2) hxy
  refine ⟨hx, hy, ?_⟩
  rw [homologicalNonSingularZ_def, ← hx, eq_div_iff hw3, mul_comm]
  exact hz

/-! ### Unconditional non-resonance at order 2 for all `1 < c_2` -/

/-- Fundamental order-1 linear mode harmonics `(±1, 0, 0, 0)`, `(0, ±1, 0, 0)`, `(0, 0, ±1, 0)`. -/
def linearOrder1Harmonics : Finset HarmonicIndex :=
  {(1, 0, 0, 0), (-1, 0, 0, 0), (0, 1, 0, 0), (0, -1, 0, 0), (0, 0, 1, 0), (0, 0, -1, 0)}

/-- Fundamental order-1 eccentricity forcing harmonics `(0, 0, 0, ±1)`. -/
def eccOrder1Harmonics : Finset HarmonicIndex :=
  {(0, 0, 0, 1), (0, 0, 0, -1)}

/-- Active order-2 harmonics generated by quadratic products of linear modes (`g_1 + g_2` with
`g_1 \in linearOrder1Harmonics` and `g_2 \in linearOrder1Harmonics \cup eccOrder1Harmonics`). -/
def activeOrder2Harmonics : Finset HarmonicIndex :=
  (linearOrder1Harmonics ×ˢ (linearOrder1Harmonics ∪ eccOrder1Harmonics)).image fun p ↦
    (p.1.1 + p.2.1, p.1.2.1 + p.2.2.1, p.1.2.2.1 + p.2.2.2.1, p.1.2.2.2 + p.2.2.2.2)

private lemma mem_activeOrder2_cases {harm : HarmonicIndex}
    (hharm : harm ∈ activeOrder2Harmonics) :
    let s := harm.1
    let t := harm.2.1
    let u := harm.2.2.1
    let r := harm.2.2.2
    (s = 0 ∧ t = 0 ∧ u = 0 ∧ r = 0) ∨
    ((s = 2 ∨ s = -2) ∧ t = 0 ∧ u = 0 ∧ r = 0) ∨
    (s = 0 ∧ (t = 2 ∨ t = -2) ∧ u = 0 ∧ r = 0) ∨
    (s = 0 ∧ t = 0 ∧ (u = 2 ∨ u = -2) ∧ r = 0) ∨
    ((s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧ u = 0 ∧ r = 0) ∨
    ((s = 1 ∨ s = -1) ∧ t = 0 ∧ (u = 1 ∨ u = -1) ∧ r = 0) ∨
    (s = 0 ∧ (t = 1 ∨ t = -1) ∧ (u = 1 ∨ u = -1) ∧ r = 0) ∨
    ((s = 1 ∨ s = -1) ∧ t = 0 ∧ u = 0 ∧ (r = 1 ∨ r = -1)) ∨
    (s = 0 ∧ (t = 1 ∨ t = -1) ∧ u = 0 ∧ (r = 1 ∨ r = -1)) ∨
    (s = 0 ∧ t = 0 ∧ (u = 1 ∨ u = -1) ∧ (r = 1 ∨ r = -1)) := by
  revert harm
  decide

private lemma real_sq_nonresonant {c2 x : ℝ} (hc2 : 1 < c2)
    (hx1 : x ^ 2 ≠ (inPlaneFreq0 c2) ^ 2) (hx2 : x ^ 2 ≠ (outOfPlaneFreq0 c2) ^ 2) :
    (x : ℂ) ^ 2 ≠ (inPlaneFreq0 c2 : ℂ) ^ 2 ∧
      (x : ℂ) ^ 2 ≠ (outOfPlaneFreq0 c2 : ℂ) ^ 2 ∧
      (x : ℂ) ^ 2 ≠ -(hyperbolicExp0 c2 : ℂ) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; apply hx1; exact_mod_cast h
  · intro h; apply hx2; exact_mod_cast h
  · intro h
    have hreal : x ^ 2 = -(hyperbolicExp0 c2) ^ 2 := by
      have hcast : ((x ^ 2 : ℝ) : ℂ) = ((-(hyperbolicExp0 c2) ^ 2 : ℝ) : ℂ) := by
        push_cast; exact h
      exact_mod_cast hcast
    nlinarith [sq_nonneg x, hyperbolicExp0_pos hc2]

private lemma complex_imag_sq_nonresonant {c2 a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    let w : ℂ := (a : ℂ) + Complex.I * (b : ℂ)
    w ^ 2 ≠ (inPlaneFreq0 c2 : ℂ) ^ 2 ∧
      w ^ 2 ≠ (outOfPlaneFreq0 c2 : ℂ) ^ 2 ∧
      w ^ 2 ≠ -(hyperbolicExp0 c2 : ℂ) ^ 2 := by
  intro w
  have him : (w ^ 2).im = 2 * a * b := by
    simp only [w, sq, Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, zero_mul, Complex.I_im, one_mul, Complex.ofReal_im, sub_zero, add_zero,
      Complex.add_im, zero_add]
    ring
  have him_ne : (w ^ 2).im ≠ 0 := by
    rw [him]; exact mul_ne_zero (mul_ne_zero two_ne_zero ha) hb
  refine ⟨?_, ?_, ?_⟩
  · intro h; apply him_ne; rw [h]; simp [sq]
  · intro h; apply him_ne; rw [h]; simp [sq]
  · intro h; apply him_ne; rw [h]; simp [sq]

private def NonresonantHarm (c2 : ℝ) (s t u r : ℤ) : Prop :=
  let w := harmonicFreq c2 s t u r
  w ^ 2 ≠ (inPlaneFreq0 c2 : ℂ) ^ 2 ∧
    w ^ 2 ≠ (outOfPlaneFreq0 c2 : ℂ) ^ 2 ∧
    w ^ 2 ≠ -(hyperbolicExp0 c2 : ℂ) ^ 2

private lemma harmonic_neg_nonresonant {c2 : ℝ} {s t u r : ℤ}
    (s' t' u' r' : ℤ) (h : NonresonantHarm c2 s t u r)
    (hs : s' = -s := by decide) (ht : t' = -t := by decide)
    (hu : u' = -u := by decide) (hr : r' = -r := by decide) :
    NonresonantHarm c2 s' t' u' r' := by
  subst hs ht hu hr
  simpa [NonresonantHarm, harmonicFreq_neg, neg_sq] using h

private lemma harmonic_real_nonresonant {c2 : ℝ} (hc2 : 1 < c2) {s t u r : ℤ} {x : ℝ}
    (hw : harmonicFreq c2 s t u r = (x : ℂ))
    (hx1 : x ^ 2 ≠ (inPlaneFreq0 c2) ^ 2) (hx2 : x ^ 2 ≠ (outOfPlaneFreq0 c2) ^ 2) :
    NonresonantHarm c2 s t u r := by
  simpa [NonresonantHarm, hw] using real_sq_nonresonant (x := x) hc2 hx1 hx2

private lemma harmonic_imag_nonresonant {c2 : ℝ} {s t u r : ℤ} {a b : ℝ}
    (hw : harmonicFreq c2 s t u r = (a : ℂ) + Complex.I * (b : ℂ)) (ha : a ≠ 0) (hb : b ≠ 0) :
    NonresonantHarm c2 s t u r := by
  simpa [NonresonantHarm, hw] using complex_imag_sq_nonresonant (c2 := c2) ha hb

private lemma nonres_0000 {c2 : ℝ} (hc2 : 1 < c2) : NonresonantHarm c2 0 0 0 0 :=
  harmonic_real_nonresonant (x := 0) hc2 (by simp)
    (by nlinarith [one_lt_inPlaneFreq0 hc2]) (by nlinarith [one_lt_outOfPlaneFreq0 hc2])

private lemma nonres_2000 {c2 : ℝ} (hc2 : 1 < c2) : NonresonantHarm c2 2 0 0 0 :=
  harmonic_real_nonresonant (x := 2 * inPlaneFreq0 c2) hc2 (by simp [harmonicFreq_def])
    (by nlinarith [one_lt_inPlaneFreq0 hc2])
    (by nlinarith [one_lt_outOfPlaneFreq0 hc2, outOfPlaneFreq0_lt_inPlaneFreq0 hc2])

private lemma nonres_0200 {c2 : ℝ} (hc2 : 1 < c2) : NonresonantHarm c2 0 2 0 0 :=
  harmonic_real_nonresonant (x := 2 * outOfPlaneFreq0 c2) hc2 (by simp [harmonicFreq_def])
    (by nlinarith [one_lt_outOfPlaneFreq0 hc2, inPlaneFreq0_sub_outOfPlaneFreq0_lt hc2,
      inPlaneFreq0_pos hc2])
    (by nlinarith [one_lt_outOfPlaneFreq0 hc2])

private lemma nonres_1100 {c2 : ℝ} (hc2 : 1 < c2) : NonresonantHarm c2 1 1 0 0 :=
  harmonic_real_nonresonant (x := inPlaneFreq0 c2 + outOfPlaneFreq0 c2) hc2
    (by simp [harmonicFreq_def])
    (by nlinarith [one_lt_inPlaneFreq0 hc2, one_lt_outOfPlaneFreq0 hc2])
    (by nlinarith [one_lt_inPlaneFreq0 hc2, one_lt_outOfPlaneFreq0 hc2,
      outOfPlaneFreq0_lt_inPlaneFreq0 hc2])

private lemma nonres_1m100 {c2 : ℝ} (hc2 : 1 < c2) : NonresonantHarm c2 1 (-1) 0 0 :=
  harmonic_real_nonresonant (x := inPlaneFreq0 c2 - outOfPlaneFreq0 c2) hc2
    (by simp [harmonicFreq_def, sub_eq_add_neg])
    (by nlinarith [one_lt_inPlaneFreq0 hc2, outOfPlaneFreq0_lt_inPlaneFreq0 hc2,
      inPlaneFreq0_sub_outOfPlaneFreq0_lt hc2])
    (by nlinarith [one_lt_outOfPlaneFreq0 hc2, outOfPlaneFreq0_lt_inPlaneFreq0 hc2,
      inPlaneFreq0_sub_outOfPlaneFreq0_lt hc2])

private lemma nonres_0020 {c2 : ℝ} (hc2 : 1 < c2) : NonresonantHarm c2 0 0 2 0 := by
  unfold NonresonantHarm
  have hw : harmonicFreq c2 0 0 2 0 = Complex.I * (2 * (hyperbolicExp0 c2 : ℂ)) := by
    simp [harmonicFreq_def]; ring
  have hw2 : (harmonicFreq c2 0 0 2 0) ^ 2 = ((-4 * (hyperbolicExp0 c2) ^ 2 : ℝ) : ℂ) := by
    rw [hw, mul_pow, Complex.I_sq]; push_cast; ring
  have hlam0 : 0 < hyperbolicExp0 c2 := hyperbolicExp0_pos hc2
  refine ⟨?_, ?_, ?_⟩
  · intro h; rw [hw2] at h
    have hreal : -4 * (hyperbolicExp0 c2) ^ 2 = (inPlaneFreq0 c2) ^ 2 := by exact_mod_cast h
    nlinarith [inPlaneFreq0_pos hc2]
  · intro h; rw [hw2] at h
    have hreal : -4 * (hyperbolicExp0 c2) ^ 2 = (outOfPlaneFreq0 c2) ^ 2 := by exact_mod_cast h
    nlinarith [outOfPlaneFreq0_pos hc2]
  · intro h; rw [hw2] at h
    have hreal : -4 * (hyperbolicExp0 c2) ^ 2 = -(hyperbolicExp0 c2) ^ 2 := by exact_mod_cast h
    nlinarith

private lemma nonres_1010 {c2 : ℝ} (hc2 : 1 < c2) : NonresonantHarm c2 1 0 1 0 :=
  harmonic_imag_nonresonant (a := inPlaneFreq0 c2) (b := hyperbolicExp0 c2)
    (by simp [harmonicFreq_def]) (inPlaneFreq0_pos hc2).ne' (hyperbolicExp0_pos hc2).ne'

private lemma nonres_10m10 {c2 : ℝ} (hc2 : 1 < c2) : NonresonantHarm c2 1 0 (-1) 0 :=
  harmonic_imag_nonresonant (a := inPlaneFreq0 c2) (b := -hyperbolicExp0 c2)
    (by simp [harmonicFreq_def]) (inPlaneFreq0_pos hc2).ne'
    (neg_ne_zero.mpr (hyperbolicExp0_pos hc2).ne')

private lemma nonres_0110 {c2 : ℝ} (hc2 : 1 < c2) : NonresonantHarm c2 0 1 1 0 :=
  harmonic_imag_nonresonant (a := outOfPlaneFreq0 c2) (b := hyperbolicExp0 c2)
    (by simp [harmonicFreq_def]) (outOfPlaneFreq0_pos hc2).ne' (hyperbolicExp0_pos hc2).ne'

private lemma nonres_01m10 {c2 : ℝ} (hc2 : 1 < c2) : NonresonantHarm c2 0 1 (-1) 0 :=
  harmonic_imag_nonresonant (a := outOfPlaneFreq0 c2) (b := -hyperbolicExp0 c2)
    (by simp [harmonicFreq_def]) (outOfPlaneFreq0_pos hc2).ne'
    (neg_ne_zero.mpr (hyperbolicExp0_pos hc2).ne')

private lemma nonres_1001 {c2 : ℝ} (hc2 : 1 < c2) : NonresonantHarm c2 1 0 0 1 :=
  harmonic_real_nonresonant (x := inPlaneFreq0 c2 + 1) hc2 (by simp [harmonicFreq_def])
    (by nlinarith [one_lt_inPlaneFreq0 hc2])
    (by nlinarith [one_lt_outOfPlaneFreq0 hc2, outOfPlaneFreq0_lt_inPlaneFreq0 hc2])

private lemma nonres_100m1 {c2 : ℝ} (hc2 : 1 < c2) : NonresonantHarm c2 1 0 0 (-1) :=
  harmonic_real_nonresonant (x := inPlaneFreq0 c2 - 1) hc2
    (by simp [harmonicFreq_def, sub_eq_add_neg])
    (by nlinarith [one_lt_inPlaneFreq0 hc2])
    (by nlinarith [one_lt_outOfPlaneFreq0 hc2, outOfPlaneFreq0_lt_inPlaneFreq0 hc2,
      inPlaneFreq0_sub_outOfPlaneFreq0_lt hc2])

private lemma nonres_0101 {c2 : ℝ} (hc2 : 1 < c2) : NonresonantHarm c2 0 1 0 1 :=
  harmonic_real_nonresonant (x := outOfPlaneFreq0 c2 + 1) hc2 (by simp [harmonicFreq_def])
    (by nlinarith [one_lt_outOfPlaneFreq0 hc2, inPlaneFreq0_sub_outOfPlaneFreq0_lt hc2,
      inPlaneFreq0_pos hc2])
    (by nlinarith [one_lt_outOfPlaneFreq0 hc2])

private lemma nonres_010m1 {c2 : ℝ} (hc2 : 1 < c2) : NonresonantHarm c2 0 1 0 (-1) :=
  harmonic_real_nonresonant (x := outOfPlaneFreq0 c2 - 1) hc2
    (by simp [harmonicFreq_def, sub_eq_add_neg])
    (by nlinarith [one_lt_outOfPlaneFreq0 hc2, outOfPlaneFreq0_lt_inPlaneFreq0 hc2])
    (by nlinarith [one_lt_outOfPlaneFreq0 hc2])

private lemma nonres_0011 {c2 : ℝ} (hc2 : 1 < c2) : NonresonantHarm c2 0 0 1 1 :=
  harmonic_imag_nonresonant (a := 1) (b := hyperbolicExp0 c2)
    (by simp [harmonicFreq_def]; ring) one_ne_zero (hyperbolicExp0_pos hc2).ne'

private lemma nonres_001m1 {c2 : ℝ} (hc2 : 1 < c2) : NonresonantHarm c2 0 0 1 (-1) :=
  harmonic_imag_nonresonant (a := -1) (b := hyperbolicExp0 c2)
    (by simp [harmonicFreq_def]; ring) (by norm_num) (hyperbolicExp0_pos hc2).ne'

/-- Unconditional order-2 non-resonance theorem: for every `1 < c_2`, every active order-2
harmonic `(s, t, u, r)` satisfies
`\tilde{\omega}_{stur}^2 \notin \{\omega_0^2, \nu_0^2, -\lambda_0^2\}`. -/
theorem activeOrder2Harmonics_nonresonant {c2 : ℝ} (hc2 : 1 < c2)
    {harm : HarmonicIndex} (hharm : harm ∈ activeOrder2Harmonics) :
    let w := harmonicFreq c2 harm.1 harm.2.1 harm.2.2.1 harm.2.2.2
    w ^ 2 ≠ (inPlaneFreq0 c2 : ℂ) ^ 2 ∧
      w ^ 2 ≠ (outOfPlaneFreq0 c2 : ℂ) ^ 2 ∧
      w ^ 2 ≠ -(hyperbolicExp0 c2 : ℂ) ^ 2 := by
  change NonresonantHarm c2 harm.1 harm.2.1 harm.2.2.1 harm.2.2.2
  rcases harm with ⟨s, t, u, r⟩
  have hcases := mem_activeOrder2_cases hharm
  dsimp only at hcases ⊢
  rcases hcases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨hs, rfl, rfl, rfl⟩ | ⟨rfl, ht, rfl, rfl⟩ |
    ⟨rfl, rfl, hu, rfl⟩ | ⟨hs, ht, rfl, rfl⟩ | ⟨hs, rfl, hu, rfl⟩ |
    ⟨rfl, ht, hu, rfl⟩ | ⟨hs, rfl, rfl, hr⟩ | ⟨rfl, ht, rfl, hr⟩ | ⟨rfl, rfl, hu, hr⟩
  · exact nonres_0000 hc2
  · rcases hs with rfl | rfl
    · exact nonres_2000 hc2
    · exact harmonic_neg_nonresonant (-2) 0 0 0 (nonres_2000 hc2)
  · rcases ht with rfl | rfl
    · exact nonres_0200 hc2
    · exact harmonic_neg_nonresonant 0 (-2) 0 0 (nonres_0200 hc2)
  · rcases hu with rfl | rfl
    · exact nonres_0020 hc2
    · exact harmonic_neg_nonresonant 0 0 (-2) 0 (nonres_0020 hc2)
  · rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · exact nonres_1100 hc2
    · exact nonres_1m100 hc2
    · exact harmonic_neg_nonresonant (-1) 1 0 0 (nonres_1m100 hc2)
    · exact harmonic_neg_nonresonant (-1) (-1) 0 0 (nonres_1100 hc2)
  · rcases hs with rfl | rfl <;> rcases hu with rfl | rfl
    · exact nonres_1010 hc2
    · exact nonres_10m10 hc2
    · exact harmonic_neg_nonresonant (-1) 0 1 0 (nonres_10m10 hc2)
    · exact harmonic_neg_nonresonant (-1) 0 (-1) 0 (nonres_1010 hc2)
  · rcases ht with rfl | rfl <;> rcases hu with rfl | rfl
    · exact nonres_0110 hc2
    · exact nonres_01m10 hc2
    · exact harmonic_neg_nonresonant 0 (-1) 1 0 (nonres_01m10 hc2)
    · exact harmonic_neg_nonresonant 0 (-1) (-1) 0 (nonres_0110 hc2)
  · rcases hs with rfl | rfl <;> rcases hr with rfl | rfl
    · exact nonres_1001 hc2
    · exact nonres_100m1 hc2
    · exact harmonic_neg_nonresonant (-1) 0 0 1 (nonres_100m1 hc2)
    · exact harmonic_neg_nonresonant (-1) 0 0 (-1) (nonres_1001 hc2)
  · rcases ht with rfl | rfl <;> rcases hr with rfl | rfl
    · exact nonres_0101 hc2
    · exact nonres_010m1 hc2
    · exact harmonic_neg_nonresonant 0 (-1) 0 1 (nonres_010m1 hc2)
    · exact harmonic_neg_nonresonant 0 (-1) 0 (-1) (nonres_0101 hc2)
  · rcases hu with rfl | rfl <;> rcases hr with rfl | rfl
    · exact nonres_0011 hc2
    · exact nonres_001m1 hc2
    · exact harmonic_neg_nonresonant 0 0 (-1) 1 (nonres_001m1 hc2)
    · exact harmonic_neg_nonresonant 0 0 (-1) (-1) (nonres_0011 hc2)

/-- Every active order-2 harmonic yields an invertible in-plane matrix and nonzero out-of-plane
divisor `c_2 - \tilde{\omega}_{stur}^2 \neq 0` for all `1 < c_2`. -/
theorem activeOrder2Harmonics_invertible {c2 : ℝ} (hc2 : 1 < c2)
    {harm : HarmonicIndex} (hharm : harm ∈ activeOrder2Harmonics) :
    let w := harmonicFreq c2 harm.1 harm.2.1 harm.2.2.1 harm.2.2.2
    IsUnit (homologicalInPlaneMat c2 w).det ∧ (c2 : ℂ) - w ^ 2 ≠ 0 := by
  obtain ⟨hw1, hw2, hw3⟩ := activeOrder2Harmonics_nonresonant hc2 hharm
  refine ⟨isUnit_det_homologicalInPlaneMat hc2 hw1 hw3, fun h ↦ hw2 ?_⟩
  have hnu : (outOfPlaneFreq0 c2 : ℂ) ^ 2 = (c2 : ℂ) := by
    rw [outOfPlaneFreq0_def, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
  rw [hnu]
  exact (sub_eq_zero.mp h).symm

/-! ### Resonant Case 1: `(s, t, u, r) = (1, 0, 0, 0)` -/

/-- At `(s, t, u, r) = (1, 0, 0, 0)` (`w = \omega_0`), `homologicalInPlaneMat` is singular. -/
theorem det_homologicalInPlaneMat_inPlaneFreq0 {c2 : ℝ} (hc2 : 1 < c2) :
    (homologicalInPlaneMat c2 (inPlaneFreq0 c2)).det = 0 := by
  rw [det_homologicalInPlaneMat hc2, sub_self, zero_mul]

/-- `(1, \kappa_1)` spans the kernel of `homologicalInPlaneMat c2 \omega_0` for `1 < c_2`. -/
theorem homologicalInPlaneMat_inPlaneFreq0_mulVec_eig {c2 : ℝ} (hc2 : 1 < c2) :
    homologicalInPlaneMat c2 (inPlaneFreq0 c2) *ᵥ ![1, (kappa1 c2 : ℂ)] = 0 := by
  have h1 : (-(inPlaneFreq0 c2 : ℂ) ^ 2 - 2 * (inPlaneFreq0 c2 : ℂ) * (kappa1 c2 : ℂ) -
      (1 + 2 * (c2 : ℂ))) = 0 := by exact_mod_cast kappa1_rel1 hc2
  have h2 : (-(inPlaneFreq0 c2 : ℂ) ^ 2 * (kappa1 c2 : ℂ) - 2 * (inPlaneFreq0 c2 : ℂ) +
      ((c2 : ℂ) - 1) * (kappa1 c2 : ℂ)) = 0 := by exact_mod_cast kappa1_rel2 hc2
  rw [mulVec_fin2]
  ext i
  fin_cases i
  · simp only [homologicalInPlaneMat_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta, Pi.zero_apply]
    linear_combination h1
  · simp only [homologicalInPlaneMat_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.mk_one, Pi.zero_apply]
    linear_combination h2

/-- Reduced `2 \times 2` coefficient matrix (`main.tex:680–683`) for
`(y_{ijkm}^{1000}, \omega_{i-1jkm})` after setting `x_{ijkm}^{1000} = 0` in Resonant Case 1. -/
noncomputable def case1ReducedMat (c2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-2 * inPlaneFreq0 c2, -2 * (kappa1 c2 + inPlaneFreq0 c2);
     -(inPlaneFreq0 c2) ^ 2 + c2 - 1, -2 * (1 + kappa1 c2 * inPlaneFreq0 c2)]

theorem case1ReducedMat_def (c2 : ℝ) :
    case1ReducedMat c2 =
      !![-2 * inPlaneFreq0 c2, -2 * (kappa1 c2 + inPlaneFreq0 c2);
         -(inPlaneFreq0 c2) ^ 2 + c2 - 1, -2 * (1 + kappa1 c2 * inPlaneFreq0 c2)] := by rfl

/-- Exact determinant of `case1ReducedMat c2`: `\det M_1 = -2 \omega_0 \sqrt{9 c_2^2 - 8 c_2}`. -/
theorem det_case1ReducedMat {c2 : ℝ} (hc2 : 1 < c2) :
    (case1ReducedMat c2).det = -2 * inPlaneFreq0 c2 * Real.sqrt (freqDiscrim c2) := by
  have hω : inPlaneFreq0 c2 ≠ 0 := (inPlaneFreq0_pos hc2).ne'
  have hk : 2 * inPlaneFreq0 c2 * kappa1 c2 = -((inPlaneFreq0 c2) ^ 2 + 2 * c2 + 1) := by
    rw [kappa1_def]; field_simp [hω]
  have hchar : ((inPlaneFreq0 c2) ^ 2 + 2 * c2 + 1) * ((inPlaneFreq0 c2) ^ 2 - c2 + 1) -
      4 * (inPlaneFreq0 c2) ^ 2 = 0 := by
    have h := inPlaneCharPoly_factor hc2 (inPlaneFreq0 c2 : ℂ)
    rw [sub_self, zero_mul] at h
    exact_mod_cast h
  have hpow4 : (inPlaneFreq0 c2) ^ 4 =
      4 * (inPlaneFreq0 c2) ^ 2 - (c2 + 2) * (inPlaneFreq0 c2) ^ 2 + 2 * c2 ^ 2 - c2 - 1 := by
    linear_combination hchar
  have hsq : 2 * (inPlaneFreq0 c2) ^ 2 + c2 - 2 = Real.sqrt (freqDiscrim c2) := by
    have h := inPlaneFreq0_sq hc2; linarith
  have hdet_mul : inPlaneFreq0 c2 * (case1ReducedMat c2).det =
      inPlaneFreq0 c2 * (-2 * inPlaneFreq0 c2 * Real.sqrt (freqDiscrim c2)) := by
    rw [case1ReducedMat_def, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h1 : inPlaneFreq0 c2 *
        ((-2 * inPlaneFreq0 c2) * (-2 * (1 + kappa1 c2 * inPlaneFreq0 c2)) -
          -2 * (kappa1 c2 + inPlaneFreq0 c2) * (-(inPlaneFreq0 c2) ^ 2 + c2 - 1)) =
        4 * (inPlaneFreq0 c2) ^ 2 +
          (2 * (inPlaneFreq0 c2) ^ 2 - (inPlaneFreq0 c2) ^ 2 + c2 - 1) *
            (2 * inPlaneFreq0 c2 * kappa1 c2) +
          2 * (inPlaneFreq0 c2) ^ 2 * (-(inPlaneFreq0 c2) ^ 2 + c2 - 1) := by ring
    rw [h1, hk, ← hsq]
    have h2 : 4 * (inPlaneFreq0 c2) ^ 2 +
        (2 * (inPlaneFreq0 c2) ^ 2 - (inPlaneFreq0 c2) ^ 2 + c2 - 1) *
          -((inPlaneFreq0 c2) ^ 2 + 2 * c2 + 1) +
        2 * (inPlaneFreq0 c2) ^ 2 * (-(inPlaneFreq0 c2) ^ 2 + c2 - 1) =
        -3 * (inPlaneFreq0 c2) ^ 4 - c2 * (inPlaneFreq0 c2) ^ 2 + 2 * (inPlaneFreq0 c2) ^ 2 -
          2 * c2 ^ 2 + c2 + 1 := by ring
    rw [h2]
    ring_nf
    simp only [hpow4]
    ring
  exact mul_left_cancel₀ hω hdet_mul

/-- Strict negativity of `(case1ReducedMat c2).det` for all `1 < c_2`. -/
theorem det_case1ReducedMat_neg {c2 : ℝ} (hc2 : 1 < c2) :
    (case1ReducedMat c2).det < 0 := by
  rw [det_case1ReducedMat hc2]
  have h1 : 0 < 2 * inPlaneFreq0 c2 * Real.sqrt (freqDiscrim c2) :=
    mul_pos (mul_pos two_pos (inPlaneFreq0_pos hc2)) (sqrt_freqDiscrim_pos hc2)
  linarith

/-- Non-vanishing of `(case1ReducedMat c2).det` for all `1 < c_2`. -/
theorem det_case1ReducedMat_ne_zero {c2 : ℝ} (hc2 : 1 < c2) :
    (case1ReducedMat c2).det ≠ 0 :=
  (det_case1ReducedMat_neg hc2).ne

/-- Closed-form Case-1 solution for `y_{ijkm}^{1000}` with `x_{ijkm}^{1000} = 0`. -/
noncomputable def case1SolY (c2 : ℝ) (p q Ω : ℂ) : ℂ :=
  let rhs0 := p + Ω
  let rhs1 := q + (kappa1 c2 : ℂ) * Ω
  ((-2 * (1 + (kappa1 c2 : ℂ) * (inPlaneFreq0 c2 : ℂ))) * rhs0 +
    2 * ((kappa1 c2 : ℂ) + (inPlaneFreq0 c2 : ℂ)) * rhs1) / ((case1ReducedMat c2).det : ℂ)

theorem case1SolY_def (c2 : ℝ) (p q Ω : ℂ) :
    case1SolY c2 p q Ω =
      ((-2 * (1 + (kappa1 c2 : ℂ) * (inPlaneFreq0 c2 : ℂ))) * (p + Ω) +
        2 * ((kappa1 c2 : ℂ) + (inPlaneFreq0 c2 : ℂ)) * (q + (kappa1 c2 : ℂ) * Ω)) /
        ((case1ReducedMat c2).det : ℂ) := by rfl

/-- Closed-form Case-1 solution for `\omega_{i-1jkm}` with `x_{ijkm}^{1000} = 0`. -/
noncomputable def case1SolOmega (c2 : ℝ) (p q Ω : ℂ) : ℂ :=
  let rhs0 := p + Ω
  let rhs1 := q + (kappa1 c2 : ℂ) * Ω
  (-(-(inPlaneFreq0 c2 : ℂ) ^ 2 + (c2 : ℂ) - 1) * rhs0 +
    (-2 * (inPlaneFreq0 c2 : ℂ)) * rhs1) / ((case1ReducedMat c2).det : ℂ)

theorem case1SolOmega_def (c2 : ℝ) (p q Ω : ℂ) :
    case1SolOmega c2 p q Ω =
      (-(-(inPlaneFreq0 c2 : ℂ) ^ 2 + (c2 : ℂ) - 1) * (p + Ω) +
        (-2 * (inPlaneFreq0 c2 : ℂ)) * (q + (kappa1 c2 : ℂ) * Ω)) /
        ((case1ReducedMat c2).det : ℂ) := by rfl

/-- Closed-form Case-1 solution for `d_{i-1jkm}` when `x_{ijkm}^{1000} = z_{ijkm}^{1000} = 0`
and `\eta \neq 0` (`\label{x2z_d_ijkm}`, `main.tex:674, 699`). -/
noncomputable def case1SolD (c2 η : ℝ) (p q τ Ω : ℂ) : ℂ :=
  -2 * (inPlaneFreq0 c2 : ℂ) * case1SolOmega c2 p q Ω - Ω - τ / (η : ℂ)

theorem case1SolD_def (c2 η : ℝ) (p q τ Ω : ℂ) :
    case1SolD c2 η p q τ Ω =
      -2 * (inPlaneFreq0 c2 : ℂ) * case1SolOmega c2 p q Ω - Ω - τ / (η : ℂ) := by rfl

private lemma det_case1ReducedMat_cast_eq (c2 : ℝ) :
    ((case1ReducedMat c2).det : ℂ) =
      (-2 * (inPlaneFreq0 c2 : ℂ)) * (-2 * (1 + (kappa1 c2 : ℂ) * (inPlaneFreq0 c2 : ℂ))) -
        (-2 * ((kappa1 c2 : ℂ) + (inPlaneFreq0 c2 : ℂ))) *
          (-(inPlaneFreq0 c2 : ℂ) ^ 2 + (c2 : ℂ) - 1) := by
  rw [case1ReducedMat_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast
  ring

/-- Existence and verification of the unique Case-1 solution
`(y_{ijkm}^{1000}, \omega_{i-1jkm}, d_{i-1jkm})` with `x_{ijkm}^{1000} = z_{ijkm}^{1000} = 0`. -/
theorem case1Sol_spec {c2 η : ℝ} (hc2 : 1 < c2) (hη : η ≠ 0) (p q τ Ω : ℂ) :
    let y := case1SolY c2 p q Ω
    let ωCorr := case1SolOmega c2 p q Ω
    let dCorr := case1SolD c2 η p q τ Ω
    homologicalInPlaneMat c2 (inPlaneFreq0 c2) *ᵥ ![0, y] +
        ![-2 * ((kappa1 c2 : ℂ) + (inPlaneFreq0 c2 : ℂ)) * ωCorr,
          -2 * (1 + (kappa1 c2 : ℂ) * (inPlaneFreq0 c2 : ℂ)) * ωCorr] =
      ![p, q] + ![Ω, (kappa1 c2 : ℂ) * Ω] ∧
    ((c2 : ℂ) - (inPlaneFreq0 c2 : ℂ) ^ 2) * 0 -
        2 * (η : ℂ) * (inPlaneFreq0 c2 : ℂ) * ωCorr =
      τ + (η : ℂ) * (d0000S1 c2 : ℂ) * 0 + (η : ℂ) * dCorr + (η : ℂ) * Ω := by
  have hdet : ((case1ReducedMat c2).det : ℂ) ≠ 0 := by
    exact_mod_cast det_case1ReducedMat_ne_zero hc2
  have hdet_f := det_case1ReducedMat_cast_eq c2
  have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη
  refine ⟨?_, ?_⟩
  · rw [mulVec_fin2]
    ext i
    fin_cases i
    · simp only [homologicalInPlaneMat_def, case1SolY_def, case1SolOmega_def, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta,
        Pi.add_apply]
      field_simp [hdet]
      linear_combination -(p + Ω) * hdet_f
    · simp only [homologicalInPlaneMat_def, case1SolY_def, case1SolOmega_def, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.mk_one, Pi.add_apply]
      field_simp [hdet]
      linear_combination -(q + (kappa1 c2 : ℂ) * Ω) * hdet_f
  · simp only [case1SolD_def]
    field_simp [hηc]
    ring

/-- Uniqueness of `(y_{ijkm}^{1000}, \omega_{i-1jkm}, d_{i-1jkm})` in Case 1 when
`x_{ijkm}^{1000} = z_{ijkm}^{1000} = 0` and `\eta \neq 0`. -/
theorem case1Sol_unique {c2 η : ℝ} (hc2 : 1 < c2) (hη : η ≠ 0)
    {p q τ Ω y ωCorr dCorr : ℂ}
    (hxy : homologicalInPlaneMat c2 (inPlaneFreq0 c2) *ᵥ ![0, y] +
        ![-2 * ((kappa1 c2 : ℂ) + (inPlaneFreq0 c2 : ℂ)) * ωCorr,
          -2 * (1 + (kappa1 c2 : ℂ) * (inPlaneFreq0 c2 : ℂ)) * ωCorr] =
      ![p, q] + ![Ω, (kappa1 c2 : ℂ) * Ω])
    (hz : ((c2 : ℂ) - (inPlaneFreq0 c2 : ℂ) ^ 2) * 0 -
        2 * (η : ℂ) * (inPlaneFreq0 c2 : ℂ) * ωCorr =
      τ + (η : ℂ) * (d0000S1 c2 : ℂ) * 0 + (η : ℂ) * dCorr + (η : ℂ) * Ω) :
    y = case1SolY c2 p q Ω ∧
      ωCorr = case1SolOmega c2 p q Ω ∧
      dCorr = case1SolD c2 η p q τ Ω := by
  have hdet : ((case1ReducedMat c2).det : ℂ) ≠ 0 := by
    exact_mod_cast det_case1ReducedMat_ne_zero hc2
  have hdet_f := det_case1ReducedMat_cast_eq c2
  have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη
  rw [mulVec_fin2] at hxy
  have h0 : (-2 * (inPlaneFreq0 c2 : ℂ)) * y +
      (-2 * ((kappa1 c2 : ℂ) + (inPlaneFreq0 c2 : ℂ))) * ωCorr = p + Ω := by
    have := congr_fun hxy 0
    simp only [homologicalInPlaneMat_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.add_apply] at this
    linear_combination this
  have h1 : (-(inPlaneFreq0 c2 : ℂ) ^ 2 + (c2 : ℂ) - 1) * y +
      (-2 * (1 + (kappa1 c2 : ℂ) * (inPlaneFreq0 c2 : ℂ))) * ωCorr = q + (kappa1 c2 : ℂ) * Ω := by
    have := congr_fun hxy 1
    simp only [homologicalInPlaneMat_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.add_apply] at this
    linear_combination this
  have hy : y = case1SolY c2 p q Ω := by
    rw [case1SolY_def, eq_div_iff hdet]
    linear_combination (-2 * (1 + (kappa1 c2 : ℂ) * (inPlaneFreq0 c2 : ℂ))) * h0 +
      (2 * ((kappa1 c2 : ℂ) + (inPlaneFreq0 c2 : ℂ))) * h1 + y * hdet_f
  have hω : ωCorr = case1SolOmega c2 p q Ω := by
    rw [case1SolOmega_def, eq_div_iff hdet]
    linear_combination -(-(inPlaneFreq0 c2 : ℂ) ^ 2 + (c2 : ℂ) - 1) * h0 +
      (-2 * (inPlaneFreq0 c2 : ℂ)) * h1 + ωCorr * hdet_f
  refine ⟨hy, hω, ?_⟩
  rw [case1SolD_def, ← hω]
  have hd_mul : (η : ℂ) * dCorr =
      (η : ℂ) * (-2 * (inPlaneFreq0 c2 : ℂ) * ωCorr - Ω - τ / (η : ℂ)) := by
    field_simp [hηc]
    linear_combination -hz
  exact mul_left_cancel₀ hηc hd_mul

/-! ### Resonant Case 2: `(s, t, u, r) = (0, 1, 0, 0)` (`main.tex:700–722`) -/

/-- At `(s, t, u, r) = (0, 1, 0, 0)` (`w = \nu_0`), `homologicalInPlaneMat` is invertible for
all `1 < c_2`. -/
theorem det_homologicalInPlaneMat_outOfPlaneFreq0_ne_zero {c2 : ℝ} (hc2 : 1 < c2) :
    (homologicalInPlaneMat c2 (outOfPlaneFreq0 c2)).det ≠ 0 := by
  apply det_homologicalInPlaneMat_ne_zero hc2
  · intro h
    have hreal : (outOfPlaneFreq0 c2) ^ 2 = (inPlaneFreq0 c2) ^ 2 := by exact_mod_cast h
    nlinarith [outOfPlaneFreq0_pos hc2, outOfPlaneFreq0_lt_inPlaneFreq0 hc2]
  · intro h
    have hreal : (outOfPlaneFreq0 c2) ^ 2 = -(hyperbolicExp0 c2) ^ 2 := by
      have hcast : (((outOfPlaneFreq0 c2) ^ 2 : ℝ) : ℂ) =
          ((-(hyperbolicExp0 c2) ^ 2 : ℝ) : ℂ) := by push_cast; exact h
      exact_mod_cast hcast
    nlinarith [outOfPlaneFreq0_pos hc2, hyperbolicExp0_pos hc2]

/-- Closed-form Case-2 solution for `x_{ijkm}^{0100}`. -/
noncomputable def case2SolX (c2 : ℝ) (p q : ℂ) : ℂ :=
  homologicalNonSingularX c2 (outOfPlaneFreq0 c2) p q

theorem case2SolX_def (c2 : ℝ) (p q : ℂ) :
    case2SolX c2 p q = homologicalNonSingularX c2 (outOfPlaneFreq0 c2) p q := by rfl

/-- Closed-form Case-2 solution for `y_{ijkm}^{0100}`. -/
noncomputable def case2SolY (c2 : ℝ) (p q : ℂ) : ℂ :=
  homologicalNonSingularY c2 (outOfPlaneFreq0 c2) p q

theorem case2SolY_def (c2 : ℝ) (p q : ℂ) :
    case2SolY c2 p q = homologicalNonSingularY c2 (outOfPlaneFreq0 c2) p q := by rfl

/-- Closed-form Case-2 frequency correction `\nu_{ij-1km}` (`main.tex:722`) with
`z_{ijkm}^{0100} = 0`. -/
noncomputable def case2SolNu (c2 η : ℝ) (p q τ Λ : ℂ) : ℂ :=
  -(τ + (η : ℂ) * (d0000S1 c2 : ℂ) * case2SolX c2 p q + Λ) / (2 * (outOfPlaneFreq0 c2 : ℂ))

theorem case2SolNu_def (c2 η : ℝ) (p q τ Λ : ℂ) :
    case2SolNu c2 η p q τ Λ =
      -(τ + (η : ℂ) * (d0000S1 c2 : ℂ) * case2SolX c2 p q + Λ) /
        (2 * (outOfPlaneFreq0 c2 : ℂ)) := by rfl

/-- Existence and verification of the unique Case-2 solution `(x_{ijkm}^{0100}, y_{ijkm}^{0100},
\nu_{ij-1km})` with `z_{ijkm}^{0100} = 0` (`main.tex:702–722`). -/
theorem case2Sol_spec {c2 : ℝ} (hc2 : 1 < c2) (η : ℝ) (p q τ Λ : ℂ) :
    let x := case2SolX c2 p q
    let y := case2SolY c2 p q
    let νCorr := case2SolNu c2 η p q τ Λ
    homologicalInPlaneMat c2 (outOfPlaneFreq0 c2) *ᵥ ![x, y] = ![p, q] ∧
      ((c2 : ℂ) - (outOfPlaneFreq0 c2 : ℂ) ^ 2) * 0 -
          2 * (outOfPlaneFreq0 c2 : ℂ) * νCorr =
        τ + (η : ℂ) * (d0000S1 c2 : ℂ) * x + Λ := by
  have h2ν : 2 * (outOfPlaneFreq0 c2 : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (outOfPlaneFreq0_pos hc2).ne')
  refine ⟨homologicalInPlane_solve (det_homologicalInPlaneMat_outOfPlaneFreq0_ne_zero hc2) p q, ?_⟩
  simp only [case2SolNu_def, mul_zero, zero_sub, neg_div, mul_neg, neg_neg]
  exact mul_div_cancel₀ _ h2ν

/-- Uniqueness of `(x_{ijkm}^{0100}, y_{ijkm}^{0100}, \nu_{ij-1km})` in Case 2 when
`z_{ijkm}^{0100} = 0`. -/
theorem case2Sol_unique {c2 : ℝ} (hc2 : 1 < c2) (η : ℝ) {p q τ Λ x y νCorr : ℂ}
    (hxy : homologicalInPlaneMat c2 (outOfPlaneFreq0 c2) *ᵥ ![x, y] = ![p, q])
    (hz : ((c2 : ℂ) - (outOfPlaneFreq0 c2 : ℂ) ^ 2) * 0 -
        2 * (outOfPlaneFreq0 c2 : ℂ) * νCorr =
      τ + (η : ℂ) * (d0000S1 c2 : ℂ) * x + Λ) :
    x = case2SolX c2 p q ∧
      y = case2SolY c2 p q ∧
      νCorr = case2SolNu c2 η p q τ Λ := by
  have h2ν : 2 * (outOfPlaneFreq0 c2 : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (outOfPlaneFreq0_pos hc2).ne')
  obtain ⟨hx, hy⟩ :=
    homologicalInPlane_unique (det_homologicalInPlaneMat_outOfPlaneFreq0_ne_zero hc2) hxy
  refine ⟨hx, hy, ?_⟩
  rw [case2SolNu_def, case2SolX_def, ← hx, eq_div_iff h2ν]
  linear_combination -hz

/-! ### Resonant Case 3: `(s, t, u, r) = (0, 0, 1, 0)` (`main.tex:723–781`) -/

/-- At `(s, t, u, r) = (0, 0, 1, 0)` (`w = i \lambda_0`), `homologicalInPlaneMat` is singular. -/
theorem det_homologicalInPlaneMat_hyperbolicExp0 {c2 : ℝ} (hc2 : 1 < c2) :
    (homologicalInPlaneMat c2 (Complex.I * hyperbolicExp0 c2)).det = 0 := by
  rw [det_homologicalInPlaneMat hc2, mul_pow, Complex.I_sq, neg_one_mul, neg_add_cancel, mul_zero]

/-- `(1, i \kappa_2)` spans the kernel of `homologicalInPlaneMat c2 (i \lambda_0)` for `1 < c_2`. -/
theorem homologicalInPlaneMat_hyperbolicExp0_mulVec_eig {c2 : ℝ} (hc2 : 1 < c2) :
    homologicalInPlaneMat c2 (Complex.I * (hyperbolicExp0 c2 : ℂ)) *ᵥ
      ![1, Complex.I * (kappa2 c2 : ℂ)] = 0 := by
  have h1 : ((hyperbolicExp0 c2 : ℂ) ^ 2 + 2 * (hyperbolicExp0 c2 : ℂ) * (kappa2 c2 : ℂ) -
      (1 + 2 * (c2 : ℂ))) = 0 := by exact_mod_cast kappa2_rel1 hc2
  have h2 : ((hyperbolicExp0 c2 : ℂ) ^ 2 * (kappa2 c2 : ℂ) - 2 * (hyperbolicExp0 c2 : ℂ) +
      ((c2 : ℂ) - 1) * (kappa2 c2 : ℂ)) = 0 := by exact_mod_cast kappa2_rel2 hc2
  rw [mulVec_fin2]
  ext i
  fin_cases i
  · simp only [homologicalInPlaneMat_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta, Pi.zero_apply]
    ring_nf
    simp only [Complex.I_sq]
    linear_combination h1
  · simp only [homologicalInPlaneMat_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.mk_one, Pi.zero_apply,
      mul_pow, Complex.I_sq]
    linear_combination Complex.I * h2

/-- Reduced complex `2 \times 2` coefficient matrix (`main.tex:757–760`) for
`(y_{ijkm}^{0010}, \lambda_{ijk-1m})` after setting `x_{ijkm}^{0010} = 0` in Resonant Case 3. -/
noncomputable def case3ReducedMat (c2 : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-2 * Complex.I * (hyperbolicExp0 c2 : ℂ),
     2 * ((hyperbolicExp0 c2 : ℂ) + (kappa2 c2 : ℂ));
     (hyperbolicExp0 c2 : ℂ) ^ 2 + (c2 : ℂ) - 1,
     2 * (Complex.I * (kappa2 c2 : ℂ) * (hyperbolicExp0 c2 : ℂ) - Complex.I)]

theorem case3ReducedMat_def (c2 : ℝ) :
    case3ReducedMat c2 =
      !![-2 * Complex.I * (hyperbolicExp0 c2 : ℂ),
         2 * ((hyperbolicExp0 c2 : ℂ) + (kappa2 c2 : ℂ));
         (hyperbolicExp0 c2 : ℂ) ^ 2 + (c2 : ℂ) - 1,
         2 * (Complex.I * (kappa2 c2 : ℂ) * (hyperbolicExp0 c2 : ℂ) - Complex.I)] := by rfl

/-- Exact determinant of `case3ReducedMat c2`: `\det M_3 = -2 \lambda_0 \sqrt{9 c_2^2 - 8 c_2}`. -/
theorem det_case3ReducedMat {c2 : ℝ} (hc2 : 1 < c2) :
    (case3ReducedMat c2).det =
      -2 * (hyperbolicExp0 c2 : ℂ) * (Real.sqrt (freqDiscrim c2) : ℂ) := by
  have hlam : hyperbolicExp0 c2 ≠ 0 := (hyperbolicExp0_pos hc2).ne'
  have hk : 2 * hyperbolicExp0 c2 * kappa2 c2 = -((hyperbolicExp0 c2) ^ 2 - 2 * c2 - 1) := by
    rw [kappa2_def]; field_simp [hlam]
  have hchar : (-(hyperbolicExp0 c2) ^ 2 + 2 * c2 + 1) *
      (-(hyperbolicExp0 c2) ^ 2 - c2 + 1) + 4 * (hyperbolicExp0 c2) ^ 2 = 0 := by
    have h := inPlaneCharPoly_factor hc2 (Complex.I * hyperbolicExp0 c2)
    rw [mul_pow, Complex.I_sq, neg_one_mul, neg_add_cancel, mul_zero] at h
    have hcast : (((-(hyperbolicExp0 c2) ^ 2 + 2 * c2 + 1) *
        (-(hyperbolicExp0 c2) ^ 2 - c2 + 1) + 4 * (hyperbolicExp0 c2) ^ 2 : ℝ) : ℂ) = 0 := by
      push_cast; linear_combination h
    exact_mod_cast hcast
  have hsq : 2 * (hyperbolicExp0 c2) ^ 2 - c2 + 2 = Real.sqrt (freqDiscrim c2) := by
    have h := hyperbolicExp0_sq hc2; linarith
  have hreal_mul : hyperbolicExp0 c2 *
      (4 * kappa2 c2 * (hyperbolicExp0 c2) ^ 2 - 4 * hyperbolicExp0 c2 -
        2 * (hyperbolicExp0 c2 + kappa2 c2) * ((hyperbolicExp0 c2) ^ 2 + c2 - 1)) =
      hyperbolicExp0 c2 * (-2 * hyperbolicExp0 c2 * Real.sqrt (freqDiscrim c2)) := by
    have h1 : hyperbolicExp0 c2 *
        (4 * kappa2 c2 * (hyperbolicExp0 c2) ^ 2 - 4 * hyperbolicExp0 c2 -
          2 * (hyperbolicExp0 c2 + kappa2 c2) * ((hyperbolicExp0 c2) ^ 2 + c2 - 1)) =
        -4 * (hyperbolicExp0 c2) ^ 2 +
          (2 * (hyperbolicExp0 c2) ^ 2 - (hyperbolicExp0 c2) ^ 2 - c2 + 1) *
            (2 * hyperbolicExp0 c2 * kappa2 c2) -
          2 * (hyperbolicExp0 c2) ^ 2 * ((hyperbolicExp0 c2) ^ 2 + c2 - 1) := by ring
    rw [h1, hk, ← hsq]
    linear_combination hchar
  have hreal : 4 * kappa2 c2 * (hyperbolicExp0 c2) ^ 2 - 4 * hyperbolicExp0 c2 -
      2 * (hyperbolicExp0 c2 + kappa2 c2) * ((hyperbolicExp0 c2) ^ 2 + c2 - 1) =
      -2 * hyperbolicExp0 c2 * Real.sqrt (freqDiscrim c2) :=
    mul_left_cancel₀ hlam hreal_mul
  rw [case3ReducedMat_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hcast : ((4 * kappa2 c2 * (hyperbolicExp0 c2) ^ 2 - 4 * hyperbolicExp0 c2 -
      2 * (hyperbolicExp0 c2 + kappa2 c2) * ((hyperbolicExp0 c2) ^ 2 + c2 - 1) : ℝ) : ℂ) =
      ((-2 * hyperbolicExp0 c2 * Real.sqrt (freqDiscrim c2) : ℝ) : ℂ) := congrArg _ hreal
  push_cast at hcast
  linear_combination hcast +
    (-4 * (hyperbolicExp0 c2 : ℂ) * ((kappa2 c2 : ℂ) * (hyperbolicExp0 c2 : ℂ) - 1)) *
      Complex.I_sq

/-- Non-vanishing of `(case3ReducedMat c2).det` for all `1 < c_2`. -/
theorem det_case3ReducedMat_ne_zero {c2 : ℝ} (hc2 : 1 < c2) :
    (case3ReducedMat c2).det ≠ 0 := by
  rw [det_case3ReducedMat hc2]
  exact mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr (hyperbolicExp0_pos hc2).ne'))
    (Complex.ofReal_ne_zero.mpr (sqrt_freqDiscrim_pos hc2).ne')

/-- Closed-form Case-3 solution for `y_{ijkm}^{0010}` with `x_{ijkm}^{0010} = 0` and corrected
`-\Gamma_{ijk-1m}` right-hand side. -/
noncomputable def case3SolY (c2 : ℝ) (p q Γ : ℂ) : ℂ :=
  let rhs0 := p - Γ
  let rhs1 := q - Complex.I * (kappa2 c2 : ℂ) * Γ
  ((2 * (Complex.I * (kappa2 c2 : ℂ) * (hyperbolicExp0 c2 : ℂ) - Complex.I)) * rhs0 -
    2 * ((hyperbolicExp0 c2 : ℂ) + (kappa2 c2 : ℂ)) * rhs1) / (case3ReducedMat c2).det

theorem case3SolY_def (c2 : ℝ) (p q Γ : ℂ) :
    case3SolY c2 p q Γ =
      ((2 * (Complex.I * (kappa2 c2 : ℂ) * (hyperbolicExp0 c2 : ℂ) - Complex.I)) * (p - Γ) -
        2 * ((hyperbolicExp0 c2 : ℂ) + (kappa2 c2 : ℂ)) *
          (q - Complex.I * (kappa2 c2 : ℂ) * Γ)) / (case3ReducedMat c2).det := by rfl

/-- Closed-form Case-3 solution for `\lambda_{ijk-1m}` with `x_{ijkm}^{0010} = 0` and corrected
`-\Gamma_{ijk-1m}` right-hand side. -/
noncomputable def case3SolLambda (c2 : ℝ) (p q Γ : ℂ) : ℂ :=
  let rhs0 := p - Γ
  let rhs1 := q - Complex.I * (kappa2 c2 : ℂ) * Γ
  (-((hyperbolicExp0 c2 : ℂ) ^ 2 + (c2 : ℂ) - 1) * rhs0 +
    (-2 * Complex.I * (hyperbolicExp0 c2 : ℂ)) * rhs1) / (case3ReducedMat c2).det

theorem case3SolLambda_def (c2 : ℝ) (p q Γ : ℂ) :
    case3SolLambda c2 p q Γ =
      (-((hyperbolicExp0 c2 : ℂ) ^ 2 + (c2 : ℂ) - 1) * (p - Γ) +
        (-2 * Complex.I * (hyperbolicExp0 c2 : ℂ)) *
          (q - Complex.I * (kappa2 c2 : ℂ) * Γ)) / (case3ReducedMat c2).det := by rfl

/-- Closed-form Case-3 solution for `z_{ijkm}^{0010}` with `x_{ijkm}^{0010} = 0` and corrected
`-\Gamma_{ijk-1m}` right-hand side (`main.tex:778`). -/
noncomputable def case3SolZ (c2 η : ℝ) (p q τ dCorr Γ : ℂ) : ℂ :=
  (-2 * (η : ℂ) * (kappa3S1 c2 : ℂ) * (hyperbolicExp0 c2 : ℂ) * case3SolLambda c2 p q Γ +
    τ + (η : ℂ) * dCorr - (η : ℂ) * (kappa3S1 c2 : ℂ) * Γ) /
    ((c2 : ℂ) + (hyperbolicExp0 c2 : ℂ) ^ 2)

theorem case3SolZ_def (c2 η : ℝ) (p q τ dCorr Γ : ℂ) :
    case3SolZ c2 η p q τ dCorr Γ =
      (-2 * (η : ℂ) * (kappa3S1 c2 : ℂ) * (hyperbolicExp0 c2 : ℂ) * case3SolLambda c2 p q Γ +
        τ + (η : ℂ) * dCorr - (η : ℂ) * (kappa3S1 c2 : ℂ) * Γ) /
        ((c2 : ℂ) + (hyperbolicExp0 c2 : ℂ) ^ 2) := by rfl

private lemma det_case3ReducedMat_eq (c2 : ℝ) :
    (case3ReducedMat c2).det =
      (-2 * Complex.I * (hyperbolicExp0 c2 : ℂ)) *
        (2 * (Complex.I * (kappa2 c2 : ℂ) * (hyperbolicExp0 c2 : ℂ) - Complex.I)) -
        (2 * ((hyperbolicExp0 c2 : ℂ) + (kappa2 c2 : ℂ))) *
          ((hyperbolicExp0 c2 : ℂ) ^ 2 + (c2 : ℂ) - 1) := by
  rw [case3ReducedMat_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- Existence and verification of the unique Case-3 solution
`(y_{ijkm}^{0010}, \lambda_{ijk-1m}, z_{ijkm}^{0010})` with `x_{ijkm}^{0010} = 0`
(`main.tex:726–780`, with corrected `-\Gamma_{ijk-1m}`). -/
theorem case3Sol_spec {c2 : ℝ} (hc2 : 1 < c2) (η : ℝ) (p q τ dCorr Γ : ℂ) :
    let y := case3SolY c2 p q Γ
    let lamCorr := case3SolLambda c2 p q Γ
    let z := case3SolZ c2 η p q τ dCorr Γ
    homologicalInPlaneMat c2 (Complex.I * (hyperbolicExp0 c2 : ℂ)) *ᵥ ![0, y] +
        ![2 * ((hyperbolicExp0 c2 : ℂ) + (kappa2 c2 : ℂ)) * lamCorr,
          2 * (Complex.I * (kappa2 c2 : ℂ) * (hyperbolicExp0 c2 : ℂ) - Complex.I) * lamCorr] =
      ![p, q] - ![Γ, Complex.I * (kappa2 c2 : ℂ) * Γ] ∧
    ((c2 : ℂ) + (hyperbolicExp0 c2 : ℂ) ^ 2) * z +
        2 * (η : ℂ) * (kappa3S1 c2 : ℂ) * (hyperbolicExp0 c2 : ℂ) * lamCorr =
      τ + (η : ℂ) * (d0000S1 c2 : ℂ) * 0 + (η : ℂ) * dCorr -
        (η : ℂ) * (kappa3S1 c2 : ℂ) * Γ := by
  have hdet : (case3ReducedMat c2).det ≠ 0 := det_case3ReducedMat_ne_zero hc2
  have hdet_f := det_case3ReducedMat_eq c2
  have hc2lam : (c2 : ℂ) + (hyperbolicExp0 c2 : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (c2_add_hyperbolicExp0_sq_pos hc2).ne'
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  refine ⟨?_, ?_⟩
  · rw [mulVec_fin2]
    ext i
    fin_cases i
    · simp only [homologicalInPlaneMat_def, case3SolY_def, case3SolLambda_def, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta,
        Pi.add_apply, Pi.sub_apply]
      field_simp [hdet]
      rw [hdet_f]
      ring_nf
    · simp only [homologicalInPlaneMat_def, case3SolY_def, case3SolLambda_def, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.mk_one,
        Pi.add_apply, Pi.sub_apply]
      field_simp [hdet]
      rw [hdet_f]
      ring_nf
      simp only [Complex.I_sq, hI3]
      ring
  · simp only [case3SolZ_def]
    rw [mul_div_cancel₀ _ hc2lam]
    ring

/-- Uniqueness of `(y_{ijkm}^{0010}, \lambda_{ijk-1m}, z_{ijkm}^{0010})` in Case 3 when
`x_{ijkm}^{0010} = 0` (`main.tex:726–780`, with corrected `-\Gamma_{ijk-1m}`). -/
theorem case3Sol_unique {c2 : ℝ} (hc2 : 1 < c2) (η : ℝ) {p q τ dCorr Γ y lamCorr z : ℂ}
    (hxy : homologicalInPlaneMat c2 (Complex.I * (hyperbolicExp0 c2 : ℂ)) *ᵥ ![0, y] +
        ![2 * ((hyperbolicExp0 c2 : ℂ) + (kappa2 c2 : ℂ)) * lamCorr,
          2 * (Complex.I * (kappa2 c2 : ℂ) * (hyperbolicExp0 c2 : ℂ) - Complex.I) * lamCorr] =
      ![p, q] - ![Γ, Complex.I * (kappa2 c2 : ℂ) * Γ])
    (hz : ((c2 : ℂ) + (hyperbolicExp0 c2 : ℂ) ^ 2) * z +
        2 * (η : ℂ) * (kappa3S1 c2 : ℂ) * (hyperbolicExp0 c2 : ℂ) * lamCorr =
      τ + (η : ℂ) * (d0000S1 c2 : ℂ) * 0 + (η : ℂ) * dCorr -
        (η : ℂ) * (kappa3S1 c2 : ℂ) * Γ) :
    y = case3SolY c2 p q Γ ∧
      lamCorr = case3SolLambda c2 p q Γ ∧
      z = case3SolZ c2 η p q τ dCorr Γ := by
  have hdet : (case3ReducedMat c2).det ≠ 0 := det_case3ReducedMat_ne_zero hc2
  have hdet_f := det_case3ReducedMat_eq c2
  have hc2lam : (c2 : ℂ) + (hyperbolicExp0 c2 : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (c2_add_hyperbolicExp0_sq_pos hc2).ne'
  rw [mulVec_fin2] at hxy
  have h0 : (-2 * Complex.I * (hyperbolicExp0 c2 : ℂ)) * y +
      (2 * ((hyperbolicExp0 c2 : ℂ) + (kappa2 c2 : ℂ))) * lamCorr = p - Γ := by
    have := congr_fun hxy 0
    simp only [homologicalInPlaneMat_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.add_apply, Pi.sub_apply] at this
    linear_combination this
  have h1 : ((hyperbolicExp0 c2 : ℂ) ^ 2 + (c2 : ℂ) - 1) * y +
      (2 * (Complex.I * (kappa2 c2 : ℂ) * (hyperbolicExp0 c2 : ℂ) - Complex.I)) * lamCorr =
      q - Complex.I * (kappa2 c2 : ℂ) * Γ := by
    have := congr_fun hxy 1
    simp only [homologicalInPlaneMat_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.add_apply, Pi.sub_apply,
      mul_pow, Complex.I_sq] at this
    linear_combination this
  have hy : y = case3SolY c2 p q Γ := by
    rw [case3SolY_def, eq_div_iff hdet, hdet_f]
    have h1' : ((hyperbolicExp0 c2 : ℂ) ^ 2 + (c2 : ℂ) - 1) * y +
        (2 * (Complex.I * (kappa2 c2 : ℂ) * (hyperbolicExp0 c2 : ℂ) - Complex.I)) * lamCorr -
        (q - Complex.I * (kappa2 c2 : ℂ) * Γ) = 0 := sub_eq_zero.mpr h1
    have h0' : (-2 * Complex.I * (hyperbolicExp0 c2 : ℂ)) * y +
        (2 * ((hyperbolicExp0 c2 : ℂ) + (kappa2 c2 : ℂ))) * lamCorr - (p - Γ) = 0 :=
      sub_eq_zero.mpr h0
    calc y * ((-2 * Complex.I * (hyperbolicExp0 c2 : ℂ)) *
            (2 * (Complex.I * (kappa2 c2 : ℂ) * (hyperbolicExp0 c2 : ℂ) - Complex.I)) -
          (2 * ((hyperbolicExp0 c2 : ℂ) + (kappa2 c2 : ℂ))) *
            ((hyperbolicExp0 c2 : ℂ) ^ 2 + (c2 : ℂ) - 1))
        = (2 * (Complex.I * (kappa2 c2 : ℂ) * (hyperbolicExp0 c2 : ℂ) - Complex.I)) *
            ((-2 * Complex.I * (hyperbolicExp0 c2 : ℂ)) * y +
              (2 * ((hyperbolicExp0 c2 : ℂ) + (kappa2 c2 : ℂ))) * lamCorr - (p - Γ)) -
          (2 * ((hyperbolicExp0 c2 : ℂ) + (kappa2 c2 : ℂ))) *
            (((hyperbolicExp0 c2 : ℂ) ^ 2 + (c2 : ℂ) - 1) * y +
              (2 * (Complex.I * (kappa2 c2 : ℂ) * (hyperbolicExp0 c2 : ℂ) - Complex.I)) * lamCorr -
              (q - Complex.I * (kappa2 c2 : ℂ) * Γ)) +
          ((2 * (Complex.I * (kappa2 c2 : ℂ) * (hyperbolicExp0 c2 : ℂ) - Complex.I)) * (p - Γ) -
            2 * ((hyperbolicExp0 c2 : ℂ) + (kappa2 c2 : ℂ)) *
              (q - Complex.I * (kappa2 c2 : ℂ) * Γ)) := by ring
      _ = (2 * (Complex.I * (kappa2 c2 : ℂ) * (hyperbolicExp0 c2 : ℂ) - Complex.I)) * (p - Γ) -
            2 * ((hyperbolicExp0 c2 : ℂ) + (kappa2 c2 : ℂ)) *
              (q - Complex.I * (kappa2 c2 : ℂ) * Γ) := by rw [h0', h1']; ring
  have hlam : lamCorr = case3SolLambda c2 p q Γ := by
    rw [case3SolLambda_def, eq_div_iff hdet, hdet_f]
    have h1' : ((hyperbolicExp0 c2 : ℂ) ^ 2 + (c2 : ℂ) - 1) * y +
        (2 * (Complex.I * (kappa2 c2 : ℂ) * (hyperbolicExp0 c2 : ℂ) - Complex.I)) * lamCorr -
        (q - Complex.I * (kappa2 c2 : ℂ) * Γ) = 0 := sub_eq_zero.mpr h1
    have h0' : (-2 * Complex.I * (hyperbolicExp0 c2 : ℂ)) * y +
        (2 * ((hyperbolicExp0 c2 : ℂ) + (kappa2 c2 : ℂ))) * lamCorr - (p - Γ) = 0 :=
      sub_eq_zero.mpr h0
    calc lamCorr * ((-2 * Complex.I * (hyperbolicExp0 c2 : ℂ)) *
            (2 * (Complex.I * (kappa2 c2 : ℂ) * (hyperbolicExp0 c2 : ℂ) - Complex.I)) -
          (2 * ((hyperbolicExp0 c2 : ℂ) + (kappa2 c2 : ℂ))) *
            ((hyperbolicExp0 c2 : ℂ) ^ 2 + (c2 : ℂ) - 1))
        = -((hyperbolicExp0 c2 : ℂ) ^ 2 + (c2 : ℂ) - 1) *
            ((-2 * Complex.I * (hyperbolicExp0 c2 : ℂ)) * y +
              (2 * ((hyperbolicExp0 c2 : ℂ) + (kappa2 c2 : ℂ))) * lamCorr - (p - Γ)) +
          (-2 * Complex.I * (hyperbolicExp0 c2 : ℂ)) *
            (((hyperbolicExp0 c2 : ℂ) ^ 2 + (c2 : ℂ) - 1) * y +
              (2 * (Complex.I * (kappa2 c2 : ℂ) * (hyperbolicExp0 c2 : ℂ) - Complex.I)) * lamCorr -
              (q - Complex.I * (kappa2 c2 : ℂ) * Γ)) +
          (-((hyperbolicExp0 c2 : ℂ) ^ 2 + (c2 : ℂ) - 1) * (p - Γ) +
            (-2 * Complex.I * (hyperbolicExp0 c2 : ℂ)) *
              (q - Complex.I * (kappa2 c2 : ℂ) * Γ)) := by ring
      _ = -((hyperbolicExp0 c2 : ℂ) ^ 2 + (c2 : ℂ) - 1) * (p - Γ) +
            (-2 * Complex.I * (hyperbolicExp0 c2 : ℂ)) *
              (q - Complex.I * (kappa2 c2 : ℂ) * Γ) := by rw [h0', h1']; ring
  refine ⟨hy, hlam, ?_⟩
  rw [case3SolZ_def, ← hlam, eq_div_iff hc2lam]
  linear_combination hz

end Papers.arxiv_2503_17838
