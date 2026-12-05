module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Cypres Verbeeck and Nikolaos Sfakianakis,
"Beyond Classical Diffusion: Fractional Derivatives in Transport and Stochastic Systems",
arXiv:2503.13096 (v1), https://arxiv.org/abs/2503.13096. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv-2503.13096/README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.Substantial
public import PaperLib.Analysis.FractionalCalculus.WeylFourier
public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Fourier.Inversion
import TauCeti.Analysis.Calculus.FDeriv.OfReal
import TauCeti.Analysis.SpecialFunctions.Integrals.CosinePower

/-!
# Caputo Time-Fractional and Riesz–Feller Space-Fractional Derivatives

Formalizes Section 2.4.1 and the Caputo Laplace-transform step of Section 2.4.2 of
Cypres Verbeeck and Nikolaos Sfakianakis, *"Beyond Classical Diffusion: Fractional Derivatives in
Transport and Stochastic Systems"* (`arXiv:2503.13096v1`):

1. **Caputo time-fractional derivatives and Laplace transforms**: piecewise operator
   `caputoTimeDeriv` for $m - 1 < \beta \le m$ ($m = \lceil \beta \rceil$), specialization to
   `MeasureTheory.caputoDeriv` on $(0, 1)$ and `iteratedDeriv m` at $\beta = m$, left-limit
   continuity as $\beta \to m^-$, boundary-defect equivalence with
   `MeasureTheory.riemannLiouvilleDeriv`, and unilateral Laplace transforms on $(0, 1)$ and
   $(m - 1, m]$.
2. **Riesz–Feller and Riesz pseudo-differential operators**: symbol $\psi_\alpha^\theta(k)$,
   admissibility $|\theta| \le \min\{\alpha, 2 - \alpha\}$, Fourier-inversion operators
   `rieszFellerFourierDeriv` and `rieszFourierDeriv`, and angular Fourier multiplier identities.
3. **Regularized hypersingular Riesz integral**: Mellin-cosine integral
   $\int_0^\infty (1 - \cos u) / u^{1 + \alpha}\,\mathrm{d}u$, second-difference operator
   `rieszSingularIntegral` for $\alpha \in (0, 2)$, joint integrability on
   $\mathbb{R} \times (0, \infty)$, and angular Fourier multiplier $-|k|^\alpha$.

## Main declarations

* `Papers.«arxiv-2503.13096».caputoTimeDeriv`,
  `Papers.«arxiv-2503.13096».caputoDeriv_eq_riemannLiouvilleDeriv_sub`,
  `Papers.«arxiv-2503.13096».oneSidedLaplace_caputoDeriv`,
  `Papers.«arxiv-2503.13096».oneSidedLaplace_caputoTimeDeriv`
* `Papers.«arxiv-2503.13096».rieszFellerSymbol`,
  `Papers.«arxiv-2503.13096».IsAdmissibleRieszFeller`,
  `Papers.«arxiv-2503.13096».rieszFellerFourierDeriv`,
  `Papers.«arxiv-2503.13096».rieszFourierDeriv`,
  `Papers.«arxiv-2503.13096».angularFourier_rieszFellerFourierDeriv`,
  `Papers.«arxiv-2503.13096».angularFourier_rieszFellerFourierDeriv_schwartz`
* `Papers.«arxiv-2503.13096».integral_Ioi_one_sub_cos_div_rpow`,
  `Papers.«arxiv-2503.13096».rieszSingularIntegral`,
  `Papers.«arxiv-2503.13096».integrable_rieszSingularIntegrand`,
  `Papers.«arxiv-2503.13096».integrable_rieszSingularIntegral`,
  `Papers.«arxiv-2503.13096».angularFourier_rieszSingularIntegral`

## Source correspondence

* `\label{seriesCaputo}`, `\label{Caputo}`, `\label{Caputo0}`, `\label{98}` (`ex_article.tex`,
  lines 573–592, 663–671): `caputoTimeDeriv`, `caputoTimeDeriv_of_mem_Ioo_zero_one`,
  `caputoTimeDeriv_natCast`, `tendsto_caputoTimeDeriv_nhdsLT_nat`,
  `caputoDeriv_eq_riemannLiouvilleDeriv_sub`, `oneSidedLaplace_caputoDeriv`,
  `oneSidedLaplace_caputoDeriv_eq_sub`, `oneSidedLaplace_caputoTimeDeriv`.
* `\label{fourrieszfeller}`, `\label{psi}`, `\label{dompars}`, `\label{riesz}` (`ex_article.tex`,
  lines 596–625): `rieszFellerSymbol`, `rieszFellerSymbol_zero_skew`, `IsAdmissibleRieszFeller`,
  `rieszFellerFourierDeriv`, `rieszFourierDeriv`, `angularFourier_rieszFellerFourierDeriv`,
  `angularFourier_rieszFellerFourierDeriv_schwartz`, `integral_Ioi_one_sub_cos_div_rpow`,
  `rieszSingularIntegral`, `integrable_rieszSingularIntegrand`,
  `integrable_rieszSingularIntegral`, `angularFourier_rieszSingularIntegral`.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_13096

open Complex Filter FourierTransform MeasureTheory Set
open scoped ContDiff ENNReal SchwartzMap Topology

/-! ### Real-to-Complex Calculus Plumbing -/

private lemma deriv_ofReal_comp (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun y ↦ (f y : ℂ)) x = ((deriv f x : ℝ) : ℂ) := by
  simpa only [fderiv_apply_one_eq_deriv] using TauCeti.fderiv_ofReal_comp_apply f x 1

private lemma iteratedDeriv_ofReal_comp (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv n (fun y ↦ (f y : ℂ)) x = ((iteratedDeriv n f x : ℝ) : ℂ) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, show iteratedDeriv n (fun y ↦ (f y : ℂ)) =
      fun y ↦ ((iteratedDeriv n f y : ℝ) : ℂ) from funext ih, deriv_ofReal_comp]

private lemma caputoDerivOrder_ofReal_comp (m : ℕ) (β a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    MeasureTheory.caputoDerivOrder m β a (fun s ↦ (f s : ℂ)) t =
      ((MeasureTheory.caputoDerivOrder m β a f t : ℝ) : ℂ) := by
  rw [MeasureTheory.caputoDerivOrder_def, MeasureTheory.caputoDerivOrder_def,
    show iteratedDeriv m (fun s ↦ (f s : ℂ)) = fun s ↦ ((iteratedDeriv m f s : ℝ) : ℂ) from
      funext (iteratedDeriv_ofReal_comp m f),
    MeasureTheory.riemannLiouvilleIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def,
    ← integral_complex_ofReal]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by simp [Complex.real_smul, smul_eq_mul]

/-! ### Section 1: Caputo Time-Fractional Derivative and Unilateral Laplace Transform -/

section CaputoTime

/-- General-order Caputo time-fractional derivative anchored at $t = 0$: for ceiling
$m = \lceil \beta \rceil_+$, returns `iteratedDeriv m f t` when $\beta = m$ and
`MeasureTheory.caputoDerivOrder m β 0 f t` otherwise. -/
def caputoTimeDeriv (β : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  let m := ⌈β⌉₊
  if β = (m : ℝ) then iteratedDeriv m f t else MeasureTheory.caputoDerivOrder m β 0 f t

/-- Definitional unfolding of `caputoTimeDeriv`. -/
lemma caputoTimeDeriv_def (β : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    caputoTimeDeriv β f t = let m := ⌈β⌉₊
      if β = (m : ℝ) then iteratedDeriv m f t else MeasureTheory.caputoDerivOrder m β 0 f t := by
  rfl

/-- At natural-number orders $m \in \mathbb{N}$, `caputoTimeDeriv (m : ℝ) f` equals
`iteratedDeriv m f`. -/
@[simp, grind =]
theorem caputoTimeDeriv_natCast (m : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    caputoTimeDeriv (m : ℝ) f t = iteratedDeriv m f t := by simp [caputoTimeDeriv_def]

/-- On $\beta \in (m - 1, m)$ with $m \ge 1$, `caputoTimeDeriv β f` reduces to
`MeasureTheory.caputoDerivOrder m β 0 f`. -/
theorem caputoTimeDeriv_of_mem_Ioo {m : ℕ} {β : ℝ} (hm : 1 ≤ m)
    (hβ : β ∈ Ioo ((m : ℝ) - 1) (m : ℝ)) (f : ℝ → ℝ) (t : ℝ) :
    caputoTimeDeriv β f t = MeasureTheory.caputoDerivOrder m β 0 f t := by
  have hceil : ⌈β⌉₊ = m := by
    rw [Nat.ceil_eq_iff (Nat.one_le_iff_ne_zero.mp hm), Nat.cast_sub hm, Nat.cast_one]
    exact ⟨hβ.1, hβ.2.le⟩
  rw [caputoTimeDeriv_def]; dsimp only; rw [hceil, ite_eq_right hβ.2.ne]

/-- For $\beta \in (0, 1)$, `caputoTimeDeriv β f` agrees with `MeasureTheory.caputoDeriv β 0 f`. -/
theorem caputoTimeDeriv_of_mem_Ioo_zero_one {β : ℝ} (hβ : β ∈ Ioo 0 1) (f : ℝ → ℝ) (t : ℝ) :
    caputoTimeDeriv β f t = MeasureTheory.caputoDeriv β 0 f t := by
  rw [caputoTimeDeriv_of_mem_Ioo (m := 1) le_rfl (by simpa using hβ) f t,
    MeasureTheory.caputoDerivOrder_one]

/-- Left-limit continuity of `caputoTimeDeriv` as $\beta \to m^-$ for $m \ge 1$, $t > 0$, and
$f^{(m)}$ continuous on $[0, t]$. -/
theorem tendsto_caputoTimeDeriv_nhdsLT_nat {m : ℕ} (hm : 1 ≤ m) {t : ℝ} {f : ℝ → ℝ}
    (ht : 0 < t) (hf : ContinuousOn (iteratedDeriv m f) (Icc 0 t)) :
    Tendsto (fun β ↦ caputoTimeDeriv β f t) (𝓝[<] (m : ℝ)) (𝓝 (iteratedDeriv m f t)) := by
  refine (MeasureTheory.tendsto_caputoDerivOrder_nhdsLT ht hf).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by linarith : (m : ℝ) - 1 < (m : ℝ))] with β hβ
  exact (caputoTimeDeriv_of_mem_Ioo hm hβ f t).symm

/-- Boundary-defect equivalence between `MeasureTheory.caputoDeriv` and
`MeasureTheory.riemannLiouvilleDeriv` for $\beta \in (0, 1)$, $f \in C^1([0, b])$, and
$t \in (0, b)$. -/
theorem caputoDeriv_eq_riemannLiouvilleDeriv_sub {β b t : ℝ} {f : ℝ → ℝ}
    (hβ : β ∈ Ioo 0 1) (hf : ContDiffOn ℝ 1 f (Icc 0 b)) (ht : t ∈ Ioo 0 b) :
    MeasureTheory.caputoDeriv β 0 f t =
      MeasureTheory.riemannLiouvilleDeriv β 0 f t - f 0 / (Real.Gamma (1 - β) * t ^ β) := by
  have hrl := MeasureTheory.riemannLiouvilleDeriv_eq_caputoDeriv_add (a := 0) hβ.2 hf ht
  rw [sub_zero, smul_eq_mul, Real.rpow_neg ht.1.le] at hrl
  have hterm : (t ^ β)⁻¹ / Real.Gamma (1 - β) * f 0 = f 0 / (Real.Gamma (1 - β) * t ^ β) := by
    ring
  linarith [hrl, hterm]

/-- Unilateral Laplace transform of `MeasureTheory.caputoDeriv β 0 g` for $g : \mathbb{R} \to
\mathbb{C}$, $\beta \in (0, 1)$, and $\mathrm{Re}(s) > 0$. -/
theorem oneSidedLaplace_caputoDeriv_complex {β : ℝ} {s : ℂ} {g : ℝ → ℂ}
    (hβ : β ∈ Ioo 0 1) (hs : 0 < s.re) (hdiff : ∀ t > 0, DifferentiableAt ℝ g t)
    (h0 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)))
    (hg : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * g t) (Ioi 0))
    (hg' : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * deriv g t) (Ioi 0)) :
    PaleyWiener.oneSidedLaplace (MeasureTheory.caputoDeriv β 0 g) s =
      (s * PaleyWiener.oneSidedLaplace g s - g 0) * s ^ (((β - 1 : ℝ) : ℂ)) := by
  have hsub := MeasureTheory.oneSidedLaplace_caputoSubstantialDeriv (lam := 0) hβ.2
    (by simpa using hs) hdiff h0 hg hg'
  rw [add_zero] at hsub
  have hlam : MeasureTheory.caputoSubstantialDeriv β 0 g = MeasureTheory.caputoDeriv β 0 g :=
    funext (MeasureTheory.caputoSubstantialDeriv_lam_zero β g)
  rw [hlam] at hsub
  have hs_ne : s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hs; exact lt_irrefl 0 hs
  have hpow : s * s ^ (((β - 1 : ℝ) : ℂ)) = s ^ (β : ℂ) := by
    nth_rewrite 1 [← Complex.cpow_one s]
    rw [← Complex.cpow_add _ _ hs_ne]; congr 1; push_cast; ring
  rw [hsub, ← hpow]; ring

/-- Unilateral Laplace transform of `MeasureTheory.caputoDeriv β 0 f` for $f : \mathbb{R} \to
\mathbb{R}$, $\beta \in (0, 1)$, and $\mathrm{Re}(s) > 0$ in factored form
$(s \mathcal{L}[f](s) - f(0)) s^{\beta - 1}$. -/
theorem oneSidedLaplace_caputoDeriv {β : ℝ} {s : ℂ} {f : ℝ → ℝ}
    (hβ : β ∈ Ioo 0 1) (hs : 0 < s.re) (hdiff : ∀ t > 0, DifferentiableAt ℝ f t)
    (h0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hf : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (f t : ℂ)) (Ioi 0))
    (hf' : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * ((deriv f t : ℝ) : ℂ)) (Ioi 0)) :
    PaleyWiener.oneSidedLaplace (fun t ↦ ((MeasureTheory.caputoDeriv β 0 f t : ℝ) : ℂ)) s =
      (s * PaleyWiener.oneSidedLaplace (fun t ↦ (f t : ℂ)) s - (f 0 : ℂ)) *
        s ^ (((β - 1 : ℝ) : ℂ)) := by
  let g : ℝ → ℂ := fun t ↦ (f t : ℂ)
  have hfn : (fun t ↦ ((MeasureTheory.caputoDeriv β 0 f t : ℝ) : ℂ)) =
      MeasureTheory.caputoDeriv β 0 g := by
    ext t; simpa only [MeasureTheory.caputoDerivOrder_one] using
      (caputoDerivOrder_ofReal_comp 1 β 0 f t).symm
  rw [hfn]
  exact oneSidedLaplace_caputoDeriv_complex hβ hs (fun t ht ↦ (hdiff t ht).ofReal_comp)
    (Complex.continuous_ofReal.continuousAt.tendsto.comp h0) hf
    (by simpa only [g, deriv_ofReal_comp] using hf')

/-- Expanded form $s^\beta \mathcal{L}[f](s) - s^{\beta - 1} f(0)$ of
`oneSidedLaplace_caputoDeriv`. -/
theorem oneSidedLaplace_caputoDeriv_eq_sub {β : ℝ} {s : ℂ} {f : ℝ → ℝ}
    (hβ : β ∈ Ioo 0 1) (hs : 0 < s.re) (hdiff : ∀ t > 0, DifferentiableAt ℝ f t)
    (h0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hf : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (f t : ℂ)) (Ioi 0))
    (hf' : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * ((deriv f t : ℝ) : ℂ)) (Ioi 0)) :
    PaleyWiener.oneSidedLaplace (fun t ↦ ((MeasureTheory.caputoDeriv β 0 f t : ℝ) : ℂ)) s =
      s ^ (β : ℂ) * PaleyWiener.oneSidedLaplace (fun t ↦ (f t : ℂ)) s -
        s ^ (((β - 1 : ℝ) : ℂ)) * (f 0 : ℂ) := by
  have hs_ne : s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hs; exact lt_irrefl 0 hs
  have hpow : s * s ^ (((β - 1 : ℝ) : ℂ)) = s ^ (β : ℂ) := by
    nth_rewrite 1 [← Complex.cpow_one s]
    rw [← Complex.cpow_add _ _ hs_ne]; congr 1; push_cast; ring
  rw [oneSidedLaplace_caputoDeriv hβ hs hdiff h0 hf hf', sub_mul, mul_right_comm s _ _, hpow,
    mul_comm (f 0 : ℂ) _]

private lemma oneSidedLaplace_iteratedDeriv_ofReal (n : ℕ) {s : ℂ} {f : ℝ → ℝ}
    (hdiff : ∀ k < n, ∀ t > 0, DifferentiableAt ℝ (iteratedDeriv k f) t)
    (h0 : ∀ k < n, Tendsto (iteratedDeriv k f) (𝓝[>] 0) (𝓝 (iteratedDeriv k f 0)))
    (hint : ∀ k ≤ n, IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * ((iteratedDeriv k f t : ℝ) : ℂ)) (Ioi 0)) :
    PaleyWiener.oneSidedLaplace (fun t ↦ ((iteratedDeriv n f t : ℝ) : ℂ)) s =
      s ^ n * PaleyWiener.oneSidedLaplace (fun t ↦ (f t : ℂ)) s -
        ∑ k ∈ Finset.range n, s ^ (n - 1 - k) * ((iteratedDeriv k f 0 : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := MeasureTheory.oneSidedLaplace_deriv_of_tendsto
      (h := fun t ↦ ((iteratedDeriv n f t : ℝ) : ℂ)) (z := s)
      (h₀ := ((iteratedDeriv n f 0 : ℝ) : ℂ))
      (fun t ht ↦ (hdiff n (Nat.lt_succ_self n) t ht).ofReal_comp)
      (Complex.continuous_ofReal.continuousAt.tendsto.comp (h0 n (Nat.lt_succ_self n)))
      (hint n (Nat.le_succ n))
      (by simpa only [deriv_ofReal_comp, ← iteratedDeriv_succ] using hint (n + 1) le_rfl)
    have hfn : deriv (fun t ↦ ((iteratedDeriv n f t : ℝ) : ℂ)) =
        fun t ↦ ((iteratedDeriv (n + 1) f t : ℝ) : ℂ) := by
      ext t; rw [deriv_ofReal_comp, ← iteratedDeriv_succ]
    rw [hfn, ih (fun k hk ↦ hdiff k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ h0 k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ hint k (Nat.le_succ_of_le hk))] at hstep
    rw [hstep, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul,
      mul_sub, Finset.mul_sum, pow_succ']
    have hsum : (∑ x ∈ Finset.range n, s * (s ^ (n - 1 - x) * ((iteratedDeriv x f 0 : ℝ) : ℂ))) =
        ∑ x ∈ Finset.range n, s ^ (n - x) * ((iteratedDeriv x f 0 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < n := Finset.mem_range.mp hk
      rw [← mul_assoc, ← pow_succ', show n - 1 - k + 1 = n - k by omega]
    rw [hsum]; ring

/-- General-order unilateral Laplace transform of `caputoTimeDeriv β f` for $m \ge 1$,
$\beta \in (m - 1, m]$, and $\mathrm{Re}(s) > 0$:
$\mathcal{L}[\partial_t^\beta f](s) = s^\beta \mathcal{L}[f](s) -
\sum_{k = 0}^{m - 1} s^{\beta - 1 - k} f^{(k)}(0)$. -/
theorem oneSidedLaplace_caputoTimeDeriv {m : ℕ} {β : ℝ} {s : ℂ} {f : ℝ → ℝ}
    (hm : 1 ≤ m) (hβ : β ∈ Ioc ((m : ℝ) - 1) (m : ℝ)) (hs : 0 < s.re)
    (hdiff : ∀ k < m, ∀ t > 0, DifferentiableAt ℝ (iteratedDeriv k f) t)
    (h0 : ∀ k < m, Tendsto (iteratedDeriv k f) (𝓝[>] 0) (𝓝 (iteratedDeriv k f 0)))
    (hint : ∀ k ≤ m, IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * ((iteratedDeriv k f t : ℝ) : ℂ)) (Ioi 0)) :
    PaleyWiener.oneSidedLaplace (fun t ↦ (caputoTimeDeriv β f t : ℂ)) s =
      s ^ (β : ℂ) * PaleyWiener.oneSidedLaplace (fun t ↦ (f t : ℂ)) s -
        ∑ k ∈ Finset.range m, s ^ (((β - 1 - (k : ℝ) : ℝ) : ℂ)) *
          ((iteratedDeriv k f 0 : ℝ) : ℂ) := by
  have hiter := oneSidedLaplace_iteratedDeriv_ofReal m hdiff h0 hint
  have hs_ne : s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hs; exact lt_irrefl 0 hs
  rcases eq_or_lt_of_le hβ.2 with rfl | hβ_lt
  · simp only [caputoTimeDeriv_natCast]
    rw [hiter, Complex.ofReal_natCast, Complex.cpow_natCast]
    congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < m := Finset.mem_range.mp hk
    have hexp : (((m : ℝ) - 1 - (k : ℝ) : ℝ) : ℂ) = ((m - 1 - k : ℕ) : ℂ) := by
      rw [Nat.cast_sub (by omega : k ≤ m - 1), Nat.cast_sub hm]; push_cast; ring
    rw [hexp, Complex.cpow_natCast]
  · have hcap_eq : (fun t ↦ (caputoTimeDeriv β f t : ℂ)) =
        MeasureTheory.riemannLiouvilleSubstantialIntegral ((m : ℝ) - β) 0
          (fun τ ↦ ((iteratedDeriv m f τ : ℝ) : ℂ)) := by
      ext t
      rw [caputoTimeDeriv_of_mem_Ioo hm ⟨hβ.1, hβ_lt⟩ f t,
        MeasureTheory.riemannLiouvilleSubstantialIntegral_lam_zero,
        ← caputoDerivOrder_ofReal_comp, MeasureTheory.caputoDerivOrder_def]
      congr 1; exact funext (iteratedDeriv_ofReal_comp m f)
    rw [hcap_eq, MeasureTheory.oneSidedLaplace_riemannLiouvilleSubstantialIntegral
      (sub_pos.mpr hβ_lt) (by simpa using hs) (hint m le_rfl), add_zero, hiter, mul_sub,
      ← mul_assoc, Finset.mul_sum]
    have hlead : s ^ (-(((m : ℝ) - β : ℝ) : ℂ)) * s ^ m = s ^ (β : ℂ) := by
      rw [← Complex.cpow_natCast s m, ← Complex.cpow_add _ _ hs_ne]; congr 1; push_cast; ring
    rw [hlead]; congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < m := Finset.mem_range.mp hk
    rw [← mul_assoc, ← Complex.cpow_natCast s (m - 1 - k), ← Complex.cpow_add _ _ hs_ne]
    congr 2; rw [Nat.cast_sub (by omega : k ≤ m - 1), Nat.cast_sub hm]; push_cast; ring

end CaputoTime

/-! ### Section 2: Riesz–Feller Symbol and Pseudo-Differential Operators -/

section RieszFeller

/-- Skewed Lévy–Riesz–Feller pseudo-differential symbol
$\psi_\alpha^\theta(k) = |k|^\alpha \mathrm{e}^{\mathrm{i}\,\mathrm{sign}(k)\theta\pi / 2}$. -/
def rieszFellerSymbol (α θ k : ℝ) : ℂ :=
  ((|k| ^ α : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.sign k * θ * Real.pi / 2 : ℝ) : ℂ))

/-- Definitional unfolding of `rieszFellerSymbol`. -/
lemma rieszFellerSymbol_def (α θ k : ℝ) :
    rieszFellerSymbol α θ k = ((|k| ^ α : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((Real.sign k * θ * Real.pi / 2 : ℝ) : ℂ)) := by
  rfl

/-- At zero skewness $\theta = 0$, `rieszFellerSymbol` reduces to $|k|^\alpha$. -/
@[simp, grind =]
theorem rieszFellerSymbol_zero_skew (α k : ℝ) :
    rieszFellerSymbol α 0 k = ((|k| ^ α : ℝ) : ℂ) := by simp [rieszFellerSymbol_def]

/-- Norm of `rieszFellerSymbol`: $\|\psi_\alpha^\theta(k)\| = |k|^\alpha$. -/
@[simp, grind =]
theorem norm_rieszFellerSymbol (α θ k : ℝ) : ‖rieszFellerSymbol α θ k‖ = |k| ^ α := by
  rw [rieszFellerSymbol_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg k) α),
    mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Continuity of `rieszFellerSymbol α θ` on $\mathbb{R}$ for $\alpha > 0$. -/
theorem continuous_rieszFellerSymbol {α : ℝ} (hα : 0 < α) (θ : ℝ) :
    Continuous (rieszFellerSymbol α θ) := by
  rw [continuous_iff_continuousAt]; intro k₀
  by_cases hk₀ : k₀ = 0
  · subst hk₀
    rw [ContinuousAt, rieszFellerSymbol_def, abs_zero, Real.zero_rpow hα.ne',
      Complex.ofReal_zero, zero_mul, tendsto_zero_iff_norm_tendsto_zero]
    have hcont : Continuous (fun k : ℝ ↦ |k| ^ α) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr hα.le
    simpa [norm_rieszFellerSymbol, Real.zero_rpow hα.ne'] using
      (hcont.continuousAt (x := (0 : ℝ))).tendsto
  · have hsign : (fun k : ℝ ↦ Real.sign k) =ᶠ[𝓝 k₀] fun _ ↦ Real.sign k₀ := by
      rcases lt_or_gt_of_ne hk₀ with hlt | hgt
      · filter_upwards [Iio_mem_nhds hlt] with k hk
        rw [Real.sign_of_neg hk, Real.sign_of_neg hlt]
      · filter_upwards [Ioi_mem_nhds hgt] with k hk
        rw [Real.sign_of_pos hk, Real.sign_of_pos hgt]
    have hloc : ContinuousAt (fun k : ℝ ↦ ((|k| ^ α : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.sign k₀ * θ * Real.pi / 2 : ℝ) : ℂ))) k₀ :=
      ((Complex.continuous_ofReal.comp
        (continuous_abs.rpow_const fun _ ↦ Or.inr hα.le)).mul continuous_const).continuousAt
    exact hloc.congr (Filter.EventuallyEq.symm (hsign.mono fun k hk ↦ by
      dsimp only at hk ⊢; rw [rieszFellerSymbol_def, hk]))

/-- Admissibility region $0 < \alpha \le 2$ and $|\theta| \le \min\{\alpha, 2 - \alpha\}$ for
Riesz–Feller parameters. -/
def IsAdmissibleRieszFeller (α θ : ℝ) : Prop :=
  0 < α ∧ α ≤ 2 ∧ |θ| ≤ min α (2 - α)

/-- Unfolding characterization of `IsAdmissibleRieszFeller`. -/
@[simp, grind =]
theorem isAdmissibleRieszFeller_iff {α θ : ℝ} :
    IsAdmissibleRieszFeller α θ ↔ 0 < α ∧ α ≤ 2 ∧ |θ| ≤ min α (2 - α) := by
  rw [IsAdmissibleRieszFeller]

/-- Every $\alpha \in (0, 2]$ is admissible at zero skewness $\theta = 0$. -/
theorem isAdmissibleRieszFeller_zero_skew {α : ℝ} (hα : α ∈ Ioc 0 2) :
    IsAdmissibleRieszFeller α 0 := by
  rw [isAdmissibleRieszFeller_iff, abs_zero]
  exact ⟨hα.1, hα.2, le_min hα.1.le (by linarith [hα.2])⟩

/-- Riesz–Feller space-fractional derivative ${}_x D_\theta^\alpha g$ defined by inverse angular
Fourier transform of $-\psi_\alpha^\theta(k) \mathcal{F}[g](k)$. -/
def rieszFellerFourierDeriv (α θ : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℂ :=
  -((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ k : ℝ,
    Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
      (rieszFellerSymbol α θ k * angularFourier (fun y ↦ (g y : ℂ)) k)

/-- Definitional unfolding of `rieszFellerFourierDeriv`. -/
lemma rieszFellerFourierDeriv_def (α θ : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    rieszFellerFourierDeriv α θ g x = -((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ k : ℝ,
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
        (rieszFellerSymbol α θ k * angularFourier (fun y ↦ (g y : ℂ)) k) := by rfl

/-- Real symmetric Riesz fractional derivative $\partial^\alpha g / \partial |x|^\alpha$ defined
as the real part of `rieszFellerFourierDeriv α 0 g`. -/
def rieszFourierDeriv (α : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (rieszFellerFourierDeriv α 0 g x).re

/-- Definitional unfolding of `rieszFourierDeriv`. -/
lemma rieszFourierDeriv_def (α : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    rieszFourierDeriv α g x = (rieszFellerFourierDeriv α 0 g x).re := by rfl

private lemma fourierInv_scaled_eq_rieszFellerFourierDeriv (α θ : ℝ) (g : ℝ → ℝ) :
    𝓕⁻ (fun ξ : ℝ ↦ -rieszFellerSymbol α θ (2 * Real.pi * ξ) *
      angularFourier (fun y ↦ (g y : ℂ)) (2 * Real.pi * ξ)) = rieszFellerFourierDeriv α θ g := by
  ext x; rw [Real.fourierInv_eq', rieszFellerFourierDeriv_def]
  have hchg := Measure.integral_comp_mul_left
    (fun k : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
      -(rieszFellerSymbol α θ k * angularFourier (fun y ↦ (g y : ℂ)) k)) (2 * Real.pi)
  rw [abs_inv, abs_of_pos (by positivity : 0 < 2 * Real.pi), Complex.real_smul] at hchg
  have hcongr : (∫ v : ℝ, Complex.exp (↑(2 * Real.pi * inner ℝ v x) * Complex.I) •
        (-rieszFellerSymbol α θ (2 * Real.pi * v) *
          angularFourier (fun y ↦ (g y : ℂ)) (2 * Real.pi * v))) =
      ∫ v : ℝ, Complex.exp (Complex.I * ((2 * Real.pi * v : ℝ) : ℂ) * (x : ℂ)) *
        -(rieszFellerSymbol α θ (2 * Real.pi * v) *
          angularFourier (fun y ↦ (g y : ℂ)) (2 * Real.pi * v)) :=
    integral_congr_ae (ae_of_all _ fun v ↦ by
      simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
      congr 1; · (congr 1; push_cast; ring)
      · ring)
  simp_rw [mul_neg] at hchg
  rw [hcongr]
  simp_rw [mul_neg]
  rw [hchg, integral_neg, mul_neg, neg_mul, Complex.ofReal_inv]

/-- Angular Fourier multiplier identity for `rieszFellerFourierDeriv` on $L^1(\mathbb{R})$ when
$\alpha > 0$, $|k|^\alpha \mathcal{F}[g](k) \in L^1(\mathbb{R})$, and
${}_x D_\theta^\alpha g \in L^1(\mathbb{R})$. -/
theorem angularFourier_rieszFellerFourierDeriv {α θ : ℝ} {g : ℝ → ℝ}
    (hα : 0 < α) (hg : Integrable g volume)
    (hhat : Integrable (fun k : ℝ ↦ |k| ^ α * ‖angularFourier (fun y ↦ (g y : ℂ)) k‖) volume)
    (hinv : Integrable (rieszFellerFourierDeriv α θ g) volume) (k : ℝ) :
    angularFourier (rieszFellerFourierDeriv α θ g) k =
      -rieszFellerSymbol α θ k * angularFourier (fun y ↦ (g y : ℂ)) k := by
  let gC : ℝ → ℂ := fun y ↦ (g y : ℂ)
  have hgC : Integrable gC volume := Complex.ofRealCLM.integrable_comp hg
  let M : ℝ → ℂ := fun q ↦ -rieszFellerSymbol α θ q * angularFourier gC q
  have hM_cont : Continuous M :=
    (continuous_rieszFellerSymbol hα θ).neg.mul (continuous_angularFourier hgC)
  have hM_int : Integrable M volume := hhat.mono' hM_cont.aestronglyMeasurable
    (ae_of_all _ fun q ↦ by dsimp only [M]; rw [norm_mul, norm_neg, norm_rieszFellerSymbol])
  let H : ℝ → ℂ := fun ξ ↦ M (2 * Real.pi * ξ)
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hH_cont : Continuous H := hM_cont.comp (continuous_const.mul continuous_id)
  have hH_int : Integrable H volume := hM_int.comp_mul_left' h2pi
  have hFinv_eq := fourierInv_scaled_eq_rieszFellerFourierDeriv α θ g
  have hFH_int : Integrable (𝓕 H) volume :=
    ((hFinv_eq.symm ▸ hinv).comp_neg).congr (ae_of_all _ fun x ↦ by
      dsimp only [Function.comp_def]; rw [Real.fourierInv_eq_fourier_neg, neg_neg])
  have hinv_id := congrFun (hH_cont.fourier_fourierInv_eq hH_int hFH_int) (k / (2 * Real.pi))
  rw [hFinv_eq] at hinv_id
  rw [angularFourier_eq_fourier, hinv_id]; dsimp only [H, M, gC]; rw [mul_div_cancel₀ k h2pi]

private lemma integrable_rpow_mul_norm_angularFourier_schwartz {α : ℝ} (hα : 0 ≤ α)
    (φ : 𝓢(ℝ, ℝ)) :
    Integrable (fun k : ℝ ↦ |k| ^ α * ‖angularFourier (fun y ↦ (φ y : ℂ)) k‖) volume := by
  let φC : 𝓢(ℝ, ℂ) := φ.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
  let ψ : 𝓢(ℝ, ℂ) := 𝓕 φC
  have hcoe : (φC : ℝ → ℂ) = fun y ↦ (φ y : ℂ) := by ext y; simp [φC]
  set m : ℕ := ⌈α⌉₊
  have hξ_int : Integrable (fun ξ : ℝ ↦ (2 * Real.pi) ^ α * (|ξ| ^ α * ‖ψ ξ‖)) volume := by
    refine ((ψ.integrable.norm.add (ψ.integrable_pow_mul (μ := volume) m)).const_mul
      ((2 * Real.pi) ^ α)).mono'
      (((continuous_abs.rpow_const fun _ ↦ Or.inr hα).mul
        ψ.continuous.norm).const_mul _).aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    simp only [Pi.add_apply]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases hξ1 : |ξ| ≤ 1
    · have hle : |ξ| ^ α ≤ 1 := Real.rpow_le_one (abs_nonneg ξ) hξ1 hα
      have hnn : 0 ≤ ‖ξ‖ ^ m * ‖ψ ξ‖ := by positivity
      nlinarith [norm_nonneg (ψ ξ)]
    · have hle : |ξ| ^ α ≤ ‖ξ‖ ^ m := by
        rw [Real.norm_eq_abs, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (not_le.mp hξ1).le (Nat.le_ceil α)
      have := mul_le_mul_of_nonneg_right hle (norm_nonneg (ψ ξ))
      linarith [norm_nonneg (ψ ξ)]
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  refine ((hξ_int.comp_mul_left' (inv_ne_zero h2pi_ne))).congr (ae_of_all _ fun k ↦ ?_)
  dsimp only [ψ]
  rw [SchwartzMap.fourier_coe, hcoe, ← div_eq_inv_mul, ← angularFourier_eq_fourier,
    ← mul_assoc, ← Real.mul_rpow (by positivity) (abs_nonneg _)]
  nth_rw 1 [← abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  rw [← abs_mul, mul_div_cancel₀ k h2pi_ne]

/-- Angular Fourier multiplier identity for `rieszFellerFourierDeriv` on Schwartz functions
$\varphi \in \mathcal{S}(\mathbb{R}, \mathbb{R})$ when $\alpha > 0$ and
${}_x D_\theta^\alpha \varphi \in L^1(\mathbb{R})$. -/
theorem angularFourier_rieszFellerFourierDeriv_schwartz {α θ : ℝ} {φ : 𝓢(ℝ, ℝ)}
    (hα : 0 < α) (hinv : Integrable (rieszFellerFourierDeriv α θ φ) volume) (k : ℝ) :
    angularFourier (rieszFellerFourierDeriv α θ φ) k =
      -rieszFellerSymbol α θ k * angularFourier (fun y ↦ (φ y : ℂ)) k := by
  exact angularFourier_rieszFellerFourierDeriv hα φ.integrable
    (integrable_rpow_mul_norm_angularFourier_schwartz hα.le φ) hinv k

end RieszFeller

/-! ### Section 3: Regularized Hypersingular Integral Representation of the Riesz Derivative -/

section RieszSingular

/-- Exact Mellin-cosine normalization integral for $\alpha \in (0, 2)$:
$\int_0^\infty \frac{1 - \cos u}{u^{1 + \alpha}}\,\mathrm{d}u =
\frac{\pi}{2 \Gamma(1 + \alpha) \sin(\alpha \pi / 2)}$. -/
theorem integral_Ioi_one_sub_cos_div_rpow {α : ℝ} (hα : α ∈ Ioo 0 2) :
    (∫ u in Ioi (0 : ℝ), (1 - Real.cos u) / u ^ (1 + α)) =
      Real.pi / (2 * Real.Gamma (1 + α) * Real.sin (α * Real.pi / 2)) := by
  have htau := TauCeti.integral_Ioi_rpow_neg_mul_one_sub_cos hα.1 hα.2 1
  rw [abs_one, Real.one_rpow, one_mul, add_comm α 1, mul_comm Real.pi α] at htau
  rw [← htau]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  rw [one_mul, add_comm 1 α, Real.rpow_neg hu.le, div_eq_mul_inv, mul_comm]

/-- Regularized second-difference hypersingular integral representation of the symmetric Riesz
fractional derivative of order $\alpha \in (0, 2)$. -/
def rieszSingularIntegral (α : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.Gamma (1 + α) / Real.pi * Real.sin (α * Real.pi / 2) *
    ∫ z in Ioi (0 : ℝ), (g (x - z) - 2 * g x + g (x + z)) / z ^ (1 + α)

/-- Definitional unfolding of `rieszSingularIntegral`. -/
lemma rieszSingularIntegral_def (α : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    rieszSingularIntegral α g x = Real.Gamma (1 + α) / Real.pi * Real.sin (α * Real.pi / 2) *
      ∫ z in Ioi (0 : ℝ), (g (x - z) - 2 * g x + g (x + z)) / z ^ (1 + α) := by rfl

private lemma second_diff_eq_integral_iteratedDeriv_two {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (x z : ℝ) :
    g (x - z) - 2 * g x + g (x + z) = z ^ 2 * ∫ u in Ioc (0 : ℝ) 1,
      (1 - u) * (iteratedDeriv 2 g (x - u * z) + iteratedDeriv 2 g (x + u * z)) := by
  have h1 : ContDiff ℝ 1 (deriv g) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiff_succ_iff_deriv] at hg; exact hg.2.2
  have hc2 : Continuous (iteratedDeriv 2 g) := hg.continuous_iteratedDeriv 2 le_rfl
  have hstep : ∀ w : ℝ, g (x + w) - g x - w * deriv g x =
      w ^ 2 * ∫ u in (0 : ℝ)..1, (1 - u) * iteratedDeriv 2 g (x + u * w) := fun w ↦ by
    let F : ℝ → ℝ := fun u ↦ g (x + u * w) + (1 - u) * w * deriv g (x + u * w)
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
        HasDerivAt F (w ^ 2 * ((1 - u) * iteratedDeriv 2 g (x + u * w))) u := fun u _ ↦ by
      have haff : HasDerivAt (fun v : ℝ ↦ x + v * w) w u := by
        simpa using (hasDerivAt_id u).mul_const w |>.const_add x
      have hd1 := (hg.differentiable (by norm_num) _).hasDerivAt.comp u haff
      have hd2 :
          HasDerivAt (fun v ↦ deriv g (x + v * w)) (iteratedDeriv 2 g (x + u * w) * w) u := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact (h1.differentiable (by norm_num) _).hasDerivAt.comp u haff
      have hlin : HasDerivAt (fun v : ℝ ↦ (1 - v) * w) (-w) u := by
        simpa using ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).mul_const w
      exact (hd1.add (hlin.mul hd2)).congr_deriv (by ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)
    rw [intervalIntegral.integral_const_mul] at hftc; dsimp only [F] at hftc
    linarith [show g (x + 1 * w) + (1 - 1) * w * deriv g (x + 1 * w) -
      (g (x + 0 * w) + (1 - 0) * w * deriv g (x + 0 * w)) = g (x + w) - g x - w * deriv g x by
        simp; ring]
  have hsum : g (x - z) - 2 * g x + g (x + z) =
      z ^ 2 * ((∫ u in (0 : ℝ)..1, (1 - u) * iteratedDeriv 2 g (x + u * (-z))) +
        ∫ u in (0 : ℝ)..1, (1 - u) * iteratedDeriv 2 g (x + u * z)) := by
    rw [show x - z = x + (-z) by ring]; linear_combination hstep z + hstep (-z)
  rw [hsum, ← intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 1)
    ((by fun_prop : Continuous _).intervalIntegrable 0 1),
    intervalIntegral.integral_of_le zero_le_one]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
  rw [show x + u * (-z) = x - u * z by ring]; ring

/-- Joint integrability on $\mathbb{R} \times (0, \infty)$ of the regularized Riesz
second-difference kernel for $\alpha \in (0, 2)$ and $g \in C^2(\mathbb{R})$ with
$g, g'' \in L^1(\mathbb{R})$. -/
theorem integrable_rieszSingularIntegrand {α : ℝ} (hα : α ∈ Ioo 0 2) {g : ℝ → ℝ}
    (hg_cd : ContDiff ℝ 2 g) (hg_int : Integrable g volume)
    (hg2_int : Integrable (iteratedDeriv 2 g) volume) :
    Integrable (fun p : ℝ × ℝ ↦ (g (p.1 - p.2) - 2 * g p.1 + g (p.1 + p.2)) / p.2 ^ (1 + α))
      (volume.prod (volume.restrict (Ioi 0))) := by
  let K : ℝ × ℝ → ℝ := fun p ↦ (g (p.1 - p.2) - 2 * g p.1 + g (p.1 + p.2)) / p.2 ^ (1 + α)
  have hg_cont : Continuous g := hg_cd.continuous
  have hg2_cont : Continuous (iteratedDeriv 2 g) := hg_cd.continuous_iteratedDeriv 2 le_rfl
  have hnum_cont : Continuous (fun p : ℝ × ℝ ↦ g (p.1 - p.2) - 2 * g p.1 + g (p.1 + p.2)) := by
    fun_prop
  have hK_meas : Measurable K := hnum_cont.measurable.div (measurable_snd.pow_const (1 + α))
  refine ⟨hK_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hK_meas.aestronglyMeasurable.eNorm]
  let μu : Measure ℝ := volume.restrict (Ioc 0 1)
  have hslice_z : ∀ z ∈ Ioc (0 : ℝ) 1, (∫⁻ x : ℝ, ‖K (x, z)‖ₑ) ≤
      ENNReal.ofReal (z ^ (1 - α)) * (2 * ∫⁻ y : ℝ, ‖iteratedDeriv 2 g y‖ₑ) := fun z hz ↦ by
    have hbound : ∀ x : ℝ, ‖K (x, z)‖ₑ ≤ ENNReal.ofReal (z ^ (1 - α)) *
        ∫⁻ u, (‖iteratedDeriv 2 g (x - u * z)‖ₑ + ‖iteratedDeriv 2 g (x + u * z)‖ₑ) ∂μu :=
      fun x ↦ by
        dsimp only [K]
        rw [second_diff_eq_integral_iteratedDeriv_two hg_cd x z, mul_comm (z ^ 2), mul_div_assoc,
          ← Real.rpow_natCast z 2, ← Real.rpow_sub hz.1,
          show ((2 : ℕ) : ℝ) - (1 + α) = 1 - α by norm_num; ring,
          mul_comm _ (z ^ (1 - α)), eNorm_mul, Real.eNorm_eq_ofReal (Real.rpow_nonneg hz.1.le _)]
        gcongr
        refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
        refine setLIntegral_mono' measurableSet_Ioc fun u hu ↦ ?_
        have h1u : ‖1 - u‖ₑ ≤ 1 := by
          rw [Real.eNorm_eq_ofReal (by linarith [hu.2]), ENNReal.ofReal_le_one]; linarith [hu.1]
        calc ‖(1 - u) * (iteratedDeriv 2 g (x - u * z) + iteratedDeriv 2 g (x + u * z))‖ₑ
            = ‖1 - u‖ₑ * ‖iteratedDeriv 2 g (x - u * z) + iteratedDeriv 2 g (x + u * z)‖ₑ :=
              eNorm_mul _ _
          _ ≤ ‖iteratedDeriv 2 g (x - u * z) + iteratedDeriv 2 g (x + u * z)‖ₑ :=
              mul_le_of_le_one_left' h1u
          _ ≤ ‖iteratedDeriv 2 g (x - u * z)‖ₑ + ‖iteratedDeriv 2 g (x + u * z)‖ₑ :=
              eNorm_add_le _ _
    have hm_ux : AEMeasurable (fun q : ℝ × ℝ ↦ ‖iteratedDeriv 2 g (q.1 - q.2 * z)‖ₑ +
        ‖iteratedDeriv 2 g (q.1 + q.2 * z)‖ₑ) (volume.prod μu) :=
      (((hg2_cont.comp (continuous_fst.sub (continuous_snd.mul continuous_const))).eNorm.add
        (hg2_cont.comp (continuous_fst.add
          (continuous_snd.mul continuous_const))).eNorm).measurable).aemeasurable
    calc (∫⁻ x : ℝ, ‖K (x, z)‖ₑ)
        ≤ ∫⁻ x : ℝ, ENNReal.ofReal (z ^ (1 - α)) *
            ∫⁻ u, (‖iteratedDeriv 2 g (x - u * z)‖ₑ + ‖iteratedDeriv 2 g (x + u * z)‖ₑ) ∂μu :=
          lintegral_mono hbound
      _ = ENNReal.ofReal (z ^ (1 - α)) * (2 * ∫⁻ y : ℝ, ‖iteratedDeriv 2 g y‖ₑ) := by
          rw [lintegral_const_mul'' _ hm_ux.lintegral_prod_right',
            lintegral_lintegral_swap hm_ux]
          congr 1
          have hinner_u : ∀ u : ℝ, (∫⁻ x : ℝ, (‖iteratedDeriv 2 g (x - u * z)‖ₑ +
              ‖iteratedDeriv 2 g (x + u * z)‖ₑ)) = 2 * ∫⁻ y : ℝ, ‖iteratedDeriv 2 g y‖ₑ :=
            fun u ↦ by
              have hm : Measurable (fun x : ℝ ↦ ‖iteratedDeriv 2 g (x - u * z)‖ₑ) :=
                (hg2_cont.comp (continuous_id.sub continuous_const)).eNorm.measurable
              rw [lintegral_add_left hm,
                lintegral_sub_right_eq_self (fun y : ℝ ↦ ‖iteratedDeriv 2 g y‖ₑ) (u * z),
                lintegral_add_right_eq_self (fun y : ℝ ↦ ‖iteratedDeriv 2 g y‖ₑ) (u * z),
                two_mul]
          simp_rw [hinner_u, lintegral_const, μu, Measure.restrict_apply_univ, Real.volume_Ioc,
            sub_zero, ENNReal.ofReal_one, mul_one]
  have hz_int : IntegrableOn (fun z : ℝ ↦ z ^ (1 - α)) (Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith [hα.2]))
  have hnear_lt : (∫⁻ z in Ioc (0 : ℝ) 1, ∫⁻ x : ℝ, ‖K (x, z)‖ₑ) < ⊤ := by
    refine (setLIntegral_mono' measurableSet_Ioc hslice_z).trans_lt ?_
    rw [lintegral_mul_const _ ((measurable_id'.pow_const (1 - α)).ennreal_ofReal)]
    refine ENNReal.mul_lt_top ((lintegral_mono_ae ?_).trans_lt hz_int.2)
      (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hg2_int.2)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hz.1.le _)]
  have hz_far : IntegrableOn (fun z : ℝ ↦ z ^ (-(1 + α))) (Ioi 1) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith [hα.1]) zero_lt_one
  have hslice_far : ∀ z ∈ Ioi (1 : ℝ), (∫⁻ x : ℝ, ‖K (x, z)‖ₑ) ≤
      ENNReal.ofReal (z ^ (-(1 + α))) * (4 * ∫⁻ y : ℝ, ‖g y‖ₑ) := fun z (hz : 1 < z) ↦ by
    have hz0 : 0 < z := zero_lt_one.trans hz
    calc (∫⁻ x : ℝ, ‖K (x, z)‖ₑ)
        ≤ ∫⁻ x : ℝ, ENNReal.ofReal (z ^ (-(1 + α))) *
            (‖g (x - z)‖ₑ + 2 * ‖g x‖ₑ + ‖g (x + z)‖ₑ) := lintegral_mono fun x ↦ by
          dsimp only [K]
          rw [div_eq_mul_inv, ← Real.rpow_neg hz0.le, mul_comm, eNorm_mul,
            Real.eNorm_eq_ofReal (Real.rpow_nonneg hz0.le _)]
          gcongr
          calc ‖g (x - z) - 2 * g x + g (x + z)‖ₑ
              ≤ ‖g (x - z) - 2 * g x‖ₑ + ‖g (x + z)‖ₑ := eNorm_add_le _ _
            _ ≤ (‖g (x - z)‖ₑ + ‖(2 : ℝ) * g x‖ₑ) + ‖g (x + z)‖ₑ := by gcongr; exact eNorm_sub_le
            _ = ‖g (x - z)‖ₑ + 2 * ‖g x‖ₑ + ‖g (x + z)‖ₑ := by
                have h2e : ‖(2 : ℝ)‖ₑ = 2 := by
                  rw [Real.eNorm_eq_ofReal (by norm_num), ENNReal.ofReal_ofNat]
                rw [eNorm_mul, h2e]
      _ = ENNReal.ofReal (z ^ (-(1 + α))) * (4 * ∫⁻ y : ℝ, ‖g y‖ₑ) := by
          have hm1 : Measurable (fun x : ℝ ↦ ‖g (x - z)‖ₑ) :=
            (hg_cont.comp (continuous_id.sub continuous_const)).eNorm.measurable
          have hm2 : Measurable (fun x : ℝ ↦ (2 : ℝ≥0∞) * ‖g x‖ₑ) :=
            hg_cont.eNorm.measurable.const_mul 2
          have hm3 : Measurable (fun x : ℝ ↦ ‖g (x + z)‖ₑ) :=
            (hg_cont.comp (continuous_id.add continuous_const)).eNorm.measurable
          have hm12 : Measurable (fun x : ℝ ↦ ‖g (x - z)‖ₑ + 2 * ‖g x‖ₑ) := hm1.add hm2
          have hm123 : Measurable (fun x : ℝ ↦ ‖g (x - z)‖ₑ + 2 * ‖g x‖ₑ + ‖g (x + z)‖ₑ) :=
            hm12.add hm3
          rw [lintegral_const_mul _ hm123, lintegral_add_left hm12, lintegral_add_left hm1,
            lintegral_sub_right_eq_self (fun y : ℝ ↦ ‖g y‖ₑ) z,
            lintegral_const_mul _ hg_cont.eNorm.measurable,
            lintegral_add_right_eq_self (fun y : ℝ ↦ ‖g y‖ₑ) z]
          congr 1; ring
  have hfar_lt : (∫⁻ z in Ioi (1 : ℝ), ∫⁻ x : ℝ, ‖K (x, z)‖ₑ) < ⊤ := by
    refine (setLIntegral_mono' measurableSet_Ioi hslice_far).trans_lt ?_
    rw [lintegral_mul_const _ ((measurable_id'.pow_const (-(1 + α))).ennreal_ofReal)]
    refine ENNReal.mul_lt_top ((lintegral_mono_ae ?_).trans_lt hz_far.2)
      (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hg_int.2)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 1 < z)
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (zero_lt_one.trans hz).le _)]
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hnear_lt, hfar_lt⟩)

/-- $L^1(\mathbb{R})$ integrability of `rieszSingularIntegral α g` for $\alpha \in (0, 2)$ and
$g \in C^2(\mathbb{R})$ with $g, g'' \in L^1(\mathbb{R})$. -/
theorem integrable_rieszSingularIntegral {α : ℝ} (hα : α ∈ Ioo 0 2) {g : ℝ → ℝ}
    (hg_cd : ContDiff ℝ 2 g) (hg_int : Integrable g volume)
    (hg2_int : Integrable (iteratedDeriv 2 g) volume) :
    Integrable (rieszSingularIntegral α g) volume := by
  rw [show rieszSingularIntegral α g = fun x ↦ Real.Gamma (1 + α) / Real.pi *
      Real.sin (α * Real.pi / 2) * ∫ z in Ioi (0 : ℝ),
        (g (x - z) - 2 * g x + g (x + z)) / z ^ (1 + α) from
    funext (rieszSingularIntegral_def α g)]
  exact (integrable_rieszSingularIntegrand hα hg_cd hg_int hg2_int).integral_prod_left.const_mul _

/-- Angular Fourier multiplier theorem for `rieszSingularIntegral`: for $\alpha \in (0, 2)$ and
$g \in C^2(\mathbb{R})$ with $g, g'' \in L^1(\mathbb{R})$,
$\mathcal{F}[\partial^\alpha g / \partial |x|^\alpha](k) = -|k|^\alpha \mathcal{F}[g](k)$. -/
theorem angularFourier_rieszSingularIntegral {α : ℝ} (hα : α ∈ Ioo 0 2) {g : ℝ → ℝ}
    (hg_cd : ContDiff ℝ 2 g) (hg_int : Integrable g volume)
    (hg2_int : Integrable (iteratedDeriv 2 g) volume) (k : ℝ) :
    angularFourier (fun x ↦ (rieszSingularIntegral α g x : ℂ)) k =
      -((|k| ^ α : ℝ) : ℂ) * angularFourier (fun x ↦ (g x : ℂ)) k := by
  let c : ℝ := Real.Gamma (1 + α) / Real.pi * Real.sin (α * Real.pi / 2)
  have hjoint := integrable_rieszSingularIntegrand hα hg_cd hg_int hg2_int
  let H : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (-(Complex.I * (k : ℂ) * (p.1 : ℂ))) *
    (((g (p.1 - p.2) - 2 * g p.1 + g (p.1 + p.2)) / p.2 ^ (1 + α) : ℝ) : ℂ)
  have hH_int : Integrable H (volume.prod (volume.restrict (Ioi 0))) :=
    hjoint.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hjoint.aestronglyMeasurable))
      (ae_of_all _ fun p ↦ by
        dsimp only [H]
        rw [norm_mul, show -(Complex.I * (k : ℂ) * (p.1 : ℂ)) =
          ((-(k * p.1) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs])
  have hlhs : angularFourier (fun x ↦ (rieszSingularIntegral α g x : ℂ)) k =
      (c : ℂ) * ∫ x : ℝ, ∫ z in Ioi (0 : ℝ), H (x, z) := by
    rw [angularFourier_def, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [H]
    rw [rieszSingularIntegral_def,
      show Real.Gamma (1 + α) / Real.pi * Real.sin (α * Real.pi / 2) = c from rfl,
      Complex.ofReal_mul, mul_left_comm _ (c : ℂ) _, ← integral_complex_ofReal,
      ← integral_const_mul]
  rw [hlhs, integral_integral_swap hH_int]
  let gC : ℝ → ℂ := fun y ↦ (g y : ℂ)
  have hgC_int : Integrable gC volume := Complex.ofRealCLM.integrable_comp hg_int
  have hF_int : ∀ b : ℝ, Integrable (fun x : ℝ ↦
      Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) * gC (x + b)) volume := fun b ↦
    (hg_int.comp_add_right b).norm.mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        (hgC_int.comp_add_right b).aestronglyMeasurable) (ae_of_all _ fun x ↦ by
        dsimp only [gC]
        rw [norm_mul, show -(Complex.I * (k : ℂ) * (x : ℂ)) =
          ((-(k * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs])
  have hshift : ∀ b : ℝ, (∫ x : ℝ,
      Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) * gC (x + b)) =
      Complex.exp (Complex.I * (k : ℂ) * (b : ℂ)) * angularFourier gC k := fun b ↦ by
    have htr : (∫ x : ℝ, Complex.exp (-(Complex.I * (k : ℂ) * ((x + b : ℝ) : ℂ))) * gC (x + b)) =
        angularFourier gC k := by
      rw [angularFourier_def]
      exact integral_add_right_eq_self
        (fun y : ℝ ↦ Complex.exp (-(Complex.I * (k : ℂ) * (y : ℂ))) * gC y) b
    rw [← htr, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [← mul_assoc, ← Complex.exp_add]
    congr 1; congr 1; push_cast; ring
  have hinner : ∀ z ∈ Ioi (0 : ℝ), (∫ x : ℝ, H (x, z)) =
      (((-2 * ((1 - Real.cos (k * z)) / z ^ (1 + α))) : ℝ) : ℂ) * angularFourier gC k :=
    fun z _ ↦ by
      let F₁ : ℝ → ℂ := fun x ↦ Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) * gC (x + (-z))
      let F₂ : ℝ → ℂ := fun x ↦ (-2 : ℂ) *
        (Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) * gC (x + 0))
      let F₃ : ℝ → ℂ := fun x ↦ Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) * gC (x + z)
      have hrew : (fun x : ℝ ↦ H (x, z)) = fun x : ℝ ↦ (((z ^ (1 + α))⁻¹ : ℝ) : ℂ) *
          ((F₁ + F₂) x + F₃ x) := by
        ext x; dsimp only [H, gC, F₁, F₂, F₃, Pi.add_apply]
        rw [sub_eq_add_neg x z, add_zero, div_eq_mul_inv]; push_cast; ring
      rw [hrew, integral_const_mul,
        integral_add ((hF_int (-z)).add ((hF_int 0).const_mul (-2))) (hF_int z)]
      simp only [Pi.add_apply]
      rw [integral_add (hF_int (-z)) ((hF_int 0).const_mul (-2)),
        integral_const_mul, hshift (-z), hshift 0, hshift z]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, div_eq_mul_inv]
      push_cast
      have hcos : Complex.exp (Complex.I * (k : ℂ) * -(z : ℂ)) +
          Complex.exp (Complex.I * (k : ℂ) * (z : ℂ)) = 2 * Complex.cos ((k : ℂ) * (z : ℂ)) := by
        rw [Complex.cos,
          show Complex.I * (k : ℂ) * -(z : ℂ) = -((k : ℂ) * (z : ℂ)) * Complex.I by ring,
          show Complex.I * (k : ℂ) * (z : ℂ) = ((k : ℂ) * (z : ℂ)) * Complex.I by ring]
        ring
      linear_combination ((z ^ (1 + α) : ℝ) : ℂ)⁻¹ * angularFourier gC k * hcos
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_mul_const]
  have hcos_int : (∫ z in Ioi (0 : ℝ),
      (((-2 * ((1 - Real.cos (k * z)) / z ^ (1 + α))) : ℝ) : ℂ)) =
      ((-2 * (|k| ^ α * (Real.pi / (2 * Real.Gamma (1 + α) * Real.sin (α * Real.pi / 2)))) : ℝ) :
        ℂ) := by
    rw [integral_complex_ofReal, integral_const_mul]; congr 2
    have htau := TauCeti.integral_Ioi_rpow_neg_mul_one_sub_cos hα.1 hα.2 k
    rw [add_comm α 1, mul_comm Real.pi α] at htau; rw [← htau]
    refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
    rw [add_comm 1 α, Real.rpow_neg hz.le, div_eq_mul_inv, mul_comm]
  rw [hcos_int, ← mul_assoc]; congr 1
  have hG : Real.Gamma (1 + α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [hα.1])).ne'
  have hsin : Real.sin (α * Real.pi / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [hα.1, Real.pi_pos])
      (by nlinarith [hα.2, Real.pi_pos])).ne'
  dsimp only [c]; rw [← Complex.ofReal_mul, ← Complex.ofReal_neg]
  congr 1; field_simp [hG, hsin, Real.pi_pos.ne']

end RieszSingular

end Papers.arxiv_2503_13096
