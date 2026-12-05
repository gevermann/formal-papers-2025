module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dušan Oberta, "On the existence of
   solutions of fractional differential equations in Banach spaces", arXiv:2511.01944v1,
   https://arxiv.org/abs/2511.01944v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HilferFractional.HilferDerivative
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Order.ProjIcc

import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Fractional Calculus for Abstract Functions and Caputo–Volterra Equivalence

Formalizes Sections 2.1–2.4 of Dušan Oberta, *On the existence of solutions of fractional
differential equations in Banach spaces* (`arXiv:2511.01944v1`), under standard Lean axioms on a
general real normed or Banach space $E$: strong interval derivatives on $[a, b]$ and Bochner
fundamental theorems of calculus; unital Riemann–Liouville fractional integrals $J^\alpha_a$ on
$L^1([a, b], E)$ and $C([a, b], E)$ with Tonelli–Fubini $L^1$ boundedness, continuity preservation,
and fractional semigroup/commutativity laws; Riemann–Liouville and Caputo fractional interval
derivatives ${}^{RL}D^\alpha_a$, ${}^C D^\alpha_a$ with left-inversion and $C^1$ representation;
and the equivalence between the Caputo fractional initial value problem and the associated Volterra
integral equation on $C([a, b], E)$.

## Main declarations

- `Papers.«arxiv-2511.01944».intervalDeriv`,
  `Papers.«arxiv-2511.01944».integrableOn_norm_and_norm_setIntegral_Icc_le`,
  `Papers.«arxiv-2511.01944».hasDerivWithinAt_setIntegral_Icc`,
  `Papers.«arxiv-2511.01944».intervalDeriv_setIntegral_Icc`,
  `Papers.«arxiv-2511.01944».integral_intervalDeriv_eq_sub`: strong interval derivative, Bochner
  norm bound, and fundamental theorems of calculus on $[a, b]$.
- `Papers.«arxiv-2511.01944».UnitalRLIntegrable`, `Papers.«arxiv-2511.01944».rlIntegralMap`,
  `Papers.«arxiv-2511.01944».ae_unitalRLIntegrable_and_integrableOn`,
  `Papers.«arxiv-2511.01944».continuousOn_unitalRiemannLiouvilleIntegral`,
  `Papers.«arxiv-2511.01944».ae_unitalRiemannLiouvilleIntegral_comp`,
  `Papers.«arxiv-2511.01944».unitalRiemannLiouvilleIntegral_comp_of_continuousOn`,
  `Papers.«arxiv-2511.01944».unitalRiemannLiouvilleIntegral_comp_of_one_le_add`: unital
  Riemann–Liouville integrability, continuous-map operator, $L^1$ mapping, and semigroup laws.
- `Papers.«arxiv-2511.01944».rlIntervalDeriv`, `Papers.«arxiv-2511.01944».HasRLIntervalDerivOn`,
  `Papers.«arxiv-2511.01944».rlIntervalDeriv_comp_unitalRiemannLiouvilleIntegral_one`,
  `Papers.«arxiv-2511.01944».rlIntervalDeriv_unitalRiemannLiouvilleIntegral`,
  `Papers.«arxiv-2511.01944».caputoIntervalDeriv`,
  `Papers.«arxiv-2511.01944».HasCaputoIntervalDerivOn`,
  `Papers.«arxiv-2511.01944».caputoIntervalDeriv_eq_unitalRL_intervalDeriv`: Riemann–Liouville and
  Caputo fractional interval derivatives, inversion theorems, and $C^1$ representation.
- `Papers.«arxiv-2511.01944».IsCaputoIVPSolution`, `Papers.«arxiv-2511.01944».IsVolterraSolution`,
  `Papers.«arxiv-2511.01944».isCaputoIVPSolution_iff_isVolterraSolution`,
  `Papers.«arxiv-2511.01944».isCaputoIVPSolution_iff_volterra_of_continuousOn`,
  `Papers.«arxiv-2511.01944».isCaputoIVPSolution_iff_volterra_of_continuous`: Caputo initial value
  problem, Volterra integral equation, and their equivalence on $C([a, b], E)$.

## Source correspondence

* `main.tex` (`\label{sec_02}`, Sections 2.1–2.4):
  - `\label{eq_02_01}`: `intervalDeriv`, `intervalDeriv_def`,
    `intervalDeriv_eq_of_hasDerivWithinAt`, `hasDerivWithinAt_Icc_iff_tendsto_norm_sub`.
  - `\label{thm_01}`: `integrableOn_norm_and_norm_setIntegral_Icc_le`,
    `integrableOn_norm_and_norm_setIntegral_Ioo_le`, `unitalRLIntegrable_norm_and_norm_le`.
  - `\label{thm_02}`: `hasDerivWithinAt_setIntegral_Icc`,
    `hasDerivWithinAt_unitalRiemannLiouvilleIntegral_one`, `intervalDeriv_setIntegral_Icc`,
    `intervalDeriv_unitalRiemannLiouvilleIntegral_one`,
    `intervalDeriv_setIntegral_Icc_continuousMap`.
  - `\label{thm_03}`: `integral_intervalDeriv_eq_sub`.
  - `\label{def_01}` & `\label{rem_01}`: `UnitalRLIntegrable`, `rlIntegralMap`,
    `unitalRiemannLiouvilleIntegral_one_eq_setIntegral_Icc`,
    `tendsto_unitalRiemannLiouvilleIntegral_nhdsGT`.
  - Theorem 4 (line 201): `ae_unitalRLIntegrable_and_integrableOn`.
  - `\label{thm_05}`: `continuousOn_unitalRiemannLiouvilleIntegral`.
  - `\label{thm_06}` (`\label{eq_02_02}`): `ae_unitalRiemannLiouvilleIntegral_comp`,
    `unitalRiemannLiouvilleIntegral_comp_of_continuousOn`, `rlIntegralMap_comp`,
    `unitalRiemannLiouvilleIntegral_comp_of_one_le_add`.
  - `\label{def_02}`: `rlIntervalDeriv`, `HasRLIntervalDerivOn`, `rlIntervalDeriv_one`.
  - `\label{thm_07}`: `hasRLIntervalDerivOn_unitalRiemannLiouvilleIntegral_one`,
    `hasRLIntervalDerivOn_rlIntervalDeriv_unitalRiemannLiouvilleIntegral_one`,
    `rlIntervalDeriv_comp_unitalRiemannLiouvilleIntegral_one`.
  - `\label{thm_08}`: `hasRLIntervalDerivOn_unitalRiemannLiouvilleIntegral`,
    `rlIntervalDeriv_unitalRiemannLiouvilleIntegral`.
  - `\label{def_03}` & `\label{eq_02_05}`: `caputoIntervalDeriv`, `HasCaputoIntervalDerivOn`,
    `hasCaputoIntervalDerivOn_of_contDiffOn`, `caputoIntervalDeriv_eq_unitalRL_intervalDeriv`.
  - `\label{eq_02_06}` & `\label{thm_09}` (`\label{eq_02_07}`): `IsCaputoIVPSolution`,
    `IsVolterraSolution`, `isCaputoIVPSolution_iff_isVolterraSolution`,
    `isCaputoIVPSolution_iff_volterra_of_continuousOn`,
    `isCaputoIVPSolution_iff_volterra_of_continuous`, `exists_isCaputoIVPSolution_const`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2511_01944

/-! ### Section 2.1 & 2.2: Interval Strong Derivative and Bochner Integrals -/

section IntervalDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Strong derivative of an abstract function $f : \mathbb{R} \to E$ within the compact interval
$[a, b]$ at $t \in \mathbb{R}$. -/
noncomputable def intervalDeriv (a b : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  derivWithin f (Icc a b) t

/-- Definitional unfolding of `intervalDeriv`. -/
lemma intervalDeriv_def (a b : ℝ) (f : ℝ → E) (t : ℝ) :
    intervalDeriv a b f t = derivWithin f (Icc a b) t := by rfl

/-- On a non-degenerate interval $[a, b]$ ($a < b$), `HasDerivWithinAt` uniquely determines
`intervalDeriv`. -/
theorem intervalDeriv_eq_of_hasDerivWithinAt {a b t : ℝ} {f : ℝ → E} {d : E}
    (hab : a < b) (ht : t ∈ Icc a b) (hd : HasDerivWithinAt f d (Icc a b) t) :
    intervalDeriv a b f t = d :=
  hd.derivWithin (uniqueDiffOn_Icc hab t ht)

/-- If $f$ is differentiable within $[a, b]$ at $t$, it has derivative `intervalDeriv a b f t`
within $[a, b]$ at $t$. -/
theorem hasDerivWithinAt_intervalDeriv {a b t : ℝ} {f : ℝ → E}
    (hdiff : DifferentiableWithinAt ℝ f (Icc a b) t) :
    HasDerivWithinAt f (intervalDeriv a b f t) (Icc a b) t :=
  hdiff.hasDerivWithinAt

/-- Difference-quotient norm-limit characterization of `HasDerivWithinAt` on $[a, b]$:
$d$ is the strong derivative of $f$ within $[a, b]$ at $t_0$ if and only if
$\|(s - t_0)^{-1}(f(s) - f(t_0)) - d\| \to 0$ as $s \to t_0$ within $[a, b] \setminus \{t_0\}$. -/
theorem hasDerivWithinAt_Icc_iff_tendsto_norm_sub {a b t₀ : ℝ} {f : ℝ → E} {d : E} :
    HasDerivWithinAt f d (Icc a b) t₀ ↔
      Tendsto (fun s ↦ ‖(s - t₀)⁻¹ • (f s - f t₀) - d‖) (𝓝[Icc a b \ {t₀}] t₀) (𝓝 0) := by
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  simp only [slope_def_module]

/-- `intervalDeriv` depends only on the values of $f$ on $[a, b]$. -/
theorem intervalDeriv_congr {a b t : ℝ} {f g : ℝ → E}
    (hfg : EqOn f g (Icc a b)) (ht : t ∈ Icc a b) :
    intervalDeriv a b f t = intervalDeriv a b g t :=
  derivWithin_congr hfg (hfg ht)

/-- Evaluating `intervalDeriv` on `Set.IccExtend` of $x \mapsto f(x)$ recovers `intervalDeriv a b f`
at every $t \in [a, b]$. -/
@[simp] theorem intervalDeriv_iccExtend {a b t : ℝ} (hab : a ≤ b) (f : ℝ → E) (ht : t ∈ Icc a b) :
    intervalDeriv a b (IccExtend hab (fun x : Icc a b ↦ f x.1)) t = intervalDeriv a b f t :=
  intervalDeriv_congr (fun s hs ↦ IccExtend_of_mem (x := s) hab (fun x : Icc a b ↦ f x.1) hs) ht

/-- Restricting the right endpoint of $[a, b]$ to $c \in (a, b]$ preserves `intervalDeriv` on
$[a, c]$ whenever $f$ is differentiable within $[a, b]$. -/
theorem intervalDeriv_mono_right {a c b t : ℝ} {f : ℝ → E}
    (hac : a < c) (hcb : c ≤ b) (ht : t ∈ Icc a c)
    (hdiff : DifferentiableWithinAt ℝ f (Icc a b) t) :
    intervalDeriv a c f t = intervalDeriv a b f t :=
  intervalDeriv_eq_of_hasDerivWithinAt hac ht
    (hdiff.hasDerivWithinAt.mono (Icc_subset_Icc_right hcb))

/-- Bochner norm integrability and triangle inequality on $[a, b]$: if $f \in L^1([a, b], E)$,
then $t \mapsto \|f(t)\| \in L^1([a, b], \mathbb{R})$ and
$\|\int_{[a, b]} f(t)\,\mathrm{d}t\| \le \int_{[a, b]} \|f(t)\|\,\mathrm{d}t$. -/
theorem integrableOn_norm_and_norm_setIntegral_Icc_le {a b : ℝ} {f : ℝ → E}
    (hf : IntegrableOn f (Icc a b)) :
    IntegrableOn (fun t ↦ ‖f t‖) (Icc a b) ∧
      ‖∫ t in Icc a b, f t‖ ≤ ∫ t in Icc a b, ‖f t‖ :=
  ⟨hf.norm, norm_integral_le_integral_norm f⟩

/-- Open-interval counterpart of `integrableOn_norm_and_norm_setIntegral_Icc_le` on $(a, b)$. -/
theorem integrableOn_norm_and_norm_setIntegral_Ioo_le {a b : ℝ} {f : ℝ → E}
    (hf : IntegrableOn f (Ioo a b)) :
    IntegrableOn (fun t ↦ ‖f t‖) (Ioo a b) ∧
      ‖∫ t in Ioo a b, f t‖ ≤ ∫ t in Ioo a b, ‖f t‖ :=
  ⟨hf.norm, norm_integral_le_integral_norm f⟩

end IntervalDeriv

section BochnerFTC

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Differentiation of the indefinite Bochner integral on $[a, b]$: for $f : \mathbb{R} \to E$
continuous on $[a, b]$ and every $t \in [a, b]$ (including the endpoints $a$ and $b$),
$s \mapsto \int_{[a, s]} f(\tau)\,\mathrm{d}\tau$ has strong derivative $f(t)$ within $[a, b]$
at $t$. -/
theorem hasDerivWithinAt_setIntegral_Icc {a b t : ℝ} {f : ℝ → E}
    (hf : ContinuousOn f (Icc a b)) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun s ↦ ∫ τ in Icc a s, f τ) (f t) (Icc a b) t := by
  have hab : a ≤ b := ht.1.trans ht.2
  let g : Icc a b → E := fun x ↦ f x.1
  let fext : ℝ → E := IccExtend hab g
  have hfext : Continuous fext :=
    continuous_IccExtend_iff.mpr (hf.comp_continuous continuous_subtype_val fun x ↦ x.2)
  have hderiv : HasDerivWithinAt (fun s ↦ ∫ τ in a..s, fext τ) (fext t) (Icc a b) t :=
    (hfext.integral_hasStrictDerivAt a t).hasDerivAt.hasDerivWithinAt
  have heq : ∀ s ∈ Icc a b, (∫ τ in Icc a s, f τ) = ∫ τ in a..s, fext τ := fun s hs ↦ by
    rw [intervalIntegral.integral_of_le hs.1, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Icc fun τ hτ ↦
      (IccExtend_of_mem hab g ⟨hτ.1, hτ.2.trans hs.2⟩).symm
  have hft : fext t = f t := IccExtend_of_mem hab g ht
  rw [← hft]
  exact hderiv.congr heq (heq t ht)

/-- For $f : \mathbb{R} \to E$ continuous on $[a, b]$ and every $t \in [a, b]$, the order-$1$
unital Riemann–Liouville integral $J^1_a f$ has strong derivative $f(t)$ within $[a, b]$ at $t$. -/
theorem hasDerivWithinAt_unitalRiemannLiouvilleIntegral_one {a b t : ℝ} {f : ℝ → E}
    (hf : ContinuousOn f (Icc a b)) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (unitalRiemannLiouvilleIntegral 1 a f) (f t) (Icc a b) t := by
  have hfun : unitalRiemannLiouvilleIntegral 1 a f = fun s ↦ ∫ τ in Icc a s, f τ := by
    ext s
    rw [unitalRiemannLiouvilleIntegral_of_pos one_pos, riemannLiouvilleIntegral_one,
      integral_Icc_eq_integral_Ioo]
  rw [hfun]
  exact hasDerivWithinAt_setIntegral_Icc hf ht

/-- Strong interval derivative of the indefinite Bochner integral on $[a, b]$: for $a < b$,
$f$ continuous on $[a, b]$, and every $t \in [a, b]$,
$D^1\bigl(s \mapsto \int_{[a, s]} f(\tau)\,\mathrm{d}\tau\bigr)(t) = f(t)$. -/
theorem intervalDeriv_setIntegral_Icc {a b t : ℝ} {f : ℝ → E}
    (hab : a < b) (hf : ContinuousOn f (Icc a b)) (ht : t ∈ Icc a b) :
    intervalDeriv a b (fun s ↦ ∫ τ in Icc a s, f τ) t = f t :=
  intervalDeriv_eq_of_hasDerivWithinAt hab ht (hasDerivWithinAt_setIntegral_Icc hf ht)

/-- Strong interval derivative of the order-$1$ unital Riemann–Liouville integral on $[a, b]$:
for $a < b$, $f$ continuous on $[a, b]$, and every $t \in [a, b]$,
$D^1(J^1_a f)(t) = f(t)$. -/
theorem intervalDeriv_unitalRiemannLiouvilleIntegral_one {a b t : ℝ} {f : ℝ → E}
    (hab : a < b) (hf : ContinuousOn f (Icc a b)) (ht : t ∈ Icc a b) :
    intervalDeriv a b (unitalRiemannLiouvilleIntegral 1 a f) t = f t :=
  intervalDeriv_eq_of_hasDerivWithinAt hab ht
    (hasDerivWithinAt_unitalRiemannLiouvilleIntegral_one hf ht)

/-- Bundled `C(Set.Icc a b, E)` version of `intervalDeriv_setIntegral_Icc`: for $a < b$,
$u \in C([a, b], E)$, and every $t \in [a, b]$, differentiating the indefinite Bochner integral of
`Set.IccExtend hab.le u` within $[a, b]$ recovers $u(t)$. -/
theorem intervalDeriv_setIntegral_Icc_continuousMap {a b : ℝ} (hab : a < b)
    (u : C(Icc a b, E)) (t : Icc a b) :
    intervalDeriv a b (fun s ↦ ∫ τ in Icc a s, IccExtend hab.le u τ) t.1 = u t := by
  have hcont : ContinuousOn (IccExtend hab.le u) (Icc a b) :=
    (Continuous.Icc_extend' (h := hab.le) u.continuous).continuousOn
  have h := intervalDeriv_setIntegral_Icc hab hcont t.2
  rwa [IccExtend_val hab.le u t] at h

/-- Fundamental theorem of calculus for continuously differentiable abstract functions on $[a, b]$:
if $a \le b$, $f$ is differentiable within $[a, b]$ on $[a, b]$, and `intervalDeriv a b f` is
continuous on $[a, b]$, then $\int_{[a, b]} D^1 f(t)\,\mathrm{d}t = f(b) - f(a)$. -/
theorem integral_intervalDeriv_eq_sub {a b : ℝ} {f : ℝ → E}
    (hab : a ≤ b) (hdiff : DifferentiableOn ℝ f (Icc a b))
    (hcont : ContinuousOn (intervalDeriv a b f) (Icc a b)) :
    ∫ t in Icc a b, intervalDeriv a b f t = f b - f a := by
  rcases hab.eq_or_lt with rfl | hlt
  · rw [integral_Icc_eq_integral_Ioo, Ioo_self, setIntegral_empty, sub_self]
  · have hderiv : ∀ t ∈ Ioo a b, HasDerivAt f (intervalDeriv a b f t) t := fun t ht ↦
      ((hdiff t (Ioo_subset_Icc_self ht)).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hint : IntervalIntegrable (intervalDeriv a b f) volume a b :=
      hcont.intervalIntegrable_of_Icc hab
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hdiff.continuousOn hderiv hint

end BochnerFTC

/-! ### Section 2.3: Unital Riemann–Liouville Fractional Integral and Semigroup Laws -/

section FractionalIntegralBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrability guard for `MeasureTheory.unitalRiemannLiouvilleIntegral`: either $\alpha = 0$
(the identity operator) or `MeasureTheory.RiemannLiouvilleIntegrable α a f t` holds. -/
def UnitalRLIntegrable (α a : ℝ) (f : ℝ → E) (t : ℝ) : Prop :=
  α = 0 ∨ RiemannLiouvilleIntegrable α a f t

/-- Definitional unfolding of `UnitalRLIntegrable`. -/
lemma unitalRLIntegrable_def (α a : ℝ) (f : ℝ → E) (t : ℝ) :
    UnitalRLIntegrable α a f t = (α = 0 ∨ RiemannLiouvilleIntegrable α a f t) := by rfl

@[simp, grind =]
theorem unitalRLIntegrable_iff {α a : ℝ} {f : ℝ → E} {t : ℝ} :
    UnitalRLIntegrable α a f t ↔ α = 0 ∨ RiemannLiouvilleIntegrable α a f t := by rfl

/-- Every function satisfies `UnitalRLIntegrable` at order `0`. -/
theorem unitalRLIntegrable_zero_left (a : ℝ) (f : ℝ → E) (t : ℝ) :
    UnitalRLIntegrable 0 a f t := Or.inl rfl

theorem unitalRLIntegrable_of_ne_zero {α a : ℝ} {f : ℝ → E} {t : ℝ} (hα : α ≠ 0) :
    UnitalRLIntegrable α a f t ↔ RiemannLiouvilleIntegrable α a f t := by
  simp [hα]

theorem unitalRLIntegrable_of_le {α a t : ℝ} (ht : t ≤ a) (f : ℝ → E) :
    UnitalRLIntegrable α a f t :=
  Or.inr (riemannLiouvilleIntegrable_of_le ht f)

/-- Every function continuous on $[a, t]$ satisfies `UnitalRLIntegrable α a f t` for
$\alpha \ge 0$. -/
theorem ContinuousOn.unitalRLIntegrable {α a t : ℝ} {f : ℝ → E}
    (hα : 0 ≤ α) (hf : ContinuousOn f (Icc a t)) :
    UnitalRLIntegrable α a f t := by
  rcases hα.eq_or_lt with rfl | hpos
  · exact Or.inl rfl
  · exact Or.inr (ContinuousOn.riemannLiouvilleIntegrable hpos hf)

/-- At order $\alpha = 1$, `MeasureTheory.unitalRiemannLiouvilleIntegral` coincides with the
Bochner integral $\int_{[a, t]} f(s)\,\mathrm{d}s$. -/
theorem unitalRiemannLiouvilleIntegral_one_eq_setIntegral_Icc (a : ℝ) (f : ℝ → E) (t : ℝ) :
    unitalRiemannLiouvilleIntegral 1 a f t = ∫ s in Icc a t, f s := by
  rw [unitalRiemannLiouvilleIntegral_of_pos one_pos, riemannLiouvilleIntegral_one,
    integral_Icc_eq_integral_Ioo]

/-- Pointwise norm integrability and Bochner norm inequality for the unital Riemann–Liouville
fractional integral: for $\alpha \ge 0$ and `UnitalRLIntegrable α a f t`,
$s \mapsto \|f(s)\|$ is unital Riemann–Liouville integrable at $t$ and
$\|J^\alpha_a f(t)\| \le J^\alpha_a(\|f(\cdot)\|)(t)$. -/
theorem unitalRLIntegrable_norm_and_norm_le {α a t : ℝ} {f : ℝ → E}
    (hα : 0 ≤ α) (hf : UnitalRLIntegrable α a f t) :
    UnitalRLIntegrable α a (fun s ↦ ‖f s‖) t ∧
      ‖unitalRiemannLiouvilleIntegral α a f t‖ ≤
        unitalRiemannLiouvilleIntegral α a (fun s ↦ ‖f s‖) t := by
  rcases hα.eq_or_lt with rfl | hpos
  · simp [unitalRiemannLiouvilleIntegral_zero_order]
  · have hf' : RiemannLiouvilleIntegrable α a f t :=
      (unitalRLIntegrable_of_ne_zero hpos.ne').mp hf
    have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hpos
    have hker : ∀ s ∈ Ioo a t,
        ‖((t - s) ^ (α - 1) / Real.Gamma α) • f s‖ =
          ((t - s) ^ (α - 1) / Real.Gamma α) • ‖f s‖ := fun s hs ↦ by
      rw [norm_smul, Real.norm_eq_abs, smul_eq_mul, abs_div,
        abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _), abs_of_pos hG]
    have hni : RiemannLiouvilleIntegrable α a (fun s ↦ ‖f s‖) t :=
      hf'.norm.congr (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs using hker s hs)
    refine ⟨Or.inr hni, ?_⟩
    rw [unitalRiemannLiouvilleIntegral_of_pos hpos, unitalRiemannLiouvilleIntegral_of_pos hpos,
      riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
    exact (norm_integral_le_integral_norm _).trans_eq
      (setIntegral_congr_fun measurableSet_Ioo hker)

/-- `unitalRiemannLiouvilleIntegral` depends only on the values of $f$ on $[a, b]$ when evaluated
at $t \in [a, b]$. -/
theorem unitalRiemannLiouvilleIntegral_congr_Icc {α a b t : ℝ} {f g : ℝ → E}
    (hfg : EqOn f g (Icc a b)) (ht : t ∈ Icc a b) :
    unitalRiemannLiouvilleIntegral α a f t = unitalRiemannLiouvilleIntegral α a g t := by
  by_cases hα : α = 0
  · subst hα
    simpa [unitalRiemannLiouvilleIntegral_zero_order] using hfg ht
  · rw [unitalRiemannLiouvilleIntegral_of_ne_zero hα, unitalRiemannLiouvilleIntegral_of_ne_zero hα]
    exact riemannLiouvilleIntegral_congr fun s hs ↦ hfg ⟨hs.1.le, hs.2.le.trans ht.2⟩

/-- Continuity preservation for the unital Riemann–Liouville fractional integral: for
$\alpha \ge 0$, $a \le b$, and $f$ continuous on $[a, b]$, $J^\alpha_a f$ is continuous on
$[a, b]$. -/
theorem continuousOn_unitalRiemannLiouvilleIntegral {α a b : ℝ} {f : ℝ → E}
    (hab : a ≤ b) (hα : 0 ≤ α) (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (unitalRiemannLiouvilleIntegral α a f) (Icc a b) := by
  rcases hα.eq_or_lt with rfl | hpos
  · rwa [unitalRiemannLiouvilleIntegral_zero_order_fun]
  · rw [show unitalRiemannLiouvilleIntegral α a f = riemannLiouvilleIntegral α a f from
      funext fun t ↦ unitalRiemannLiouvilleIntegral_of_pos hpos a f t]
    exact continuousOn_riemannLiouvilleIntegral hpos hab hf

/-- Right-hand limit of $J^\alpha_a f$ at the initial point $a$: for $\alpha > 0$, $a < b$, and
$f$ continuous on $[a, b]$, $J^\alpha_a f(t) \to J^\alpha_a f(a) = 0$ as $t \to a^+$. -/
theorem tendsto_unitalRiemannLiouvilleIntegral_nhdsGT {α a b : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    Tendsto (unitalRiemannLiouvilleIntegral α a f) (𝓝[>] a)
      (𝓝 (unitalRiemannLiouvilleIntegral α a f a)) := by
  have hcont := continuousOn_unitalRiemannLiouvilleIntegral hab.le hα.le hf
  have hle : 𝓝[>] a ≤ 𝓝[Icc a b] a :=
    nhdsWithin_le_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT hab) Ioc_subset_Icc_self)
  exact (hcont a (left_mem_Icc.mpr hab.le)).mono_left hle

/-- Bundled continuous-map operator $J^\alpha_a : C([a, b], E) \to C([a, b], E)$ for $a \le b$ and
$\alpha \ge 0$. -/
noncomputable def rlIntegralMap (α a b : ℝ) (hab : a ≤ b) (hα : 0 ≤ α)
    (u : C(Icc a b, E)) : C(Icc a b, E) where
  toFun t := unitalRiemannLiouvilleIntegral α a (IccExtend hab u) t.1
  continuous_toFun := by
    refine (continuousOn_unitalRiemannLiouvilleIntegral hab hα
      (Continuous.Icc_extend' (h := hab) u.continuous).continuousOn).comp_continuous
      continuous_subtype_val fun t ↦ t.2

/-- Definitional unfolding of `rlIntegralMap`. -/
lemma rlIntegralMap_def (α a b : ℝ) (hab : a ≤ b) (hα : 0 ≤ α) (u : C(Icc a b, E)) :
    (rlIntegralMap α a b hab hα u : Icc a b → E) =
      fun t ↦ unitalRiemannLiouvilleIntegral α a (IccExtend hab u) t.1 := by rfl

@[simp, grind =]
theorem rlIntegralMap_apply (α a b : ℝ) (hab : a ≤ b) (hα : 0 ≤ α)
    (u : C(Icc a b, E)) (t : Icc a b) :
    rlIntegralMap α a b hab hα u t =
      unitalRiemannLiouvilleIntegral α a (IccExtend hab u) t.1 := by rfl

@[simp, grind =]
theorem rlIntegralMap_zero_order (a b : ℝ) (hab : a ≤ b) (u : C(Icc a b, E)) :
    rlIntegralMap 0 a b hab le_rfl u = u := by
  ext t; simp [unitalRiemannLiouvilleIntegral_zero_order]

private noncomputable def rlProdKernel (α : ℝ) (f : ℝ → E) (p : ℝ × ℝ) : E :=
  {q : ℝ × ℝ | q.2 < q.1}.indicator (fun q ↦ ((q.1 - q.2) ^ (α - 1) / Real.Gamma α) • f q.2) p

private lemma aestronglyMeasurable_rlProdKernel {α a b : ℝ} {f : ℝ → E}
    (hf : IntegrableOn f (Ioo a b)) :
    AEStronglyMeasurable (rlProdKernel α f)
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b))) := by
  refine AEStronglyMeasurable.indicator ?_ (isOpen_lt continuous_snd continuous_fst).measurableSet
  exact ((((measurable_fst.sub measurable_snd).pow_const _).div_const _).aestronglyMeasurable).smul
    hf.aestronglyMeasurable.comp_snd

private lemma integrable_indicator_of_subset {F : Type*} [NormedAddCommGroup F]
    {s t : Set ℝ} {k g : ℝ → F}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t)
    (hg : IntegrableOn g s) (heq : ∀ x ∈ t, k x = s.indicator g x) :
    Integrable k (volume.restrict t) := by
  have hi : Integrable (s.indicator g) (volume.restrict t) := by
    rwa [integrable_indicator_iff hs, IntegrableOn, Measure.restrict_restrict_of_subset hst]
  exact hi.congr (by filter_upwards [ae_restrict_mem ht] with x hx using (heq x hx).symm)

private lemma setIntegral_indicator_of_subset {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {s t : Set ℝ} {k : ℝ → F} (g : ℝ → F)
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t)
    (heq : ∀ x ∈ t, k x = s.indicator g x) :
    (∫ x in t, k x) = ∫ x in s, g x := by
  rw [setIntegral_congr_fun ht heq, integral_indicator hs,
    Measure.restrict_restrict_of_subset hst]

private lemma riemannLiouvilleIntegrable_of_one_le {α a b t : ℝ} {f : ℝ → E}
    (hα : 1 ≤ α) (hf : IntegrableOn f (Icc a b)) (ht : t ∈ Icc a b) :
    RiemannLiouvilleIntegrable α a f t := by
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · exact riemannLiouvilleIntegrable_of_le le_rfl f
  · have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by linarith)
    have hf_at : IntegrableOn f (Ioo a t) :=
      hf.mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
    have hm : AEStronglyMeasurable (fun s ↦ ((t - s) ^ (α - 1) / Real.Gamma α) • f s)
        (volume.restrict (Ioo a t)) :=
      (((measurable_const.sub measurable_id).pow_const _).div_const _).aestronglyMeasurable.smul
        hf_at.aestronglyMeasurable
    rw [riemannLiouvilleIntegrable_iff]
    refine (hf_at.norm.const_mul ((t - a) ^ (α - 1) / Real.Gamma α)).mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hts : 0 < t - s := sub_pos.mpr hs.2
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hts _),
      abs_of_pos hG]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow hts.le (by linarith [hs.1]) (by linarith)) hG.le)
      (norm_nonneg _)

private lemma integrableOn_rpow_sub_left_Ioo {α s b : ℝ} (hα : 0 < α) (hsb : s ≤ b) :
    IntegrableOn (fun t : ℝ ↦ (t - s) ^ (α - 1)) (Ioo s b) := by
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 (b - s) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h1 : IntervalIntegrable (fun t : ℝ ↦ (t - s) ^ (α - 1)) volume s b := by
    simpa [sub_self] using h0.comp_sub_right s
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hsb).mp h1

private lemma integral_rpow_sub_left_Ioo {α s b : ℝ} (hα : 0 < α) (hsb : s ≤ b) :
    (∫ t in Ioo s b, (t - s) ^ (α - 1)) = (b - s) ^ α / α := by
  rcases eq_or_lt_of_le hsb with rfl | hlt
  · simp [Real.zero_rpow hα.ne']
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hsb,
      intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ (α - 1)) s, sub_self,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα.ne', sub_zero]

private lemma integrable_rlProdKernel {α a b : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hf : IntegrableOn f (Ioo a b)) :
    Integrable (rlProdKernel α f)
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b))) := by
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  have hmeas : AEStronglyMeasurable (rlProdKernel α f) (μ.prod μ) :=
    aestronglyMeasurable_rlProdKernel hf
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hslice : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, rlProdKernel α f (t, s) =
      (Ioo s b).indicator (fun t ↦ ((t - s) ^ (α - 1) / Real.Gamma α) • f s) t := by
    intro s _ t ht
    by_cases hst : s < t
    · have hm : t ∈ Ioo s b := ⟨hst, ht.2⟩
      rw [indicator_of_mem hm]; simp [rlProdKernel, hst]
    · simp [rlProdKernel, hst]
  rw [integrable_prod_iff' hmeas]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact integrable_indicator_of_subset measurableSet_Ioo measurableSet_Ioo
      (Ioo_subset_Ioo_left hs.1.le)
      (((integrableOn_rpow_sub_left_Ioo hα hs.2.le).div_const _).smul_const (f s))
      (hslice s hs)
  · refine (hf.norm.const_mul ((b - a) ^ α / Real.Gamma (α + 1))).mono'
      hmeas.norm.prod_swap.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have heq : (∫ t, ‖rlProdKernel α f (t, s)‖ ∂μ) =
        ∫ t in Ioo s b, ((t - s) ^ (α - 1) / Real.Gamma α) * ‖f s‖ :=
      setIntegral_indicator_of_subset _ measurableSet_Ioo measurableSet_Ioo
        (Ioo_subset_Ioo_left hs.1.le) fun t ht ↦ by
          rw [hslice s hs t ht, norm_indicator_eq_indicator_norm]
          by_cases htm : t ∈ Ioo s b
          · rw [indicator_of_mem htm, indicator_of_mem htm, norm_smul, Real.norm_eq_abs, abs_div,
              abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr htm.1) _), abs_of_pos hG]
          · simp [indicator_of_notMem htm]
    rw [heq, integral_mul_const, integral_div, integral_rpow_sub_left_Ioo hα hs.2.le,
      div_div, ← Real.Gamma_add_one hα.ne']
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (sub_pos.mpr hs.2).le (by linarith [hs.1]) hα.le)
        (Real.Gamma_pos_of_pos (by linarith)).le)
      (norm_nonneg _)

/-- $L^1$ mapping theorem for the unital Riemann–Liouville fractional integral: on a real normed
space $E$, for $\alpha \ge 0$ and $f \in L^1([a, b], E)$, $J^\alpha_a f(t)$ is well-defined
(`UnitalRLIntegrable α a f t`) for almost every $t \in [a, b]$ and
$J^\alpha_a f \in L^1([a, b], E)$. -/
theorem ae_unitalRLIntegrable_and_integrableOn {α a b : ℝ} {f : ℝ → E}
    (hα : 0 ≤ α) (hf : IntegrableOn f (Icc a b)) :
    (∀ᵐ t ∂volume.restrict (Icc a b), UnitalRLIntegrable α a f t) ∧
      IntegrableOn (unitalRiemannLiouvilleIntegral α a f) (Icc a b) := by
  rcases hα.eq_or_lt with rfl | hpos
  · refine ⟨Eventually.of_forall fun _ ↦ Or.inl rfl, ?_⟩
    rwa [unitalRiemannLiouvilleIntegral_zero_order_fun]
  · have hf_oo : IntegrableOn f (Ioo a b) := hf.mono_set Ioo_subset_Icc_self
    let μ : Measure ℝ := volume.restrict (Ioo a b)
    have hK : Integrable (rlProdKernel α f) (μ.prod μ) := integrable_rlProdKernel hpos hf_oo
    have hslice_t : ∀ t ∈ Ioo a b, ∀ s ∈ Ioo a b, rlProdKernel α f (t, s) =
        (Ioo a t).indicator (fun s ↦ ((t - s) ^ (α - 1) / Real.Gamma α) • f s) s := by
      intro t _ s hs
      by_cases hst : s < t
      · have hm : s ∈ Ioo a t := ⟨hs.1, hst⟩
        rw [indicator_of_mem hm]; simp [rlProdKernel, hst]
      · simp [rlProdKernel, hst]
    rw [← restrict_Ioo_eq_restrict_Icc, IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo, hK.prod_right_ae] with t ht hint
      right
      have hint' : Integrable
          ((Ioo a t).indicator fun s ↦ ((t - s) ^ (α - 1) / Real.Gamma α) • f s) μ :=
        hint.congr (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs using hslice_t t ht s hs)
      rwa [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
        Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right ht.2.le)] at hint'
    · refine hK.integral_prod_left.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [setIntegral_indicator_of_subset _ measurableSet_Ioo measurableSet_Ioo
        (Ioo_subset_Ioo_right ht.2.le) (hslice_t t ht),
        ← riemannLiouvilleIntegral_def, ← unitalRiemannLiouvilleIntegral_of_pos hpos]

end FractionalIntegralBasic

section FractionalIntegralBanach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma integral_betaKernel_Ioo {α₁ α₂ s t : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hst : s < t) :
    (∫ τ in Ioo s t,
      ((t - τ) ^ (α₁ - 1) / Real.Gamma α₁) * ((τ - s) ^ (α₂ - 1) / Real.Gamma α₂)) =
      (t - s) ^ (α₁ + α₂ - 1) / Real.Gamma (α₁ + α₂) := by
  have hG₂ : 0 < Real.Gamma α₂ := Real.Gamma_pos_of_pos hα₂
  have hpull : (∫ τ in Ioo s t,
      ((t - τ) ^ (α₁ - 1) / Real.Gamma α₁) * ((τ - s) ^ (α₂ - 1) / Real.Gamma α₂)) =
      (Real.Gamma α₂)⁻¹ * riemannLiouvilleIntegral α₁ s (fun τ ↦ (τ - s) ^ (α₂ - 1)) t := by
    rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
    rw [smul_eq_mul]; ring
  rw [hpull, riemannLiouvilleIntegral_sub_rpow hα₁ (by linarith) hst,
    show α₂ - 1 + 1 = α₂ by ring, show α₁ + (α₂ - 1) + 1 = α₁ + α₂ by ring,
    show α₁ + (α₂ - 1) = α₁ + α₂ - 1 by ring]
  field_simp [hG₂.ne']

private lemma integrableOn_betaKernel_Ioo {α₁ α₂ s t : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hst : s < t) :
    IntegrableOn
      (fun τ ↦ ((t - τ) ^ (α₁ - 1) / Real.Gamma α₁) * ((τ - s) ^ (α₂ - 1) / Real.Gamma α₂))
      (Ioo s t) := by
  by_contra hni
  have hzero := integral_undef hni
  rw [integral_betaKernel_Ioo hα₁ hα₂ hst] at hzero
  have hpos : 0 < (t - s) ^ (α₁ + α₂ - 1) / Real.Gamma (α₁ + α₂) :=
    div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hst) _) (Real.Gamma_pos_of_pos (by linarith))
  exact hpos.ne' hzero

private noncomputable def rlSemigroupSlice (α₁ α₂ t : ℝ) (f : ℝ → E) (q : ℝ × ℝ) : E :=
  {p : ℝ × ℝ | p.2 < p.1}.indicator
    (fun p ↦ (((t - p.1) ^ (α₁ - 1) / Real.Gamma α₁) *
      ((p.1 - p.2) ^ (α₂ - 1) / Real.Gamma α₂)) • f p.2) q

private lemma rl_semigroup_of_slice_integrable {α₁ α₂ a t : ℝ} {f : ℝ → E}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hG : Integrable (rlSemigroupSlice α₁ α₂ t f)
      ((volume.restrict (Ioo a t)).prod (volume.restrict (Ioo a t)))) :
    RiemannLiouvilleIntegrable α₁ a (riemannLiouvilleIntegral α₂ a f) t ∧
      RiemannLiouvilleIntegrable (α₁ + α₂) a f t ∧
      riemannLiouvilleIntegral α₁ a (riemannLiouvilleIntegral α₂ a f) t =
        riemannLiouvilleIntegral (α₁ + α₂) a f t := by
  have hslice_τ : ∀ τ ∈ Ioo a t,
      (∫ s in Ioo a t, rlSemigroupSlice α₁ α₂ t f (τ, s)) =
        ((t - τ) ^ (α₁ - 1) / Real.Gamma α₁) • riemannLiouvilleIntegral α₂ a f τ := fun τ hτ ↦ by
    rw [setIntegral_indicator_of_subset
      (fun s ↦ ((t - τ) ^ (α₁ - 1) / Real.Gamma α₁) • (((τ - s) ^ (α₂ - 1) / Real.Gamma α₂) • f s))
      measurableSet_Ioo measurableSet_Ioo (Ioo_subset_Ioo_right hτ.2.le) (fun s hs ↦ by
        by_cases hst : s < τ
        · have hm : s ∈ Ioo a τ := ⟨hs.1, hst⟩
          rw [indicator_of_mem hm]; simp [rlSemigroupSlice, hst, smul_smul]
        · simp [rlSemigroupSlice, hst]),
      integral_smul, riemannLiouvilleIntegral_def]
  have hslice_s : ∀ s ∈ Ioo a t,
      (∫ τ in Ioo a t, rlSemigroupSlice α₁ α₂ t f (τ, s)) =
        ((t - s) ^ (α₁ + α₂ - 1) / Real.Gamma (α₁ + α₂)) • f s := fun s hs ↦ by
    rw [setIntegral_indicator_of_subset
      (fun τ ↦ (((t - τ) ^ (α₁ - 1) / Real.Gamma α₁) * ((τ - s) ^ (α₂ - 1) / Real.Gamma α₂)) • f s)
      measurableSet_Ioo measurableSet_Ioo (Ioo_subset_Ioo_left hs.1.le) (fun τ hτ ↦ by
        by_cases hst : s < τ
        · have hm : τ ∈ Ioo s t := ⟨hst, hτ.2⟩
          rw [indicator_of_mem hm]; simp [rlSemigroupSlice, hst]
        · simp [rlSemigroupSlice, hst]),
      integral_smul_const, integral_betaKernel_Ioo hα₁ hα₂ hs.2]
  have hint_lhs : RiemannLiouvilleIntegrable α₁ a (riemannLiouvilleIntegral α₂ a f) t :=
    hG.integral_prod_left.congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ using hslice_τ τ hτ)
  have hint_rhs : RiemannLiouvilleIntegrable (α₁ + α₂) a f t :=
    hG.integral_prod_right.congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs using hslice_s s hs)
  refine ⟨hint_lhs, hint_rhs, ?_⟩
  have hlhs : riemannLiouvilleIntegral α₁ a (riemannLiouvilleIntegral α₂ a f) t =
      ∫ τ in Ioo a t, ∫ s in Ioo a t, rlSemigroupSlice α₁ α₂ t f (τ, s) := by
    rw [riemannLiouvilleIntegral_def]
    exact (setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ hslice_τ τ hτ).symm
  have hrhs : (∫ s in Ioo a t, ∫ τ in Ioo a t, rlSemigroupSlice α₁ α₂ t f (τ, s)) =
      riemannLiouvilleIntegral (α₁ + α₂) a f t := by
    rw [riemannLiouvilleIntegral_def]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ hslice_s s hs
  rw [hlhs, ← integral_prod _ hG, ← integral_prod_swap,
    integral_prod (fun p : ℝ × ℝ ↦ rlSemigroupSlice α₁ α₂ t f p.swap) hG.swap]
  exact hrhs

private lemma ae_unitalRL_comp_aux {α₁ α₂ a b : ℝ} {f : ℝ → E}
    (hab : a ≤ b) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hf : IntegrableOn f (Icc a b)) :
    ∀ᵐ t ∂volume.restrict (Icc a b),
      unitalRiemannLiouvilleIntegral α₁ a (unitalRiemannLiouvilleIntegral α₂ a f) t =
        unitalRiemannLiouvilleIntegral (α₁ + α₂) a f t := by
  rcases hα₁.eq_or_lt with rfl | hpos₁
  · exact Eventually.of_forall fun t ↦ by simp [unitalRiemannLiouvilleIntegral_zero_order]
  · rcases hα₂.eq_or_lt with rfl | hpos₂
    · exact Eventually.of_forall fun t ↦ by simp [unitalRiemannLiouvilleIntegral_zero_order_fun]
    · have hf_oo : IntegrableOn f (Ioo a b) := hf.mono_set Ioo_subset_Icc_self
      let μ : Measure ℝ := volume.restrict (Ioo a b)
      let T : Set (ℝ × (ℝ × ℝ)) := {p | p.2.2 < p.2.1 ∧ p.2.1 < p.1}
      have hT : MeasurableSet T :=
        ((isOpen_lt (continuous_snd.comp continuous_snd)
          (continuous_fst.comp continuous_snd)).inter
          (isOpen_lt (continuous_fst.comp continuous_snd) continuous_fst)).measurableSet
      let H : ℝ × (ℝ × ℝ) → E := T.indicator fun p ↦
        (((p.1 - p.2.1) ^ (α₁ - 1) / Real.Gamma α₁) *
          ((p.2.1 - p.2.2) ^ (α₂ - 1) / Real.Gamma α₂)) • f p.2.2
      have hH_meas : AEStronglyMeasurable H (μ.prod (μ.prod μ)) := by
        refine AEStronglyMeasurable.indicator ?_ hT
        have hm1 : Measurable fun p : ℝ × (ℝ × ℝ) ↦ (p.1 - p.2.1) ^ (α₁ - 1) / Real.Gamma α₁ :=
          ((measurable_fst.sub (measurable_fst.comp measurable_snd)).pow_const _).div_const _
        have hm2 : Measurable fun p : ℝ × (ℝ × ℝ) ↦ (p.2.1 - p.2.2) ^ (α₂ - 1) / Real.Gamma α₂ :=
          (((measurable_fst.comp measurable_snd).sub
            (measurable_snd.comp measurable_snd)).pow_const _).div_const _
        exact (hm1.mul hm2).aestronglyMeasurable.smul
          hf_oo.aestronglyMeasurable.comp_snd.comp_snd
      have hK₂ : Integrable (rlProdKernel α₂ f) (μ.prod μ) :=
        integrable_rlProdKernel hpos₂ hf_oo
      have hG₁ : 0 < Real.Gamma α₁ := Real.Gamma_pos_of_pos hpos₁
      have hH_int : Integrable H (μ.prod (μ.prod μ)) := by
        rw [integrable_prod_iff' hH_meas]
        have hq_mem : ∀ᵐ q ∂μ.prod μ, q ∈ Ioo a b ×ˢ Ioo a b := by
          rw [Measure.prod_restrict]
          exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
        refine ⟨?_, ?_⟩
        · filter_upwards [hq_mem] with q hq
          by_cases hst : q.2 < q.1
          · exact integrable_indicator_of_subset measurableSet_Ioo measurableSet_Ioo
              (Ioo_subset_Ioo_left hq.1.1.le)
              (((integrableOn_rpow_sub_left_Ioo hpos₁ hq.1.2.le).div_const
                (Real.Gamma α₁)).smul_const (rlProdKernel α₂ f q))
              fun t ht ↦ by
                by_cases hqt : q.1 < t
                · have hm : t ∈ Ioo q.1 b := ⟨hqt, ht.2⟩
                  rw [indicator_of_mem hm]; simp [H, T, rlProdKernel, hst, hqt, smul_smul]
                · simp [H, T, hst, hqt]
          · refine (integrable_zero _ _ μ).congr ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _; simp [H, T, hst]
        · refine (hK₂.norm.const_mul ((b - a) ^ α₁ / Real.Gamma (α₁ + 1))).mono'
            hH_meas.norm.prod_swap.integral_prod_right' ?_
          filter_upwards [hq_mem] with q hq
          rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
          by_cases hst : q.2 < q.1
          · have heq : (∫ t, ‖H (t, q)‖ ∂μ) =
                ∫ t in Ioo q.1 b, ((t - q.1) ^ (α₁ - 1) / Real.Gamma α₁) *
                  ‖rlProdKernel α₂ f q‖ :=
              setIntegral_indicator_of_subset _ measurableSet_Ioo measurableSet_Ioo
                (Ioo_subset_Ioo_left hq.1.1.le) fun t ht ↦ by
                  by_cases hqt : q.1 < t
                  · have hm : t ∈ Ioo q.1 b := ⟨hqt, ht.2⟩
                    have hval : H (t, q) = ((t - q.1) ^ (α₁ - 1) / Real.Gamma α₁) •
                        rlProdKernel α₂ f q := by simp [H, T, rlProdKernel, hst, hqt, smul_smul]
                    rw [hval, indicator_of_mem hm, norm_smul, Real.norm_eq_abs, abs_div,
                      abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hqt) _), abs_of_pos hG₁]
                  · simp [H, T, hst, hqt]
            rw [heq, integral_mul_const, integral_div, integral_rpow_sub_left_Ioo hpos₁ hq.1.2.le,
              div_div, ← Real.Gamma_add_one hpos₁.ne']
            exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right
                (Real.rpow_le_rpow (sub_pos.mpr hq.1.2).le (by linarith [hq.1.1]) hpos₁.le)
                (Real.Gamma_pos_of_pos (by linarith)).le)
              (norm_nonneg _)
          · have hz : (∫ t, ‖H (t, q)‖ ∂μ) = 0 :=
              integral_eq_zero_of_ae (by
                filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _; simp [H, T, hst])
            rw [hz]
            exact mul_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hab) _)
              (Real.Gamma_pos_of_pos (by linarith)).le) (norm_nonneg _)
      rw [← restrict_Ioo_eq_restrict_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hH_int.prod_right_ae] with t ht ht_int
      have hsub : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo_right ht.2.le
      let ν : Measure ℝ := volume.restrict (Ioo a t)
      have hrest : Integrable (fun q ↦ H (t, q)) (ν.prod ν) := by
        have h1 := ht_int.mono_measure (Measure.restrict_le_self (s := Ioo a t ×ˢ Ioo a t))
        rwa [← Measure.prod_restrict, Measure.restrict_restrict_of_subset hsub] at h1
      have hslice_int : Integrable (rlSemigroupSlice α₁ α₂ t f) (ν.prod ν) := by
        refine hrest.congr ?_
        have hq_mem : ∀ᵐ q ∂ν.prod ν, q ∈ Ioo a t ×ˢ Ioo a t := by
          rw [Measure.prod_restrict]
          exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
        filter_upwards [hq_mem] with q hq
        have hqt : q.1 < t := hq.1.2
        by_cases hst : q.2 < q.1 <;> simp [H, T, rlSemigroupSlice, hst, hqt]
      have hsemi := (rl_semigroup_of_slice_integrable hpos₁ hpos₂ hslice_int).2.2
      rw [unitalRiemannLiouvilleIntegral_of_pos hpos₁,
        show unitalRiemannLiouvilleIntegral α₂ a f = riemannLiouvilleIntegral α₂ a f from
          funext fun s ↦ unitalRiemannLiouvilleIntegral_of_pos hpos₂ a f s,
        unitalRiemannLiouvilleIntegral_of_pos (add_pos hpos₁ hpos₂), hsemi]

/-- Almost-everywhere fractional semigroup and commutativity laws on $L^1([a, b], E)$:
for $a \le b$, $\alpha_1 \ge 0$, $\alpha_2 \ge 0$, and $f \in L^1([a, b], E)$,
$J^{\alpha_1}_a(J^{\alpha_2}_a f)(t) = J^{\alpha_1 + \alpha_2}_a f(t)$ and
$J^{\alpha_2}_a(J^{\alpha_1}_a f)(t) = J^{\alpha_1 + \alpha_2}_a f(t)$ for almost every
$t \in [a, b]$. -/
theorem ae_unitalRiemannLiouvilleIntegral_comp {α₁ α₂ a b : ℝ} {f : ℝ → E}
    (hab : a ≤ b) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hf : IntegrableOn f (Icc a b)) :
    ∀ᵐ t ∂volume.restrict (Icc a b),
      unitalRiemannLiouvilleIntegral α₁ a (unitalRiemannLiouvilleIntegral α₂ a f) t =
        unitalRiemannLiouvilleIntegral (α₁ + α₂) a f t ∧
      unitalRiemannLiouvilleIntegral α₂ a (unitalRiemannLiouvilleIntegral α₁ a f) t =
        unitalRiemannLiouvilleIntegral (α₁ + α₂) a f t := by
  filter_upwards [ae_unitalRL_comp_aux hab hα₁ hα₂ hf,
    ae_unitalRL_comp_aux hab hα₂ hα₁ hf] with t ht₁ ht₂
  rw [add_comm α₂ α₁] at ht₂; exact ⟨ht₁, ht₂⟩

/-- Pointwise fractional semigroup and commutativity laws on $[a, b]$ for continuous functions:
for $\alpha_1 \ge 0$, $\alpha_2 \ge 0$, $f$ continuous on $[a, b]$, and every $t \in [a, b]$,
$J^{\alpha_1}_a(J^{\alpha_2}_a f)(t) = J^{\alpha_1 + \alpha_2}_a f(t)$ and
$J^{\alpha_2}_a(J^{\alpha_1}_a f)(t) = J^{\alpha_1 + \alpha_2}_a f(t)$. -/
theorem unitalRiemannLiouvilleIntegral_comp_of_continuousOn {α₁ α₂ a b t : ℝ} {f : ℝ → E}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hf : ContinuousOn f (Icc a b)) (ht : t ∈ Icc a b) :
    unitalRiemannLiouvilleIntegral α₁ a (unitalRiemannLiouvilleIntegral α₂ a f) t =
      unitalRiemannLiouvilleIntegral (α₁ + α₂) a f t ∧
    unitalRiemannLiouvilleIntegral α₂ a (unitalRiemannLiouvilleIntegral α₁ a f) t =
      unitalRiemannLiouvilleIntegral (α₁ + α₂) a f t := by
  have haux : ∀ {β₁ β₂ : ℝ}, 0 ≤ β₁ → 0 ≤ β₂ →
      unitalRiemannLiouvilleIntegral β₁ a (unitalRiemannLiouvilleIntegral β₂ a f) t =
        unitalRiemannLiouvilleIntegral (β₁ + β₂) a f t := by
    intro β₁ β₂ hβ₁ hβ₂
    rcases hβ₁.eq_or_lt with rfl | hp₁
    · simp [unitalRiemannLiouvilleIntegral_zero_order]
    · rcases hβ₂.eq_or_lt with rfl | hp₂
      · simp [unitalRiemannLiouvilleIntegral_zero_order_fun]
      · rw [unitalRiemannLiouvilleIntegral_of_pos hp₁,
          show unitalRiemannLiouvilleIntegral β₂ a f = riemannLiouvilleIntegral β₂ a f from
            funext fun s ↦ unitalRiemannLiouvilleIntegral_of_pos hp₂ a f s,
          unitalRiemannLiouvilleIntegral_of_pos (add_pos hp₁ hp₂)]
        exact riemannLiouvilleIntegral_riemannLiouvilleIntegral hp₁ hp₂ hf ht
  refine ⟨haux hα₁ hα₂, ?_⟩
  rw [add_comm α₁ α₂]; exact haux hα₂ hα₁

/-- Bundled semigroup identity for `rlIntegralMap` on $C([a, b], E)$. -/
@[simp, grind =]
theorem rlIntegralMap_comp (α₁ α₂ a b : ℝ) (hab : a ≤ b) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (u : C(Icc a b, E)) :
    rlIntegralMap α₁ a b hab hα₁ (rlIntegralMap α₂ a b hab hα₂ u) =
      rlIntegralMap (α₁ + α₂) a b hab (add_nonneg hα₁ hα₂) u := by
  ext t; simp only [rlIntegralMap_apply]
  have hcongr : unitalRiemannLiouvilleIntegral α₁ a
      (IccExtend hab (rlIntegralMap α₂ a b hab hα₂ u)) t.1 =
      unitalRiemannLiouvilleIntegral α₁ a
        (unitalRiemannLiouvilleIntegral α₂ a (IccExtend hab u)) t.1 :=
    unitalRiemannLiouvilleIntegral_congr_Icc
      (fun s hs ↦ by simp [IccExtend_of_mem hab _ hs]) t.2
  rw [hcongr]
  exact (unitalRiemannLiouvilleIntegral_comp_of_continuousOn hα₁ hα₂
    (Continuous.Icc_extend' (h := hab) u.continuous).continuousOn t.2).1

private lemma unitalRL_comp_of_one_le_aux {α₁ α₂ a b t : ℝ} {f : ℝ → E}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hsum : 1 ≤ α₁ + α₂)
    (hf : IntegrableOn f (Icc a b)) (ht : t ∈ Icc a b) :
    UnitalRLIntegrable α₁ a (unitalRiemannLiouvilleIntegral α₂ a f) t ∧
      UnitalRLIntegrable (α₁ + α₂) a f t ∧
      unitalRiemannLiouvilleIntegral α₁ a (unitalRiemannLiouvilleIntegral α₂ a f) t =
        unitalRiemannLiouvilleIntegral (α₁ + α₂) a f t := by
  have hint_sum : UnitalRLIntegrable (α₁ + α₂) a f t :=
    Or.inr (riemannLiouvilleIntegrable_of_one_le hsum hf ht)
  rcases hα₁.eq_or_lt with rfl | hpos₁
  · rw [zero_add] at hint_sum ⊢
    exact ⟨Or.inl rfl, hint_sum, unitalRiemannLiouvilleIntegral_zero_order a _ t⟩
  · rcases hα₂.eq_or_lt with rfl | hpos₂
    · rw [add_zero] at hint_sum ⊢
      rw [unitalRiemannLiouvilleIntegral_zero_order_fun]; exact ⟨hint_sum, hint_sum, rfl⟩
    · rcases eq_or_lt_of_le ht.1 with rfl | hat
      · refine ⟨unitalRLIntegrable_of_le le_rfl _, hint_sum, ?_⟩
        rw [unitalRiemannLiouvilleIntegral_of_pos hpos₁,
          unitalRiemannLiouvilleIntegral_of_pos (add_pos hpos₁ hpos₂),
          riemannLiouvilleIntegral_same, riemannLiouvilleIntegral_same]
      · let ν : Measure ℝ := volume.restrict (Ioo a t)
        have hf_at : Integrable f ν :=
          hf.mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
        have hG_meas : AEStronglyMeasurable (rlSemigroupSlice α₁ α₂ t f) (ν.prod ν) := by
          refine AEStronglyMeasurable.indicator ?_
            (isOpen_lt continuous_snd continuous_fst).measurableSet
          have hm1 : Measurable fun p : ℝ × ℝ ↦ (t - p.1) ^ (α₁ - 1) / Real.Gamma α₁ :=
            ((measurable_const.sub measurable_fst).pow_const _).div_const _
          have hm2 : Measurable fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ (α₂ - 1) / Real.Gamma α₂ :=
            ((measurable_fst.sub measurable_snd).pow_const _).div_const _
          exact (hm1.mul hm2).aestronglyMeasurable.smul hf_at.aestronglyMeasurable.comp_snd
        have hG₁ : 0 < Real.Gamma α₁ := Real.Gamma_pos_of_pos hpos₁
        have hG₂ : 0 < Real.Gamma α₂ := Real.Gamma_pos_of_pos hpos₂
        have hG_int : Integrable (rlSemigroupSlice α₁ α₂ t f) (ν.prod ν) := by
          rw [integrable_prod_iff' hG_meas]
          refine ⟨?_, ?_⟩
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            exact integrable_indicator_of_subset measurableSet_Ioo measurableSet_Ioo
              (Ioo_subset_Ioo_left hs.1.le)
              ((integrableOn_betaKernel_Ioo hpos₁ hpos₂ hs.2).smul_const (f s))
              fun τ hτ ↦ by
                by_cases hst : s < τ
                · have hm : τ ∈ Ioo s t := ⟨hst, hτ.2⟩
                  rw [indicator_of_mem hm]; simp [rlSemigroupSlice, hst]
                · simp [rlSemigroupSlice, hst]
          · refine (hf_at.norm.const_mul ((t - a) ^ (α₁ + α₂ - 1) / Real.Gamma (α₁ + α₂))).mono'
              hG_meas.norm.prod_swap.integral_prod_right' ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
            have heq : (∫ τ, ‖rlSemigroupSlice α₁ α₂ t f (τ, s)‖ ∂ν) =
                ∫ τ in Ioo s t, (((t - τ) ^ (α₁ - 1) / Real.Gamma α₁) *
                  ((τ - s) ^ (α₂ - 1) / Real.Gamma α₂)) * ‖f s‖ :=
              setIntegral_indicator_of_subset _ measurableSet_Ioo measurableSet_Ioo
                (Ioo_subset_Ioo_left hs.1.le) fun τ hτ ↦ by
                  by_cases hst : s < τ
                  · have hm : τ ∈ Ioo s t := ⟨hst, hτ.2⟩
                    rw [indicator_of_mem hm]
                    simp [rlSemigroupSlice, hst, norm_smul,
                      abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hτ.2) _),
                      abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hst) _),
                      abs_of_pos hG₁, abs_of_pos hG₂]
                  · simp [rlSemigroupSlice, hst]
            rw [heq, integral_mul_const, integral_betaKernel_Ioo hpos₁ hpos₂ hs.2]
            exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right
                (Real.rpow_le_rpow (sub_pos.mpr hs.2).le (by linarith [hs.1]) (by linarith))
                (Real.Gamma_pos_of_pos (add_pos hpos₁ hpos₂)).le)
              (norm_nonneg _)
        obtain ⟨hi₁, _, heq⟩ := rl_semigroup_of_slice_integrable hpos₁ hpos₂ hG_int
        have hfn₂ : unitalRiemannLiouvilleIntegral α₂ a f = riemannLiouvilleIntegral α₂ a f :=
          funext fun s ↦ unitalRiemannLiouvilleIntegral_of_pos hpos₂ a f s
        refine ⟨Or.inr (hfn₂ ▸ hi₁), hint_sum, ?_⟩
        rw [unitalRiemannLiouvilleIntegral_of_pos hpos₁, hfn₂,
          unitalRiemannLiouvilleIntegral_of_pos (add_pos hpos₁ hpos₂), heq]

/-- Pointwise integrability and fractional semigroup/commutativity laws on $[a, b]$ when
$\alpha_1 + \alpha_2 \ge 1$ and $f \in L^1([a, b], E)$: at every $t \in [a, b]$ (not merely almost
everywhere), $J^{\alpha_1}_a(J^{\alpha_2}_a f)(t)$, $J^{\alpha_2}_a(J^{\alpha_1}_a f)(t)$, and
$J^{\alpha_1 + \alpha_2}_a f(t)$ are well-defined and equal. -/
theorem unitalRiemannLiouvilleIntegral_comp_of_one_le_add {α₁ α₂ a b t : ℝ} {f : ℝ → E}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hsum : 1 ≤ α₁ + α₂)
    (hf : IntegrableOn f (Icc a b)) (ht : t ∈ Icc a b) :
    UnitalRLIntegrable α₁ a (unitalRiemannLiouvilleIntegral α₂ a f) t ∧
      UnitalRLIntegrable α₂ a (unitalRiemannLiouvilleIntegral α₁ a f) t ∧
      UnitalRLIntegrable (α₁ + α₂) a f t ∧
      unitalRiemannLiouvilleIntegral α₁ a (unitalRiemannLiouvilleIntegral α₂ a f) t =
        unitalRiemannLiouvilleIntegral (α₁ + α₂) a f t ∧
      unitalRiemannLiouvilleIntegral α₂ a (unitalRiemannLiouvilleIntegral α₁ a f) t =
        unitalRiemannLiouvilleIntegral (α₁ + α₂) a f t := by
  obtain ⟨hi₁₂, hi_sum, heq₁₂⟩ := unitalRL_comp_of_one_le_aux hα₁ hα₂ hsum hf ht
  obtain ⟨hi₂₁, _, heq₂₁⟩ :=
    unitalRL_comp_of_one_le_aux hα₂ hα₁ (by linarith : 1 ≤ α₂ + α₁) hf ht
  rw [add_comm α₂ α₁] at heq₂₁
  exact ⟨hi₁₂, hi₂₁, hi_sum, heq₁₂, heq₂₁⟩

end FractionalIntegralBanach

/-! ### Section 2.3 (cont.): Riemann–Liouville and Caputo Fractional Interval Derivatives -/

section FractionalDerivDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Riemann–Liouville fractional interval derivative ${}^{RL}D^\alpha_a f$ within $[a, b]$:
the identity at $\alpha = 0$, and $D^1(J^{1 - \alpha}_a f)$ within $[a, b]$ for $\alpha \neq 0$. -/
noncomputable def rlIntervalDeriv (α a b : ℝ) (f : ℝ → E) (t : ℝ) : E := by
  classical exact if α = 0 then f t
    else intervalDeriv a b (unitalRiemannLiouvilleIntegral (1 - α) a f) t

/-- Definitional unfolding of `rlIntervalDeriv`. -/
lemma rlIntervalDeriv_def (α a b : ℝ) (f : ℝ → E) (t : ℝ) :
    rlIntervalDeriv α a b f t = by
      classical exact if α = 0 then f t
        else intervalDeriv a b (unitalRiemannLiouvilleIntegral (1 - α) a f) t := by rfl

@[simp, grind =]
theorem rlIntervalDeriv_zero (a b : ℝ) (f : ℝ → E) (t : ℝ) :
    rlIntervalDeriv 0 a b f t = f t := by
  classical simp [rlIntervalDeriv_def]

@[grind =]
theorem rlIntervalDeriv_of_ne_zero {α : ℝ} (hα : α ≠ 0) (a b : ℝ) (f : ℝ → E) (t : ℝ) :
    rlIntervalDeriv α a b f t =
      intervalDeriv a b (unitalRiemannLiouvilleIntegral (1 - α) a f) t := by
  classical simp [rlIntervalDeriv_def, hα]

/-- At order $\alpha = 1$, `rlIntervalDeriv` reduces to the strong interval derivative
`intervalDeriv`. -/
@[simp, grind =]
theorem rlIntervalDeriv_one (a b : ℝ) (f : ℝ → E) (t : ℝ) :
    rlIntervalDeriv 1 a b f t = intervalDeriv a b f t := by
  rw [rlIntervalDeriv_of_ne_zero one_ne_zero, sub_self,
    unitalRiemannLiouvilleIntegral_zero_order_fun]

/-- Well-definedness predicate for `rlIntervalDeriv` on $[a, b]$: either $\alpha = 0$ or
$J^{1 - \alpha}_a f$ is differentiable on $[a, b]$. -/
def HasRLIntervalDerivOn (α a b : ℝ) (f : ℝ → E) : Prop :=
  α = 0 ∨ DifferentiableOn ℝ (unitalRiemannLiouvilleIntegral (1 - α) a f) (Icc a b)

/-- Definitional unfolding of `HasRLIntervalDerivOn`. -/
lemma hasRLIntervalDerivOn_def (α a b : ℝ) (f : ℝ → E) :
    HasRLIntervalDerivOn α a b f =
      (α = 0 ∨ DifferentiableOn ℝ (unitalRiemannLiouvilleIntegral (1 - α) a f) (Icc a b)) := by
  rfl

@[simp, grind =]
theorem hasRLIntervalDerivOn_iff {α a b : ℝ} {f : ℝ → E} :
    HasRLIntervalDerivOn α a b f ↔
      α = 0 ∨ DifferentiableOn ℝ (unitalRiemannLiouvilleIntegral (1 - α) a f) (Icc a b) := by
  rfl

/-- Every function satisfies `HasRLIntervalDerivOn` at order `0`. -/
theorem hasRLIntervalDerivOn_zero (a b : ℝ) (f : ℝ → E) :
    HasRLIntervalDerivOn 0 a b f := Or.inl rfl

theorem hasRLIntervalDerivOn_of_ne_zero {α a b : ℝ} {f : ℝ → E} (hα : α ≠ 0) :
    HasRLIntervalDerivOn α a b f ↔
      DifferentiableOn ℝ (unitalRiemannLiouvilleIntegral (1 - α) a f) (Icc a b) := by
  simp [hα]

/-- `HasRLIntervalDerivOn` depends only on the values of $f$ on $[a, b]$. -/
theorem hasRLIntervalDerivOn_congr {α a b : ℝ} {f g : ℝ → E} (hfg : EqOn f g (Icc a b)) :
    HasRLIntervalDerivOn α a b f ↔ HasRLIntervalDerivOn α a b g := by
  by_cases hα : α = 0
  · subst hα; simp
  · simp only [hasRLIntervalDerivOn_of_ne_zero hα]
    exact differentiableOn_congr fun s hs ↦ unitalRiemannLiouvilleIntegral_congr_Icc hfg hs

/-- `rlIntervalDeriv` at $t \in [a, b]$ depends only on the values of $f$ on $[a, b]$. -/
theorem rlIntervalDeriv_congr {α a b t : ℝ} {f g : ℝ → E}
    (hfg : EqOn f g (Icc a b)) (ht : t ∈ Icc a b) :
    rlIntervalDeriv α a b f t = rlIntervalDeriv α a b g t := by
  by_cases hα : α = 0
  · subst hα; simpa using hfg ht
  · rw [rlIntervalDeriv_of_ne_zero hα, rlIntervalDeriv_of_ne_zero hα]
    exact intervalDeriv_congr (fun s hs ↦ unitalRiemannLiouvilleIntegral_congr_Icc hfg hs) ht

/-- Caputo fractional interval derivative ${}^C D^\alpha_a f$ within $[a, b]$:
the identity at $\alpha = 0$, and ${}^{RL}D^\alpha_a(s \mapsto f(s) - f(a))$ within $[a, b]$ for
$\alpha \neq 0$. -/
noncomputable def caputoIntervalDeriv (α a b : ℝ) (f : ℝ → E) (t : ℝ) : E := by
  classical exact if α = 0 then f t else rlIntervalDeriv α a b (fun s ↦ f s - f a) t

/-- Definitional unfolding of `caputoIntervalDeriv`. -/
lemma caputoIntervalDeriv_def (α a b : ℝ) (f : ℝ → E) (t : ℝ) :
    caputoIntervalDeriv α a b f t = by
      classical exact if α = 0 then f t else rlIntervalDeriv α a b (fun s ↦ f s - f a) t := by
  rfl

@[simp, grind =]
theorem caputoIntervalDeriv_zero (a b : ℝ) (f : ℝ → E) (t : ℝ) :
    caputoIntervalDeriv 0 a b f t = f t := by
  classical simp [caputoIntervalDeriv_def]

@[grind =]
theorem caputoIntervalDeriv_of_ne_zero {α : ℝ} (hα : α ≠ 0) (a b : ℝ) (f : ℝ → E) (t : ℝ) :
    caputoIntervalDeriv α a b f t = rlIntervalDeriv α a b (fun s ↦ f s - f a) t := by
  classical simp [caputoIntervalDeriv_def, hα]

/-- For $\alpha \neq 0$, the Caputo fractional interval derivative of a constant vanishes. -/
theorem caputoIntervalDeriv_const {α : ℝ} (hα : α ≠ 0) (a b : ℝ) (c : E) (t : ℝ) :
    caputoIntervalDeriv α a b (fun _ ↦ c) t = 0 := by
  rw [caputoIntervalDeriv_of_ne_zero hα, rlIntervalDeriv_of_ne_zero hα]
  have hz : (fun s : ℝ ↦ c - c) = (0 : ℝ → E) := funext fun _ ↦ sub_self c
  have hu : unitalRiemannLiouvilleIntegral (1 - α) a (0 : ℝ → E) = (0 : ℝ → E) :=
    funext fun s ↦ unitalRiemannLiouvilleIntegral_zero (1 - α) a s
  rw [hz, hu, intervalDeriv_def, derivWithin_zero]
  rfl

/-- Well-definedness predicate for `caputoIntervalDeriv` on $[a, b]$: either $\alpha = 0$ or
$J^{1 - \alpha}_a(s \mapsto f(s) - f(a))$ is differentiable on $[a, b]$. -/
def HasCaputoIntervalDerivOn (α a b : ℝ) (f : ℝ → E) : Prop :=
  α = 0 ∨
    DifferentiableOn ℝ (unitalRiemannLiouvilleIntegral (1 - α) a (fun s ↦ f s - f a)) (Icc a b)

/-- Definitional unfolding of `HasCaputoIntervalDerivOn`. -/
lemma hasCaputoIntervalDerivOn_def (α a b : ℝ) (f : ℝ → E) :
    HasCaputoIntervalDerivOn α a b f =
      (α = 0 ∨ DifferentiableOn ℝ
        (unitalRiemannLiouvilleIntegral (1 - α) a (fun s ↦ f s - f a)) (Icc a b)) := by rfl

@[simp, grind =]
theorem hasCaputoIntervalDerivOn_iff {α a b : ℝ} {f : ℝ → E} :
    HasCaputoIntervalDerivOn α a b f ↔
      α = 0 ∨ DifferentiableOn ℝ
        (unitalRiemannLiouvilleIntegral (1 - α) a (fun s ↦ f s - f a)) (Icc a b) := by rfl

/-- Every function satisfies `HasCaputoIntervalDerivOn` at order `0`. -/
theorem hasCaputoIntervalDerivOn_zero (a b : ℝ) (f : ℝ → E) :
    HasCaputoIntervalDerivOn 0 a b f := Or.inl rfl

theorem hasCaputoIntervalDerivOn_of_ne_zero {α a b : ℝ} {f : ℝ → E} (hα : α ≠ 0) :
    HasCaputoIntervalDerivOn α a b f ↔
      DifferentiableOn ℝ
        (unitalRiemannLiouvilleIntegral (1 - α) a (fun s ↦ f s - f a)) (Icc a b) := by
  simp [hα]

theorem hasCaputoIntervalDerivOn_iff_hasRLIntervalDerivOn {α a b : ℝ} {f : ℝ → E} :
    HasCaputoIntervalDerivOn α a b f ↔ HasRLIntervalDerivOn α a b (fun s ↦ f s - f a) := by rfl

end FractionalDerivDefs

section FractionalDerivBanach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma hasDerivWithinAt_rl_integral_one {α a b t : ℝ} {f : ℝ → E}
    (hab : a ≤ b) (hα₁ : α < 1) (hf : ContinuousOn f (Icc a b)) (ht : t ∈ Icc a b) :
    HasDerivWithinAt
      (unitalRiemannLiouvilleIntegral (1 - α) a (unitalRiemannLiouvilleIntegral 1 a f))
      (unitalRiemannLiouvilleIntegral (1 - α) a f t) (Icc a b) t := by
  have h1α : 0 ≤ 1 - α := (sub_pos.mpr hα₁).le
  have hh_cont : ContinuousOn (unitalRiemannLiouvilleIntegral (1 - α) a f) (Icc a b) :=
    continuousOn_unitalRiemannLiouvilleIntegral hab h1α hf
  have hderiv := hasDerivWithinAt_unitalRiemannLiouvilleIntegral_one hh_cont ht
  have heq : ∀ s ∈ Icc a b,
      unitalRiemannLiouvilleIntegral (1 - α) a (unitalRiemannLiouvilleIntegral 1 a f) s =
        unitalRiemannLiouvilleIntegral 1 a (unitalRiemannLiouvilleIntegral (1 - α) a f) s :=
    fun s hs ↦ by
      have hc := unitalRiemannLiouvilleIntegral_comp_of_continuousOn h1α zero_le_one hf hs
      exact hc.1.trans hc.2.symm
  exact hderiv.congr heq (heq t ht)

/-- For $a \le b$, $\alpha < 1$, and $f$ continuous on $[a, b]$, $J^1_a f$ admits a
Riemann–Liouville fractional derivative of order $\alpha$ on $[a, b]$. -/
theorem hasRLIntervalDerivOn_unitalRiemannLiouvilleIntegral_one {α a b : ℝ} {f : ℝ → E}
    (hab : a ≤ b) (hα₁ : α < 1) (hf : ContinuousOn f (Icc a b)) :
    HasRLIntervalDerivOn α a b (unitalRiemannLiouvilleIntegral 1 a f) :=
  Or.inr fun t ht ↦
    (hasDerivWithinAt_rl_integral_one (t := t) hab hα₁ hf ht).differentiableWithinAt

private lemma rlIntervalDeriv_integral_one_eq {α a b t : ℝ} {f : ℝ → E}
    (hab : a < b) (hα₀ : 0 < α) (hα₁ : α < 1) (hf : ContinuousOn f (Icc a b))
    (ht : t ∈ Icc a b) :
    rlIntervalDeriv α a b (unitalRiemannLiouvilleIntegral 1 a f) t =
      unitalRiemannLiouvilleIntegral (1 - α) a f t := by
  rw [rlIntervalDeriv_of_ne_zero hα₀.ne']
  exact intervalDeriv_eq_of_hasDerivWithinAt hab ht
    (hasDerivWithinAt_rl_integral_one hab.le hα₁ hf ht)

private lemma hasDerivWithinAt_comp_rlIntervalDeriv_integral_one {α a b t : ℝ} {f : ℝ → E}
    (hab : a < b) (hα₀ : 0 < α) (hα₁ : α < 1) (hf : ContinuousOn f (Icc a b))
    (ht : t ∈ Icc a b) :
    HasDerivWithinAt
      (unitalRiemannLiouvilleIntegral (1 - (1 - α)) a
        (rlIntervalDeriv α a b (unitalRiemannLiouvilleIntegral 1 a f)))
      (f t) (Icc a b) t := by
  have hderiv := hasDerivWithinAt_unitalRiemannLiouvilleIntegral_one hf ht
  have heq : ∀ s ∈ Icc a b,
      unitalRiemannLiouvilleIntegral (1 - (1 - α)) a
        (rlIntervalDeriv α a b (unitalRiemannLiouvilleIntegral 1 a f)) s =
        unitalRiemannLiouvilleIntegral 1 a f s := fun s hs ↦ by
    rw [sub_sub_cancel,
      unitalRiemannLiouvilleIntegral_congr_Icc
        (fun τ hτ ↦ rlIntervalDeriv_integral_one_eq hab hα₀ hα₁ hf hτ) hs,
      (unitalRiemannLiouvilleIntegral_comp_of_continuousOn hα₀.le (sub_pos.mpr hα₁).le hf hs).1,
      add_sub_cancel]
  exact hderiv.congr heq (heq t ht)

/-- For $a < b$, $0 < \alpha < 1$, and $f$ continuous on $[a, b]$,
${}^{RL}D^\alpha_a(J^1_a f)$ admits a Riemann–Liouville fractional derivative of order $1 - \alpha$
on $[a, b]$. -/
theorem hasRLIntervalDerivOn_rlIntervalDeriv_unitalRiemannLiouvilleIntegral_one
    {α a b : ℝ} {f : ℝ → E}
    (hab : a < b) (hα₀ : 0 < α) (hα₁ : α < 1) (hf : ContinuousOn f (Icc a b)) :
    HasRLIntervalDerivOn (1 - α) a b
      (rlIntervalDeriv α a b (unitalRiemannLiouvilleIntegral 1 a f)) :=
  Or.inr fun t ht ↦
    (hasDerivWithinAt_comp_rlIntervalDeriv_integral_one (t := t) hab hα₀ hα₁ hf
      ht).differentiableWithinAt

/-- Iterated complementary Riemann–Liouville inversion of $J^1_a f$ on $[a, b]$:
for $a < b$, $0 < \alpha < 1$, $f$ continuous on $[a, b]$, and every $t \in [a, b]$,
${}^{RL}D^{1 - \alpha}_a\bigl({}^{RL}D^\alpha_a(J^1_a f)\bigr)(t) = f(t)$. -/
theorem rlIntervalDeriv_comp_unitalRiemannLiouvilleIntegral_one {α a b : ℝ} {f : ℝ → E}
    (hab : a < b) (hα₀ : 0 < α) (hα₁ : α < 1) (hf : ContinuousOn f (Icc a b)) :
    ∀ t ∈ Icc a b,
      rlIntervalDeriv (1 - α) a b
        (rlIntervalDeriv α a b (unitalRiemannLiouvilleIntegral 1 a f)) t = f t := by
  intro t ht
  rw [rlIntervalDeriv_of_ne_zero (sub_pos.mpr hα₁).ne']
  exact intervalDeriv_eq_of_hasDerivWithinAt hab ht
    (hasDerivWithinAt_comp_rlIntervalDeriv_integral_one hab hα₀ hα₁ hf ht)

private lemma hasDerivWithinAt_rl_unitalRL {α a b t : ℝ} {f : ℝ → E}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hf : ContinuousOn f (Icc a b)) (ht : t ∈ Icc a b) :
    HasDerivWithinAt
      (unitalRiemannLiouvilleIntegral (1 - α) a (unitalRiemannLiouvilleIntegral α a f))
      (f t) (Icc a b) t := by
  have hderiv := hasDerivWithinAt_unitalRiemannLiouvilleIntegral_one hf ht
  have heq : ∀ s ∈ Icc a b,
      unitalRiemannLiouvilleIntegral (1 - α) a (unitalRiemannLiouvilleIntegral α a f) s =
        unitalRiemannLiouvilleIntegral 1 a f s := fun s hs ↦ by
    rw [(unitalRiemannLiouvilleIntegral_comp_of_continuousOn (sub_pos.mpr hα₁).le hα₀.le hf hs).1,
      sub_add_cancel]
  exact hderiv.congr heq (heq t ht)

/-- For $0 < \alpha < 1$ and $f$ continuous on $[a, b]$, $J^\alpha_a f$ admits a
Riemann–Liouville fractional derivative of order $\alpha$ on $[a, b]$. -/
theorem hasRLIntervalDerivOn_unitalRiemannLiouvilleIntegral {α a b : ℝ} {f : ℝ → E}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hf : ContinuousOn f (Icc a b)) :
    HasRLIntervalDerivOn α a b (unitalRiemannLiouvilleIntegral α a f) :=
  Or.inr fun t ht ↦ (hasDerivWithinAt_rl_unitalRL (t := t) hα₀ hα₁ hf ht).differentiableWithinAt

/-- Left-inversion of $J^\alpha_a$ by ${}^{RL}D^\alpha_a$ across the entire closed interval
$[a, b]$: for $a < b$, $0 < \alpha < 1$, $f$ continuous on $[a, b]$, and every $t \in [a, b]$,
${}^{RL}D^\alpha_a(J^\alpha_a f)(t) = f(t)$. -/
theorem rlIntervalDeriv_unitalRiemannLiouvilleIntegral {α a b : ℝ} {f : ℝ → E}
    (hab : a < b) (hα₀ : 0 < α) (hα₁ : α < 1) (hf : ContinuousOn f (Icc a b)) :
    ∀ t ∈ Icc a b,
      rlIntervalDeriv α a b (unitalRiemannLiouvilleIntegral α a f) t = f t := by
  intro t ht
  rw [rlIntervalDeriv_of_ne_zero hα₀.ne']
  exact intervalDeriv_eq_of_hasDerivWithinAt hab ht (hasDerivWithinAt_rl_unitalRL hα₀ hα₁ hf ht)

private lemma hasDerivWithinAt_caputo_of_contDiffOn {α a b t : ℝ} {f : ℝ → E}
    (hab : a < b) (hα₁ : α < 1) (hf : ContDiffOn ℝ 1 f (Icc a b)) (ht : t ∈ Icc a b) :
    HasDerivWithinAt
      (unitalRiemannLiouvilleIntegral (1 - α) a (fun s ↦ f s - f a))
      (unitalRiemannLiouvilleIntegral (1 - α) a (intervalDeriv a b f) t) (Icc a b) t := by
  have hdiff : DifferentiableOn ℝ f (Icc a b) := hf.differentiableOn one_ne_zero
  have hdf_cont : ContinuousOn (intervalDeriv a b f) (Icc a b) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hsub_eq : ∀ s ∈ Icc a b, f s - f a =
      unitalRiemannLiouvilleIntegral 1 a (intervalDeriv a b f) s := fun s hs ↦ by
    rw [unitalRiemannLiouvilleIntegral_one_eq_setIntegral_Icc]
    rcases eq_or_lt_of_le hs.1 with rfl | has
    · rw [integral_Icc_eq_integral_Ioo, Ioo_self, setIntegral_empty, sub_self]
    · have hcongr : (∫ τ in Icc a s, intervalDeriv a b f τ) =
          ∫ τ in Icc a s, intervalDeriv a s f τ :=
        setIntegral_congr_fun measurableSet_Icc fun τ hτ ↦
          (intervalDeriv_mono_right has hs.2 hτ (hdiff τ ⟨hτ.1, hτ.2.trans hs.2⟩)).symm
      have hcont_s : ContinuousOn (intervalDeriv a s f) (Icc a s) :=
        (hdf_cont.mono (Icc_subset_Icc_right hs.2)).congr fun τ hτ ↦
          intervalDeriv_mono_right has hs.2 hτ (hdiff τ ⟨hτ.1, hτ.2.trans hs.2⟩)
      rw [hcongr, integral_intervalDeriv_eq_sub hs.1 (hdiff.mono (Icc_subset_Icc_right hs.2))
        hcont_s]
  have hderiv := hasDerivWithinAt_rl_integral_one hab.le hα₁ hdf_cont ht
  have heq : ∀ s ∈ Icc a b,
      unitalRiemannLiouvilleIntegral (1 - α) a (fun τ ↦ f τ - f a) s =
        unitalRiemannLiouvilleIntegral (1 - α) a
          (unitalRiemannLiouvilleIntegral 1 a (intervalDeriv a b f)) s :=
    fun s hs ↦ unitalRiemannLiouvilleIntegral_congr_Icc hsub_eq hs
  exact hderiv.congr heq (heq t ht)

/-- Every $C^1$ function on $[a, b]$ ($a < b$) admits a Caputo fractional derivative of order
$\alpha < 1$ on $[a, b]$. -/
theorem hasCaputoIntervalDerivOn_of_contDiffOn {α a b : ℝ} {f : ℝ → E}
    (hab : a < b) (hα₁ : α < 1) (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    HasCaputoIntervalDerivOn α a b f :=
  Or.inr fun t ht ↦
    (hasDerivWithinAt_caputo_of_contDiffOn (t := t) hab hα₁ hf ht).differentiableWithinAt

/-- Integral-of-derivative representation of the Caputo fractional derivative for $C^1$ functions:
if $a < b$, $0 < \alpha < 1$, and $f \in C^1([a, b], E)$, then for every $t \in [a, b]$,
${}^C D^\alpha_a f(t) = J^{1 - \alpha}_a(D^1 f)(t)$. -/
theorem caputoIntervalDeriv_eq_unitalRL_intervalDeriv {α a b : ℝ} {f : ℝ → E}
    (hab : a < b) (hα₀ : 0 < α) (hα₁ : α < 1) (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    ∀ t ∈ Icc a b,
      caputoIntervalDeriv α a b f t =
        unitalRiemannLiouvilleIntegral (1 - α) a (intervalDeriv a b f) t := by
  intro t ht
  rw [caputoIntervalDeriv_of_ne_zero hα₀.ne', rlIntervalDeriv_of_ne_zero hα₀.ne']
  exact intervalDeriv_eq_of_hasDerivWithinAt hab ht
    (hasDerivWithinAt_caputo_of_contDiffOn hab hα₁ hf ht)

end FractionalDerivBanach

/-! ### Section 2.4: Caputo Initial Value Problem and Volterra Integral Equivalence -/

section CaputoVolterra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Solution predicate for the Caputo fractional initial value problem
${}^C D^\alpha_a u(t) = f(t, u(t))$ ($t \in [a, b]$), $u(a) = u_0$, for $u \in C([a, b], E)$. -/
def IsCaputoIVPSolution (α a b : ℝ) (hab : a ≤ b) (f : ℝ × E → E) (u₀ : E)
    (u : C(Icc a b, E)) : Prop :=
  HasCaputoIntervalDerivOn α a b (IccExtend hab u) ∧
    ContinuousOn (caputoIntervalDeriv α a b (IccExtend hab u)) (Icc a b) ∧
    (∀ t : Icc a b, caputoIntervalDeriv α a b (IccExtend hab u) t.1 = f (t.1, u t)) ∧
    u ⟨a, left_mem_Icc.mpr hab⟩ = u₀

/-- Definitional unfolding of `IsCaputoIVPSolution`. -/
lemma isCaputoIVPSolution_def (α a b : ℝ) (hab : a ≤ b) (f : ℝ × E → E) (u₀ : E)
    (u : C(Icc a b, E)) :
    IsCaputoIVPSolution α a b hab f u₀ u =
      (HasCaputoIntervalDerivOn α a b (IccExtend hab u) ∧
        ContinuousOn (caputoIntervalDeriv α a b (IccExtend hab u)) (Icc a b) ∧
        (∀ t : Icc a b, caputoIntervalDeriv α a b (IccExtend hab u) t.1 = f (t.1, u t)) ∧
        u ⟨a, left_mem_Icc.mpr hab⟩ = u₀) := by rfl

@[simp, grind =]
theorem isCaputoIVPSolution_iff {α a b : ℝ} {hab : a ≤ b} {f : ℝ × E → E} {u₀ : E}
    {u : C(Icc a b, E)} :
    IsCaputoIVPSolution α a b hab f u₀ u ↔
      HasCaputoIntervalDerivOn α a b (IccExtend hab u) ∧
        ContinuousOn (caputoIntervalDeriv α a b (IccExtend hab u)) (Icc a b) ∧
        (∀ t : Icc a b, caputoIntervalDeriv α a b (IccExtend hab u) t.1 = f (t.1, u t)) ∧
        u ⟨a, left_mem_Icc.mpr hab⟩ = u₀ := by rfl

/-- Solution predicate for the Volterra integral equation
$u(t) = u_0 + J^\alpha_a(s \mapsto f(s, u(s)))(t)$ ($t \in [a, b]$) on $C([a, b], E)$. -/
def IsVolterraSolution (α a b : ℝ) (hab : a ≤ b) (f : ℝ × E → E) (u₀ : E)
    (u : C(Icc a b, E)) : Prop :=
  ∀ t : Icc a b,
    u t = u₀ + unitalRiemannLiouvilleIntegral α a (fun s ↦ f (s, IccExtend hab u s)) t.1

/-- Definitional unfolding of `IsVolterraSolution`. -/
lemma isVolterraSolution_def (α a b : ℝ) (hab : a ≤ b) (f : ℝ × E → E) (u₀ : E)
    (u : C(Icc a b, E)) :
    IsVolterraSolution α a b hab f u₀ u =
      ∀ t : Icc a b,
        u t = u₀ + unitalRiemannLiouvilleIntegral α a (fun s ↦ f (s, IccExtend hab u s)) t.1 := by
  rfl

@[simp, grind =]
theorem isVolterraSolution_iff {α a b : ℝ} {hab : a ≤ b} {f : ℝ × E → E} {u₀ : E}
    {u : C(Icc a b, E)} :
    IsVolterraSolution α a b hab f u₀ u ↔
      ∀ t : Icc a b,
        u t = u₀ + unitalRiemannLiouvilleIntegral α a (fun s ↦ f (s, IccExtend hab u s)) t.1 := by
  rfl

/-- Restriction of a `IsCaputoIVPSolution` on $[a, b]$ to any non-degenerate subinterval $[a, c]$
($a < c \le b$). -/
theorem IsCaputoIVPSolution.restrict_right {α a c b : ℝ} (hac : a < c) (hcb : c ≤ b)
    {f : ℝ × E → E} {u₀ : E} {u : C(Icc a b, E)}
    (hsol : IsCaputoIVPSolution α a b (hac.le.trans hcb) f u₀ u) :
    IsCaputoIVPSolution α a c hac.le f u₀
      (u.comp ⟨inclusion (Icc_subset_Icc_right hcb), continuous_inclusion _⟩) := by
  have hab : a ≤ b := hac.le.trans hcb
  let u_ac : C(Icc a c, E) := u.comp ⟨inclusion (Icc_subset_Icc_right hcb), continuous_inclusion _⟩
  obtain ⟨hhas, hcont, heq, hua⟩ := hsol
  have hext_eq : EqOn (IccExtend hac.le u_ac) (IccExtend hab u) (Icc a c) := fun s hs ↦ by
    rw [IccExtend_of_mem hac.le u_ac hs, IccExtend_of_mem hab u ⟨hs.1, hs.2.trans hcb⟩]
    rfl
  have ha_eq : IccExtend hac.le u_ac a = IccExtend hab u a :=
    hext_eq (left_mem_Icc.mpr hac.le)
  have hsub_eq : EqOn (fun s ↦ IccExtend hac.le u_ac s - IccExtend hac.le u_ac a)
      (fun s ↦ IccExtend hab u s - IccExtend hab u a) (Icc a c) := fun s hs ↦ by
    dsimp only
    rw [hext_eq hs, ha_eq]
  by_cases hα : α = 0
  · subst hα
    refine ⟨Or.inl rfl, ?_, fun t ↦ ?_, hua⟩
    · have hc : ContinuousOn (IccExtend hac.le u_ac) (Icc a c) :=
        (Continuous.Icc_extend' (h := hac.le) u_ac.continuous).continuousOn
      exact hc.congr fun s _ ↦ caputoIntervalDeriv_zero a c _ s
    · rw [caputoIntervalDeriv_zero, IccExtend_val]
      have ht := heq ⟨t.1, t.2.1, t.2.2.trans hcb⟩
      rwa [caputoIntervalDeriv_zero, IccExtend_val] at ht
  · have hdiff_ab : DifferentiableOn ℝ
        (unitalRiemannLiouvilleIntegral (1 - α) a (fun s ↦ IccExtend hab u s - IccExtend hab u a))
        (Icc a b) := (hasCaputoIntervalDerivOn_of_ne_zero hα).mp hhas
    have hrl_eq : EqOn
        (unitalRiemannLiouvilleIntegral (1 - α) a
          (fun s ↦ IccExtend hac.le u_ac s - IccExtend hac.le u_ac a))
        (unitalRiemannLiouvilleIntegral (1 - α) a
          (fun s ↦ IccExtend hab u s - IccExtend hab u a))
        (Icc a c) := fun s hs ↦ unitalRiemannLiouvilleIntegral_congr_Icc hsub_eq hs
    have hdiff_ac : DifferentiableOn ℝ
        (unitalRiemannLiouvilleIntegral (1 - α) a
          (fun s ↦ IccExtend hac.le u_ac s - IccExtend hac.le u_ac a)) (Icc a c) :=
      (hdiff_ab.mono (Icc_subset_Icc_right hcb)).congr hrl_eq
    have hcap_eq : ∀ s ∈ Icc a c,
        caputoIntervalDeriv α a c (IccExtend hac.le u_ac) s =
          caputoIntervalDeriv α a b (IccExtend hab u) s := fun s hs ↦ by
      rw [caputoIntervalDeriv_of_ne_zero hα, caputoIntervalDeriv_of_ne_zero hα,
        rlIntervalDeriv_of_ne_zero hα, rlIntervalDeriv_of_ne_zero hα,
        intervalDeriv_congr hrl_eq hs,
        intervalDeriv_mono_right hac hcb hs (hdiff_ab s ⟨hs.1, hs.2.trans hcb⟩)]
    refine ⟨Or.inr hdiff_ac, (hcont.mono (Icc_subset_Icc_right hcb)).congr hcap_eq, fun t ↦ ?_,
      hua⟩
    rw [hcap_eq t.1 t.2]
    exact heq ⟨t.1, t.2.1, t.2.2.trans hcb⟩

/-- Restriction of a `IsVolterraSolution` on $[a, b]$ to any subinterval $[a, c]$
($a \le c \le b$). -/
theorem IsVolterraSolution.restrict_right {α a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    {f : ℝ × E → E} {u₀ : E} {u : C(Icc a b, E)}
    (hvolt : IsVolterraSolution α a b (hac.trans hcb) f u₀ u) :
    IsVolterraSolution α a c hac f u₀
      (u.comp ⟨inclusion (Icc_subset_Icc_right hcb), continuous_inclusion _⟩) := by
  intro t
  have hab : a ≤ b := hac.trans hcb
  let u_ac : C(Icc a c, E) := u.comp ⟨inclusion (Icc_subset_Icc_right hcb), continuous_inclusion _⟩
  have hcongr : unitalRiemannLiouvilleIntegral α a (fun s ↦ f (s, IccExtend hac u_ac s)) t.1 =
      unitalRiemannLiouvilleIntegral α a (fun s ↦ f (s, IccExtend hab u s)) t.1 :=
    unitalRiemannLiouvilleIntegral_congr_Icc (fun s hs ↦ by
      rw [IccExtend_of_mem hac u_ac hs, IccExtend_of_mem hab u ⟨hs.1, hs.2.trans hcb⟩]
      rfl) t.2
  rw [hcongr]
  exact hvolt ⟨t.1, t.2.1, t.2.2.trans hcb⟩

end CaputoVolterra

section CaputoVolterraBanach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Equivalence between the Caputo fractional initial value problem and the associated Volterra
integral equation on a real Banach space $E$ under continuity of the composite right-hand side
$t \mapsto f(t, u(t))$ on $[a, b]$ ($a < b$, $0 < \alpha < 1$). -/
theorem isCaputoIVPSolution_iff_isVolterraSolution {α a b : ℝ} {f : ℝ × E → E} {u₀ : E}
    {u : C(Icc a b, E)} (hab : a < b) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hfu : ContinuousOn (fun t : ℝ ↦ f (t, IccExtend hab.le u t)) (Icc a b)) :
    IsCaputoIVPSolution α a b hab.le f u₀ u ↔ IsVolterraSolution α a b hab.le f u₀ u := by
  let uext : ℝ → E := IccExtend hab.le u
  let z : ℝ → E := fun s ↦ f (s, uext s)
  have huext_cont : ContinuousOn uext (Icc a b) :=
    (Continuous.Icc_extend' (h := hab.le) u.continuous).continuousOn
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα₁
  constructor
  · rintro ⟨hhas, _, hcap_eq, hu_a⟩ t
    let v : ℝ → E := fun s ↦ uext s - uext a
    have hv_cont : ContinuousOn v (Icc a b) := huext_cont.sub continuousOn_const
    let g : ℝ → E := unitalRiemannLiouvilleIntegral (1 - α) a v
    have hg_diff : DifferentiableOn ℝ g (Icc a b) :=
      (hasCaputoIntervalDerivOn_of_ne_zero hα₀.ne').mp hhas
    have hdg_eq : ∀ s ∈ Icc a b, intervalDeriv a b g s = z s := fun s hs ↦ by
      have hc := hcap_eq ⟨s, hs⟩
      rw [caputoIntervalDeriv_of_ne_zero hα₀.ne', rlIntervalDeriv_of_ne_zero hα₀.ne'] at hc
      simpa [g, v, z, uext, IccExtend_of_mem hab.le u hs] using hc
    have hgz : ∀ s ∈ Icc a b, unitalRiemannLiouvilleIntegral 1 a z s = g s := fun s hs ↦ by
      rw [unitalRiemannLiouvilleIntegral_one_eq_setIntegral_Icc]
      rcases eq_or_lt_of_le hs.1 with rfl | has
      · simp [g, unitalRiemannLiouvilleIntegral_of_pos h1α_pos]
      · have hcongr : (∫ τ in Icc a s, z τ) = ∫ τ in Icc a s, intervalDeriv a s g τ :=
          setIntegral_congr_fun measurableSet_Icc fun τ hτ ↦ by
            have hτ_ab : τ ∈ Icc a b := ⟨hτ.1, hτ.2.trans hs.2⟩
            rw [intervalDeriv_mono_right has hs.2 hτ (hg_diff τ hτ_ab), hdg_eq τ hτ_ab]
        have hcont_s : ContinuousOn (intervalDeriv a s g) (Icc a s) :=
          (hfu.mono (Icc_subset_Icc_right hs.2)).congr fun τ hτ ↦ by
            have hτ_ab : τ ∈ Icc a b := ⟨hτ.1, hτ.2.trans hs.2⟩
            rw [intervalDeriv_mono_right has hs.2 hτ (hg_diff τ hτ_ab), hdg_eq τ hτ_ab]
        have hg_a : g a = 0 := by simp [g, unitalRiemannLiouvilleIntegral_of_pos h1α_pos]
        rw [hcongr, integral_intervalDeriv_eq_sub hs.1 (hg_diff.mono (Icc_subset_Icc_right hs.2))
          hcont_s, hg_a, sub_zero]
    have h1v : EqOn (unitalRiemannLiouvilleIntegral 1 a v)
        (unitalRiemannLiouvilleIntegral 1 a (unitalRiemannLiouvilleIntegral α a z)) (Icc a b) :=
      fun s hs ↦ by
        have hc₁ := (unitalRiemannLiouvilleIntegral_comp_of_continuousOn hα₀.le h1α_pos.le
          hv_cont hs).1
        rw [add_sub_cancel] at hc₁
        have hc₂ : unitalRiemannLiouvilleIntegral α a g s =
            unitalRiemannLiouvilleIntegral α a (unitalRiemannLiouvilleIntegral 1 a z) s :=
          unitalRiemannLiouvilleIntegral_congr_Icc (fun τ hτ ↦ (hgz τ hτ).symm) hs
        have hc₃ := unitalRiemannLiouvilleIntegral_comp_of_continuousOn hα₀.le zero_le_one hfu hs
        rw [← hc₁, hc₂, hc₃.1, ← hc₃.2]
    have hv_eq : v t.1 = unitalRiemannLiouvilleIntegral α a z t.1 := by
      have hlhs := rlIntervalDeriv_comp_unitalRiemannLiouvilleIntegral_one hab hα₀ hα₁ hv_cont
        t.1 t.2
      have hrhs := rlIntervalDeriv_comp_unitalRiemannLiouvilleIntegral_one hab hα₀ hα₁
        (continuousOn_unitalRiemannLiouvilleIntegral hab.le hα₀.le hfu) t.1 t.2
      have hmid : rlIntervalDeriv (1 - α) a b
          (rlIntervalDeriv α a b (unitalRiemannLiouvilleIntegral 1 a v)) t.1 =
          rlIntervalDeriv (1 - α) a b (rlIntervalDeriv α a b
            (unitalRiemannLiouvilleIntegral 1 a (unitalRiemannLiouvilleIntegral α a z))) t.1 :=
        rlIntervalDeriv_congr (fun s hs ↦ rlIntervalDeriv_congr h1v hs) t.2
      rw [← hlhs, hmid, hrhs]
    have hu_t : uext t.1 = u t := IccExtend_val hab.le u t
    have hu_a' : uext a = u₀ := by simp [uext, hu_a]
    dsimp only [v] at hv_eq
    rw [hu_t, hu_a'] at hv_eq
    rw [← hv_eq, add_sub_cancel]
  · intro hvolt
    have hu_a : u ⟨a, left_mem_Icc.mpr hab.le⟩ = u₀ := by
      have h0 := hvolt ⟨a, left_mem_Icc.mpr hab.le⟩
      simpa [unitalRiemannLiouvilleIntegral_of_pos hα₀] using h0
    have hsub_eq : EqOn (fun s ↦ uext s - uext a) (unitalRiemannLiouvilleIntegral α a z)
        (Icc a b) := fun s hs ↦ by
      dsimp only
      have hs_eq := hvolt ⟨s, hs⟩
      have hu_s : uext s = u ⟨s, hs⟩ := IccExtend_of_mem hab.le u hs
      have hu_a' : uext a = u₀ := by simp [uext, hu_a]
      rw [hu_s, hu_a', hs_eq, add_sub_cancel_left]
    have hhas : HasCaputoIntervalDerivOn α a b uext := by
      rw [hasCaputoIntervalDerivOn_iff_hasRLIntervalDerivOn, hasRLIntervalDerivOn_congr hsub_eq]
      exact hasRLIntervalDerivOn_unitalRiemannLiouvilleIntegral hα₀ hα₁ hfu
    have hcap_z : ∀ s ∈ Icc a b, caputoIntervalDeriv α a b uext s = z s := fun s hs ↦ by
      rw [caputoIntervalDeriv_of_ne_zero hα₀.ne', rlIntervalDeriv_congr hsub_eq hs]
      exact rlIntervalDeriv_unitalRiemannLiouvilleIntegral hab hα₀ hα₁ hfu s hs
    refine ⟨hhas, hfu.congr hcap_z, fun t ↦ ?_, hu_a⟩
    rw [hcap_z t.1 t.2]
    simp [z, uext]

/-- Domain-localized Caputo–Volterra equivalence: if $f$ is continuous on $[a, b] \times S$ and
$u(t) \in S$ for all $t \in [a, b]$, then `IsCaputoIVPSolution` and `IsVolterraSolution` are
equivalent on $C([a, b], E)$ ($a < b$, $0 < \alpha < 1$). -/
theorem isCaputoIVPSolution_iff_volterra_of_continuousOn {α a b : ℝ} {S : Set E}
    {f : ℝ × E → E} {u₀ : E} {u : C(Icc a b, E)}
    (hab : a < b) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hf : ContinuousOn f (Icc a b ×ˢ S)) (huS : ∀ t : Icc a b, u t ∈ S) :
    IsCaputoIVPSolution α a b hab.le f u₀ u ↔ IsVolterraSolution α a b hab.le f u₀ u := by
  refine isCaputoIVPSolution_iff_isVolterraSolution hab hα₀ hα₁ ?_
  have hext_cont : ContinuousOn (IccExtend hab.le u) (Icc a b) :=
    (Continuous.Icc_extend' (h := hab.le) u.continuous).continuousOn
  refine hf.comp (continuousOn_id.prodMk hext_cont) fun t ht ↦ ?_
  exact ⟨ht, by simpa [IccExtend_of_mem hab.le u ht] using huS ⟨t, ht⟩⟩

/-- Equivalence between the Caputo fractional initial value problem and the associated Volterra
integral equation on $C([a, b], E)$ for a globally continuous right-hand side
$f : \mathbb{R} \times E \to E$ ($a < b$, $0 < \alpha < 1$). -/
theorem isCaputoIVPSolution_iff_volterra_of_continuous {α a b : ℝ}
    {f : ℝ × E → E} {u₀ : E} {u : C(Icc a b, E)}
    (hab : a < b) (hα₀ : 0 < α) (hα₁ : α < 1) (hf : Continuous f) :
    IsCaputoIVPSolution α a b hab.le f u₀ u ↔ IsVolterraSolution α a b hab.le f u₀ u :=
  isCaputoIVPSolution_iff_isVolterraSolution hab hα₀ hα₁
    (hf.comp (continuous_id.prodMk (Continuous.Icc_extend' (h := hab.le)
      u.continuous))).continuousOn

/-- Explicit non-vacuity witness on any real Banach space $E$: for $a < b$, $0 < \alpha < 1$, and
any $u_0, v \in E$, the power profile $u(t) = u_0 + \frac{(t - a)^\alpha}{\Gamma(\alpha + 1)} v$
belongs to $C([a, b], E)$ and solves the Caputo initial value problem with constant right-hand side
$f(t, x) = v$. -/
theorem exists_isCaputoIVPSolution_const {α a b : ℝ} (hab : a < b) (hα₀ : 0 < α) (hα₁ : α < 1)
    (u₀ v : E) :
    ∃ u : C(Icc a b, E),
      (∀ t : Icc a b, u t = u₀ + ((t.1 - a) ^ α / Real.Gamma (α + 1)) • v) ∧
      IsCaputoIVPSolution α a b hab.le (fun _ ↦ v) u₀ u := by
  let u : C(Icc a b, E) :=
    ⟨fun t ↦ u₀ + ((t.1 - a) ^ α / Real.Gamma (α + 1)) • v, by
      refine continuous_const.add (((Continuous.rpow_const
        (continuous_subtype_val.sub continuous_const) fun t ↦ Or.inr hα₀.le).div_const _).smul
        continuous_const)⟩
  refine ⟨u, fun _ ↦ rfl, ?_⟩
  rw [isCaputoIVPSolution_iff_volterra_of_continuous hab hα₀ hα₁ continuous_const,
    isVolterraSolution_iff]
  intro t
  rw [unitalRiemannLiouvilleIntegral_of_pos hα₀, riemannLiouvilleIntegral_const hα₀ t.2.1 v]
  rfl

end CaputoVolterraBanach

end Papers.arxiv_2511_01944
