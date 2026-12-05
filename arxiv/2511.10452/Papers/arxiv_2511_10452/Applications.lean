module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo G. de Diego, Georg Stadler,
   "Learning parameter-dependent shear viscosity from data, with application to sea and land
   ice", arXiv:2511.10452, https://arxiv.org/abs/2511.10452. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10452.Isotropy
public import Papers.arxiv_2511_10452.NeuralInference
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Land Ice (Glen's Law) and Sea Ice (Hibler Viscous-Plastic) Rheology Applications

Formalizes under standard Lean axioms the continuum models, constitutive properties, BVP
reductions, and benchmark parameter witnesses for land ice and sea ice from Sections 3 and 4 of
Gonzalo G. de Diego and Georg Stadler (*Learning parameter-dependent shear viscosity from data,
with application to sea and land ice*, `arXiv:2511.10452`).

## Main declarations

- **Land ice (`LandIceGlensLaw`, `InclinedSlabAndFriction`)**:
  `arrheniusFluidity`, `glensLawViscosity`, `glensLawStressOrderIso`, `glensLawStressInv`,
  `inclinedSlabForce`, `IsInclinedSlabSolution`, `inclinedSlabSolutionGlens`,
  `basalFrictionTangential`, and `glensBenchmark_properties` (positivity, smoothness,
  shear-thinning, stress monotonicity, zero `monotonicityPenalty`, coercivity, `C²` existence and
  uniqueness of the inclined-slab BVP, and basal friction dissipativity).
- **Sea ice (`SeaIceContinuumAndDrag`, `HiblerViscousPlastic`)**:
  `seaIceMassResidual`, `divergence2_shearFlow_eq_zero`, `strainRate2_shearFlow_eq`,
  `principalInvariants2_shearFlow_eq`, `seaIceDragForce2`, `seaIceDragForce1D`,
  `seaIceDragPotential1D`, `hatOceanVelocity`, `hiblerIceStrength`, `hiblerDelta`, `hiblerPsi1`,
  `hiblerPsi2`, `hiblerShearViscosity1D`, and `seaIceBenchmark_properties` (2D isotropy,
  dissipativity, elliptical yield identity/bound, 1D reduction, shear-thinning, stress
  monotonicity, plastic yield limits, zero `monotonicityPenalty`, and strict drag concavity).

## Source correspondence

From `main.tex` (`arXiv:2511.10452`) and `figures/slab.tex`:
- **Section 3 (lines 467–604) & `figures/slab.tex`**: Regularized Glen's law (eq. (474)),
  Arrhenius fluidity `B(T)` (eq. (480)), parameters (line 483), tilted-slab body force
  `\bff = (\sin \alpha, -\cos \alpha)` (line 499, `figures/slab.tex`), 1D momentum BVP
  (eqs. (505), (511), (512)), surface velocity `u_max` (line 515), and Arolla basal friction
  `\bsigma_{nt} = -C |\bu_t|^{1/n - 1} \bu_t` (eq. (588), line 591).
- **Section 4 (lines 605–762)**: Sea-ice momentum balance (eq. (610)), mass conservation
  (eq. (616)), parameters (line 613), 1D drag reduction (eq. (638)), hat ocean velocity profile
  (eq. (656)), Hibler `\psi_1, \psi_2` (eq. (668)), `\Delta` (eq. (674)), `p(A)` (eq. (681)),
  1D shear viscosity `\psi(|\dot{\gamma}|, A)` (eq. (687)), and free-drift sensitivity
  (Section 5.2, line 775).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2511_10452

/-! ### 1. Land Ice: Arrhenius Fluidity and Regularized Glen's Law -/

section LandIceGlensLaw

/-- Temperature-dependent Arrhenius fluidity factor `B(T) = B₀ * exp (q * (1 / T - 1 / Tref))`. -/
def arrheniusFluidity (B₀ q Tref T : ℝ) : ℝ := B₀ * Real.exp (q * (1 / T - 1 / Tref))

theorem arrheniusFluidity_def (B₀ q Tref T : ℝ) :
    arrheniusFluidity B₀ q Tref T = B₀ * Real.exp (q * (1 / T - 1 / Tref)) := rfl

@[simp, grind =] theorem arrheniusFluidity_at_ref (B₀ q Tref : ℝ) :
    arrheniusFluidity B₀ q Tref Tref = B₀ := by simp [arrheniusFluidity_def]

theorem arrheniusFluidity_pos {B₀ : ℝ} (hB₀ : 0 < B₀) (q Tref T : ℝ) :
    0 < arrheniusFluidity B₀ q Tref T := mul_pos hB₀ (Real.exp_pos _)

theorem arrheniusFluidity_nonneg {B₀ : ℝ} (hB₀ : 0 ≤ B₀) (q Tref T : ℝ) :
    0 ≤ arrheniusFluidity B₀ q Tref T := mul_nonneg hB₀ (Real.exp_pos _).le

/-- For `0 < B₀` and `0 < q`, `arrheniusFluidity` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_arrheniusFluidity {B₀ q : ℝ} (hB₀ : 0 < B₀) (hq : 0 < q) (Tref : ℝ) :
    StrictAntiOn (arrheniusFluidity B₀ q Tref) (Set.Ioi 0) := fun T₁ hT₁ T₂ hT₂ hlt ↦ by
  rw [arrheniusFluidity_def, arrheniusFluidity_def]
  have hinv : 1 / T₂ < 1 / T₁ := one_div_lt_one_div_of_lt hT₁ hlt
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) hB₀

/-- Smoothness (`C^∞`) of `arrheniusFluidity` on `(0, ∞)`. -/
theorem contDiffOn_arrheniusFluidity (B₀ q Tref : ℝ) :
    ContDiffOn ℝ ⊤ (arrheniusFluidity B₀ q Tref) (Set.Ioi 0) :=
  contDiffOn_const.mul ((contDiffOn_const.mul
    ((contDiffOn_const.div contDiffOn_id fun _ (hT : 0 < _) ↦ hT.ne').sub
      contDiffOn_const)).exp)

/-- Regularized Glen's law shear viscosity `ψ(s, T) = B(T) * (s² + ε²)^((1 - n) / (2 * n))`. -/
def glensLawViscosity (B₀ q Tref n ε s T : ℝ) : ℝ :=
  arrheniusFluidity B₀ q Tref T * (s ^ 2 + ε ^ 2) ^ ((1 - n) / (2 * n))

theorem glensLawViscosity_def (B₀ q Tref n ε s T : ℝ) :
    glensLawViscosity B₀ q Tref n ε s T =
      arrheniusFluidity B₀ q Tref T * (s ^ 2 + ε ^ 2) ^ ((1 - n) / (2 * n)) := rfl

@[simp, grind =] theorem glensLawViscosity_neg_strain (B₀ q Tref n ε s T : ℝ) :
    glensLawViscosity B₀ q Tref n ε (-s) T = glensLawViscosity B₀ q Tref n ε s T := by
  simp [glensLawViscosity_def]

@[simp, grind =] theorem glensLawViscosity_abs (B₀ q Tref n ε s T : ℝ) :
    glensLawViscosity B₀ q Tref n ε |s| T = glensLawViscosity B₀ q Tref n ε s T := by
  simp [glensLawViscosity_def, sq_abs]

theorem glensLawViscosity_pos {B₀ ε : ℝ} (hB₀ : 0 < B₀) (hε : 0 < ε) (q Tref n s T : ℝ) :
    0 < glensLawViscosity B₀ q Tref n ε s T :=
  mul_pos (arrheniusFluidity_pos hB₀ q Tref T) (Real.rpow_pos_of_pos (by positivity) _)

theorem glensLawViscosity_nonneg {B₀ ε : ℝ} (hB₀ : 0 ≤ B₀) (hε : 0 < ε) (q Tref n s T : ℝ) :
    0 ≤ glensLawViscosity B₀ q Tref n ε s T :=
  mul_nonneg (arrheniusFluidity_nonneg hB₀ q Tref T) (Real.rpow_pos_of_pos (by positivity) _).le

theorem glensLawViscosity_zero_strain (B₀ q Tref n ε T : ℝ) :
    glensLawViscosity B₀ q Tref n ε 0 T =
      arrheniusFluidity B₀ q Tref T * (ε ^ 2) ^ ((1 - n) / (2 * n)) := by
  simp [glensLawViscosity_def]

/-- For `0 ≤ B₀`, `1 ≤ n`, `0 < ε`, viscosity is bounded above by its zero-strain value. -/
theorem glensLawViscosity_le_zero_strain {B₀ n ε : ℝ} (hB₀ : 0 ≤ B₀) (hn : 1 ≤ n) (hε : 0 < ε)
    (q Tref s T : ℝ) :
    glensLawViscosity B₀ q Tref n ε s T ≤ glensLawViscosity B₀ q Tref n ε 0 T := by
  rw [glensLawViscosity_def, glensLawViscosity_zero_strain]
  have hpow : (1 - n) / (2 * n) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [sq_nonneg s]) hpow)
    (arrheniusFluidity_nonneg hB₀ q Tref T)

/-- Shear-thinning: for `0 < B₀`, `1 < n`, `0 < ε`, `glensLawViscosity` is strictly decreasing on
`[0, ∞)`. -/
theorem strictAntiOn_glensLawViscosity {B₀ n ε : ℝ} (hB₀ : 0 < B₀) (hn : 1 < n) (hε : 0 < ε)
    (q Tref T : ℝ) :
    StrictAntiOn (fun s ↦ glensLawViscosity B₀ q Tref n ε s T) (Set.Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  dsimp only; rw [glensLawViscosity_def, glensLawViscosity_def]
  have hsq : s₁ ^ 2 + ε ^ 2 < s₂ ^ 2 + ε ^ 2 := by
    have h1 : s₁ ^ 2 < s₂ ^ 2 := sq_lt_sq' (by linarith [mem_Ici.mp hs₁]) hlt; linarith
  have hexp : (1 - n) / (2 * n) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg (by positivity) hsq hexp)
    (arrheniusFluidity_pos hB₀ q Tref T)

/-- Smoothness (`C^∞`) of `s ↦ glensLawViscosity ... s T` on `ℝ` when `0 < ε`. -/
theorem contDiff_glensLawViscosity_strain (B₀ q Tref n : ℝ) {ε : ℝ} (hε : 0 < ε) (T : ℝ) :
    ContDiff ℝ ⊤ (fun s : ℝ ↦ glensLawViscosity B₀ q Tref n ε s T) :=
  contDiff_const.mul
    (((contDiff_id.pow 2).add contDiff_const).rpow_const_of_ne fun _ ↦ by positivity)

/-- Joint `C^∞` smoothness of `(s, T) ↦ glensLawViscosity ... s T` on `ℝ × (0, ∞)`. -/
theorem contDiffOn_glensLawViscosity (B₀ q Tref n : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ glensLawViscosity B₀ q Tref n ε p.1 p.2)
      (Set.univ ×ˢ Set.Ioi 0) :=
  ((contDiffOn_arrheniusFluidity B₀ q Tref).comp
    (contDiff_snd.contDiffOn (s := Set.univ ×ˢ Set.Ioi 0))
    fun _ (hp : _ ∈ Set.univ ×ˢ Set.Ioi 0) ↦ hp.2).mul
    ((((contDiff_fst.pow 2).add contDiff_const).rpow_const_of_ne
      fun _ ↦ by positivity).contDiffOn)

theorem glensLawStress_neg (B₀ q Tref n ε s T : ℝ) :
    glensLawViscosity B₀ q Tref n ε (-s) T * (-s) =
      -(glensLawViscosity B₀ q Tref n ε s T * s) := by
  rw [glensLawViscosity_neg_strain, mul_neg]

theorem glensLawStress_zero (B₀ q Tref n ε T : ℝ) :
    glensLawViscosity B₀ q Tref n ε 0 T * 0 = 0 := mul_zero _

/-- Exact derivative of `s ↦ glensLawViscosity ... s T * s`. -/
theorem hasDerivAt_glensLawStress (B₀ q Tref : ℝ) {n ε : ℝ} (hn : 0 < n) (hε : 0 < ε)
    (T s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ glensLawViscosity B₀ q Tref n ε r T * r)
      (arrheniusFluidity B₀ q Tref T * (s ^ 2 + ε ^ 2) ^ ((1 - n) / (2 * n) - 1) *
        (s ^ 2 / n + ε ^ 2)) s := by
  set p : ℝ := (1 - n) / (2 * n)
  set B : ℝ := arrheniusFluidity B₀ q Tref T
  have hpos : 0 < s ^ 2 + ε ^ 2 := by positivity
  have hbase : HasDerivAt (fun r : ℝ ↦ r ^ 2 + ε ^ 2) (2 * s) s := by
    convert (hasDerivAt_pow 2 s).add_const (ε ^ 2) using 1; ring
  have hrpow : HasDerivAt (fun r : ℝ ↦ (r ^ 2 + ε ^ 2) ^ p)
      (p * (s ^ 2 + ε ^ 2) ^ (p - 1) * (2 * s)) s := by
    simpa [Function.comp_def, mul_assoc] using
      (Real.hasDerivAt_rpow_const (p := p) (Or.inl hpos.ne')).comp s hbase
  have hid : HasDerivAt (fun r : ℝ ↦ r) 1 s := hasDerivAt_id s
  have hscaled := (hrpow.fun_mul hid).const_mul B
  have hdecomp : (s ^ 2 + ε ^ 2) ^ p = (s ^ 2 + ε ^ 2) ^ (p - 1) * (s ^ 2 + ε ^ 2) := by
    rw [Real.rpow_sub_one hpos.ne', div_mul_cancel₀ _ hpos.ne']
  have hp : 2 * p + 1 = 1 / n := by dsimp only [p]; field_simp [hn.ne']; ring
  have halg : B * (p * (s ^ 2 + ε ^ 2) ^ (p - 1) * (2 * s) * s + (s ^ 2 + ε ^ 2) ^ p * 1) =
      B * (s ^ 2 + ε ^ 2) ^ (p - 1) * (s ^ 2 / n + ε ^ 2) := by
    rw [hdecomp]
    calc B * (p * (s ^ 2 + ε ^ 2) ^ (p - 1) * (2 * s) * s +
          (s ^ 2 + ε ^ 2) ^ (p - 1) * (s ^ 2 + ε ^ 2) * 1)
        = B * (s ^ 2 + ε ^ 2) ^ (p - 1) * ((2 * p + 1) * s ^ 2 + ε ^ 2) := by ring
      _ = B * (s ^ 2 + ε ^ 2) ^ (p - 1) * (s ^ 2 / n + ε ^ 2) := by rw [hp]; ring
  have hfun : (fun r : ℝ ↦ B * ((r ^ 2 + ε ^ 2) ^ p * r)) =
      fun r : ℝ ↦ glensLawViscosity B₀ q Tref n ε r T * r := funext fun r ↦ by
    simp only [glensLawViscosity_def, B, p, mul_assoc]
  rw [hfun, halg] at hscaled; exact hscaled

private lemma glens_deriv_factor_pos {B₀ n ε : ℝ} (hB₀ : 0 < B₀) (hn : 0 < n) (hε : 0 < ε)
    (q Tref T s : ℝ) :
    0 < arrheniusFluidity B₀ q Tref T * (s ^ 2 + ε ^ 2) ^ ((1 - n) / (2 * n) - 1) *
      (s ^ 2 / n + ε ^ 2) :=
  mul_pos (mul_pos (arrheniusFluidity_pos hB₀ q Tref T) (Real.rpow_pos_of_pos (by positivity) _))
    (add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg s) hn.le) (sq_pos_of_pos hε))

/-- Positivity of the derivative of `s ↦ glensLawViscosity ... s T * s` everywhere on `ℝ`. -/
theorem deriv_glensLawStress_pos {B₀ n ε : ℝ} (hB₀ : 0 < B₀) (hn : 0 < n) (hε : 0 < ε)
    (q Tref T s : ℝ) :
    0 < deriv (fun r : ℝ ↦ glensLawViscosity B₀ q Tref n ε r T * r) s := by
  rw [(hasDerivAt_glensLawStress B₀ q Tref hn hε T s).deriv]
  exact glens_deriv_factor_pos hB₀ hn hε q Tref T s

/-- Strict monotonicity of `s ↦ glensLawViscosity ... s T * s` on `ℝ`. -/
theorem strictMono_glensLawStress {B₀ n ε : ℝ} (hB₀ : 0 < B₀) (hn : 0 < n) (hε : 0 < ε)
    (q Tref T : ℝ) :
    StrictMono (fun s : ℝ ↦ glensLawViscosity B₀ q Tref n ε s T * s) :=
  strictMono_of_deriv_pos fun s ↦ deriv_glensLawStress_pos hB₀ hn hε q Tref T s

/-- Regularized Glen's law incurs zero `monotonicityPenalty` on any `Q ⊆ ℝ²`. -/
theorem monotonicityPenalty_glensLawViscosity_eq_zero {B₀ n ε : ℝ} (hB₀ : 0 < B₀) (hn : 0 < n)
    (hε : 0 < ε) (q Tref : ℝ) (Q : Set (ℝ × ℝ)) :
    monotonicityPenalty (fun s T ↦ glensLawViscosity B₀ q Tref n ε s T) Q = 0 := by
  refine monotonicityPenalty_eq_zero_of_nonneg _ fun p _ ↦ ?_
  have hfun : (fun γ : ℝ ↦ glensLawViscosity B₀ q Tref n ε |γ| p.2 * γ) =
      fun γ : ℝ ↦ glensLawViscosity B₀ q Tref n ε γ p.2 * γ := funext fun γ ↦ by
    rw [glensLawViscosity_abs]
  rw [hfun]; exact (deriv_glensLawStress_pos hB₀ hn hε q Tref p.2 p.1).le

/-- Coercivity at `+∞` of the Glen's law stress-strain map for `0 < B₀`, `0 < n`, `0 < ε`. -/
theorem tendsto_glensLawStress_atTop {B₀ n ε : ℝ} (hB₀ : 0 < B₀) (hn : 0 < n) (hε : 0 < ε)
    (q Tref T : ℝ) :
    Tendsto (fun s : ℝ ↦ glensLawViscosity B₀ q Tref n ε s T * s) atTop atTop := by
  set B : ℝ := arrheniusFluidity B₀ q Tref T
  set p : ℝ := (1 - n) / (2 * n)
  have hB : 0 < B := arrheniusFluidity_pos hB₀ q Tref T
  rcases le_or_gt n 1 with hn1 | hn1
  · have hp : 0 ≤ p := div_nonneg (by linarith) (by linarith)
    refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop hB)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    have hrpow : 1 ≤ (s ^ 2 + ε ^ 2) ^ p := Real.one_le_rpow (by nlinarith [sq_nonneg ε]) hp
    rw [glensLawViscosity_def]; change B * s ≤ B * (s ^ 2 + ε ^ 2) ^ p * s
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB.le hrpow)
      (by linarith : 0 ≤ s)
  · have hp : p < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
    set c : ℝ := B * (2 : ℝ) ^ p
    refine tendsto_atTop_mono' atTop ?_ ((tendsto_rpow_atTop (one_div_pos.mpr hn)).const_mul_atTop
      (mul_pos hB (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) p)))
    filter_upwards [eventually_ge_atTop ε] with s hs
    have hs_pos : 0 < s := lt_of_lt_of_le hε hs
    have hrpow_ge : (2 * s ^ 2) ^ p ≤ (s ^ 2 + ε ^ 2) ^ p :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [sq_le_sq' (by linarith) hs]) hp.le
    have hsplit : (2 * s ^ 2) ^ p = (2 : ℝ) ^ p * s ^ (2 * p) := by
      rw [Real.mul_rpow (by norm_num) (sq_nonneg s), ← Real.rpow_natCast s 2,
        ← Real.rpow_mul hs_pos.le]; simp [mul_comm]
    have hexp : 2 * p + 1 = 1 / n := by dsimp only [p]; field_simp [hn.ne']; ring
    have hprod : c * s ^ (1 / n) = B * ((2 * s ^ 2) ^ p * s) := by
      rw [hsplit, mul_assoc ((2 : ℝ) ^ p), ← Real.rpow_add_one hs_pos.ne', hexp]
      dsimp only [c]; ring
    rw [hprod, glensLawViscosity_def]
    change B * ((2 * s ^ 2) ^ p * s) ≤ B * (s ^ 2 + ε ^ 2) ^ p * s
    rw [mul_assoc B ((s ^ 2 + ε ^ 2) ^ p) s]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrpow_ge hs_pos.le) hB.le

/-- Coercivity at `-∞` of the Glen's law stress-strain map. -/
theorem tendsto_glensLawStress_atBot {B₀ n ε : ℝ} (hB₀ : 0 < B₀) (hn : 0 < n) (hε : 0 < ε)
    (q Tref T : ℝ) :
    Tendsto (fun s : ℝ ↦ glensLawViscosity B₀ q Tref n ε s T * s) atBot atBot := by
  have hneg : (fun s : ℝ ↦ glensLawViscosity B₀ q Tref n ε s T * s) =
      fun s : ℝ ↦ -(glensLawViscosity B₀ q Tref n ε (-s) T * (-s)) := funext fun s ↦ by
    rw [glensLawStress_neg, neg_neg]
  rw [hneg]
  exact tendsto_neg_atTop_atBot.comp
    ((tendsto_glensLawStress_atTop hB₀ hn hε q Tref T).comp tendsto_neg_atBot_atTop)

/-- Surjectivity of the Glen's law stress-strain map onto `ℝ`. -/
theorem surjective_glensLawStress {B₀ n ε : ℝ} (hB₀ : 0 < B₀) (hn : 0 < n) (hε : 0 < ε)
    (q Tref T : ℝ) :
    Function.Surjective (fun s : ℝ ↦ glensLawViscosity B₀ q Tref n ε s T * s) := by
  intro τ
  set g : ℝ → ℝ := fun s ↦ glensLawViscosity B₀ q Tref n ε s T * s
  have hcont : Continuous g :=
    ((contDiff_glensLawViscosity_strain B₀ q Tref n hε T).continuous).mul continuous_id
  obtain ⟨a, ha⟩ := (tendsto_atBot.mp (tendsto_glensLawStress_atBot hB₀ hn hε q Tref T) τ).exists
  obtain ⟨b, hb⟩ := (tendsto_atTop.mp (tendsto_glensLawStress_atTop hB₀ hn hε q Tref T) τ).exists
  rcases le_total a b with hab | hab
  · obtain ⟨s, _, hs⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨ha, hb⟩; exact ⟨s, hs⟩
  · have hba : g b ≤ g a := (strictMono_glensLawStress hB₀ hn hε q Tref T).monotone hab
    dsimp only [g] at hba; exact ⟨a, le_antisymm ha (hb.trans hba)⟩

/-- Order isomorphism `ℝ ≃o ℝ` induced by the Glen's law stress-strain map. -/
def glensLawStressOrderIso (B₀ q Tref n ε T : ℝ) (hB₀ : 0 < B₀) (hn : 0 < n) (hε : 0 < ε) :
    ℝ ≃o ℝ :=
  { toEquiv := Equiv.ofBijective (fun s : ℝ ↦ glensLawViscosity B₀ q Tref n ε s T * s)
      ⟨(strictMono_glensLawStress hB₀ hn hε q Tref T).injective,
        surjective_glensLawStress hB₀ hn hε q Tref T⟩
    map_rel_iff' := (strictMono_glensLawStress hB₀ hn hε q Tref T).le_iff_le }

/-- Inverse stress-to-strain-rate map for regularized Glen's law. -/
def glensLawStressInv (B₀ q Tref n ε T : ℝ) (hB₀ : 0 < B₀) (hn : 0 < n) (hε : 0 < ε) : ℝ → ℝ :=
  (glensLawStressOrderIso B₀ q Tref n ε T hB₀ hn hε).symm

@[simp, grind =]
theorem glensLawStressInv_apply_stress {B₀ n ε : ℝ} (hB₀ : 0 < B₀) (hn : 0 < n) (hε : 0 < ε)
    (q Tref T s : ℝ) :
    glensLawStressInv B₀ q Tref n ε T hB₀ hn hε (glensLawViscosity B₀ q Tref n ε s T * s) = s :=
  (glensLawStressOrderIso B₀ q Tref n ε T hB₀ hn hε).left_inv s

@[simp, grind =]
theorem glensLawStress_apply_inv {B₀ n ε : ℝ} (hB₀ : 0 < B₀) (hn : 0 < n) (hε : 0 < ε)
    (q Tref T τ : ℝ) :
    glensLawViscosity B₀ q Tref n ε (glensLawStressInv B₀ q Tref n ε T hB₀ hn hε τ) T *
      glensLawStressInv B₀ q Tref n ε T hB₀ hn hε τ = τ :=
  (glensLawStressOrderIso B₀ q Tref n ε T hB₀ hn hε).right_inv τ

@[simp, grind =]
theorem glensLawStressInv_zero {B₀ n ε : ℝ} (hB₀ : 0 < B₀) (hn : 0 < n) (hε : 0 < ε)
    (q Tref T : ℝ) : glensLawStressInv B₀ q Tref n ε T hB₀ hn hε 0 = 0 := by
  simpa using glensLawStressInv_apply_stress hB₀ hn hε q Tref T 0

theorem strictMono_glensLawStressInv {B₀ n ε : ℝ} (hB₀ : 0 < B₀) (hn : 0 < n) (hε : 0 < ε)
    (q Tref T : ℝ) : StrictMono (glensLawStressInv B₀ q Tref n ε T hB₀ hn hε) :=
  (glensLawStressOrderIso B₀ q Tref n ε T hB₀ hn hε).symm.strictMono

theorem continuous_glensLawStressInv {B₀ n ε : ℝ} (hB₀ : 0 < B₀) (hn : 0 < n) (hε : 0 < ε)
    (q Tref T : ℝ) : Continuous (glensLawStressInv B₀ q Tref n ε T hB₀ hn hε) :=
  (glensLawStressOrderIso B₀ q Tref n ε T hB₀ hn hε).toHomeomorph.continuous_invFun

/-- Exact derivative of `glensLawStressInv` via the inverse function theorem. -/
theorem hasDerivAt_glensLawStressInv {B₀ n ε : ℝ} (hB₀ : 0 < B₀) (hn : 0 < n) (hε : 0 < ε)
    (q Tref T τ : ℝ) :
    HasDerivAt (glensLawStressInv B₀ q Tref n ε T hB₀ hn hε)
      (arrheniusFluidity B₀ q Tref T *
        (glensLawStressInv B₀ q Tref n ε T hB₀ hn hε τ ^ 2 + ε ^ 2) ^ ((1 - n) / (2 * n) - 1) *
        (glensLawStressInv B₀ q Tref n ε T hB₀ hn hε τ ^ 2 / n + ε ^ 2))⁻¹ τ := by
  set inv := glensLawStressInv B₀ q Tref n ε T hB₀ hn hε
  refine (hasDerivAt_glensLawStress B₀ q Tref hn hε T (inv τ)).of_local_left_inverse
    (continuous_glensLawStressInv hB₀ hn hε q Tref T).continuousAt
    (glens_deriv_factor_pos hB₀ hn hε q Tref T (inv τ)).ne' ?_
  filter_upwards with y; exact glensLawStress_apply_inv hB₀ hn hε q Tref T y

/-- Continuous differentiability (`C¹`) of `glensLawStressInv` on `ℝ`. -/
theorem contDiff_one_glensLawStressInv {B₀ n ε : ℝ} (hB₀ : 0 < B₀) (hn : 0 < n) (hε : 0 < ε)
    (q Tref T : ℝ) : ContDiff ℝ 1 (glensLawStressInv B₀ q Tref n ε T hB₀ hn hε) := by
  set inv := glensLawStressInv B₀ q Tref n ε T hB₀ hn hε
  refine contDiff_one_iff_deriv.mpr
    ⟨fun τ ↦ (hasDerivAt_glensLawStressInv hB₀ hn hε q Tref T τ).differentiableAt, ?_⟩
  rw [funext fun τ ↦ (hasDerivAt_glensLawStressInv hB₀ hn hε q Tref T τ).deriv]
  have hi : Continuous inv := continuous_glensLawStressInv hB₀ hn hε q Tref T
  have hden : Continuous (fun τ : ℝ ↦ arrheniusFluidity B₀ q Tref T *
      (inv τ ^ 2 + ε ^ 2) ^ ((1 - n) / (2 * n) - 1) * (inv τ ^ 2 / n + ε ^ 2)) :=
    (continuous_const.mul (((hi.pow 2).add continuous_const).rpow_const fun _ ↦
      Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)).ne')).mul
      (((hi.pow 2).div_const n).add continuous_const)
  exact hden.inv₀ fun τ ↦ (glens_deriv_factor_pos hB₀ hn hε q Tref T (inv τ)).ne'

end LandIceGlensLaw

/-! ### 2. Land Ice: Inclined-Slab BVP and Basal Sliding Friction -/

section InclinedSlabAndFriction

/-- Dimensionless gravitational body force `(sin α, -cos α)` on a slab inclined at angle `α`. -/
def inclinedSlabForce (α : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Real.sin α, -Real.cos α]

theorem inclinedSlabForce_def (α : ℝ) :
    inclinedSlabForce α = !₂[Real.sin α, -Real.cos α] := rfl

@[simp, grind =] theorem inclinedSlabForce_apply_zero (α : ℝ) :
    inclinedSlabForce α 0 = Real.sin α := rfl

@[simp, grind =] theorem inclinedSlabForce_apply_one (α : ℝ) :
    inclinedSlabForce α 1 = -Real.cos α := rfl

/-- Rotating `(0, -1)` into the tilted frame via `Elasticity.rot2D (-α)` gives
`inclinedSlabForce α`. -/
theorem inclinedSlabForce_eq_rot2D (α : ℝ) :
    (Elasticity.rot2D (-α)).toEuclideanLin !₂[(0 : ℝ), -1] = inclinedSlabForce α := by
  ext i; rw [Matrix.toLpLin_apply]
  fin_cases i <;> simp [Elasticity.rot2D_apply_00, Elasticity.rot2D_apply_01,
    Elasticity.rot2D_apply_10, Elasticity.rot2D_apply_11, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

@[simp, grind =] theorem norm_inclinedSlabForce (α : ℝ) : ‖inclinedSlabForce α‖ = 1 := by
  have hsq : ‖inclinedSlabForce α‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.sin_sq_add_cos_sq]
  nlinarith [norm_nonneg (inclinedSlabForce α)]

/-- Classical `C¹([0, 1])` boundary-value solution predicate for the 1D inclined-slab problem. -/
structure IsInclinedSlabSolution (ψ : ℝ → ℝ → ℝ) (T α : ℝ) (u : ℝ → ℝ) : Prop where
  /-- `u` is differentiable at every point of `[0, 1]` (including endpoints). -/
  differentiableAt : ∀ y ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ u y
  /-- `deriv u` is continuous on `[0, 1]`. -/
  continuousOn_deriv : ContinuousOn (deriv u) (Set.Icc (0 : ℝ) 1)
  /-- The shear stress flux is continuous on `[0, 1]`. -/
  continuousOn_stress : ContinuousOn
    (fun z ↦ (1 / 2 : ℝ) * ψ ((1 / 2) * |deriv u z|) T * deriv u z) (Set.Icc (0 : ℝ) 1)
  /-- The shear stress flux is differentiable on `(0, 1)`. -/
  differentiableAt_stress : ∀ y ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ
    (fun z ↦ (1 / 2 : ℝ) * ψ ((1 / 2) * |deriv u z|) T * deriv u z) y
  /-- No-slip bedrock boundary condition `u 0 = 0`. -/
  bc_zero : u 0 = 0
  /-- Stress-free top surface boundary condition `u' 1 = 0`. -/
  bc_one : deriv u 1 = 0
  /-- Momentum balance ODE on `(0, 1)`. -/
  ode : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
    -(1 / 2 : ℝ) * deriv (fun z ↦ ψ ((1 / 2) * |deriv u z|) T * deriv u z) y = Real.sin α

/-- Exact shear-stress first integral for any classical inclined-slab solution:
`(1 / 2) * ψ ((1 / 2) * |u'(y)|, T) * u'(y) = sin α * (1 - y)` for all `y ∈ [0, 1]`. -/
theorem inclinedSlab_shearStress_eq {ψ : ℝ → ℝ → ℝ} {T α : ℝ} {u : ℝ → ℝ}
    (hsol : IsInclinedSlabSolution ψ T α u) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (1 / 2 : ℝ) * ψ ((1 / 2) * |deriv u y|) T * deriv u y = Real.sin α * (1 - y) := by
  set τ : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * ψ ((1 / 2) * |deriv u z|) T * deriv u z
  have hderiv : ∀ z ∈ Set.Ioo y 1, HasDerivAt τ (-Real.sin α) z := fun z hz ↦ by
    have hz01 : z ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hy.1 hz.1, hz.2⟩
    have hdiff := hsol.differentiableAt_stress z hz01
    have hmul : (fun w ↦ ψ ((1 / 2) * |deriv u w|) T * deriv u w) = fun w ↦ 2 * τ w :=
      funext fun w ↦ by dsimp only [τ]; ring
    have hode := hsol.ode z hz01
    rw [hmul, (hdiff.hasDerivAt.const_mul 2).deriv] at hode
    have hd : HasDerivAt τ (deriv τ z) z := hdiff.hasDerivAt
    rwa [show deriv τ z = -Real.sin α by linarith] at hd
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.2
    (hsol.continuousOn_stress.mono (Set.Icc_subset_Icc hy.1 le_rfl)) hderiv intervalIntegrable_const
  rw [intervalIntegral.integral_const, smul_eq_mul] at hftc
  have hτ1 : 1 / 2 * ψ (1 / 2 * |deriv u 1|) T * deriv u 1 = 0 := by simp [hsol.bc_one]
  rw [hτ1, zero_sub] at hftc
  linarith

/-- Uniqueness on `[0, 1]` of classical inclined-slab solutions when `s ↦ ψ |s| T * s` is
strictly increasing on `ℝ`. -/
theorem eqOn_of_isInclinedSlabSolution {ψ : ℝ → ℝ → ℝ} {T α : ℝ} {u₁ u₂ : ℝ → ℝ}
    (hmono : StrictMono (fun s : ℝ ↦ ψ |s| T * s))
    (h1 : IsInclinedSlabSolution ψ T α u₁) (h2 : IsInclinedSlabSolution ψ T α u₂)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) : u₁ y = u₂ y := by
  have hderiv_eq : ∀ z ∈ Set.Icc (0 : ℝ) 1, deriv u₁ z = deriv u₂ z := fun z hz ↦ by
    have hτ1 := inclinedSlab_shearStress_eq h1 hz
    have hτ2 := inclinedSlab_shearStress_eq h2 hz
    have habs : ∀ r : ℝ, |(1 / 2 : ℝ) * r| = (1 / 2) * |r| := fun r ↦ by
      rw [abs_mul, abs_of_pos (by norm_num)]
    have heq : ψ |(1 / 2) * deriv u₁ z| T * ((1 / 2) * deriv u₁ z) =
        ψ |(1 / 2) * deriv u₂ z| T * ((1 / 2) * deriv u₂ z) := by
      rw [habs, habs]; linarith
    linarith [hmono.injective heq]
  have hcont : ContinuousOn (fun z ↦ u₁ z - u₂ z) (Set.Icc 0 y) := fun z hz ↦
    ((h1.differentiableAt z ⟨hz.1, hz.2.trans hy.2⟩).sub
      (h2.differentiableAt z ⟨hz.1, hz.2.trans hy.2⟩)).continuousAt.continuousWithinAt
  have hdiff : ∀ z ∈ Set.Ioo 0 y, HasDerivAt (fun w ↦ u₁ w - u₂ w) 0 z := fun z hz ↦ by
    have hz01 : z ∈ Set.Icc (0 : ℝ) 1 := ⟨hz.1.le, hz.2.le.trans hy.2⟩
    have hd := (h1.differentiableAt z hz01).hasDerivAt.sub (h2.differentiableAt z hz01).hasDerivAt
    rwa [hderiv_eq z hz01, sub_self] at hd
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1 hcont hdiff
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero, h1.bc_zero, h2.bc_zero, sub_self, sub_zero] at hftc
  exact sub_eq_zero.mp hftc.symm

/-- Exact closed-form integral representation of the inclined-slab velocity profile under
regularized Glen's law. -/
def inclinedSlabSolutionGlens (B₀ q Tref n ε T α : ℝ) (hB₀ : 0 < B₀) (hn : 0 < n) (hε : 0 < ε)
    (y : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..y, 2 * glensLawStressInv B₀ q Tref n ε T hB₀ hn hε (Real.sin α * (1 - t))

theorem inclinedSlabSolutionGlens_def (B₀ q Tref n ε T α : ℝ) (hB₀ : 0 < B₀) (hn : 0 < n)
    (hε : 0 < ε) (y : ℝ) :
    inclinedSlabSolutionGlens B₀ q Tref n ε T α hB₀ hn hε y =
      ∫ t in (0 : ℝ)..y,
        2 * glensLawStressInv B₀ q Tref n ε T hB₀ hn hε (Real.sin α * (1 - t)) := rfl

/-- Exact global derivative of `inclinedSlabSolutionGlens` via FTC. -/
theorem hasDerivAt_inclinedSlabSolutionGlens {B₀ n ε : ℝ} (hB₀ : 0 < B₀) (hn : 0 < n)
    (hε : 0 < ε) (q Tref T α y : ℝ) :
    HasDerivAt (inclinedSlabSolutionGlens B₀ q Tref n ε T α hB₀ hn hε)
      (2 * glensLawStressInv B₀ q Tref n ε T hB₀ hn hε (Real.sin α * (1 - y))) y := by
  have hcont : Continuous (fun t : ℝ ↦
      2 * glensLawStressInv B₀ q Tref n ε T hB₀ hn hε (Real.sin α * (1 - t))) :=
    continuous_const.mul ((continuous_glensLawStressInv hB₀ hn hε q Tref T).comp
      (continuous_const.mul (continuous_const.sub continuous_id)))
  change HasDerivAt (fun z ↦ ∫ t in (0 : ℝ)..z,
      2 * glensLawStressInv B₀ q Tref n ε T hB₀ hn hε (Real.sin α * (1 - t))) _ y
  exact (hcont.integral_hasStrictDerivAt 0 y).hasDerivAt

/-- Twice continuous differentiability (`C²`) of `inclinedSlabSolutionGlens` on `ℝ`. -/
theorem contDiff_two_inclinedSlabSolutionGlens {B₀ n ε : ℝ} (hB₀ : 0 < B₀) (hn : 0 < n)
    (hε : 0 < ε) (q Tref T α : ℝ) :
    ContDiff ℝ 2 (inclinedSlabSolutionGlens B₀ q Tref n ε T α hB₀ hn hε) := by
  set u := inclinedSlabSolutionGlens B₀ q Tref n ε T α hB₀ hn hε
  have hderiv_eq : deriv u = fun y : ℝ ↦
      2 * glensLawStressInv B₀ q Tref n ε T hB₀ hn hε (Real.sin α * (1 - y)) :=
    funext fun y ↦ (hasDerivAt_inclinedSlabSolutionGlens hB₀ hn hε q Tref T α y).deriv
  have h1 : ContDiff ℝ (1 : ℕ∞) (deriv u) := by
    rw [hderiv_eq]
    exact contDiff_const.mul ((contDiff_one_glensLawStressInv hB₀ hn hε q Tref T).comp
      (contDiff_const.mul (contDiff_const.sub contDiff_id)))
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) + 1 : WithTop ℕ∞) by norm_num, contDiff_succ_iff_deriv]
  exact ⟨fun y ↦ (hasDerivAt_inclinedSlabSolutionGlens hB₀ hn hε q Tref T α y).differentiableAt,
    by simp, h1⟩

/-- Verification that `inclinedSlabSolutionGlens` solves the inclined-slab BVP for Glen's law. -/
theorem isInclinedSlabSolution_glensLaw {B₀ n ε : ℝ} (hB₀ : 0 < B₀) (hn : 0 < n) (hε : 0 < ε)
    (q Tref T α : ℝ) :
    IsInclinedSlabSolution (glensLawViscosity B₀ q Tref n ε) T α
      (inclinedSlabSolutionGlens B₀ q Tref n ε T α hB₀ hn hε) := by
  set u := inclinedSlabSolutionGlens B₀ q Tref n ε T α hB₀ hn hε
  have hdu : ∀ y : ℝ, deriv u y =
      2 * glensLawStressInv B₀ q Tref n ε T hB₀ hn hε (Real.sin α * (1 - y)) :=
    fun y ↦ (hasDerivAt_inclinedSlabSolutionGlens hB₀ hn hε q Tref T α y).deriv
  have hstress : (fun z : ℝ ↦
      (1 / 2 : ℝ) * glensLawViscosity B₀ q Tref n ε ((1 / 2) * |deriv u z|) T * deriv u z) =
      fun z : ℝ ↦ Real.sin α * (1 - z) := funext fun z ↦ by
    have habs : (1 / 2 : ℝ) * |deriv u z| = |(1 / 2 : ℝ) * deriv u z| := by
      symm; rw [abs_mul, abs_of_pos (by norm_num)]
    have hhalf : (1 / 2 : ℝ) * deriv u z =
        glensLawStressInv B₀ q Tref n ε T hB₀ hn hε (Real.sin α * (1 - z)) := by
      rw [hdu z]; ring
    calc (1 / 2 : ℝ) * glensLawViscosity B₀ q Tref n ε ((1 / 2) * |deriv u z|) T * deriv u z
        = glensLawViscosity B₀ q Tref n ε ((1 / 2) * deriv u z) T * ((1 / 2) * deriv u z) := by
          rw [habs, glensLawViscosity_abs]; ring
      _ = Real.sin α * (1 - z) := by rw [hhalf, glensLawStress_apply_inv]
  have hstress2 : (fun z : ℝ ↦
      glensLawViscosity B₀ q Tref n ε ((1 / 2) * |deriv u z|) T * deriv u z) =
      fun z : ℝ ↦ 2 * (Real.sin α * (1 - z)) := funext fun z ↦ by
    have hz := congrArg (2 * ·) (congrFun hstress z); simpa [mul_assoc] using hz
  refine
    { differentiableAt := fun y _ ↦
        (hasDerivAt_inclinedSlabSolutionGlens hB₀ hn hε q Tref T α y).differentiableAt
      continuousOn_deriv := ?_
      continuousOn_stress := ?_
      differentiableAt_stress := ?_
      bc_zero := by simp [u, inclinedSlabSolutionGlens_def]
      bc_one := by simp [hdu 1]
      ode := fun y _ ↦ ?_ }
  · rw [funext hdu]
    exact (continuous_const.mul ((continuous_glensLawStressInv hB₀ hn hε q Tref T).comp
      (continuous_const.mul (continuous_const.sub continuous_id)))).continuousOn
  · rw [hstress]; exact (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn
  · rw [hstress]; intro y _
    exact ((differentiableAt_const (1 : ℝ)).sub differentiableAt_id).const_mul (Real.sin α)
  · rw [hstress2]
    have h1 : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) y := by
      simpa using (hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id y)
    have hd : HasDerivAt (fun z : ℝ ↦ 2 * (Real.sin α * (1 - z))) (-2 * Real.sin α) y := by
      convert (h1.const_mul (Real.sin α)).const_mul 2 using 1; ring
    rw [hd.deriv]; ring

/-- Existence and uniqueness on `[0, 1]` of classical inclined-slab BVP solutions under
regularized Glen's law. -/
theorem existsUnique_isInclinedSlabSolution_glensLaw {B₀ n ε : ℝ} (hB₀ : 0 < B₀) (hn : 0 < n)
    (hε : 0 < ε) (q Tref T α : ℝ) :
    ∃ u : ℝ → ℝ, ContDiff ℝ 2 u ∧
      IsInclinedSlabSolution (glensLawViscosity B₀ q Tref n ε) T α u ∧
      ∀ v : ℝ → ℝ, IsInclinedSlabSolution (glensLawViscosity B₀ q Tref n ε) T α v →
        ∀ y ∈ Set.Icc (0 : ℝ) 1, v y = u y :=
  ⟨inclinedSlabSolutionGlens B₀ q Tref n ε T α hB₀ hn hε,
    contDiff_two_inclinedSlabSolutionGlens hB₀ hn hε q Tref T α,
    isInclinedSlabSolution_glensLaw hB₀ hn hε q Tref T α,
    fun v hv y hy ↦ eqOn_of_isInclinedSlabSolution
      (by simpa only [glensLawViscosity_abs] using strictMono_glensLawStress hB₀ hn hε q Tref T)
      hv (isInclinedSlabSolution_glensLaw hB₀ hn hε q Tref T α) hy⟩

/-- Under downward slope `0 < sin α` and strictly monotonic stress, every inclined-slab solution
is strictly increasing on `[0, 1]` and attains its strict positive maximum at `y = 1`. -/
theorem strictMonoOn_inclinedSlabSolution_of_sin_pos {ψ : ℝ → ℝ → ℝ} {T α : ℝ} {u : ℝ → ℝ}
    (hmono : StrictMono (fun s : ℝ ↦ ψ |s| T * s)) (hzero : ψ 0 T * 0 = 0)
    (hsol : IsInclinedSlabSolution ψ T α u) (hα : 0 < Real.sin α) :
    (∀ y ∈ Set.Ico (0 : ℝ) 1, 0 < deriv u y) ∧ StrictMonoOn u (Set.Icc (0 : ℝ) 1) ∧
      IsMaxOn u (Set.Icc (0 : ℝ) 1) 1 ∧ 0 < u 1 := by
  have hpos_deriv : ∀ y ∈ Set.Ico (0 : ℝ) 1, 0 < deriv u y := fun y hy ↦ by
    have hτ := inclinedSlab_shearStress_eq hsol ⟨hy.1, hy.2.le⟩
    have hsin_pos : 0 < Real.sin α * (1 - y) := mul_pos hα (sub_pos.mpr hy.2)
    have habs : |(1 / 2 : ℝ) * deriv u y| = (1 / 2) * |deriv u y| := by
      rw [abs_mul, abs_of_pos (by norm_num)]
    have hg_pos : ψ |0| T * 0 < ψ |(1 / 2) * deriv u y| T * ((1 / 2) * deriv u y) := by
      rw [abs_zero, hzero, habs]; linarith
    linarith [hmono.lt_iff_lt.mp hg_pos]
  have hstrict : StrictMonoOn u (Set.Icc (0 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun y hy ↦ (hsol.differentiableAt y hy).continuousAt.continuousWithinAt) ?_
    rw [interior_Icc]; exact fun y hy ↦ hpos_deriv y ⟨hy.1.le, hy.2⟩
  have hmax : IsMaxOn u (Set.Icc (0 : ℝ) 1) 1 := fun y hy ↦ by
    rcases eq_or_lt_of_le hy.2 with rfl | hlt
    · exact le_rfl
    · exact (hstrict hy ⟨zero_le_one, le_rfl⟩ hlt).le
  have hu1 : 0 < u 1 := by
    rw [← hsol.bc_zero]; exact hstrict ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
  exact ⟨hpos_deriv, hstrict, hmax, hu1⟩

/-- Two-dimensional Arolla glacier basal sliding friction `σ_nt = -C * |u_t|^(1 / n - 1) * u_t`. -/
def basalFrictionTangential (C n u_t : ℝ) : ℝ := -C * |u_t| ^ (1 / n - 1) * u_t

theorem basalFrictionTangential_def (C n u_t : ℝ) :
    basalFrictionTangential C n u_t = -C * |u_t| ^ (1 / n - 1) * u_t := rfl

@[simp, grind =] theorem basalFrictionTangential_zero (C n : ℝ) :
    basalFrictionTangential C n 0 = 0 := by simp [basalFrictionTangential_def]

@[simp, grind =] theorem basalFrictionTangential_neg (C n u_t : ℝ) :
    basalFrictionTangential C n (-u_t) = -basalFrictionTangential C n u_t := by
  simp [basalFrictionTangential_def, abs_neg, mul_neg]

private lemma basalFrictionTangential_pos_eq (n C : ℝ) {x : ℝ} (hx : 0 < x) :
    basalFrictionTangential C n x = -C * x ^ (1 / n) := by
  rw [basalFrictionTangential_def, abs_of_pos hx]
  calc -C * x ^ (1 / n - 1) * x = -C * (x ^ (1 / n - 1) * x ^ (1 : ℝ)) := by
        rw [Real.rpow_one]; ring
    _ = -C * x ^ (1 / n) := by rw [← Real.rpow_add hx]; ring_nf

/-- Exact tangential friction dissipation identity for `0 < n`. -/
theorem basalFrictionTangential_mul_self {n : ℝ} (hn : 0 < n) (C u_t : ℝ) :
    basalFrictionTangential C n u_t * u_t = -C * |u_t| ^ (1 / n + 1) := by
  rcases eq_or_ne u_t 0 with rfl | hu
  · rw [basalFrictionTangential_zero, zero_mul, abs_zero, Real.zero_rpow (by positivity), mul_zero]
  · have hsq : u_t * u_t = |u_t| ^ (2 : ℝ) := by rw [← sq, ← sq_abs, Real.rpow_two]
    have hadd : |u_t| ^ (1 / n - 1) * |u_t| ^ (2 : ℝ) = |u_t| ^ (1 / n + 1) := by
      rw [← Real.rpow_add (abs_pos.mpr hu)]; congr 1; ring
    rw [basalFrictionTangential_def, mul_assoc (-C * |u_t| ^ (1 / n - 1)), hsq, mul_assoc (-C),
      hadd]

/-- Basal friction opposes tangential sliding velocity (`σ_nt * u_t ≤ 0`) for `0 ≤ C`, `0 < n`. -/
theorem basalFrictionTangential_mul_self_nonpos {C n : ℝ} (hC : 0 ≤ C) (hn : 0 < n) (u_t : ℝ) :
    basalFrictionTangential C n u_t * u_t ≤ 0 := by
  rw [basalFrictionTangential_mul_self hn C u_t]
  nlinarith [Real.rpow_nonneg (abs_nonneg u_t) (1 / n + 1)]

/-- Strict antitonicity of `basalFrictionTangential C n` for `0 < C` and `0 < n`. -/
theorem strictAnti_basalFrictionTangential {C n : ℝ} (hC : 0 < C) (hn : 0 < n) :
    StrictAnti (basalFrictionTangential C n) := by
  have hpow : ∀ {x : ℝ}, 0 ≤ x → basalFrictionTangential C n x = -C * x ^ (1 / n) := fun hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hpos
    · rw [basalFrictionTangential_zero, Real.zero_rpow (one_div_pos.mpr hn).ne', mul_zero]
    · exact basalFrictionTangential_pos_eq n C hpos
  have hnonneg : StrictAntiOn (basalFrictionTangential C n) (Set.Ici 0) := fun x hx y hy hlt ↦ by
    rw [hpow hx, hpow hy]; nlinarith [Real.rpow_lt_rpow hx hlt (one_div_pos.mpr hn)]
  intro x y hxy
  rcases le_or_gt 0 x with hx | hx
  · exact hnonneg hx (hx.trans hxy.le) hxy
  · rcases le_or_gt 0 y with hy | hy
    · have hneg_x := hnonneg le_rfl (neg_pos.mpr hx).le (neg_pos.mpr hx)
      rw [basalFrictionTangential_neg, basalFrictionTangential_zero] at hneg_x
      have hy_le : basalFrictionTangential C n y ≤ 0 := by
        rcases eq_or_lt_of_le hy with rfl | hypos
        · simp
        · simpa using (hnonneg le_rfl hypos.le hypos).le
      linarith
    · have hneg := hnonneg (neg_nonneg.mpr hy.le) (neg_nonneg.mpr hx.le) (neg_lt_neg hxy)
      rw [basalFrictionTangential_neg, basalFrictionTangential_neg] at hneg; linarith

/-- Derivative of `basalFrictionTangential C n` away from `0`. -/
theorem hasDerivAt_basalFrictionTangential (C n : ℝ) {u_t : ℝ} (hu : u_t ≠ 0) :
    HasDerivAt (basalFrictionTangential C n) (-(C / n) * |u_t| ^ (1 / n - 1)) u_t := by
  rcases hu.lt_or_gt with hneg | hpos
  · have hloc : basalFrictionTangential C n =ᶠ[𝓝 u_t] fun x : ℝ ↦ C * (-x) ^ (1 / n) := by
      filter_upwards [Iio_mem_nhds hneg] with x hx
      calc basalFrictionTangential C n x = -basalFrictionTangential C n (-x) := by
            rw [← basalFrictionTangential_neg, neg_neg]
        _ = C * (-x) ^ (1 / n) := by
            rw [basalFrictionTangential_pos_eq n C (neg_pos.mpr hx)]; ring
    have hpow := (Real.hasDerivAt_rpow_const (p := 1 / n)
      (Or.inl (neg_pos.mpr hneg).ne')).comp u_t (hasDerivAt_neg u_t)
    refine ((hpow.const_mul C).congr_of_eventuallyEq hloc).congr_deriv ?_
    rw [abs_of_neg hneg]; ring
  · have hloc : basalFrictionTangential C n =ᶠ[𝓝 u_t] fun x : ℝ ↦ -C * x ^ (1 / n) := by
      filter_upwards [Ioi_mem_nhds hpos] with x hx
      exact basalFrictionTangential_pos_eq n C hx
    have hpow := Real.hasDerivAt_rpow_const (x := u_t) (p := 1 / n) (Or.inl hpos.ne')
    refine ((hpow.const_mul (-C)).congr_of_eventuallyEq hloc).congr_deriv ?_
    rw [abs_of_pos hpos]; ring

/-- Benchmark Glen's law stress exponent `n = 3`. -/
def glensBenchmarkN : ℝ := 3
/-- Benchmark Glen's law regularization parameter `ε = 10⁻⁸`. -/
def glensBenchmarkEps : ℝ := 1e-8
/-- Benchmark Glen's law pre-exponential rate factor `B₀ = 1`. -/
def glensBenchmarkB0 : ℝ := 1
/-- Benchmark Glen's law activation temperature scale `q = 2405`. -/
def glensBenchmarkQ : ℝ := 2405
/-- Benchmark Glen's law reference temperature `T_ref = 273`. -/
def glensBenchmarkTref : ℝ := 273
/-- Benchmark Arolla glacier basal friction coefficient `C = 0.025`. -/
def arollaFrictionC : ℝ := 0.025

/-- Joint non-vacuity benchmark theorem confirming all structural properties of Glen's law,
the inclined-slab BVP, and Arolla basal friction on the exact glaciological parameters. -/
theorem glensBenchmark_properties (T : ℝ) (hT : 0 < T) (α : ℝ) :
    0 < glensBenchmarkB0 ∧ 0 < glensBenchmarkEps ∧ 1 < glensBenchmarkN ∧
    0 < glensBenchmarkQ ∧ 0 < glensBenchmarkTref ∧ 0 < arollaFrictionC ∧
    arrheniusFluidity glensBenchmarkB0 glensBenchmarkQ glensBenchmarkTref (2 * T) <
      arrheniusFluidity glensBenchmarkB0 glensBenchmarkQ glensBenchmarkTref T ∧
    (∀ s : ℝ, 0 < glensLawViscosity glensBenchmarkB0 glensBenchmarkQ glensBenchmarkTref
      glensBenchmarkN glensBenchmarkEps s T) ∧
    StrictAntiOn (fun s : ℝ ↦ glensLawViscosity glensBenchmarkB0 glensBenchmarkQ
      glensBenchmarkTref glensBenchmarkN glensBenchmarkEps s T) (Set.Ici 0) ∧
    StrictMono (fun s : ℝ ↦ glensLawViscosity glensBenchmarkB0 glensBenchmarkQ
      glensBenchmarkTref glensBenchmarkN glensBenchmarkEps s T * s) ∧
    monotonicityPenalty (fun s T' ↦ glensLawViscosity glensBenchmarkB0 glensBenchmarkQ
      glensBenchmarkTref glensBenchmarkN glensBenchmarkEps s T') Set.univ = 0 ∧
    (∃ u : ℝ → ℝ, ContDiff ℝ 2 u ∧
      IsInclinedSlabSolution (glensLawViscosity glensBenchmarkB0 glensBenchmarkQ
        glensBenchmarkTref glensBenchmarkN glensBenchmarkEps) T α u) ∧
    (∀ u_t : ℝ, basalFrictionTangential arollaFrictionC glensBenchmarkN u_t * u_t ≤ 0) := by
  have hB0 : 0 < glensBenchmarkB0 := by norm_num [glensBenchmarkB0]
  have hEps : 0 < glensBenchmarkEps := by norm_num [glensBenchmarkEps]
  have hN1 : 1 < glensBenchmarkN := by norm_num [glensBenchmarkN]
  have hN0 : 0 < glensBenchmarkN := by linarith
  have hQ : 0 < glensBenchmarkQ := by norm_num [glensBenchmarkQ]
  have hTref : 0 < glensBenchmarkTref := by norm_num [glensBenchmarkTref]
  have hC : 0 < arollaFrictionC := by norm_num [arollaFrictionC]
  exact ⟨hB0, hEps, hN1, hQ, hTref, hC,
    strictAntiOn_arrheniusFluidity hB0 hQ glensBenchmarkTref (Set.mem_Ioi.mpr hT)
      (Set.mem_Ioi.mpr (by linarith)) (by linarith),
    fun s ↦ glensLawViscosity_pos hB0 hEps glensBenchmarkQ glensBenchmarkTref glensBenchmarkN s T,
    strictAntiOn_glensLawViscosity hB0 hN1 hEps glensBenchmarkQ glensBenchmarkTref T,
    strictMono_glensLawStress hB0 hN0 hEps glensBenchmarkQ glensBenchmarkTref T,
    monotonicityPenalty_glensLawViscosity_eq_zero hB0 hN0 hEps glensBenchmarkQ glensBenchmarkTref
      Set.univ,
    ⟨inclinedSlabSolutionGlens glensBenchmarkB0 glensBenchmarkQ glensBenchmarkTref glensBenchmarkN
      glensBenchmarkEps T α hB0 hN0 hEps,
      contDiff_two_inclinedSlabSolutionGlens hB0 hN0 hEps glensBenchmarkQ glensBenchmarkTref T α,
      isInclinedSlabSolution_glensLaw hB0 hN0 hEps glensBenchmarkQ glensBenchmarkTref T α⟩,
    fun u_t ↦ basalFrictionTangential_mul_self_nonpos hC.le hN0 u_t⟩

end InclinedSlabAndFriction

/-! ### 3. Sea Ice Continuum Model, Quadratic Drag, and Ocean Forcing -/

section SeaIceContinuumAndDrag

/-- Residual of the sea-ice concentration mass-conservation law `DA/Dt + (∇ · u) * A = 0`. -/
def seaIceMassResidual (DA_Dt div_u A : ℝ) : ℝ := DA_Dt + div_u * A

theorem seaIceMassResidual_def (DA_Dt div_u A : ℝ) :
    seaIceMassResidual DA_Dt div_u A = DA_Dt + div_u * A := rfl

theorem seaIceMassResidual_eq_zero_iff (DA_Dt div_u A : ℝ) :
    seaIceMassResidual DA_Dt div_u A = 0 ↔ DA_Dt = -(div_u * A) := by
  rw [seaIceMassResidual_def, add_eq_zero_iff_eq_neg]

theorem seaIceMassResidual_zero_div (DA_Dt A : ℝ) :
    seaIceMassResidual DA_Dt 0 A = 0 ↔ DA_Dt = 0 := by simp [seaIceMassResidual_def]

private lemma shearFlow_eq_smul (u₁ : ℝ → ℝ) :
    (fun y : EuclideanSpace ℝ (Fin 2) ↦ !₂[u₁ (y 1), (0 : ℝ)]) =
      fun y ↦ u₁ (y 1) • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) (1 : ℝ) := by
  ext y i; fin_cases i <;> simp [EuclideanSpace.single]

private lemma differentiableAt_shearFlow {u₁ : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hu₁ : DifferentiableAt ℝ u₁ (x 1)) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ !₂[u₁ (y 1), 0]) x := by
  rw [shearFlow_eq_smul]
  exact ((hu₁.comp x (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).differentiableAt).smul_const
    (EuclideanSpace.single 0 (1 : ℝ)))

private lemma hasFDerivAt_shearFlow_fst {u₁ : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hu₁ : DifferentiableAt ℝ u₁ (x 1)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ u₁ (y 1))
      (deriv u₁ (x 1) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) x := by
  simpa [Function.comp_def] using
    hu₁.hasDerivAt.comp_hasFDerivAt x (PiLp.hasFDerivAt_apply 2 x 1)

/-- Any differentiable 1D horizontal shear flow `u(x, y) = (u₁(y), 0)` is incompressible. -/
theorem divergence2_shearFlow_eq_zero {u₁ : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hu₁ : DifferentiableAt ℝ u₁ (x 1)) :
    divergence2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ !₂[u₁ (y 1), 0]) x = 0 := by
  rw [divergence2_eq_partial_sum (differentiableAt_shearFlow hu₁)]
  have heq0 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (!₂[u₁ (y 1), (0 : ℝ)]) 0) =
      fun y ↦ u₁ (y 1) := rfl
  have heq1 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (!₂[u₁ (y 1), (0 : ℝ)]) 1) =
      fun _ ↦ (0 : ℝ) := rfl
  rw [heq0, heq1, (hasFDerivAt_shearFlow_fst hu₁).fderiv,
    (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).fderiv]
  simp [PiLp.proj_apply, EuclideanSpace.single]

/-- Exact 2D strain-rate tensor of a differentiable 1D horizontal shear flow `(u₁(y), 0)`. -/
theorem strainRate2_shearFlow_eq {u₁ : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hu₁ : DifferentiableAt ℝ u₁ (x 1)) :
    strainRate2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ !₂[u₁ (y 1), 0]) x =
      Matrix.of ![![0, (1 / 2 : ℝ) * deriv u₁ (x 1)],
        ![(1 / 2 : ℝ) * deriv u₁ (x 1), 0]] := by
  set u : VelocityField2 := fun y ↦ !₂[u₁ (y 1), 0]
  have hu : DifferentiableAt ℝ u x := differentiableAt_shearFlow hu₁
  have h0 := (hasFDerivAt_shearFlow_fst hu₁).fderiv
  have h1 := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).fderiv
  have heq0 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ u y 0) = fun y ↦ u₁ (y 1) := rfl
  have heq1 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ u y 1) = fun _ ↦ (0 : ℝ) := rfl
  have hv00 : velocityGrad2 u x 0 0 = 0 := by
    rw [velocityGrad2_apply_eq_fderiv_coord hu 0 0, heq0, h0]
    simp [PiLp.proj_apply, EuclideanSpace.single]
  have hv01 : velocityGrad2 u x 0 1 = deriv u₁ (x 1) := by
    rw [velocityGrad2_apply_eq_fderiv_coord hu 0 1, heq0, h0]
    simp [PiLp.proj_apply, EuclideanSpace.single]
  have hv10 : velocityGrad2 u x 1 0 = 0 := by
    rw [velocityGrad2_apply_eq_fderiv_coord hu 1 0, heq1, h1]; simp
  have hv11 : velocityGrad2 u x 1 1 = 0 := by
    rw [velocityGrad2_apply_eq_fderiv_coord hu 1 1, heq1, h1]; simp
  ext i j
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
  · rw [strainRate2_apply, hv00]; simp
  · rw [strainRate2_apply, hv01, hv10]; simp
  · rw [strainRate2_apply, hv10, hv01]; simp
  · rw [strainRate2_apply, hv11]; simp

/-- Principal invariants `(0, (1 / 2) * |u₁'(y)|)` of a 1D horizontal shear flow `(u₁(y), 0)`. -/
theorem principalInvariants2_shearFlow_eq {u₁ : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hu₁ : DifferentiableAt ℝ u₁ (x 1)) :
    principalInvariants2
        (strainRate2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ !₂[u₁ (y 1), 0]) x) =
      (0, (1 / 2 : ℝ) * |deriv u₁ (x 1)|) := by
  set u : VelocityField2 := fun y ↦ !₂[u₁ (y 1), 0]
  rw [principalInvariants2_def, trace_strainRate2_eq_divergence2, divergence2_shearFlow_eq_zero hu₁,
    tensorHalfNorm2_deviatoric2_of_isSymm (isSymm_strainRate2 u x), strainRate2_shearFlow_eq hu₁]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  rw [Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- Two-dimensional quadratic ocean and atmosphere drag force on sea ice. -/
def seaIceDragForce2 (ρ_o C_o ρ_a C_a : ℝ)
    (u_o u_a u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (ρ_o * C_o * ‖u_o - u‖) • (u_o - u) + (ρ_a * C_a * ‖u_a‖) • u_a

theorem seaIceDragForce2_def (ρ_o C_o ρ_a C_a : ℝ)
    (u_o u_a u : EuclideanSpace ℝ (Fin 2)) :
    seaIceDragForce2 ρ_o C_o ρ_a C_a u_o u_a u =
      (ρ_o * C_o * ‖u_o - u‖) • (u_o - u) + (ρ_a * C_a * ‖u_a‖) • u_a := rfl

@[simp, grind =] theorem seaIceDragForce2_apply (ρ_o C_o ρ_a C_a : ℝ)
    (u_o u_a u : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    seaIceDragForce2 ρ_o C_o ρ_a C_a u_o u_a u i =
      ρ_o * C_o * ‖u_o - u‖ * (u_o i - u i) + ρ_a * C_a * ‖u_a‖ * u_a i := by
  simp [seaIceDragForce2_def, mul_assoc]

/-- One-dimensional scalar quadratic ocean and atmosphere drag force on sea ice. -/
def seaIceDragForce1D (ρ_o C_o ρ_a C_a u_o u_a u : ℝ) : ℝ :=
  ρ_o * C_o * |u_o - u| * (u_o - u) + ρ_a * C_a * |u_a| * u_a

theorem seaIceDragForce1D_def (ρ_o C_o ρ_a C_a u_o u_a u : ℝ) :
    seaIceDragForce1D ρ_o C_o ρ_a C_a u_o u_a u =
      ρ_o * C_o * |u_o - u| * (u_o - u) + ρ_a * C_a * |u_a| * u_a := rfl

private lemma norm_horizVec2 (r : ℝ) : ‖(!₂[r, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))‖ = |r| := by
  have hsq : ‖(!₂[r, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = r ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs]

/-- Exact planar reduction of `seaIceDragForce2` on horizontal fields to `seaIceDragForce1D`. -/
theorem seaIceDragForce2_horizontal (ρ_o C_o ρ_a C_a u_o u_a u : ℝ) :
    seaIceDragForce2 ρ_o C_o ρ_a C_a !₂[u_o, 0] !₂[u_a, 0] !₂[u, 0] =
      !₂[seaIceDragForce1D ρ_o C_o ρ_a C_a u_o u_a u, 0] := by
  have hdiff : (!₂[u_o, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) - !₂[u, (0 : ℝ)] =
      !₂[u_o - u, 0] := by ext i; fin_cases i <;> simp
  ext i; fin_cases i
  · rw [seaIceDragForce2_apply, hdiff, norm_horizVec2, norm_horizVec2, seaIceDragForce1D_def]
    simp [mul_assoc]
  · rw [seaIceDragForce2_apply]; simp

/-- Potential `Φ` of the 1D quadratic sea-ice drag force. -/
def seaIceDragPotential1D (ρ_o C_o ρ_a C_a u_o u_a u : ℝ) : ℝ :=
  -(1 / 3 : ℝ) * ρ_o * C_o * |u_o - u| ^ 3 + (ρ_a * C_a * |u_a| * u_a) * u

theorem seaIceDragPotential1D_def (ρ_o C_o ρ_a C_a u_o u_a u : ℝ) :
    seaIceDragPotential1D ρ_o C_o ρ_a C_a u_o u_a u =
      -(1 / 3 : ℝ) * ρ_o * C_o * |u_o - u| ^ 3 + (ρ_a * C_a * |u_a| * u_a) * u := rfl

private lemma hasDerivAt_abs_cube (t : ℝ) : HasDerivAt (fun x : ℝ ↦ |x| ^ 3) (3 * |t| * t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hloc : (fun x : ℝ ↦ |x| ^ 3) =ᶠ[𝓝 t] fun x : ℝ ↦ -(x ^ 3) := by
      filter_upwards [Iio_mem_nhds ht] with x hx; rw [abs_of_neg hx]; ring
    refine ((hasDerivAt_pow 3 t).neg.congr_of_eventuallyEq hloc).congr_deriv ?_
    rw [abs_of_neg ht]; ring
  · simp only [abs_zero, mul_zero]; rw [hasDerivAt_iff_tendsto_slope_zero]
    have hc : Continuous (fun h : ℝ ↦ h * |h|) := continuous_id.mul continuous_abs
    have hlim : Tendsto (fun h : ℝ ↦ h * |h|) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [zero_mul] using
        (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 : h ≠ 0 := by simpa using hh
    rw [zero_add, abs_zero, zero_pow three_ne_zero, sub_zero, smul_eq_mul]
    calc h * |h| = h⁻¹ * (h ^ 2 * |h|) := by field_simp [hh0]
      _ = h⁻¹ * (|h| ^ 2 * |h|) := by rw [sq_abs]
      _ = h⁻¹ * |h| ^ 3 := by ring
  · have hloc : (fun x : ℝ ↦ |x| ^ 3) =ᶠ[𝓝 t] fun x : ℝ ↦ x ^ 3 := by
      filter_upwards [Ioi_mem_nhds ht] with x hx; rw [abs_of_pos hx]
    refine ((hasDerivAt_pow 3 t).congr_of_eventuallyEq hloc).congr_deriv ?_
    rw [abs_of_pos ht]; ring

/-- Exact derivative identity `d/du seaIceDragPotential1D(u) = seaIceDragForce1D(u)`. -/
theorem hasDerivAt_seaIceDragPotential1D (ρ_o C_o ρ_a C_a u_o u_a u : ℝ) :
    HasDerivAt (seaIceDragPotential1D ρ_o C_o ρ_a C_a u_o u_a)
      (seaIceDragForce1D ρ_o C_o ρ_a C_a u_o u_a u) u := by
  have hsub : HasDerivAt (fun v : ℝ ↦ u_o - v) (-1) u := by
    simpa using (hasDerivAt_const u u_o).fun_sub (hasDerivAt_id u)
  have hcomp : HasDerivAt (fun v : ℝ ↦ |u_o - v| ^ 3) (-3 * |u_o - u| * (u_o - u)) u := by
    simpa [Function.comp_def, mul_assoc] using
      ((hasDerivAt_abs_cube (u_o - u)).comp u hsub).congr_deriv
        (by ring : 3 * |u_o - u| * (u_o - u) * -1 = -3 * |u_o - u| * (u_o - u))
  have h1 := hcomp.const_mul (-(1 / 3 : ℝ) * ρ_o * C_o)
  have h2 : HasDerivAt (fun v : ℝ ↦ (ρ_a * C_a * |u_a| * u_a) * v) (ρ_a * C_a * |u_a| * u_a) u := by
    simpa using (hasDerivAt_id u).const_mul (ρ_a * C_a * |u_a| * u_a)
  change HasDerivAt (fun v : ℝ ↦ -(1 / 3 : ℝ) * ρ_o * C_o * |u_o - v| ^ 3 +
    (ρ_a * C_a * |u_a| * u_a) * v) _ u
  convert h1.fun_add h2 using 1
  rw [seaIceDragForce1D_def]; ring

private lemma strictMono_abs_mul_self : StrictMono (fun t : ℝ ↦ |t| * t) := fun x y hxy ↦ by
  dsimp only
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy.le)]; nlinarith
  · rcases le_or_gt 0 y with hy | hy
    · rw [abs_of_neg hx, abs_of_nonneg hy]; nlinarith
    · rw [abs_of_neg hx, abs_of_neg hy]; nlinarith

/-- For `0 < ρ_o * C_o`, the 1D quadratic drag force is strictly decreasing in `u`. -/
theorem strictAnti_seaIceDragForce1D {ρ_o C_o : ℝ} (hdrag : 0 < ρ_o * C_o) (ρ_a C_a u_o u_a : ℝ) :
    StrictAnti (seaIceDragForce1D ρ_o C_o ρ_a C_a u_o u_a) := fun u₁ u₂ hlt ↦ by
  rw [seaIceDragForce1D_def, seaIceDragForce1D_def]
  linarith [mul_lt_mul_of_pos_left (strictMono_abs_mul_self (by linarith : u_o - u₂ < u_o - u₁))
    hdrag]

/-- For `0 ≤ ρ_o * C_o`, the 1D quadratic drag force is antitone in `u`. -/
theorem antitone_seaIceDragForce1D {ρ_o C_o : ℝ} (hdrag : 0 ≤ ρ_o * C_o) (ρ_a C_a u_o u_a : ℝ) :
    Antitone (seaIceDragForce1D ρ_o C_o ρ_a C_a u_o u_a) := fun u₁ u₂ hle ↦ by
  rw [seaIceDragForce1D_def, seaIceDragForce1D_def]
  linarith [mul_le_mul_of_nonneg_left
    (strictMono_abs_mul_self.monotone (by linarith : u_o - u₂ ≤ u_o - u₁)) hdrag]

/-- When `0 < ρ_o * C_o`, `seaIceDragPotential1D` is strictly concave on `ℝ`. -/
theorem strictConcaveOn_seaIceDragPotential1D {ρ_o C_o : ℝ} (hdrag : 0 < ρ_o * C_o)
    (ρ_a C_a u_o u_a : ℝ) :
    StrictConcaveOn ℝ Set.univ (seaIceDragPotential1D ρ_o C_o ρ_a C_a u_o u_a) := by
  refine StrictAnti.strictConcaveOn_univ_of_deriv (continuous_iff_continuousAt.mpr fun u ↦
    (hasDerivAt_seaIceDragPotential1D ρ_o C_o ρ_a C_a u_o u_a u).continuousAt) ?_
  rw [funext fun u ↦ (hasDerivAt_seaIceDragPotential1D ρ_o C_o ρ_a C_a u_o u_a u).deriv]
  exact strictAnti_seaIceDragForce1D hdrag ρ_a C_a u_o u_a

theorem strictConvexOn_neg_seaIceDragPotential1D {ρ_o C_o : ℝ} (hdrag : 0 < ρ_o * C_o)
    (ρ_a C_a u_o u_a : ℝ) :
    StrictConvexOn ℝ Set.univ (fun u : ℝ ↦ -seaIceDragPotential1D ρ_o C_o ρ_a C_a u_o u_a u) :=
  (strictConcaveOn_seaIceDragPotential1D hdrag ρ_a C_a u_o u_a).neg

/-- Free-drift equilibrium (`u_a = 0`, `ρ_o * C_o ≠ 0`): drag vanishes iff `u = u_o`. -/
theorem seaIceDragForce1D_zero_atm_eq_zero_iff {ρ_o C_o : ℝ} (hdrag : ρ_o * C_o ≠ 0)
    (ρ_a C_a u_o u : ℝ) : seaIceDragForce1D ρ_o C_o ρ_a C_a u_o 0 u = 0 ↔ u = u_o := by
  rw [seaIceDragForce1D_def]
  simp only [abs_zero, mul_zero, add_zero, mul_assoc, mul_eq_zero, abs_eq_zero, or_self]
  constructor
  · rintro (h0 | h0 | h0)
    · exact False.elim (hdrag (by simp [h0]))
    · exact False.elim (hdrag (by simp [h0]))
    · linarith
  · intro h; subst h; simp

theorem abs_seaIceDragForce1D_zero_atm {ρ_o C_o : ℝ} (hdrag : 0 ≤ ρ_o * C_o) (ρ_a C_a u_o u : ℝ) :
    |seaIceDragForce1D ρ_o C_o ρ_a C_a u_o 0 u| = ρ_o * C_o * |u_o - u| ^ 2 := by
  rw [seaIceDragForce1D_def]
  simp only [abs_zero, mul_zero, add_zero, abs_mul, abs_abs, abs_of_nonneg hdrag]; ring

/-- Quadratic vanishing sensitivity at free drift: `d/du seaIceDragForce1D(u_o) = 0`. -/
theorem hasDerivAt_seaIceDragForce1D_at_ocean (ρ_o C_o ρ_a C_a u_o u_a : ℝ) :
    HasDerivAt (seaIceDragForce1D ρ_o C_o ρ_a C_a u_o u_a) 0 u_o := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hc : Continuous (fun h : ℝ ↦ -(ρ_o * C_o * |h|)) :=
    (continuous_const.mul continuous_abs).neg
  have hlim : Tendsto (fun h : ℝ ↦ -(ρ_o * C_o * |h|)) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [abs_zero, mul_zero, neg_zero] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : h ≠ 0 := by simpa using hh
  simp only [seaIceDragForce1D_def, sub_self, abs_zero, mul_zero, zero_add, add_sub_cancel_right,
    sub_add_cancel_left, abs_neg, smul_eq_mul]
  field_simp [hh0]

/-- Hat-shaped periodic ocean velocity profile `u_o(y) = U_o * (1 - |1 - 2 * y / L|)`. -/
def hatOceanVelocity (U_o L y : ℝ) : ℝ := U_o * (1 - |1 - 2 * y / L|)

theorem hatOceanVelocity_def (U_o L y : ℝ) :
    hatOceanVelocity U_o L y = U_o * (1 - |1 - 2 * y / L|) := rfl

@[simp, grind =] theorem hatOceanVelocity_zero (U_o L : ℝ) :
    hatOceanVelocity U_o L 0 = 0 := by simp [hatOceanVelocity_def]

@[simp, grind =] theorem hatOceanVelocity_right (U_o : ℝ) {L : ℝ} (hL : L ≠ 0) :
    hatOceanVelocity U_o L L = 0 := by
  rw [hatOceanVelocity_def, show 2 * L / L = 2 by field_simp [hL]]; norm_num

theorem hatOceanVelocity_midpoint (U_o : ℝ) {L : ℝ} (hL : L ≠ 0) :
    hatOceanVelocity U_o L (L / 2) = U_o := by
  rw [hatOceanVelocity_def, show 2 * (L / 2) / L = 1 by field_simp [hL]]; norm_num

theorem hatOceanVelocity_symm (U_o L y : ℝ) :
    hatOceanVelocity U_o L (L - y) = hatOceanVelocity U_o L y := by
  rw [hatOceanVelocity_def, hatOceanVelocity_def]
  by_cases hL : L = 0
  · subst hL; simp
  · rw [show 1 - 2 * (L - y) / L = -(1 - 2 * y / L) by field_simp [hL]; ring, abs_neg]

theorem hatOceanVelocity_nonneg {U_o L y : ℝ} (hU : 0 ≤ U_o) (hL : 0 < L) (hy : y ∈ Set.Icc 0 L) :
    0 ≤ hatOceanVelocity U_o L y := by
  rw [hatOceanVelocity_def]
  have habs : |1 - 2 * y / L| ≤ 1 := abs_le.mpr
    ⟨by linarith [(div_le_iff₀ hL).mpr (by linarith [hy.2] : 2 * y ≤ 2 * L)],
     by linarith [div_nonneg (mul_nonneg zero_le_two hy.1) hL.le]⟩
  exact mul_nonneg hU (by linarith)

theorem hatOceanVelocity_le {U_o : ℝ} (hU : 0 ≤ U_o) (L y : ℝ) :
    hatOceanVelocity U_o L y ≤ U_o := by
  rw [hatOceanVelocity_def]
  exact mul_le_of_le_one_right hU (by linarith [abs_nonneg (1 - 2 * y / L)])

theorem continuous_hatOceanVelocity (U_o L : ℝ) : Continuous (hatOceanVelocity U_o L) :=
  continuous_const.mul (continuous_const.sub
    (continuous_const.sub ((continuous_const.mul continuous_id).div_const L)).abs)

end SeaIceContinuumAndDrag

/-! ### 4. Hibler's Viscous-Plastic Sea Ice Rheology and 1D Reduction -/

section HiblerViscousPlastic

/-- Hibler sea-ice strength / equilibrium pressure `p(A) = p* H exp(-C (1 - A))`. -/
def hiblerIceStrength (pStar H C A : ℝ) : ℝ := pStar * H * Real.exp (-C * (1 - A))

theorem hiblerIceStrength_def (pStar H C A : ℝ) :
    hiblerIceStrength pStar H C A = pStar * H * Real.exp (-C * (1 - A)) := rfl

@[simp, grind =]
theorem hiblerIceStrength_one (pStar H C : ℝ) : hiblerIceStrength pStar H C 1 = pStar * H := by
  simp [hiblerIceStrength_def]

theorem hiblerIceStrength_pos {pStar H : ℝ} (hp : 0 < pStar) (hH : 0 < H) (C A : ℝ) :
    0 < hiblerIceStrength pStar H C A := mul_pos (mul_pos hp hH) (Real.exp_pos _)

theorem hiblerIceStrength_nonneg {pStar H : ℝ} (hp : 0 ≤ pStar) (hH : 0 ≤ H) (C A : ℝ) :
    0 ≤ hiblerIceStrength pStar H C A := mul_nonneg (mul_nonneg hp hH) (Real.exp_pos _).le

theorem strictMono_hiblerIceStrength {pStar H C : ℝ} (hp : 0 < pStar) (hH : 0 < H) (hC : 0 < C) :
    StrictMono (hiblerIceStrength pStar H C) := fun _ _ hlt ↦ by
  rw [hiblerIceStrength_def, hiblerIceStrength_def]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) (mul_pos hp hH)

theorem contDiff_hiblerIceStrength (pStar H C : ℝ) : ContDiff ℝ ⊤ (hiblerIceStrength pStar H C) :=
  contDiff_const.mul (contDiff_const.mul (contDiff_const.sub contDiff_id)).exp

/-- Hibler regularized strain-rate invariant magnitude `Δ(t, s) = √(e⁻² s² + t² + Δ_min²)`. -/
def hiblerDelta (e Δmin : ℝ) (ι : ℝ × ℝ) : ℝ :=
  Real.sqrt (e ^ (-2 : ℤ) * ι.2 ^ 2 + ι.1 ^ 2 + Δmin ^ 2)

theorem hiblerDelta_def (e Δmin : ℝ) (ι : ℝ × ℝ) :
    hiblerDelta e Δmin ι = Real.sqrt (e ^ (-2 : ℤ) * ι.2 ^ 2 + ι.1 ^ 2 + Δmin ^ 2) := rfl

@[simp, grind =] theorem hiblerDelta_zero (e Δmin : ℝ) : hiblerDelta e Δmin 0 = |Δmin| := by
  simp [hiblerDelta_def, Real.sqrt_sq_eq_abs]

private lemma inv_sq_nonneg (e : ℝ) : 0 ≤ e ^ (-2 : ℤ) := by rw [zpow_neg, inv_nonneg]; positivity

theorem le_hiblerDelta (e : ℝ) {Δmin : ℝ} (hΔ : 0 ≤ Δmin) (ι : ℝ × ℝ) :
    Δmin ≤ hiblerDelta e Δmin ι := by
  rw [hiblerDelta_def]
  simpa only [Real.sqrt_sq hΔ] using Real.sqrt_le_sqrt
    (by linarith [mul_nonneg (inv_sq_nonneg e) (sq_nonneg ι.2), sq_nonneg ι.1] :
      Δmin ^ 2 ≤ e ^ (-2 : ℤ) * ι.2 ^ 2 + ι.1 ^ 2 + Δmin ^ 2)

theorem hiblerDelta_pos (e : ℝ) {Δmin : ℝ} (hΔ : 0 < Δmin) (ι : ℝ × ℝ) :
    0 < hiblerDelta e Δmin ι := lt_of_lt_of_le hΔ (le_hiblerDelta e hΔ.le ι)

theorem hiblerDelta_nonneg (e Δmin : ℝ) (ι : ℝ × ℝ) : 0 ≤ hiblerDelta e Δmin ι := Real.sqrt_nonneg _

/-- Hibler volumetric viscous-plastic coefficient `ψ₁(ι, A) = (p(A) / Δ(ι)) * tr(Du)`. -/
def hiblerPsi1 (pStar H C e Δmin A : ℝ) (ι : ℝ × ℝ) : ℝ :=
  (hiblerIceStrength pStar H C A / hiblerDelta e Δmin ι) * ι.1

theorem hiblerPsi1_def (pStar H C e Δmin A : ℝ) (ι : ℝ × ℝ) :
    hiblerPsi1 pStar H C e Δmin A ι =
      (hiblerIceStrength pStar H C A / hiblerDelta e Δmin ι) * ι.1 := rfl

@[simp, grind =] theorem hiblerPsi1_zero (pStar H C e Δmin A : ℝ) :
    hiblerPsi1 pStar H C e Δmin A (0, 0) = 0 := by simp [hiblerPsi1_def]

/-- Hibler deviatoric viscous-plastic shear coefficient `ψ₂(ι, A) = p(A) / (2 e² Δ(ι))`. -/
def hiblerPsi2 (pStar H C e Δmin A : ℝ) (ι : ℝ × ℝ) : ℝ :=
  hiblerIceStrength pStar H C A / (2 * e ^ 2 * hiblerDelta e Δmin ι)

theorem hiblerPsi2_def (pStar H C e Δmin A : ℝ) (ι : ℝ × ℝ) :
    hiblerPsi2 pStar H C e Δmin A ι =
      hiblerIceStrength pStar H C A / (2 * e ^ 2 * hiblerDelta e Δmin ι) := rfl

theorem isotropicModel2_hibler_zero (pStar H C e Δmin A : ℝ) :
    isotropicModel2 (hiblerPsi1 pStar H C e Δmin A) (hiblerPsi2 pStar H C e Δmin A) 0 = 0 :=
  (isotropicModel2_zero_eq_zero_iff _ _).mpr (hiblerPsi1_zero pStar H C e Δmin A)

theorem isSymmConstitutive2_hibler (pStar H C e Δmin A : ℝ) :
    IsSymmConstitutive2
      (isotropicModel2 (hiblerPsi1 pStar H C e Δmin A) (hiblerPsi2 pStar H C e Δmin A)) :=
  isSymmConstitutive2_isotropicModel2 _ _

theorem isIsotropic2_hibler (pStar H C e Δmin A : ℝ) :
    IsIsotropic2
      (isotropicModel2 (hiblerPsi1 pStar H C e Δmin A) (hiblerPsi2 pStar H C e Δmin A)) :=
  isIsotropic2_isotropicModel2 _ _

theorem hiblerPsi1_mul_fst_nonneg {pStar H : ℝ} (hp : 0 ≤ pStar) (hH : 0 ≤ H)
    (C e Δmin A : ℝ) (ι : ℝ × ℝ) : 0 ≤ hiblerPsi1 pStar H C e Δmin A ι * ι.1 := by
  rw [hiblerPsi1_def, mul_assoc, ← pow_two]
  exact mul_nonneg (div_nonneg (hiblerIceStrength_nonneg hp hH C A) (hiblerDelta_nonneg e Δmin ι))
    (sq_nonneg _)

theorem hiblerPsi2_pos {pStar H e Δmin : ℝ} (hp : 0 < pStar) (hH : 0 < H) (he : 0 < e)
    (hΔ : 0 < Δmin) (C A : ℝ) (ι : ℝ × ℝ) : 0 < hiblerPsi2 pStar H C e Δmin A ι :=
  div_pos (hiblerIceStrength_pos hp hH C A)
    (mul_pos (mul_pos zero_lt_two (sq_pos_of_pos he)) (hiblerDelta_pos e hΔ ι))

theorem hiblerPsi2_nonneg {pStar H : ℝ} (hp : 0 ≤ pStar) (hH : 0 ≤ H)
    (C e Δmin A : ℝ) (ι : ℝ × ℝ) : 0 ≤ hiblerPsi2 pStar H C e Δmin A ι :=
  div_nonneg (hiblerIceStrength_nonneg hp hH C A)
    (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg e)) (hiblerDelta_nonneg e Δmin ι))

/-- Unconditional thermodynamic dissipativity `C(Du) : Du ≥ 0` of Hibler's 2D model. -/
theorem dissipation_hibler_nonneg {pStar H : ℝ} (hp : 0 ≤ pStar) (hH : 0 ≤ H)
    (C e Δmin A : ℝ) (u : VelocityField2) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ doubleContract2 (isotropicModel2 (hiblerPsi1 pStar H C e Δmin A)
      (hiblerPsi2 pStar H C e Δmin A) (strainRate2 u x)) (strainRate2 u x) := by
  refine dissipation_nonneg_of_psi_nonneg ?_ (hiblerPsi2_nonneg hp hH C e Δmin A _)
  rw [← trace_strainRate2_eq_divergence2]
  exact hiblerPsi1_mul_fst_nonneg hp hH C e Δmin A (principalInvariants2 (strainRate2 u x))

/-- Exact invariant elliptical yield identity for Hibler's 2D viscous-plastic rheology. -/
theorem hibler_elliptical_yield_eq {e Δmin : ℝ} (he : e ≠ 0) (hΔ : 0 < Δmin) (pStar H C A : ℝ)
    (ι : ℝ × ℝ) :
    hiblerPsi1 pStar H C e Δmin A ι ^ 2 + (2 * e * hiblerPsi2 pStar H C e Δmin A ι * ι.2) ^ 2 =
      hiblerIceStrength pStar H C A ^ 2 * (ι.1 ^ 2 + e ^ (-2 : ℤ) * ι.2 ^ 2) /
        hiblerDelta e Δmin ι ^ 2 := by
  have hd_ne : hiblerDelta e Δmin ι ≠ 0 := (hiblerDelta_pos e hΔ ι).ne'
  rw [hiblerPsi1_def, hiblerPsi2_def, zpow_neg, zpow_two]; field_simp [he, hd_ne]

/-- Strict elliptical yield-curve interior bound `ψ₁(ι, A)² + (2 e ψ₂(ι, A) ι.2)² < p(A)²`. -/
theorem hibler_elliptical_yield_lt {pStar H e Δmin : ℝ} (hp : 0 < pStar) (hH : 0 < H)
    (he : e ≠ 0) (hΔ : 0 < Δmin) (C A : ℝ) (ι : ℝ × ℝ) :
    hiblerPsi1 pStar H C e Δmin A ι ^ 2 + (2 * e * hiblerPsi2 pStar H C e Δmin A ι * ι.2) ^ 2 <
      hiblerIceStrength pStar H C A ^ 2 := by
  rw [hibler_elliptical_yield_eq he hΔ pStar H C A ι]
  have hden_pos : 0 < hiblerDelta e Δmin ι ^ 2 := sq_pos_of_pos (hiblerDelta_pos e hΔ ι)
  have hsq_delta : hiblerDelta e Δmin ι ^ 2 = e ^ (-2 : ℤ) * ι.2 ^ 2 + ι.1 ^ 2 + Δmin ^ 2 := by
    rw [hiblerDelta_def, Real.sq_sqrt]
    exact add_nonneg (add_nonneg (mul_nonneg (inv_sq_nonneg e) (sq_nonneg ι.2)) (sq_nonneg ι.1))
      (sq_nonneg Δmin)
  have hlt_num : ι.1 ^ 2 + e ^ (-2 : ℤ) * ι.2 ^ 2 < hiblerDelta e Δmin ι ^ 2 := by
    rw [hsq_delta]; linarith [sq_pos_of_pos hΔ]
  have hp_pos : 0 < hiblerIceStrength pStar H C A ^ 2 :=
    sq_pos_of_pos (hiblerIceStrength_pos hp hH C A)
  rw [div_lt_iff₀ hden_pos]; nlinarith

/-- Tensor-level elliptical yield identity on `S = C_Hibler(D)` for any `2 × 2` matrix `D`. -/
theorem hibler_tensor_elliptical_yield_eq {pStar H e Δmin : ℝ} (hp : 0 ≤ pStar) (hH : 0 ≤ H)
    (he : e ≠ 0) (hΔ : 0 < Δmin) (C A : ℝ) (D : Matrix (Fin 2) (Fin 2) ℝ) :
    ((1 / 2 : ℝ) * (isotropicModel2 (hiblerPsi1 pStar H C e Δmin A)
        (hiblerPsi2 pStar H C e Δmin A) D).trace) ^ 2 +
      (2 * e * tensorHalfNorm2 (deviatoric2 (isotropicModel2 (hiblerPsi1 pStar H C e Δmin A)
        (hiblerPsi2 pStar H C e Δmin A) D))) ^ 2 =
      hiblerIceStrength pStar H C A ^ 2 *
        ((principalInvariants2 D).1 ^ 2 + e ^ (-2 : ℤ) * (principalInvariants2 D).2 ^ 2) /
        hiblerDelta e Δmin (principalInvariants2 D) ^ 2 := by
  set S := isotropicModel2 (hiblerPsi1 pStar H C e Δmin A) (hiblerPsi2 pStar H C e Δmin A) D
  have htr : (1 / 2 : ℝ) * S.trace = hiblerPsi1 pStar H C e Δmin A (principalInvariants2 D) := by
    simp only [S, isotropicModel2_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, trace_deviatoric2, mul_zero, add_zero]; ring
  have hdev : deviatoric2 S =
      hiblerPsi2 pStar H C e Δmin A (principalInvariants2 D) • deviatoric2 D := by
    simp only [S, isotropicModel2_def, deviatoric2_add, deviatoric2_smul, deviatoric2_one,
      smul_zero, zero_add, deviatoric2_deviatoric2]
  have hnorm : tensorHalfNorm2 (deviatoric2 S) =
      hiblerPsi2 pStar H C e Δmin A (principalInvariants2 D) * (principalInvariants2 D).2 := by
    rw [hdev, tensorHalfNorm2_smul,
      abs_of_nonneg (hiblerPsi2_nonneg hp hH C e Δmin A (principalInvariants2 D)),
      principalInvariants2_snd]
  rw [htr, hnorm, ← mul_assoc (2 * e), hibler_elliptical_yield_eq he hΔ pStar H C A]

/-- Tensor-level strict elliptical yield-curve bound on `S = C_Hibler(D)`. -/
theorem hibler_tensor_elliptical_yield_lt {pStar H e Δmin : ℝ} (hp : 0 < pStar) (hH : 0 < H)
    (he : e ≠ 0) (hΔ : 0 < Δmin) (C A : ℝ) (D : Matrix (Fin 2) (Fin 2) ℝ) :
    ((1 / 2 : ℝ) * (isotropicModel2 (hiblerPsi1 pStar H C e Δmin A)
        (hiblerPsi2 pStar H C e Δmin A) D).trace) ^ 2 +
      (2 * e * tensorHalfNorm2 (deviatoric2 (isotropicModel2 (hiblerPsi1 pStar H C e Δmin A)
        (hiblerPsi2 pStar H C e Δmin A) D))) ^ 2 <
      hiblerIceStrength pStar H C A ^ 2 := by
  rw [hibler_tensor_elliptical_yield_eq hp.le hH.le he hΔ C A D,
    ← hibler_elliptical_yield_eq he hΔ pStar H C A]
  exact hibler_elliptical_yield_lt hp hH he hΔ C A (principalInvariants2 D)

/-- One-dimensional Hibler shear viscosity `ψ(s, A) = (p(A) / (2 e)) / √(s² + (e Δ_min)²)`. -/
def hiblerShearViscosity1D (pStar H C e Δmin s A : ℝ) : ℝ :=
  (hiblerIceStrength pStar H C A / (2 * e)) * (1 / Real.sqrt (s ^ 2 + (e * Δmin) ^ 2))

theorem hiblerShearViscosity1D_def (pStar H C e Δmin s A : ℝ) :
    hiblerShearViscosity1D pStar H C e Δmin s A =
      (hiblerIceStrength pStar H C A / (2 * e)) *
        (1 / Real.sqrt (s ^ 2 + (e * Δmin) ^ 2)) := rfl

@[simp, grind =] theorem hiblerShearViscosity1D_neg_strain (pStar H C e Δmin s A : ℝ) :
    hiblerShearViscosity1D pStar H C e Δmin (-s) A =
      hiblerShearViscosity1D pStar H C e Δmin s A := by simp [hiblerShearViscosity1D_def]

@[simp, grind =] theorem hiblerShearViscosity1D_abs (pStar H C e Δmin s A : ℝ) :
    hiblerShearViscosity1D pStar H C e Δmin |s| A =
      hiblerShearViscosity1D pStar H C e Δmin s A := by simp [hiblerShearViscosity1D_def, sq_abs]

theorem hiblerShearViscosity1D_pos {pStar H e Δmin : ℝ} (hp : 0 < pStar) (hH : 0 < H)
    (he : 0 < e) (hΔ : 0 < Δmin) (C s A : ℝ) :
    0 < hiblerShearViscosity1D pStar H C e Δmin s A :=
  mul_pos (div_pos (hiblerIceStrength_pos hp hH C A) (mul_pos zero_lt_two he))
    (one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity)))

theorem hiblerShearViscosity1D_nonneg {pStar H e : ℝ} (hp : 0 ≤ pStar) (hH : 0 ≤ H)
    (he : 0 ≤ e) (C Δmin s A : ℝ) :
    0 ≤ hiblerShearViscosity1D pStar H C e Δmin s A :=
  mul_nonneg (div_nonneg (hiblerIceStrength_nonneg hp hH C A) (mul_nonneg zero_le_two he))
    (one_div_nonneg.mpr (Real.sqrt_nonneg _))

/-- Exact derivation of 1D Hibler shear viscosity from `hiblerPsi2` along `ι = (0, |γDot|)`. -/
theorem hiblerPsi2_zero_eq_hiblerShearViscosity1D {e : ℝ} (he : 0 < e)
    (pStar H C Δmin γDot A : ℝ) :
    hiblerPsi2 pStar H C e Δmin A (0, |γDot|) =
      hiblerShearViscosity1D pStar H C e Δmin |γDot| A := by
  rw [hiblerPsi2_def, hiblerShearViscosity1D_def, hiblerDelta_def]
  have hmul : e ^ 2 * (e ^ (-2 : ℤ) * |γDot| ^ 2 + (0 : ℝ) ^ 2 + Δmin ^ 2) =
      |γDot| ^ 2 + (e * Δmin) ^ 2 := by rw [zpow_neg, zpow_two]; field_simp [he.ne']; ring
  have hsqrt : e * Real.sqrt (e ^ (-2 : ℤ) * |γDot| ^ 2 + (0 : ℝ) ^ 2 + Δmin ^ 2) =
      Real.sqrt (|γDot| ^ 2 + (e * Δmin) ^ 2) := by
    conv_lhs => arg 1; rw [← Real.sqrt_sq he.le]
    rw [← Real.sqrt_mul (sq_nonneg e), hmul]
  rw [show 2 * e ^ 2 * Real.sqrt (e ^ (-2 : ℤ) * |γDot| ^ 2 + (0 : ℝ) ^ 2 + Δmin ^ 2) =
    (2 * e) * Real.sqrt (|γDot| ^ 2 + (e * Δmin) ^ 2) by rw [← hsqrt]; ring]
  ring

theorem hiblerShearViscosity1D_zero_strain {e Δmin : ℝ} (he : 0 < e) (hΔ : 0 < Δmin)
    (pStar H C A : ℝ) :
    hiblerShearViscosity1D pStar H C e Δmin 0 A =
      hiblerIceStrength pStar H C A / (2 * e ^ 2 * Δmin) := by
  rw [hiblerShearViscosity1D_def, zero_pow two_ne_zero, zero_add,
    Real.sqrt_sq (mul_pos he hΔ).le]; ring

theorem hiblerShearViscosity1D_le_zero_strain {pStar H e Δmin : ℝ} (hp : 0 ≤ pStar)
    (hH : 0 ≤ H) (he : 0 < e) (hΔ : 0 < Δmin) (C s A : ℝ) :
    hiblerShearViscosity1D pStar H C e Δmin s A ≤ hiblerShearViscosity1D pStar H C e Δmin 0 A := by
  rw [hiblerShearViscosity1D_def, hiblerShearViscosity1D_def]
  have hsq : Real.sqrt (0 ^ 2 + (e * Δmin) ^ 2) ≤ Real.sqrt (s ^ 2 + (e * Δmin) ^ 2) :=
    Real.sqrt_le_sqrt (by linarith [sq_nonneg s])
  exact mul_le_mul_of_nonneg_left
    (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) hsq)
    (div_nonneg (hiblerIceStrength_nonneg hp hH C A) (mul_nonneg zero_le_two he.le))

/-- Shear-thinning: `s ↦ hiblerShearViscosity1D ... s A` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_hiblerShearViscosity1D {pStar H e Δmin : ℝ} (hp : 0 < pStar) (hH : 0 < H)
    (he : 0 < e) (hΔ : 0 < Δmin) (C A : ℝ) :
    StrictAntiOn (fun s : ℝ ↦ hiblerShearViscosity1D pStar H C e Δmin s A) (Set.Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  dsimp only; rw [hiblerShearViscosity1D_def, hiblerShearViscosity1D_def]
  have hsq : s₁ ^ 2 + (e * Δmin) ^ 2 < s₂ ^ 2 + (e * Δmin) ^ 2 := by
    have h1 : s₁ ^ 2 < s₂ ^ 2 := sq_lt_sq' (by linarith [mem_Ici.mp hs₁]) hlt; linarith
  exact mul_lt_mul_of_pos_left (one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_lt_sqrt (by positivity) hsq))
    (div_pos (hiblerIceStrength_pos hp hH C A) (mul_pos zero_lt_two he))

/-- Smoothness (`C^∞`) of `s ↦ hiblerShearViscosity1D ... s A` on `ℝ` for `0 < e`, `0 < Δ_min`. -/
theorem contDiff_hiblerShearViscosity1D_strain (pStar H C : ℝ) {e Δmin : ℝ} (he : 0 < e)
    (hΔ : 0 < Δmin) (A : ℝ) :
    ContDiff ℝ ⊤ (fun s : ℝ ↦ hiblerShearViscosity1D pStar H C e Δmin s A) := by
  have hsqrt : ContDiff ℝ ⊤ (fun s : ℝ ↦ Real.sqrt (s ^ 2 + (e * Δmin) ^ 2)) :=
    ((contDiff_id.pow 2).add contDiff_const).sqrt
      fun s ↦ (add_pos_of_nonneg_of_pos (sq_nonneg s) (sq_pos_of_pos (mul_pos he hΔ))).ne'
  exact contDiff_const.mul (contDiff_const.div hsqrt fun s ↦ (Real.sqrt_pos.mpr
    (add_pos_of_nonneg_of_pos (sq_nonneg s) (sq_pos_of_pos (mul_pos he hΔ)))).ne')

/-- Exact derivative of the 1D Hibler shear stress-strain map
`s ↦ hiblerShearViscosity1D ... s A * s`. -/
theorem hasDerivAt_hiblerStress1D (pStar H C : ℝ) {e Δmin : ℝ} (he : 0 < e) (hΔ : 0 < Δmin)
    (A s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ hiblerShearViscosity1D pStar H C e Δmin r A * r)
      ((hiblerIceStrength pStar H C A / (2 * e)) * (e * Δmin) ^ 2 /
        (s ^ 2 + (e * Δmin) ^ 2) ^ (3 / 2 : ℝ)) s := by
  set P : ℝ := hiblerIceStrength pStar H C A / (2 * e)
  set δ : ℝ := e * Δmin
  have hδ : 0 < δ := mul_pos he hΔ
  have hq : 0 < s ^ 2 + δ ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (s ^ 2 + δ ^ 2) := Real.sqrt_pos.mpr hq
  have hbase : HasDerivAt (fun r : ℝ ↦ r ^ 2 + δ ^ 2) (2 * s) s := by
    convert (hasDerivAt_pow 2 s).add_const (δ ^ 2) using 1; ring
  have hc1 : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 s := hasDerivAt_const s (1 : ℝ)
  have hid : HasDerivAt (fun r : ℝ ↦ r) 1 s := hasDerivAt_id s
  have hscaled := ((hc1.fun_div (hbase.sqrt hq.ne') hsqrt_pos.ne').fun_mul hid).const_mul P
  have hrpow32 : (s ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ) =
      (s ^ 2 + δ ^ 2) * Real.sqrt (s ^ 2 + δ ^ 2) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hq, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have halg : P * ((0 * Real.sqrt (s ^ 2 + δ ^ 2) - 1 * (2 * s / (2 * Real.sqrt (s ^ 2 + δ ^ 2)))) /
        Real.sqrt (s ^ 2 + δ ^ 2) ^ 2 * s + 1 / Real.sqrt (s ^ 2 + δ ^ 2) * 1) =
      P * δ ^ 2 / (s ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ) := by
    rw [hrpow32, Real.sq_sqrt hq.le]; field_simp [hq.ne', hsqrt_pos.ne']; ring
  have hfun : (fun r : ℝ ↦ P * (1 / Real.sqrt (r ^ 2 + δ ^ 2) * r)) =
      fun r : ℝ ↦ hiblerShearViscosity1D pStar H C e Δmin r A * r := funext fun r ↦ by
    simp only [hiblerShearViscosity1D_def, P, δ, mul_assoc]
  rw [hfun, halg] at hscaled; exact hscaled

theorem deriv_hiblerStress1D_pos {pStar H e Δmin : ℝ} (hp : 0 < pStar) (hH : 0 < H)
    (he : 0 < e) (hΔ : 0 < Δmin) (C A s : ℝ) :
    0 < deriv (fun r : ℝ ↦ hiblerShearViscosity1D pStar H C e Δmin r A * r) s := by
  rw [(hasDerivAt_hiblerStress1D pStar H C he hΔ A s).deriv]
  exact div_pos (mul_pos (div_pos (hiblerIceStrength_pos hp hH C A) (mul_pos zero_lt_two he))
    (sq_pos_of_pos (mul_pos he hΔ))) (Real.rpow_pos_of_pos (by positivity) _)

theorem strictMono_hiblerStress1D {pStar H e Δmin : ℝ} (hp : 0 < pStar) (hH : 0 < H)
    (he : 0 < e) (hΔ : 0 < Δmin) (C A : ℝ) :
    StrictMono (fun s : ℝ ↦ hiblerShearViscosity1D pStar H C e Δmin s A * s) :=
  strictMono_of_deriv_pos fun s ↦ deriv_hiblerStress1D_pos hp hH he hΔ C A s

/-- Strict plastic yield bound `|hiblerShearViscosity1D ... s A * s| < p(A) / (2 e)`. -/
theorem abs_hiblerStress1D_lt {pStar H e Δmin : ℝ} (hp : 0 < pStar) (hH : 0 < H)
    (he : 0 < e) (hΔ : 0 < Δmin) (C A s : ℝ) :
    |hiblerShearViscosity1D pStar H C e Δmin s A * s| <
      hiblerIceStrength pStar H C A / (2 * e) := by
  have hP : 0 < hiblerIceStrength pStar H C A / (2 * e) :=
    div_pos (hiblerIceStrength_pos hp hH C A) (mul_pos zero_lt_two he)
  rw [hiblerShearViscosity1D_def, mul_assoc, abs_mul, abs_of_pos hP]
  have hden_pos : 0 < Real.sqrt (s ^ 2 + (e * Δmin) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hlt_sqrt : |s| < Real.sqrt (s ^ 2 + (e * Δmin) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs s]
    exact Real.sqrt_lt_sqrt (sq_nonneg s) (lt_add_of_pos_right _ (sq_pos_of_pos (mul_pos he hΔ)))
  have hfrac : |1 / Real.sqrt (s ^ 2 + (e * Δmin) ^ 2) * s| < 1 := by
    rw [one_div_mul_eq_div, abs_div, abs_of_pos hden_pos, div_lt_one hden_pos]; exact hlt_sqrt
  exact mul_lt_of_lt_one_right hP hfrac

/-- Plastic yield limit as `s → +∞`: `hiblerShearViscosity1D ... s A * s → p(A) / (2 e)`. -/
theorem tendsto_hiblerStress1D_atTop (pStar H C e Δmin A : ℝ) :
    Tendsto (fun s : ℝ ↦ hiblerShearViscosity1D pStar H C e Δmin s A * s) atTop
      (𝓝 (hiblerIceStrength pStar H C A / (2 * e))) := by
  set P : ℝ := hiblerIceStrength pStar H C A / (2 * e)
  set δ : ℝ := e * Δmin
  have hrad : Tendsto (fun s : ℝ ↦ Real.sqrt (1 + (δ / s) ^ 2)) atTop (𝓝 1) := by
    simpa [Real.sqrt_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds.div_atTop tendsto_id).pow 2)).sqrt
  have hrad1 : Tendsto (fun s : ℝ ↦ P / Real.sqrt (1 + (δ / s) ^ 2)) atTop (𝓝 P) := by
    have h : Tendsto (fun s : ℝ ↦ P * (Real.sqrt (1 + (δ / s) ^ 2))⁻¹) atTop (𝓝 (P * 1⁻¹)) :=
      (tendsto_const_nhds (x := P)).mul (hrad.inv₀ one_ne_zero)
    simpa only [inv_one, mul_one, ← div_eq_mul_inv] using h
  refine hrad1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have hsqrt : Real.sqrt (s ^ 2 + δ ^ 2) = s * Real.sqrt (1 + (δ / s) ^ 2) := by
    rw [show s ^ 2 + δ ^ 2 = s ^ 2 * (1 + (δ / s) ^ 2) by field_simp [hs.ne'],
      Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  rw [hiblerShearViscosity1D_def]
  change P / Real.sqrt (1 + (δ / s) ^ 2) = P * (1 / Real.sqrt (s ^ 2 + δ ^ 2)) * s
  rw [hsqrt]; field_simp [hs.ne']

/-- Plastic yield limit as `s → -∞`: `hiblerShearViscosity1D ... s A * s → -p(A) / (2 e)`. -/
theorem tendsto_hiblerStress1D_atBot (pStar H C e Δmin A : ℝ) :
    Tendsto (fun s : ℝ ↦ hiblerShearViscosity1D pStar H C e Δmin s A * s) atBot
      (𝓝 (-(hiblerIceStrength pStar H C A / (2 * e)))) := by
  have hneg : (fun s : ℝ ↦ hiblerShearViscosity1D pStar H C e Δmin s A * s) =
      fun s : ℝ ↦ -(hiblerShearViscosity1D pStar H C e Δmin (-s) A * (-s)) := funext fun s ↦ by
    rw [hiblerShearViscosity1D_neg_strain]; ring
  rw [hneg]
  exact ((tendsto_hiblerStress1D_atTop pStar H C e Δmin A).comp tendsto_neg_atBot_atTop).neg

/-- Hibler's 1D effective shear viscosity incurs zero `monotonicityPenalty` on any `Q ⊆ ℝ²`. -/
theorem monotonicityPenalty_hiblerShearViscosity1D_eq_zero {pStar H e Δmin : ℝ} (hp : 0 < pStar)
    (hH : 0 < H) (he : 0 < e) (hΔ : 0 < Δmin) (C : ℝ) (Q : Set (ℝ × ℝ)) :
    monotonicityPenalty (fun s A ↦ hiblerShearViscosity1D pStar H C e Δmin s A) Q = 0 := by
  refine monotonicityPenalty_eq_zero_of_nonneg _ fun p _ ↦ ?_
  have hfun : (fun γ : ℝ ↦ hiblerShearViscosity1D pStar H C e Δmin |γ| p.2 * γ) =
      fun γ : ℝ ↦ hiblerShearViscosity1D pStar H C e Δmin γ p.2 * γ := funext fun γ ↦ by
    rw [hiblerShearViscosity1D_abs]
  rw [hfun]; exact (deriv_hiblerStress1D_pos hp hH he hΔ C p.2 p.1).le

/-- Benchmark Hibler ice strength scale `p* = 2000 N/m²`. -/
def hiblerPStar : ℝ := 2000
/-- Benchmark sea-ice thickness `H = 2 m`. -/
def hiblerH : ℝ := 2
/-- Benchmark Hibler concentration exponential factor `C = 20`. -/
def hiblerC : ℝ := 20
/-- Benchmark elliptical yield-curve eccentricity `e = 2`. -/
def hiblerEccentricity : ℝ := 2
/-- Benchmark Hibler regularization threshold `Δ_min = 2.5 × 10⁻⁶ s⁻¹`. -/
def hiblerDeltaMin : ℝ := 2.5e-6
/-- Benchmark seawater density `ρ_o = 1027 kg/m³`. -/
def seaIceRhoO : ℝ := 1027
/-- Benchmark air density `ρ_a = 1.2 kg/m³`. -/
def seaIceRhoA : ℝ := 1.2
/-- Benchmark ocean drag coefficient `C_o = 3 × 10⁻³`. -/
def seaIceCO : ℝ := 3e-3
/-- Benchmark atmosphere drag coefficient `C_a = 10⁻³`. -/
def seaIceCA : ℝ := 1e-3
/-- Benchmark periodic 1D sea-ice domain length `L = 100 km = 100000 m`. -/
def seaIceDomainL : ℝ := 100000

/-- Joint non-vacuity benchmark theorem verifying all structural, thermodynamic, yield-curve,
monotonicity, zero-penalty, drag-concavity, and ocean-profile bounds on the sea-ice parameters. -/
theorem seaIceBenchmark_properties (A U_o : ℝ) (hU : 0 ≤ U_o)
    (u : VelocityField2) (x : EuclideanSpace ℝ (Fin 2)) (D : Matrix (Fin 2) (Fin 2) ℝ)
    (hD : D.IsSymm) :
    0 < hiblerPStar ∧ 0 < hiblerH ∧ 0 < hiblerC ∧ 0 < hiblerEccentricity ∧
    0 < hiblerDeltaMin ∧ 0 < seaIceRhoO * seaIceCO ∧ 0 < seaIceRhoA * seaIceCA ∧
    0 < seaIceDomainL ∧ 0 < hiblerIceStrength hiblerPStar hiblerH hiblerC A ∧
    IsIsotropic2 (isotropicModel2
      (hiblerPsi1 hiblerPStar hiblerH hiblerC hiblerEccentricity hiblerDeltaMin A)
      (hiblerPsi2 hiblerPStar hiblerH hiblerC hiblerEccentricity hiblerDeltaMin A)) ∧
    (isotropicModel2
      (hiblerPsi1 hiblerPStar hiblerH hiblerC hiblerEccentricity hiblerDeltaMin A)
      (hiblerPsi2 hiblerPStar hiblerH hiblerC hiblerEccentricity hiblerDeltaMin A) D).IsSymm ∧
    0 ≤ doubleContract2 (isotropicModel2
      (hiblerPsi1 hiblerPStar hiblerH hiblerC hiblerEccentricity hiblerDeltaMin A)
      (hiblerPsi2 hiblerPStar hiblerH hiblerC hiblerEccentricity hiblerDeltaMin A)
      (strainRate2 u x)) (strainRate2 u x) ∧
    ((1 / 2 : ℝ) * (isotropicModel2
        (hiblerPsi1 hiblerPStar hiblerH hiblerC hiblerEccentricity hiblerDeltaMin A)
        (hiblerPsi2 hiblerPStar hiblerH hiblerC hiblerEccentricity hiblerDeltaMin A) D).trace) ^ 2 +
      (2 * hiblerEccentricity * tensorHalfNorm2 (deviatoric2 (isotropicModel2
        (hiblerPsi1 hiblerPStar hiblerH hiblerC hiblerEccentricity hiblerDeltaMin A)
        (hiblerPsi2 hiblerPStar hiblerH hiblerC hiblerEccentricity hiblerDeltaMin A) D))) ^ 2 <
      hiblerIceStrength hiblerPStar hiblerH hiblerC A ^ 2 ∧
    StrictAntiOn (fun s : ℝ ↦ hiblerShearViscosity1D hiblerPStar hiblerH hiblerC
      hiblerEccentricity hiblerDeltaMin s A) (Set.Ici 0) ∧
    StrictMono (fun s : ℝ ↦ hiblerShearViscosity1D hiblerPStar hiblerH hiblerC
      hiblerEccentricity hiblerDeltaMin s A * s) ∧
    monotonicityPenalty (fun s A' ↦ hiblerShearViscosity1D hiblerPStar hiblerH hiblerC
      hiblerEccentricity hiblerDeltaMin s A') Set.univ = 0 ∧
    (∀ u_o u_a : ℝ, StrictConcaveOn ℝ Set.univ
      (seaIceDragPotential1D seaIceRhoO seaIceCO seaIceRhoA seaIceCA u_o u_a)) ∧
    (∀ y ∈ Set.Icc (0 : ℝ) seaIceDomainL,
      0 ≤ hatOceanVelocity U_o seaIceDomainL y ∧ hatOceanVelocity U_o seaIceDomainL y ≤ U_o) := by
  have hp : 0 < hiblerPStar := by norm_num [hiblerPStar]
  have hH : 0 < hiblerH := by norm_num [hiblerH]
  have hC : 0 < hiblerC := by norm_num [hiblerC]
  have he : 0 < hiblerEccentricity := by norm_num [hiblerEccentricity]
  have hΔ : 0 < hiblerDeltaMin := by norm_num [hiblerDeltaMin]
  have ho : 0 < seaIceRhoO * seaIceCO := by norm_num [seaIceRhoO, seaIceCO]
  have ha : 0 < seaIceRhoA * seaIceCA := by norm_num [seaIceRhoA, seaIceCA]
  have hL : 0 < seaIceDomainL := by norm_num [seaIceDomainL]
  exact ⟨hp, hH, hC, he, hΔ, ho, ha, hL, hiblerIceStrength_pos hp hH hiblerC A,
    isIsotropic2_hibler hiblerPStar hiblerH hiblerC hiblerEccentricity hiblerDeltaMin A,
    isSymmConstitutive2_hibler hiblerPStar hiblerH hiblerC hiblerEccentricity hiblerDeltaMin A D hD,
    dissipation_hibler_nonneg hp.le hH.le hiblerC hiblerEccentricity hiblerDeltaMin A u x,
    hibler_tensor_elliptical_yield_lt hp hH he.ne' hΔ hiblerC A D,
    strictAntiOn_hiblerShearViscosity1D hp hH he hΔ hiblerC A,
    strictMono_hiblerStress1D hp hH he hΔ hiblerC A,
    monotonicityPenalty_hiblerShearViscosity1D_eq_zero hp hH he hΔ hiblerC Set.univ,
    fun u_o u_a ↦ strictConcaveOn_seaIceDragPotential1D ho seaIceRhoA seaIceCA u_o u_a,
    fun y hy ↦ ⟨hatOceanVelocity_nonneg hU hL hy, hatOceanVelocity_le hU seaIceDomainL y⟩⟩

end HiblerViscousPlastic

end Papers.arxiv_2511_10452

end
