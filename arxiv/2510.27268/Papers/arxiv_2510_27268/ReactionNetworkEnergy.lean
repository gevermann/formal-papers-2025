module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Loutchko, Keisuke Sugie, Tetsuya J
   Kobayashi, "Information geometry of perturbed gradient flow systems on hypergraphs: A
   perspective towards nonequilibrium physics", arXiv:2510.27268 (v2),
   https://arxiv.org/abs/2510.27268. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27268.ReactionNetworkDefs

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.GroupWithZero

/-!
# Chemical Reaction Network Energetics, Detailed Balance, and Information Geometry

This module formalizes the energetic, information-geometric, and mass-action force-flux identities
for reversible chemical reaction networks (`ReversibleCRN`) from Section 2.3 (Example 2.1 and
Remark 2.2) and Section 4.1 (Remark 4.1) of `arXiv:2510.27268v2` under standard Lean axioms:

- **Detailed balance equivalence**: equivalence between the logarithmic hypergraph gradient
  condition `grad_H(log x*) = log(κ⁺ / κ⁻)` and the multiplicative mass-action detailed-balance law
  `κ⁺_r ∏_i (x*_i)^{t(r, i)} = κ⁻_r ∏_i (x*_i)^{h(r, i)}` (`detailed_balance_iff_mul`,
  `ReversibleCRN.detailed_balance_mul`, `ReversibleCRN.ofMulDetailedBalance`).
- **Generalized Kullback-Leibler free energy and information geometry**: exact representation via
  `InformationTheory.klFun` (`crnEnergy_eq_sum_klFun`), global nonnegativity and unique equilibrium
  minimum at `x*` (`crnEnergy_nonneg`, `crnEnergy_eq_zero_iff`), smoothness and strict convexity on
  `posOrthant V` (`contDiffOn_crnEnergy`, `strictConvexOn_crnEnergy`), Legendre dual coordinate
  gradient and global coordinate equivalence (`hasGradientAt_crnEnergy`, `gradient_crnEnergy`,
  `crnDualCoordEquiv`), diagonal Fisher-Riemannian Hessian metric `∑_i u_i v_i / x_i` and strict
  positive-definiteness (`hessianMetricForm_crnEnergy`, `hessianMetricForm_crnEnergy_pos`), and
  dual potential and dually flat Bregman divergence identities.
- **Frenetic activity and mass-action force-flux algebra**: positivity, geometric-mean rate
  factorization, and continuity of `freneticActivity` on `posOrthant V` (`freneticActivity_pos`,
  `freneticActivity_eq_sqrt_rates`, `continuousOn_freneticActivity`), logarithmic flux-ratio
  identity for the total perturbed force (`totalForce_eq_log_flux_ratio`), exact recovery of
  mass-action kinetics `2 ω_r(x) sinh(f_r / 2) = j_r(x)`
  (`two_mul_freneticActivity_mul_sinh_eq_massActionFlux`), and detailed-balanced / reservoir
  rescaling specializations.

## Main declarations

- `Papers.«arxiv-2510.27268».convex_posOrthant`,
  `Papers.«arxiv-2510.27268».detailed_balance_iff_mul`
- `Papers.«arxiv-2510.27268».ReversibleCRN.detailed_balance_mul`,
  `Papers.«arxiv-2510.27268».ReversibleCRN.ofMulDetailedBalance`
- `Papers.«arxiv-2510.27268».ReversibleCRN.crnEnergy_eq_sum_klFun`,
  `Papers.«arxiv-2510.27268».ReversibleCRN.crnEnergy_nonneg`,
  `Papers.«arxiv-2510.27268».ReversibleCRN.crnEnergy_eq_zero_iff`,
  `Papers.«arxiv-2510.27268».ReversibleCRN.contDiffOn_crnEnergy`,
  `Papers.«arxiv-2510.27268».ReversibleCRN.strictConvexOn_crnEnergy`
- `Papers.«arxiv-2510.27268».ReversibleCRN.hasGradientAt_crnEnergy`,
  `Papers.«arxiv-2510.27268».ReversibleCRN.gradient_crnEnergy`,
  `Papers.«arxiv-2510.27268».ReversibleCRN.crnDualCoordEquiv`,
  `Papers.«arxiv-2510.27268».ReversibleCRN.hessianMetricForm_crnEnergy`,
  `Papers.«arxiv-2510.27268».ReversibleCRN.hessianMetricForm_crnEnergy_pos`
- `Papers.«arxiv-2510.27268».ReversibleCRN.forwardFlux`,
  `Papers.«arxiv-2510.27268».ReversibleCRN.backwardFlux`,
  `Papers.«arxiv-2510.27268».ReversibleCRN.freneticActivity_pos`,
  `Papers.«arxiv-2510.27268».ReversibleCRN.freneticActivity_eq_sqrt_rates`,
  `Papers.«arxiv-2510.27268».ReversibleCRN.continuousOn_freneticActivity`,
  `Papers.«arxiv-2510.27268».ReversibleCRN.totalForce_eq_log_flux_ratio`,
  `Papers.«arxiv-2510.27268».ReversibleCRN.two_mul_freneticActivity_mul_sinh_eq_massActionFlux`

## Source correspondence

- `article_0.99.tex` (`arXiv:2510.27268v2`): Section 2.3 (Example 2.1, Footnote 2, Remark 2.2) and
  Section 4.1 (Remark 4.1).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_27268

open Filter InnerProductSpace Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ### 1. Positive Orthant Convexity and Detailed-Balance Equivalences -/

/-- Coordinate positivity `0 < x i` for any `x ∈ posOrthant V`. -/
theorem posOrthant_pos {V : Type*} {x : EuclideanSpace ℝ V} (hx : x ∈ posOrthant V) (i : V) :
    0 < x i :=
  (mem_posOrthant_iff x).mp hx i

/-- Convexity of the positive concentration orthant `posOrthant V = {x | ∀ i, 0 < x i}`. -/
theorem convex_posOrthant (V : Type*) : Convex ℝ (posOrthant V) := by
  intro x hx y hy a b ha hb hab
  rw [mem_posOrthant_iff]
  intro i
  have hpos : 0 < a ∨ 0 < b := by by_contra! h; linarith
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases hpos with ha' | hb'
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (posOrthant_pos hx i))
      (mul_nonneg hb (posOrthant_pos hy i).le)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ha (posOrthant_pos hx i).le)
      (mul_pos hb' (posOrthant_pos hy i))

/-- On the positive orthant, the hypergraph gradient of `logVec x` along edge `r` equals the
logarithm of the ratio of head and tail mass-action monomials. -/
theorem OrientedHypergraph.gradH_logVec_eq_log_div {V E : Type*} [Fintype V]
    (H : OrientedHypergraph V E) {x : EuclideanSpace ℝ V} (hx : x ∈ posOrthant V) (r : E) :
    H.gradH (logVec x) r =
      Real.log ((∏ i : V, x i ^ H.head r i) / (∏ i : V, x i ^ H.tail r i)) := by
  have hhead : 0 < ∏ i : V, x i ^ H.head r i :=
    Finset.prod_pos fun i _ ↦ zpow_pos (posOrthant_pos hx i) _
  have htail : 0 < ∏ i : V, x i ^ H.tail r i :=
    Finset.prod_pos fun i _ ↦ zpow_pos (posOrthant_pos hx i) _
  rw [Real.log_div hhead.ne' htail.ne',
    Real.log_prod fun i _ ↦ (zpow_pos (posOrthant_pos hx i) _).ne',
    Real.log_prod fun i _ ↦ (zpow_pos (posOrthant_pos hx i) _).ne']
  simp only [H.gradH_apply, logVec_apply, Real.log_zpow, sub_mul, Finset.sum_sub_distrib]

/-- Single-reaction equivalence between logarithmic detailed balance and multiplicative mass-action
detailed balance on `posOrthant V`. -/
theorem detailed_balance_at_iff_mul {V E : Type*} [Fintype V]
    (H : OrientedHypergraph V E) {xStar : EuclideanSpace ℝ V} (hxStar : xStar ∈ posOrthant V)
    {kappaPlus kappaMinus : E → ℝ} {r : E} (hkp : 0 < kappaPlus r) (hkm : 0 < kappaMinus r) :
    H.gradH (logVec xStar) r = Real.log (kappaPlus r / kappaMinus r) ↔
      kappaPlus r * ∏ i : V, xStar i ^ H.tail r i =
        kappaMinus r * ∏ i : V, xStar i ^ H.head r i := by
  rw [H.gradH_logVec_eq_log_div hxStar r]
  have hhead : 0 < ∏ i : V, xStar i ^ H.head r i :=
    Finset.prod_pos fun i _ ↦ zpow_pos (posOrthant_pos hxStar i) _
  have htail : 0 < ∏ i : V, xStar i ^ H.tail r i :=
    Finset.prod_pos fun i _ ↦ zpow_pos (posOrthant_pos hxStar i) _
  have hlhs : 0 < (∏ i : V, xStar i ^ H.head r i) / (∏ i : V, xStar i ^ H.tail r i) :=
    div_pos hhead htail
  have hrhs : 0 < kappaPlus r / kappaMinus r := div_pos hkp hkm
  have hlog_iff :
      Real.log ((∏ i : V, xStar i ^ H.head r i) / (∏ i : V, xStar i ^ H.tail r i)) =
        Real.log (kappaPlus r / kappaMinus r) ↔
      (∏ i : V, xStar i ^ H.head r i) / (∏ i : V, xStar i ^ H.tail r i) =
        kappaPlus r / kappaMinus r :=
    ⟨fun h ↦ by rw [← Real.exp_log hlhs, h, Real.exp_log hrhs], congrArg Real.log⟩
  rw [hlog_iff, div_eq_div_iff htail.ne' hkm.ne']
  constructor <;> intro h <;> linarith

/-- Equivalence between the vector logarithmic detailed-balance condition
`∀ r, grad_H(log x*)_r = log(κ⁺_r / κ⁻_r)` and the multiplicative mass-action detailed-balance
condition `∀ r, κ⁺_r ∏_i (x*_i)^{t(r, i)} = κ⁻_r ∏_i (x*_i)^{h(r, i)}`. -/
theorem detailed_balance_iff_mul {V E : Type*} [Fintype V]
    (H : OrientedHypergraph V E) {xStar : EuclideanSpace ℝ V} (hxStar : xStar ∈ posOrthant V)
    {kappaPlus kappaMinus : E → ℝ} (hkp : ∀ r : E, 0 < kappaPlus r)
    (hkm : ∀ r : E, 0 < kappaMinus r) :
    (∀ r : E, H.gradH (logVec xStar) r = Real.log (kappaPlus r / kappaMinus r)) ↔
      (∀ r : E, kappaPlus r * ∏ i : V, xStar i ^ H.tail r i =
        kappaMinus r * ∏ i : V, xStar i ^ H.head r i) :=
  forall_congr' fun r ↦ detailed_balance_at_iff_mul H hxStar (hkp r) (hkm r)

namespace ReversibleCRN

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Strict positivity `0 < x*_i` of every species concentration in `C.xStar`. -/
theorem xStar_pos (C : ReversibleCRN V E) (i : V) : 0 < C.xStar i :=
  posOrthant_pos C.xStar_mem i

/-- Multiplicative mass-action detailed-balance identity
`κ⁺_r ∏_i (x*_i)^{t(r, i)} = κ⁻_r ∏_i (x*_i)^{h(r, i)}` at the reference state `x*`. -/
theorem detailed_balance_mul (C : ReversibleCRN V E) (r : E) :
    C.kappaPlus r * ∏ i : V, C.xStar i ^ C.hypergraph.tail r i =
      C.kappaMinus r * ∏ i : V, C.xStar i ^ C.hypergraph.head r i :=
  (detailed_balance_iff_mul C.hypergraph C.xStar_mem C.kappaPlus_pos C.kappaMinus_pos).mp
    C.detailed_balance r

section OfMulDetailedBalance

variable (H : OrientedHypergraph V E) (kPlus kMinus : E → ℝ)
  (hkPlus : ∀ r : E, 0 < kPlus r) (hkMinus : ∀ r : E, 0 < kMinus r)
  (xStar : EuclideanSpace ℝ V) (hxStar : xStar ∈ posOrthant V)
  (kappaPlus kappaMinus : E → ℝ) (hkappaPlus : ∀ r : E, 0 < kappaPlus r)
  (hkappaMinus : ∀ r : E, 0 < kappaMinus r)
  (hmul : ∀ r : E, kappaPlus r * ∏ i : V, xStar i ^ H.tail r i =
    kappaMinus r * ∏ i : V, xStar i ^ H.head r i)

/-- Construct a `ReversibleCRN` directly from the multiplicative mass-action detailed-balance
condition `∀ r, κ⁺_r ∏_i (x*_i)^{t(r, i)} = κ⁻_r ∏_i (x*_i)^{h(r, i)}`. -/
def ofMulDetailedBalance : ReversibleCRN V E where
  hypergraph := H
  kPlus := kPlus
  kMinus := kMinus
  kPlus_pos := hkPlus
  kMinus_pos := hkMinus
  xStar := xStar
  xStar_mem := hxStar
  kappaPlus := kappaPlus
  kappaMinus := kappaMinus
  kappaPlus_pos := hkappaPlus
  kappaMinus_pos := hkappaMinus
  detailed_balance := (detailed_balance_iff_mul H hxStar hkappaPlus hkappaMinus).mpr hmul

@[simp, grind =]
theorem ofMulDetailedBalance_hypergraph :
    (ofMulDetailedBalance H kPlus kMinus hkPlus hkMinus xStar hxStar kappaPlus kappaMinus
      hkappaPlus hkappaMinus hmul).hypergraph = H := by rw [ofMulDetailedBalance]

@[simp, grind =]
theorem ofMulDetailedBalance_kPlus :
    (ofMulDetailedBalance H kPlus kMinus hkPlus hkMinus xStar hxStar kappaPlus kappaMinus
      hkappaPlus hkappaMinus hmul).kPlus = kPlus := by rw [ofMulDetailedBalance]

@[simp, grind =]
theorem ofMulDetailedBalance_kMinus :
    (ofMulDetailedBalance H kPlus kMinus hkPlus hkMinus xStar hxStar kappaPlus kappaMinus
      hkappaPlus hkappaMinus hmul).kMinus = kMinus := by rw [ofMulDetailedBalance]

@[simp, grind =]
theorem ofMulDetailedBalance_xStar :
    (ofMulDetailedBalance H kPlus kMinus hkPlus hkMinus xStar hxStar kappaPlus kappaMinus
      hkappaPlus hkappaMinus hmul).xStar = xStar := by rw [ofMulDetailedBalance]

@[simp, grind =]
theorem ofMulDetailedBalance_kappaPlus :
    (ofMulDetailedBalance H kPlus kMinus hkPlus hkMinus xStar hxStar kappaPlus kappaMinus
      hkappaPlus hkappaMinus hmul).kappaPlus = kappaPlus := by rw [ofMulDetailedBalance]

@[simp, grind =]
theorem ofMulDetailedBalance_kappaMinus :
    (ofMulDetailedBalance H kPlus kMinus hkPlus hkMinus xStar hxStar kappaPlus kappaMinus
      hkappaPlus hkappaMinus hmul).kappaMinus = kappaMinus := by rw [ofMulDetailedBalance]

end OfMulDetailedBalance

/-! ### 2. Generalized Kullback-Leibler Energy and Information Geometry on `posOrthant` -/

/-- Exact representation of the chemical free energy `crnEnergy` in terms of
`InformationTheory.klFun`: `E(x) = ∑_i x*_i klFun(x_i / x*_i)`. -/
theorem crnEnergy_eq_sum_klFun (C : ReversibleCRN V E) (x : EuclideanSpace ℝ V) :
    C.crnEnergy x = ∑ i : V, C.xStar i * InformationTheory.klFun (x i / C.xStar i) := by
  rw [crnEnergy_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hs : C.xStar i ≠ 0 := (C.xStar_pos i).ne'
  rw [InformationTheory.klFun_apply]
  field_simp [hs]
  ring

/-- Nonnegativity of `crnEnergy` on the nonnegative orthant `{x | ∀ i, 0 ≤ x i}`. -/
theorem crnEnergy_nonneg_of_nonneg (C : ReversibleCRN V E) {x : EuclideanSpace ℝ V}
    (hx : ∀ i : V, 0 ≤ x i) : 0 ≤ C.crnEnergy x := by
  rw [C.crnEnergy_eq_sum_klFun]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (C.xStar_pos i).le
    (InformationTheory.klFun_nonneg (div_nonneg (hx i) (C.xStar_pos i).le))

/-- Nonnegativity `0 ≤ E(x)` of `crnEnergy` on `posOrthant V`. -/
theorem crnEnergy_nonneg (C : ReversibleCRN V E) {x : EuclideanSpace ℝ V}
    (hx : x ∈ posOrthant V) : 0 ≤ C.crnEnergy x :=
  C.crnEnergy_nonneg_of_nonneg fun i ↦ (posOrthant_pos hx i).le

/-- The free energy vanishes at the reference equilibrium `x*`. -/
theorem crnEnergy_xStar (C : ReversibleCRN V E) : C.crnEnergy C.xStar = 0 := by
  rw [C.crnEnergy_eq_sum_klFun]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [div_self (C.xStar_pos i).ne', InformationTheory.klFun_one, mul_zero]

/-- On the nonnegative orthant, `E(x) = 0` holds if and only if `x = x*`. -/
theorem crnEnergy_eq_zero_iff_of_nonneg (C : ReversibleCRN V E) {x : EuclideanSpace ℝ V}
    (hx : ∀ i : V, 0 ≤ x i) : C.crnEnergy x = 0 ↔ x = C.xStar := by
  rw [C.crnEnergy_eq_sum_klFun, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (C.xStar_pos i).le
      (InformationTheory.klFun_nonneg (div_nonneg (hx i) (C.xStar_pos i).le))]
  refine ⟨fun h ↦ ?_, fun h i _ ↦ ?_⟩
  · ext i
    have hkl : InformationTheory.klFun (x i / C.xStar i) = 0 :=
      (mul_eq_zero.mp (h i (Finset.mem_univ i))).resolve_left (C.xStar_pos i).ne'
    exact (div_eq_one_iff_eq (C.xStar_pos i).ne').mp
      ((InformationTheory.klFun_eq_zero_iff (div_nonneg (hx i) (C.xStar_pos i).le)).mp hkl)
  · rw [h, div_self (C.xStar_pos i).ne', InformationTheory.klFun_one, mul_zero]

/-- On `posOrthant V`, `E(x) = 0` holds if and only if `x = x*`. -/
theorem crnEnergy_eq_zero_iff (C : ReversibleCRN V E) {x : EuclideanSpace ℝ V}
    (hx : x ∈ posOrthant V) : C.crnEnergy x = 0 ↔ x = C.xStar :=
  C.crnEnergy_eq_zero_iff_of_nonneg fun i ↦ (posOrthant_pos hx i).le

/-- Strict positivity `0 < E(x)` on `posOrthant V` away from `x*`. -/
theorem crnEnergy_pos_of_ne (C : ReversibleCRN V E) {x : EuclideanSpace ℝ V}
    (hx : x ∈ posOrthant V) (hne : x ≠ C.xStar) : 0 < C.crnEnergy x :=
  lt_of_le_of_ne (C.crnEnergy_nonneg hx) fun h ↦ hne ((C.crnEnergy_eq_zero_iff hx).mp h.symm)

/-- The reference concentration `x*` uniquely minimizes `crnEnergy` on `posOrthant V`. -/
theorem isMinOn_crnEnergy_xStar (C : ReversibleCRN V E) :
    IsMinOn C.crnEnergy (posOrthant V) C.xStar := fun x hx ↦ by
  rw [C.crnEnergy_xStar]; exact C.crnEnergy_nonneg hx

/-- Real-analytic / $C^\infty$ smoothness (`ContDiffAt ℝ n` for all `n : ℕ∞ω`, including `⊤`) of
`crnEnergy` at every point of `posOrthant V`. -/
theorem contDiffAt_crnEnergy {n : ℕ∞ω} (C : ReversibleCRN V E) {x : EuclideanSpace ℝ V}
    (hx : x ∈ posOrthant V) : ContDiffAt ℝ n C.crnEnergy x := by
  rw [funext C.crnEnergy_apply]
  refine ContDiffAt.sum fun i _ ↦ ?_
  have hproj : ContDiffAt ℝ n (fun z : EuclideanSpace ℝ V ↦ z i) x :=
    (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ V)).contDiff.contDiffAt
  have hdiv : ContDiffAt ℝ n (fun z : EuclideanSpace ℝ V ↦ z i / C.xStar i) x := by
    simpa only [div_eq_mul_inv] using hproj.mul contDiffAt_const
  exact ((hproj.mul (hdiv.log (div_ne_zero (posOrthant_pos hx i).ne'
    (C.xStar_pos i).ne'))).sub hproj).add contDiffAt_const

/-- Smoothness (`ContDiffOn ℝ n` for all `n : ℕ∞ω`, including `⊤`) of `crnEnergy` on
`posOrthant V`. -/
theorem contDiffOn_crnEnergy {n : ℕ∞ω} (C : ReversibleCRN V E) :
    ContDiffOn ℝ n C.crnEnergy (posOrthant V) := fun _x hx ↦
  (C.contDiffAt_crnEnergy hx).contDiffWithinAt

/-- Differentiability of `crnEnergy` at every point of `posOrthant V`. -/
theorem differentiableAt_crnEnergy (C : ReversibleCRN V E) {x : EuclideanSpace ℝ V}
    (hx : x ∈ posOrthant V) : DifferentiableAt ℝ C.crnEnergy x :=
  (C.contDiffAt_crnEnergy (n := 1) hx).differentiableAt one_ne_zero

/-- Strict convexity of `crnEnergy` on `posOrthant V`. -/
theorem strictConvexOn_crnEnergy (C : ReversibleCRN V E) :
    StrictConvexOn ℝ (posOrthant V) C.crnEnergy := by
  refine ⟨convex_posOrthant V, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  rw [C.crnEnergy_eq_sum_klFun, C.crnEnergy_eq_sum_klFun, C.crnEnergy_eq_sum_klFun,
    smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : V, x i₀ ≠ y i₀ := by
    by_contra! hall; exact hxy (PiLp.ext hall)
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · have hcomb : (a • x + b • y) i / C.xStar i =
        a * (x i / C.xStar i) + b * (y i / C.xStar i) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_div, mul_div_assoc]
    rw [hcomb]
    have hle := InformationTheory.convexOn_klFun.2
      (div_nonneg (posOrthant_pos hx i).le (C.xStar_pos i).le)
      (div_nonneg (posOrthant_pos hy i).le (C.xStar_pos i).le) ha.le hb.le hab
    simp only [smul_eq_mul] at hle
    linarith [mul_le_mul_of_nonneg_left hle (C.xStar_pos i).le]
  · have hcomb : (a • x + b • y) i₀ / C.xStar i₀ =
        a * (x i₀ / C.xStar i₀) + b * (y i₀ / C.xStar i₀) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_div, mul_div_assoc]
    rw [hcomb]
    have hdiv_ne : x i₀ / C.xStar i₀ ≠ y i₀ / C.xStar i₀ := fun hEq ↦
      hi₀ ((div_left_inj₀ (C.xStar_pos i₀).ne').mp hEq)
    have hlt := InformationTheory.strictConvexOn_klFun.2
      (div_nonneg (posOrthant_pos hx i₀).le (C.xStar_pos i₀).le)
      (div_nonneg (posOrthant_pos hy i₀).le (C.xStar_pos i₀).le) hdiv_ne ha hb hab
    simp only [smul_eq_mul] at hlt
    linarith [mul_lt_mul_of_pos_left hlt (C.xStar_pos i₀)]

/-- Gradient derivative `HasGradientAt` of `crnEnergy` at `x ∈ posOrthant V`, with dual coordinate
vector `i ↦ log(x_i / x*_i)`. -/
theorem hasGradientAt_crnEnergy (C : ReversibleCRN V E) {x : EuclideanSpace ℝ V}
    (hx : x ∈ posOrthant V) :
    HasGradientAt C.crnEnergy (WithLp.toLp 2 fun i ↦ Real.log (x i / C.xStar i)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsum : HasFDerivAt C.crnEnergy
      (∑ i : V, Real.log (x i / C.xStar i) •
        (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ V))) x := by
    rw [funext C.crnEnergy_eq_sum_klFun]
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ V ↦ z i)
        (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ V)) x :=
      (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ V)).hasFDerivAt
    have hdiv : HasFDerivAt (fun z : EuclideanSpace ℝ V ↦ z i / C.xStar i)
        ((C.xStar i)⁻¹ • (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ V))) x := by
      simpa only [div_eq_inv_mul] using hproj.const_mul (C.xStar i)⁻¹
    have hkl := InformationTheory.hasDerivAt_klFun
      (div_ne_zero (posOrthant_pos hx i).ne' (C.xStar_pos i).ne')
    have hcomp : HasFDerivAt
        (fun z : EuclideanSpace ℝ V ↦ C.xStar i * InformationTheory.klFun (z i / C.xStar i))
        (C.xStar i • (Real.log (x i / C.xStar i) •
          ((C.xStar i)⁻¹ • (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ V))))) x :=
      (hkl.comp_hasFDerivAt x hdiv).const_mul (C.xStar i)
    have hclm : C.xStar i • (Real.log (x i / C.xStar i) •
        ((C.xStar i)⁻¹ • (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ V)))) =
        Real.log (x i / C.xStar i) •
          (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ V)) := by
      ext u
      simp only [smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
      field_simp [(C.xStar_pos i).ne']
    rwa [hclm] at hcomp
  have hdual : (∑ i : V, Real.log (x i / C.xStar i) •
      (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ V))) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ V)
        (WithLp.toLp 2 fun i ↦ Real.log (x i / C.xStar i)) := by
    ext u
    simp [PiLp.inner_apply, mul_comm]
  rwa [hdual] at hsum

/-- Chemical potential gradient formula `∇E(x)_i = log(x_i / x*_i)` on `posOrthant V`. -/
theorem gradient_crnEnergy (C : ReversibleCRN V E) {x : EuclideanSpace ℝ V}
    (hx : x ∈ posOrthant V) :
    gradient C.crnEnergy x = WithLp.toLp 2 fun i ↦ Real.log (x i / C.xStar i) :=
  (C.hasGradientAt_crnEnergy hx).gradient

@[simp, grind =]
theorem gradient_crnEnergy_apply (C : ReversibleCRN V E) {x : EuclideanSpace ℝ V}
    (hx : x ∈ posOrthant V) (i : V) :
    gradient C.crnEnergy x i = Real.log (x i / C.xStar i) := by
  rw [C.gradient_crnEnergy hx]

/-- Vanishing of `∇E` at the reference equilibrium `x*`. -/
@[simp, grind =]
theorem gradient_crnEnergy_xStar (C : ReversibleCRN V E) :
    gradient C.crnEnergy C.xStar = 0 := by
  ext i
  rw [C.gradient_crnEnergy_apply C.xStar_mem i, div_self (C.xStar_pos i).ne',
    Real.log_one, PiLp.zero_apply]

/-- Global Legendre dual coordinate equivalence `posOrthant V ≃ EuclideanSpace ℝ V` given by
`x ↦ ∇E(x)` (`i ↦ log(x_i / x*_i)`) with explicit inverse `y ↦ (x*_i exp(y_i))_i`. -/
def crnDualCoordEquiv (C : ReversibleCRN V E) : posOrthant V ≃ EuclideanSpace ℝ V where
  toFun x := gradient C.crnEnergy x.1
  invFun y := ⟨WithLp.toLp 2 fun i ↦ C.xStar i * Real.exp (y i),
    (mem_posOrthant_iff _).mpr fun i ↦ mul_pos (C.xStar_pos i) (Real.exp_pos (y i))⟩
  left_inv x := by
    ext i
    change C.xStar i * Real.exp (gradient C.crnEnergy x.1 i) = x.1 i
    rw [C.gradient_crnEnergy_apply x.2 i,
      Real.exp_log (div_pos (posOrthant_pos x.2 i) (C.xStar_pos i)),
      mul_div_cancel₀ _ (C.xStar_pos i).ne']
  right_inv y := by
    have hmem : (WithLp.toLp 2 fun i ↦ C.xStar i * Real.exp (y i)) ∈ posOrthant V :=
      (mem_posOrthant_iff _).mpr fun i ↦ mul_pos (C.xStar_pos i) (Real.exp_pos (y i))
    ext i
    change gradient C.crnEnergy (WithLp.toLp 2 fun j ↦ C.xStar j * Real.exp (y j)) i = y i
    rw [C.gradient_crnEnergy_apply hmem i]
    change Real.log ((C.xStar i * Real.exp (y i)) / C.xStar i) = y i
    rw [mul_div_cancel_left₀ _ (C.xStar_pos i).ne', Real.log_exp]

theorem crnDualCoordEquiv_apply_eq_gradient (C : ReversibleCRN V E) (x : posOrthant V) :
    C.crnDualCoordEquiv x = gradient C.crnEnergy x.1 := by
  rw [crnDualCoordEquiv]; rfl

@[simp, grind =]
theorem crnDualCoordEquiv_apply (C : ReversibleCRN V E) (x : posOrthant V) (i : V) :
    C.crnDualCoordEquiv x i = Real.log (x.1 i / C.xStar i) := by
  rw [C.crnDualCoordEquiv_apply_eq_gradient, C.gradient_crnEnergy_apply x.2 i]

@[simp, grind =]
theorem crnDualCoordEquiv_symm_coe_apply (C : ReversibleCRN V E) (y : EuclideanSpace ℝ V) (i : V) :
    (C.crnDualCoordEquiv.symm y : EuclideanSpace ℝ V) i = C.xStar i * Real.exp (y i) := by
  rw [crnDualCoordEquiv]; rfl

/-- Explicit diagonal Fisher-Riemannian Hessian metric `g_x(u, v) = ∑_i u_i v_i / x_i` of
`crnEnergy` at `x ∈ posOrthant V`. -/
theorem hessianMetricForm_crnEnergy (C : ReversibleCRN V E) {x : EuclideanSpace ℝ V}
    (hx : x ∈ posOrthant V) (u v : EuclideanSpace ℝ V) :
    TauCeti.Manifold.hessianMetricForm C.crnEnergy x u v = ∑ i : V, u i * v i / x i := by
  let L : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V :=
    ((EuclideanSpace.equiv V ℝ).symm : (V → ℝ) →L[ℝ] EuclideanSpace ℝ V).comp
      (ContinuousLinearMap.pi fun i : V ↦
        (x i)⁻¹ • (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ V)))
  have hpi : HasFDerivAt (fun z : EuclideanSpace ℝ V ↦ fun i : V ↦ Real.log (z i / C.xStar i))
      (ContinuousLinearMap.pi fun i : V ↦
        (x i)⁻¹ • (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ V))) x := by
    rw [hasFDerivAt_pi]
    intro i
    have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ V ↦ z i)
        (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ V)) x :=
      (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ V)).hasFDerivAt
    have hdiv : HasFDerivAt (fun z : EuclideanSpace ℝ V ↦ z i / C.xStar i)
        ((C.xStar i)⁻¹ • (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ V))) x := by
      simpa only [div_eq_inv_mul] using hproj.const_mul (C.xStar i)⁻¹
    have hlog := hdiv.log (div_ne_zero (posOrthant_pos hx i).ne' (C.xStar_pos i).ne')
    have hclm : (x i / C.xStar i)⁻¹ •
        ((C.xStar i)⁻¹ • (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ V))) =
        (x i)⁻¹ • (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ V)) := by
      ext w
      simp only [smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
      field_simp [(posOrthant_pos hx i).ne', (C.xStar_pos i).ne']
    rwa [hclm] at hlog
  have hL : HasFDerivAt (TauCeti.Manifold.hessianDualCoord C.crnEnergy) L x := by
    refine (((EuclideanSpace.equiv V ℝ).symm : (V → ℝ) →L[ℝ] EuclideanSpace ℝ V).hasFDerivAt.comp
      x hpi).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_posOrthant V).mem_nhds hx] with z hz
    rw [TauCeti.Manifold.hessianDualCoord_def, C.gradient_crnEnergy hz]; rfl
  have hLu : ∀ i : V, L u i = (x i)⁻¹ * u i := fun i ↦ by simp [L]
  rw [TauCeti.Manifold.hessianMetricForm_eq_inner_of_hasFDerivAt hL]
  simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, hLu]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Strict positive-definiteness `0 < D²E(x)(u, u)` of the Hessian metric of `crnEnergy` on
`posOrthant V` for every nonzero tangent vector `u ≠ 0`. -/
theorem hessianMetricForm_crnEnergy_pos (C : ReversibleCRN V E) {x : EuclideanSpace ℝ V}
    (hx : x ∈ posOrthant V) {u : EuclideanSpace ℝ V} (hu : u ≠ 0) :
    0 < TauCeti.Manifold.hessianMetricForm C.crnEnergy x u u := by
  rw [C.hessianMetricForm_crnEnergy hx]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : V, u i₀ ≠ 0 := by
    by_contra! hall; exact hu (PiLp.ext hall)
  exact Finset.sum_pos' (fun i _ ↦ div_nonneg (mul_self_nonneg (u i)) (posOrthant_pos hx i).le)
    ⟨i₀, Finset.mem_univ i₀, div_pos (mul_self_pos.mpr hi₀) (posOrthant_pos hx i₀)⟩

/-- Legendre dual potential `E*(∇E(x)) = ⟪x, ∇E(x)⟫ - E(x) = ∑_i (x_i - x*_i)` on
`posOrthant V`. -/
theorem hessianDualPotential_crnEnergy (C : ReversibleCRN V E) {x : EuclideanSpace ℝ V}
    (hx : x ∈ posOrthant V) :
    TauCeti.Manifold.hessianDualPotential C.crnEnergy x = ∑ i : V, (x i - C.xStar i) := by
  rw [TauCeti.Manifold.hessianDualPotential_def, C.gradient_crnEnergy hx, C.crnEnergy_apply]
  simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change Real.log (x i / C.xStar i) * x i - (x i * Real.log (x i / C.xStar i) - x i + C.xStar i) =
    x i - C.xStar i
  ring

/-- The dually flat Bregman divergence induced by `crnEnergy` on `posOrthant V` coincides with the
generalized Kullback-Leibler divergence `∑_i (x_i log(x_i / x'_i) - x_i + x'_i)`. -/
theorem duallyFlatDivergence_crnEnergy (C : ReversibleCRN V E) {x' x : EuclideanSpace ℝ V}
    (hx' : x' ∈ posOrthant V) (hx : x ∈ posOrthant V) :
    TauCeti.Manifold.duallyFlatDivergence C.crnEnergy x' x =
      ∑ i : V, (x i * Real.log (x i / x' i) - x i + x' i) := by
  rw [TauCeti.Manifold.duallyFlatDivergence_def, C.hessianDualPotential_crnEnergy hx',
    TauCeti.Manifold.hessianDualCoord_def, C.gradient_crnEnergy hx', C.crnEnergy_apply]
  simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hxi := (posOrthant_pos hx i).ne'
  have hxi' := (posOrthant_pos hx' i).ne'
  have hsi := (C.xStar_pos i).ne'
  change (x i * Real.log (x i / C.xStar i) - x i + C.xStar i) + (x' i - C.xStar i) -
    Real.log (x' i / C.xStar i) * x i = x i * Real.log (x i / x' i) - x i + x' i
  rw [Real.log_div hxi hsi, Real.log_div hxi' hsi, Real.log_div hxi hxi']
  ring

/-! ### 3. Frenetic Activity and Mass-Action Force-Flux Algebra -/

/-- Forward mass-action reaction rate `j⁺_r(x) = k⁺_r ∏_i x_i^{t(r, i)}`. -/
def forwardFlux (C : ReversibleCRN V E) (x : EuclideanSpace ℝ V) (r : E) : ℝ :=
  C.kPlus r * ∏ i : V, x i ^ C.hypergraph.tail r i

theorem forwardFlux_def (C : ReversibleCRN V E) (x : EuclideanSpace ℝ V) (r : E) :
    C.forwardFlux x r = C.kPlus r * ∏ i : V, x i ^ C.hypergraph.tail r i := by rw [forwardFlux]

@[simp, grind =]
theorem forwardFlux_apply (C : ReversibleCRN V E) (x : EuclideanSpace ℝ V) (r : E) :
    C.forwardFlux x r = C.kPlus r * ∏ i : V, x i ^ C.hypergraph.tail r i := by rw [forwardFlux]

/-- Backward mass-action reaction rate `j⁻_r(x) = k⁻_r ∏_i x_i^{h(r, i)}`. -/
def backwardFlux (C : ReversibleCRN V E) (x : EuclideanSpace ℝ V) (r : E) : ℝ :=
  C.kMinus r * ∏ i : V, x i ^ C.hypergraph.head r i

theorem backwardFlux_def (C : ReversibleCRN V E) (x : EuclideanSpace ℝ V) (r : E) :
    C.backwardFlux x r = C.kMinus r * ∏ i : V, x i ^ C.hypergraph.head r i := by rw [backwardFlux]

@[simp, grind =]
theorem backwardFlux_apply (C : ReversibleCRN V E) (x : EuclideanSpace ℝ V) (r : E) :
    C.backwardFlux x r = C.kMinus r * ∏ i : V, x i ^ C.hypergraph.head r i := by rw [backwardFlux]

/-- Strict positivity `0 < j⁺_r(x)` on `posOrthant V`. -/
theorem forwardFlux_pos (C : ReversibleCRN V E) {x : EuclideanSpace ℝ V}
    (hx : x ∈ posOrthant V) (r : E) : 0 < C.forwardFlux x r :=
  mul_pos (C.kPlus_pos r) (Finset.prod_pos fun i _ ↦ zpow_pos (posOrthant_pos hx i) _)

/-- Strict positivity `0 < j⁻_r(x)` on `posOrthant V`. -/
theorem backwardFlux_pos (C : ReversibleCRN V E) {x : EuclideanSpace ℝ V}
    (hx : x ∈ posOrthant V) (r : E) : 0 < C.backwardFlux x r :=
  mul_pos (C.kMinus_pos r) (Finset.prod_pos fun i _ ↦ zpow_pos (posOrthant_pos hx i) _)

/-- Decomposition `j_r(x) = j⁺_r(x) - j⁻_r(x)` of the net mass-action flux. -/
theorem massActionFlux_eq_sub (C : ReversibleCRN V E) (x : EuclideanSpace ℝ V) (r : E) :
    C.massActionFlux x r = C.forwardFlux x r - C.backwardFlux x r := by
  rw [massActionFlux_apply, forwardFlux_apply, backwardFlux_apply]

/-- Geometric-mean rate identity `ω_r(x) = √(j⁺_r(x) j⁻_r(x))` on `posOrthant V`. -/
theorem freneticActivity_eq_sqrt_rates (C : ReversibleCRN V E) {x : EuclideanSpace ℝ V}
    (hx : x ∈ posOrthant V) (r : E) :
    C.freneticActivity x r = Real.sqrt (C.forwardFlux x r * C.backwardFlux x r) := by
  rw [freneticActivity_apply, forwardFlux_apply, backwardFlux_apply]
  congr 1
  have hprod :
      (∏ i : V, x i ^ C.hypergraph.tail r i) * (∏ i : V, x i ^ C.hypergraph.head r i) =
        ∏ i : V, x i ^ (C.hypergraph.tail r i + C.hypergraph.head r i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ (zpow_add₀ (posOrthant_pos hx i).ne' _ _).symm
  calc C.kPlus r * C.kMinus r *
        ∏ i : V, x i ^ (C.hypergraph.tail r i + C.hypergraph.head r i)
      = C.kPlus r * C.kMinus r *
          ((∏ i : V, x i ^ C.hypergraph.tail r i) * (∏ i : V, x i ^ C.hypergraph.head r i)) := by
        rw [hprod]
    _ = (C.kPlus r * ∏ i : V, x i ^ C.hypergraph.tail r i) *
          (C.kMinus r * ∏ i : V, x i ^ C.hypergraph.head r i) := by ring

/-- Strict positivity `0 < ω_r(x)` of the frenetic activity on `posOrthant V`. -/
theorem freneticActivity_pos (C : ReversibleCRN V E) {x : EuclideanSpace ℝ V}
    (hx : x ∈ posOrthant V) (r : E) : 0 < C.freneticActivity x r := by
  rw [C.freneticActivity_eq_sqrt_rates hx r]
  exact Real.sqrt_pos.mpr (mul_pos (C.forwardFlux_pos hx r) (C.backwardFlux_pos hx r))

private theorem continuousAt_zpow_prod (m : V → ℤ) {x : EuclideanSpace ℝ V}
    (hx : x ∈ posOrthant V) :
    ContinuousAt (fun z : EuclideanSpace ℝ V ↦ ∏ i : V, z i ^ m i) x := by
  classical
  have hstep : ∀ s : Finset V,
      ContinuousAt (fun z : EuclideanSpace ℝ V ↦ ∏ i ∈ s, z i ^ m i) x := by
    intro s
    induction s using Finset.induction with
    | empty => simpa only [Finset.prod_empty] using continuousAt_const
    | insert a s ha ih =>
      simpa only [Finset.prod_insert ha] using
        ((PiLp.continuous_apply 2 _ a).continuousAt.zpow₀ (m a)
          (Or.inl (posOrthant_pos hx a).ne')).fun_mul ih
  exact hstep Finset.univ

/-- Continuity of `forwardFlux` on `posOrthant V`. -/
theorem continuousOn_forwardFlux (C : ReversibleCRN V E) (r : E) :
    ContinuousOn (fun x ↦ C.forwardFlux x r) (posOrthant V) := by
  rw [show (fun x ↦ C.forwardFlux x r) =
      fun x ↦ C.kPlus r * ∏ i : V, x i ^ C.hypergraph.tail r i from
    funext fun x ↦ C.forwardFlux_apply x r]
  exact fun x hx ↦
    (continuousAt_const.mul (continuousAt_zpow_prod (C.hypergraph.tail r) hx)).continuousWithinAt

/-- Continuity of `backwardFlux` on `posOrthant V`. -/
theorem continuousOn_backwardFlux (C : ReversibleCRN V E) (r : E) :
    ContinuousOn (fun x ↦ C.backwardFlux x r) (posOrthant V) := by
  rw [show (fun x ↦ C.backwardFlux x r) =
      fun x ↦ C.kMinus r * ∏ i : V, x i ^ C.hypergraph.head r i from
    funext fun x ↦ C.backwardFlux_apply x r]
  exact fun x hx ↦
    (continuousAt_const.mul (continuousAt_zpow_prod (C.hypergraph.head r) hx)).continuousWithinAt

/-- Continuity of `freneticActivity` on `posOrthant V`. -/
theorem continuousOn_freneticActivity (C : ReversibleCRN V E) (r : E) :
    ContinuousOn (fun x ↦ C.freneticActivity x r) (posOrthant V) := by
  rw [show (fun x ↦ C.freneticActivity x r) = fun x ↦ Real.sqrt (C.kPlus r * C.kMinus r *
      ∏ i : V, x i ^ (C.hypergraph.tail r i + C.hypergraph.head r i)) from
    funext fun x ↦ C.freneticActivity_apply x r]
  exact fun x hx ↦ (Real.continuous_sqrt.continuousAt.comp <|
    (continuousAt_const.mul continuousAt_const).mul <|
      continuousAt_zpow_prod (fun i ↦ C.hypergraph.tail r i + C.hypergraph.head r i) hx
    ).continuousWithinAt

/-- Continuity of the vector-valued `massActionFlux` on `posOrthant V`. -/
theorem continuousOn_massActionFlux (C : ReversibleCRN V E) :
    ContinuousOn C.massActionFlux (posOrthant V) := by
  have hpi : ContinuousOn
      (fun x : EuclideanSpace ℝ V ↦ fun r : E ↦ C.forwardFlux x r - C.backwardFlux x r)
      (posOrthant V) :=
    continuousOn_pi.mpr fun r ↦ (C.continuousOn_forwardFlux r).sub (C.continuousOn_backwardFlux r)
  refine ((EuclideanSpace.equiv E ℝ).symm.continuous.comp_continuousOn hpi).congr fun x _ ↦ ?_
  ext r; exact C.massActionFlux_eq_sub x r

/-- Coordinatewise identity `-∇E(x) = log x* - log x` on `posOrthant V`. -/
theorem neg_gradient_crnEnergy_eq_sub_logVec (C : ReversibleCRN V E) {x : EuclideanSpace ℝ V}
    (hx : x ∈ posOrthant V) :
    -gradient C.crnEnergy x = logVec C.xStar - logVec x := by
  ext i
  rw [PiLp.neg_apply, C.gradient_crnEnergy_apply hx i, PiLp.sub_apply, logVec_apply, logVec_apply,
    Real.log_div (posOrthant_pos hx i).ne' (C.xStar_pos i).ne']
  ring

/-- Unperturbed hypergraph driving force identity
`grad_H(-∇E(x))_r = log(κ⁺_r / κ⁻_r) - grad_H(log x)_r` on `posOrthant V`. -/
theorem drivingForce_crnEnergy_apply (C : ReversibleCRN V E) {x : EuclideanSpace ℝ V}
    (hx : x ∈ posOrthant V) (r : E) :
    C.hypergraph.gradH (-gradient C.crnEnergy x) r =
      Real.log (C.kappaPlus r / C.kappaMinus r) - C.hypergraph.gradH (logVec x) r := by
  rw [C.neg_gradient_crnEnergy_eq_sub_logVec hx, map_sub, PiLp.sub_apply, C.detailed_balance r]

/-- Total perturbed thermodynamic force identity
`grad_H(-∇E(x))_r + f^{ext}_r = log(j⁺_r(x) / j⁻_r(x))` on `posOrthant V`. -/
theorem totalForce_eq_log_flux_ratio (C : ReversibleCRN V E) {x : EuclideanSpace ℝ V}
    (hx : x ∈ posOrthant V) (r : E) :
    C.hypergraph.gradH (-gradient C.crnEnergy x) r + C.crnExtForce x r =
      Real.log (C.forwardFlux x r / C.backwardFlux x r) := by
  have hhead : 0 < ∏ i : V, x i ^ C.hypergraph.head r i :=
    Finset.prod_pos fun i _ ↦ zpow_pos (posOrthant_pos hx i) _
  have htail : 0 < ∏ i : V, x i ^ C.hypergraph.tail r i :=
    Finset.prod_pos fun i _ ↦ zpow_pos (posOrthant_pos hx i) _
  have hkp := C.kPlus_pos r
  have hkm := C.kMinus_pos r
  rw [C.drivingForce_crnEnergy_apply hx r, C.crnExtForce_apply,
    C.hypergraph.gradH_logVec_eq_log_div hx r, forwardFlux_apply, backwardFlux_apply,
    Real.log_div hkp.ne' hkm.ne', Real.log_div hhead.ne' htail.ne',
    Real.log_div (mul_pos hkp htail).ne' (mul_pos hkm hhead).ne',
    Real.log_mul hkp.ne' htail.ne', Real.log_mul hkm.ne' hhead.ne']
  ring

private theorem two_mul_sqrt_mul_sinh_half_log_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 * Real.sqrt (a * b) * Real.sinh (Real.log (a / b) / 2) = a - b := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hsq : a / b = (Real.sqrt a / Real.sqrt b) ^ 2 := by
    rw [div_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  have hhalf : Real.log (a / b) / 2 = Real.log (Real.sqrt a / Real.sqrt b) := by
    rw [hsq, Real.log_pow]; ring
  rw [hhalf, Real.sinh_eq, Real.exp_neg, Real.exp_log (div_pos hsa hsb), inv_div,
    Real.sqrt_mul ha.le]
  have hlin :
      2 * (Real.sqrt a * Real.sqrt b) *
          ((Real.sqrt a / Real.sqrt b - Real.sqrt b / Real.sqrt a) / 2) =
        Real.sqrt a ^ 2 - Real.sqrt b ^ 2 := by field_simp [hsa.ne', hsb.ne']
  rw [hlin, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]

/-- Core mass-action constitutive recovery: on `posOrthant V`, evaluating `2 ω_r(x) sinh(f_r / 2)`
at the total thermodynamic force `f_r = grad_H(-∇E(x))_r + f^{ext}_r` recovers the mass-action
reaction flux `j_r(x)`. -/
theorem two_mul_freneticActivity_mul_sinh_eq_massActionFlux (C : ReversibleCRN V E)
    {x : EuclideanSpace ℝ V} (hx : x ∈ posOrthant V) (r : E) :
    2 * C.freneticActivity x r *
        Real.sinh ((C.hypergraph.gradH (-gradient C.crnEnergy x) r + C.crnExtForce x r) / 2) =
      C.massActionFlux x r := by
  rw [C.freneticActivity_eq_sqrt_rates hx r, C.totalForce_eq_log_flux_ratio hx r,
    two_mul_sqrt_mul_sinh_half_log_div (C.forwardFlux_pos hx r) (C.backwardFlux_pos hx r),
    C.massActionFlux_eq_sub]

/-- Reservoir rate-rescaling formula
`f^{ext}_r = log((k⁺_r / κ⁺_r) / (k⁻_r / κ⁻_r))`. -/
theorem crnExtForce_eq_log_div_rescale (C : ReversibleCRN V E) (x : EuclideanSpace ℝ V) (r : E) :
    C.crnExtForce x r =
      Real.log ((C.kPlus r / C.kappaPlus r) / (C.kMinus r / C.kappaMinus r)) := by
  have hkp := (C.kPlus_pos r).ne'
  have hkm := (C.kMinus_pos r).ne'
  have hkap := (C.kappaPlus_pos r).ne'
  have hkam := (C.kappaMinus_pos r).ne'
  rw [C.crnExtForce_apply, Real.log_div hkp hkm, Real.log_div hkap hkam,
    Real.log_div (div_ne_zero hkp hkap) (div_ne_zero hkm hkam),
    Real.log_div hkp hkap, Real.log_div hkm hkam]
  ring

/-- When the reaction rate constants match the detailed-balanced reference rates (`k⁺ = κ⁺` and
`k⁻ = κ⁻`), the external driving force vanishes identically. -/
theorem crnExtForce_eq_zero_of_eq_kappa (C : ReversibleCRN V E)
    (hkPlus : C.kPlus = C.kappaPlus) (hkMinus : C.kMinus = C.kappaMinus)
    (x : EuclideanSpace ℝ V) :
    C.crnExtForce x = 0 := by
  ext r
  rw [C.crnExtForce_apply, hkPlus, hkMinus, sub_self, PiLp.zero_apply]

/-- At the detailed-balanced reference state `x*`, the unperturbed hypergraph driving force
`grad_H(-∇E(x*))` vanishes. -/
theorem drivingForce_crnEnergy_xStar (C : ReversibleCRN V E) :
    C.hypergraph.gradH (-gradient C.crnEnergy C.xStar) = 0 := by
  rw [C.gradient_crnEnergy_xStar, neg_zero, map_zero]

/-- Whenever the external driving force vanishes, `x*` is a zero-flux equilibrium of the
mass-action kinetics (`j(x*) = 0`). -/
theorem massActionFlux_xStar_eq_zero_of_crnExtForce_eq_zero (C : ReversibleCRN V E)
    (hext : C.crnExtForce C.xStar = 0) :
    C.massActionFlux C.xStar = 0 := by
  ext r
  rw [← C.two_mul_freneticActivity_mul_sinh_eq_massActionFlux C.xStar_mem r,
    C.drivingForce_crnEnergy_xStar, hext, PiLp.zero_apply, add_zero, zero_div, Real.sinh_zero,
    mul_zero]

/-- In the unperturbed detailed-balanced regime (`k⁺ = κ⁺` and `k⁻ = κ⁻`), the mass-action flux
vanishes at the reference state `x*`. -/
theorem massActionFlux_xStar_eq_zero_of_eq_kappa (C : ReversibleCRN V E)
    (hkPlus : C.kPlus = C.kappaPlus) (hkMinus : C.kMinus = C.kappaMinus) :
    C.massActionFlux C.xStar = 0 :=
  C.massActionFlux_xStar_eq_zero_of_crnExtForce_eq_zero
    (C.crnExtForce_eq_zero_of_eq_kappa hkPlus hkMinus C.xStar)

/-- Characterization of equilibrium at `x*`: `j(x*) = 0` holds if and only if the external driving
force vanishes (`f^{ext} = 0`). -/
theorem massActionFlux_xStar_eq_zero_iff_crnExtForce_eq_zero (C : ReversibleCRN V E)
    (x : EuclideanSpace ℝ V) :
    C.massActionFlux C.xStar = 0 ↔ C.crnExtForce x = 0 := by
  have hext_indep : C.crnExtForce x = C.crnExtForce C.xStar := by
    ext r; simp [crnExtForce_apply]
  rw [hext_indep]
  refine ⟨fun hj ↦ ?_, C.massActionFlux_xStar_eq_zero_of_crnExtForce_eq_zero⟩
  ext r
  have hr : C.massActionFlux C.xStar r = 0 := by rw [hj, PiLp.zero_apply]
  rw [← C.two_mul_freneticActivity_mul_sinh_eq_massActionFlux C.xStar_mem r,
    C.drivingForce_crnEnergy_xStar, PiLp.zero_apply, zero_add] at hr
  have hω : 2 * C.freneticActivity C.xStar r ≠ 0 :=
    mul_ne_zero two_ne_zero (C.freneticActivity_pos C.xStar_mem r).ne'
  have hsinh : Real.sinh (C.crnExtForce C.xStar r / 2) = 0 :=
    (mul_eq_zero.mp hr).resolve_left hω
  rw [Real.sinh_eq] at hsinh
  have hexp : Real.exp (C.crnExtForce C.xStar r / 2) =
      Real.exp (-(C.crnExtForce C.xStar r / 2)) := by linarith
  have harg := Real.exp_injective hexp
  rw [PiLp.zero_apply]
  linarith

end ReversibleCRN

end Papers.arxiv_2510_27268
