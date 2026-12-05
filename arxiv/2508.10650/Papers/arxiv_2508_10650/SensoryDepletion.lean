module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bugra Kilictas, Faruk Alpay, "The
   phi-Process: Operator-Algebraic Embeddings of Possibilities, Transfinite Stabilization, and a
   Quantitative Application to Sensory Depletion", arXiv:2508.10650,
   https://arxiv.org/abs/2508.10650v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BanachLattice.Basic
public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2508_10650.Basic
public import Papers.arxiv_2508_10650.SpectralStabilization

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Count
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# Sensory Embeddings and the Alpay Phi-Projection Depletion Theorem

Formalization of the order-theoretic, operator-algebraic, and qualitative depletion results from
Section 5 (`\label{def:order-detect}` through `\label{prop:minimal-strict}` and the following
counterexample) of Alpay and Kilictas (*The $\Phi$-Process: Operator--Algebraic Embeddings of
Possibilities, Transfinite Stabilization, and a Quantitative Application to Sensory Depletion*,
`arXiv:2508.10650`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_10650.IsOrderDetectingNorm`,
  `Papers.arxiv_2508_10650.instIsOrderDetectingNormReal`,
  `Papers.arxiv_2508_10650.instIsOrderDetectingNormPiLpOne`,
  `Papers.arxiv_2508_10650.instIsOrderDetectingNormEuclideanSpace`,
  `Papers.arxiv_2508_10650.isOrderDetectingNorm_lp`: order-detecting norms on ordered Banach
  spaces, verified for $\mathbb{R}$, $\ell^1(\mathrm{Fin}\, m)$, Euclidean
  $\ell^2(\mathrm{Fin}\, m)$, and $L^p(\mu)$ for finite exponents $1 \le p < \infty$, together
  with the $p = \infty$ counterexample `counterexample_lp_top_not_orderDetecting`.
- `Papers.arxiv_2508_10650.IsOrderReflecting`,
  `Papers.arxiv_2508_10650.isOrderReflecting_inner_euclidean_iff`,
  `Papers.arxiv_2508_10650.isOrderReflecting_integral_l1`,
  `Papers.arxiv_2508_10650.counterexample_weight_nonneg_ne_zero_not_orderReflecting`:
  order-reflecting utilities on the positive cone, exact characterization of order-reflecting
  inner-product weights on $\mathbb{R}^m$, strict monotonicity of the $L^1$ integral, and the
  counterexample showing `0 < w` alone is insufficient.
- `Papers.arxiv_2508_10650.cutOffLp`, `Papers.arxiv_2508_10650.sensoryTraj`,
  `Papers.arxiv_2508_10650.sensoryTraj_cutOff_le_intact`: bounded surgical cut-off projection
  $P_F(s) = s \cdot \mathbf{1}_{S \setminus F}$ on $L^1(\mu)$ and inductive dominance along
  sensory trajectories.
- `Papers.arxiv_2508_10650.counterexample_boundedLogicalContraction_unbounded`: counterexample
  showing why contractivity on bounded subsets alone cannot replace global logical contractivity
  when stimuli are injected.
- `Papers.arxiv_2508_10650.alpay_phi_projection_depletion_le`,
  `Papers.arxiv_2508_10650.alpay_phi_projection_depletion_strict`,
  `Papers.arxiv_2508_10650.prop_minimal_strict`,
  `Papers.arxiv_2508_10650.counterexample_not_fDetectable`,
  `Papers.arxiv_2508_10650.counterexample_depletion_without_nonneg_B0`,
  `Papers.arxiv_2508_10650.counterexample_depletion_without_orderResponsive`,
  `Papers.arxiv_2508_10650.counterexample_globalLogicalContraction_not_shiftInvariant`: faithful
  and repaired Alpay $\Phi$-Projection Depletion Theorems, minimal axioms ($F$-detectability and
  order-responsiveness), and Section 5 counterexamples.

## Source correspondence

- `\label{def:order-detect}`: `IsOrderDetectingNorm`, `isOrderDetectingNorm_def`,
  `isOrderDetectingNorm_iff`, `instIsOrderDetectingNormReal`,
  `instIsOrderDetectingNormPiLpOne`, `instIsOrderDetectingNormEuclideanSpace`,
  `isOrderDetectingNorm_lp`, `counterexample_lp_top_not_orderDetecting`.
- `\label{def:order-reflect}`: `IsOrderReflecting`, `isOrderReflecting_def`,
  `isOrderReflecting_iff`, `isOrderReflecting_inner_euclidean_iff`,
  `isOrderReflecting_integral_l1`, `counterexample_weight_nonneg_ne_zero_not_orderReflecting`.
- Surgical cut-off model & trajectories: `cutOffLp`, `cutOffLp_def`, `cutOffLp_ae`,
  `cutOffLp_le_self`, `cutOffLp_nonneg`, `sub_cutOffLp_eq_indicator`, `sensoryTraj`,
  `sensoryTraj_cutOff_le_intact`, `sensoryUpdate`,
  `counterexample_boundedLogicalContraction_unbounded`.
- `\label{thm:depletion}`: `alpay_phi_projection_depletion_le`,
  `alpay_phi_projection_depletion_strict`, `alpay_phi_projection_depletion_limit_lt`.
- `\label{prop:minimal-strict}` & Counterexample: `IsFDetectable`, `IsOrderResponsive`,
  `prop_minimal_strict`, `counterexample_not_fDetectable`.

## Formalization Notes

- In `\label{def:order-detect}` (`arXiv:2508.10650v1`), $L^\infty(S)$ is listed alongside
  $L^p(S)$ for $p \in [1, \infty)$ as having an order-detecting norm. For $p = \infty$ on
  $\mathrm{Fin}\, 2$ with counting measure, $0 \le u < v$ holds for $u = (1, 0)$ and
  $v = (1, 1)$ while $\|u\|_\infty = 1 = \|v\|_\infty$
  (`counterexample_lp_top_not_orderDetecting`). All finite exponents $1 \le p < \infty$ do have
  order-detecting norms (`isOrderDetectingNorm_lp`).
- In `\label{def:order-reflect}` (`arXiv:2508.10650v1`), $U(x) = \langle w, x \rangle$ is stated
  to be order-reflecting whenever $w \in H_+$ satisfies $w \succ 0$ (`0 < w`). On
  $\mathbb{R}^2$, $w = (1, 0)$ satisfies $0 < w$ yet $\langle w, (0, 1) \rangle = 0$ even
  though $0 < (0, 1)$ (`counterexample_weight_nonneg_ne_zero_not_orderReflecting`). On
  $\mathbb{R}^m$, $\langle w, \cdot \rangle$ is order-reflecting on $\mathbb{R}^m_+$ if and
  only if $0 < w_i$ in every coordinate (`isOrderReflecting_inner_euclidean_iff`).
- In Section 5 (`\label{thm:depletion}` and the preceding model paragraph in `arXiv:2508.10650v1`):
  (a) contractivity of $B$ on bounded invariant subsets
  (`counterexample_boundedLogicalContraction_unbounded`) or even global logical contractivity of
  unforced $B$ (`counterexample_globalLogicalContraction_not_shiftInvariant`) does not imply
  logical contractivity of the forced update $x \mapsto B(x + E(s))$; (b) without $0 \le B(0)$,
  trajectories can enter the negative cone and reverse the norm inequality
  (`counterexample_depletion_without_nonneg_B0`); (c) without order-responsiveness
  (`IsOrderResponsive B U`), constant $B \equiv 0$ collapses strict stimulus gaps
  (`counterexample_depletion_without_orderResponsive`); and (d) time-varying inputs $(s_n)$ are
  non-autonomous. Adding $0 \le B(0)$, `IsOrderResponsive B U`, and forced-update logical
  contractivity yields `alpay_phi_projection_depletion_strict` and
  `alpay_phi_projection_depletion_limit_lt`.
-/

@[expose] public section

namespace Papers.arxiv_2508_10650

section OrderNotions

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Order-Detecting Norms -/

/-- A seminormed partially ordered additive group `(H, ≤)` has an *order-detecting norm* if its
norm is monotone on the positive cone (`0 ≤ u ≤ v → ‖u‖ ≤ ‖v‖`) and strictly monotone on the
positive cone (`0 ≤ u < v → ‖u‖ < ‖v‖`). -/
class IsOrderDetectingNorm (H : Type*) [SeminormedAddCommGroup H] [PartialOrder H] : Prop where
  /-- Norm monotonicity on the positive cone. -/
  norm_le_norm : ∀ ⦃u v : H⦄, 0 ≤ u → u ≤ v → ‖u‖ ≤ ‖v‖
  /-- Strict norm monotonicity on the positive cone. -/
  norm_lt_norm : ∀ ⦃u v : H⦄, 0 ≤ u → u < v → ‖u‖ < ‖v‖

/-- Definitional unfolding of `IsOrderDetectingNorm`. -/
theorem isOrderDetectingNorm_def (H : Type*) [SeminormedAddCommGroup H] [PartialOrder H] :
    IsOrderDetectingNorm H =
      ((∀ ⦃u v : H⦄, 0 ≤ u → u ≤ v → ‖u‖ ≤ ‖v‖) ∧
        (∀ ⦃u v : H⦄, 0 ≤ u → u < v → ‖u‖ < ‖v‖)) := by
  exact propext ⟨fun h ↦ ⟨h.norm_le_norm, h.norm_lt_norm⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Logical equivalence unfolding `IsOrderDetectingNorm`. -/
@[simp, grind =]
theorem isOrderDetectingNorm_iff (H : Type*) [SeminormedAddCommGroup H] [PartialOrder H] :
    IsOrderDetectingNorm H ↔
      (∀ ⦃u v : H⦄, 0 ≤ u → u ≤ v → ‖u‖ ≤ ‖v‖) ∧
        (∀ ⦃u v : H⦄, 0 ≤ u → u < v → ‖u‖ < ‖v‖) :=
  ⟨fun h ↦ ⟨h.norm_le_norm, h.norm_lt_norm⟩, fun h ↦ ⟨h.1, h.2⟩⟩

section OrderDetectingAPI

variable {H : Type*} [SeminormedAddCommGroup H] [PartialOrder H] [IsOrderDetectingNorm H]

/-- In a space with an order-detecting norm, `0 ≤ u ≤ v` implies `‖u‖ ≤ ‖v‖`. -/
theorem norm_le_norm_of_isOrderDetectingNorm {u v : H} (hu : 0 ≤ u) (huv : u ≤ v) :
    ‖u‖ ≤ ‖v‖ :=
  IsOrderDetectingNorm.norm_le_norm hu huv

/-- In a space with an order-detecting norm, `0 ≤ u < v` implies `‖u‖ < ‖v‖`. -/
theorem norm_lt_norm_of_isOrderDetectingNorm {u v : H} (hu : 0 ≤ u) (huv : u < v) :
    ‖u‖ < ‖v‖ :=
  IsOrderDetectingNorm.norm_lt_norm hu huv

end OrderDetectingAPI

/-- The real line `ℝ` carries an order-detecting norm. -/
instance instIsOrderDetectingNormReal : IsOrderDetectingNorm ℝ where
  norm_le_norm u v hu huv := by
    rw [Real.norm_of_nonneg hu, Real.norm_of_nonneg (hu.trans huv)]
    exact huv
  norm_lt_norm u v hu huv := by
    rw [Real.norm_of_nonneg hu, Real.norm_of_nonneg (hu.trans huv.le)]
    exact huv

/-- Finite `ℓ¹` spaces `PiLp 1 (fun _ : ι ↦ ℝ)` carry an order-detecting norm. -/
instance instIsOrderDetectingNormPiLpOne {ι : Type*} [Fintype ι] :
    IsOrderDetectingNorm (PiLp 1 (fun _ : ι ↦ ℝ)) where
  norm_le_norm u v hu huv := norm_le_norm_of_nonneg_of_le hu huv
  norm_lt_norm u v hu huv := by
    obtain ⟨hle, hne⟩ := lt_iff_le_and_ne.mp huv
    have hcoord_le : ∀ i, ‖u.ofLp i‖ ≤ ‖v.ofLp i‖ := fun i ↦ by
      have hui : 0 ≤ u.ofLp i := hu i
      have hvi : 0 ≤ v.ofLp i := hui.trans (hle i)
      rw [Real.norm_of_nonneg hui, Real.norm_of_nonneg hvi]
      exact hle i
    have hex : ∃ i, ‖u.ofLp i‖ < ‖v.ofLp i‖ := by
      by_contra hnot
      push Not at hnot
      apply hne
      ext i
      have hli : ‖v.ofLp i‖ ≤ ‖u.ofLp i‖ := hnot i
      have hui : 0 ≤ u.ofLp i := hu i
      have hvi : 0 ≤ v.ofLp i := hui.trans (hle i)
      rw [Real.norm_of_nonneg hui, Real.norm_of_nonneg hvi] at hli
      exact le_antisymm (hle i) hli
    rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1]
    exact Finset.sum_lt_sum (fun i _ ↦ hcoord_le i)
      (let ⟨i, hi⟩ := hex; ⟨i, Finset.mem_univ i, hi⟩)

/-- Finite-dimensional Euclidean spaces `EuclideanSpace ℝ ι` carry an order-detecting norm. -/
instance instIsOrderDetectingNormEuclideanSpace {ι : Type*} [Fintype ι] :
    IsOrderDetectingNorm (EuclideanSpace ℝ ι) where
  norm_le_norm u v hu huv := norm_le_norm_of_nonneg_of_le hu huv
  norm_lt_norm u v hu huv := by
    obtain ⟨hle, hne⟩ := lt_iff_le_and_ne.mp huv
    have hsq_le : ∀ i, ‖u.ofLp i‖ ^ 2 ≤ ‖v.ofLp i‖ ^ 2 := fun i ↦ by
      have hui : 0 ≤ u.ofLp i := hu i
      have hvi : 0 ≤ v.ofLp i := hui.trans (hle i)
      rw [Real.norm_of_nonneg hui, Real.norm_of_nonneg hvi]
      exact sq_le_sq' (by linarith) (hle i)
    have hex : ∃ i, ‖u.ofLp i‖ ^ 2 < ‖v.ofLp i‖ ^ 2 := by
      by_contra hnot
      push Not at hnot
      apply hne
      ext i
      have hli : ‖v.ofLp i‖ ^ 2 ≤ ‖u.ofLp i‖ ^ 2 := hnot i
      have hui : 0 ≤ u.ofLp i := hu i
      have hvi : 0 ≤ v.ofLp i := hui.trans (hle i)
      rw [Real.norm_of_nonneg hui, Real.norm_of_nonneg hvi] at hli
      have hle_i : u.ofLp i ≤ v.ofLp i := hle i
      nlinarith
    have hsum_lt : ‖u‖ ^ 2 < ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_lt_sum (fun i _ ↦ hsq_le i)
        (let ⟨i, hi⟩ := hex; ⟨i, Finset.mem_univ i, hi⟩)
    exact (sq_lt_sq₀ (norm_nonneg u) (norm_nonneg v)).mp hsum_lt

/-- For every measure `μ` and finite exponent `1 ≤ p < ∞`, `MeasureTheory.Lp ℝ p μ` has an
order-detecting norm. -/
theorem isOrderDetectingNorm_lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) : IsOrderDetectingNorm (Lp ℝ p μ) where
  norm_le_norm u v hu huv := norm_le_norm_of_nonneg_of_le hu huv
  norm_lt_norm u v hu huv := by
    obtain ⟨hle, hne⟩ := lt_iff_le_and_ne.mp huv
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    have hr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
    have hu_ae : 0 ≤ᵐ[μ] (u : α → ℝ) := (Lp.coeFn_nonneg u).mpr hu
    have huv_ae : (u : α → ℝ) ≤ᵐ[μ] (v : α → ℝ) := (Lp.coeFn_le u v).mpr hle
    have hpow_int_u : Integrable (fun x ↦ ‖(u : α → ℝ) x‖ ^ p.toReal) μ :=
      (Lp.memLp u).integrable_norm_rpow hp0 hp
    have hpow_int_v : Integrable (fun x ↦ ‖(v : α → ℝ) x‖ ^ p.toReal) μ :=
      (Lp.memLp v).integrable_norm_rpow hp0 hp
    have hpow_le_ae :
        (fun x ↦ ‖(u : α → ℝ) x‖ ^ p.toReal) ≤ᵐ[μ] fun x ↦ ‖(v : α → ℝ) x‖ ^ p.toReal := by
      filter_upwards [hu_ae, huv_ae] with x hxu hxuv
      rw [Real.norm_of_nonneg hxu, Real.norm_of_nonneg (hxu.trans hxuv)]
      exact Real.rpow_le_rpow hxu hxuv hr_pos.le
    have hnot_eq : ¬ ((fun x ↦ ‖(u : α → ℝ) x‖ ^ p.toReal) =ᵐ[μ]
        fun x ↦ ‖(v : α → ℝ) x‖ ^ p.toReal) := by
      intro heq
      apply hne
      refine Lp.ext ?_
      filter_upwards [hu_ae, huv_ae, heq] with x hxu hxuv hpow
      rw [Real.norm_of_nonneg hxu, Real.norm_of_nonneg (hxu.trans hxuv)] at hpow
      exact (Real.strictMonoOn_rpow_Ici_of_exponent_pos hr_pos).injOn hxu (hxu.trans hxuv) hpow
    have hdiff_pow_pos :
        0 < ∫ x, (‖(v : α → ℝ) x‖ ^ p.toReal - ‖(u : α → ℝ) x‖ ^ p.toReal) ∂μ := by
      refine lt_of_le_of_ne ?_ ?_
      · refine integral_nonneg_of_ae ?_
        filter_upwards [hpow_le_ae] with x hx
        exact sub_nonneg.mpr hx
      · intro hzero
        have heq0 := (integral_eq_zero_iff_of_nonneg_ae ?_
          (hpow_int_v.sub hpow_int_u)).mp hzero.symm
        · apply hnot_eq
          filter_upwards [heq0] with x hx
          exact (sub_eq_zero.mp hx).symm
        · filter_upwards [hpow_le_ae] with x hx
          exact sub_nonneg.mpr hx
    have hlt_int :
        ∫ x, ‖(u : α → ℝ) x‖ ^ p.toReal ∂μ < ∫ x, ‖(v : α → ℝ) x‖ ^ p.toReal ∂μ := by
      rw [integral_sub hpow_int_v hpow_int_u] at hdiff_pow_pos
      linarith
    rw [Lp.integral_norm_rpow_eq_norm_rpow hp0 hp u,
      Lp.integral_norm_rpow_eq_norm_rpow hp0 hp v] at hlt_int
    exact (Real.rpow_lt_rpow_iff (norm_nonneg u) (norm_nonneg v) hr_pos).mp hlt_int

/-- Counterexample showing $L^\infty$ need not have an order-detecting norm: at $p = \infty$ on
$\mathrm{Fin}\, 2$ with counting measure, $0 \le u < v$ holds for $u = (1, 0)$ and $v = (1, 1)$,
yet $\|u\|_\infty = 1 = \|v\|_\infty$, so $L^\infty(\mathrm{Fin}\, 2)$ does not have an
order-detecting norm. -/
theorem counterexample_lp_top_not_orderDetecting :
    ¬ IsOrderDetectingNorm (Lp ℝ ∞ (Measure.count : Measure (Fin 2))) := by
  intro hdet
  let μ : Measure (Fin 2) := Measure.count
  let f : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let g : Fin 2 → ℝ := fun _ ↦ 1
  have hf_mem : MemLp f ∞ μ := memLp_top_of_bound (Measurable.aestronglyMeasurable
    (measurable_of_finite f)) 1 (Filter.Eventually.of_forall fun i ↦ by
      fin_cases i <;> simp [f])
  have hg_mem : MemLp g ∞ μ := memLp_top_const 1
  let u : Lp ℝ ∞ μ := hf_mem.toLp f
  let v : Lp ℝ ∞ μ := hg_mem.toLp g
  have hu_coe : ∀ i : Fin 2, (u : Fin 2 → ℝ) i = f i :=
    Measure.ae_count_iff.mp hf_mem.coeFn_toLp
  have hv_coe : ∀ i : Fin 2, (v : Fin 2 → ℝ) i = g i :=
    Measure.ae_count_iff.mp hg_mem.coeFn_toLp
  have hu0 : 0 ≤ u := by
    rw [← Lp.coeFn_nonneg]
    refine Measure.ae_count_iff.mpr fun i ↦ ?_
    rw [hu_coe i]
    fin_cases i <;> simp [f]
  have huv_le : u ≤ v := by
    rw [← Lp.coeFn_le]
    refine Measure.ae_count_iff.mpr fun i ↦ ?_
    rw [hu_coe i, hv_coe i]
    fin_cases i <;> simp [f, g]
  have huv_ne : u ≠ v := by
    intro heq
    have hae : ∀ i : Fin 2, (u : Fin 2 → ℝ) i = (v : Fin 2 → ℝ) i :=
      Measure.ae_count_iff.mp (Lp.ext_iff.mp heq)
    have h1 := hae 1
    rw [hu_coe 1, hv_coe 1] at h1
    norm_num [f, g] at h1
  have hu_norm : ‖u‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine Lp.norm_top_le_of_ae_bound zero_le_one (Measure.ae_count_iff.mpr fun i ↦ ?_)
      rw [hu_coe i]
      fin_cases i <;> simp [f]
    · have hae : ∀ i : Fin 2, ‖(u : Fin 2 → ℝ) i‖ ≤ ‖u‖ :=
        Measure.ae_count_iff.mp (Lp.ae_norm_le_norm_top u)
      have h0 := hae 0
      rw [hu_coe 0] at h0
      norm_num [f] at h0
      exact h0
  have hv_norm : ‖v‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine Lp.norm_top_le_of_ae_bound zero_le_one (Measure.ae_count_iff.mpr fun i ↦ ?_)
      rw [hv_coe i]
      norm_num [g]
    · have hae : ∀ i : Fin 2, ‖(v : Fin 2 → ℝ) i‖ ≤ ‖v‖ :=
        Measure.ae_count_iff.mp (Lp.ae_norm_le_norm_top v)
      have h0 := hae 0
      rw [hv_coe 0] at h0
      norm_num [g] at h0
      exact h0
  have hlt := hdet.norm_lt_norm hu0 (lt_of_le_of_ne huv_le huv_ne)
  rw [hu_norm, hv_norm] at hlt
  exact lt_irrefl 1 hlt

/-! ### 2. Order-Reflecting Utilities -/

/-- A functional `U : H → ℝ` is *order-reflecting on `H_+`* if `0 ≤ u ≤ v → U u ≤ U v` and
`0 ≤ u < v → U u < U v`. -/
def IsOrderReflecting {H : Type*} [Zero H] [PartialOrder H] (U : H → ℝ) : Prop :=
  (∀ ⦃u v : H⦄, 0 ≤ u → u ≤ v → U u ≤ U v) ∧ (∀ ⦃u v : H⦄, 0 ≤ u → u < v → U u < U v)

/-- Definitional unfolding of `IsOrderReflecting`. -/
theorem isOrderReflecting_def {H : Type*} [Zero H] [PartialOrder H] (U : H → ℝ) :
    IsOrderReflecting U =
      ((∀ ⦃u v : H⦄, 0 ≤ u → u ≤ v → U u ≤ U v) ∧
        (∀ ⦃u v : H⦄, 0 ≤ u → u < v → U u < U v)) :=
  rfl

/-- Logical equivalence unfolding `IsOrderReflecting`. -/
@[simp, grind =]
theorem isOrderReflecting_iff {H : Type*} [Zero H] [PartialOrder H] {U : H → ℝ} :
    IsOrderReflecting U ↔
      (∀ ⦃u v : H⦄, 0 ≤ u → u ≤ v → U u ≤ U v) ∧
        (∀ ⦃u v : H⦄, 0 ≤ u → u < v → U u < U v) :=
  Iff.rfl

/-- An order-detecting norm is itself an order-reflecting functional on the positive cone. -/
theorem IsOrderDetectingNorm.norm_isOrderReflecting {H : Type*} [SeminormedAddCommGroup H]
    [PartialOrder H] [IsOrderDetectingNorm H] : IsOrderReflecting (norm : H → ℝ) :=
  ⟨fun _ _ hu huv ↦ norm_le_norm_of_isOrderDetectingNorm hu huv,
    fun _ _ hu huv ↦ norm_lt_norm_of_isOrderDetectingNorm hu huv⟩

/-- On `EuclideanSpace ℝ ι`, the inner product functional `x ↦ ⟪w, x⟫_ℝ` is order-reflecting on the
positive cone if and only if every coordinate of `w` is strictly positive. -/
theorem isOrderReflecting_inner_euclidean_iff {ι : Type*} [Fintype ι]
    (w : EuclideanSpace ℝ ι) :
    IsOrderReflecting (fun x : EuclideanSpace ℝ ι ↦ ⟪w, x⟫_ℝ) ↔ ∀ i, 0 < w i := by
  classical
  constructor
  · intro hU i
    let ei : EuclideanSpace ℝ ι := EuclideanSpace.single i (1 : ℝ)
    have hei_nonneg : 0 ≤ ei := fun j ↦ by
      change (0 : ℝ) ≤ (EuclideanSpace.single i (1 : ℝ)).ofLp j
      rw [PiLp.single_apply]
      split_ifs <;> norm_num
    have hei_ne : (0 : EuclideanSpace ℝ ι) ≠ ei := by
      intro heq
      have h1 := congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) heq
      change (0 : ℝ) = (EuclideanSpace.single i (1 : ℝ)).ofLp i at h1
      rw [PiLp.single_apply] at h1
      norm_num at h1
    have hpos := hU.2 le_rfl (lt_of_le_of_ne hei_nonneg hei_ne)
    dsimp only at hpos
    rw [inner_zero_right, EuclideanSpace.inner_single_right, conj_trivial, one_mul] at hpos
    exact hpos
  · intro hw
    refine ⟨fun u v _ huv ↦ ?_, fun u v _ huv ↦ ?_⟩
    · dsimp only
      rw [PiLp.inner_apply, PiLp.inner_apply]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial]
      exact mul_le_mul_of_nonneg_right (huv i) (hw i).le
    · obtain ⟨hle, hne⟩ := lt_iff_le_and_ne.mp huv
      have hex : ∃ i, u i < v i := by
        by_contra hnot
        push Not at hnot
        exact hne (PiLp.ext fun i ↦ le_antisymm (hle i) (hnot i))
      dsimp only
      rw [PiLp.inner_apply, PiLp.inner_apply]
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ?_
      · simp only [RCLike.inner_apply, conj_trivial]
        exact mul_le_mul_of_nonneg_right (hle i) (hw i).le
      · obtain ⟨i, hi⟩ := hex
        refine ⟨i, Finset.mem_univ i, ?_⟩
        simp only [RCLike.inner_apply, conj_trivial]
        exact mul_lt_mul_of_pos_right hi (hw i)

/-- Counterexample showing a nonzero nonnegative weight need not yield an order-reflecting inner
product: on `EuclideanSpace ℝ (Fin 2)`, the weight $w = (1, 0)$ satisfies $w \in H_+$ and
$0 < w$, yet $x \mapsto \langle w, x \rangle$ is not order-reflecting on $H_+$. -/
theorem counterexample_weight_nonneg_ne_zero_not_orderReflecting :
    ∃ w : EuclideanSpace ℝ (Fin 2),
      0 < w ∧ ¬ IsOrderReflecting (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪w, x⟫_ℝ) := by
  let w : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hw0 : 0 ≤ w := fun i ↦ by fin_cases i <;> norm_num [w]
  have hw_ne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ w := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [w] at h0
  refine ⟨w, lt_of_le_of_ne hw0 hw_ne, ?_⟩
  rw [isOrderReflecting_inner_euclidean_iff]
  push Not
  exact ⟨1, by norm_num [w]⟩

/-- The integral functional `f ↦ ∫ x, f x ∂μ` is order-reflecting on the positive cone of
`MeasureTheory.Lp ℝ 1 μ`. -/
theorem isOrderReflecting_integral_l1 {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    IsOrderReflecting (fun f : Lp ℝ 1 μ ↦ ∫ x, f x ∂μ) := by
  let _ := isOrderDetectingNorm_lp (μ := μ) ENNReal.one_ne_top
  refine ⟨fun f g _ hfg ↦ ?_, fun f g hf hfg ↦ ?_⟩
  · exact integral_mono_ae (L1.integrable_coeFn f) (L1.integrable_coeFn g)
      ((Lp.coeFn_le f g).mpr hfg)
  · have hlt : ‖f‖ < ‖g‖ := norm_lt_norm_of_isOrderDetectingNorm hf hfg
    rwa [L1.norm_eq_integral_of_nonneg hf,
      L1.norm_eq_integral_of_nonneg (hf.trans hfg.le)] at hlt

/-! ### 3. Sensory Surface Model, Surgical Cut-Off, and Depletion Theorems -/

section SensoryModel

variable {S : Type*} [MeasurableSpace S] {μ : Measure S}

/-- Surgical cut-off projection $P_F(s) = s \cdot \mathbf{1}_{S \setminus F}$ as a contractive
positive continuous linear operator on $L^1(S, \mu)$. -/
noncomputable def cutOffLp (F : Set S) (hF : NullMeasurableSet Fᶜ μ) :
    Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ :=
  LinearMap.mkContinuous
    { toFun := fun s ↦ ((Lp.memLp s).indicator hF).toLp (Fᶜ.indicator (s : S → ℝ))
      map_add' := fun s₁ s₂ ↦ by
        refine Lp.ext ?_
        have hs1 := ((Lp.memLp s₁).indicator hF).coeFn_toLp
        have hs2 := ((Lp.memLp s₂).indicator hF).coeFn_toLp
        have hs12 := ((Lp.memLp (s₁ + s₂)).indicator hF).coeFn_toLp
        filter_upwards [hs12, Lp.coeFn_add s₁ s₂,
          Lp.coeFn_add (((Lp.memLp s₁).indicator hF).toLp (Fᶜ.indicator (s₁ : S → ℝ)))
            (((Lp.memLp s₂).indicator hF).toLp (Fᶜ.indicator (s₂ : S → ℝ))), hs1, hs2]
          with x h12 hadd1 hadd2 h1 h2
        rw [h12, hadd2, Pi.add_apply, h1, h2]
        by_cases hx : x ∈ Fᶜ
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx]
          exact hadd1
        · simp [Set.indicator_of_notMem hx]
      map_smul' := fun c s ↦ by
        refine Lp.ext ?_
        have hs := ((Lp.memLp s).indicator hF).coeFn_toLp
        have hcs := ((Lp.memLp (c • s)).indicator hF).coeFn_toLp
        filter_upwards [hcs, Lp.coeFn_smul c s,
          Lp.coeFn_smul c (((Lp.memLp s).indicator hF).toLp (Fᶜ.indicator (s : S → ℝ))), hs]
          with x hc1 hc2 hc3 hx
        rw [hc1, RingHom.id_apply, hc3, Pi.smul_apply, hx]
        have hsmul_fn : (c • s : Lp ℝ 1 μ) x = c * (s : S → ℝ) x := hc2
        by_cases hx_mem : x ∈ Fᶜ <;> simp [hx_mem, hsmul_fn] }
    1 fun s ↦ by
      rw [one_mul, Lp.norm_def, Lp.norm_def, LinearMap.coe_mk, AddHom.coe_mk]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top s) ?_
      rw [eLpNorm_congr_ae ((Lp.memLp s).indicator hF).coeFn_toLp]
      exact eLpNorm_indicator_le (s : S → ℝ) hF

/-- Definitional unfolding of `cutOffLp`. -/
theorem cutOffLp_def (F : Set S) (hF : NullMeasurableSet Fᶜ μ) (s : Lp ℝ 1 μ) :
    cutOffLp F hF s = ((Lp.memLp s).indicator hF).toLp (Fᶜ.indicator (s : S → ℝ)) :=
  rfl

/-- Almost-everywhere representative of `cutOffLp F hF s`. -/
theorem cutOffLp_ae (F : Set S) (hF : NullMeasurableSet Fᶜ μ) (s : Lp ℝ 1 μ) :
    (cutOffLp F hF s : S → ℝ) =ᵐ[μ] Fᶜ.indicator s :=
  ((Lp.memLp s).indicator hF).coeFn_toLp

/-- `cutOffLp` has operator norm at most `1`. -/
theorem norm_cutOffLp_le_one (F : Set S) (hF : NullMeasurableSet Fᶜ μ) :
    ‖cutOffLp F hF‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `cutOffLp F hF` preserves the positive cone of $L^1(\mu)$. -/
theorem cutOffLp_nonneg (F : Set S) (hF : NullMeasurableSet Fᶜ μ) {s : Lp ℝ 1 μ} (hs : 0 ≤ s) :
    0 ≤ cutOffLp F hF s := by
  rw [← Lp.coeFn_nonneg] at hs ⊢
  filter_upwards [cutOffLp_ae F hF s, hs] with x hx hsx
  rw [hx]
  exact Set.indicator_nonneg (fun _ _ ↦ hsx) x

/-- On the positive cone $L^1_+(\mu)$, `cutOffLp F hF s ≤ s`. -/
theorem cutOffLp_le_self (F : Set S) (hF : NullMeasurableSet Fᶜ μ) {s : Lp ℝ 1 μ} (hs : 0 ≤ s) :
    cutOffLp F hF s ≤ s := by
  rw [← Lp.coeFn_le]
  rw [← Lp.coeFn_nonneg] at hs
  filter_upwards [cutOffLp_ae F hF s, hs] with x hx hsx
  rw [hx]
  have hsx' : 0 ≤ (s : S → ℝ) x := hsx
  by_cases hmem : x ∈ Fᶜ
  · simp [hmem]
  · simp [hmem, hsx']

/-- Almost-everywhere characterization of the surgical deficit
$s - P_F(s) = s \cdot \mathbf{1}_F$. -/
theorem sub_cutOffLp_eq_indicator (F : Set S) (hF : NullMeasurableSet Fᶜ μ) (s : Lp ℝ 1 μ) :
    ((s - cutOffLp F hF s : Lp ℝ 1 μ) : S → ℝ) =ᵐ[μ] F.indicator s := by
  filter_upwards [Lp.coeFn_sub s (cutOffLp F hF s), cutOffLp_ae F hF s] with x hsub hcut
  rw [hsub, Pi.sub_apply, hcut]
  by_cases hx : x ∈ F
  · have hnc : x ∉ Fᶜ := fun h ↦ h hx
    rw [Set.indicator_of_mem hx, Set.indicator_of_notMem hnc, sub_zero]
  · have hc : x ∈ Fᶜ := hx
    rw [Set.indicator_of_notMem hx, Set.indicator_of_mem hc, sub_self]

/-- If `s - P_F s ≠ 0` in $L^1(\mu)$, then `P_F s < s` on the positive cone $L^1_+(\mu)$. -/
theorem cutOffLp_lt_self_of_ne {F : Set S} (hF : NullMeasurableSet Fᶜ μ)
    {s : Lp ℝ 1 μ} (hs : 0 ≤ s) (hne : cutOffLp F hF s ≠ s) :
    cutOffLp F hF s < s :=
  lt_of_le_of_ne (cutOffLp_le_self F hF hs) hne

/-- If `F` is measurable and `s * 1_F` is not almost everywhere zero for `0 ≤ s` in $L^1(\mu)$,
then `P_F s < s` and `0 < ∫ x in F, s x ∂μ`. -/
theorem cutOffLp_lt_self_of_not_ae_zero {F : Set S} (hF : MeasurableSet F)
    {s : Lp ℝ 1 μ} (hs : 0 ≤ s) (hstim : ¬ F.indicator (s : S → ℝ) =ᵐ[μ] 0) :
    cutOffLp F hF.compl.nullMeasurableSet s < s ∧ 0 < ∫ x in F, (s : S → ℝ) x ∂μ := by
  have hF' : NullMeasurableSet Fᶜ μ := hF.compl.nullMeasurableSet
  have hne : cutOffLp F hF' s ≠ s := by
    intro heq
    apply hstim
    have hsub : (s - cutOffLp F hF' s : Lp ℝ 1 μ) = 0 := by rw [heq, sub_self]
    exact (sub_cutOffLp_eq_indicator F hF' s).symm.trans
      (by simpa [hsub] using Lp.coeFn_zero ℝ 1 μ)
  have hind_int : Integrable (F.indicator (s : S → ℝ)) μ :=
    (L1.integrable_coeFn s).indicator hF
  have hind_nn : 0 ≤ᵐ[μ] F.indicator (s : S → ℝ) := by
    filter_upwards [(Lp.coeFn_nonneg s).mpr hs] with x hx
    exact Set.indicator_nonneg (fun _ _ ↦ hx) x
  have hint_pos : 0 < ∫ x, F.indicator (s : S → ℝ) x ∂μ := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hind_nn) ?_
    intro hzero
    exact hstim ((integral_eq_zero_iff_of_nonneg_ae hind_nn hind_int).mp hzero.symm)
  rw [integral_indicator hF] at hint_pos
  exact ⟨cutOffLp_lt_self_of_ne hF' hs hne, hint_pos⟩

section TrajectoriesAndDepletion

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Single forced brain-update map $\Phi(x) := B(x + E(s))$ for sensory signal space `H`. -/
def sensoryUpdate (B : H → H) (E : Lp ℝ 1 μ →L[ℝ] H) (s : Lp ℝ 1 μ) (x : H) : H :=
  B (x + E s)

/-- Definitional unfolding of `sensoryUpdate`. -/
theorem sensoryUpdate_def (B : H → H) (E : Lp ℝ 1 μ →L[ℝ] H) (s : Lp ℝ 1 μ) (x : H) :
    sensoryUpdate B E s x = B (x + E s) :=
  rfl

/-- Evaluation formula for `sensoryUpdate`. -/
@[simp, grind =]
theorem sensoryUpdate_apply (B : H → H) (E : Lp ℝ 1 μ →L[ℝ] H) (s : Lp ℝ 1 μ) (x : H) :
    sensoryUpdate B E s x = B (x + E s) :=
  rfl

/-- Non-autonomous sensory update trajectory $x_0 = 0$, $x_{n+1} = B(x_n + E(s_n))$. -/
def sensoryTraj (B : H → H) (E : Lp ℝ 1 μ →L[ℝ] H) (s : ℕ → Lp ℝ 1 μ) : ℕ → H
  | 0 => 0
  | n + 1 => B (sensoryTraj B E s n + E (s n))

/-- Definitional unfolding of `sensoryTraj` at step `n`. -/
theorem sensoryTraj_def (B : H → H) (E : Lp ℝ 1 μ →L[ℝ] H) (s : ℕ → Lp ℝ 1 μ) (n : ℕ) :
    sensoryTraj B E s n = Nat.rec 0 (fun k prev ↦ B (prev + E (s k))) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sensoryTraj, ih]

/-- Base step of `sensoryTraj`. -/
@[simp, grind =]
theorem sensoryTraj_zero (B : H → H) (E : Lp ℝ 1 μ →L[ℝ] H) (s : ℕ → Lp ℝ 1 μ) :
    sensoryTraj B E s 0 = 0 :=
  rfl

/-- Inductive step of `sensoryTraj`. -/
@[simp, grind =]
theorem sensoryTraj_succ (B : H → H) (E : Lp ℝ 1 μ →L[ℝ] H) (s : ℕ → Lp ℝ 1 μ) (n : ℕ) :
    sensoryTraj B E s (n + 1) = B (sensoryTraj B E s n + E (s n)) :=
  rfl

/-- For stationary stimuli `s_n ≡ s₀`, `sensoryTraj` agrees with iterates of `sensoryUpdate`. -/
theorem sensoryTraj_const_eq_iterate (B : H → H) (E : Lp ℝ 1 μ →L[ℝ] H) (s₀ : Lp ℝ 1 μ) (n : ℕ) :
    sensoryTraj B E (fun _ ↦ s₀) n = (sensoryUpdate B E s₀)^[n] 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sensoryTraj_succ, Function.iterate_succ_apply', ih, sensoryUpdate_apply]

variable [PartialOrder H] [IsOrderedAddMonoid H]

/-- Pointwise dominance along trajectories: if `E` is positive and `B` is monotone, then for
every nonnegative stimulus stream `(s_n)`, the surgically projected trajectory is bounded above by
the intact trajectory at every time `n`. -/
theorem sensoryTraj_cutOff_le_intact (F : Set S) (hF : NullMeasurableSet Fᶜ μ)
    (B : H → H) (hB : Monotone B) (E : Lp ℝ 1 μ →L[ℝ] H)
    (hE : ∀ ⦃s : Lp ℝ 1 μ⦄, 0 ≤ s → 0 ≤ E s)
    (s : ℕ → Lp ℝ 1 μ) (hs : ∀ n, 0 ≤ s n) (n : ℕ) :
    sensoryTraj B E (fun k ↦ cutOffLp F hF (s k)) n ≤ sensoryTraj B E s n := by
  have hE_mono : Monotone E := fun a b hab ↦ by
    have hdiff : 0 ≤ E (b - a) := hE (sub_nonneg.mpr hab)
    rw [map_sub] at hdiff
    exact sub_nonneg.mp hdiff
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sensoryTraj_succ, sensoryTraj_succ]
    refine hB (add_le_add ih (hE_mono (cutOffLp_le_self F hF (hs n))))

/-- If `E` is positive linear, `B` is monotone, and `0 ≤ B 0`, then trajectories driven by
nonnegative stimuli stay in the positive cone `H_+`. -/
theorem sensoryTraj_nonneg (B : H → H) (hB : Monotone B) (hB0 : 0 ≤ B 0)
    (E : Lp ℝ 1 μ →L[ℝ] H) (hE : ∀ ⦃s : Lp ℝ 1 μ⦄, 0 ≤ s → 0 ≤ E s)
    (s : ℕ → Lp ℝ 1 μ) (hs : ∀ n, 0 ≤ s n) (n : ℕ) :
    0 ≤ sensoryTraj B E s n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sensoryTraj_succ]
    exact hB0.trans (hB (add_nonneg ih (hE (hs n))))

end TrajectoriesAndDepletion

end SensoryModel

/-! ### 4. Section 5 Erratum Witness: Bounded-Set Contractions and Unbounded Forced Orbits -/

/-- Counterexample function $B(z) = \max(z / 2, z - 1)$ showing why contractivity of $B$ on bounded
invariant subsets (`[-R, R]` for every $R \ge 1$) together with monotonicity and $1$-Lipschitz
regularity does not imply boundedness or existence of fixed points under constant positive forcing
$x \mapsto B(x + 2)$. -/
noncomputable def boundedContractionBadB (z : ℝ) : ℝ :=
  max (z / 2) (z - 1)

/-- Definitional unfolding of `boundedContractionBadB`. -/
theorem boundedContractionBadB_def (z : ℝ) :
    boundedContractionBadB z = max (z / 2) (z - 1) :=
  rfl

/-- `boundedContractionBadB` is monotone and `1`-Lipschitz on `ℝ`. -/
theorem monotone_and_lipschitzWith_boundedContractionBadB :
    Monotone boundedContractionBadB ∧ LipschitzWith 1 boundedContractionBadB := by
  refine ⟨fun a b hab ↦ max_le_max (by linarith) (by linarith), ?_⟩
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, boundedContractionBadB_def, boundedContractionBadB_def, Real.dist_eq,
    Real.dist_eq, abs_le]
  rcases le_total (x / 2) (x - 1) with hx | hx <;>
    rcases le_total (y / 2) (y - 1) with hy | hy
  · rw [max_eq_right hx, max_eq_right hy]
    constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  · rw [max_eq_right hx, max_eq_left hy]
    have hx2 : 2 ≤ x := by linarith
    have hy2 : y ≤ 2 := by linarith
    constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  · rw [max_eq_left hx, max_eq_right hy]
    have hx2 : x ≤ 2 := by linarith
    have hy2 : 2 ≤ y := by linarith
    constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  · rw [max_eq_left hx, max_eq_left hy]
    constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y), abs_nonneg (x - y)]

private lemma boundedContractionBadB_invariant {R : ℝ} (hR : 1 ≤ R) :
    ∀ x ∈ Set.Icc (-R) R, boundedContractionBadB x ∈ Set.Icc (-R) R := by
  intro x hx
  rw [Set.mem_Icc] at hx ⊢
  rw [boundedContractionBadB_def]
  constructor
  · exact le_trans (by linarith) (le_max_left (x / 2) (x - 1))
  · exact max_le (by linarith) (by linarith)

private lemma boundedContractionBadB_iterate_le_two {R : ℝ} (_hR : 1 ≤ R) (N : ℕ) (hN : R ≤ N) :
    ∀ x ∈ Set.Icc (-R) R, boundedContractionBadB^[N] x ≤ 2 := by
  have hstep : ∀ k : ℕ, ∀ u, boundedContractionBadB^[k] u ≤ max (u - k) 2 := by
    intro k
    induction k with
    | zero => intro u; simp
    | succ k ih =>
      intro u
      rw [Function.iterate_succ_apply']
      have hk := ih u
      rw [boundedContractionBadB_def]
      rcases le_total (boundedContractionBadB^[k] u) 2 with h2 | h2
      · exact max_le (le_trans (by linarith) (le_max_right _ _))
          (le_trans (by linarith) (le_max_right _ _))
      · refine max_le ?_ ?_
        · have hdiv : boundedContractionBadB^[k] u / 2 ≤
              max (boundedContractionBadB^[k] u - 1) 2 := by
            rcases le_total (boundedContractionBadB^[k] u) 4 with h4 | h4
            · exact le_trans (by linarith) (le_max_right _ _)
            · exact le_trans (by linarith) (le_max_left _ _)
          have hsub : boundedContractionBadB^[k] u - 1 ≤ max (u - ↑(k + 1)) 2 := by
            rcases le_max_iff.mp hk with hleft | hright
            · exact le_trans (by push_cast; linarith) (le_max_left _ _)
            · exact le_trans (by linarith) (le_max_right _ _)
          exact hdiv.trans (max_le hsub (le_max_right _ _))
        · rcases le_max_iff.mp hk with hleft | hright
          · exact le_trans (by push_cast; linarith) (le_max_left _ _)
          · exact le_trans (by linarith) (le_max_right _ _)
  intro x hx
  have h1 := hstep N x
  have hle : x - N ≤ 2 := by linarith [hx.2, hN]
  exact h1.trans (max_le hle le_rfl)

private lemma boundedContractionBadB_contractive_on_Icc {R : ℝ} (hR : 1 ≤ R) :
    ∃ (n : ℕ → ℕ) (lam : ℕ → ℝ), StrictMono n ∧ (∀ k, 0 < lam k ∧ lam k < 1) ∧
      (∀ k, ∀ x ∈ Set.Icc (-R) R, ∀ y ∈ Set.Icc (-R) R,
        dist (boundedContractionBadB^[n k] x) (boundedContractionBadB^[n k] y) ≤
          lam k * dist x y) ∧
      Tendsto (fun K ↦ ∏ k ∈ Finset.range K, lam k) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := exists_nat_ge R
  have hhalf : ∀ u v : ℝ, u ≤ 2 → v ≤ 2 →
      dist (boundedContractionBadB u) (boundedContractionBadB v) ≤ (1 / 2 : ℝ) * dist u v := by
    intro u v hu hv
    have hbu : boundedContractionBadB u = u / 2 := by
      rw [boundedContractionBadB_def, max_eq_left (by linarith)]
    have hbv : boundedContractionBadB v = v / 2 := by
      rw [boundedContractionBadB_def, max_eq_left (by linarith)]
    rw [hbu, hbv, Real.dist_eq, Real.dist_eq, ← sub_div, abs_div,
      abs_of_pos (two_pos : (0 : ℝ) < 2)]
    linarith
  have hinv_le2 : ∀ u, u ≤ 2 → boundedContractionBadB u ≤ 2 := fun u hu ↦ by
    rw [boundedContractionBadB_def]
    exact max_le (by linarith) (by linarith)
  have htail : ∀ k u v, u ≤ 2 → v ≤ 2 →
      dist (boundedContractionBadB^[k] u) (boundedContractionBadB^[k] v) ≤
        (1 / 2 : ℝ) ^ k * dist u v ∧ boundedContractionBadB^[k] u ≤ 2 := by
    intro k
    induction k with
    | zero => intro u v hu _; exact ⟨by simp, hu⟩
    | succ k ih =>
      intro u v hu hv
      obtain ⟨hdk, hle2⟩ := ih u v hu hv
      have hle2v : boundedContractionBadB^[k] v ≤ 2 := (ih v u hv hu).2
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine ⟨(hhalf _ _ hle2 hle2v).trans ?_, hinv_le2 _ hle2⟩
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left hdk (by norm_num)
  have hLip : LipschitzWith 1 boundedContractionBadB :=
    monotone_and_lipschitzWith_boundedContractionBadB.2
  have hLipN : LipschitzWith 1 (boundedContractionBadB^[N]) := by
    simpa using hLip.iterate N
  refine ⟨fun k ↦ N + k + 1, fun k ↦ (1 / 2 : ℝ) ^ (k + 1),
    fun a b hab ↦ Nat.add_lt_add_right (Nat.add_lt_add_left hab N) 1,
    fun k ↦ ⟨by positivity, pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero k)⟩,
    fun k x hx y hy ↦ ?_, ?_⟩
  · have hNx : boundedContractionBadB^[N] x ≤ 2 :=
      boundedContractionBadB_iterate_le_two hR N hN x hx
    have hNy : boundedContractionBadB^[N] y ≤ 2 :=
      boundedContractionBadB_iterate_le_two hR N hN y hy
    have hiter : boundedContractionBadB^[N + k + 1] x =
        boundedContractionBadB^[k + 1] (boundedContractionBadB^[N] x) := by
      rw [add_assoc, add_comm N (k + 1), Function.iterate_add_apply]
    have hitery : boundedContractionBadB^[N + k + 1] y =
        boundedContractionBadB^[k + 1] (boundedContractionBadB^[N] y) := by
      rw [add_assoc, add_comm N (k + 1), Function.iterate_add_apply]
    rw [hiter, hitery]
    have hd1 := (htail (k + 1) _ _ hNx hNy).1
    have hdN : dist (boundedContractionBadB^[N] x) (boundedContractionBadB^[N] y) ≤ dist x y := by
      simpa using hLipN.dist_le_mul x y
    exact hd1.trans (mul_le_mul_of_nonneg_left hdN (by positivity))
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
      (fun K ↦ Finset.prod_nonneg fun k _ ↦ by positivity) fun K ↦ ?_
    cases K with
    | zero => simp
    | succ K =>
      rw [Finset.prod_range_succ]
      refine mul_le_of_le_one_left (by positivity) ?_
      exact Finset.prod_le_one₀ (fun _ _ ↦ by positivity)
        fun _ _ ↦ pow_le_one₀ (by norm_num) (by norm_num)

/-- Counterexample showing bounded-set logical contractivity fails under positive forcing:
`boundedContractionBadB` is monotone, `1`-Lipschitz, and restricts to an invariant logical
contraction on `[-R, R]` for every `R ≥ 1`, yet with bounded constant stimulus `E(s) = 2` on
$L^1(\mathrm{Fin}\, 1) \cong \mathbb{R}$, `sensoryTraj` diverges linearly (`x_n = n → +∞`) and
`sensoryUpdate` admits no fixed point. -/
theorem counterexample_boundedLogicalContraction_unbounded :
    Monotone boundedContractionBadB ∧
    LipschitzWith 1 boundedContractionBadB ∧
    (∀ R : ℝ, 1 ≤ R →
      (∀ x ∈ Set.Icc (-R) R, boundedContractionBadB x ∈ Set.Icc (-R) R) ∧
      ∃ (n : ℕ → ℕ) (lam : ℕ → ℝ), StrictMono n ∧ (∀ k, 0 < lam k ∧ lam k < 1) ∧
        (∀ k, ∀ x ∈ Set.Icc (-R) R, ∀ y ∈ Set.Icc (-R) R,
          dist (boundedContractionBadB^[n k] x) (boundedContractionBadB^[n k] y) ≤
            lam k * dist x y) ∧
        Tendsto (fun K ↦ ∏ k ∈ Finset.range K, lam k) atTop (𝓝 0)) ∧
    ∃ (E : Lp ℝ 1 (Measure.count : Measure (Fin 1)) →L[ℝ] ℝ)
      (s : Lp ℝ 1 (Measure.count : Measure (Fin 1))),
      (0 ≤ s) ∧
      (∀ ⦃u : Lp ℝ 1 (Measure.count : Measure (Fin 1))⦄, 0 ≤ u → 0 ≤ E u) ∧
      (∀ n : ℕ, sensoryTraj boundedContractionBadB E (fun _ ↦ s) n = n) ∧
      ¬ (∃ x : ℝ, Function.IsFixedPt (sensoryUpdate boundedContractionBadB E s) x) := by
  refine ⟨monotone_and_lipschitzWith_boundedContractionBadB.1,
    monotone_and_lipschitzWith_boundedContractionBadB.2,
    fun R hR ↦ ⟨boundedContractionBadB_invariant hR,
      boundedContractionBadB_contractive_on_Icc hR⟩, ?_⟩
  let μ : Measure (Fin 1) := Measure.count
  let E : Lp ℝ 1 μ →L[ℝ] ℝ := L1.integralCLM' ℝ
  have hs_mem : MemLp (fun _ : Fin 1 ↦ (2 : ℝ)) 1 μ := (memLp_top_const (2 : ℝ)).mono_exponent
    le_top
  let s : Lp ℝ 1 μ := hs_mem.toLp (fun _ ↦ 2)
  have hs0 : 0 ≤ s := by
    rw [← Lp.coeFn_nonneg]
    refine Measure.ae_count_iff.mpr fun i ↦ ?_
    rw [Measure.ae_count_iff.mp hs_mem.coeFn_toLp i]
    norm_num
  have hE_pos : ∀ ⦃u : Lp ℝ 1 μ⦄, 0 ≤ u → 0 ≤ E u := fun u hu ↦ by
    change 0 ≤ L1.integralCLM' ℝ u
    rw [← L1.integral_eq' ℝ]
    rw [L1.integral_eq_integral]
    exact integral_nonneg_of_ae ((Lp.coeFn_nonneg u).mpr hu)
  have hEs : E s = 2 := by
    change L1.integralCLM' ℝ s = 2
    rw [← L1.integral_eq' ℝ, L1.integral_eq_integral, integral_fintype (L1.integrable_coeFn s)]
    simp [s, μ]
  have htraj : ∀ n : ℕ, sensoryTraj boundedContractionBadB E (fun _ ↦ s) n = n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sensoryTraj_succ, ih, hEs, boundedContractionBadB_def]
      have hmax : max (((n : ℝ) + 2) / 2) ((n : ℝ) + 2 - 1) = (n : ℝ) + 1 := by
        rcases eq_or_ne n 0 with rfl | hn
        · norm_num
        · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn)
          rw [max_eq_right (by linarith)]
          ring
      push_cast
      exact hmax
  have hno_fix : ¬ ∃ x : ℝ, Function.IsFixedPt (sensoryUpdate boundedContractionBadB E s) x := by
    rintro ⟨x, hx⟩
    rw [Function.IsFixedPt, sensoryUpdate_apply, hEs, boundedContractionBadB_def] at hx
    have hge : x + 1 ≤ max ((x + 2) / 2) (x + 2 - 1) := by
      linarith [le_max_right ((x + 2) / 2) (x + 2 - 1)]
    linarith [hx]
  exact ⟨E, s, hs0, hE_pos, htraj, hno_fix⟩

/-! ### 5. Alpay Phi-Projection Depletion Theorem & Minimal Axioms -/

section DepletionTheorems

variable {S : Type*} [MeasurableSpace S] {μ : Measure S}
variable {H : Type*} [NormedAddCommGroup H]

/-- General $F$-detectability of a positive linear embedding $E : L^1(S, \mu) \to H$: whenever
$s \in L^1_+(S)$ has non-null restriction to $F$ ($P_F s \ne s$, equivalently
$s \cdot \mathbf{1}_F \not\equiv 0$), one has $0 < E(s) - E(P_F s)$. -/
def IsFDetectable [NormedSpace ℝ H] [PartialOrder H]
    (F : Set S) (hF : NullMeasurableSet Fᶜ μ) (E : Lp ℝ 1 μ →L[ℝ] H) : Prop :=
  ∀ ⦃s : Lp ℝ 1 μ⦄, 0 ≤ s → cutOffLp F hF s ≠ s → 0 < E s - E (cutOffLp F hF s)

/-- Unfolding lemma for `IsFDetectable`. -/
theorem isFDetectable_iff [NormedSpace ℝ H] [PartialOrder H]
    (F : Set S) (hF : NullMeasurableSet Fᶜ μ) (E : Lp ℝ 1 μ →L[ℝ] H) :
    IsFDetectable F hF E ↔
      ∀ ⦃s : Lp ℝ 1 μ⦄, 0 ≤ s → cutOffLp F hF s ≠ s → 0 < E s - E (cutOffLp F hF s) :=
  Iff.rfl

/-- Any positive linear embedding $E : L^1(S, \mu) \to H$ that is injective on nonzero elements of
the positive cone $L^1_+(S, \mu)$ (equivalently, injective on nonnull supports) is $F$-detectable
for every measurable subset $F$. -/
theorem isFDetectable_of_pos_injOn [NormedSpace ℝ H] [PartialOrder H]
    (F : Set S) (hF : NullMeasurableSet Fᶜ μ) (E : Lp ℝ 1 μ →L[ℝ] H)
    (hE : ∀ ⦃u : Lp ℝ 1 μ⦄, 0 ≤ u → 0 ≤ E u)
    (hEinj : ∀ ⦃u : Lp ℝ 1 μ⦄, 0 ≤ u → u ≠ 0 → E u ≠ 0) :
    IsFDetectable F hF E := by
  intro s hs hne
  have hle : cutOffLp F hF s ≤ s := cutOffLp_le_self F hF hs
  have hdiff_nn : 0 ≤ s - cutOffLp F hF s := sub_nonneg.mpr hle
  have hdiff_ne : s - cutOffLp F hF s ≠ 0 := sub_ne_zero.mpr hne.symm
  have hpos := lt_of_le_of_ne (hE hdiff_nn) (hEinj hdiff_nn hdiff_ne).symm
  rwa [map_sub] at hpos

/-- Order-responsiveness of the brain update $B : H \to H$ with respect to a functional
`U : H → ℝ`: $B$ is monotone on increments by $w > 0$, and for every $x \in H$ and $w > 0$,
$U(B(x)) < U(B(x + w))$. -/
def IsOrderResponsive [PartialOrder H] (B : H → H) (U : H → ℝ) : Prop :=
  (∀ x, ∀ ⦃w : H⦄, 0 < w → B x ≤ B (x + w)) ∧
    (∀ x, ∀ ⦃w : H⦄, 0 < w → U (B x) < U (B (x + w)))

/-- Unfolding lemma for `IsOrderResponsive`. -/
theorem isOrderResponsive_iff [PartialOrder H] (B : H → H) (U : H → ℝ) :
    IsOrderResponsive B U ↔
      (∀ x, ∀ ⦃w : H⦄, 0 < w → B x ≤ B (x + w)) ∧
      (∀ x, ∀ ⦃w : H⦄, 0 < w → U (B x) < U (B (x + w))) :=
  Iff.rfl

/-- Every order-reflecting functional `U` yields `IsOrderResponsive B U` whenever `B` is strictly
monotone on increments (`0 ≤ x`, `0 < w → B x < B (x + w)`) and `0 ≤ B x`. -/
theorem isOrderResponsive_of_strictGap [PartialOrder H] (B : H → H) (U : H → ℝ)
    (hU : IsOrderReflecting U)
    (hB_nonneg : ∀ x, 0 ≤ B x) (hB_strict : ∀ x, ∀ ⦃w : H⦄, 0 < w → B x < B (x + w)) :
    IsOrderResponsive B U :=
  ⟨fun x _ hw ↦ (hB_strict x hw).le, fun x _ hw ↦ hU.2 (hB_nonneg x) (hB_strict x hw)⟩

section OrderedDepletion

variable [NormedSpace ℝ H] [PartialOrder H] [IsOrderedAddMonoid H]

/-- Stationary **Alpay $\Phi$-Projection Depletion Theorem** (non-strict order bound):
if $E : L^1(\mu) \to H$ is positive, $B : H \to H$ is monotone, and for a stationary
stimulus $s \in L^1_+(\mu)$ both forced updates converge to their fixed points
(`HasOmegaLimit`), then
$\Phi_{\mathrm{circ}}^{(\infty)}(0) \le \Phi_{\mathrm{intact}}^{(\infty)}(0)$.
In particular, if each forced update `sensoryUpdate B E ...` is globally logically contractive
(which holds automatically whenever $B$ is a Banach contraction `ContractingWith K B`) on a
complete metric space $H$, both `HasOmegaLimit` hypotheses hold by
`existsUnique_fixedPt_and_tendsto_of_isLogicallyContractive`. -/
theorem alpay_phi_projection_depletion_le [OrderClosedTopology H]
    (F : Set S) (hF : NullMeasurableSet Fᶜ μ)
    (B : H → H) (hB : Monotone B) (E : Lp ℝ 1 μ →L[ℝ] H)
    (hE : ∀ ⦃u : Lp ℝ 1 μ⦄, 0 ≤ u → 0 ≤ E u)
    (s : Lp ℝ 1 μ) (hs : 0 ≤ s)
    (hlim_circ : HasOmegaLimit (sensoryUpdate B E (cutOffLp F hF s)) 0)
    (hlim_int : HasOmegaLimit (sensoryUpdate B E s) 0) :
    omegaLimit (sensoryUpdate B E (cutOffLp F hF s)) 0 ≤
      omegaLimit (sensoryUpdate B E s) 0 := by
  obtain ⟨L_c, hLc⟩ := hlim_circ
  obtain ⟨L_i, hLi⟩ := hlim_int
  rw [omegaLimit_eq hLc, omegaLimit_eq hLi]
  have hpt : ∀ n : ℕ, (sensoryUpdate B E (cutOffLp F hF s))^[n] 0 ≤
      (sensoryUpdate B E s)^[n] 0 := fun n ↦ by
    rw [← sensoryTraj_const_eq_iterate, ← sensoryTraj_const_eq_iterate]
    exact sensoryTraj_cutOff_le_intact F hF B hB E hE (fun _ ↦ s) (fun _ ↦ hs) n
  exact le_of_tendsto_of_tendsto hLc hLi (Eventually.of_forall hpt)

/-- Strict fixed-point depletion for a stationary $F$-active stimulus $s \in L^1_+(\mu)$: if $E$
is positive and $F$-detectable, $B$ is monotone, $U$ is order-reflecting on $H_+$, $B$ is
order-responsive with respect to $U$, and both forced updates admit fixed points
$x_{\mathrm{circ}}^\ast \le x_{\mathrm{int}}^\ast$ with $0 \le x_{\mathrm{circ}}^\ast$, then
$U(x_{\mathrm{circ}}^\ast) < U(x_{\mathrm{int}}^\ast)$ and
$x_{\mathrm{circ}}^\ast < x_{\mathrm{int}}^\ast$. -/
theorem prop_minimal_strict
    (F : Set S) (hF : NullMeasurableSet Fᶜ μ)
    (B : H → H) (hB : Monotone B)
    (E : Lp ℝ 1 μ →L[ℝ] H)
    (hDet : IsFDetectable F hF E)
    (U : H → ℝ) (hU : IsOrderReflecting U)
    (hResp : IsOrderResponsive B U)
    (s : Lp ℝ 1 μ) (hs : 0 ≤ s) (hstim : cutOffLp F hF s ≠ s)
    (x_circ x_int : H) (hx_circ_nonneg : 0 ≤ x_circ)
    (hfix_circ : Function.IsFixedPt (sensoryUpdate B E (cutOffLp F hF s)) x_circ)
    (hfix_int : Function.IsFixedPt (sensoryUpdate B E s) x_int)
    (hle : x_circ ≤ x_int) :
    U x_circ < U x_int ∧ x_circ < x_int := by
  have hw : 0 < E s - E (cutOffLp F hF s) := hDet hs hstim
  have h1 : U (B (x_circ + E (cutOffLp F hF s))) <
      U (B ((x_circ + E (cutOffLp F hF s)) + (E s - E (cutOffLp F hF s)))) :=
    hResp.2 _ hw
  have heq : (x_circ + E (cutOffLp F hF s)) + (E s - E (cutOffLp F hF s)) = x_circ + E s := by
    abel
  rw [heq] at h1
  have hfix_circ' : B (x_circ + E (cutOffLp F hF s)) = x_circ := hfix_circ.eq
  have hfix_int' : B (x_int + E s) = x_int := hfix_int.eq
  have hB_le : B (x_circ + E s) ≤ x_int := by
    rw [← hfix_int']
    exact hB (add_le_add hle le_rfl)
  have hB_nonneg : 0 ≤ B (x_circ + E s) := by
    have hle1 : x_circ ≤ B (x_circ + E s) := by
      calc x_circ = B (x_circ + E (cutOffLp F hF s)) := hfix_circ'.symm
        _ ≤ B (x_circ + E s) := by
            have := hResp.1 (x_circ + E (cutOffLp F hF s)) hw
            rwa [heq] at this
    exact hx_circ_nonneg.trans hle1
  have hU_le : U (B (x_circ + E s)) ≤ U x_int := hU.1 hB_nonneg hB_le
  rw [hfix_circ'] at h1
  have hU_lt : U x_circ < U x_int := lt_of_lt_of_le h1 hU_le
  have hlt : x_circ < x_int := lt_of_le_of_ne hle fun heq_x ↦ by
    rw [heq_x] at hU_lt
    exact lt_irrefl (U x_int) hU_lt
  exact ⟨hU_lt, hlt⟩

/-- Stationary **Alpay $\Phi$-Projection Depletion Theorem** on a complete metric ordered
Banach/Hilbert space `H` when the forced updates `sensoryUpdate B E (P_F s)` and
`sensoryUpdate B E s` are globally logically contractive: yields strict order, norm, and utility
depletion for every $F$-detectable positive embedding, order-responsive monotone $B$, and
$F$-active stimulus $s \ge 0$. -/
theorem alpay_phi_projection_depletion_strict [CompleteSpace H] [OrderClosedTopology H]
    [IsOrderDetectingNorm H]
    (F : Set S) (hF : NullMeasurableSet Fᶜ μ)
    (B : H → H) (hB : Monotone B) (hB0 : 0 ≤ B 0)
    (E : Lp ℝ 1 μ →L[ℝ] H) (hE : ∀ ⦃u : Lp ℝ 1 μ⦄, 0 ≤ u → 0 ≤ E u)
    (hDet : IsFDetectable F hF E)
    (U : H → ℝ) (hU : IsOrderReflecting U)
    (hResp : IsOrderResponsive B U)
    (s : Lp ℝ 1 μ) (hs : 0 ≤ s) (hstim : cutOffLp F hF s ≠ s)
    (hLog_circ : IsLogicallyContractive (sensoryUpdate B E (cutOffLp F hF s)))
    (hLog_int : IsLogicallyContractive (sensoryUpdate B E s)) :
    let x_circ := omegaLimit (sensoryUpdate B E (cutOffLp F hF s)) 0
    let x_int := omegaLimit (sensoryUpdate B E s) 0
    x_circ < x_int ∧ ‖x_circ‖ < ‖x_int‖ ∧ U x_circ < U x_int := by
  have _ : Nonempty H := ⟨0⟩
  obtain ⟨xc, hxc_spec, _⟩ := existsUnique_fixedPt_and_tendsto_of_isLogicallyContractive hLog_circ
  obtain ⟨xi, hxi_spec, _⟩ := existsUnique_fixedPt_and_tendsto_of_isLogicallyContractive hLog_int
  have hxc_omega : omegaLimit (sensoryUpdate B E (cutOffLp F hF s)) 0 = xc := (hxc_spec.2 0).2
  have hxi_omega : omegaLimit (sensoryUpdate B E s) 0 = xi := (hxi_spec.2 0).2
  have hxc_nonneg : 0 ≤ xc := by
    have hseq : ∀ n : ℕ, 0 ≤ (sensoryUpdate B E (cutOffLp F hF s))^[n] 0 := fun n ↦ by
      rw [← sensoryTraj_const_eq_iterate]
      exact sensoryTraj_nonneg B hB hB0 E hE _ (fun _ ↦ cutOffLp_nonneg F hF hs) n
    exact ge_of_tendsto (hxc_spec.2 0).1 (Eventually.of_forall hseq)
  have hle : xc ≤ xi := by
    rw [← hxc_omega, ← hxi_omega]
    exact alpay_phi_projection_depletion_le F hF B hB E hE s hs
      ⟨xc, (hxc_spec.2 0).1⟩ ⟨xi, (hxi_spec.2 0).1⟩
  obtain ⟨hUlt, hlt⟩ := prop_minimal_strict F hF B hB E hDet U hU hResp s hs hstim
    xc xi hxc_nonneg hxc_spec.1 hxi_spec.1 hle
  have hnorm_lt : ‖xc‖ < ‖xi‖ := norm_lt_norm_of_isOrderDetectingNorm hxc_nonneg hlt
  rw [hxc_omega, hxi_omega]
  exact ⟨hlt, hnorm_lt, hUlt⟩

/-- Single-step strict depletion along a non-autonomous trajectory: whenever `s n` is `F`-active
(`cutOffLp F hF (s n) ≠ s n`), `E` is `F`-detectable, and `B` is monotone and order-responsive
with `0 ≤ B 0`, step `n + 1` satisfies strict order, utility, and order-detecting-norm depletion.
-/
theorem alpay_phi_projection_depletion_step_strict [IsOrderDetectingNorm H]
    (F : Set S) (hF : NullMeasurableSet Fᶜ μ)
    (B : H → H) (hB : Monotone B) (hB0 : 0 ≤ B 0)
    (E : Lp ℝ 1 μ →L[ℝ] H) (hE : ∀ ⦃u : Lp ℝ 1 μ⦄, 0 ≤ u → 0 ≤ E u)
    (hDet : IsFDetectable F hF E)
    (U : H → ℝ) (hU : IsOrderReflecting U)
    (hResp : IsOrderResponsive B U)
    (s : ℕ → Lp ℝ 1 μ) (hs : ∀ n, 0 ≤ s n) (n : ℕ) (hstim : cutOffLp F hF (s n) ≠ s n) :
    let x_circ := sensoryTraj B E (fun k ↦ cutOffLp F hF (s k)) (n + 1)
    let x_int := sensoryTraj B E s (n + 1)
    x_circ < x_int ∧ ‖x_circ‖ < ‖x_int‖ ∧ U x_circ < U x_int := by
  have hle_n : sensoryTraj B E (fun k ↦ cutOffLp F hF (s k)) n ≤ sensoryTraj B E s n :=
    sensoryTraj_cutOff_le_intact F hF B hB E hE s hs n
  have hnn_c : 0 ≤ sensoryTraj B E (fun k ↦ cutOffLp F hF (s k)) n :=
    sensoryTraj_nonneg B hB hB0 E hE _ (fun k ↦ cutOffLp_nonneg F hF (hs k)) n
  have hnn_succ : 0 ≤ sensoryTraj B E (fun k ↦ cutOffLp F hF (s k)) (n + 1) :=
    sensoryTraj_nonneg B hB hB0 E hE _ (fun k ↦ cutOffLp_nonneg F hF (hs k)) (n + 1)
  have hw : 0 < E (s n) - E (cutOffLp F hF (s n)) := hDet (hs n) hstim
  have hmid :
      sensoryTraj B E (fun k ↦ cutOffLp F hF (s k)) n + E (cutOffLp F hF (s n)) +
        (E (s n) - E (cutOffLp F hF (s n))) =
      sensoryTraj B E (fun k ↦ cutOffLp F hF (s k)) n + E (s n) := by
    abel
  have hUlt1 := hResp.2
    (sensoryTraj B E (fun k ↦ cutOffLp F hF (s k)) n + E (cutOffLp F hF (s n))) hw
  rw [hmid] at hUlt1
  have hBle1 : B (sensoryTraj B E (fun k ↦ cutOffLp F hF (s k)) n + E (s n)) ≤
      sensoryTraj B E s (n + 1) := by
    rw [sensoryTraj_succ]
    exact hB (add_le_add hle_n le_rfl)
  have hBnn_mid : 0 ≤ B (sensoryTraj B E (fun k ↦ cutOffLp F hF (s k)) n + E (s n)) :=
    hB0.trans (hB (add_nonneg hnn_c (hE (hs n))))
  have hUlt :
      U (sensoryTraj B E (fun k ↦ cutOffLp F hF (s k)) (n + 1)) < U (sensoryTraj B E s (n + 1)) :=
    lt_of_lt_of_le hUlt1 (hU.1 hBnn_mid hBle1)
  have hle_succ : sensoryTraj B E (fun k ↦ cutOffLp F hF (s k)) (n + 1) ≤
      sensoryTraj B E s (n + 1) :=
    sensoryTraj_cutOff_le_intact F hF B hB E hE s hs (n + 1)
  have hlt_succ : sensoryTraj B E (fun k ↦ cutOffLp F hF (s k)) (n + 1) <
      sensoryTraj B E s (n + 1) :=
    lt_of_le_of_ne hle_succ fun heq ↦ by
      rw [heq] at hUlt
      exact lt_irrefl _ hUlt
  have hnorm_lt :
      ‖sensoryTraj B E (fun k ↦ cutOffLp F hF (s k)) (n + 1)‖ <
        ‖sensoryTraj B E s (n + 1)‖ :=
    norm_lt_norm_of_isOrderDetectingNorm hnn_succ hlt_succ
  exact ⟨hlt_succ, hnorm_lt, hUlt⟩

/-- Contractive specialization of `alpay_phi_projection_depletion_strict`: when `B` is a Banach
contraction (`ContractingWith K B`), both forced updates converge globally at geometric rate and
satisfy strict order, norm, and utility depletion. -/
theorem alpay_phi_projection_depletion_limit_lt [CompleteSpace H] [OrderClosedTopology H]
    [IsOrderDetectingNorm H]
    (F : Set S) (hF : NullMeasurableSet Fᶜ μ)
    (B : H → H) (hB : Monotone B) (hB0 : 0 ≤ B 0)
    (E : Lp ℝ 1 μ →L[ℝ] H) (hE : ∀ ⦃u : Lp ℝ 1 μ⦄, 0 ≤ u → 0 ≤ E u)
    (hDet : IsFDetectable F hF E)
    (U : H → ℝ) (hU : IsOrderReflecting U)
    (hResp : IsOrderResponsive B U)
    (s : Lp ℝ 1 μ) (hs : 0 ≤ s) (hstim : cutOffLp F hF s ≠ s)
    (K : ℝ≥0) (hKB : ContractingWith K B) :
    let x_circ := omegaLimit (sensoryUpdate B E (cutOffLp F hF s)) 0
    let x_int := omegaLimit (sensoryUpdate B E s) 0
    x_circ < x_int ∧ ‖x_circ‖ < ‖x_int‖ ∧ U x_circ < U x_int := by
  have hLog_circ : IsLogicallyContractive (sensoryUpdate B E (cutOffLp F hF s)) := by
    refine ContractingWith.isLogicallyContractive ⟨hKB.1, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    simpa [sensoryUpdate_apply] using
      hKB.dist_le_mul (x + E (cutOffLp F hF s)) (y + E (cutOffLp F hF s))
  have hLog_int : IsLogicallyContractive (sensoryUpdate B E s) := by
    refine ContractingWith.isLogicallyContractive ⟨hKB.1, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    simpa [sensoryUpdate_apply] using hKB.dist_le_mul (x + E s) (y + E s)
  exact alpay_phi_projection_depletion_strict F hF B hB hB0 E hE hDet U hU hResp s hs hstim
    hLog_circ hLog_int

end OrderedDepletion

end DepletionTheorems

/-! ### 6. Section 5 Counterexample When $F$-Detectability Fails -/

/-- Counterexample when $F$-detectability fails: on $(S, \mu) = (\mathrm{Fin}\, 2, \mathrm{count})$
with $F = \{1\}$, $H = \mathbb{R}$, $B(z) = z / 2$, and $E(s) = \int_{S \setminus F} s \, d\mu$,
we have $\mu(F) = 1 > 0$ and $\mathbf{1}_F \ne 0$, yet $E \circ P_F = E$, so `IsFDetectable`
fails and intact and surgically projected trajectories and limits coincide identically. -/
theorem counterexample_not_fDetectable :
    let μ : Measure (Fin 2) := Measure.count
    let F : Set (Fin 2) := {1}
    let hF : NullMeasurableSet Fᶜ μ := (MeasurableSet.of_discrete).nullMeasurableSet
    let B : ℝ → ℝ := fun z ↦ z / 2
    ∃ (E : Lp ℝ 1 μ →L[ℝ] ℝ) (s : Lp ℝ 1 μ),
      0 < μ F ∧
      0 ≤ s ∧
      cutOffLp F hF s ≠ s ∧
      (∀ u : Lp ℝ 1 μ, E (cutOffLp F hF u) = E u) ∧
      ¬ IsFDetectable F hF E ∧
      (∀ n : ℕ, sensoryTraj B E (fun _ ↦ cutOffLp F hF s) n = sensoryTraj B E (fun _ ↦ s) n) ∧
      omegaLimit (sensoryUpdate B E (cutOffLp F hF s)) 0 =
        omegaLimit (sensoryUpdate B E s) 0 := by
  let μ : Measure (Fin 2) := Measure.count
  let F : Set (Fin 2) := {1}
  let hF : NullMeasurableSet Fᶜ μ := (MeasurableSet.of_discrete).nullMeasurableSet
  let B : ℝ → ℝ := fun z ↦ z / 2
  have hCompl : Fᶜ = ({0} : Set (Fin 2)) := by
    ext i; fin_cases i <;> simp [F]
  let E : Lp ℝ 1 μ →L[ℝ] ℝ := Set.setIntegralLp (𝕜 := ℝ) Fᶜ (by simp [μ, hCompl])
  let s_fn : Fin 2 → ℝ := fun _ ↦ 1
  have hs_mem : MemLp s_fn 1 μ := (memLp_top_const (1 : ℝ)).mono_exponent le_top
  let s : Lp ℝ 1 μ := hs_mem.toLp s_fn
  have hs_coe : ∀ i : Fin 2, (s : Fin 2 → ℝ) i = 1 :=
    fun i ↦ Measure.ae_count_iff.mp hs_mem.coeFn_toLp i
  have hμF : 0 < μ F := by
    have : μ F = 1 := by simp [μ, F]
    rw [this]; exact zero_lt_one
  have hs0 : 0 ≤ s := by
    rw [← Lp.coeFn_nonneg]
    exact Measure.ae_count_iff.mpr fun i ↦ by rw [hs_coe i]; norm_num
  have hcut_ne : cutOffLp F hF s ≠ s := by
    intro heq
    have hae := Measure.ae_count_iff.mp (Lp.ext_iff.mp heq)
    have hcut_ae := Measure.ae_count_iff.mp (cutOffLp_ae F hF s)
    have h1 := hae 1
    rw [hcut_ae 1, hs_coe 1] at h1
    have hnot : (1 : Fin 2) ∉ Fᶜ := by simp [F]
    rw [Set.indicator_of_notMem hnot] at h1
    norm_num at h1
  have hE_eq : ∀ u : Lp ℝ 1 μ, E (cutOffLp F hF u) = E u := fun u ↦ by
    change Set.setIntegralLp (𝕜 := ℝ) Fᶜ _ (cutOffLp F hF u) = Set.setIntegralLp (𝕜 := ℝ) Fᶜ _ u
    rw [Set.setIntegralLp_apply, Set.setIntegralLp_apply]
    refine setIntegral_congr_ae (MeasurableSet.of_discrete) ?_
    filter_upwards [cutOffLp_ae F hF u] with x hx hx_mem
    rw [hx, Set.indicator_of_mem hx_mem]
  have hnot_det : ¬ IsFDetectable F hF E := by
    intro hdet
    have hpos := hdet hs0 hcut_ne
    rw [hE_eq s, sub_self] at hpos
    exact lt_irrefl 0 hpos
  have htraj_eq : ∀ n : ℕ,
      sensoryTraj B E (fun _ ↦ cutOffLp F hF s) n = sensoryTraj B E (fun _ ↦ s) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [ih, hE_eq s]
  have hupdate_eq : sensoryUpdate B E (cutOffLp F hF s) = sensoryUpdate B E s := by
    ext x
    simp [sensoryUpdate, hE_eq s]
  exact ⟨E, s, hμF, hs0, hcut_ne, hE_eq, hnot_det, htraj_eq, by rw [hupdate_eq]⟩

/-! ### 7. Counterexamples for `0 ≤ B 0`, Order-Responsiveness, and Forced Contractivity -/

private lemma isFDetectable_integralCLM_fin1 :
    IsFDetectable (Set.univ : Set (Fin 1))
      (MeasurableSet.of_discrete.nullMeasurableSet :
        NullMeasurableSet (Set.univ : Set (Fin 1))ᶜ Measure.count)
      (L1.integralCLM' ℝ : Lp ℝ 1 (Measure.count : Measure (Fin 1)) →L[ℝ] ℝ) := by
  let μ : Measure (Fin 1) := Measure.count
  let F : Set (Fin 1) := Set.univ
  let hF : NullMeasurableSet Fᶜ μ := (MeasurableSet.of_discrete).nullMeasurableSet
  let E : Lp ℝ 1 μ →L[ℝ] ℝ := L1.integralCLM' ℝ
  have hE_pos : ∀ ⦃u : Lp ℝ 1 μ⦄, 0 ≤ u → 0 ≤ E u := fun u hu ↦ by
    change 0 ≤ L1.integralCLM' ℝ u
    rw [← L1.integral_eq' ℝ, L1.integral_eq_integral]
    exact integral_nonneg_of_ae ((Lp.coeFn_nonneg u).mpr hu)
  refine isFDetectable_of_pos_injOn F hF E hE_pos fun u hu0 hune hEu ↦ hune (Lp.ext ?_)
  have hint0 : ∫ x : Fin 1, (u : Fin 1 → ℝ) x ∂μ = 0 := by
    change L1.integralCLM' ℝ u = 0 at hEu
    rwa [← L1.integral_eq' ℝ, L1.integral_eq_integral] at hEu
  exact ((integral_eq_zero_iff_of_nonneg_ae ((Lp.coeFn_nonneg u).mpr hu0)
    (L1.integrable_coeFn u)).mp hint0).trans (Lp.coeFn_zero ℝ 1 μ).symm

/-- Counterexample showing `0 ≤ B 0` cannot be omitted in `\label{thm:depletion}`: on
$(S, \mu) = (\mathrm{Fin}\, 1, \mathrm{count})$, $F = \mathrm{Set.univ}$, $H = \mathbb{R}$,
$E = \int$, $U = \mathrm{id}$, and $B(z) = z / 2 - 10$, every literal hypothesis of
`\label{thm:depletion}` and `\label{prop:minimal-strict}` holds, yet
$\Phi_{\mathrm{circ}}^{(\infty)}(0) = -20 < -19 = \Phi_{\mathrm{intact}}^{(\infty)}(0) < 0$,
reversing the norm inequality to $\|\Phi_{\mathrm{intact}}^{(\infty)}(0)\| <
\|\Phi_{\mathrm{circ}}^{(\infty)}(0)\|$. -/
theorem counterexample_depletion_without_nonneg_B0 :
    let μ : Measure (Fin 1) := Measure.count
    let F : Set (Fin 1) := Set.univ
    let hF : NullMeasurableSet Fᶜ μ := (MeasurableSet.of_discrete).nullMeasurableSet
    let E : Lp ℝ 1 μ →L[ℝ] ℝ := L1.integralCLM' ℝ
    let B : ℝ → ℝ := fun z ↦ z / 2 - 10
    ∃ s : Lp ℝ 1 μ,
      Monotone B ∧
      ContractingWith (1 / 2 : ℝ≥0) B ∧
      IsFDetectable F hF E ∧
      IsOrderReflecting (id : ℝ → ℝ) ∧
      IsOrderResponsive B (id : ℝ → ℝ) ∧
      0 ≤ s ∧
      cutOffLp F hF s ≠ s ∧
      omegaLimit (sensoryUpdate B E (cutOffLp F hF s)) 0 = -20 ∧
      omegaLimit (sensoryUpdate B E s) 0 = -19 ∧
      ‖omegaLimit (sensoryUpdate B E s) 0‖ <
        ‖omegaLimit (sensoryUpdate B E (cutOffLp F hF s)) 0‖ := by
  let μ : Measure (Fin 1) := Measure.count
  let F : Set (Fin 1) := Set.univ
  let hF : NullMeasurableSet Fᶜ μ := (MeasurableSet.of_discrete).nullMeasurableSet
  let E : Lp ℝ 1 μ →L[ℝ] ℝ := L1.integralCLM' ℝ
  let B : ℝ → ℝ := fun z ↦ z / 2 - 10
  have h1_mem : MemLp (fun _ : Fin 1 ↦ (1 : ℝ)) 1 μ :=
    (memLp_top_const (1 : ℝ)).mono_exponent le_top
  let s : Lp ℝ 1 μ := h1_mem.toLp (fun _ ↦ 1)
  have hs_coe : ∀ i : Fin 1, (s : Fin 1 → ℝ) i = 1 :=
    Measure.ae_count_iff.mp h1_mem.coeFn_toLp
  have hs0 : 0 ≤ s := by
    rw [← Lp.coeFn_nonneg]
    exact Measure.ae_count_iff.mpr fun i ↦ by rw [hs_coe i]; norm_num
  have hEs : E s = 1 := by
    change L1.integralCLM' ℝ s = 1
    rw [← L1.integral_eq' ℝ, L1.integral_eq_integral, integral_fintype (L1.integrable_coeFn s)]
    simp [s, μ]
  have hcut_zero : ∀ u : Lp ℝ 1 μ, cutOffLp F hF u = 0 := fun u ↦ Lp.ext <| by
    filter_upwards [cutOffLp_ae F hF u, Lp.coeFn_zero ℝ 1 μ] with x hcut hzero
    rw [hcut, hzero]
    simp [F]
  have hcut_ne : cutOffLp F hF s ≠ s := by
    rw [hcut_zero s]
    intro h0
    have h1 := hEs
    rw [← h0, map_zero] at h1
    norm_num at h1
  have hDet : IsFDetectable F hF E := isFDetectable_integralCLM_fin1
  have hU : IsOrderReflecting (id : ℝ → ℝ) := ⟨fun _ _ _ huv ↦ huv, fun _ _ _ huv ↦ huv⟩
  have hB_mono : Monotone B := fun a b hab ↦ by dsimp [B]; linarith
  have hKB : ContractingWith (1 / 2 : ℝ≥0) B := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    dsimp [B]
    rw [Real.dist_eq, Real.dist_eq]
    have hsub : (x / 2 - 10) - (y / 2 - 10) = (x - y) / 2 := by ring
    rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hResp : IsOrderResponsive B (id : ℝ → ℝ) :=
    ⟨fun x _ hw ↦ hB_mono (le_add_of_nonneg_right hw.le),
      fun x _ hw ↦ by dsimp [B]; linarith⟩
  have hlim_circ : omegaLimit (sensoryUpdate B E (cutOffLp F hF s)) 0 = -20 := by
    have hlc : IsLogicallyContractive (sensoryUpdate B E (cutOffLp F hF s)) := by
      refine ContractingWith.isLogicallyContractive
        ⟨hKB.1, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
      simpa [sensoryUpdate_apply] using
        hKB.dist_le_mul (x + E (cutOffLp F hF s)) (y + E (cutOffLp F hF s))
    obtain ⟨xStar, hx_spec, hx_uniq⟩ :=
      existsUnique_fixedPt_and_tendsto_of_isLogicallyContractive hlc
    have hfix : Function.IsFixedPt (sensoryUpdate B E (cutOffLp F hF s)) (-20) := by
      change B (-20 + E (cutOffLp F hF s)) = -20
      rw [hcut_zero s, map_zero, add_zero]
      dsimp [B]; norm_num
    rw [(hx_spec.2 0).2, hx_uniq (-20) ⟨hfix, fun _ ↦ ⟨tendsto_iterate_of_isLogicallyContractive
      hlc hfix _, omegaLimit_eq_of_isLogicallyContractive hlc hfix _⟩⟩]
  have hlim_int : omegaLimit (sensoryUpdate B E s) 0 = -19 := by
    have hlc : IsLogicallyContractive (sensoryUpdate B E s) := by
      refine ContractingWith.isLogicallyContractive
        ⟨hKB.1, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
      simpa [sensoryUpdate_apply] using hKB.dist_le_mul (x + E s) (y + E s)
    obtain ⟨xStar, hx_spec, hx_uniq⟩ :=
      existsUnique_fixedPt_and_tendsto_of_isLogicallyContractive hlc
    have hfix : Function.IsFixedPt (sensoryUpdate B E s) (-19) := by
      change B (-19 + E s) = -19
      rw [hEs]
      dsimp [B]; norm_num
    rw [(hx_spec.2 0).2, hx_uniq (-19) ⟨hfix, fun _ ↦ ⟨tendsto_iterate_of_isLogicallyContractive
      hlc hfix _, omegaLimit_eq_of_isLogicallyContractive hlc hfix _⟩⟩]
  have hnorm_rev : ‖omegaLimit (sensoryUpdate B E s) 0‖ <
      ‖omegaLimit (sensoryUpdate B E (cutOffLp F hF s)) 0‖ := by
    rw [hlim_int, hlim_circ]
    norm_num
  exact ⟨s, hB_mono, hKB, hDet, hU, hResp, hs0, hcut_ne, hlim_circ, hlim_int, hnorm_rev⟩

/-- Counterexample showing `IsOrderResponsive B U` cannot be omitted in `\label{thm:depletion}`:
for $B \equiv 0$ on $\mathbb{R}$, $B$ is monotone, $1$-Lipschitz, globally logically contractive,
and satisfies $0 \le B(0)$, yet $\Phi_{\mathrm{circ}}^{(\infty)}(0) = 0 =
\Phi_{\mathrm{intact}}^{(\infty)}(0)$, so strict depletion fails. -/
theorem counterexample_depletion_without_orderResponsive :
    let μ : Measure (Fin 1) := Measure.count
    let F : Set (Fin 1) := Set.univ
    let hF : NullMeasurableSet Fᶜ μ := (MeasurableSet.of_discrete).nullMeasurableSet
    let E : Lp ℝ 1 μ →L[ℝ] ℝ := L1.integralCLM' ℝ
    let B : ℝ → ℝ := fun _ ↦ 0
    ∃ s : Lp ℝ 1 μ,
      Monotone B ∧
      0 ≤ B 0 ∧
      ContractingWith (1 / 2 : ℝ≥0) B ∧
      IsFDetectable F hF E ∧
      IsOrderReflecting (id : ℝ → ℝ) ∧
      ¬ IsOrderResponsive B (id : ℝ → ℝ) ∧
      0 ≤ s ∧
      cutOffLp F hF s ≠ s ∧
      omegaLimit (sensoryUpdate B E (cutOffLp F hF s)) 0 = 0 ∧
      omegaLimit (sensoryUpdate B E s) 0 = 0 := by
  let μ : Measure (Fin 1) := Measure.count
  let F : Set (Fin 1) := Set.univ
  let hF : NullMeasurableSet Fᶜ μ := (MeasurableSet.of_discrete).nullMeasurableSet
  let E : Lp ℝ 1 μ →L[ℝ] ℝ := L1.integralCLM' ℝ
  let B : ℝ → ℝ := fun _ ↦ 0
  have h1_mem : MemLp (fun _ : Fin 1 ↦ (1 : ℝ)) 1 μ :=
    (memLp_top_const (1 : ℝ)).mono_exponent le_top
  let s : Lp ℝ 1 μ := h1_mem.toLp (fun _ ↦ 1)
  have hs_coe : ∀ i : Fin 1, (s : Fin 1 → ℝ) i = 1 :=
    Measure.ae_count_iff.mp h1_mem.coeFn_toLp
  have hs0 : 0 ≤ s := by
    rw [← Lp.coeFn_nonneg]
    exact Measure.ae_count_iff.mpr fun i ↦ by rw [hs_coe i]; norm_num
  have hcut_ne : cutOffLp F hF s ≠ s := by
    intro heq
    have h1 := Measure.ae_count_iff.mp (Lp.ext_iff.mp heq) 0
    have hc := Measure.ae_count_iff.mp (cutOffLp_ae F hF s) 0
    rw [hc, hs_coe 0] at h1
    simp [F] at h1
  have hDet : IsFDetectable F hF E := isFDetectable_integralCLM_fin1
  have hU : IsOrderReflecting (id : ℝ → ℝ) := ⟨fun _ _ _ huv ↦ huv, fun _ _ _ huv ↦ huv⟩
  have hKB : ContractingWith (1 / 2 : ℝ≥0) B := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    simp only [B, dist_self]
    positivity
  have hnot_resp : ¬ IsOrderResponsive B (id : ℝ → ℝ) := fun h ↦ by
    have hlt := h.2 0 zero_lt_one
    simp [B] at hlt
  have hlim0 : ∀ u : Lp ℝ 1 μ, omegaLimit (sensoryUpdate B E u) 0 = 0 := fun u ↦ by
    refine omegaLimit_eq (tendsto_const_nhds.congr fun n ↦ ?_)
    cases n <;> simp [sensoryUpdate, B, Function.iterate_succ_apply']
  exact ⟨s, monotone_const, le_rfl, hKB, hDet, hU, hnot_resp, hs0, hcut_ne,
    hlim0 (cutOffLp F hF s), hlim0 s⟩

/-- Counterexample showing global logical contractivity of unforced $B$ does not imply logical
contractivity of the forced update $x \mapsto B(x + E(s))$: the piecewise linear map
$B(x) = x / 9$ ($x \le 9$), $x - 8$ ($9 < x \le 10$), $2$ ($x > 10$) on $\mathbb{R}$ is monotone,
$1$-Lipschitz, satisfies $0 \le B(0)$, and has $B^{[2]}$ a $1 / 9$-contraction (hence
`IsLogicallyContractive B`), yet $x \mapsto B(x + 8)$ fixes every $x \in [1, 2]$ and fails
`IsLogicallyContractive`. -/
theorem counterexample_globalLogicalContraction_not_shiftInvariant :
    let B : ℝ → ℝ := fun x ↦ if x ≤ 9 then x / 9 else if x ≤ 10 then x - 8 else 2
    let μ : Measure (Fin 1) := Measure.count
    let E : Lp ℝ 1 μ →L[ℝ] ℝ := L1.integralCLM' ℝ
    Monotone B ∧
    LipschitzWith 1 B ∧
    0 ≤ B 0 ∧
    IsLogicallyContractive B ∧
    ∃ s : Lp ℝ 1 μ,
      0 ≤ s ∧
      ¬ IsLogicallyContractive (sensoryUpdate B E s) ∧
      Function.IsFixedPt (sensoryUpdate B E s) 1 ∧
      Function.IsFixedPt (sensoryUpdate B E s) 2 := by
  let B : ℝ → ℝ := fun x ↦ if x ≤ 9 then x / 9 else if x ≤ 10 then x - 8 else 2
  have hB_le_two : ∀ x : ℝ, B x ≤ 2 := fun x ↦ by
    dsimp [B]
    split_ifs <;> linarith
  have hB_mono : Monotone B := fun x y hxy ↦ by
    dsimp [B]
    split_ifs <;> linarith
  have hB_lip : LipschitzWith 1 B := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_le]
    have h1 : B x - B y ≤ |x - y| := by
      dsimp [B]
      split_ifs <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
    have h2 : -|x - y| ≤ B x - B y := by
      dsimp [B]
      split_ifs <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
    exact ⟨h2, h1⟩
  have hB2_eq : ∀ x : ℝ, B (B x) = B x / 9 := fun x ↦ by
    have hle9 : B x ≤ 9 := (hB_le_two x).trans (by norm_num)
    change (if B x ≤ 9 then B x / 9 else if B x ≤ 10 then B x - 8 else 2) = B x / 9
    simp [hle9]
  have hB2_contr : ContractingWith (1 / 9 : ℝ≥0) (B^[2]) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hB2_eq]
    rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 9), NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    have hlip := hB_lip.dist_le_mul x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hlip
    linarith
  have hB_log : IsLogicallyContractive B := by
    refine ⟨fun k ↦ 2 * (k + 1), fun k ↦ (1 / 9 : ℝ) ^ (k + 1),
      fun a b hab ↦ by dsimp only; omega,
      fun k ↦ ⟨by positivity, pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero k)⟩,
      fun k x y ↦ ?_, ?_⟩
    · have hpow := dist_iterate_le_pow_mul_of_dist_le_mul (1 / 9 : ℝ≥0).coe_nonneg
        hB2_contr.dist_le_mul (k + 1) x y
      have hiter : (B^[2])^[k + 1] = B^[2 * (k + 1)] := by
        rw [← Function.iterate_mul]
      rw [hiter] at hpow
      simpa [NNReal.coe_pow] using hpow
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 9) (by norm_num))
        (fun K ↦ Finset.prod_nonneg fun _ _ ↦ by positivity) fun K ↦ ?_
      cases K with
      | zero => simp
      | succ K =>
        rw [Finset.prod_range_succ]
        refine mul_le_of_le_one_left (by positivity) ?_
        exact Finset.prod_le_one₀ (fun _ _ ↦ by positivity)
          fun _ _ ↦ pow_le_one₀ (by norm_num) (by norm_num)
  let μ : Measure (Fin 1) := Measure.count
  let E : Lp ℝ 1 μ →L[ℝ] ℝ := L1.integralCLM' ℝ
  have h8_mem : MemLp (fun _ : Fin 1 ↦ (8 : ℝ)) 1 μ :=
    (memLp_top_const (8 : ℝ)).mono_exponent le_top
  let s : Lp ℝ 1 μ := h8_mem.toLp (fun _ ↦ 8)
  have hs_coe : ∀ i : Fin 1, (s : Fin 1 → ℝ) i = 8 :=
    Measure.ae_count_iff.mp h8_mem.coeFn_toLp
  have hs0 : 0 ≤ s := by
    rw [← Lp.coeFn_nonneg]
    exact Measure.ae_count_iff.mpr fun i ↦ by rw [hs_coe i]; norm_num
  have hEs : E s = 8 := by
    change L1.integralCLM' ℝ s = 8
    rw [← L1.integral_eq' ℝ, L1.integral_eq_integral, integral_fintype (L1.integrable_coeFn s)]
    simp [s, μ]
  have hfix1 : Function.IsFixedPt (sensoryUpdate B E s) 1 := by
    change B (1 + E s) = 1
    rw [hEs]
    dsimp [B]
    norm_num
  have hfix2 : Function.IsFixedPt (sensoryUpdate B E s) 2 := by
    change B (2 + E s) = 2
    rw [hEs]
    dsimp [B]
    norm_num
  have hnot_log : ¬ IsLogicallyContractive (sensoryUpdate B E s) := by
    rintro ⟨n, lam, _, hlam, hdist, _⟩
    have hd0 := hdist 0 1 2
    rw [(hfix1.iterate (n 0)).eq, (hfix2.iterate (n 0)).eq] at hd0
    rw [Real.dist_eq] at hd0
    have h12 : |(1 : ℝ) - 2| = 1 := by norm_num
    rw [h12, mul_one] at hd0
    linarith [(hlam 0).2]
  exact ⟨hB_mono, hB_lip, by dsimp [B]; norm_num, hB_log, s, hs0, hnot_log, hfix1, hfix2⟩

end OrderNotions

end Papers.arxiv_2508_10650
