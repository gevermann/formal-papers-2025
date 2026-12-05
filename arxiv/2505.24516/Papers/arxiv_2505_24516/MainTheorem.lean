/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo M. de Carvalho-Neto, Cícero L.
   Frota, Pedro G. P. Torelli, "A General Version of Carathéodory's Existence and Uniqueness
   Theorem", arXiv:2505.24516 (v1), https://arxiv.org/abs/2505.24516v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.ProjIcc
public import Papers.arxiv_2505_24516.ClassicalCaratheodory
public import Papers.arxiv_2505_24516.IteratedIntegral
public import Papers.arxiv_2505_24516.VolterraFormulation

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Volterra Contraction Tower and Repaired Main Existence–Uniqueness Theorem

Constructs the bundled Volterra operator on `C(Icc 0 T, EuclideanSpace ℝ (Fin n))`, proves the
coordinatewise, rescaled-kernel, Euclidean-norm, and iterated weighted Riemann–Liouville
contraction estimates, establishes the repaired existence and uniqueness theorems for multi-order
Caputo fractional Carathéodory Cauchy problems under standard Lean axioms, and exhibits a concrete
two-dimensional distinct-order nonlinear discontinuous-in-time joint non-vacuity witness.

## Main declarations

- `Papers.arxiv_2505_24516.continuousOn_volterraOperator`,
  `Papers.arxiv_2505_24516.volterraContinuousMap`: continuity of the Volterra integral operator
  on `[0, T]` and induced self-map of `C(Icc 0 T, EuclideanSpace ℝ (Fin n))`.
- `Papers.arxiv_2505_24516.minOrder`, `Papers.arxiv_2505_24516.volterraScaleConst`: minimum
  fractional differentiation order `α₀ = min_j α_j` and kernel rescaling constant `M`.
- `Papers.arxiv_2505_24516.abs_volterraOperator_sub_apply_le`,
  `Papers.arxiv_2505_24516.kernel_rpow_le_scale_minOrder`,
  `Papers.arxiv_2505_24516.abs_volterraOperator_sub_apply_le_minOrder`,
  `Papers.arxiv_2505_24516.norm_volterraOperator_sub_le`,
  `Papers.arxiv_2505_24516.norm_iterate_volterraContinuousMap_sub_le`: pointwise coordinatewise,
  kernel-rescaled, Euclidean-norm, and `m`-fold iterate Volterra contraction bounds.
- `Papers.arxiv_2505_24516.exists_iterate_contractingWith_volterraContinuousMap`,
  `Papers.arxiv_2505_24516.existsUnique_fixedPoint_of_iterate_contractingWith`: contraction of a
  positive iterate of `volterraContinuousMap` and Banach's fixed-point theorem for a positive
  iterate.
- `Papers.arxiv_2505_24516.existsUnique_fractionalCauchySolution`,
  `Papers.arxiv_2505_24516.existsUnique_fractionalCauchySolution_of_lipschitzLp`,
  `Papers.arxiv_2505_24516.existsUnique_fractionalCauchySolution_of_forall_eq_one`,
  `Papers.arxiv_2505_24516.existsUnique_fractionalCauchySolution_repaired`: global existence and
  `[0, T]`-uniqueness for multi-order Caputo fractional Carathéodory systems.
- `Papers.arxiv_2505_24516.joint_nonvacuity_two_dim_distinct_orders`: concrete `n = 2`
  distinct-order (`α = ![1 / 2, 3 / 4]`) nonlinear discontinuous-in-time system jointly inhabiting
  all hypotheses and conclusions of the repaired main theorem.

## Source correspondence

- `Fract_Carath10.tex` (`arXiv:2505.24516v1`):
  - Section 3 Theorem `\ref{202504011725}` statement (L463–465):
    `existsUnique_fractionalCauchySolution`,
    `existsUnique_fractionalCauchySolution_of_lipschitzLp`,
    `existsUnique_fractionalCauchySolution_of_forall_eq_one`,
    `existsUnique_fractionalCauchySolution_repaired`.
  - Section 3 Theorem `\ref{202504011725}` proof, Volterra operator `\eqref{202505061854}` on
    `C([0, T]; ℝ^n)` (L467–497): `continuousOn_volterraOperator`, `volterraContinuousMap`.
  - Section 3 Theorem `\ref{202504011725}` proof, minimum order `α₀`, scale constant `M`,
    coordinatewise estimate `\eqref{202504282018}`, kernel rescaling, Euclidean norm bound,
    iterated bound, and Banach fixed-point step (L499–558): `minOrder`, `volterraScaleConst`,
    `abs_volterraOperator_sub_apply_le`, `kernel_rpow_le_scale_minOrder`,
    `abs_volterraOperator_sub_apply_le_minOrder`, `norm_volterraOperator_sub_le`,
    `norm_iterate_volterraContinuousMap_sub_le`,
    `exists_iterate_contractingWith_volterraContinuousMap`,
    `existsUnique_fixedPoint_of_iterate_contractingWith`.

## Formalization Notes

In `Fract_Carath10.tex` (L463–465, L557), the proof of Theorem `\ref{202504011725}` invokes Lemma
`\ref{lemaint}` for `M ℓ(t)` with order `ρ = α₀ = min_j α_j`, which requires `ℓ ∈ L^q(0, T)` for
some `q > 1 / α₀` rather than merely `(C_2)` (`ℓ ∈ L^1(0, T)`) whenever some `α_j < 1`. In the
all-classical case `∀ j, α_j = 1`, literal `IsLpCaratheodory` (`ℓ ∈ L^1(0, T)`) suffices without
extra integrability on `ℓ`. Both regimes are unified in
`existsUnique_fractionalCauchySolution_repaired`; see `README.md#formalization-notes` and
`Counterexamples.lean`.
-/

public section

namespace Papers.arxiv_2505_24516

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Volterra Operator on `C(Icc 0 T, EuclideanSpace ℝ (Fin n))` -/

section VolterraContinuousMap

private lemma memLp_of_continuousOn_Icc {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {g : ℝ → E} (q : ℝ≥0∞) (hg : ContinuousOn g (Icc 0 T)) :
    MemLp g q (volume.restrict (Ioo 0 T)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine (memLp_top_of_bound ((hg.mono Ioo_subset_Icc_self).aestronglyMeasurable
    measurableSet_Ioo) C ?_).mono_exponent le_top
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hC t (Ioo_subset_Icc_self ht)

private lemma continuousOn_toLp_iff {n : ℕ} {s : Set ℝ} {F : Fin n → ℝ → ℝ} :
    ContinuousOn (fun t ↦ WithLp.toLp 2 fun j ↦ F j t) s ↔ ∀ j, ContinuousOn (F j) s :=
  ⟨fun h j ↦ (EuclideanSpace.proj j).continuous.comp_continuousOn h, fun h ↦
    (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp_continuousOn (continuousOn_pi.mpr h)⟩

private lemma memLp_coord_of_memLp {n : ℕ} {p : ℝ≥0∞} {μ : Measure ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin n)} (hg : MemLp g p μ) (j : Fin n) :
    MemLp (fun t ↦ g t j) p μ := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
  exact (hg.norm.const_mul ‖L‖).mono' (L.continuous.comp_aestronglyMeasurable
    hg.aestronglyMeasurable) (Filter.Eventually.of_forall fun t ↦ L.le_opNorm (g t))

private lemma volterraOperator_congr_eqOn_Ioo {n : ℕ} {T : ℝ} {α : Fin n → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {ξ : EuclideanSpace ℝ (Fin n)} {φ ψ : ℝ → EuclideanSpace ℝ (Fin n)}
    (heq : EqOn φ ψ (Ioo 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    volterraOperator α f ξ φ t = volterraOperator α f ξ ψ t := by
  ext j; simp only [volterraOperator_apply]; congr 1
  exact riemannLiouvilleIntegral_congr fun s hs ↦ by rw [heq ⟨hs.1, hs.2.trans_le ht.2⟩]

/-- Under Carathéodory regularity and the $L^p$ affine growth condition with `α j ∈ (0, 1]` and
`1 / α j < p`, the Volterra integral operator maps functions continuous on `[0, T]` to functions
continuous on `[0, T]`. -/
theorem continuousOn_volterraOperator {n : ℕ} {T p : ℝ} {α : Fin n → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hT : 0 ≤ T) (hα : ∀ j, α j ∈ Ioc 0 1) (hp : ∀ j, 1 / α j < p)
    (hf_car : IsCaratheodory T f) (hf_gr : SatisfiesGrowthLp (ENNReal.ofReal p) T f)
    (ξ : EuclideanSpace ℝ (Fin n))
    {φ : ℝ → EuclideanSpace ℝ (Fin n)} (hφ : ContinuousOn φ (Icc 0 T)) :
    ContinuousOn (volterraOperator α f ξ φ) (Icc 0 T) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases eq_or_lt_of_le hT with rfl | _
    · rw [Icc_self]; exact continuousOn_singleton _ _
    · rw [show volterraOperator α f ξ φ = fun _ ↦ 0 from funext fun _ ↦ Subsingleton.elim _ _]
      exact continuousOn_const
  · have hp0 : 0 < p := (one_div_pos.mpr (hα ⟨0, hn⟩).1).trans (hp ⟨0, hn⟩)
    have hnem_lp : MemLp (fun s ↦ f (φ s) s) (ENNReal.ofReal p) (volume.restrict (Ioo 0 T)) := by
      have hlp := nemytskii_memLp_of_isCaratheodory_growth hf_car hf_gr
        (memLp_of_continuousOn_Icc (ENNReal.ofReal p) hφ)
      rwa [funext (nemytskii_apply f φ)] at hlp
    rw [funext (volterraOperator_def α f ξ φ), continuousOn_toLp_iff]
    exact fun j ↦ continuousOn_const.add (continuousOn_riemannLiouvilleIntegral_of_memLp_Ioc
      (hα j) ((ENNReal.ofReal_lt_ofReal_iff hp0).mpr (hp j)) hT (memLp_coord_of_memLp hnem_lp j))

/-- Bundled Volterra integral operator on the Banach space
`C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))`. -/
noncomputable def volterraContinuousMap {n : ℕ} {T p : ℝ} {α : Fin n → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hT : 0 ≤ T) (hα : ∀ j, α j ∈ Ioc 0 1) (hp : ∀ j, 1 / α j < p)
    (hf_car : IsCaratheodory T f) (hf_gr : SatisfiesGrowthLp (ENNReal.ofReal p) T f)
    (ξ : EuclideanSpace ℝ (Fin n)) (φ : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))) :
    C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n)) where
  toFun t := volterraOperator α f ξ (fun s ↦ φ (projIcc 0 T hT s)) t
  continuous_toFun :=
    (continuousOn_volterraOperator hT hα hp hf_car hf_gr ξ
      (φ.continuous.comp continuous_projIcc).continuousOn).comp_continuous
      continuous_subtype_val Subtype.prop

/-- Definitional unfolding of `volterraContinuousMap`. -/
theorem volterraContinuousMap_def {n : ℕ} {T p : ℝ} {α : Fin n → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hT : 0 ≤ T) (hα : ∀ j, α j ∈ Ioc 0 1) (hp : ∀ j, 1 / α j < p)
    (hf_car : IsCaratheodory T f) (hf_gr : SatisfiesGrowthLp (ENNReal.ofReal p) T f)
    (ξ : EuclideanSpace ℝ (Fin n)) (φ : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))) :
    volterraContinuousMap hT hα hp hf_car hf_gr ξ φ =
      ⟨fun t : Icc (0 : ℝ) T ↦ volterraOperator α f ξ (fun s ↦ φ (projIcc 0 T hT s)) t,
        (continuousOn_volterraOperator hT hα hp hf_car hf_gr ξ
          (φ.continuous.comp continuous_projIcc).continuousOn).comp_continuous
          continuous_subtype_val Subtype.prop⟩ := by rfl

/-- Pointwise evaluation of `volterraContinuousMap` on `Icc 0 T`. -/
@[simp]
theorem volterraContinuousMap_apply {n : ℕ} {T p : ℝ} {α : Fin n → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hT : 0 ≤ T) (hα : ∀ j, α j ∈ Ioc 0 1) (hp : ∀ j, 1 / α j < p)
    (hf_car : IsCaratheodory T f) (hf_gr : SatisfiesGrowthLp (ENNReal.ofReal p) T f)
    (ξ : EuclideanSpace ℝ (Fin n)) (φ : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n)))
    (t : Icc (0 : ℝ) T) :
    volterraContinuousMap hT hα hp hf_car hf_gr ξ φ t =
      volterraOperator α f ξ (fun s ↦ φ (projIcc 0 T hT s)) t := by rfl

end VolterraContinuousMap

/-! ### Minimum Order, Scale Constant, and Iterated Contraction Estimates -/

section ContractionEstimates

/-- Minimum fractional differentiation order `α₀ = min_{j} α_j` for `0 < n`. -/
noncomputable def minOrder {n : ℕ} (hn : 0 < n) (α : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ α

/-- Definitional unfolding of `minOrder`. -/
theorem minOrder_def {n : ℕ} (hn : 0 < n) (α : Fin n → ℝ) :
    minOrder hn α = Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ α := by rfl

/-- `minOrder hn α` bounds every coordinate order `α j` from below. -/
theorem minOrder_le {n : ℕ} (hn : 0 < n) (α : Fin n → ℝ) (j : Fin n) :
    minOrder hn α ≤ α j :=
  Finset.inf'_le α (Finset.mem_univ j)

/-- `minOrder hn α` is attained at some coordinate index `j₀ : Fin n`. -/
theorem exists_eq_minOrder {n : ℕ} (hn : 0 < n) (α : Fin n → ℝ) :
    ∃ j₀ : Fin n, α j₀ = minOrder hn α := by
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ α
  exact ⟨j₀, hj₀.symm⟩

/-- If every `α j` lies in `(0, 1]`, then `minOrder hn α` also lies in `(0, 1]`. -/
theorem minOrder_mem_Ioc {n : ℕ} (hn : 0 < n) {α : Fin n → ℝ} (hα : ∀ j, α j ∈ Ioc 0 1) :
    minOrder hn α ∈ Ioc 0 1 := by
  obtain ⟨j₀, hj₀⟩ := exists_eq_minOrder hn α; exact hj₀ ▸ hα j₀

/-- If `ENNReal.ofReal (1 / α j) < q` for all `j`, then `ENNReal.ofReal (1 / minOrder hn α) < q`.
-/
theorem ennreal_one_div_minOrder_lt {n : ℕ} (hn : 0 < n) {α : Fin n → ℝ} {q : ℝ≥0∞}
    (hq : ∀ j, ENNReal.ofReal (1 / α j) < q) :
    ENNReal.ofReal (1 / minOrder hn α) < q := by
  obtain ⟨j₀, hj₀⟩ := exists_eq_minOrder hn α; exact hj₀ ▸ hq j₀

/-- Kernel rescaling constant `M = ∑_{j=1}^n T^{α_j - α_0} Γ(α_0) / Γ(α_j)` comparing multi-order
Riemann–Liouville kernels against `α_0 = minOrder hn α`. -/
noncomputable def volterraScaleConst {n : ℕ} (hn : 0 < n) (T : ℝ) (α : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, T ^ (α j - minOrder hn α) * Real.Gamma (minOrder hn α) / Real.Gamma (α j)

/-- Definitional unfolding of `volterraScaleConst`. -/
theorem volterraScaleConst_def {n : ℕ} (hn : 0 < n) (T : ℝ) (α : Fin n → ℝ) :
    volterraScaleConst hn T α =
      ∑ j : Fin n,
        T ^ (α j - minOrder hn α) * Real.Gamma (minOrder hn α) / Real.Gamma (α j) := by rfl

/-- Nonnegativity of `volterraScaleConst` when `0 ≤ T` and `α j ∈ (0, 1]`. -/
theorem volterraScaleConst_nonneg {n : ℕ} (hn : 0 < n) {T : ℝ} (hT : 0 ≤ T) {α : Fin n → ℝ}
    (hα : ∀ j, α j ∈ Ioc 0 1) : 0 ≤ volterraScaleConst hn T α :=
  Finset.sum_nonneg fun j _ ↦ div_nonneg
    (mul_nonneg (Real.rpow_nonneg hT _) (Real.Gamma_pos_of_pos (minOrder_mem_Ioc hn hα).1).le)
    (Real.Gamma_pos_of_pos (hα j).1).le

/-- Strict positivity of `volterraScaleConst` when `0 < T` and `α j ∈ (0, 1]`. -/
theorem volterraScaleConst_pos {n : ℕ} (hn : 0 < n) {T : ℝ} (hT : 0 < T) {α : Fin n → ℝ}
    (hα : ∀ j, α j ∈ Ioc 0 1) : 0 < volterraScaleConst hn T α :=
  Finset.sum_pos (fun j _ ↦ div_pos
    (mul_pos (Real.rpow_pos_of_pos hT _) (Real.Gamma_pos_of_pos (minOrder_mem_Ioc hn hα).1))
    (Real.Gamma_pos_of_pos (hα j).1)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

private lemma norm_euclideanSpace_le_sum_abs {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ≤ ∑ j : Fin n, |v j| := by
  have hv : v = ∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  refine (congr_arg norm hv).le.trans ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦
    ?_))
  rw [norm_smul, Real.norm_eq_abs, (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 j,
    mul_one]

/-- Coordinatewise Volterra difference estimate: for continuous `φ, ψ` on `[0, T]` and an `L^q`
Lipschitz weight `k` with `q > 1 / α j`, `|volterraOperator α f ξ φ t j - volterraOperator α f ξ ψ
t j|` is bounded by `I_{0^+}^{α j} (s ↦ k s * ‖φ s - ψ s‖) t` on `[0, T]`. -/
theorem abs_volterraOperator_sub_apply_le {n : ℕ} {T p : ℝ} {q : ℝ≥0∞} {α : Fin n → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℝ → ℝ}
    (hT : 0 ≤ T) (hα : ∀ j, α j ∈ Ioc 0 1) (hp : ∀ j, 1 / α j < p)
    (hf_car : IsCaratheodory T f) (hf_gr : SatisfiesGrowthLp (ENNReal.ofReal p) T f)
    (hq : ∀ j, ENNReal.ofReal (1 / α j) < q) (hk_lp : MemLp k q (volume.restrict (Ioo 0 T)))
    (hk_lip : ∀ᵐ s ∂volume.restrict (Ioo 0 T), ∀ x y, ‖f x s - f y s‖ ≤ k s * ‖x - y‖)
    (ξ : EuclideanSpace ℝ (Fin n)) {φ ψ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hφ : ContinuousOn φ (Icc 0 T)) (hψ : ContinuousOn ψ (Icc 0 T)) (j : Fin n) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    |volterraOperator α f ξ φ t j - volterraOperator α f ξ ψ t j| ≤
      riemannLiouvilleIntegral (α j) 0 (fun s ↦ k s * ‖φ s - ψ s‖) t := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp
  · have hp1 : 1 < p := (one_le_one_div (hα j).1 (hα j).2).trans_lt (hp j)
    have hαp : 1 / p < α j := (one_div_lt (zero_lt_one.trans hp1) (hα j).1).mpr (hp j)
    have hcoord_rl : ∀ {u : ℝ → EuclideanSpace ℝ (Fin n)}, ContinuousOn u (Icc 0 T) →
        RiemannLiouvilleIntegrable (α j) 0 (fun s ↦ f (u s) s j) t := fun {u} hu ↦ by
      have hlp := nemytskii_memLp_of_isCaratheodory_growth hf_car hf_gr
        (memLp_of_continuousOn_Icc _ hu)
      rw [funext (nemytskii_apply f u)] at hlp
      exact riemannLiouvilleIntegrable_of_memLp hp1 hαp (memLp_coord_of_memLp hlp j) ht
    have hg₁_rl := hcoord_rl hφ
    have hg₂_rl := hcoord_rl hψ
    have hw_rl := riemannLiouvilleIntegrable_of_memLp_Ioc (hα j) (hq j) hT
      (memLp_mul_of_continuousOn hk_lp (hφ.sub hψ).norm) ht
    rw [volterraOperator_apply, volterraOperator_apply, add_sub_add_left_eq_sub,
      ← riemannLiouvilleIntegral_sub hg₁_rl hg₂_rl, riemannLiouvilleIntegral_def,
      riemannLiouvilleIntegral_def]
    have hGj : 0 < Real.Gamma (α j) := Real.Gamma_pos_of_pos (hα j).1
    have hlip_t := ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl) hk_lip
    refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
      (integral_mono_ae (riemannLiouvilleIntegrable_iff.mp (hg₁_rl.sub hg₂_rl)).norm
        (riemannLiouvilleIntegrable_iff.mp hw_rl) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hlip_t] with s hs hlip_s
    have hker_nn : 0 ≤ (t - s) ^ (α j - 1) / Real.Gamma (α j) :=
      div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) hGj.le
    rw [norm_smul, Real.norm_of_nonneg hker_nn, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le (f (φ s) s - f (ψ s) s) j).trans
      (hlip_s (φ s) (ψ s))) hker_nn

/-- Pointwise fractional kernel rescaling inequality on `0 < s < t ≤ T`:
`(t - s) ^ (α j - 1) ≤ T ^ (α j - minOrder hn α) * (t - s) ^ (minOrder hn α - 1)`. -/
theorem kernel_rpow_le_scale_minOrder {n : ℕ} (hn : 0 < n) (α : Fin n → ℝ) (j : Fin n)
    {s t T : ℝ} (hs : s ∈ Ioo 0 t) (ht : t ∈ Icc 0 T) :
    (t - s) ^ (α j - 1) ≤ T ^ (α j - minOrder hn α) * (t - s) ^ (minOrder hn α - 1) := by
  have hts : 0 < t - s := sub_pos.mpr hs.2
  calc (t - s) ^ (α j - 1)
      = (t - s) ^ ((α j - minOrder hn α) + (minOrder hn α - 1)) := by ring_nf
    _ = (t - s) ^ (α j - minOrder hn α) * (t - s) ^ (minOrder hn α - 1) := Real.rpow_add hts _ _
    _ ≤ T ^ (α j - minOrder hn α) * (t - s) ^ (minOrder hn α - 1) :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hts.le (by linarith [hs.1, ht.2])
            (sub_nonneg.mpr (minOrder_le hn α j)))
          (Real.rpow_nonneg hts.le _)

private lemma riemannLiouvilleIntegral_le_scale_minOrder {n : ℕ} (hn : 0 < n) {T : ℝ} {q : ℝ≥0∞}
    {α : Fin n → ℝ} {w : ℝ → ℝ} (hT : 0 ≤ T) (hα : ∀ j, α j ∈ Ioc 0 1)
    (hq : ∀ j, ENNReal.ofReal (1 / α j) < q) (hw_lp : MemLp w q (volume.restrict (Ioo 0 T)))
    (hw_nn : ∀ᵐ s ∂volume.restrict (Ioo 0 T), 0 ≤ w s) (j : Fin n) {t : ℝ} (ht : t ∈ Icc 0 T) :
    riemannLiouvilleIntegral (α j) 0 w t ≤
      (T ^ (α j - minOrder hn α) * Real.Gamma (minOrder hn α) / Real.Gamma (α j)) *
        riemannLiouvilleIntegral (minOrder hn α) 0 w t := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp
  · let α₀ := minOrder hn α
    have hα₀ : α₀ ∈ Ioc 0 1 := minOrder_mem_Ioc hn hα
    have hrlⱼ := riemannLiouvilleIntegrable_iff.mp
      (riemannLiouvilleIntegrable_of_memLp_Ioc (hα j) (hq j) hT hw_lp ht)
    have hrl₀ := riemannLiouvilleIntegrable_iff.mp
      (riemannLiouvilleIntegrable_of_memLp_Ioc hα₀ (ennreal_one_div_minOrder_lt hn hq) hT hw_lp ht)
    let c : ℝ := T ^ (α j - α₀) * Real.Gamma α₀ / Real.Gamma (α j)
    have hG₀ : 0 < Real.Gamma α₀ := Real.Gamma_pos_of_pos hα₀.1
    have hGⱼ : 0 < Real.Gamma (α j) := Real.Gamma_pos_of_pos (hα j).1
    have hw_t := ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl) hw_nn
    rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← integral_const_mul]
    refine integral_mono_ae hrlⱼ (hrl₀.const_mul c) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hw_t] with s hs hws
    simp only [smul_eq_mul]
    have hker := kernel_rpow_le_scale_minOrder hn α j hs ht
    calc (t - s) ^ (α j - 1) / Real.Gamma (α j) * w s
        ≤ (T ^ (α j - α₀) * (t - s) ^ (α₀ - 1)) / Real.Gamma (α j) * w s :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hker hGⱼ.le) hws
      _ = c * ((t - s) ^ (α₀ - 1) / Real.Gamma α₀ * w s) := by
          dsimp only [c]; field_simp [hG₀.ne', hGⱼ.ne']

/-- Rescaled coordinatewise Volterra difference estimate against the minimum order
`minOrder hn α`. -/
theorem abs_volterraOperator_sub_apply_le_minOrder {n : ℕ} (hn : 0 < n) {T p : ℝ} {q : ℝ≥0∞}
    {α : Fin n → ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℝ → ℝ}
    (hT : 0 ≤ T) (hα : ∀ j, α j ∈ Ioc 0 1) (hp : ∀ j, 1 / α j < p)
    (hf_car : IsCaratheodory T f) (hf_gr : SatisfiesGrowthLp (ENNReal.ofReal p) T f)
    (hq : ∀ j, ENNReal.ofReal (1 / α j) < q)
    (hk_lp : MemLp k q (volume.restrict (Ioo 0 T))) (hk_nn : ∀ s, 0 ≤ k s)
    (hk_lip : ∀ᵐ s ∂volume.restrict (Ioo 0 T), ∀ x y, ‖f x s - f y s‖ ≤ k s * ‖x - y‖)
    (ξ : EuclideanSpace ℝ (Fin n)) {φ ψ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hφ : ContinuousOn φ (Icc 0 T)) (hψ : ContinuousOn ψ (Icc 0 T)) (j : Fin n) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    |volterraOperator α f ξ φ t j - volterraOperator α f ξ ψ t j| ≤
      (T ^ (α j - minOrder hn α) * Real.Gamma (minOrder hn α) / Real.Gamma (α j)) *
        riemannLiouvilleIntegral (minOrder hn α) 0 (fun s ↦ k s * ‖φ s - ψ s‖) t :=
  (abs_volterraOperator_sub_apply_le hT hα hp hf_car hf_gr hq hk_lp hk_lip ξ hφ hψ j ht).trans
    (riemannLiouvilleIntegral_le_scale_minOrder hn hT hα hq
      (memLp_mul_of_continuousOn hk_lp (hφ.sub hψ).norm)
      (Filter.Eventually.of_forall fun s ↦ mul_nonneg (hk_nn s) (norm_nonneg _)) j ht)

/-- Pointwise Euclidean norm estimate for the Volterra operator difference in terms of the minimum
fractional order `minOrder hn α` and the rescaling constant `volterraScaleConst hn T α`. -/
theorem norm_volterraOperator_sub_le {n : ℕ} (hn : 0 < n) {T p : ℝ} {q : ℝ≥0∞}
    {α : Fin n → ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℝ → ℝ}
    (hT : 0 ≤ T) (hα : ∀ j, α j ∈ Ioc 0 1) (hp : ∀ j, 1 / α j < p)
    (hf_car : IsCaratheodory T f) (hf_gr : SatisfiesGrowthLp (ENNReal.ofReal p) T f)
    (hq : ∀ j, ENNReal.ofReal (1 / α j) < q)
    (hk_lp : MemLp k q (volume.restrict (Ioo 0 T))) (hk_nn : ∀ s, 0 ≤ k s)
    (hk_lip : ∀ᵐ s ∂volume.restrict (Ioo 0 T), ∀ x y, ‖f x s - f y s‖ ≤ k s * ‖x - y‖)
    (ξ : EuclideanSpace ℝ (Fin n)) {φ ψ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hφ : ContinuousOn φ (Icc 0 T)) (hψ : ContinuousOn ψ (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖volterraOperator α f ξ φ t - volterraOperator α f ξ ψ t‖ ≤
      riemannLiouvilleIntegral (minOrder hn α) 0
        (fun s ↦ (volterraScaleConst hn T α * k s) * ‖φ s - ψ s‖) t := by
  let α₀ := minOrder hn α
  let M := volterraScaleConst hn T α
  calc ‖volterraOperator α f ξ φ t - volterraOperator α f ξ ψ t‖
      ≤ ∑ j : Fin n, |volterraOperator α f ξ φ t j - volterraOperator α f ξ ψ t j| :=
        norm_euclideanSpace_le_sum_abs _
    _ ≤ ∑ j : Fin n, (T ^ (α j - α₀) * Real.Gamma α₀ / Real.Gamma (α j)) *
          riemannLiouvilleIntegral α₀ 0 (fun s ↦ k s * ‖φ s - ψ s‖) t :=
        Finset.sum_le_sum fun j _ ↦ abs_volterraOperator_sub_apply_le_minOrder hn hT hα hp
          hf_car hf_gr hq hk_lp hk_nn hk_lip ξ hφ hψ j ht
    _ = M * riemannLiouvilleIntegral α₀ 0 (fun s ↦ k s * ‖φ s - ψ s‖) t := by
        dsimp only [M, α₀]; rw [← Finset.sum_mul, ← volterraScaleConst_def]
    _ = riemannLiouvilleIntegral α₀ 0 (fun s ↦ (M * k s) * ‖φ s - ψ s‖) t := by
        rw [← smul_eq_mul, ← riemannLiouvilleIntegral_const_smul]
        exact riemannLiouvilleIntegral_congr fun s _ ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Pointwise bound on the `m`-th iterate of `volterraContinuousMap` in terms of `‖φ - ψ‖` and
`iteratedWeightedRL` of order `minOrder hn α` with weight `volterraScaleConst hn T α * k`. -/
theorem norm_iterate_volterraContinuousMap_sub_le {n : ℕ} (hn : 0 < n) {T p : ℝ} {q : ℝ≥0∞}
    {α : Fin n → ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℝ → ℝ}
    (hT : 0 ≤ T) (hα : ∀ j, α j ∈ Ioc 0 1) (hp : ∀ j, 1 / α j < p)
    (hf_car : IsCaratheodory T f) (hf_gr : SatisfiesGrowthLp (ENNReal.ofReal p) T f)
    (hq : ∀ j, ENNReal.ofReal (1 / α j) < q)
    (hk_lp : MemLp k q (volume.restrict (Ioo 0 T))) (hk_nn : ∀ s, 0 ≤ k s)
    (hk_lip : ∀ᵐ s ∂volume.restrict (Ioo 0 T), ∀ x y, ‖f x s - f y s‖ ≤ k s * ‖x - y‖)
    (ξ : EuclideanSpace ℝ (Fin n)) (φ ψ : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))) (m : ℕ)
    (t : Icc (0 : ℝ) T) :
    ‖(volterraContinuousMap hT hα hp hf_car hf_gr ξ)^[m] φ t -
        (volterraContinuousMap hT hα hp hf_car hf_gr ξ)^[m] ψ t‖ ≤
      ‖φ - ψ‖ *
        iteratedWeightedRL (minOrder hn α) (fun s ↦ volterraScaleConst hn T α * k s) m t := by
  let 𝒯 := volterraContinuousMap hT hα hp hf_car hf_gr ξ
  let M := volterraScaleConst hn T α
  let g : ℝ → ℝ := fun s ↦ M * k s
  let u : ℕ → ℝ → ℝ := fun r s ↦ ‖(𝒯^[r] φ) (projIcc 0 T hT s) - (𝒯^[r] ψ) (projIcc 0 T hT s)‖
  have hu_cont : ∀ r, ContinuousOn (u r) (Icc 0 T) := fun r ↦
    (((𝒯^[r] φ).continuous.comp continuous_projIcc).sub
      ((𝒯^[r] ψ).continuous.comp continuous_projIcc)).norm.continuousOn
  have hu_zero : ∀ s ∈ Icc 0 T, u 0 s ≤ ‖φ - ψ‖ := fun s hs ↦ by
    simpa only [u, Function.iterate_zero_apply, projIcc_of_mem hT hs, ContinuousMap.sub_apply] using
      ContinuousMap.norm_coe_le_norm (φ - ψ) ⟨s, hs⟩
  have hu_succ : ∀ r, ∀ s ∈ Icc 0 T,
      u (r + 1) s ≤ riemannLiouvilleIntegral (minOrder hn α) 0 (fun τ ↦ g τ * u r τ) s := by
    intro r s hs; dsimp only [u]
    rw [Function.iterate_succ_apply' 𝒯 r φ, Function.iterate_succ_apply' 𝒯 r ψ,
      projIcc_of_mem hT hs, volterraContinuousMap_apply, volterraContinuousMap_apply]
    exact norm_volterraOperator_sub_le hn hT hα hp hf_car hf_gr hq hk_lp hk_nn hk_lip ξ
      ((𝒯^[r] φ).continuous.comp continuous_projIcc).continuousOn
      ((𝒯^[r] ψ).continuous.comp continuous_projIcc).continuousOn hs
  have hmain := le_mul_iteratedWeightedRL_of_succ_le (minOrder_mem_Ioc hn hα)
    (ennreal_one_div_minOrder_lt hn hq) hT (hk_lp.const_mul M)
    (Filter.Eventually.of_forall fun s ↦ mul_nonneg (volterraScaleConst_nonneg hn hT hα) (hk_nn s))
    hu_cont hu_zero hu_succ m t.2
  simpa only [u, projIcc_val hT t] using hmain

/-- When `0 < n`, `0 < T`, `α j ∈ (0, 1]`, `1 / α j < p`, `f` is Carathéodory with $(C_p^*)$ growth,
and `f` satisfies `SatisfiesLipschitzLp q T f` for some `q > 1 / α j`, a positive iterate of
`volterraContinuousMap` is a strict contraction on `C(Icc 0 T, EuclideanSpace ℝ (Fin n))`. -/
theorem exists_iterate_contractingWith_volterraContinuousMap {n : ℕ} (hn : 0 < n) {T p : ℝ}
    {q : ℝ≥0∞} {α : Fin n → ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hT : 0 < T) (hα : ∀ j, α j ∈ Ioc 0 1) (hp : ∀ j, 1 / α j < p)
    (hf_car : IsCaratheodory T f) (hf_gr : SatisfiesGrowthLp (ENNReal.ofReal p) T f)
    (hq : ∀ j, ENNReal.ofReal (1 / α j) < q) (hf_lip : SatisfiesLipschitzLp q T f)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∃ K : NNReal, K < 1 ∧
      ContractingWith K ((volterraContinuousMap hT.le hα hp hf_car hf_gr ξ)^[k₀]) := by
  obtain ⟨k, hk_lp, hk_nn, hk_lip⟩ := hf_lip.exists_nonneg_ae_forall hf_car
  let g : ℝ → ℝ := fun s ↦ volterraScaleConst hn T α * k s
  obtain ⟨k₀, hk₀, θ, hθ_nn, hθ_lt, hθ_bd⟩ := exists_iteratedWeightedRL_lt_one_of_Ioc
    (minOrder_mem_Ioc hn hα) (ennreal_one_div_minOrder_lt hn hq) hT (hk_lp.const_mul _)
    (Filter.Eventually.of_forall fun s ↦ mul_nonneg (volterraScaleConst_pos hn hT hα).le (hk_nn s))
  let K : NNReal := ⟨θ, hθ_nn⟩
  have hK_lt : K < 1 := Subtype.mk_lt_mk.mpr hθ_lt
  refine ⟨k₀, hk₀, K, hK_lt, hK_lt, lipschitzWith_iff_dist_le_mul.mpr fun φ ψ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  refine (ContinuousMap.norm_le _ (mul_nonneg (NNReal.coe_nonneg K) (norm_nonneg _))).mpr fun t ↦ ?_
  rw [ContinuousMap.sub_apply]
  exact (norm_iterate_volterraContinuousMap_sub_le hn hT.le hα hp hf_car hf_gr hq hk_lp hk_nn
    hk_lip ξ φ ψ k₀ t).trans ((mul_le_mul_of_nonneg_left (hθ_bd t t.2) (norm_nonneg _)).trans_eq
      (mul_comm _ _))

/-- Banach's fixed-point theorem for a positive iterate: if `S^[k₀]` (`1 ≤ k₀`) is a strict
contraction on a nonempty complete metric space `X`, then `S` admits a unique fixed point in `X`.
-/
theorem existsUnique_fixedPoint_of_iterate_contractingWith {X : Type*}
    [MetricSpace X] [CompleteSpace X] [Nonempty X] {S : X → X} {k₀ : ℕ} {K : NNReal}
    (hk₀ : 1 ≤ k₀) (hS : ContractingWith K (S^[k₀])) :
    ∃! x : X, Function.IsFixedPt S x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk₀)
  let xStar : X := ContractingWith.fixedPoint (S^[m + 1]) hS
  have hxStar_iter : Function.IsFixedPt (S^[m + 1]) xStar := hS.fixedPoint_isFixedPt
  have hSxStar_iter : Function.IsFixedPt (S^[m + 1]) (S xStar) := by
    rw [Function.IsFixedPt, (Function.Commute.iterate_self S (m + 1)).eq, hxStar_iter.eq]
  exact ⟨xStar, hS.fixedPoint_unique hSxStar_iter, fun y hy ↦ hS.fixedPoint_unique
    (hy.iterate (m + 1))⟩

end ContractionEstimates

/-! ### Repaired Main Existence and Uniqueness Theorems -/

section MainTheorems

/-- Existence and `[0, T]`-uniqueness of solutions to the multi-order Caputo fractional Cauchy
problem when `f` is Carathéodory on `[0, T]` (`0 ≤ T`), satisfies $(C_p^*)$ growth with
`1 / α j < p`, and satisfies `SatisfiesLipschitzLp q T f` for some `q` with
`ENNReal.ofReal (1 / α j) < q` for all `j`. -/
theorem existsUnique_fractionalCauchySolution {n : ℕ} {T p : ℝ} {q : ℝ≥0∞} {α : Fin n → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hT : 0 ≤ T) (hα : ∀ j, α j ∈ Ioc 0 1) (hp : ∀ j, 1 / α j < p)
    (hf_car : IsCaratheodory T f) (hf_gr : SatisfiesGrowthLp (ENNReal.ofReal p) T f)
    (hq : ∀ j, ENNReal.ofReal (1 / α j) < q) (hf_lip : SatisfiesLipschitzLp q T f)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ∃ φ : ℝ → EuclideanSpace ℝ (Fin n),
      IsFractionalCauchySolution T α (ENNReal.ofReal p) f ξ φ ∧
        ∀ ψ : ℝ → EuclideanSpace ℝ (Fin n),
          IsFractionalCauchySolution T α (ENNReal.ofReal p) f ξ ψ → EqOn ψ φ (Icc 0 T) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun _ ↦ ξ, ?_, fun ψ _ t _ ↦ Subsingleton.elim (ψ t) ξ⟩
    rw [isFractionalCauchySolution_iff_continuousOn_and_volterra hT hα hp hf_car hf_gr]
    exact ⟨continuousOn_const, fun _ _ ↦ Subsingleton.elim _ _⟩
  · rcases eq_or_lt_of_le hT with rfl | hT_pos
    · refine ⟨fun _ ↦ ξ, ?_, fun ψ hψ t ht ↦ ?_⟩
      · rw [isFractionalCauchySolution_iff_continuousOn_and_volterra le_rfl hα hp hf_car hf_gr]
        refine ⟨continuousOn_const, fun t ht ↦ ?_⟩
        rw [Icc_self, mem_singleton_iff] at ht; subst ht
        exact (volterraOperator_zero α f ξ _).symm
      · rw [Icc_self, mem_singleton_iff] at ht; subst ht
        exact ((isFractionalCauchySolution_iff 0 α (ENNReal.ofReal p) f ξ ψ).mp hψ).2.1
    · have : CompleteSpace C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n)) :=
        (ContinuousMap.isometryEquivBoundedOfCompact (Icc (0 : ℝ) T)
          (EuclideanSpace ℝ (Fin n))).completeSpace
      let 𝒯 := volterraContinuousMap hT hα hp hf_car hf_gr ξ
      obtain ⟨k₀, hk₀, K, _, hK_contr⟩ := exists_iterate_contractingWith_volterraContinuousMap
        hn hT_pos hα hp hf_car hf_gr hq hf_lip ξ
      obtain ⟨Φ, hΦ_fix, hΦ_uniq⟩ := existsUnique_fixedPoint_of_iterate_contractingWith hk₀
        hK_contr
      let φ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ Φ (projIcc 0 T hT t)
      refine ⟨φ, ?_, fun ψ hψ ↦ ?_⟩
      · rw [isFractionalCauchySolution_iff_continuousOn_and_volterra hT hα hp hf_car hf_gr]
        refine ⟨(Φ.continuous.comp continuous_projIcc).continuousOn, fun t ht ↦ ?_⟩
        have h1 : φ t = Φ ⟨t, ht⟩ := by simp [φ, projIcc_of_mem hT ht]
        rw [h1, ← hΦ_fix.eq, volterraContinuousMap_apply]
      · obtain ⟨hψ_cont, hψ_volt⟩ :=
          (isFractionalCauchySolution_iff_continuousOn_and_volterra hT hα hp hf_car hf_gr).mp hψ
        let Ψ : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n)) :=
          ⟨fun t ↦ ψ t, hψ_cont.comp_continuous continuous_subtype_val Subtype.prop⟩
        have hΨ_fix : Function.IsFixedPt 𝒯 Ψ := by
          apply ContinuousMap.ext; intro t
          change volterraOperator α f ξ (fun s ↦ Ψ (projIcc 0 T hT s)) t.1 = ψ t.1
          rw [volterraOperator_congr_eqOn_Ioo (ψ := ψ)
            (fun s hs ↦ by simp [Ψ, projIcc_of_mem hT (Ioo_subset_Icc_self hs)]) t.2]
          exact (hψ_volt t.1 t.2).symm
        have hΨ_eq : Ψ = Φ := hΦ_uniq Ψ hΨ_fix
        intro t ht
        calc ψ t = Ψ ⟨t, ht⟩ := rfl
          _ = Φ ⟨t, ht⟩ := congr_arg (fun G : C(Icc (0 : ℝ) T, _) ↦ G ⟨t, ht⟩) hΨ_eq
          _ = φ t := by simp [φ, projIcc_of_mem hT ht]

/-- Specialization of `existsUnique_fractionalCauchySolution` to `q = ENNReal.ofReal p`: when both
the growth weight and the Lipschitz weight belong to `L^p(0, T)` with `1 / α j < p`, the
multi-order Caputo fractional Cauchy problem admits a unique solution on `[0, T]`. -/
theorem existsUnique_fractionalCauchySolution_of_lipschitzLp {n : ℕ} {T p : ℝ} {α : Fin n → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hT : 0 ≤ T) (hα : ∀ j, α j ∈ Ioc 0 1) (hp : ∀ j, 1 / α j < p)
    (hf_car : IsCaratheodory T f) (hf_gr : SatisfiesGrowthLp (ENNReal.ofReal p) T f)
    (hf_lip : SatisfiesLipschitzLp (ENNReal.ofReal p) T f) (ξ : EuclideanSpace ℝ (Fin n)) :
    ∃ φ : ℝ → EuclideanSpace ℝ (Fin n),
      IsFractionalCauchySolution T α (ENNReal.ofReal p) f ξ φ ∧
        ∀ ψ : ℝ → EuclideanSpace ℝ (Fin n),
          IsFractionalCauchySolution T α (ENNReal.ofReal p) f ξ ψ → EqOn ψ φ (Icc 0 T) :=
  existsUnique_fractionalCauchySolution hT hα hp hf_car hf_gr
    (fun j ↦ (ENNReal.ofReal_lt_ofReal_iff ((one_div_pos.mpr (hα j).1).trans (hp j))).mpr (hp j))
    hf_lip ξ

/-- In the all-classical case `∀ j, α j = 1` with `0 ≤ T` and `1 ≤ p`, literal
`IsLpCaratheodory (ENNReal.ofReal p) T f` (whose Lipschitz weight lies in `L^1(0, T)`) suffices
for existence and `[0, T]`-uniqueness of `IsFractionalCauchySolution T α (ENNReal.ofReal p) f ξ`.
-/
theorem existsUnique_fractionalCauchySolution_of_forall_eq_one {n : ℕ} {T p : ℝ} {α : Fin n → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hT : 0 ≤ T) (hp : 1 ≤ p) (hα1 : ∀ j, α j = 1)
    (hf : IsLpCaratheodory (ENNReal.ofReal p) T f) (ξ : EuclideanSpace ℝ (Fin n)) :
    ∃ φ : ℝ → EuclideanSpace ℝ (Fin n),
      IsFractionalCauchySolution T α (ENNReal.ofReal p) f ξ φ ∧
        ∀ ψ : ℝ → EuclideanSpace ℝ (Fin n),
          IsFractionalCauchySolution T α (ENNReal.ofReal p) f ξ ψ → EqOn ψ φ (Icc 0 T) := by
  obtain ⟨hf_car, hf_gr_p, hf_lip_1⟩ := (isLpCaratheodory_iff _ T f).mp hf
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hf_gr_1 : SatisfiesGrowthLp 1 T f := by
    obtain ⟨γ, hγ_p, C, hC, hbd⟩ := (satisfiesGrowthLp_iff _ T f).mp hf_gr_p
    exact (satisfiesGrowthLp_iff 1 T f).mpr ⟨γ, hγ_p.mono_exponent hp_enn, C, hC, hbd⟩
  obtain ⟨φ, hφ_cl, hφ_uniq⟩ := existsUnique_classicalCaratheodorySolution hT hf_car hf_gr_1
    hf_lip_1 ξ
  refine ⟨φ, ?_, fun ψ hψ ↦ ?_⟩
  · obtain ⟨hφ_cont, hφ0, g, _, hg_cap, hg_ae⟩ := (isFractionalCauchySolution_iff T α 1 f ξ φ).mp
      ((isFractionalCauchySolution_one_iff_isClassicalCaratheodorySolution hT hα1).mpr hφ_cl)
    have hnem_lp : MemLp (nemytskii f φ) (ENNReal.ofReal p) (volume.restrict (Ioo 0 T)) :=
      nemytskii_memLp_of_isCaratheodory_growth hf_car hf_gr_p
        (memLp_of_continuousOn_Icc (ENNReal.ofReal p) hφ_cont)
    have hg_lp : MemLp g (ENNReal.ofReal p) (volume.restrict (Ioo 0 T)) :=
      hnem_lp.ae_eq (by filter_upwards [hg_ae] with s hs; rw [nemytskii_apply, hs])
    exact (isFractionalCauchySolution_iff T α (ENNReal.ofReal p) f ξ φ).mpr
      ⟨hφ_cont, hφ0, g, hg_lp, hg_cap, hg_ae⟩
  · obtain ⟨hψ_cont, hψ0, g, hg_lp, hg_cap, hg_ae⟩ :=
      (isFractionalCauchySolution_iff T α (ENNReal.ofReal p) f ξ ψ).mp hψ
    exact hφ_uniq ψ ((isFractionalCauchySolution_one_iff_isClassicalCaratheodorySolution hT hα1).mp
      ((isFractionalCauchySolution_iff T α 1 f ξ ψ).mpr
        ⟨hψ_cont, hψ0, g, hg_lp.mono_exponent hp_enn, hg_cap, hg_ae⟩))

/-- Unified repaired main existence and uniqueness theorem for multi-order Caputo fractional
Carathéodory Cauchy problems: for `0 ≤ T`, `α j ∈ (0, 1]`, `1 / α j < p`, and an
`L^p`-Carathéodory vector field `f`, if either all orders equal `1` or `f` satisfies
`SatisfiesLipschitzLp q T f` for some `q > 1 / α j`, then every initial state `ξ` admits a unique
solution on `[0, T]`. -/
theorem existsUnique_fractionalCauchySolution_repaired {n : ℕ} {T p : ℝ} {α : Fin n → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hT : 0 ≤ T) (hα : ∀ j, α j ∈ Ioc 0 1) (hp : ∀ j, 1 / α j < p)
    (hf : IsLpCaratheodory (ENNReal.ofReal p) T f)
    (hrep : (∀ j, α j = 1) ∨
      (∃ q : ℝ≥0∞, (∀ j, ENNReal.ofReal (1 / α j) < q) ∧ SatisfiesLipschitzLp q T f))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ∃ φ : ℝ → EuclideanSpace ℝ (Fin n),
      IsFractionalCauchySolution T α (ENNReal.ofReal p) f ξ φ ∧
        ∀ ψ : ℝ → EuclideanSpace ℝ (Fin n),
          IsFractionalCauchySolution T α (ENNReal.ofReal p) f ξ ψ → EqOn ψ φ (Icc 0 T) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨hf_car, hf_gr, _⟩ := (isLpCaratheodory_iff _ T f).mp hf
    refine ⟨fun _ ↦ ξ, ?_, fun ψ _ t _ ↦ Subsingleton.elim (ψ t) ξ⟩
    rw [isFractionalCauchySolution_iff_continuousOn_and_volterra hT hα hp hf_car hf_gr]
    exact ⟨continuousOn_const, fun _ _ ↦ Subsingleton.elim _ _⟩
  · rcases hrep with hα1 | ⟨q, hq, hf_lip⟩
    · have hp1 : 1 ≤ p := ((one_le_one_div (hα ⟨0, hn⟩).1 (hα ⟨0, hn⟩).2).trans_lt (hp ⟨0, hn⟩)).le
      exact existsUnique_fractionalCauchySolution_of_forall_eq_one hT hp1 hα1 hf ξ
    · obtain ⟨hf_car, hf_gr, _⟩ := (isLpCaratheodory_iff _ T f).mp hf
      exact existsUnique_fractionalCauchySolution hT hα hp hf_car hf_gr hq hf_lip ξ

end MainTheorems

/-! ### Concrete Two-Dimensional Distinct-Order Nonlinear Discontinuous-in-Time Witness -/

section NonVacuity

/-- Concrete two-dimensional multi-order nonlinear discontinuous-in-time non-vacuity witness on
`EuclideanSpace ℝ (Fin 2)` with `T = 1`, distinct fractional orders `α = ![1 / 2, 3 / 4]`,
`p = 3`, initial value `ξ = WithLp.toLp 2 ![1, -1]`, and vector field
`f x t = 1_{[0, 1 / 2]}(t) • WithLp.toLp 2 ![sin(x₀) + x₁, cos(x₁)]`, jointly inhabiting all
hypotheses and the unique-solution conclusion of the repaired main theorem. -/
theorem joint_nonvacuity_two_dim_distinct_orders :
    let α : Fin 2 → ℝ := ![1 / 2, 3 / 4]
    let ξ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) := fun x t ↦
      (Icc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ)) t •
        WithLp.toLp 2 ![Real.sin (x 0) + x 1, Real.cos (x 1)]
    α 0 ≠ α 1 ∧
      (∀ j : Fin 2, α j ∈ Ioc (0 : ℝ) 1) ∧
      (∀ j : Fin 2, 1 / α j < (3 : ℝ)) ∧
      IsLpCaratheodory (ENNReal.ofReal 3) 1 f ∧
      SatisfiesLipschitzLp (ENNReal.ofReal 3) 1 f ∧
      (∃ φ : ℝ → EuclideanSpace ℝ (Fin 2),
        IsFractionalCauchySolution 1 α (ENNReal.ofReal 3) f ξ φ ∧
          ∀ ψ : ℝ → EuclideanSpace ℝ (Fin 2),
            IsFractionalCauchySolution 1 α (ENNReal.ofReal 3) f ξ ψ → EqOn ψ φ (Icc 0 1)) := by
  intro α ξ f
  let χ : ℝ → ℝ := (Icc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ))
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
    WithLp.toLp 2 ![Real.sin (x 0) + x 1, Real.cos (x 1)]
  have hα_ne : α 0 ≠ α 1 := by simp [α]; norm_num
  have hα_mem : ∀ j : Fin 2, α j ∈ Ioc (0 : ℝ) 1 :=
    Fin.forall_fin_two.mpr ⟨by simp [α]; norm_num, by simp [α]; norm_num⟩
  have hp_lt : ∀ j : Fin 2, 1 / α j < (3 : ℝ) :=
    Fin.forall_fin_two.mpr ⟨by simp [α]; norm_num, by simp [α]; norm_num⟩
  have hχ_meas : Measurable χ := measurable_const.indicator measurableSet_Icc
  have hχ_norm : ∀ t : ℝ, ‖χ t‖ ≤ 1 := fun t ↦ by
    simpa [χ] using norm_indicator_le_norm_self (s := Icc (0 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℝ)) t
  have hF_cont : Continuous F :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi (Fin.forall_fin_two.mpr
      ⟨(Real.continuous_sin.comp (EuclideanSpace.proj 0).continuous).add
          (EuclideanSpace.proj 1).continuous,
        Real.continuous_cos.comp (EuclideanSpace.proj 1).continuous⟩))
  have hf_car : IsCaratheodory 1 f :=
    (isCaratheodory_iff 1 f).mpr ⟨Filter.Eventually.of_forall fun t ↦ hF_cont.const_smul (χ t),
      fun x ↦ (hχ_meas.aestronglyMeasurable (μ := volume.restrict (Ioo 0 1))).smul_const (F x)⟩
  have hF_growth : ∀ x : EuclideanSpace ℝ (Fin 2), ‖F x‖ ≤ 1 * ‖x‖ + 2 := fun x ↦ by
    have hsum := norm_euclideanSpace_le_sum_abs (F x); rw [Fin.sum_univ_two] at hsum
    have hx1 : |x 1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1
    have h0 : |(F x) 0| ≤ 1 + ‖x‖ := by
      simpa [F] using (abs_add_le (Real.sin (x 0)) (x 1)).trans
        (add_le_add (Real.abs_sin_le_one (x 0)) hx1)
    have h1 : |(F x) 1| ≤ 1 := by simpa [F] using Real.abs_cos_le_one (x 1)
    linarith
  have hf_gr : SatisfiesGrowthLp (ENNReal.ofReal 3) 1 f := by
    refine (satisfiesGrowthLp_iff (ENNReal.ofReal 3) 1 f).mpr
      ⟨fun _ ↦ 2, memLp_const (2 : ℝ), 1, zero_lt_one, fun x ↦ Filter.Eventually.of_forall fun t ↦
        ?_⟩
    change ‖χ t • F x‖ ≤ 1 * ‖x‖ + 2; rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right (hχ_norm t) (norm_nonneg (F x))).trans
      (by linarith [hF_growth x])
  have hF_lip : ∀ x y : EuclideanSpace ℝ (Fin 2), ‖F x - F y‖ ≤ 3 * ‖x - y‖ := fun x y ↦ by
    have hsum := norm_euclideanSpace_le_sum_abs (F x - F y); rw [Fin.sum_univ_two] at hsum
    have hx0 : |x 0 - y 0| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
    have hx1 : |x 1 - y 1| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 1
    have hsin : |Real.sin (x 0) - Real.sin (y 0)| ≤ |x 0 - y 0| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (x 0) (y 0)
    have hcos : |Real.cos (x 1) - Real.cos (y 1)| ≤ |x 1 - y 1| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul (x 1) (y 1)
    have hc0 : |(F x - F y) 0| ≤ 2 * ‖x - y‖ := by
      have heq : (F x - F y) 0 = (Real.sin (x 0) - Real.sin (y 0)) + (x 1 - y 1) := by
        simp [F]; ring
      rw [heq]; linarith [abs_add_le (Real.sin (x 0) - Real.sin (y 0)) (x 1 - y 1)]
    have hc1 : |(F x - F y) 1| ≤ ‖x - y‖ := by
      have heq : (F x - F y) 1 = Real.cos (x 1) - Real.cos (y 1) := by simp [F]
      rw [heq]; exact hcos.trans hx1
    linarith
  have hf_lip_q : ∀ q : ℝ≥0∞, SatisfiesLipschitzLp q 1 f := fun q ↦ by
    refine (satisfiesLipschitzLp_iff q 1 f).mpr
      ⟨fun _ ↦ 3, memLp_const (3 : ℝ), fun x y ↦ Filter.Eventually.of_forall fun t ↦ ?_⟩
    change ‖χ t • F x - χ t • F y‖ ≤ 3 * ‖x - y‖; rw [← smul_sub, norm_smul]
    exact (mul_le_mul_of_nonneg_right (hχ_norm t) (norm_nonneg (F x - F y))).trans
      (by linarith [hF_lip x y])
  exact ⟨hα_ne, hα_mem, hp_lt,
    (isLpCaratheodory_iff (ENNReal.ofReal 3) 1 f).mpr ⟨hf_car, hf_gr, hf_lip_q 1⟩,
    hf_lip_q (ENNReal.ofReal 3),
    existsUnique_fractionalCauchySolution_of_lipschitzLp zero_le_one hα_mem hp_lt hf_car hf_gr
      (hf_lip_q (ENNReal.ofReal 3)) ξ⟩

end NonVacuity

end Papers.arxiv_2505_24516
