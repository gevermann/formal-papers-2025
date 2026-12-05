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

public import Papers.arxiv_2505_24516.FractionalCalculus

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Sobolev.WeakDeriv.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Nemytskii Superposition Operator and Equivalent Volterra Formulation

Establishes under standard Lean axioms the $L^p$ mapping property of the Nemytskii superposition
operator for Carathéodory functions satisfying $(C_p^*)$, the equivalence of
`IsFractionalCauchySolution` with the pointwise `weakCaputoDeriv` tuple formulation, the equivalent
Volterra integral formulation of multi-order Caputo fractional Cauchy problems, and the classical
$\alpha_j = 1$, $p = 1$ Carathéodory ODE equivalence from `arXiv:2505.24516v1`.

## Main declarations

- `Papers.arxiv_2505_24516.nemytskii_aestronglyMeasurable_of_isCaratheodory`,
  `Papers.arxiv_2505_24516.nemytskii_memLp_of_isCaratheodory_growth`,
  `Papers.arxiv_2505_24516.nemytskii_memLp_of_isLpCaratheodory`: Nemytskii measurability and
  $L^p(0, T)$ mapping property.
- `Papers.arxiv_2505_24516.weakCaputoDeriv_eq_riemannLiouvilleDeriv`,
  `Papers.arxiv_2505_24516.weakCaputoDeriv_one`,
  `Papers.arxiv_2505_24516.isFractionalCauchySolution_iff_weakCaputoDeriv`: upstream
  Riemann–Liouville derivative bridge and pointwise `weakCaputoDeriv` characterization of
  `IsFractionalCauchySolution`.
- `Papers.arxiv_2505_24516.isFractionalCauchySolution_iff_continuousOn_and_volterra`,
  `Papers.arxiv_2505_24516.isFractionalCauchySolution_iff_volterra_of_memLp_of_growth`,
  `Papers.arxiv_2505_24516.isFractionalCauchySolution_iff_volterra_of_memLp`: equivalent Volterra
  integral characterizations of fractional Cauchy solutions.
- `Papers.arxiv_2505_24516.isFractionalCauchySolution_one_iff_isClassicalCaratheodorySolution`,
  `Papers.arxiv_2505_24516.isClassicalCaratheodorySolution_iff_continuousOn_and_volterra`:
  reduction of the multi-order fractional formulation at $\alpha_j = 1$, $p = 1$ to classical
  Carathéodory ODE solutions.

## Source correspondence

- `Fract_Carath10.tex` (`arXiv:2505.24516v1`):
  - Section 3 Proposition `\ref{teonemytskii2}` (L295–303): `nemytskii_memLp_of_isLpCaratheodory`,
    `nemytskii_memLp_of_isCaratheodory_growth`.
  - Section 3 Solution Definition (L307–317): `isFractionalCauchySolution_iff_weakCaputoDeriv`.
  - Section 3 Proposition `\ref{integralequ}` (L321–361):
    `isFractionalCauchySolution_iff_continuousOn_and_volterra`,
    `isFractionalCauchySolution_iff_volterra_of_memLp`.
  - Section 3 Remark `\ref{202504290836}` (L363–365):
    `isFractionalCauchySolution_one_iff_isClassicalCaratheodorySolution`,
    `isClassicalCaratheodorySolution_iff_continuousOn_and_volterra`.

## Formalization Notes

None in the Nemytskii superposition or Volterra equivalence results.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2505_24516

/-! ### Nemytskii Superposition Operator on $L^p$ -/

section Nemytskii

/-- Carathéodory superposition measurability: if `f` is Carathéodory on `[0, T]` and `u` is
strongly measurable a.e. on `(0, T)`, then `nemytskii f u` is strongly measurable a.e. on
`(0, T)`. -/
theorem nemytskii_aestronglyMeasurable_of_isCaratheodory {X Y : Type*}
    [TopologicalSpace X] [NormedAddCommGroup Y] {T : ℝ} {f : X → ℝ → Y} {u : ℝ → X}
    (hf : IsCaratheodory T f) (hu : AEStronglyMeasurable u (volume.restrict (Ioo 0 T))) :
    AEStronglyMeasurable (nemytskii f u) (volume.restrict (Ioo 0 T)) := by
  classical
  rw [isCaratheodory_iff] at hf
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  let s : ℕ → SimpleFunc ℝ X := hu.stronglyMeasurable_mk.approx
  have hs_lim : ∀ t, Tendsto (fun k ↦ s k t) atTop (𝓝 (hu.mk u t)) :=
    hu.stronglyMeasurable_mk.tendsto_approx
  have hmeas_step : ∀ k : ℕ, AEStronglyMeasurable (fun t ↦ f (s k t) t) μ := by
    intro k
    have heq : (fun t ↦ f (s k t) t) =
        fun t ↦ ∑ x ∈ (s k).range, ((s k) ⁻¹' {x}).indicator (fun r ↦ f x r) t := by
      ext t; symm
      rw [Finset.sum_eq_single (s k t)]
      · simp
      · intro x _ hne
        exact indicator_of_notMem (by simpa [mem_preimage, mem_singleton_iff] using hne.symm) _
      · exact fun hnot ↦ False.elim (hnot ((s k).mem_range_self t))
    rw [heq]
    exact Finset.aestronglyMeasurable_fun_sum (s k).range fun x _ ↦
      (hf.2 x).indicator ((s k).measurableSet_fiber x)
  refine aestronglyMeasurable_of_tendsto_ae atTop hmeas_step ?_
  filter_upwards [hf.1, hu.ae_eq_mk] with t hcont hu_eq
  rw [nemytskii_apply, hu_eq]
  exact (hcont.tendsto (hu.mk u t)).comp (hs_lim t)

/-- Pointwise almost-everywhere affine norm bound on `nemytskii f u` for any strongly measurable
function `u` when `f` is Carathéodory and satisfies `‖f x t‖ ≤ C * ‖x‖ + γ t` for every `x` and
a.e. `t ∈ (0, T)`. -/
theorem ae_norm_nemytskii_le_of_isCaratheodory {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] {T C : ℝ} {f : X → ℝ → Y} {γ : ℝ → ℝ}
    {u : ℝ → X} (hf_car : IsCaratheodory T f)
    (hbound : ∀ x : X, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖f x t‖ ≤ C * ‖x‖ + γ t)
    (hu : AEStronglyMeasurable u (volume.restrict (Ioo 0 T))) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖nemytskii f u t‖ ≤ C * ‖u t‖ + γ t := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  rw [isCaratheodory_iff] at hf_car
  let s : ℕ → SimpleFunc ℝ X := hu.stronglyMeasurable_mk.approx
  have hs_lim : ∀ t, Tendsto (fun k ↦ s k t) atTop (𝓝 (hu.mk u t)) :=
    hu.stronglyMeasurable_mk.tendsto_approx
  have hae_step : ∀ᵐ t ∂μ, ∀ k : ℕ, ‖f (s k t) t‖ ≤ C * ‖s k t‖ + γ t := by
    rw [ae_all_iff]
    intro k
    have hfin : ∀ᵐ t ∂μ, ∀ x : (s k).range, ‖f x.1 t‖ ≤ C * ‖x.1‖ + γ t :=
      ae_all_iff.mpr fun x ↦ hbound x.1
    filter_upwards [hfin] with t ht
    exact ht ⟨s k t, (s k).mem_range_self t⟩
  filter_upwards [hf_car.1, hu.ae_eq_mk, hae_step] with t hcont hu_eq hstep
  rw [nemytskii_apply, hu_eq]
  exact le_of_tendsto_of_tendsto (((hcont.tendsto _).comp (hs_lim t)).norm)
    (((hs_lim t).norm.const_mul C).add tendsto_const_nhds) (Filter.Eventually.of_forall hstep)

/-- If `f` is Carathéodory on `[0, T]` and satisfies `SatisfiesGrowthLp p T f`, then the Nemytskii
operator maps `L^p(0, T; X)` into `L^p(0, T; Y)`. -/
theorem nemytskii_memLp_of_isCaratheodory_growth {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] {p : ℝ≥0∞} {T : ℝ}
    {f : X → ℝ → Y} {u : ℝ → X}
    (hf_car : IsCaratheodory T f) (hf_gr : SatisfiesGrowthLp p T f)
    (hu : MemLp u p (volume.restrict (Ioo 0 T))) :
    MemLp (nemytskii f u) p (volume.restrict (Ioo 0 T)) := by
  have hmeas : AEStronglyMeasurable (nemytskii f u) (volume.restrict (Ioo 0 T)) :=
    nemytskii_aestronglyMeasurable_of_isCaratheodory hf_car hu.aestronglyMeasurable
  obtain ⟨γ, hγ, C, _, hbound⟩ := (satisfiesGrowthLp_iff p T f).mp hf_gr
  exact ((hu.norm.const_mul C).add hγ).mono' hmeas
    (ae_norm_nemytskii_le_of_isCaratheodory hf_car hbound hu.aestronglyMeasurable)

/-- For an `L^p`-Carathéodory function `f`, the Nemytskii operator maps `L^p(0, T; X)` into
`L^p(0, T; Y)`. -/
theorem nemytskii_memLp_of_isLpCaratheodory {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] {p : ℝ≥0∞} {T : ℝ}
    {f : X → ℝ → Y} {u : ℝ → X}
    (hf : IsLpCaratheodory p T f) (hu : MemLp u p (volume.restrict (Ioo 0 T))) :
    MemLp (nemytskii f u) p (volume.restrict (Ioo 0 T)) :=
  nemytskii_memLp_of_isCaratheodory_growth (isLpCaratheodory_iff _ _ _ |>.mp hf).1
    (isLpCaratheodory_iff _ _ _ |>.mp hf).2.1 hu

end Nemytskii

/-! ### Equivalent Volterra Integral Formulation and Classical $\alpha = 1$ Case -/

section VolterraEquivalence

private lemma memLp_of_continuousOn_Icc {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {g : ℝ → E} (q : ℝ≥0∞) (hg : ContinuousOn g (Icc 0 T)) :
    MemLp g q (volume.restrict (Ioo 0 T)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine (memLp_top_of_bound ((hg.mono Ioo_subset_Icc_self).aestronglyMeasurable
    measurableSet_Ioo) C ?_).mono_exponent le_top
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hC t (Ioo_subset_Icc_self ht)

private lemma continuousOn_toLp_iff {n : ℕ} {s : Set ℝ} {F : Fin n → ℝ → ℝ} :
    ContinuousOn (fun t ↦ WithLp.toLp 2 fun j ↦ F j t) s ↔ ∀ j, ContinuousOn (F j) s :=
  ⟨fun h j ↦ (EuclideanSpace.proj j).continuous.comp_continuousOn h, fun h ↦
    (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp_continuousOn (continuousOn_pi.mpr h)⟩

private lemma memLp_coord_of_memLp {n : ℕ} {p : ℝ≥0∞} {μ : Measure ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin n)} (hg : MemLp g p μ) (j : Fin n) :
    MemLp (fun t ↦ g t j) p μ := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
  exact (hg.norm.const_mul ‖L‖).mono'
    (L.continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t ↦ L.le_opNorm (g t))

/-- For `α < 1`, `weakCaputoDeriv α f` coincides pointwise with the Riemann–Liouville fractional
derivative `MeasureTheory.riemannLiouvilleDeriv α 0 (fun s ↦ f s - f 0)`. -/
theorem weakCaputoDeriv_eq_riemannLiouvilleDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α : ℝ} (hα : α < 1) (f : ℝ → E) (t : ℝ) :
    weakCaputoDeriv α f t = MeasureTheory.riemannLiouvilleDeriv α 0 (fun s ↦ f s - f 0) t := by
  rw [weakCaputoDeriv_def, MeasureTheory.riemannLiouvilleDeriv_def,
    funext (MeasureTheory.unitalRiemannLiouvilleIntegral_of_pos (sub_pos.mpr hα) 0 _)]

/-- At integer order `α = 1`, `weakCaputoDeriv 1 f` coincides pointwise with `deriv f`. -/
@[simp]
theorem weakCaputoDeriv_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (t : ℝ) :
    weakCaputoDeriv 1 f t = deriv f t := by
  rw [weakCaputoDeriv_def, sub_self, MeasureTheory.unitalRiemannLiouvilleIntegral_zero_order_fun,
    deriv_sub_const]

/-- Equivalence between `IsFractionalCauchySolution` and the pointwise `weakCaputoDeriv` coordinate
tuple formulation when `0 ≤ T` and `α j ∈ (0, 1]`. -/
theorem isFractionalCauchySolution_iff_weakCaputoDeriv {n : ℕ} {T : ℝ} {α : Fin n → ℝ}
    {p : ℝ≥0∞} {f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {ξ : EuclideanSpace ℝ (Fin n)} {φ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hT : 0 ≤ T) (hα : ∀ j, α j ∈ Ioc 0 1) :
    IsFractionalCauchySolution T α p f ξ φ ↔
      ContinuousOn φ (Icc 0 T) ∧ φ 0 = ξ ∧
        (∀ j : Fin n, ∃ g_j : ℝ → ℝ, HasWeakCaputoDeriv (α j) T (fun s ↦ φ s j) g_j) ∧
        MemLp (fun t ↦ WithLp.toLp 2 fun j ↦ weakCaputoDeriv (α j) (fun s ↦ φ s j) t)
          p (volume.restrict (Ioo 0 T)) ∧
        (∀ j : Fin n, ∀ᵐ t ∂volume.restrict (Ioo 0 T),
          weakCaputoDeriv (α j) (fun s ↦ φ s j) t = f (φ t) t j) := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  let w : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun t ↦ WithLp.toLp 2 fun j ↦ weakCaputoDeriv (α j) (fun s ↦ φ s j) t
  rw [isFractionalCauchySolution_iff]
  constructor
  · rintro ⟨hφ_cont, hφ0, g, hg_lp, hg_cap, hg_ae⟩
    have hj_cont : ∀ j : Fin n, ContinuousOn (fun s ↦ φ s j) (Icc 0 T) := fun j ↦
      (EuclideanSpace.proj j).continuous.comp_continuousOn hφ_cont
    have hj_eq_w : ∀ j : Fin n,
        (fun t ↦ g t j) =ᵐ[μ] weakCaputoDeriv (α j) (fun s ↦ φ s j) := fun j ↦
      (hg_cap j).ae_eq_weakCaputoDeriv (hα j).1 (hα j).2 hT (hj_cont j)
    have hgw_ae : g =ᵐ[μ] w := by
      have hall : ∀ᵐ t ∂μ, ∀ j : Fin n, g t j = w t j := ae_all_iff.mpr hj_eq_w
      filter_upwards [hall] with t ht
      ext j; exact ht j
    refine ⟨hφ_cont, hφ0, fun j ↦ ⟨fun t ↦ g t j, hg_cap j⟩, hg_lp.ae_eq hgw_ae, fun j ↦ ?_⟩
    filter_upwards [hj_eq_w j, hg_ae] with t htw hgf
    rw [← htw, hgf]
  · rintro ⟨hφ_cont, hφ0, hdom, hw_lp, hw_ae⟩
    have hj_cont : ∀ j : Fin n, ContinuousOn (fun s ↦ φ s j) (Icc 0 T) := fun j ↦
      (EuclideanSpace.proj j).continuous.comp_continuousOn hφ_cont
    refine ⟨hφ_cont, hφ0, w, hw_lp, fun j ↦ ?_, ?_⟩
    · obtain ⟨g_j, hgj⟩ := hdom j
      have hgj_eq : g_j =ᵐ[μ] fun t ↦ w t j :=
        hgj.ae_eq_weakCaputoDeriv (hα j).1 (hα j).2 hT (hj_cont j)
      rw [hasWeakCaputoDeriv_iff] at hgj ⊢
      exact ⟨hgj.1.congr_ae_deriv hgj_eq, hgj.2.congr hgj_eq⟩
    · have hall : ∀ᵐ t ∂μ, ∀ j : Fin n, w t j = f (φ t) t j := ae_all_iff.mpr hw_ae
      filter_upwards [hall] with t ht
      ext j; exact ht j

/-- Equivalence between `IsFractionalCauchySolution` and continuity plus the Volterra integral
equation under Carathéodory regularity and $(C_p^*)$ growth when `α j ∈ (0, 1]` and
`1 / α j < p`. -/
theorem isFractionalCauchySolution_iff_continuousOn_and_volterra {n : ℕ} {T p : ℝ}
    {α : Fin n → ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {ξ : EuclideanSpace ℝ (Fin n)} {φ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hT : 0 ≤ T) (hα : ∀ j, α j ∈ Ioc 0 1) (hp : ∀ j, 1 / α j < p)
    (hf_car : IsCaratheodory T f)
    (hf_gr : SatisfiesGrowthLp (ENNReal.ofReal p) T f) :
    IsFractionalCauchySolution T α (ENNReal.ofReal p) f ξ φ ↔
      ContinuousOn φ (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, φ t = volterraOperator α f ξ φ t := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [isFractionalCauchySolution_iff]
    have hcont : ContinuousOn φ (Icc 0 T) := by
      rw [show φ = fun _ ↦ 0 from funext fun _ ↦ Subsingleton.elim _ _]; exact continuousOn_const
    refine ⟨fun _ ↦ ⟨hcont, fun _ _ ↦ Subsingleton.elim _ _⟩, fun _ ↦ ⟨hcont,
      Subsingleton.elim _ _, 0, MemLp.zero, fun j ↦ Fin.elim0 j,
      Filter.Eventually.of_forall fun _ ↦ Subsingleton.elim _ _⟩⟩
  · let j₀ : Fin n := ⟨0, hn⟩
    have hp1 : 1 < p := (one_le_one_div (hα j₀).1 (hα j₀).2).trans_lt (hp j₀)
    have hαp : ∀ j, 1 / p < α j := fun j ↦
      (one_div_lt (zero_lt_one.trans hp1) (hα j).1).mpr (hp j)
    let μ : Measure ℝ := volume.restrict (Ioo 0 T)
    constructor
    · intro hsol
      rw [isFractionalCauchySolution_iff] at hsol
      obtain ⟨hφ_cont, hφ0, g, hg_lp, hg_cap, hg_ae⟩ := hsol
      refine ⟨hφ_cont, fun t ht ↦ ?_⟩
      ext j
      rw [volterraOperator_apply]
      have hj_ae : (fun s ↦ g s j) =ᵐ[μ] fun s ↦ f (φ s) s j := by
        filter_upwards [hg_ae] with s hs; rw [hs]
      have hj_cont : ContinuousOn (fun s ↦ φ s j) (Icc 0 T) :=
        (EuclideanSpace.proj j).continuous.comp_continuousOn hφ_cont
      have hj_eq := riemannLiouvilleIntegral_hasWeakCaputoDeriv_eqOn
        (hα j).1 (hα j).2 hT hj_cont (hg_cap j) hp1 (hαp j) (memLp_coord_of_memLp hg_lp j) t ht
      rw [← riemannLiouvilleIntegral_congr_ae hj_ae t ht, hj_eq, hφ0, add_sub_cancel]
    · rintro ⟨hφ_cont, hvolt⟩
      rw [isFractionalCauchySolution_iff]
      have hφ0 : φ 0 = ξ := by simpa using hvolt 0 ⟨le_rfl, hT⟩
      have hnem_lp : MemLp (nemytskii f φ) (ENNReal.ofReal p) μ :=
        nemytskii_memLp_of_isCaratheodory_growth hf_car hf_gr (memLp_of_continuousOn_Icc _ hφ_cont)
      refine ⟨hφ_cont, hφ0, nemytskii f φ, hnem_lp, fun j ↦ ?_,
        Filter.Eventually.of_forall fun t ↦ nemytskii_apply f φ t⟩
      have hp_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le
      have hj_int : IntegrableOn (fun s ↦ nemytskii f φ s j) (Ioo 0 T) :=
        memLp_one_iff_integrable.mp ((memLp_coord_of_memLp hnem_lp j).mono_exponent hp_le)
      exact (hasWeakCaputoDeriv_of_eqOn_add_riemannLiouvilleIntegral
        (hα j).1 (hα j).2 hT hj_int fun t ht ↦ by
          simpa [volterraOperator_apply, nemytskii_apply] using
            congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) (hvolt t ht)).2

/-- For `φ ∈ L^p(0, T; ℝ^n)` under Carathéodory regularity and $(C_p^*)$ growth, `φ` solves the
Caputo fractional Cauchy problem if and only if it satisfies the Volterra integral equation on
`[0, T]`. -/
theorem isFractionalCauchySolution_iff_volterra_of_memLp_of_growth {n : ℕ} {T p : ℝ}
    {α : Fin n → ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {ξ : EuclideanSpace ℝ (Fin n)} {φ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hT : 0 ≤ T) (hα : ∀ j, α j ∈ Ioc 0 1) (hp : ∀ j, 1 / α j < p)
    (hf_car : IsCaratheodory T f)
    (hf_gr : SatisfiesGrowthLp (ENNReal.ofReal p) T f)
    (hφ : MemLp φ (ENNReal.ofReal p) (volume.restrict (Ioo 0 T))) :
    IsFractionalCauchySolution T α (ENNReal.ofReal p) f ξ φ ↔
      ∀ t ∈ Icc 0 T, φ t = volterraOperator α f ξ φ t := by
  rw [isFractionalCauchySolution_iff_continuousOn_and_volterra hT hα hp hf_car hf_gr]
  refine ⟨fun h ↦ h.2, fun hvolt ↦ ⟨?_, hvolt⟩⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show φ = fun _ ↦ 0 from funext fun _ ↦ Subsingleton.elim _ _]; exact continuousOn_const
  · let j₀ : Fin n := ⟨0, hn⟩
    have hp1 : 1 < p := (one_le_one_div (hα j₀).1 (hα j₀).2).trans_lt (hp j₀)
    have hαp : ∀ j, 1 / p < α j := fun j ↦
      (one_div_lt (zero_lt_one.trans hp1) (hα j).1).mpr (hp j)
    have hnem_lp : MemLp (fun s ↦ f (φ s) s) (ENNReal.ofReal p) (volume.restrict (Ioo 0 T)) := by
      have hlp := nemytskii_memLp_of_isCaratheodory_growth hf_car hf_gr hφ
      rwa [funext (nemytskii_apply f φ)] at hlp
    have hdef : volterraOperator α f ξ φ = fun t ↦ WithLp.toLp 2 fun j ↦
        ξ j + riemannLiouvilleIntegral (α j) 0 (fun s ↦ f (φ s) s j) t :=
      funext (volterraOperator_def α f ξ φ)
    have hvolt_cont : ContinuousOn (volterraOperator α f ξ φ) (Icc 0 T) := by
      rw [hdef, continuousOn_toLp_iff]
      exact fun j ↦ continuousOn_const.add (continuousOn_riemannLiouvilleIntegral_of_memLp
        hp1 (hαp j) (memLp_coord_of_memLp hnem_lp j))
    exact hvolt_cont.congr hvolt

/-- Integral formulation of the multi-order Caputo fractional Cauchy problem for an
`L^p`-Carathéodory vector field `f` when `α j ∈ (0, 1]` and `1 / α j < p`. -/
theorem isFractionalCauchySolution_iff_volterra_of_memLp {n : ℕ} {T p : ℝ}
    {α : Fin n → ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {ξ : EuclideanSpace ℝ (Fin n)} {φ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hT : 0 ≤ T) (hα : ∀ j, α j ∈ Ioc 0 1) (hp : ∀ j, 1 / α j < p)
    (hf : IsLpCaratheodory (ENNReal.ofReal p) T f)
    (hφ : MemLp φ (ENNReal.ofReal p) (volume.restrict (Ioo 0 T))) :
    IsFractionalCauchySolution T α (ENNReal.ofReal p) f ξ φ ↔
      ∀ t ∈ Icc 0 T, φ t = volterraOperator α f ξ φ t :=
  isFractionalCauchySolution_iff_volterra_of_memLp_of_growth hT hα hp
    (isLpCaratheodory_iff _ _ _ |>.mp hf).1
    (isLpCaratheodory_iff _ _ _ |>.mp hf).2.1 hφ

/-- When `α j = 1` for every `j`, a fractional Cauchy solution with integrability exponent `p = 1`
coincides with a classical Carathéodory ODE solution on `[0, T]`. -/
theorem isFractionalCauchySolution_one_iff_isClassicalCaratheodorySolution {n : ℕ} {T : ℝ}
    {α : Fin n → ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {ξ : EuclideanSpace ℝ (Fin n)} {φ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hT : 0 ≤ T) (hα : ∀ j, α j = 1) :
    IsFractionalCauchySolution T α 1 f ξ φ ↔ IsClassicalCaratheodorySolution T f ξ φ := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  rw [isFractionalCauchySolution_iff, isClassicalCaratheodorySolution_iff]
  constructor
  · rintro ⟨hφ_cont, hφ0, g, hg_lp, hg_cap, hg_ae⟩
    have hg_int : IntegrableOn g (Ioo 0 T) := memLp_one_iff_integrable.mp hg_lp
    have hj_weak : ∀ j : Fin n, TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
        (fun t ↦ φ t j) (fun t ↦ g t j) 1 := by
      intro j
      have hcap := (hasWeakCaputoDeriv_iff _ _ _ _ |>.mp (hg_cap j)).1
      rw [hα j, sub_self, unitalRiemannLiouvilleIntegral_zero_order_fun] at hcap
      have hadd := hcap.add (TauCeti.hasWeakLineDerivOn_const
        (μ := volume) (Ω := ⟨Ioo 0 T, isOpen_Ioo⟩) (v := 1) (φ 0 j))
      exact (hadd.congr_ae (Filter.Eventually.of_forall fun _ ↦ by
        simp [Pi.add_apply])).congr_ae_deriv (Filter.Eventually.of_forall fun _ ↦ by
        simp [Pi.add_apply])
    let singleCLM : Fin n → ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) := fun j ↦
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single j 1)
    have hsum_eq : ∀ v : EuclideanSpace ℝ (Fin n), ∑ j : Fin n, singleCLM j (v j) = v := by
      intro v; ext k; simp [singleCLM, Finset.sum_apply, Pi.single_apply]
    have hweak_sum := TauCeti.HasWeakLineDerivOn.sum (μ := volume) (Ω := ⟨Ioo 0 T, isOpen_Ioo⟩)
      (v := 1) (Finset.univ : Finset (Fin n)) fun j _ ↦ (hj_weak j).clm_comp (singleCLM j)
    have hweak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ φ g 1 :=
      (hweak_sum.congr_ae (Filter.Eventually.of_forall fun t ↦ hsum_eq (φ t))).congr_ae_deriv
        (Filter.Eventually.of_forall fun t ↦ hsum_eq (g t))
    have hac : AbsolutelyContinuousOnInterval φ 0 T :=
      hweak.absolutelyContinuousOnInterval hg_int hφ_cont EventuallyEq.rfl hT
    have hderiv := hweak.ae_hasDerivAt (hφ_cont.mono Ioo_subset_Icc_self) EventuallyEq.rfl hT
    refine ⟨hac, hφ0, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hderiv, hg_ae] with
      t ht_mem ht_deriv ht_eq
    exact ht_eq ▸ ht_deriv (uIoc_of_le hT ▸ Ioo_subset_Ioc_self ht_mem)
  · rintro ⟨hac, hφ0, hderiv_ae⟩
    have hφ_cont : ContinuousOn φ (Icc 0 T) := by simpa [uIcc_of_le hT] using hac.continuousOn
    have hderiv_eq : deriv φ =ᵐ[μ] fun t ↦ f (φ t) t := by
      filter_upwards [hderiv_ae] with t ht; exact ht.deriv
    have hg_lp : MemLp (fun t ↦ f (φ t) t) 1 μ := memLp_one_iff_integrable.mpr
      ((hac.integrableOn_deriv_Ioc.mono_set Ioo_subset_Ioc_self).congr hderiv_eq)
    have hweak := hac.hasWeakLineDerivOn.congr_ae_deriv hderiv_eq
    refine ⟨hφ_cont, hφ0, fun t ↦ f (φ t) t, hg_lp, fun j ↦ ?_, EventuallyEq.rfl⟩
    rw [hasWeakCaputoDeriv_iff, hα j, sub_self, unitalRiemannLiouvilleIntegral_zero_order_fun]
    have hsub := (hweak.clm_comp (EuclideanSpace.proj j)).sub (TauCeti.hasWeakLineDerivOn_const
      (μ := volume) (Ω := ⟨Ioo 0 T, isOpen_Ioo⟩) (v := 1) (φ 0 j))
    exact ⟨(hsub.congr_ae (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_ae_deriv
      (Filter.Eventually.of_forall fun _ ↦ sub_zero _),
      memLp_one_iff_integrable.mp (memLp_coord_of_memLp hg_lp j)⟩

/-- Integral formulation in the classical `α j = 1`, `p = 1` Carathéodory setting under $(C_1)$
growth. -/
theorem isClassicalCaratheodorySolution_iff_continuousOn_and_volterra {n : ℕ} {T : ℝ}
    {α : Fin n → ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {ξ : EuclideanSpace ℝ (Fin n)} {φ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hT : 0 ≤ T) (hα : ∀ j, α j = 1) (hf_car : IsCaratheodory T f)
    (hf_gr : SatisfiesGrowthLp 1 T f) :
    IsClassicalCaratheodorySolution T f ξ φ ↔
      ContinuousOn φ (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, φ t = volterraOperator α f ξ φ t := by
  rw [← isFractionalCauchySolution_one_iff_isClassicalCaratheodorySolution hT hα,
    isFractionalCauchySolution_iff]
  constructor
  · rintro ⟨hφ_cont, hφ0, g, hg_lp, hg_cap, hg_ae⟩
    refine ⟨hφ_cont, fun t ht ↦ ?_⟩
    ext j
    rw [volterraOperator_apply, hα j]
    have hj_int : IntegrableOn (fun s ↦ g s j) (Ioo 0 T) :=
      memLp_one_iff_integrable.mp (memLp_coord_of_memLp hg_lp j)
    have hcap := (hasWeakCaputoDeriv_iff _ _ _ _ |>.mp (hg_cap j)).1
    rw [hα j, sub_self, unitalRiemannLiouvilleIntegral_zero_order_fun] at hcap
    have hj_cont : ContinuousOn (fun s ↦ φ s j - φ 0 j) (Icc 0 T) :=
      ((EuclideanSpace.proj j).continuous.comp_continuousOn hφ_cont).sub continuousOn_const
    have hftc := hcap.integral_eq_sub hj_int hj_cont EventuallyEq.rfl ⟨le_rfl, hT⟩ ht
    have hj_ae : (fun s ↦ g s j) =ᵐ[volume.restrict (Ioo 0 T)] fun s ↦ f (φ s) s j := by
      filter_upwards [hg_ae] with s hs; rw [hs]
    rw [← riemannLiouvilleIntegral_congr_ae hj_ae t ht, riemannLiouvilleIntegral_one,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1, hftc, sub_self,
      sub_zero, hφ0, add_sub_cancel]
  · rintro ⟨hφ_cont, hvolt⟩
    have hnem_lp : MemLp (nemytskii f φ) 1 (volume.restrict (Ioo 0 T)) :=
      nemytskii_memLp_of_isCaratheodory_growth hf_car hf_gr (memLp_of_continuousOn_Icc 1 hφ_cont)
    refine ⟨hφ_cont, by simpa using hvolt 0 ⟨le_rfl, hT⟩, nemytskii f φ, hnem_lp, fun j ↦ ?_,
      Filter.Eventually.of_forall fun t ↦ nemytskii_apply f φ t⟩
    rw [hα j]
    exact (hasWeakCaputoDeriv_of_eqOn_add_riemannLiouvilleIntegral zero_lt_one le_rfl hT
      (memLp_one_iff_integrable.mp (memLp_coord_of_memLp hnem_lp j)) fun t ht ↦ by
        simpa [volterraOperator_apply, hα j, nemytskii_apply] using
          congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) (hvolt t ht)).2

end VolterraEquivalence

end Papers.arxiv_2505_24516
