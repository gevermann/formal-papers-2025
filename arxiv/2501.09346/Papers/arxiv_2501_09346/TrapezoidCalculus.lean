module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih-Wei Chou, Ying-Chieh Lin, Naoki Tsuge,
   "Local Existence of a Classical Solution for Quasi-Linear Hyperbolic Systems",
   arXiv:2501.09346, https://arxiv.org/abs/2501.09346. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2501_09346/README.md.
-/

public import Papers.arxiv_2501_09346.Defs
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Trapezoid $C^1$ Calculus, Multivariable Chain Rules, and Step 1 Constants (`arXiv:2501.09346`)

This module develops the three foundational calculus pillars used across Steps 1–5 of
Shih-Wei Chou, Ying-Chieh Lin, and Naoki Tsuge, *"Local Existence of a Classical Solution for
Quasi-Linear Hyperbolic Systems"* (`arXiv:2501.09346`):

1. **Trapezoid 2D $C^1$ regularity, Lipschitz bounds, and characteristic chain rule** on
   `domainD a b Λ T` from 1D horizontal and vertical fundamental-theorem-of-calculus integral
   identities.
2. **Multivariable partial derivatives** (`partialX`, `partialT`, `partialU`) via `uncurry3`,
   Fréchet derivative decomposition, operator-norm and difference bounds, and 1D chain rules for
   $y \mapsto f(y, t, w(y))$ and $s \mapsto f(x, s, w(s))$.
3. **Step 1 compact-cylinder constants extraction** (`exists_step1_constants`, `main.tex`
   lines 107–133, 218–222, 357–390) from `AssumptionA`.
-/

public section

open Set Filter Topology MeasureTheory
open scoped Matrix BigOperators NNReal

namespace Papers.arxiv_2501_09346

/-! ## 1. Trapezoid 2D $C^1$ Regularity, Lipschitz Bound, and Characteristic Chain Rule -/

/-- Candidate Fréchet derivative on $\mathbb{R} \times \mathbb{R}$ built from spatial and temporal
partial derivatives $(u_x, u_t)$: $(\delta x, \delta t) \mapsto \delta x \cdot u_x(p) + \delta t
\cdot u_t(p)$. -/
noncomputable def partialsCLM {n : ℕ} (ux ut : ℝ × ℝ → (Fin n → ℝ)) (p : ℝ × ℝ) :
    ℝ × ℝ →L[ℝ] (Fin n → ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ux p) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ut p)

/-- Defining equality for `partialsCLM`. -/
theorem partialsCLM_def {n : ℕ} (ux ut : ℝ × ℝ → (Fin n → ℝ)) (p : ℝ × ℝ) :
    partialsCLM ux ut p =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ux p) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ut p) := by rfl

/-- Evaluation of `partialsCLM` on $(\delta x, \delta t)$ at component $i$. -/
@[simp, grind =]
theorem partialsCLM_apply {n : ℕ} (ux ut : ℝ × ℝ → (Fin n → ℝ)) (p q : ℝ × ℝ) (i : Fin n) :
    partialsCLM ux ut p q i = q.1 * ux p i + q.2 * ut p i := by
  simp [partialsCLM_def]

/-- Continuity of `partialsCLM ux ut` on a set $S$ when `ux` and `ut` are continuous on $S$. -/
theorem continuousOn_partialsCLM {n : ℕ} {ux ut : ℝ × ℝ → (Fin n → ℝ)} {S : Set (ℝ × ℝ)}
    (hux : ContinuousOn ux S) (hut : ContinuousOn ut S) :
    ContinuousOn (partialsCLM ux ut) S := by
  have hL1 : Continuous fun v : Fin n → ℝ ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v :=
    ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) (Fin n → ℝ)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) |>.continuous
  have hL2 : Continuous fun v : Fin n → ℝ ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v :=
    ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) (Fin n → ℝ)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) |>.continuous
  exact (hL1.comp_continuousOn hux).add (hL2.comp_continuousOn hut)

/-- From the horizontal 1D integral identity $u(x', t)_i - u(x, t)_i = \int_x^{x'} u_x(y, t)_i\,dy$
with continuous $u_x$, $u$ has spatial partial derivative `HasDerivWithinAt` on `sliceX a b Λ t`. -/
theorem hasDerivWithinAt_sliceX_of_integral {n : ℕ} {a b Λ T : ℝ}
    {u ux : ℝ × ℝ → (Fin n → ℝ)} (hux : ContinuousOn ux (domainD a b Λ T))
    {p : ℝ × ℝ} (hp : p ∈ domainD a b Λ T) (i : Fin n)
    (hint : ∀ x' ∈ sliceX a b Λ p.2,
      u (x', p.2) i - u p i = ∫ y in p.1..x', ux (y, p.2) i) :
    HasDerivWithinAt (fun y ↦ u (y, p.2) i) (ux p i) (sliceX a b Λ p.2) p.1 := by
  have hp_mem : p.1 ∈ sliceX a b Λ p.2 :=
    mem_sliceX_iff.mpr (mem_domainD_iff.mp hp).2
  have hcont_slice : ContinuousOn (fun y ↦ ux (y, p.2) i) (sliceX a b Λ p.2) := by
    have hmap : ContinuousOn (fun y : ℝ ↦ (y, p.2)) (sliceX a b Λ p.2) :=
      continuousOn_id.prodMk continuousOn_const
    have hmaps : MapsTo (fun y : ℝ ↦ (y, p.2)) (sliceX a b Λ p.2) (domainD a b Λ T) :=
      fun y hy ↦ mem_domainD_iff.mpr ⟨(mem_domainD_iff.mp hp).1, mem_sliceX_iff.mp hy⟩
    exact (continuous_apply i).comp_continuousOn (hux.comp hmap hmaps)
  have hftc : HasDerivWithinAt (fun x' ↦ ∫ y in p.1..x', ux (y, p.2) i)
      (ux p i) (sliceX a b Λ p.2) p.1 := by
    rw [sliceX_def] at hcont_slice ⊢
    have : Fact (p.1 ∈ Icc (a + Λ * p.2) (b - Λ * p.2)) := ⟨(mem_domainD_iff.mp hp).2⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right
      IntervalIntegrable.refl
      (hcont_slice.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc p.1)
      (hcont_slice p.1 (mem_domainD_iff.mp hp).2)
  have hadd := hftc.const_add (u p i)
  refine hadd.congr_of_mem (fun x' hx' ↦ ?_) hp_mem
  linarith [hint x' hx']

/-- From the vertical 1D integral identity $u(x, t)_i - u(x, s)_i = \int_s^t u_t(x, \tau)_i\,d\tau$
with continuous $u_t$, $u$ has temporal partial derivative `HasDerivWithinAt` on `Icc 0 p.2`. -/
theorem hasDerivWithinAt_time_of_integral {n : ℕ} {a b Λ T : ℝ} (hΛ : 0 ≤ Λ)
    {u ut : ℝ × ℝ → (Fin n → ℝ)} (hut : ContinuousOn ut (domainD a b Λ T))
    {p : ℝ × ℝ} (hp : p ∈ domainD a b Λ T) (i : Fin n)
    (hint : ∀ s ∈ Icc 0 p.2,
      u p i - u (p.1, s) i = ∫ τ in s..p.2, ut (p.1, τ) i) :
    HasDerivWithinAt (fun s ↦ u (p.1, s) i) (ut p i) (Icc 0 p.2) p.2 := by
  have hp2 : p.2 ∈ Icc 0 p.2 := ⟨(mem_domainD_iff.mp hp).1.1, le_rfl⟩
  have hcont_seg : ContinuousOn (fun τ ↦ ut (p.1, τ) i) (Icc 0 p.2) := by
    have hmap : ContinuousOn (fun τ : ℝ ↦ (p.1, τ)) (Icc 0 p.2) :=
      continuousOn_const.prodMk continuousOn_id
    have hmaps : MapsTo (fun τ : ℝ ↦ (p.1, τ)) (Icc 0 p.2) (domainD a b Λ T) :=
      fun τ hτ ↦ mem_domainD_of_time_le hΛ hp hτ
    exact (continuous_apply i).comp_continuousOn (hut.comp hmap hmaps)
  have : Fact (p.2 ∈ Icc 0 p.2) := ⟨hp2⟩
  have hftc : HasDerivWithinAt (fun s ↦ ∫ τ in (0 : ℝ)..s, ut (p.1, τ) i)
      (ut p i) (Icc 0 p.2) p.2 :=
    intervalIntegral.integral_hasDerivWithinAt_right
      (hcont_seg.intervalIntegrable_of_Icc (mem_domainD_iff.mp hp).1.1)
      (hcont_seg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc p.2)
      (hcont_seg p.2 hp2)
  have hadd := hftc.const_add (u (p.1, 0) i)
  refine hadd.congr_of_mem (fun s hs ↦ ?_) hp2
  have h0 := hint 0 ⟨le_rfl, (mem_domainD_iff.mp hp).1.1⟩
  have hs' := hint s hs
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((hcont_seg.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc (μ := volume) hs.1)
    ((hcont_seg.mono (Icc_subset_Icc hs.1 le_rfl)).intervalIntegrable_of_Icc (μ := volume) hs.2)
  linarith

/-- One-dimensional affine integral remainder bound: if $|g(y) - c| \le M$ on `uIcc x₁ x₂`, then
$\left|\left(\int_{x_1}^{x_2} g(y)\,dy\right) - (x_2 - x_1) c\right| \le M |x_2 - x_1|$. -/
private theorem abs_integral_sub_mul_le {g : ℝ → ℝ} {x₁ x₂ c M : ℝ}
    (hg : ContinuousOn g (uIcc x₁ x₂)) (hM : ∀ y ∈ uIcc x₁ x₂, |g y - c| ≤ M) :
    |(∫ y in x₁..x₂, g y) - (x₂ - x₁) * c| ≤ M * |x₂ - x₁| := by
  have hsub : (∫ y in x₁..x₂, g y) - (x₂ - x₁) * c = ∫ y in x₁..x₂, (g y - c) := by
    rw [intervalIntegral.integral_sub hg.intervalIntegrable intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
  rw [hsub, ← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦
    by simpa only [Real.norm_eq_abs] using hM y (uIoc_subset_uIcc hy)

/-- If $y \in \mathrm{uIcc}\; x_1\; x_2$, then $|y - x_1| \le |x_2 - x_1|$. -/
private theorem abs_sub_le_of_mem_uIcc {x₁ x₂ y : ℝ} (hy : y ∈ uIcc x₁ x₂) :
    |y - x₁| ≤ |x₂ - x₁| := by
  rcases le_total x₁ x₂ with h | h
  · rw [uIcc_of_le h] at hy
    rw [abs_of_nonneg (sub_nonneg.mpr hy.1), abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [hy.2]
  · rw [uIcc_of_ge h] at hy
    rw [abs_of_nonpos (sub_nonpos.mpr hy.2), abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [hy.1]

/-- Unified L-shaped horizontal-vertical integral remainder estimate on `domainD a b Λ T`:
if $|u_x(r)_i - v_x| \le M_x$ and $|u_t(r)_i - v_t| \le M_t$ for all $r \in \mathcal{D}_{\Lambda,T}$
with $\|r - p\| \le \|q - p\|$, then
$|u(q)_i - u(p)_i - ((q_1 - p_1) v_x + (q_2 - p_2) v_t)| \le M_x |q_1 - p_1| + M_t |q_2 - p_2|$. -/
private theorem abs_sub_linear_le_of_integrals_domainD {n : ℕ} {a b Λ T : ℝ} (hΛ : 0 ≤ Λ)
    {u ux ut : ℝ × ℝ → (Fin n → ℝ)}
    (hux : ContinuousOn ux (domainD a b Λ T)) (hut : ContinuousOn ut (domainD a b Λ T))
    (h_horiz : ∀ r ∈ domainD a b Λ T, ∀ x' ∈ sliceX a b Λ r.2, ∀ i : Fin n,
      u (x', r.2) i - u r i = ∫ y in r.1..x', ux (y, r.2) i)
    (h_vert : ∀ r ∈ domainD a b Λ T, ∀ s ∈ Icc 0 r.2, ∀ i : Fin n,
      u r i - u (r.1, s) i = ∫ τ in s..r.2, ut (r.1, τ) i)
    {p q : ℝ × ℝ} (hp : p ∈ domainD a b Λ T) (hq : q ∈ domainD a b Λ T)
    (i : Fin n) {vx vt Mx Mt : ℝ}
    (hMx : ∀ r ∈ domainD a b Λ T, ‖r - p‖ ≤ ‖q - p‖ → |ux r i - vx| ≤ Mx)
    (hMt : ∀ r ∈ domainD a b Λ T, ‖r - p‖ ≤ ‖q - p‖ → |ut r i - vt| ≤ Mt) :
    |u q i - u p i - ((q.1 - p.1) * vx + (q.2 - p.2) * vt)| ≤
      Mx * |q.1 - p.1| + Mt * |q.2 - p.2| := by
  have hp_mem := mem_domainD_iff.mp hp
  have hq_mem := mem_domainD_iff.mp hq
  rcases le_total p.2 q.2 with hpq | hqp
  · have hq1_slice : q.1 ∈ sliceX a b Λ p.2 :=
      sliceX_anti_time hΛ hpq (mem_sliceX_iff.mpr hq_mem.2)
    have hp1_slice : p.1 ∈ sliceX a b Λ p.2 := mem_sliceX_iff.mpr hp_mem.2
    have huIcc_slice : uIcc p.1 q.1 ⊆ sliceX a b Λ p.2 :=
      (convex_sliceX a b Λ p.2).ordConnected.uIcc_subset hp1_slice hq1_slice
    have h_h := h_horiz p hp q.1 hq1_slice i
    have h_v := h_vert q hq p.2 ⟨hp_mem.1.1, hpq⟩ i
    have hdecomp : u q i - u p i - ((q.1 - p.1) * vx + (q.2 - p.2) * vt) =
        ((∫ y in p.1..q.1, ux (y, p.2) i) - (q.1 - p.1) * vx) +
          ((∫ τ in p.2..q.2, ut (q.1, τ) i) - (q.2 - p.2) * vt) := by linarith
    have hcont_h : ContinuousOn (fun y ↦ ux (y, p.2) i) (uIcc p.1 q.1) := by
      have hmap : ContinuousOn (fun y : ℝ ↦ (y, p.2)) (uIcc p.1 q.1) :=
        continuousOn_id.prodMk continuousOn_const
      have hmaps : MapsTo (fun y : ℝ ↦ (y, p.2)) (uIcc p.1 q.1) (domainD a b Λ T) :=
        fun y hy ↦ mem_domainD_iff.mpr ⟨hp_mem.1, mem_sliceX_iff.mp (huIcc_slice hy)⟩
      exact (continuous_apply i).comp_continuousOn (hux.comp hmap hmaps)
    have hcont_v : ContinuousOn (fun τ ↦ ut (q.1, τ) i) (uIcc p.2 q.2) := by
      have hmap : ContinuousOn (fun τ : ℝ ↦ (q.1, τ)) (uIcc p.2 q.2) :=
        continuousOn_const.prodMk continuousOn_id
      have hmaps : MapsTo (fun τ : ℝ ↦ (q.1, τ)) (uIcc p.2 q.2) (domainD a b Λ T) := by
        rw [uIcc_of_le hpq]
        exact fun τ hτ ↦ mem_domainD_of_time_le hΛ hq ⟨hp_mem.1.1.trans hτ.1, hτ.2⟩
      exact (continuous_apply i).comp_continuousOn (hut.comp hmap hmaps)
    have hbound_h : ∀ y ∈ uIcc p.1 q.1, |ux (y, p.2) i - vx| ≤ Mx := by
      intro y hy
      refine hMx (y, p.2) (mem_domainD_iff.mpr ⟨hp_mem.1, mem_sliceX_iff.mp (huIcc_slice hy)⟩) ?_
      rw [Prod.norm_def]
      simp only [Prod.fst_sub, Prod.snd_sub, sub_self, Real.norm_eq_abs, abs_zero]
      exact max_le ((abs_sub_le_of_mem_uIcc hy).trans (le_max_left _ _)) (norm_nonneg _)
    have hbound_v : ∀ τ ∈ uIcc p.2 q.2, |ut (q.1, τ) i - vt| ≤ Mt := by
      intro τ hτ
      have hτ' : τ ∈ Icc p.2 q.2 := by simpa only [uIcc_of_le hpq] using hτ
      refine hMt (q.1, τ) (mem_domainD_of_time_le hΛ hq ⟨hp_mem.1.1.trans hτ'.1, hτ'.2⟩) ?_
      rw [Prod.norm_def]
      simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
      exact max_le (le_max_left _ _) ((abs_sub_le_of_mem_uIcc hτ).trans (le_max_right _ _))
    rw [hdecomp]
    exact (abs_add_le _ _).trans
      (add_le_add (abs_integral_sub_mul_le hcont_h hbound_h)
        (abs_integral_sub_mul_le hcont_v hbound_v))
  · have hp1_slice : p.1 ∈ sliceX a b Λ q.2 :=
      sliceX_anti_time hΛ hqp (mem_sliceX_iff.mpr hp_mem.2)
    have hq1_slice : q.1 ∈ sliceX a b Λ q.2 := mem_sliceX_iff.mpr hq_mem.2
    have huIcc_slice : uIcc p.1 q.1 ⊆ sliceX a b Λ q.2 :=
      (convex_sliceX a b Λ q.2).ordConnected.uIcc_subset hp1_slice hq1_slice
    have hr : (p.1, q.2) ∈ domainD a b Λ T :=
      mem_domainD_of_time_le hΛ hp ⟨hq_mem.1.1, hqp⟩
    have h_v := h_vert p hp q.2 ⟨hq_mem.1.1, hqp⟩ i
    have h_h := h_horiz (p.1, q.2) hr q.1 hq1_slice i
    have hdecomp : u q i - u p i - ((q.1 - p.1) * vx + (q.2 - p.2) * vt) =
        ((∫ y in p.1..q.1, ux (y, q.2) i) - (q.1 - p.1) * vx) -
          ((∫ τ in q.2..p.2, ut (p.1, τ) i) - (p.2 - q.2) * vt) := by linarith
    have hcont_h : ContinuousOn (fun y ↦ ux (y, q.2) i) (uIcc p.1 q.1) := by
      have hmap : ContinuousOn (fun y : ℝ ↦ (y, q.2)) (uIcc p.1 q.1) :=
        continuousOn_id.prodMk continuousOn_const
      have hmaps : MapsTo (fun y : ℝ ↦ (y, q.2)) (uIcc p.1 q.1) (domainD a b Λ T) :=
        fun y hy ↦ mem_domainD_iff.mpr ⟨hq_mem.1, mem_sliceX_iff.mp (huIcc_slice hy)⟩
      exact (continuous_apply i).comp_continuousOn (hux.comp hmap hmaps)
    have hcont_v : ContinuousOn (fun τ ↦ ut (p.1, τ) i) (uIcc q.2 p.2) := by
      have hmap : ContinuousOn (fun τ : ℝ ↦ (p.1, τ)) (uIcc q.2 p.2) :=
        continuousOn_const.prodMk continuousOn_id
      have hmaps : MapsTo (fun τ : ℝ ↦ (p.1, τ)) (uIcc q.2 p.2) (domainD a b Λ T) := by
        rw [uIcc_of_le hqp]
        exact fun τ hτ ↦ mem_domainD_of_time_le hΛ hp ⟨hq_mem.1.1.trans hτ.1, hτ.2⟩
      exact (continuous_apply i).comp_continuousOn (hut.comp hmap hmaps)
    have hbound_h : ∀ y ∈ uIcc p.1 q.1, |ux (y, q.2) i - vx| ≤ Mx := by
      intro y hy
      refine hMx (y, q.2) (mem_domainD_iff.mpr ⟨hq_mem.1, mem_sliceX_iff.mp (huIcc_slice hy)⟩) ?_
      rw [Prod.norm_def]
      simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
      exact max_le ((abs_sub_le_of_mem_uIcc hy).trans (le_max_left _ _)) (le_max_right _ _)
    have hbound_v : ∀ τ ∈ uIcc q.2 p.2, |ut (p.1, τ) i - vt| ≤ Mt := by
      intro τ hτ
      have hτ_symm : τ ∈ uIcc p.2 q.2 := by simpa only [uIcc_comm] using hτ
      have hτ' : τ ∈ Icc q.2 p.2 := by simpa only [uIcc_of_le hqp] using hτ
      refine hMt (p.1, τ) (mem_domainD_of_time_le hΛ hp ⟨hq_mem.1.1.trans hτ'.1, hτ'.2⟩) ?_
      rw [Prod.norm_def]
      simp only [Prod.fst_sub, Prod.snd_sub, sub_self, Real.norm_eq_abs, abs_zero]
      exact max_le (norm_nonneg _) ((abs_sub_le_of_mem_uIcc hτ_symm).trans (le_max_right _ _))
    rw [hdecomp]
    have hle := (abs_sub _ _).trans
      (add_le_add (abs_integral_sub_mul_le hcont_h hbound_h)
        (abs_integral_sub_mul_le hcont_v hbound_v))
    simpa only [abs_sub_comm p.2 q.2] using hle

/-- Global Lipschitz bound on `domainD a b Λ T` from 1D horizontal and vertical integral
identities (`main.tex` Eq. (12) `\label{equi_u}`):
if $\|u_x(r)\| \le M_x$ and $\|u_t(r)\| \le M_t$ on $\mathcal{D}_{\Lambda, T}$, then
$\|u(q) - u(p)\| \le M_x |q_1 - p_1| + M_t |q_2 - p_2| \le (M_x + M_t) \|q - p\|$. -/
theorem norm_sub_le_of_integrals_domainD {n : ℕ} {a b Λ T : ℝ} (hΛ : 0 ≤ Λ)
    {u ux ut : ℝ × ℝ → (Fin n → ℝ)}
    (hux : ContinuousOn ux (domainD a b Λ T)) (hut : ContinuousOn ut (domainD a b Λ T))
    (h_horiz : ∀ r ∈ domainD a b Λ T, ∀ x' ∈ sliceX a b Λ r.2, ∀ i : Fin n,
      u (x', r.2) i - u r i = ∫ y in r.1..x', ux (y, r.2) i)
    (h_vert : ∀ r ∈ domainD a b Λ T, ∀ s ∈ Icc 0 r.2, ∀ i : Fin n,
      u r i - u (r.1, s) i = ∫ τ in s..r.2, ut (r.1, τ) i)
    {Mx Mt : ℝ} (hMx_nonneg : 0 ≤ Mx) (hMt_nonneg : 0 ≤ Mt)
    (hMx : ∀ r ∈ domainD a b Λ T, ‖ux r‖ ≤ Mx)
    (hMt : ∀ r ∈ domainD a b Λ T, ‖ut r‖ ≤ Mt)
    {p q : ℝ × ℝ} (hp : p ∈ domainD a b Λ T) (hq : q ∈ domainD a b Λ T) :
    ‖u q - u p‖ ≤ Mx * |q.1 - p.1| + Mt * |q.2 - p.2| ∧
      ‖u q - u p‖ ≤ (Mx + Mt) * ‖q - p‖ := by
  have h1 : ‖u q - u p‖ ≤ Mx * |q.1 - p.1| + Mt * |q.2 - p.2| := by
    refine pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun i ↦ ?_
    have hcomp := abs_sub_linear_le_of_integrals_domainD hΛ hux hut h_horiz h_vert hp hq i
      (vx := 0) (vt := 0)
      (fun r hr _ ↦ by
        simpa only [sub_zero] using (abs_apply_le_norm_and_vecL1Norm (ux r) i).1.trans (hMx r hr))
      (fun r hr _ ↦ by
        simpa only [sub_zero] using (abs_apply_le_norm_and_vecL1Norm (ut r) i).1.trans (hMt r hr))
    simpa only [Pi.sub_apply, Real.norm_eq_abs, mul_zero, add_zero, sub_zero] using hcomp
  refine ⟨h1, h1.trans ?_⟩
  have hfst : |q.1 - p.1| ≤ ‖q - p‖ := le_max_left |q.1 - p.1| |q.2 - p.2|
  have hsnd : |q.2 - p.2| ≤ ‖q - p‖ := le_max_right |q.1 - p.1| |q.2 - p.2|
  nlinarith

/-- Joint 2D Fréchet differentiability `HasFDerivWithinAt` on `domainD a b Λ T` from 1D horizontal
and vertical FTC integral identities with continuous partial derivatives $(u_x, u_t)$. -/
theorem hasFDerivWithinAt_domainD_of_integrals {n : ℕ} {a b Λ T : ℝ} (hΛ : 0 ≤ Λ)
    {u ux ut : ℝ × ℝ → (Fin n → ℝ)}
    (hux : ContinuousOn ux (domainD a b Λ T)) (hut : ContinuousOn ut (domainD a b Λ T))
    (h_horiz : ∀ r ∈ domainD a b Λ T, ∀ x' ∈ sliceX a b Λ r.2, ∀ i : Fin n,
      u (x', r.2) i - u r i = ∫ y in r.1..x', ux (y, r.2) i)
    (h_vert : ∀ r ∈ domainD a b Λ T, ∀ s ∈ Icc 0 r.2, ∀ i : Fin n,
      u r i - u (r.1, s) i = ∫ τ in s..r.2, ut (r.1, τ) i)
    {p : ℝ × ℝ} (hp : p ∈ domainD a b Λ T) :
    HasFDerivWithinAt u (partialsCLM ux ut p) (domainD a b Λ T) p := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hux_p : Tendsto ux (𝓝[domainD a b Λ T] p) (𝓝 (ux p)) := hux p hp
  have hut_p : Tendsto ut (𝓝[domainD a b Λ T] p) (𝓝 (ut p)) := hut p hp
  rw [Metric.tendsto_nhdsWithin_nhds] at hux_p hut_p
  rcases hux_p (ε / 2) hε2 with ⟨δ₁, hδ₁_pos, hδ₁⟩
  rcases hut_p (ε / 2) hε2 with ⟨δ₂, hδ₂_pos, hδ₂⟩
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun q hdist hq ↦ ?_⟩
  rw [dist_eq_norm] at hdist
  refine pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun i ↦ ?_
  have hcomp := abs_sub_linear_le_of_integrals_domainD hΛ hux hut h_horiz h_vert hp hq i
    (vx := ux p i) (vt := ut p i) (Mx := ε / 2) (Mt := ε / 2)
    (fun r hr hrp ↦ by
      have hr_lt : dist r p < δ₁ := by
        rw [dist_eq_norm]
        exact lt_of_le_of_lt hrp (lt_of_lt_of_le hdist (min_le_left _ _))
      have hnorm := (hδ₁ hr hr_lt).le
      rw [dist_eq_norm] at hnorm
      exact (abs_apply_le_norm_and_vecL1Norm (ux r - ux p) i).1.trans hnorm)
    (fun r hr hrp ↦ by
      have hr_lt : dist r p < δ₂ := by
        rw [dist_eq_norm]
        exact lt_of_le_of_lt hrp (lt_of_lt_of_le hdist (min_le_right _ _))
      have hnorm := (hδ₂ hr hr_lt).le
      rw [dist_eq_norm] at hnorm
      exact (abs_apply_le_norm_and_vecL1Norm (ut r - ut p) i).1.trans hnorm)
  have hfst : |q.1 - p.1| ≤ ‖q - p‖ := le_max_left |q.1 - p.1| |q.2 - p.2|
  have hsnd : |q.2 - p.2| ≤ ‖q - p‖ := le_max_right |q.1 - p.1| |q.2 - p.2|
  simp only [Pi.sub_apply, partialsCLM_apply, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
  nlinarith

/-- Full $C^1$ regularity `ContDiffOn ℝ 1` on `domainD a b Λ T` from 1D horizontal and vertical
FTC integral identities with continuous partial derivatives $(u_x, u_t)$. -/
theorem contDiffOn_one_domainD_of_integrals {n : ℕ} {a b Λ T : ℝ}
    (hΛ : 0 ≤ Λ) (hT : 0 < T) (hΛT : 2 * Λ * T < b - a)
    {u ux ut : ℝ × ℝ → (Fin n → ℝ)}
    (hux : ContinuousOn ux (domainD a b Λ T)) (hut : ContinuousOn ut (domainD a b Λ T))
    (h_horiz : ∀ r ∈ domainD a b Λ T, ∀ x' ∈ sliceX a b Λ r.2, ∀ i : Fin n,
      u (x', r.2) i - u r i = ∫ y in r.1..x', ux (y, r.2) i)
    (h_vert : ∀ r ∈ domainD a b Λ T, ∀ s ∈ Icc 0 r.2, ∀ i : Fin n,
      u r i - u (r.1, s) i = ∫ τ in s..r.2, ut (r.1, τ) i) :
    ContDiffOn ℝ 1 u (domainD a b Λ T) := by
  have huniq : UniqueDiffOn ℝ (domainD a b Λ T) := uniqueDiffOn_domainD hΛ hT hΛT
  have hfderiv : ∀ p ∈ domainD a b Λ T,
      HasFDerivWithinAt u (partialsCLM ux ut p) (domainD a b Λ T) p :=
    fun p hp ↦ hasFDerivWithinAt_domainD_of_integrals hΛ hux hut h_horiz h_vert hp
  have hdiff : DifferentiableOn ℝ u (domainD a b Λ T) :=
    fun p hp ↦ (hfderiv p hp).differentiableWithinAt
  have hcont_fderiv : ContDiffOn ℝ 0
      (fun p ↦ fderivWithin ℝ u (domainD a b Λ T) p) (domainD a b Λ T) := by
    refine (contDiffOn_zero.mpr (continuousOn_partialsCLM hux hut)).congr fun p hp ↦ ?_
    exact (hfderiv p hp).fderivWithin (huniq p hp)
  exact contDiffOn_succ_of_fderivWithin (n := 0) hdiff (by simp) hcont_fderiv

/-- Chain rule along a characteristic curve $s \mapsto (\gamma(s), s)$ in `domainD a b Λ T`:
$\frac{d}{d\tau} u_i(\gamma(\tau), \tau) = u_{x, i}(\gamma(\tau), \tau) \gamma'(\tau) +
u_{t, i}(\gamma(\tau), \tau)$. -/
theorem hasDerivWithinAt_along_curve_domainD {n : ℕ} {a b Λ T : ℝ}
    {u ux ut : ℝ × ℝ → (Fin n → ℝ)} {γ : ℝ → ℝ} {γ' τ : ℝ} {S : Set ℝ}
    (hu : HasFDerivWithinAt u (partialsCLM ux ut (γ τ, τ)) (domainD a b Λ T) (γ τ, τ))
    (hγ : HasDerivWithinAt γ γ' S τ)
    (hmaps : MapsTo (fun s ↦ (γ s, s)) S (domainD a b Λ T)) (i : Fin n) :
    HasDerivWithinAt (fun s ↦ u (γ s, s) i)
      (ux (γ τ, τ) i * γ' + ut (γ τ, τ) i) S τ := by
  have hcurve : HasDerivWithinAt (fun s ↦ (γ s, s)) (γ', 1) S τ := by
    have h1 := (hγ.hasFDerivWithinAt.prodMk
      (hasDerivWithinAt_id τ S).hasFDerivWithinAt).hasDerivWithinAt
    simpa using h1
  have hcomp : HasDerivWithinAt (u ∘ fun s ↦ (γ s, s))
      (partialsCLM ux ut (γ τ, τ) (γ', 1)) S τ :=
    hu.comp_hasDerivWithinAt (f := fun s ↦ (γ s, s)) τ hcurve hmaps
  have hproj := (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt τ hcomp
  refine hproj.congr_deriv ?_
  simp only [ContinuousLinearMap.proj_apply, partialsCLM_apply]
  ring

/-! ## 2. Multivariable Partial Derivatives (`partialX`, `partialT`, `partialU`) and Chain Rule -/

/-- Uncurried tuple version of $f : \mathbb{R} \to \mathbb{R} \to (\mathrm{Fin}\, n \to \mathbb{R})
\to \mathbb{R}$ on $\mathbb{R} \times \mathbb{R} \times (\mathrm{Fin}\, n \to \mathbb{R})$. -/
def uncurry3 {n : ℕ} (f : ℝ → ℝ → (Fin n → ℝ) → ℝ) (p : ℝ × ℝ × (Fin n → ℝ)) : ℝ :=
  f p.1 p.2.1 p.2.2

/-- Defining equality for `uncurry3`. -/
theorem uncurry3_def {n : ℕ} (f : ℝ → ℝ → (Fin n → ℝ) → ℝ) (p : ℝ × ℝ × (Fin n → ℝ)) :
    uncurry3 f p = f p.1 p.2.1 p.2.2 := by rfl

/-- Evaluation of `uncurry3` on a triple $(x, t, u)$. -/
@[simp, grind =]
theorem uncurry3_apply {n : ℕ} (f : ℝ → ℝ → (Fin n → ℝ) → ℝ) (x t : ℝ) (u : Fin n → ℝ) :
    uncurry3 f (x, t, u) = f x t u := by rfl

/-- Coordinate unit vector $(1, 0, 0)$ in $\mathbb{R} \times \mathbb{R} \times
(\mathrm{Fin}\, n \to \mathbb{R})$ has norm at most $1$. -/
private theorem norm_eX_le_one (n : ℕ) :
    ‖((1 : ℝ), (0 : ℝ), (0 : Fin n → ℝ))‖ ≤ 1 := by
  simp [Prod.norm_def]

/-- Coordinate unit vector $(0, 1, 0)$ in $\mathbb{R} \times \mathbb{R} \times
(\mathrm{Fin}\, n \to \mathbb{R})$ has norm at most $1$. -/
private theorem norm_eT_le_one (n : ℕ) :
    ‖((0 : ℝ), (1 : ℝ), (0 : Fin n → ℝ))‖ ≤ 1 := by
  simp [Prod.norm_def]

/-- Coordinate unit vector $(0, 0, e_j)$ in $\mathbb{R} \times \mathbb{R} \times
(\mathrm{Fin}\, n \to \mathbb{R})$ has norm at most $1$. -/
private theorem norm_eU_le_one {n : ℕ} (j : Fin n) :
    ‖((0 : ℝ), (0 : ℝ), (Pi.single j (1 : ℝ) : Fin n → ℝ))‖ ≤ 1 := by
  rw [Prod.norm_def, Prod.norm_def]
  refine max_le (by simp) (max_le (by simp) ?_)
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ ?_
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [Pi.single_eq_of_ne hkj]

/-- Operator-norm bound on evaluations of a continuous linear functional $L$ on
$\mathbb{R} \times \mathbb{R} \times (\mathrm{Fin}\, n \to \mathbb{R})$ along the $(x, t, u)$
coordinate directions. -/
private theorem clm_coord_bounds {n : ℕ} (L : (ℝ × ℝ × (Fin n → ℝ)) →L[ℝ] ℝ) :
    |L (1, 0, 0)| ≤ ‖L‖ ∧
      |L (0, 1, 0)| ≤ ‖L‖ ∧
      ‖fun j : Fin n ↦ L (0, 0, Pi.single j 1)‖ ≤ ‖L‖ := by
  refine ⟨?_, ?_, ?_⟩
  · calc |L (1, 0, 0)| = ‖L (1, 0, 0)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖L‖ * ‖((1 : ℝ), (0 : ℝ), (0 : Fin n → ℝ))‖ := L.le_opNorm _
      _ ≤ ‖L‖ * 1 := mul_le_mul_of_nonneg_left (norm_eX_le_one n) (norm_nonneg L)
      _ = ‖L‖ := mul_one _
  · calc |L (0, 1, 0)| = ‖L (0, 1, 0)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖L‖ * ‖((0 : ℝ), (1 : ℝ), (0 : Fin n → ℝ))‖ := L.le_opNorm _
      _ ≤ ‖L‖ * 1 := mul_le_mul_of_nonneg_left (norm_eT_le_one n) (norm_nonneg L)
      _ = ‖L‖ := mul_one _
  · refine pi_norm_le_iff_of_nonneg (norm_nonneg L) |>.mpr fun j ↦ ?_
    calc ‖L (0, 0, (Pi.single j (1 : ℝ) : Fin n → ℝ))‖
      _ ≤ ‖L‖ * ‖((0 : ℝ), (0 : ℝ), (Pi.single j (1 : ℝ) : Fin n → ℝ))‖ := L.le_opNorm _
      _ ≤ ‖L‖ * 1 := mul_le_mul_of_nonneg_left (norm_eU_le_one j) (norm_nonneg L)
      _ = ‖L‖ := mul_one _

/-- For $C^1$ `uncurry3 f`, `partialX f x t u` equals the Fréchet derivative of `uncurry3 f` at
$(x, t, u)$ applied to $(1, 0, 0)$. -/
theorem partialX_eq_fderiv {n : ℕ} {f : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 (uncurry3 f)) (x t : ℝ) (u : Fin n → ℝ) :
    partialX f x t u = fderiv ℝ (uncurry3 f) (x, t, u) (1, 0, 0) := by
  rw [partialX_def]
  have hemb : HasDerivAt (fun y : ℝ ↦ (y, t, u)) (1, (0 : ℝ), (0 : Fin n → ℝ)) x := by
    have h1 := ((hasDerivAt_id x).hasFDerivAt.prodMk
      ((hasDerivAt_const x t).hasFDerivAt.prodMk
        (hasDerivAt_const x u).hasFDerivAt)).hasDerivAt
    simpa using h1
  have hcomp := (hf.differentiable one_ne_zero (x, t, u)).hasFDerivAt.comp_hasDerivAt x hemb
  exact hcomp.deriv

/-- For $C^1$ `uncurry3 f`, `partialT f x t u` equals the Fréchet derivative of `uncurry3 f` at
$(x, t, u)$ applied to $(0, 1, 0)$. -/
theorem partialT_eq_fderiv {n : ℕ} {f : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 (uncurry3 f)) (x t : ℝ) (u : Fin n → ℝ) :
    partialT f x t u = fderiv ℝ (uncurry3 f) (x, t, u) (0, 1, 0) := by
  rw [partialT_def]
  have hemb : HasDerivAt (fun s : ℝ ↦ (x, s, u)) ((0 : ℝ), (1 : ℝ), (0 : Fin n → ℝ)) t := by
    have h1 := ((hasDerivAt_const t x).hasFDerivAt.prodMk
      ((hasDerivAt_id t).hasFDerivAt.prodMk
        (hasDerivAt_const t u).hasFDerivAt)).hasDerivAt
    simpa using h1
  have hcomp := (hf.differentiable one_ne_zero (x, t, u)).hasFDerivAt.comp_hasDerivAt t hemb
  exact hcomp.deriv

/-- For $C^1$ `uncurry3 f`, `partialU f x t u j` equals the Fréchet derivative of `uncurry3 f` at
$(x, t, u)$ applied to $(0, 0, e_j)$. -/
theorem partialU_eq_fderiv {n : ℕ} {f : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 (uncurry3 f)) (x t : ℝ) (u : Fin n → ℝ) (j : Fin n) :
    partialU f x t u j = fderiv ℝ (uncurry3 f) (x, t, u) (0, 0, Pi.single j 1) := by
  rw [partialU_def]
  have hemb : HasFDerivAt (fun w : Fin n → ℝ ↦ (x, t, w))
      ((0 : (Fin n → ℝ) →L[ℝ] ℝ).prod
        ((0 : (Fin n → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Fin n → ℝ)))) u :=
    (hasFDerivAt_const x u).prodMk ((hasFDerivAt_const t u).prodMk (hasFDerivAt_id u))
  have hcomp := (hf.differentiable one_ne_zero (x, t, u)).hasFDerivAt.comp u hemb
  change (fderiv ℝ (uncurry3 f ∘ fun w ↦ (x, t, w)) u) (Pi.single j 1) = _
  rw [hcomp.fderiv]
  rfl

/-- Decomposition of `fderiv ℝ (uncurry3 f) (x, t, u) (dx, dt, du)` into partial derivatives
`partialX`, `partialT`, and `partialU`. -/
theorem fderiv_uncurry3_apply {n : ℕ} {f : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 (uncurry3 f)) (x t : ℝ) (u : Fin n → ℝ)
    (dx dt : ℝ) (du : Fin n → ℝ) :
    fderiv ℝ (uncurry3 f) (x, t, u) (dx, dt, du) =
      partialX f x t u * dx + partialT f x t u * dt + dotVec (partialU f x t u) du := by
  have hdecomp : (dx, dt, du) =
      dx • ((1 : ℝ), (0 : ℝ), (0 : Fin n → ℝ)) +
        dt • ((0 : ℝ), (1 : ℝ), (0 : Fin n → ℝ)) +
        ∑ j : Fin n, du j • ((0 : ℝ), (0 : ℝ), (Pi.single j (1 : ℝ) : Fin n → ℝ)) := by
    ext
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, Prod.fst_sum]
    · rename_i k
      simp [Prod.snd_sum, Pi.single_apply]
  have hL := congrArg (fderiv ℝ (uncurry3 f) (x, t, u)) hdecomp
  rw [map_add, map_add, map_smul, map_smul, map_sum] at hL
  simp only [smul_eq_mul, ← partialX_eq_fderiv hf, ← partialT_eq_fderiv hf,
    map_smul, ← partialU_eq_fderiv hf] at hL
  rw [hL, dotVec_def]
  ring_nf
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ ↦ by ring)

/-- Continuity of `partialX f` on $\mathbb{R} \times \mathbb{R} \times (\mathrm{Fin}\, n \to
\mathbb{R})$ when `uncurry3 f` is $C^1$. -/
theorem continuous_partialX {n : ℕ} {f : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 (uncurry3 f)) :
    Continuous (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ partialX f p.1 p.2.1 p.2.2) := by
  have h : (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ partialX f p.1 p.2.1 p.2.2) =
      fun p ↦ fderiv ℝ (uncurry3 f) p (1, 0, 0) := by
    ext p
    exact partialX_eq_fderiv hf p.1 p.2.1 p.2.2
  rw [h]
  exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- Continuity of `partialT f` on $\mathbb{R} \times \mathbb{R} \times (\mathrm{Fin}\, n \to
\mathbb{R})$ when `uncurry3 f` is $C^1$. -/
theorem continuous_partialT {n : ℕ} {f : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 (uncurry3 f)) :
    Continuous (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ partialT f p.1 p.2.1 p.2.2) := by
  have h : (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ partialT f p.1 p.2.1 p.2.2) =
      fun p ↦ fderiv ℝ (uncurry3 f) p (0, 1, 0) := by
    ext p
    exact partialT_eq_fderiv hf p.1 p.2.1 p.2.2
  rw [h]
  exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- Continuity of `partialU f` on $\mathbb{R} \times \mathbb{R} \times (\mathrm{Fin}\, n \to
\mathbb{R})$ when `uncurry3 f` is $C^1$. -/
theorem continuous_partialU {n : ℕ} {f : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 (uncurry3 f)) :
    Continuous (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ partialU f p.1 p.2.1 p.2.2) := by
  refine continuous_pi fun j ↦ ?_
  have h : (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ partialU f p.1 p.2.1 p.2.2 j) =
      fun p ↦ fderiv ℝ (uncurry3 f) p (0, 0, Pi.single j 1) := by
    ext p
    exact partialU_eq_fderiv hf p.1 p.2.1 p.2.2 j
  rw [h]
  exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- `|partialX f x t u|` is bounded by the operator norm `‖fderiv ℝ (uncurry3 f) (x, t, u)‖`. -/
theorem abs_partialX_le_norm_fderiv {n : ℕ} {f : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 (uncurry3 f)) (x t : ℝ) (u : Fin n → ℝ) :
    |partialX f x t u| ≤ ‖fderiv ℝ (uncurry3 f) (x, t, u)‖ := by
  rw [partialX_eq_fderiv hf]
  exact (clm_coord_bounds (fderiv ℝ (uncurry3 f) (x, t, u))).1

/-- `|partialT f x t u|` is bounded by the operator norm `‖fderiv ℝ (uncurry3 f) (x, t, u)‖`. -/
theorem abs_partialT_le_norm_fderiv {n : ℕ} {f : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 (uncurry3 f)) (x t : ℝ) (u : Fin n → ℝ) :
    |partialT f x t u| ≤ ‖fderiv ℝ (uncurry3 f) (x, t, u)‖ := by
  rw [partialT_eq_fderiv hf]
  exact (clm_coord_bounds (fderiv ℝ (uncurry3 f) (x, t, u))).2.1

/-- `‖partialU f x t u‖` is bounded by the operator norm `‖fderiv ℝ (uncurry3 f) (x, t, u)‖`. -/
theorem norm_partialU_le_norm_fderiv {n : ℕ} {f : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 (uncurry3 f)) (x t : ℝ) (u : Fin n → ℝ) :
    ‖partialU f x t u‖ ≤ ‖fderiv ℝ (uncurry3 f) (x, t, u)‖ := by
  have h : partialU f x t u =
      fun j ↦ fderiv ℝ (uncurry3 f) (x, t, u) (0, 0, Pi.single j 1) := by
    ext j
    exact partialU_eq_fderiv hf x t u j
  rw [h]
  exact (clm_coord_bounds (fderiv ℝ (uncurry3 f) (x, t, u))).2.2

/-- Difference of `partialX f` at two points $p, q$ is bounded by the operator-norm difference of
`fderiv ℝ (uncurry3 f)`. -/
theorem abs_partialX_sub_le {n : ℕ} {f : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 (uncurry3 f)) (p q : ℝ × ℝ × (Fin n → ℝ)) :
    |partialX f p.1 p.2.1 p.2.2 - partialX f q.1 q.2.1 q.2.2| ≤
      ‖fderiv ℝ (uncurry3 f) p - fderiv ℝ (uncurry3 f) q‖ := by
  rw [partialX_eq_fderiv hf, partialX_eq_fderiv hf]
  exact (clm_coord_bounds (fderiv ℝ (uncurry3 f) p - fderiv ℝ (uncurry3 f) q)).1

/-- Difference of `partialT f` at two points $p, q$ is bounded by the operator-norm difference of
`fderiv ℝ (uncurry3 f)`. -/
theorem abs_partialT_sub_le {n : ℕ} {f : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 (uncurry3 f)) (p q : ℝ × ℝ × (Fin n → ℝ)) :
    |partialT f p.1 p.2.1 p.2.2 - partialT f q.1 q.2.1 q.2.2| ≤
      ‖fderiv ℝ (uncurry3 f) p - fderiv ℝ (uncurry3 f) q‖ := by
  rw [partialT_eq_fderiv hf, partialT_eq_fderiv hf]
  exact (clm_coord_bounds (fderiv ℝ (uncurry3 f) p - fderiv ℝ (uncurry3 f) q)).2.1

/-- Difference of `partialU f` at two points $p, q$ is bounded by the operator-norm difference of
`fderiv ℝ (uncurry3 f)`. -/
theorem norm_partialU_sub_le {n : ℕ} {f : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 (uncurry3 f)) (p q : ℝ × ℝ × (Fin n → ℝ)) :
    ‖partialU f p.1 p.2.1 p.2.2 - partialU f q.1 q.2.1 q.2.2‖ ≤
      ‖fderiv ℝ (uncurry3 f) p - fderiv ℝ (uncurry3 f) q‖ := by
  have h : partialU f p.1 p.2.1 p.2.2 - partialU f q.1 q.2.1 q.2.2 =
      fun j ↦ (fderiv ℝ (uncurry3 f) p - fderiv ℝ (uncurry3 f) q) (0, 0, Pi.single j 1) := by
    ext j
    simp [partialU_eq_fderiv hf]
  rw [h]
  exact (clm_coord_bounds (fderiv ℝ (uncurry3 f) p - fderiv ℝ (uncurry3 f) q)).2.2

/-- Spatial chain rule for $y \mapsto f(y, t, w(y))$ on a set $S \subseteq \mathbb{R}$:
$\frac{d}{dy} f(y, t, w(y))\big|_{y=x} = f_x(x, t, w(x)) + f_u(x, t, w(x)) \cdot w'(x)$. -/
theorem hasDerivWithinAt_partialX_comp {n : ℕ} {f : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 (uncurry3 f)) {w : ℝ → (Fin n → ℝ)} {w' : Fin n → ℝ}
    {S : Set ℝ} {x : ℝ} (t : ℝ)
    (hw : ∀ j : Fin n, HasDerivWithinAt (fun y ↦ w y j) (w' j) S x) :
    HasDerivWithinAt (fun y ↦ f y t (w y))
      (partialX f x t (w x) + dotVec (partialU f x t (w x)) w') S x := by
  have hw_fderiv : HasFDerivWithinAt w (ContinuousLinearMap.pi fun j ↦
      ContinuousLinearMap.toSpanSingleton ℝ (w' j)) S x :=
    hasFDerivWithinAt_pi'.mpr fun j ↦ (hw j).hasFDerivWithinAt
  have hcurve : HasDerivWithinAt (fun y ↦ (y, t, w y)) (1, 0, w') S x := by
    have h1 := ((hasDerivWithinAt_id x S).hasFDerivWithinAt.prodMk
      ((hasDerivWithinAt_const x S t).hasFDerivWithinAt.prodMk hw_fderiv)).hasDerivWithinAt
    refine h1.congr_deriv ?_
    ext <;> simp
  have hcomp := (hf.differentiable one_ne_zero (x, t, w x)).hasFDerivAt.comp_hasDerivWithinAt
    (f := fun y ↦ (y, t, w y)) x hcurve
  refine hcomp.congr_deriv ?_
  rw [fderiv_uncurry3_apply hf x t (w x) 1 0 w']
  ring

/-- Temporal chain rule for $s \mapsto f(x, s, w(s))$ on a set $S \subseteq \mathbb{R}$:
$\frac{d}{ds} f(x, s, w(s))\big|_{s=t} = f_t(x, t, w(t)) + f_u(x, t, w(t)) \cdot w'(t)$. -/
theorem hasDerivWithinAt_partialT_comp {n : ℕ} {f : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 (uncurry3 f)) {w : ℝ → (Fin n → ℝ)} {w' : Fin n → ℝ}
    {S : Set ℝ} (x : ℝ) {t : ℝ}
    (hw : ∀ j : Fin n, HasDerivWithinAt (fun s ↦ w s j) (w' j) S t) :
    HasDerivWithinAt (fun s ↦ f x s (w s))
      (partialT f x t (w t) + dotVec (partialU f x t (w t)) w') S t := by
  have hw_fderiv : HasFDerivWithinAt w (ContinuousLinearMap.pi fun j ↦
      ContinuousLinearMap.toSpanSingleton ℝ (w' j)) S t :=
    hasFDerivWithinAt_pi'.mpr fun j ↦ (hw j).hasFDerivWithinAt
  have hcurve : HasDerivWithinAt (fun s ↦ (x, s, w s)) (0, 1, w') S t := by
    have h1 := ((hasDerivWithinAt_const t S x).hasFDerivWithinAt.prodMk
      ((hasDerivWithinAt_id t S).hasFDerivWithinAt.prodMk hw_fderiv)).hasDerivWithinAt
    refine h1.congr_deriv ?_
    ext <;> simp
  have hcomp := (hf.differentiable one_ne_zero (x, t, w t)).hasFDerivAt.comp_hasDerivWithinAt
    (f := fun s ↦ (x, s, w s)) t hcurve
  refine hcomp.congr_deriv ?_
  rw [fderiv_uncurry3_apply hf x t (w t) 0 1 w']
  ring

/-! ## 3. Step 1 Compact-Cylinder Constants Extraction -/

/-- For a finite family of continuous maps $g_i : \alpha \to E$ on a compact set $K$, there exists a
strictly positive constant $M > 0$ bounding $\|g_i(x)\| \le M$ for all $x \in K$ and $i$. -/
private theorem exists_pos_norm_bound_on_compact {α E : Type*} [TopologicalSpace α]
    [SeminormedAddCommGroup E] {K : Set α} (hK : IsCompact K) {n : ℕ}
    {g : Fin n → α → E} (hg : ∀ i, Continuous (g i)) :
    ∃ M > 0, ∀ x ∈ K, ∀ i : Fin n, ‖g i x‖ ≤ M := by
  let φ : α → ℝ := fun x ↦ ∑ j : Fin n, ‖g j x‖
  have hφ : Continuous φ := by
    have : ∀ j : Fin n, Continuous (fun x ↦ ‖g j x‖) := fun j ↦ (hg j).norm
    fun_prop
  rcases (hK.image hφ).bddAbove with ⟨B, hB⟩
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right B 1), fun x hx i ↦ ?_⟩
  have h1 : ‖g i x‖ ≤ φ x :=
    Finset.single_le_sum (fun j _ ↦ norm_nonneg (g j x)) (Finset.mem_univ i)
  have h2 : φ x ≤ B := hB ⟨x, hx, rfl⟩
  exact (h1.trans h2).trans (le_max_left B 1)

/-- For a finite family of locally Lipschitz maps $g_i : \alpha \to E$ on a compact set $K$, there
exists a strictly positive Lipschitz constant $L > 0$ on $K$ uniform in $i$. -/
private theorem exists_pos_lipschitz_bound_on_compact {α E : Type*}
    [SeminormedAddCommGroup α] [SeminormedAddCommGroup E] {K : Set α} (hK : IsCompact K)
    {n : ℕ} {g : Fin n → α → E} (hg : ∀ i, LocallyLipschitz (g i)) :
    ∃ L > 0, ∀ p ∈ K, ∀ q ∈ K, ∀ i : Fin n, ‖g i p - g i q‖ ≤ L * ‖p - q‖ := by
  have hlip : ∀ i : Fin n, ∃ Ki : ℝ≥0, LipschitzOnWith Ki (g i) K := fun i ↦
    (hg i).locallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  choose K_fn hK_fn using hlip
  let L : ℝ := (∑ j : Fin n, (K_fn j : ℝ)) + 1
  have hL_pos : 0 < L := by
    have : 0 ≤ ∑ j : Fin n, (K_fn j : ℝ) := Finset.sum_nonneg fun j _ ↦ (K_fn j).coe_nonneg
    linarith
  refine ⟨L, hL_pos, fun p hp q hq i ↦ ?_⟩
  have hKi := (lipschitzOnWith_iff_norm_sub_le.mp (hK_fn i)) hp hq
  have hle : (K_fn i : ℝ) ≤ L := by
    have hsum : (K_fn i : ℝ) ≤ ∑ j : Fin n, (K_fn j : ℝ) :=
      Finset.single_le_sum (fun j _ ↦ (K_fn j).coe_nonneg) (Finset.mem_univ i)
    linarith
  exact hKi.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg (p - q)))

/-- Extraction of the Step 1 compact-cylinder constants $\Lambda, C_1, C_2, C_3, L_{\mathrm{der}}
> 0$ from `AssumptionA` (`main.tex` lines 107–133, 218–222, 357–390, Eqs. (7)–(8)
`\label{ubar}`). -/
theorem exists_step1_constants {n : ℕ} {a b : ℝ}
    {A : ℝ → ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {uBar : ℝ → (Fin n → ℝ)} (hA : AssumptionA a b A h uBar) :
    let C₀ := constC0 a b uBar
    ∃ (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ) (Λ C₁ C₂ C₃ L_der : ℝ),
      0 < Λ ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧ 0 < L_der ∧
      (∀ x t u, A x t u = diagMatrix lam x t u) ∧
      (∀ i : Fin n, ContDiff ℝ 1 (uncurry3 (lam i))) ∧
      (∀ i : Fin n, ContDiff ℝ 1 (uncurry3 (fun x t u ↦ h x t u i))) ∧
      (∀ p ∈ compactBox a b C₀, ∀ i : Fin n, |lam i p.1 p.2.1 p.2.2| ≤ Λ) ∧
      (∀ i : Fin n, Continuous (fun x ↦ deriv (fun y ↦ uBar y i) x)) ∧
      (∀ x ∈ Icc a b, ∀ i : Fin n,
        HasDerivAt (fun y ↦ uBar y i) (deriv (fun y ↦ uBar y i) x) x ∧
        |deriv (fun y ↦ uBar y i) x| ≤ C₁ ∧
        |h x 0 (uBar x) i - lam i x 0 (uBar x) * deriv (fun y ↦ uBar y i) x| ≤ C₁) ∧
      (∀ p ∈ compactBox a b C₀, ∀ i : Fin n,
        |partialX (fun x t u ↦ h x t u i) p.1 p.2.1 p.2.2| ≤ C₂ ∧
        |partialT (fun x t u ↦ h x t u i) p.1 p.2.1 p.2.2| ≤ C₂ ∧
        ‖partialU (fun x t u ↦ h x t u i) p.1 p.2.1 p.2.2‖ +
          |partialX (lam i) p.1 p.2.1 p.2.2| ≤ C₂ ∧
        ‖partialU (fun x t u ↦ h x t u i) p.1 p.2.1 p.2.2‖ +
          |partialT (lam i) p.1 p.2.1 p.2.2| ≤ C₂ ∧
        ‖partialU (lam i) p.1 p.2.1 p.2.2‖ ≤ C₂) ∧
      (∀ p ∈ compactBox a b C₀, ∀ q ∈ compactBox a b C₀, ∀ i : Fin n,
        |lam i p.1 p.2.1 p.2.2 - lam i q.1 q.2.1 q.2.2| ≤ C₃ * ‖p - q‖ ∧
        |h p.1 p.2.1 p.2.2 i - h q.1 q.2.1 q.2.2 i| ≤ C₃ * ‖p - q‖ ∧
        ‖fderiv ℝ (uncurry3 (lam i)) p - fderiv ℝ (uncurry3 (lam i)) q‖ ≤ L_der * ‖p - q‖ ∧
        ‖fderiv ℝ (uncurry3 (fun x t u ↦ h x t u i)) p -
          fderiv ℝ (uncurry3 (fun x t u ↦ h x t u i)) q‖ ≤ L_der * ‖p - q‖) := by
  intro C₀
  rw [assumptionA_def] at hA
  rcases hA with ⟨_, _, huBar, lam, hAdiag, _, hlam_c1, hh_c1, hlam_lip, hh_lip⟩
  have hlam_c1' : ∀ i : Fin n, ContDiff ℝ 1 (uncurry3 (lam i)) := hlam_c1
  have hh_c1' : ∀ i : Fin n, ContDiff ℝ 1 (uncurry3 (fun x t u ↦ h x t u i)) := hh_c1
  have hK : IsCompact (compactBox (n := n) a b C₀) := isCompact_compactBox a b C₀
  have hhasDeriv_uBar : ∀ i : Fin n, ∀ x : ℝ,
      HasDerivAt (fun y ↦ uBar y i) (fderiv ℝ uBar x 1 i) x := fun i x ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt x
      (huBar.differentiable one_ne_zero x).hasFDerivAt.hasDerivAt
  have hderiv_eq : ∀ i : Fin n, ∀ x : ℝ,
      deriv (fun y ↦ uBar y i) x = fderiv ℝ uBar x 1 i := fun i x ↦
    (hhasDeriv_uBar i x).deriv
  have hderiv_uBar : ∀ i : Fin n, ∀ x : ℝ,
      HasDerivAt (fun y ↦ uBar y i) (deriv (fun y ↦ uBar y i) x) x := fun i x ↦ by
    rw [hderiv_eq i x]
    exact hhasDeriv_uBar i x
  have hcont_deriv_uBar : ∀ i : Fin n, Continuous (fun x ↦ deriv (fun y ↦ uBar y i) x) := by
    intro i
    have heq : (fun x ↦ deriv (fun y ↦ uBar y i) x) = fun x ↦ fderiv ℝ uBar x 1 i := by
      ext x
      exact hderiv_eq i x
    rw [heq]
    exact (continuous_apply i).comp
      ((huBar.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  rcases exists_pos_norm_bound_on_compact hK (g := fun i ↦ uncurry3 (lam i))
    (fun i ↦ (hlam_c1' i).continuous) with ⟨Λ, hΛ_pos, hΛ_bound⟩
  rcases exists_pos_norm_bound_on_compact isCompact_Icc
    (g := fun i x ↦ deriv (fun y ↦ uBar y i) x) hcont_deriv_uBar with ⟨C₁a, hC₁a_pos, hC₁a⟩
  have hcont_init_rhs : ∀ i : Fin n,
      Continuous (fun x ↦ h x 0 (uBar x) i - lam i x 0 (uBar x) * deriv (fun y ↦ uBar y i) x) := by
    intro i
    have hcurve : Continuous (fun x : ℝ ↦ (x, (0 : ℝ), uBar x)) :=
      continuous_id.prodMk (continuous_const.prodMk huBar.continuous)
    have hh_comp : Continuous (fun x ↦ h x 0 (uBar x) i) := (hh_c1' i).continuous.comp hcurve
    have hlam_comp : Continuous (fun x ↦ lam i x 0 (uBar x)) := (hlam_c1' i).continuous.comp hcurve
    exact hh_comp.sub (hlam_comp.mul (hcont_deriv_uBar i))
  rcases exists_pos_norm_bound_on_compact isCompact_Icc
    (g := fun i x ↦ h x 0 (uBar x) i - lam i x 0 (uBar x) * deriv (fun y ↦ uBar y i) x)
    hcont_init_rhs with ⟨C₁b, _, hC₁b⟩
  let C₁ := max C₁a C₁b
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le hC₁a_pos (le_max_left _ _)
  rcases exists_pos_norm_bound_on_compact hK
    (g := fun i p ↦ ‖fderiv ℝ (uncurry3 (fun x t u ↦ h x t u i)) p‖ +
      ‖fderiv ℝ (uncurry3 (lam i)) p‖)
    (fun i ↦ ((hh_c1' i).continuous_fderiv one_ne_zero).norm.add
      ((hlam_c1' i).continuous_fderiv one_ne_zero).norm) with ⟨C₂, hC₂_pos, hC₂_bound⟩
  rcases exists_pos_lipschitz_bound_on_compact hK (g := fun i ↦ uncurry3 (lam i))
    (fun i ↦ (hlam_c1' i).locallyLipschitz) with ⟨C₃a, hC₃a_pos, hC₃a⟩
  rcases exists_pos_lipschitz_bound_on_compact hK
    (g := fun i ↦ uncurry3 (fun x t u ↦ h x t u i))
    (fun i ↦ (hh_c1' i).locallyLipschitz) with ⟨C₃b, _, hC₃b⟩
  let C₃ := max C₃a C₃b
  have hC₃_pos : 0 < C₃ := lt_of_lt_of_le hC₃a_pos (le_max_left _ _)
  rcases exists_pos_lipschitz_bound_on_compact hK
    (g := fun i ↦ fderiv ℝ (uncurry3 (lam i))) hlam_lip with ⟨La, hLa_pos, hLa⟩
  rcases exists_pos_lipschitz_bound_on_compact hK
    (g := fun i ↦ fderiv ℝ (uncurry3 (fun x t u ↦ h x t u i))) hh_lip with ⟨Lb, _, hLb⟩
  let L_der := max La Lb
  have hL_der_pos : 0 < L_der := lt_of_lt_of_le hLa_pos (le_max_left _ _)
  refine ⟨lam, Λ, C₁, C₂, C₃, L_der, hΛ_pos, hC₁_pos, hC₂_pos, hC₃_pos, hL_der_pos,
    hAdiag, hlam_c1', hh_c1', ?_, hcont_deriv_uBar, ?_, ?_, ?_⟩
  · intro p hp i
    simpa only [uncurry3_def, Real.norm_eq_abs] using hΛ_bound p hp i
  · intro x hx i
    refine ⟨hderiv_uBar i x, ?_, ?_⟩
    · have h1 := hC₁a x hx i
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left _ _)
    · have h1 := hC₁b x hx i
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_right _ _)
  · intro p hp i
    have hsum : ‖fderiv ℝ (uncurry3 (fun x t u ↦ h x t u i)) p‖ +
        ‖fderiv ℝ (uncurry3 (lam i)) p‖ ≤ C₂ := by
      have hraw := hC₂_bound p hp i
      have hnonneg : 0 ≤ ‖fderiv ℝ (uncurry3 (fun x t u ↦ h x t u i)) p‖ +
          ‖fderiv ℝ (uncurry3 (lam i)) p‖ := by positivity
      simpa only [Real.norm_of_nonneg hnonneg] using hraw
    have h_hx := abs_partialX_le_norm_fderiv (hh_c1' i) p.1 p.2.1 p.2.2
    have h_ht := abs_partialT_le_norm_fderiv (hh_c1' i) p.1 p.2.1 p.2.2
    have h_hu := norm_partialU_le_norm_fderiv (hh_c1' i) p.1 p.2.1 p.2.2
    have h_lx := abs_partialX_le_norm_fderiv (hlam_c1' i) p.1 p.2.1 p.2.2
    have h_lt := abs_partialT_le_norm_fderiv (hlam_c1' i) p.1 p.2.1 p.2.2
    have h_lu := norm_partialU_le_norm_fderiv (hlam_c1' i) p.1 p.2.1 p.2.2
    have hn1 : 0 ≤ ‖fderiv ℝ (uncurry3 (fun x t u ↦ h x t u i)) p‖ := norm_nonneg _
    have hn2 : 0 ≤ ‖fderiv ℝ (uncurry3 (lam i)) p‖ := norm_nonneg _
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · intro p hp q hq i
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 := hC₃a p hp q hq i
      rw [uncurry3_def, uncurry3_def, Real.norm_eq_abs] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · have h1 := hC₃b p hp q hq i
      rw [uncurry3_def, uncurry3_def, Real.norm_eq_abs] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    · exact (hLa p hp q hq i).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · exact (hLb p hp q hq i).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end Papers.arxiv_2501_09346
