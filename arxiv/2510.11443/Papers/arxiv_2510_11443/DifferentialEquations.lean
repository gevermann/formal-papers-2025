module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hajime Sato, Nagi Suzuki, Shingo Takeuchi,
   "Properties of generalized Jacobi elliptic functions with three parameters",
   arXiv:2510.11443, https://arxiv.org/abs/2510.11443. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11443.EllipticFunctions

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Nonlinear Ordinary Differential Equations for Generalized Jacobi Elliptic Functions

This module formalizes Section 3 of Sato, Suzuki, and Takeuchi
(`arXiv:2510.11443`) on the nonlinear ordinary differential equations satisfied by the generalized
$(p,q,r)$-Jacobi elliptic functions $\sn_{p,q,r}$, $\cn_{p,q,r}$, and $\dn_{p,q,r}$ and their
trigonometric limits $\sin_{p,q}$:

* Theorem 3.1 (i) (`\label{prop:snode}`, Eqs. (3.1)–(3.2)): global differential equation for
  $\phi_p((\sn_{p,q,r}(x, k))')$, the Allen–Cahn specialization at $r = p^*$, and classical
  Eq. (1.1) at $p = q = r = 2$ (`hasDerivAt_signedPower_deriv_snPQR`,
  `hasDerivAt_signedPower_deriv_snPQR_allenCahn`, `sn_two_allenCahn`).
* Theorem 3.1 (ii) (Eqs. (3.3)–(3.4)): global differential equation for
  $\phi_{q^*}((\phi_p(\cn_{p,q,r}(x, k)))')$ and its specialization at $r = q$
  (`hasDerivAt_signedPower_deriv_signedPower_cnPQR`,
  `hasDerivAt_signedPower_deriv_signedPower_cnPQR_allenCahn`).
* Theorem 3.1 (iii) (Eqs. (3.5)–(3.6)): differential equation for
  $\phi_{q^*}((\phi_{r^*}(\dn_{p,q,r}(x, k)))')$ for $k \in (0, 1)$ where $\cn_{p,q,r}(x, k) \ne 0$
  or globally when $p \le q^*$ (`hasDerivAt_signedPower_deriv_signedPower_dnPQR_of_cnPQR_ne_zero`,
  `hasDerivAt_signedPower_deriv_signedPower_dnPQR`), its scalar-field-type specialization at
  $q = p^*$ (`hasDerivAt_signedPower_deriv_signedPower_dnPQR_scalarField`), Case-1 refutations
  when $p > q^*$ (`not_differentiableAt_signedPower_conjExp_cnPQR_at_KPQR`,
  `not_differentiableAt_signedPower_deriv_signedPower_dnPQR_at_KPQR`,
  `theorem3_1_iii_counterexample`), and non-vacuity (`theorem3_1_iii_repaired_nonvacuous`).
* Section 3 remarks (Eqs. (3.7)–(3.8)): the Drábek–Manásevich $p$-Laplacian eigenvalue equation at
  $k = 0$ (`hasDerivAt_signedPower_deriv_sinPQ`), the limit $k \to 1^-$ for
  $\sn_{2p, q, (2p)^*}(x, k) \to \sin_{p,q} x$ (`tendsto_KPQR_allenCahn_one`,
  `tendsto_snPQR_allenCahn_one`), the $(2p)$-Laplacian Allen–Cahn equation for $\sin_{p,q} x$
  (`hasDerivAt_signedPower_two_mul_deriv_sinPQ`), and the pointwise relation where
  $(\sin_{p,q} x)' \ne 0$ (`deriv_signedPower_two_mul_deriv_sinPQ_of_ne_zero`).

## Formalization Notes

* Theorem 3.1 (iii) (`\label{prop:snode}`, Eqs. (3.5)–(3.6), `arxiv_2024jacobi3para.tex:429-441`,
  proof `470-481`, `arXiv:2510.11443`): proof line 471 asserts $\phi_{q^*}(\cn_{p,q,r} x) \in
  C^1(\mathbb{R})$ and states Eq. (3.5) for all $p, q, r > 1$, $k \in [0, 1)$, and
  $x \in \mathbb{R}$. When $p > q^*$, both $\phi_{q^*}(\cn_{p,q,r})$ and
  $\phi_{q^*}((\phi_{r^*}(\dn_{p,q,r}))')$ fail to be differentiable at zeros of $\cn_{p,q,r}$
  (disproved in `theorem3_1_iii_counterexample`). Moreover, Eqs. (3.5)–(3.6) divide by $k^q$ and
  $k^{p^*}$ (requiring $k \in (0, 1)$), and proof line 477 writes `(1 - 1/k^q - 1/k^q y^r)` in
  place of `(1 - 1/k^q + (1/k^q) y^r)`. See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2510_11443

open Filter MeasureTheory Set
open scoped Real Topology

/-! ### 1. Signed-Power Algebraic and Derivative Helpers -/

/-- Multiplicativity $\phi_\alpha(a b) = \phi_\alpha(a) \phi_\alpha(b)$ on $\mathbb{R}$. -/
theorem signedPower_mul (α a b : ℝ) :
    signedPower α (a * b) = signedPower α a * signedPower α b := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  rw [signedPower_def, signedPower_def, signedPower_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h hab,
    ite_eq_right_iff.mpr fun h ↦ absurd h ha,
    ite_eq_right_iff.mpr fun h ↦ absurd h hb,
    abs_mul, Real.mul_rpow (abs_nonneg a) (abs_nonneg b)]
  ring

/-- Conjugate-power norm identity $|\phi_s(t)|^{s^*} = |t|^s$ for $s > 1$. -/
theorem signedPower_rpow_conjExp {s : ℝ} (hs : 1 < s) (t : ℝ) :
    |signedPower s t| ^ conjExp s = |t| ^ s := by
  rw [← signedPower_mul_self (conjExp_gt_one hs), signedPower_conjExp_signedPower hs,
    mul_comm, signedPower_mul_self hs]

/-- Doubling identity $\phi_{2\alpha}(t) = |t|^\alpha \phi_\alpha(t)$ for $\alpha > 1$. -/
theorem signedPower_two_mul {α : ℝ} (hα : 1 < α) (t : ℝ) :
    signedPower (2 * α) t = |t| ^ α * signedPower α t := by
  by_cases ht : t = 0
  · simp [ht, Real.zero_rpow (zero_lt_one.trans hα).ne']
  rw [signedPower_def, signedPower_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h ht,
    ite_eq_right_iff.mpr fun h ↦ absurd h ht,
    ← mul_assoc, ← Real.rpow_add (abs_pos.mpr ht)]
  congr 2; ring

private lemma continuous_signedPower_aux {α : ℝ} (hα : 1 < α) : Continuous (signedPower α) := by
  rw [continuous_iff_continuousAt]; intro y
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · exact ((continuousAt_id.neg.rpow_const (Or.inl (neg_pos.mpr hy).ne')).neg).congr
      (by filter_upwards [gt_mem_nhds hy] with t ht; exact (signedPower_of_neg α ht).symm)
  · rw [ContinuousAt, signedPower_zero, tendsto_zero_iff_norm_tendsto_zero]
    have htend : Tendsto (fun t : ℝ ↦ |t| ^ (α - 1)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow (sub_ne_zero.mpr hα.ne')] using
        ((continuousAt_id (x := (0 : ℝ))).abs.rpow_const (Or.inr (sub_pos.mpr hα).le)).tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
      (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
    rw [Real.norm_eq_abs]
    rcases lt_trichotomy t 0 with ht0 | rfl | ht0
    · rw [signedPower_of_neg α ht0, abs_neg,
        abs_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr ht0) _), abs_of_neg ht0]
    · simp [Real.zero_rpow (sub_ne_zero.mpr hα.ne')]
    · rw [signedPower_pos α ht0, abs_of_pos (Real.rpow_pos_of_pos ht0 _), abs_of_pos ht0]
  · exact (continuousAt_id.rpow_const (Or.inl hy.ne')).congr
      (by filter_upwards [lt_mem_nhds hy] with t ht; exact (signedPower_pos α ht).symm)

private lemma hasDerivAt_of_continuousAt_deriv_aux {F g : ℝ → ℝ} {x₀ δ : ℝ} (hδ : 0 < δ)
    (hF : Continuous F) (hderiv : ∀ t, 0 < |t - x₀| → |t - x₀| < δ → HasDerivAt F (g t) t)
    (hg : ContinuousAt g x₀) : HasDerivAt F (g x₀) x₀ := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hg ε hε
  refine ⟨min δ η, lt_min hδ hη_pos, fun t ht hdist ↦ ?_⟩
  rw [mem_compl_singleton_iff] at ht; rw [Real.dist_eq] at hdist ⊢
  have hd : |t - x₀| < δ := lt_of_lt_of_le hdist (min_le_left _ _)
  have he : |t - x₀| < η := lt_of_lt_of_le hdist (min_le_right _ _)
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope F g hlt hF.continuousOn fun y hy ↦
      hderiv y (abs_pos.mpr (sub_ne_zero.mpr hy.2.ne)) (by
        rw [abs_of_neg (sub_neg.mpr hy.2), abs_of_neg (sub_neg.mpr hlt)] at *; linarith [hy.1])
    rw [slope_def_field, ← neg_div_neg_eq, neg_sub, neg_sub, ← hs]
    refine hη ?_; rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc.2)]
    rw [abs_of_neg (sub_neg.mpr hlt)] at he; linarith [hc.1]
  · obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope F g hgt hF.continuousOn fun y hy ↦
      hderiv y (abs_pos.mpr (sub_ne_zero.mpr hy.1.ne')) (by
        rw [abs_of_pos (sub_pos.mpr hy.1), abs_of_pos (sub_pos.mpr hgt)] at *; linarith [hy.2])
    rw [slope_def_field, ← hs]
    refine hη ?_; rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]
    rw [abs_of_pos (sub_pos.mpr hgt)] at he; linarith [hc.2]

private lemma hasDerivAt_signedPower_of_ne_zero {α : ℝ} {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) (hx : f x ≠ 0) :
    HasDerivAt (fun t ↦ signedPower α (f t)) ((α - 1) * |f x| ^ (α - 2) * f') x := by
  rcases lt_trichotomy (f x) 0 with hneg | heq | hpos
  · refine (((hf.neg.rpow_const (p := α - 1)
      (Or.inl (neg_pos.mpr hneg).ne')).neg).congr_of_eventuallyEq
      (by filter_upwards [hf.continuousAt.eventually (gt_mem_nhds hneg)] with t ht
          exact signedPower_of_neg α ht)).congr_deriv ?_
    rw [abs_of_neg hneg, show α - 1 - 1 = α - 2 by ring]; simp only [Pi.neg_apply]; ring
  · exact absurd heq hx
  · refine ((hf.rpow_const (p := α - 1) (Or.inl hpos.ne')).congr_of_eventuallyEq
      (by filter_upwards [hf.continuousAt.eventually (lt_mem_nhds hpos)] with t ht
          exact signedPower_pos α ht)).congr_deriv ?_
    rw [abs_of_pos hpos, show α - 1 - 1 = α - 2 by ring]; ring

private lemma shift_int_aux (f : ℝ → ℝ) (T c : ℝ) (hc : c ≠ 0) (hshift : ∀ y, f (y + T) = c * f y)
    (m : ℤ) (y : ℝ) : f (y + (m : ℝ) * T) = c ^ m * f y := by
  have hnat : ∀ (n : ℕ) (z : ℝ), f (z + (n : ℝ) * T) = c ^ n * f z := fun n ↦ by
    induction n with
    | zero => intro z; simp
    | succ n ih =>
      intro z; rw [show z + ((n + 1 : ℕ) : ℝ) * T = (z + (n : ℝ) * T) + T by push_cast; ring,
        hshift, ih, pow_succ']; ring
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · simpa using hnat n y
  · push_cast; have h := hnat n (y + -(n : ℝ) * T)
    rw [show y + -(n : ℝ) * T + (n : ℝ) * T = y by ring] at h
    rw [zpow_neg, zpow_natCast, h, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hc), one_mul]

/-- Global derivative $(\phi_{r^*}(\dn_{p,q,r}(x, k)))' = -\frac{q}{r} k^q \phi_q(\sn_{p,q,r}(x, k))
\cn_{p,q,r}(x, k)$ on $\mathbb{R}$. -/
theorem hasDerivAt_signedPower_dnPQR {p q r : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    {k : ℝ} (hk : k ∈ Set.Ico 0 1) (x : ℝ) :
    HasDerivAt (fun t ↦ signedPower (conjExp r) (dnPQR p q r t k))
      (-(q / r) * k ^ q * signedPower q (snPQR p q r x k) * cnPQR p q r x k) x :=
  (hasDerivAt_dnPQR_rpow_sub_one hp hq hr hk x).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ signedPower_pos (conjExp r)
      (dnPQR_pos hp (zero_lt_one.trans hq) r hk t))

/-- Derivative of $\phi_{q^*}(\cn_{p,q,r}(x, k))$ away from zeros of $\cn_{p,q,r}(\cdot, k)$. -/
theorem hasDerivAt_signedPower_conjExp_cnPQR_of_ne_zero {p q r : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hr : 1 < r) {k : ℝ} (hk : k ∈ Set.Ico 0 1) {x : ℝ} (hcn : cnPQR p q r x k ≠ 0) :
    HasDerivAt (fun t ↦ signedPower (conjExp q) (cnPQR p q r t k))
      (-(conjExp q / p) * signedPower q (snPQR p q r x k) *
        |cnPQR p q r x k| ^ (conjExp q - p) * dnPQR p q r x k) x := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hK : 0 < KPQR p q r k := KPQR_pos hp hq0 r hk
  let g : ℝ → ℝ := fun t ↦ -(conjExp q / p) * signedPower q (snPQR p q r t k) *
    |cnPQR p q r t k| ^ (conjExp q - p) * dnPQR p q r t k
  have hIoo : ∀ y ∈ Set.Ioo 0 (KPQR p q r k),
      HasDerivAt (fun t ↦ signedPower (conjExp q) (cnPQR p q r t k)) (g y) y := fun y hy ↦ by
    have hcos_pos := cnPQR_pos_of_mem_Ioo hp hq0 r hk hy
    refine (hasDerivAt_signedPower_of_ne_zero (hasDerivAt_cnPQR_of_mem_Ioo hp hq0 hr hk hy)
      hcos_pos.ne').congr_deriv ?_
    dsimp only [g]
    rw [abs_of_pos hcos_pos, signedPower_pos q (snPQR_pos_of_mem_Ioo hp hq0 r hk hy)]
    have hpow : (cnPQR p q r y k) ^ (conjExp q - 2) * (cnPQR p q r y k) ^ (2 - p) =
        (cnPQR p q r y k) ^ (conjExp q - p) := by rw [← Real.rpow_add hcos_pos]; congr 1; ring
    have hcoeff : (conjExp q - 1) * (q / p) = conjExp q / p := by
      rw [conjExp_def]; field_simp [hp0.ne', sub_ne_zero.mpr hq.ne']; ring
    linear_combination (-(q / p) * (snPQR p q r y k) ^ (q - 1) * dnPQR p q r y k *
      (conjExp q - 1)) * hpow + ((cnPQR p q r y k) ^ (conjExp q - p) *
      (-(snPQR p q r y k) ^ (q - 1) * dnPQR p q r y k)) * hcoeff
  have hIoo_ne : ∀ y ∈ Set.Ioo (-(KPQR p q r k)) (KPQR p q r k) \ {0},
      HasDerivAt (fun t ↦ signedPower (conjExp q) (cnPQR p q r t k)) (g y) y := by
    rintro y ⟨hy, hy0⟩; rcases lt_or_gt_of_ne hy0 with hlt | hgt
    · refine ((hIoo (-y) ⟨neg_pos.mpr hlt, neg_lt.mp hy.1⟩).comp y
        (hasDerivAt_neg y)).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by
          dsimp only [Function.comp_apply]; rw [cnPQR_neg hp hq0 r hk]) |>.congr_deriv ?_
      dsimp only [g]
      rw [snPQR_neg hp hq0 r hk, signedPower_neg, cnPQR_neg hp hq0 r hk,
        dnPQR_neg hp hq0 r hk]; ring
    · exact hIoo y ⟨hgt, hy.2⟩
  have hIoo_all : ∀ y ∈ Set.Ioo (-(KPQR p q r k)) (KPQR p q r k),
      HasDerivAt (fun t ↦ signedPower (conjExp q) (cnPQR p q r t k)) (g y) y := fun y hy ↦ by
    by_cases hy0 : y = 0
    · subst hy0
      refine hasDerivAt_of_continuousAt_deriv_aux hK
        ((continuous_signedPower_aux (conjExp_gt_one hq)).comp (continuous_cnPQR hp hq0 r hk))
        (fun t ht0 htd ↦ hIoo_ne t ⟨abs_lt.mp (by simpa using htd), by simpa using ht0⟩) ?_
      have hcn0 : cnPQR p q r 0 k ≠ 0 := by rw [cnPQR_zero hp hq0 r k hk]; exact one_ne_zero
      exact (((continuous_const.mul ((continuous_signedPower_aux hq).comp
        (continuous_snPQR hp hq0 r hk))).continuousAt.mul
        ((continuous_cnPQR hp hq0 r hk).continuousAt.abs.rpow_const
          (Or.inl (abs_ne_zero.mpr hcn0)))).mul
        (continuous_dnPQR hp hq0 r hk).continuousAt)
    · exact hIoo_ne y ⟨hy, hy0⟩
  set m : ℤ := round (x / (2 * KPQR p q r k))
  set T : ℝ := 2 * KPQR p q r k
  have hu_mem : x - (m : ℝ) * T ∈ Set.Icc (-(KPQR p q r k)) (KPQR p q r k) := by
    have habs := abs_le.mp (abs_sub_round (x / T))
    have hlo : (m : ℝ) - 1 / 2 ≤ x / T := by linarith [habs.1]
    have hhi : x / T ≤ (m : ℝ) + 1 / 2 := by linarith [habs.2]
    rw [le_div_iff₀ (by positivity)] at hlo; rw [div_le_iff₀ (by positivity)] at hhi
    dsimp only [T] at hlo hhi; exact ⟨by linarith, by linarith⟩
  set u := x - (m : ℝ) * T
  have hcn_shift : ∀ t : ℝ,
      cnPQR p q r t k = (-1 : ℝ) ^ m * cnPQR p q r (t - (m : ℝ) * T) k := fun t ↦ by
    simpa [T] using shift_int_aux (fun z ↦ cnPQR p q r z k) (2 * KPQR p q r k) (-1)
      (by norm_num) (fun z ↦ by rw [cnPQR_add_two_mul_KPQR hp hq0 r hk z]; ring)
      m (t - (m : ℝ) * T)
  have hsn_shift : ∀ t : ℝ,
      snPQR p q r t k = (-1 : ℝ) ^ m * snPQR p q r (t - (m : ℝ) * T) k := fun t ↦ by
    simpa [T] using shift_int_aux (fun z ↦ snPQR p q r z k) (2 * KPQR p q r k) (-1)
      (by norm_num) (fun z ↦ by rw [snPQR_add_two_mul_KPQR hp hq0 r hk z]; ring)
      m (t - (m : ℝ) * T)
  have hdn_shift : ∀ t : ℝ, dnPQR p q r t k = dnPQR p q r (t - (m : ℝ) * T) k := fun t ↦ by
    simpa [T] using shift_int_aux (fun z ↦ dnPQR p q r z k) (2 * KPQR p q r k) 1
      one_ne_zero (fun z ↦ by rw [dnPQR_add_two_mul_KPQR hp hq0 r hk z, one_mul])
      m (t - (m : ℝ) * T)
  have hu_Ioo : u ∈ Set.Ioo (-(KPQR p q r k)) (KPQR p q r k) :=
    ⟨hu_mem.1.lt_of_ne' fun h ↦ hcn (by
      rw [hcn_shift x]; change (-1 : ℝ) ^ m * cnPQR p q r u k = 0
      rw [h, cnPQR_neg hp hq0 r hk, cnPQR_KPQR hp hq0 r k hk, mul_zero]),
    hu_mem.2.lt_of_ne fun h ↦ hcn (by
      rw [hcn_shift x]; change (-1 : ℝ) ^ m * cnPQR p q r u k = 0
      rw [h, cnPQR_KPQR hp hq0 r k hk, mul_zero])⟩
  have hsign_sp : ∀ (α a : ℝ),
      signedPower α ((-1 : ℝ) ^ m * a) = (-1 : ℝ) ^ m * signedPower α a := fun α a ↦ by
    rcases Int.even_or_odd' m with ⟨j, hm | hm⟩
    · simp [show (-1 : ℝ) ^ m = 1 by rw [hm, zpow_mul]; norm_num]
    · simp [show (-1 : ℝ) ^ m = -1 by rw [hm, zpow_add₀ (by norm_num), zpow_mul]; norm_num]
  refine (((hIoo_all u hu_Ioo).comp x ((hasDerivAt_id x).sub_const ((m : ℝ) * T))).const_mul
    ((-1 : ℝ) ^ m)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
  · dsimp only [Function.comp_apply, id_eq]; rw [hcn_shift t, hsign_sp]
  · dsimp only [g]; rw [hsn_shift x, hcn_shift x, hdn_shift x, hsign_sp, abs_mul,
      abs_zpow, abs_neg, abs_one, one_zpow, one_mul]; ring

private lemma sin_abs_eq_one_of_cnPQR_eq_zero {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (r : ℝ)
    {k z : ℝ} (hk : k ∈ Set.Ico 0 1) (hcn : cnPQR p q r z k = 0) :
    ∃ m : ℤ, (π / 2) * z / KPQR p q r k = (2 * (m : ℝ) + 1) * π / 2 := by
  have hK : 0 < KPQR p q r k := KPQR_pos hp hq r hk
  have habs_sn : |snPQR p q r z k| = 1 := by
    have h1 := abs_cnPQR_rpow_add_abs_snPQR_rpow hp hq r hk z
    rw [hcn, abs_zero, Real.zero_rpow (zero_lt_one.trans hp).ne', zero_add] at h1
    by_contra hne
    have hlt1 : |snPQR p q r z k| < 1 := (abs_le.mpr (snPQR_mem_Icc hp hq r hk z)).lt_of_ne hne
    have hq_lt : |snPQR p q r z k| ^ q < 1 := by
      simpa using Real.rpow_lt_rpow (abs_nonneg _) hlt1 hq
    linarith
  have hfold : |periodFold (KPQR p q r k) z| = KPQR p q r k := by
    have h := periodFold_mem_Icc hK z
    by_contra hne
    have hltK : |periodFold (KPQR p q r k) z| < KPQR p q r k := (abs_le.mpr h).lt_of_ne hne
    have hsn_eq : |snPQR p q r z k| = snPQR p q r |periodFold (KPQR p q r k) z| k := by
      rw [snPQR_def]; dsimp only; split_ifs with hlt_u
      · rw [abs_neg, abs_of_neg hlt_u,
          snPQR_eq_of_mem_Icc hp hq r hk ⟨by linarith [hlt_u], by linarith [h.1]⟩,
          abs_of_nonneg (Function.invFunOn_mem ((bijOn_HPQR hp hq r hk).surjOn
            ⟨by linarith [hlt_u], by linarith [h.1]⟩)).1]
      · rw [abs_of_nonneg (not_lt.mp hlt_u),
          snPQR_eq_of_mem_Icc hp hq r hk ⟨not_lt.mp hlt_u, h.2⟩,
          abs_of_nonneg (Function.invFunOn_mem ((bijOn_HPQR hp hq r hk).surjOn
            ⟨not_lt.mp hlt_u, h.2⟩)).1]
    have hH := HPQR_snPQR_of_mem_Icc hp hq r hk ⟨abs_nonneg _, hltK.le⟩
    rw [← hsn_eq, habs_sn, HPQR_one] at hH; linarith
  set s := Real.sin ((π / 2) * z / KPQR p q r k)
  have hs_bounds : -1 ≤ s ∧ s ≤ 1 := abs_le.mp (Real.abs_sin_le_one _)
  change |(KPQR p q r k / (π / 2)) * Real.arcsin s| = KPQR p q r k at hfold
  rw [abs_mul, abs_div, abs_of_pos hK, abs_of_pos (by positivity : 0 < π / 2)] at hfold
  have habs_arc : |Real.arcsin s| = π / 2 := by
    field_simp [hK.ne'] at hfold ⊢; linarith
  have hsin_sq : s ^ 2 = 1 := by
    rcases (abs_eq (by positivity : 0 ≤ π / 2)).mp habs_arc with ha | ha <;>
      have h1 := congrArg Real.sin ha <;>
      rw [Real.sin_arcsin hs_bounds.1 hs_bounds.2] at h1
    · rw [Real.sin_pi_div_two] at h1; rw [h1, one_pow]
    · rw [Real.sin_neg, Real.sin_pi_div_two] at h1; rw [h1]; norm_num
  exact Real.cos_eq_zero_iff.mp (by nlinarith [Real.sin_sq_add_cos_sq ((π / 2) * z / KPQR p q r k)])

/-- Global derivative of $\phi_{q^*}(\cn_{p,q,r}(x, k))$ on $\mathbb{R}$ when $p \le q^*$. -/
theorem hasDerivAt_signedPower_conjExp_cnPQR {p q r : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hpq : p ≤ conjExp q) {k : ℝ} (hk : k ∈ Set.Ico 0 1) (x : ℝ) :
    HasDerivAt (fun t ↦ signedPower (conjExp q) (cnPQR p q r t k))
      (-(conjExp q / p) * signedPower q (snPQR p q r x k) *
        |cnPQR p q r x k| ^ (conjExp q - p) * dnPQR p q r x k) x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  rcases eq_or_lt_of_le hpq with heq | hlt
  · have hq_eq : q = conjExp p := by rw [heq, conjExp_conjExp hq.ne']
    refine ((hasDerivAt_signedPower_cnPQR hp hq hr hk x).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by rw [← heq])).congr_deriv ?_
    rw [← heq, sub_self, Real.rpow_zero, mul_one, div_self hp0.ne', hq_eq,
      div_self (conjExp_pos hp).ne']
  · by_cases hcn : cnPQR p q r x k = 0
    · have hK : 0 < KPQR p q r k := KPQR_pos hp hq0 r hk
      have hg_cont : Continuous (fun t ↦ -(conjExp q / p) * signedPower q (snPQR p q r t k) *
          |cnPQR p q r t k| ^ (conjExp q - p) * dnPQR p q r t k) :=
        (((continuous_const.mul ((continuous_signedPower_aux hq).comp
          (continuous_snPQR hp hq0 r hk))).mul
          ((continuous_cnPQR hp hq0 r hk).abs.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hlt).le)).mul
          (continuous_dnPQR hp hq0 r hk))
      refine hasDerivAt_of_continuousAt_deriv_aux hK
        ((continuous_signedPower_aux (conjExp_gt_one hq)).comp (continuous_cnPQR hp hq0 r hk))
        (fun t ht0 htd ↦ hasDerivAt_signedPower_conjExp_cnPQR_of_ne_zero hp hq hr hk fun hcnt ↦ ?_)
        hg_cont.continuousAt
      obtain ⟨mx, hmx⟩ := sin_abs_eq_one_of_cnPQR_eq_zero hp hq0 r hk hcn
      obtain ⟨mt, hmt⟩ := sin_abs_eq_one_of_cnPQR_eq_zero hp hq0 r hk hcnt
      have hdiff_abs : (π / 2) * |t - x| / KPQR p q r k = |(mt : ℝ) - (mx : ℝ)| * π := by
        have h := congrArg abs (show (π / 2) * (t - x) / KPQR p q r k = ((mt : ℝ) - (mx : ℝ)) * π by
          calc (π / 2) * (t - x) / KPQR p q r k
              = (π / 2) * t / KPQR p q r k - (π / 2) * x / KPQR p q r k := by ring
            _ = (2 * (mt : ℝ) + 1) * π / 2 - (2 * (mx : ℝ) + 1) * π / 2 := by rw [hmt, hmx]
            _ = ((mt : ℝ) - (mx : ℝ)) * π := by ring)
        rwa [abs_div, abs_mul, abs_of_pos (by positivity : 0 < π / 2), abs_of_pos hK,
          abs_mul, abs_of_pos Real.pi_pos] at h
      have hlt_pi : (π / 2) * |t - x| / KPQR p q r k < π / 2 := by
        rw [div_lt_div_iff₀ hK two_pos]; nlinarith [Real.pi_pos]
      have hne_int : mt ≠ mx := fun heq ↦ by
        rw [heq, sub_self, abs_zero, zero_mul] at hdiff_abs
        exact absurd hdiff_abs (ne_of_gt (by positivity))
      have hge1 : (1 : ℝ) ≤ |(mt : ℝ) - (mx : ℝ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne_int)
      nlinarith [Real.pi_pos]
    · exact hasDerivAt_signedPower_conjExp_cnPQR_of_ne_zero hp hq hr hk hcn

/-! ### 2. Theorem 3.1: Differential Equations for $\sn_{p,q,r}$, $\cn_{p,q,r}$, $\dn_{p,q,r}$ -/

/-- Theorem 3.1 (i) (Eq. (3.1)): for $p, q, r > 1$, $k \in [0, 1)$, and $x \in \mathbb{R}$,
$y(t) = \sn_{p,q,r}(t, k)$ satisfies
$$(\phi_p(y'(x)))' = -\frac{q}{p^*} \phi_q(y(x)) (1 - k^q |y(x)|^q)^{p/r^* - 1}
\left(1 + \frac{p}{r^*} k^q - \left(1 + \frac{p}{r^*}\right) k^q |y(x)|^q\right).$$ -/
theorem hasDerivAt_signedPower_deriv_snPQR {p q r : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    {k : ℝ} (hk : k ∈ Set.Ico 0 1) (x : ℝ) :
    let y := fun t ↦ snPQR p q r t k
    HasDerivAt (fun t ↦ signedPower p (deriv y t))
      (-(q / conjExp p) * signedPower q (y x) *
        (1 - k ^ q * |y x| ^ q) ^ (p / conjExp r - 1) *
        (1 + (p / conjExp r) * k ^ q - (1 + p / conjExp r) * k ^ q * |y x| ^ q)) x := by
  intro y
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hdn_pos := dnPQR_pos hp hq0 r hk x
  have hd_dn : HasDerivAt (fun t ↦ (dnPQR p q r t k) ^ (p - 1))
      (-((p - 1) * q / conjExp r) * k ^ q * signedPower q (y x) * cnPQR p q r x k *
        (dnPQR p q r x k) ^ (p - conjExp r)) x := by
    refine ((hasDerivAt_dnPQR hp hq hr hk x).rpow_const (p := p - 1)
      (Or.inl hdn_pos.ne')).congr_deriv ?_
    have hpow : (dnPQR p q r x k) ^ (p - 1 - 1) * (dnPQR p q r x k) ^ (2 - conjExp r) =
        (dnPQR p q r x k) ^ (p - conjExp r) := by rw [← Real.rpow_add hdn_pos]; congr 1; ring
    dsimp only [y]
    linear_combination (-(q / conjExp r) * k ^ q * signedPower q (snPQR p q r x k) *
      cnPQR p q r x k * (p - 1)) * hpow
  refine ((hd_dn.mul (hasDerivAt_signedPower_cnPQR hp hq hr hk x)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by
      dsimp only [Pi.mul_apply, y]
      rw [(hasDerivAt_snPQR hp hq0 hr hk t).deriv, mul_comm,
        signedPower_mul_of_nonneg hp (dnPQR_pos hp hq0 r hk t).le])).congr_deriv ?_
  have hcoeff : (p - 1) * q / conjExp r = (q / conjExp p) * (p / conjExp r) := by
    rw [sub_one_eq_div_conjExp hp0.ne']; ring
  have hcn_self : cnPQR p q r x k * signedPower p (cnPQR p q r x k) = |cnPQR p q r x k| ^ p := by
    rw [mul_comm, signedPower_mul_self hp]
  have hdn_pow1 : (dnPQR p q r x k) ^ (p - 1) * dnPQR p q r x k = (dnPQR p q r x k) ^ p := by
    rw [← Real.rpow_add_one hdn_pos.ne']; congr 1; ring
  have hdn_pow2 : (dnPQR p q r x k) ^ (p - conjExp r) * (dnPQR p q r x k) ^ conjExp r =
      (dnPQR p q r x k) ^ p := by rw [← Real.rpow_add hdn_pos]; congr 1; ring
  have hdn_conj : (dnPQR p q r x k) ^ conjExp r = 1 - k ^ q * |y x| ^ q := by
    linarith [dnPQR_rpow_add_k_rpow_mul_abs_snPQR_rpow hp hq0 hr hk x]
  have hdn_base : (dnPQR p q r x k) ^ (p - conjExp r) =
      (1 - k ^ q * |y x| ^ q) ^ (p / conjExp r - 1) := by
    rw [dnPQR_def, ← Real.rpow_mul (by linarith [Real.rpow_pos_of_pos hdn_pos (conjExp r)])]
    congr 1; field_simp [(conjExp_pos hr).ne']
  have hcn_abs : |cnPQR p q r x k| ^ p = 1 - |y x| ^ q := by
    linarith [abs_cnPQR_rpow_add_abs_snPQR_rpow hp hq0 r hk x]
  have hmid : -((p - 1) * q / conjExp r) * k ^ q * signedPower q (y x) * cnPQR p q r x k *
        (dnPQR p q r x k) ^ (p - conjExp r) * signedPower p (cnPQR p q r x k) +
      (dnPQR p q r x k) ^ (p - 1) *
        (-(q / conjExp p) * signedPower q (snPQR p q r x k) * dnPQR p q r x k) =
      -(q / conjExp p) * signedPower q (y x) * (dnPQR p q r x k) ^ (p - conjExp r) *
        ((dnPQR p q r x k) ^ conjExp r + (p / conjExp r) * k ^ q * |cnPQR p q r x k| ^ p) := by
    dsimp only [y]
    linear_combination (-((p - 1) * q / conjExp r) * k ^ q * signedPower q (snPQR p q r x k) *
        (dnPQR p q r x k) ^ (p - conjExp r)) * hcn_self +
      (-(q / conjExp p) * signedPower q (snPQR p q r x k)) * (hdn_pow1.trans hdn_pow2.symm) +
      (-k ^ q * signedPower q (snPQR p q r x k) * (dnPQR p q r x k) ^ (p - conjExp r) *
        |cnPQR p q r x k| ^ p) * hcoeff
  rw [hmid, hdn_base, hdn_conj, hcn_abs]; ring

/-- Theorem 3.1 (i), Allen–Cahn-type equation (Eq. (3.2)): for $p, q > 1$, $k \in [0, 1)$, and
$x \in \mathbb{R}$, $y(t) = \sn_{p,q,p^*}(t, k)$ satisfies
$$(\phi_p(y'(x)))' = -\frac{q}{p^*} \phi_q(y(x)) (1 + k^q - 2 k^q |y(x)|^q).$$ -/
theorem hasDerivAt_signedPower_deriv_snPQR_allenCahn {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    {k : ℝ} (hk : k ∈ Set.Ico 0 1) (x : ℝ) :
    let y := fun t ↦ snPQR p q (conjExp p) t k
    HasDerivAt (fun t ↦ signedPower p (deriv y t))
      (-(q / conjExp p) * signedPower q (y x) * (1 + k ^ q - 2 * k ^ q * |y x| ^ q)) x := by
  refine (hasDerivAt_signedPower_deriv_snPQR hp hq (conjExp_gt_one hp) hk x).congr_deriv ?_
  rw [conjExp_conjExp hp.ne', div_self (zero_lt_one.trans hp).ne',
    sub_self, Real.rpow_zero, mul_one]; ring

/-- Classical specialization (Eq. (1.1)): for $k \in [0, 1)$ and $x \in \mathbb{R}$,
$y(t) = \sn_{2,2,2}(t, k)$ satisfies $y''(x) = -y(x)(1 + k^2 - 2 k^2 y(x)^2)$. -/
theorem sn_two_allenCahn {k : ℝ} (hk : k ∈ Set.Ico 0 1) (x : ℝ) :
    let y := fun t ↦ snPQR 2 2 2 t k
    HasDerivAt (deriv y) (-(y x * (1 + k ^ 2 - 2 * k ^ 2 * (y x) ^ 2))) x := by
  intro y
  have h2 : (1 : ℝ) < 2 := by norm_num
  have h := hasDerivAt_signedPower_deriv_snPQR_allenCahn h2 h2 hk x
  rw [conjExp_two] at h
  refine (h.congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (signedPower_two (deriv y t)).symm)).congr_deriv ?_
  dsimp only [y]; simp only [signedPower_two, Real.rpow_two, sq_abs]; ring

/-- Theorem 3.1 (ii) (Eq. (3.3)): for $p, q, r > 1$, $k \in [0, 1)$, and $x \in \mathbb{R}$,
$y(t) = \phi_p(\cn_{p,q,r}(t, k))$ satisfies
$$(\phi_{q^*}(y'(x)))' = -\left(\frac{q}{p^*}\right)^{q^* - 1} \phi_{p^*}(y(x))
(1 - k^q + k^q |y(x)|^{p^*})^{q^*/r^* - 1}
\left(1 - \left(1 + \frac{q^*}{r^*}\right) k^q +
\left(1 + \frac{q^*}{r^*}\right) k^q |y(x)|^{p^*}\right).$$ -/
theorem hasDerivAt_signedPower_deriv_signedPower_cnPQR {p q r : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hr : 1 < r) {k : ℝ} (hk : k ∈ Set.Ico 0 1) (x : ℝ) :
    let y := fun t ↦ signedPower p (cnPQR p q r t k)
    HasDerivAt (fun t ↦ signedPower (conjExp q) (deriv y t))
      (-((q / conjExp p) ^ (conjExp q - 1)) * signedPower (conjExp p) (y x) *
        (1 - k ^ q + k ^ q * |y x| ^ conjExp p) ^ (conjExp q / conjExp r - 1) *
        (1 - (1 + conjExp q / conjExp r) * k ^ q +
          (1 + conjExp q / conjExp r) * k ^ q * |y x| ^ conjExp p)) x := by
  intro y
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq' : 1 < conjExp q := conjExp_gt_one hq
  have hdn_pos := dnPQR_pos hp hq0 r hk x
  have hd_dn : HasDerivAt (fun t ↦ (dnPQR p q r t k) ^ (conjExp q - 1))
      (-(conjExp q / conjExp r) * k ^ q * signedPower q (snPQR p q r x k) *
        cnPQR p q r x k * (dnPQR p q r x k) ^ (conjExp q - conjExp r)) x := by
    refine ((hasDerivAt_dnPQR hp hq hr hk x).rpow_const (p := conjExp q - 1)
      (Or.inl hdn_pos.ne')).congr_deriv ?_
    have hpow : (dnPQR p q r x k) ^ (conjExp q - 1 - 1) * (dnPQR p q r x k) ^ (2 - conjExp r) =
        (dnPQR p q r x k) ^ (conjExp q - conjExp r) := by
      rw [← Real.rpow_add hdn_pos]; congr 1; ring
    have hcoeff : (conjExp q - 1) * q / conjExp r = conjExp q / conjExp r := by
      rw [conjExp_def]; field_simp [(conjExp_pos hr).ne', sub_ne_zero.mpr hq.ne']; ring
    linear_combination (-(q / conjExp r) * k ^ q * signedPower q (snPQR p q r x k) *
      cnPQR p q r x k * (conjExp q - 1)) * hpow +
      (-k ^ q * signedPower q (snPQR p q r x k) * cnPQR p q r x k *
        (dnPQR p q r x k) ^ (conjExp q - conjExp r)) * hcoeff
  refine ((hd_dn.mul (hasDerivAt_snPQR hp hq0 hr hk x)).const_mul
    (-((q / conjExp p) ^ (conjExp q - 1)))).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by
      dsimp only [Pi.mul_apply, y]
      have hd_t' : deriv (fun s ↦ signedPower p (cnPQR p q r s k)) t =
          -(((q / conjExp p) * dnPQR p q r t k) * signedPower q (snPQR p q r t k)) := by
        rw [(hasDerivAt_signedPower_cnPQR hp hq hr hk t).deriv]; ring
      have hc_nonneg : 0 ≤ (q / conjExp p) * dnPQR p q r t k :=
        mul_nonneg (div_pos hq0 (conjExp_pos hp)).le (dnPQR_pos hp hq0 r hk t).le
      rw [hd_t', signedPower_neg, signedPower_mul_of_nonneg hq' hc_nonneg,
        signedPower_conjExp_signedPower hq,
        Real.mul_rpow (div_pos hq0 (conjExp_pos hp)).le (dnPQR_pos hp hq0 r hk t).le]; ring)
    |>.congr_deriv ?_
  have hsn_self : signedPower q (snPQR p q r x k) * snPQR p q r x k = |snPQR p q r x k| ^ q :=
    signedPower_mul_self hq _
  have hdn_pow1 : (dnPQR p q r x k) ^ (conjExp q - 1) * dnPQR p q r x k =
      (dnPQR p q r x k) ^ conjExp q := by rw [← Real.rpow_add_one hdn_pos.ne']; congr 1; ring
  have hdn_pow2 : (dnPQR p q r x k) ^ (conjExp q - conjExp r) * (dnPQR p q r x k) ^ conjExp r =
      (dnPQR p q r x k) ^ conjExp q := by rw [← Real.rpow_add hdn_pos]; congr 1; ring
  have hcn_eq : signedPower (conjExp p) (y x) = cnPQR p q r x k :=
    signedPower_conjExp_signedPower hp _
  have hsn_abs : |snPQR p q r x k| ^ q = 1 - |y x| ^ conjExp p := by
    linarith [abs_cnPQR_rpow_add_abs_snPQR_rpow hp hq0 r hk x,
      signedPower_rpow_conjExp hp (cnPQR p q r x k)]
  have hsub_eq : 1 - k ^ q * |snPQR p q r x k| ^ q = 1 - k ^ q + k ^ q * |y x| ^ conjExp p := by
    rw [hsn_abs]; ring
  have hdn_base : (dnPQR p q r x k) ^ (conjExp q - conjExp r) =
      (1 - k ^ q + k ^ q * |y x| ^ conjExp p) ^ (conjExp q / conjExp r - 1) := by
    have hsub_pos : 0 < 1 - k ^ q * |snPQR p q r x k| ^ q := by
      linarith [dnPQR_rpow_add_k_rpow_mul_abs_snPQR_rpow hp hq0 hr hk x,
        Real.rpow_pos_of_pos hdn_pos (conjExp r)]
    rw [dnPQR_def, ← Real.rpow_mul hsub_pos.le, hsub_eq]
    congr 1; field_simp [(conjExp_pos hr).ne']
  have hdn_conj : (dnPQR p q r x k) ^ conjExp r = 1 - k ^ q + k ^ q * |y x| ^ conjExp p := by
    linarith [dnPQR_rpow_add_k_rpow_mul_abs_snPQR_rpow hp hq0 hr hk x, hsub_eq]
  have hmid : -((q / conjExp p) ^ (conjExp q - 1)) *
        ((-(conjExp q / conjExp r) * k ^ q * signedPower q (snPQR p q r x k) *
            cnPQR p q r x k * (dnPQR p q r x k) ^ (conjExp q - conjExp r)) * snPQR p q r x k +
          (dnPQR p q r x k) ^ (conjExp q - 1) * (cnPQR p q r x k * dnPQR p q r x k)) =
      -((q / conjExp p) ^ (conjExp q - 1)) * cnPQR p q r x k *
        (dnPQR p q r x k) ^ (conjExp q - conjExp r) *
        ((dnPQR p q r x k) ^ conjExp r -
          (conjExp q / conjExp r) * k ^ q * |snPQR p q r x k| ^ q) := by
    rw [← hsn_self]
    linear_combination -((q / conjExp p) ^ (conjExp q - 1)) * cnPQR p q r x k *
      (hdn_pow1.trans hdn_pow2.symm)
  rw [hmid, hcn_eq, hdn_base, hdn_conj, hsn_abs]; ring

/-- Theorem 3.1 (ii), Allen–Cahn-type specialization (Eq. (3.4)): for $p, q > 1$, $k \in [0, 1)$,
and $x \in \mathbb{R}$, $y(t) = \phi_p(\cn_{p,q,q}(t, k))$ satisfies
$$(\phi_{q^*}(y'(x)))' = -\left(\frac{q}{p^*}\right)^{q^* - 1} \phi_{p^*}(y(x))
(1 - 2 k^q + 2 k^q |y(x)|^{p^*}).$$ -/
theorem hasDerivAt_signedPower_deriv_signedPower_cnPQR_allenCahn {p q : ℝ} (hp : 1 < p)
    (hq : 1 < q) {k : ℝ} (hk : k ∈ Set.Ico 0 1) (x : ℝ) :
    let y := fun t ↦ signedPower p (cnPQR p q q t k)
    HasDerivAt (fun t ↦ signedPower (conjExp q) (deriv y t))
      (-((q / conjExp p) ^ (conjExp q - 1)) * signedPower (conjExp p) (y x) *
        (1 - 2 * k ^ q + 2 * k ^ q * |y x| ^ conjExp p)) x := by
  refine (hasDerivAt_signedPower_deriv_signedPower_cnPQR hp hq hq hk x).congr_deriv ?_
  rw [div_self (conjExp_pos hq).ne', sub_self, Real.rpow_zero, mul_one]; ring

private lemma dnPQR_algebra_of_Ioo {p q r k x : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hk : k ∈ Set.Ioo 0 1) :
    let y := signedPower (conjExp r) (dnPQR p q r x k)
    y ^ (r - 1) = dnPQR p q r x k ∧
    y ^ r = (dnPQR p q r x k) ^ conjExp r ∧
    |snPQR p q r x k| ^ q = 1 / k ^ q - (1 / k ^ q) * y ^ r ∧
    |cnPQR p q r x k| ^ p = 1 - 1 / k ^ q + (1 / k ^ q) * y ^ r := by
  intro y
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hk_ico : k ∈ Set.Ico 0 1 := Set.Ioo_subset_Ico_self hk
  have hdn_pos := dnPQR_pos hp hq0 r hk_ico x
  have hy_eq : y = (dnPQR p q r x k) ^ (conjExp r - 1) := signedPower_pos (conjExp r) hdn_pos
  have hy1 : y ^ (r - 1) = dnPQR p q r x k := by
    have hexp1 : (conjExp r - 1) * (r - 1) = 1 := by
      rw [conjExp_def]; field_simp [sub_ne_zero.mpr hr.ne']; ring
    rw [hy_eq, ← Real.rpow_mul hdn_pos.le, hexp1, Real.rpow_one]
  have hy2 : y ^ r = (dnPQR p q r x k) ^ conjExp r := by
    have hexp2 : (conjExp r - 1) * r = conjExp r := by
      rw [conjExp_def]; field_simp [sub_ne_zero.mpr hr.ne']; ring
    rw [hy_eq, ← Real.rpow_mul hdn_pos.le, hexp2]
  have hkq_ne : k ^ q ≠ 0 := (Real.rpow_pos_of_pos hk.1 q).ne'
  have hsn : |snPQR p q r x k| ^ q = 1 / k ^ q - (1 / k ^ q) * y ^ r := by
    have h := dnPQR_rpow_add_k_rpow_mul_abs_snPQR_rpow hp hq0 hr hk_ico x
    rw [← hy2] at h
    calc |snPQR p q r x k| ^ q = (k ^ q * |snPQR p q r x k| ^ q) / k ^ q := by field_simp [hkq_ne]
      _ = (1 - y ^ r) / k ^ q := by rw [show k ^ q * |snPQR p q r x k| ^ q = 1 - y ^ r by linarith]
      _ = 1 / k ^ q - (1 / k ^ q) * y ^ r := by ring
  exact ⟨hy1, hy2, hsn, by linarith [abs_cnPQR_rpow_add_abs_snPQR_rpow hp hq0 r hk_ico x, hsn]⟩

private def dnPQROdeTarget (p q r k x : ℝ) : Prop :=
  let y := fun t ↦ signedPower (conjExp r) (dnPQR p q r t k)
  HasDerivAt (fun t ↦ signedPower (conjExp q) (deriv y t))
    (-((q / r) ^ (conjExp q - 1)) * k ^ conjExp q * (y x) ^ (r - 1) *
      (1 - 1 / k ^ q + (1 / k ^ q) * (y x) ^ r) ^ (conjExp q / p - 1) *
      (1 - (1 + conjExp q / p) * (1 / k ^ q) +
        (1 + conjExp q / p) * (1 / k ^ q) * (y x) ^ r)) x

private lemma hasDerivAt_signedPower_deriv_signedPower_dnPQR_aux {p q r k x : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hr : 1 < r) (hk : k ∈ Set.Ioo 0 1)
    (hcn_deriv : HasDerivAt (fun t ↦ signedPower (conjExp q) (cnPQR p q r t k))
      (-(conjExp q / p) * signedPower q (snPQR p q r x k) *
        |cnPQR p q r x k| ^ (conjExp q - p) * dnPQR p q r x k) x)
    (hcn_pow : |cnPQR p q r x k| ^ (conjExp q - p) * |cnPQR p q r x k| ^ p =
      |cnPQR p q r x k| ^ conjExp q) : dnPQROdeTarget p q r k x := by
  dsimp only [dnPQROdeTarget]
  let y := fun t ↦ signedPower (conjExp r) (dnPQR p q r t k)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hq' : 1 < conjExp q := conjExp_gt_one hq
  have hk_ico : k ∈ Set.Ico 0 1 := Set.Ioo_subset_Ico_self hk
  have hd_prod := ((hasDerivAt_snPQR hp hq0 hr hk_ico x).mul hcn_deriv).const_mul
    (-((q / r) ^ (conjExp q - 1) * k ^ conjExp q))
  refine (hd_prod.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
    dsimp only [Pi.mul_apply, y]
    have hd_t' : deriv (fun s ↦ signedPower (conjExp r) (dnPQR p q r s k)) t =
        -(((q / r) * k ^ q) * (signedPower q (snPQR p q r t k) * cnPQR p q r t k)) := by
      rw [(hasDerivAt_signedPower_dnPQR hp hq hr hk_ico t).deriv]; ring
    have hc_nonneg : 0 ≤ (q / r) * k ^ q := by positivity [hk.1.le]
    have hk_pow : (k ^ q) ^ (conjExp q - 1) = k ^ conjExp q := by
      rw [← Real.rpow_mul hk.1.le]; congr 1
      rw [conjExp_def]; field_simp [sub_ne_zero.mpr hq.ne']; ring
    rw [hd_t', signedPower_neg, signedPower_mul_of_nonneg hq' hc_nonneg,
      signedPower_mul, signedPower_conjExp_signedPower hq,
      Real.mul_rpow (div_pos hq0 hr0).le (Real.rpow_nonneg hk.1.le q), hk_pow]
    ring)).congr_deriv ?_
  obtain ⟨hy1, _, hsn_eq, hcn_eq⟩ := dnPQR_algebra_of_Ioo hp hq hr hk (x := x)
  have hcn_self : cnPQR p q r x k * signedPower (conjExp q) (cnPQR p q r x k) =
      |cnPQR p q r x k| ^ conjExp q := by rw [mul_comm, signedPower_mul_self hq']
  have hsn_self : snPQR p q r x k * signedPower q (snPQR p q r x k) = |snPQR p q r x k| ^ q := by
    rw [mul_comm, signedPower_mul_self hq]
  have hcn_base : |cnPQR p q r x k| ^ (conjExp q - p) =
      (1 - 1 / k ^ q + (1 / k ^ q) * (y x) ^ r) ^ (conjExp q / p - 1) := by
    rw [← hcn_eq, ← Real.rpow_mul (abs_nonneg _)]; congr 1; field_simp [hp0.ne']
  have hmid : -((q / r) ^ (conjExp q - 1) * k ^ conjExp q) *
        ((cnPQR p q r x k * dnPQR p q r x k) * signedPower (conjExp q) (cnPQR p q r x k) +
          snPQR p q r x k * (-(conjExp q / p) * signedPower q (snPQR p q r x k) *
            |cnPQR p q r x k| ^ (conjExp q - p) * dnPQR p q r x k)) =
      -((q / r) ^ (conjExp q - 1)) * k ^ conjExp q * dnPQR p q r x k *
        |cnPQR p q r x k| ^ (conjExp q - p) *
        (|cnPQR p q r x k| ^ p - (conjExp q / p) * |snPQR p q r x k| ^ q) := by
    rw [← hsn_self]
    linear_combination -((q / r) ^ (conjExp q - 1)) * k ^ conjExp q * dnPQR p q r x k *
      (hcn_self.trans hcn_pow.symm)
  rw [hmid, hy1, hcn_base, hcn_eq, hsn_eq]; ring

/-- Theorem 3.1 (iii) (Eq. (3.5)) at any point $x \in \mathbb{R}$ where $\cn_{p,q,r}(x, k) \ne 0$:
for $p, q, r > 1$ and $k \in (0, 1)$, $y(t) = \phi_{r^*}(\dn_{p,q,r}(t, k)) =
\dn_{p,q,r}^{r^*-1}(t, k)$ satisfies
$$(\phi_{q^*}(y'(x)))' = -\left(\frac{q}{r}\right)^{q^* - 1} k^{q^*} y(x)^{r - 1}
\left(1 - \frac{1}{k^q} + \frac{1}{k^q} y(x)^r\right)^{q^*/p - 1}
\left(1 - \left(1 + \frac{q^*}{p}\right) \frac{1}{k^q} +
\left(1 + \frac{q^*}{p}\right) \frac{1}{k^q} y(x)^r\right).$$ -/
theorem hasDerivAt_signedPower_deriv_signedPower_dnPQR_of_cnPQR_ne_zero {p q r : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hr : 1 < r) {k : ℝ} (hk : k ∈ Set.Ioo 0 1) {x : ℝ}
    (hcn : cnPQR p q r x k ≠ 0) :
    let y := fun t ↦ signedPower (conjExp r) (dnPQR p q r t k)
    HasDerivAt (fun t ↦ signedPower (conjExp q) (deriv y t))
      (-((q / r) ^ (conjExp q - 1)) * k ^ conjExp q * (y x) ^ (r - 1) *
        (1 - 1 / k ^ q + (1 / k ^ q) * (y x) ^ r) ^ (conjExp q / p - 1) *
        (1 - (1 + conjExp q / p) * (1 / k ^ q) +
          (1 + conjExp q / p) * (1 / k ^ q) * (y x) ^ r)) x :=
  hasDerivAt_signedPower_deriv_signedPower_dnPQR_aux hp hq hr hk
    (hasDerivAt_signedPower_conjExp_cnPQR_of_ne_zero hp hq hr (Set.Ioo_subset_Ico_self hk) hcn)
    (by rw [← Real.rpow_add (abs_pos.mpr hcn)]; congr 1; ring)

/-- Theorem 3.1 (iii) (Eq. (3.5)) globally on $\mathbb{R}$ when $p \le q^*$:
for $p, q, r > 1$ with $p \le q^*$, $k \in (0, 1)$, and $x \in \mathbb{R}$,
$y(t) = \phi_{r^*}(\dn_{p,q,r}(t, k)) = \dn_{p,q,r}^{r^*-1}(t, k)$ satisfies Eq. (3.5). -/
theorem hasDerivAt_signedPower_deriv_signedPower_dnPQR {p q r : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hr : 1 < r) (hpq : p ≤ conjExp q) {k : ℝ} (hk : k ∈ Set.Ioo 0 1) (x : ℝ) :
    let y := fun t ↦ signedPower (conjExp r) (dnPQR p q r t k)
    HasDerivAt (fun t ↦ signedPower (conjExp q) (deriv y t))
      (-((q / r) ^ (conjExp q - 1)) * k ^ conjExp q * (y x) ^ (r - 1) *
        (1 - 1 / k ^ q + (1 / k ^ q) * (y x) ^ r) ^ (conjExp q / p - 1) *
        (1 - (1 + conjExp q / p) * (1 / k ^ q) +
          (1 + conjExp q / p) * (1 / k ^ q) * (y x) ^ r)) x := by
  refine hasDerivAt_signedPower_deriv_signedPower_dnPQR_aux hp hq hr hk
    (hasDerivAt_signedPower_conjExp_cnPQR hp hq hr hpq (Set.Ioo_subset_Ico_self hk) x) ?_
  by_cases hcn0 : cnPQR p q r x k = 0
  · rcases eq_or_lt_of_le hpq with heq | hlt
    · simp [hcn0, ← heq, Real.zero_rpow (zero_lt_one.trans hp).ne']
    · simp [hcn0, Real.zero_rpow (sub_pos.mpr hlt).ne', Real.zero_rpow (zero_lt_one.trans hp).ne',
        Real.zero_rpow (zero_lt_one.trans (conjExp_gt_one hq)).ne']
  · rw [← Real.rpow_add (abs_pos.mpr hcn0)]; congr 1; ring

/-- Theorem 3.1 (iii), scalar-field-type specialization (Eq. (3.6)): for $p, r > 1$,
$k \in (0, 1)$, and $x \in \mathbb{R}$, $y(t) = \phi_{r^*}(\dn_{p, p^*, r}(t, k)) =
\dn_{p, p^*, r}^{r^* - 1}(t, k)$ satisfies
$$(\phi_p(y'(x)))' = -\left(\frac{p^*}{r}\right)^{p - 1} k^p y(x)^{r - 1}
\left(1 - \frac{2}{k^{p^*}} + \frac{2}{k^{p^*}} y(x)^r\right).$$ -/
theorem hasDerivAt_signedPower_deriv_signedPower_dnPQR_scalarField {p r : ℝ} (hp : 1 < p)
    (hr : 1 < r) {k : ℝ} (hk : k ∈ Set.Ioo 0 1) (x : ℝ) :
    let y := fun t ↦ signedPower (conjExp r) (dnPQR p (conjExp p) r t k)
    HasDerivAt (fun t ↦ signedPower p (deriv y t))
      (-((conjExp p / r) ^ (p - 1)) * k ^ p * (y x) ^ (r - 1) *
        (1 - 2 / k ^ conjExp p + (2 / k ^ conjExp p) * (y x) ^ r)) x := by
  intro y
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp' : 1 < conjExp p := conjExp_gt_one hp
  have hpp : conjExp (conjExp p) = p := conjExp_conjExp hp.ne'
  have h := hasDerivAt_signedPower_deriv_signedPower_dnPQR hp hp' hr (le_of_eq hpp.symm) hk x
  rw [hpp] at h
  refine h.congr_deriv ?_
  rw [div_self (zero_lt_one.trans hp).ne', sub_self, Real.rpow_zero, mul_one]; ring

/-- For $p, q, r > 1$ with $p > q^*$ and $k \in [0, 1)$, $\phi_{q^*}(\cn_{p,q,r}(\cdot, k))$
is not differentiable at $x = K_{p,q,r}(k)$, refuting the claim $\phi_{q^*}(\cn_{p,q,r}) \in
C^1(\mathbb{R})$ in the proof of Theorem 3.1 (iii) (`arxiv_2024jacobi3para.tex:471`). -/
theorem not_differentiableAt_signedPower_conjExp_cnPQR_at_KPQR {p q r : ℝ} (hp : 1 < p)
    (hq : 1 < q) (hr : 1 < r) (hpq : conjExp q < p) {k : ℝ} (hk : k ∈ Set.Ico 0 1) :
    ¬ DifferentiableAt ℝ (fun t ↦ signedPower (conjExp q) (cnPQR p q r t k))
      (KPQR p q r k) := by
  intro hdiff
  set x₀ := KPQR p q r k
  set f : ℝ → ℝ := fun t ↦ signedPower (conjExp q) (cnPQR p q r t k)
  set g : ℝ → ℝ := fun t ↦ signedPower p (cnPQR p q r t k)
  set L : ℝ := deriv f x₀
  have hL : HasDerivAt f L x₀ := hdiff.hasDerivAt
  have hq' : 1 < conjExp q := conjExp_gt_one hq
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq1 : 0 < conjExp q - 1 := sub_pos.mpr hq'
  set c : ℝ := -(q / conjExp p) * signedPower q (snPQR p q r x₀ k) * dnPQR p q r x₀ k
  have hg_deriv : HasDerivAt g c x₀ := hasDerivAt_signedPower_cnPQR hp hq hr hk x₀
  have hc_neg : c < 0 := by
    have hsn : snPQR p q r x₀ k = 1 := snPQR_KPQR hp hq0 r k hk
    have hdn : 0 < dnPQR p q r x₀ k := dnPQR_pos hp hq0 r hk x₀
    have hp' : 0 < conjExp p := conjExp_pos hp
    dsimp only [c]
    rw [hsn, signedPower_pos q one_pos, Real.one_rpow, mul_one]
    have hpos : 0 < q / conjExp p * dnPQR p q r x₀ k := mul_pos (div_pos hq0 hp') hdn
    linarith only [hpos]
  have hc_abs : 0 < |c| := abs_pos.mpr hc_neg.ne
  have hcn0 : cnPQR p q r x₀ k = 0 := cnPQR_KPQR hp hq0 r k hk
  have hfx0 : f x₀ = 0 := by dsimp only [f]; rw [hcn0, signedPower_zero]
  have hgx0 : g x₀ = 0 := by dsimp only [g]; rw [hcn0, signedPower_zero]
  set θ : ℝ := (conjExp q - 1) / (p - 1)
  have hθ0 : 0 < θ := div_pos hq1 hp1
  have hθ1 : θ < 1 := (div_lt_one hp1).mpr (sub_lt_sub_right hpq 1)
  have hf_eq : ∀ t : ℝ, |f t| = |g t| ^ θ := by
    intro t
    have habs_sp : ∀ {α u : ℝ}, 1 < α → |signedPower α u| = |u| ^ (α - 1) := by
      intro α u hα
      by_cases hu : u = 0
      · simp [hu, Real.zero_rpow (sub_ne_zero.mpr hα.ne')]
      · rw [signedPower_def, ite_eq_right_iff.mpr fun h ↦ absurd h hu, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg u) _),
          ← Real.rpow_add_one (abs_pos.mpr hu).ne']; congr 1; ring
    rw [habs_sp hq', habs_sp hp, ← Real.rpow_mul (abs_nonneg _)]
    congr 1; dsimp only [θ]; field_simp [hp1.ne']
  have hf_bd : ∀ᶠ h : ℝ in 𝓝[>] 0, |f (x₀ + h)| / h ≤ |L| + 1 := by
    have ht : Tendsto (fun h : ℝ ↦ |h⁻¹ * (f (x₀ + h) - f x₀)|) (𝓝[>] 0) (𝓝 |L|) := by
      simpa only [Function.comp_def, smul_eq_mul] using
        (continuous_abs.continuousAt.tendsto).comp hL.tendsto_slope_zero_right
    filter_upwards [ht.eventually (gt_mem_nhds (lt_add_one |L|)), self_mem_nhdsWithin] with
      h hh hpos
    rw [hfx0, sub_zero, abs_mul, abs_inv, abs_of_pos hpos, inv_mul_eq_div] at hh
    exact hh.le
  have hg_lb : ∀ᶠ h : ℝ in 𝓝[>] 0, (|c| / 2) * h ≤ |g (x₀ + h)| := by
    have ht : Tendsto (fun h : ℝ ↦ |h⁻¹ * (g (x₀ + h) - g x₀)|) (𝓝[>] 0) (𝓝 |c|) := by
      simpa only [Function.comp_def, smul_eq_mul] using
        (continuous_abs.continuousAt.tendsto).comp hg_deriv.tendsto_slope_zero_right
    filter_upwards [ht.eventually (lt_mem_nhds (half_lt_self hc_abs)), self_mem_nhdsWithin] with
      h hh hpos
    have hEq : |h⁻¹ * (g (x₀ + h) - g x₀)| = |g (x₀ + h)| / h := by
      rw [hgx0, sub_zero, abs_mul, abs_inv, abs_of_pos hpos, inv_mul_eq_div]
    rw [hEq, lt_div_iff₀ hpos] at hh
    exact hh.le
  have hgrow : Tendsto (fun h : ℝ ↦ (|c| / 2) ^ θ * h ^ (θ - 1)) (𝓝[>] 0) atTop := by
    have hneg_exp : 0 < 1 - θ := sub_pos.mpr hθ1
    have hp_tend : Tendsto (fun h : ℝ ↦ h ^ (1 - θ)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc0 := (Real.continuous_rpow_const hneg_exp.le).continuousAt.tendsto (x := (0 : ℝ))
        simpa [Real.zero_rpow hneg_exp.ne'] using hc0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with h hpos
        exact Real.rpow_pos_of_pos hpos _
    have hinv := tendsto_inv_nhdsGT_zero.comp hp_tend
    have heq : (fun h : ℝ ↦ h ^ (θ - 1)) =ᶠ[𝓝[>] 0] fun h ↦ (h ^ (1 - θ))⁻¹ := by
      filter_upwards [self_mem_nhdsWithin] with h hpos
      rw [show θ - 1 = -(1 - θ) by ring, Real.rpow_neg hpos.le]
    exact tendsto_const_nhds.pos_mul_atTop (Real.rpow_pos_of_pos (half_pos hc_abs) θ)
      (hinv.congr' heq.symm)
  have hcontr : ∀ᶠ h : ℝ in 𝓝[>] 0, |L| + 1 < (|c| / 2) ^ θ * h ^ (θ - 1) :=
    hgrow.eventually_gt_atTop (|L| + 1)
  have hpos_ev : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  have hmem := hpos_ev.and (hf_bd.and (hg_lb.and hcontr))
  obtain ⟨h, hpos, hbd, hlb, hlt⟩ := hmem.exists
  have hpow_le : ((|c| / 2) * h) ^ θ ≤ |f (x₀ + h)| := by
    rw [hf_eq]
    exact Real.rpow_le_rpow (mul_nonneg (half_pos hc_abs).le hpos.le) hlb hθ0.le
  have hdiv_le : (|c| / 2) ^ θ * h ^ (θ - 1) ≤ |f (x₀ + h)| / h := by
    calc (|c| / 2) ^ θ * h ^ (θ - 1)
        = (|c| / 2) ^ θ * (h ^ θ * h⁻¹) := by
          rw [← Real.rpow_neg_one h, ← Real.rpow_add hpos]; ring_nf
      _ = ((|c| / 2) * h) ^ θ / h := by
          rw [Real.mul_rpow (half_pos hc_abs).le hpos.le, div_eq_mul_inv]; ring
      _ ≤ |f (x₀ + h)| / h := div_le_div_of_nonneg_right hpow_le hpos.le
  linarith only [hbd, hlt, hdiv_le]

/-- For $p, q, r > 1$ with $p > q^*$ and $k \in (0, 1)$,
$\phi_{q^*}((\phi_{r^*}(\dn_{p,q,r}(\cdot, k)))')$ is not differentiable at $x = K_{p,q,r}(k)$,
refuting Theorem 3.1 (iii) (`\label{prop:snode}`, Eq. (3.5)) without $p \le q^*$ or
$\cn_{p,q,r}(x, k) \ne 0$. -/
theorem not_differentiableAt_signedPower_deriv_signedPower_dnPQR_at_KPQR {p q r : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hr : 1 < r) (hpq : conjExp q < p) {k : ℝ}
    (hk : k ∈ Set.Ioo 0 1) :
    let y := fun t ↦ signedPower (conjExp r) (dnPQR p q r t k)
    ¬ DifferentiableAt ℝ (fun t ↦ signedPower (conjExp q) (deriv y t)) (KPQR p q r k) := by
  intro y hdiff
  set x₀ := KPQR p q r k
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hq' : 1 < conjExp q := conjExp_gt_one hq
  have hk_ico : k ∈ Set.Ico 0 1 := Set.Ioo_subset_Ico_self hk
  let C : ℝ → ℝ := fun t ↦ -((q / r) ^ (conjExp q - 1) * k ^ conjExp q) * snPQR p q r t k
  have hF_eq : (fun t ↦ signedPower (conjExp q) (deriv y t)) =
      fun t ↦ C t * signedPower (conjExp q) (cnPQR p q r t k) := by
    ext t
    have hd_t : deriv y t =
        -(((q / r) * k ^ q) * (signedPower q (snPQR p q r t k) * cnPQR p q r t k)) := by
      rw [(hasDerivAt_signedPower_dnPQR hp hq hr hk_ico t).deriv]; ring
    have hc_nn : 0 ≤ (q / r) * k ^ q := by positivity [hk.1.le]
    have hk_pow : (k ^ q) ^ (conjExp q - 1) = k ^ conjExp q := by
      rw [← Real.rpow_mul hk.1.le]; congr 1
      rw [conjExp_def]; field_simp [sub_ne_zero.mpr hq.ne']; ring
    rw [hd_t, signedPower_neg, signedPower_mul_of_nonneg hq' hc_nn, signedPower_mul,
      signedPower_conjExp_signedPower hq,
      Real.mul_rpow (div_pos hq0 hr0).le (Real.rpow_nonneg hk.1.le q), hk_pow]
    dsimp only [C]; ring
  have hC_diff : DifferentiableAt ℝ C x₀ :=
    (hasDerivAt_snPQR hp hq0 hr hk_ico x₀).differentiableAt.const_mul _
  have hC_ne : C x₀ ≠ 0 := by
    dsimp only [C]
    rw [snPQR_KPQR hp hq0 r k hk_ico, mul_one]
    exact neg_ne_zero.mpr (mul_ne_zero (Real.rpow_pos_of_pos (div_pos hq0 hr0) _).ne'
      (Real.rpow_pos_of_pos hk.1 _).ne')
  have hdiv_diff : DifferentiableAt ℝ
      (fun t ↦ signedPower (conjExp q) (deriv y t) / C t) x₀ := hdiff.div hC_diff hC_ne
  have hev : (fun t ↦ signedPower (conjExp q) (deriv y t) / C t) =ᶠ[𝓝 x₀]
      fun t ↦ signedPower (conjExp q) (cnPQR p q r t k) := by
    filter_upwards [hC_diff.continuousAt.eventually_ne hC_ne] with t ht
    rw [congrFun hF_eq t, mul_div_cancel_left₀ _ ht]
  exact not_differentiableAt_signedPower_conjExp_cnPQR_at_KPQR hp hq hr hpq hk_ico
    (hdiv_diff.congr_of_eventuallyEq hev.symm)

/-- Concrete counterexample ($p = 3, q = 3, r = 2, k = 1/2$, $x = K_{3,3,2}(1/2)$) refuting
both $\phi_{q^*}(\cn_{p,q,r}) \in C^1(\mathbb{R})$ (`arxiv_2024jacobi3para.tex:471`)
and the unrestricted Eq. (3.5) of Theorem 3.1 (iii) under standing
hypotheses $p, q, r > 1$ and $k \in [0, 1)$. -/
theorem theorem3_1_iii_counterexample :
    (¬ ∀ p q r : ℝ, 1 < p → 1 < q → 1 < r → ∀ k ∈ Set.Ico (0 : ℝ) 1,
      Differentiable ℝ (fun t ↦ signedPower (conjExp q) (cnPQR p q r t k))) ∧
    (¬ ∀ p q r : ℝ, 1 < p → 1 < q → 1 < r → ∀ k ∈ Set.Ico (0 : ℝ) 1, ∀ x : ℝ,
      let y := fun t ↦ signedPower (conjExp r) (dnPQR p q r t k)
      HasDerivAt (fun t ↦ signedPower (conjExp q) (deriv y t))
        (-((q / r) ^ (conjExp q - 1)) * k ^ conjExp q * (y x) ^ (r - 1) *
          (1 - 1 / k ^ q + (1 / k ^ q) * (y x) ^ r) ^ (conjExp q / p - 1) *
          (1 - (1 + conjExp q / p) * (1 / k ^ q) +
            (1 + conjExp q / p) * (1 / k ^ q) * (y x) ^ r)) x) := by
  have hp : (1 : ℝ) < 3 := by norm_num
  have hq : (1 : ℝ) < 3 := by norm_num
  have hr : (1 : ℝ) < 2 := by norm_num
  have hpq : conjExp (3 : ℝ) < 3 := by rw [conjExp_def]; norm_num
  have hk_ioo : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hk_ico : (1 / 2 : ℝ) ∈ Set.Ico 0 1 := Set.Ioo_subset_Ico_self hk_ioo
  refine ⟨fun hall ↦ ?_, fun hall ↦ ?_⟩
  · exact not_differentiableAt_signedPower_conjExp_cnPQR_at_KPQR hp hq hr hpq hk_ico
      (hall 3 3 2 hp hq hr (1 / 2) hk_ico (KPQR 3 3 2 (1 / 2)))
  · exact not_differentiableAt_signedPower_deriv_signedPower_dnPQR_at_KPQR hp hq hr hpq hk_ioo
      (hall 3 3 2 hp hq hr (1 / 2) hk_ico (KPQR 3 3 2 (1 / 2))).differentiableAt

/-- Non-vacuity witness for the repaired Theorem 3.1 (iii) hypotheses:
$(p, q, r, k, x) = (2, 3/2, 2, 1/2, 0)$ jointly satisfy $1 < p, q, r$, strict $p < q^*$,
$k \in (0, 1)$, and $\cn_{p,q,r}(x, k) \ne 0$. -/
theorem theorem3_1_iii_repaired_nonvacuous :
    ∃ p q r k x : ℝ, 1 < p ∧ 1 < q ∧ 1 < r ∧ p < conjExp q ∧ k ∈ Set.Ioo (0 : ℝ) 1 ∧
      cnPQR p q r x k ≠ 0 := by
  refine ⟨2, 3 / 2, 2, 1 / 2, 0, by norm_num, by norm_num, by norm_num, ?_,
    ⟨by norm_num, by norm_num⟩, ?_⟩
  · rw [conjExp_def]; norm_num
  · rw [cnPQR_zero (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 3 / 2) 2 (1 / 2)
      ⟨by norm_num, by norm_num⟩]
    exact one_ne_zero

/-! ### 3. Section 3 Remarks: $k = 0$ Eigenvalue Equation and $k \to 1^-$ Allen–Cahn Limit -/

/-- Global derivative $(\sin_{p,q} x)' = \cos_{p,q} x$ on $\mathbb{R}$. -/
theorem hasDerivAt_sinPQ_global {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (x : ℝ) :
    HasDerivAt (sinPQ p q) (cosPQ p q x) x := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  refine ((hasDerivAt_snPQR hp hq h2 ⟨le_rfl, zero_lt_one⟩ x).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (snPQR_zero_modulus hp hq t).symm)).congr_deriv ?_
  rw [cnPQR_zero_modulus hp hq x, dnPQR_zero_modulus hq, mul_one]

/-- Remark 1 (Eq. (3.7), Drábek–Manásevich 1999): for $p, q > 1$ and $x \in \mathbb{R}$,
$y = \sin_{p,q}$ satisfies $(\phi_p(y'(x)))' = -\frac{q}{p^*} \phi_q(y(x))$. -/
theorem hasDerivAt_signedPower_deriv_sinPQ {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (x : ℝ) :
    let y := sinPQ p q
    HasDerivAt (fun t ↦ signedPower p (deriv y t))
      (-(q / conjExp p) * signedPower q (y x)) x := by
  intro y
  have hq0 : 0 < q := zero_lt_one.trans hq
  have h := hasDerivAt_signedPower_deriv_snPQR_allenCahn hp hq ⟨le_rfl, zero_lt_one⟩ x
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
    congr 2; ext s; exact (snPQR_zero_modulus hp hq0 s).symm)).congr_deriv ?_
  dsimp only [y]; rw [snPQR_zero_modulus hp hq0 x, Real.zero_rpow hq0.ne']; ring

/-- Left-hand limit $\lim_{k \to 1^-} H_{2p, q, (2p)^*}(t, k) = F_{p,q}(t)$ for $t \in [0, 1]$. -/
theorem tendsto_HPQR_allenCahn_one {p q t : ℝ} (hp : 1 < p) (hq : 1 < q)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun k ↦ HPQR (2 * p) q (conjExp (2 * p)) t k)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (arcsinPQ p q t)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have h2p : 1 < 2 * p := by linarith
  have hexp_eq : -(1 - 1 / conjExp (2 * p)) = -(1 / (2 * p)) := by
    rw [← one_sub_one_div_eq_one_div_conjExp (by positivity : 2 * p ≠ 0)]; ring
  have h01_bound : IntervalIntegrable (fun s : ℝ ↦ (1 - s ^ q) ^ (-(1 / p))) volume 0 1 := by
    convert TauCeti.intervalIntegrable_one_sub_rpow_rpow hq0
      (sub_pos.mpr ((div_lt_one hp0).mpr hp)) using 1; ext s; ring_nf
  have hsub_uIcc : Set.uIcc 0 t ⊆ Set.uIcc 0 1 :=
    Set.uIcc_subset_uIcc left_mem_uIcc (by rw [Set.uIcc_of_le zero_le_one]; exact ht)
  have h01_base : IntervalIntegrable (fun s : ℝ ↦ (1 - s ^ q) ^ (-(1 / (2 * p)))) volume 0 1 := by
    convert TauCeti.intervalIntegrable_one_sub_rpow_rpow hq0
      (sub_pos.mpr ((div_lt_one (by positivity)).mpr h2p)) using 1; ext s; ring_nf
  have hdom : Tendsto (fun k ↦ ∫ s in Set.Ioo (0 : ℝ) t,
      (1 - s ^ q) ^ (-(1 / (2 * p))) * (1 - k ^ q * s ^ q) ^ (-(1 / (2 * p))))
      (nhdsWithin 1 (Set.Iio 1))
      (nhds (∫ s in Set.Ioo (0 : ℝ) t, (1 - s ^ q) ^ (-(1 / p)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s ↦ (1 - s ^ q) ^ (-(1 / p))) ?_ ?_
      ((h01_bound.mono_set hsub_uIcc).1.mono_set Set.Ioo_subset_Ioc_self) ?_
    · filter_upwards [inter_mem_nhdsWithin (Set.Iio 1) (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))]
        with k hk
      have h01_k : ContinuousOn (fun s : ℝ ↦ (1 - k ^ q * s ^ q) ^ (-(1 / (2 * p))))
          (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        refine (continuousOn_const.sub (continuousOn_const.mul
          (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq0.le))).rpow_const fun s hs ↦ Or.inl ?_
        simp only [Pi.sub_apply, Pi.mul_apply, id_eq]
        have hsq : s ^ q ≤ 1 := by simpa using Real.rpow_le_rpow hs.1 hs.2 hq0.le
        have hkq : k ^ q < 1 := by simpa using Real.rpow_lt_rpow hk.2.le hk.1 hq0
        linarith [mul_le_of_le_one_right (Real.rpow_nonneg hk.2.le q) hsq]
      exact (((h01_base.mul_continuousOn h01_k).mono_set hsub_uIcc).1.mono_set
        Set.Ioo_subset_Ioc_self).aestronglyMeasurable
    · filter_upwards [inter_mem_nhdsWithin (Set.Iio 1) (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))]
        with k hk
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have h1s : 0 < 1 - s ^ q :=
        sub_pos.mpr (by simpa using Real.rpow_lt_rpow hs.1.le (hs.2.trans_le ht.2) hq0)
      have hkq_lt1 : k ^ q < 1 := by simpa using Real.rpow_lt_rpow hk.2.le hk.1 hq0
      have hle_base : 1 - s ^ q ≤ 1 - k ^ q * s ^ q := by nlinarith [Real.rpow_nonneg hs.1.le q]
      have hpow_le := Real.rpow_le_rpow_of_nonpos h1s hle_base
        (neg_nonpos.mpr (by positivity : 0 ≤ 1 / (2 * p)))
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg h1s.le _)
        (Real.rpow_nonneg (h1s.trans_le hle_base).le _))]
      calc (1 - s ^ q) ^ (-(1 / (2 * p))) * (1 - k ^ q * s ^ q) ^ (-(1 / (2 * p)))
          ≤ (1 - s ^ q) ^ (-(1 / (2 * p))) * (1 - s ^ q) ^ (-(1 / (2 * p))) :=
            mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg h1s.le _)
        _ = (1 - s ^ q) ^ (-(1 / p)) := by
            rw [← Real.rpow_add h1s]; congr 1; field_simp [hp0.ne']; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have h1s : 0 < 1 - s ^ q :=
        sub_pos.mpr (by simpa using Real.rpow_lt_rpow hs.1.le (hs.2.trans_le ht.2) hq0)
      have hbase_tend : Tendsto (fun k : ℝ ↦ 1 - k ^ q * s ^ q)
          (nhdsWithin 1 (Set.Iio 1)) (nhds (1 - s ^ q)) := by
        simpa [Real.one_rpow] using
          ((by fun_prop : Continuous fun k : ℝ ↦ 1 - k ^ q * s ^ q).tendsto 1).mono_left
            nhdsWithin_le_nhds
      have hmul_tend := (hbase_tend.rpow_const (p := -(1 / (2 * p))) (Or.inl h1s.ne')).const_mul
        ((1 - s ^ q) ^ (-(1 / (2 * p))))
      rwa [show (1 - s ^ q) ^ (-(1 / (2 * p))) * (1 - s ^ q) ^ (-(1 / (2 * p))) =
        (1 - s ^ q) ^ (-(1 / p)) by rw [← Real.rpow_add h1s]; congr 1; field_simp [hp0.ne']; ring]
        at hmul_tend
  rw [arcsinPQ_eq_integral_of_nonneg ht.1, intervalIntegral.integral_of_le ht.1,
    integral_Ioc_eq_integral_Ioo]
  exact Filter.Tendsto.congr (fun k ↦ by
    rw [HPQR_def, intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by rw [hexp_eq]) hdom

/-- Left-hand limit $\lim_{k \to 1^-} K_{2p, q, (2p)^*}(k) = \pi_{p,q} / 2$ for $p, q > 1$. -/
theorem tendsto_KPQR_allenCahn_one {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    Tendsto (fun k ↦ KPQR (2 * p) q (conjExp (2 * p)) k)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (piPQ p q / 2)) := by
  simp_rw [← HPQR_one, ← arcsinPQ_one]
  exact tendsto_HPQR_allenCahn_one hp hq (Set.right_mem_Icc.mpr zero_le_one)

private lemma tendsto_snPQR_allenCahn_one_upper {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (x : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in nhdsWithin 1 (Set.Iio 1),
      snPQR (2 * p) q (conjExp (2 * p)) x k < sinPQ p q x + ε := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have h2p : 1 < 2 * p := by linarith
  set y₀ := sinPQ p q x
  have hy₀_mem : y₀ ∈ Set.Icc (-1 : ℝ) 1 := sinPQ_mem_Icc hp hq0 x
  by_cases hy₁_gt : 1 < y₀ + ε
  · filter_upwards [inter_mem_nhdsWithin (Set.Iio 1) (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with k hk
    exact (snPQR_mem_Icc h2p hq0 (conjExp (2 * p)) ⟨hk.2.le, hk.1⟩ x).2.trans_lt hy₁_gt
  · push Not at hy₁_gt
    set y₁ := y₀ + ε
    have hy₁_mem : y₁ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hy₀_mem.1], hy₁_gt⟩
    set h₀ := piPQ p q / 2
    have hh₀_pos : 0 < h₀ := half_pos (piPQ_pos hp hq0)
    set u₀ := periodFold h₀ x
    have hu₀_mem : u₀ ∈ Set.Icc (-h₀) h₀ := periodFold_mem_Icc hh₀_pos x
    have harc_lt : u₀ < arcsinPQ p q y₁ := by
      rw [← Function.invFunOn_eq ((bijOn_arcsinPQ hp hq0).surjOn hu₀_mem)]
      exact strictMonoOn_arcsinPQ hp hq0 hy₀_mem hy₁_mem (by linarith)
    have hu_tend : Tendsto (fun k ↦ periodFold (KPQR (2 * p) q (conjExp (2 * p)) k) x)
        (nhdsWithin 1 (Set.Iio 1)) (nhds u₀) := by
      have hc : ContinuousAt (fun K : ℝ ↦ periodFold K x) h₀ := by
        change ContinuousAt (fun K : ℝ ↦
          (K / (π / 2)) * Real.arcsin (Real.sin ((π / 2) * x / K))) h₀
        fun_prop (disch := exact hh₀_pos.ne')
      exact hc.tendsto.comp (tendsto_KPQR_allenCahn_one hp hq)
    rcases le_or_gt 0 y₁ with hy₁_nonneg | hy₁_neg
    · have hev_lt :=
        hu_tend.eventually_lt (tendsto_HPQR_allenCahn_one hp hq ⟨hy₁_nonneg, hy₁_mem.2⟩) harc_lt
      filter_upwards [inter_mem_nhdsWithin (Set.Iio 1) (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)),
        hev_lt] with k hk huk
      have hk_ico : k ∈ Set.Ico 0 1 := ⟨hk.2.le, hk.1⟩
      have huk_mem := periodFold_mem_Icc (KPQR_pos h2p hq0 (conjExp (2 * p)) hk_ico) x
      set uk := periodFold (KPQR (2 * p) q (conjExp (2 * p)) k) x with huk_def
      rw [snPQR_def]; dsimp only; rw [← huk_def]; split_ifs with hlt_uk
      · have hsurj := (bijOn_HPQR h2p hq0 (conjExp (2 * p)) hk_ico).surjOn
          (⟨by linarith [hlt_uk], by linarith [huk_mem.1]⟩ : -uk ∈ Set.Icc 0 _)
        have hinv_pos : 0 < Function.invFunOn
            (fun t ↦ HPQR (2 * p) q (conjExp (2 * p)) t k) (Set.Icc 0 1) (-uk) := by
          refine (Function.invFunOn_mem hsurj).1.lt_of_ne' fun h0 ↦ ?_
          have hH0 : HPQR (2 * p) q (conjExp (2 * p)) 0 k = -uk := by
            simpa [h0] using Function.invFunOn_eq hsurj
          rw [HPQR_zero] at hH0; linarith [hlt_uk]
        linarith
      · have hsurj := (bijOn_HPQR h2p hq0 (conjExp (2 * p)) hk_ico).surjOn
          (⟨not_lt.mp hlt_uk, huk_mem.2⟩ : uk ∈ Set.Icc 0 _)
        rw [← Function.invFunOn_eq hsurj] at huk
        exact (strictMonoOn_HPQR h2p hq0 hk_ico).lt_iff_lt
          (Function.invFunOn_mem hsurj) ⟨hy₁_nonneg, hy₁_mem.2⟩ |>.mp huk
    · have hy₁_neg_mem : -y₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hy₁_mem.1]⟩
      have harc_neg_lt : arcsinPQ p q (-y₁) < -u₀ := by rw [arcsinPQ_neg]; linarith
      have hev_gt := (tendsto_HPQR_allenCahn_one hp hq hy₁_neg_mem).eventually_lt hu_tend.neg
        harc_neg_lt
      filter_upwards [inter_mem_nhdsWithin (Set.Iio 1) (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)),
        hev_gt] with k hk huk
      have hk_ico : k ∈ Set.Ico 0 1 := ⟨hk.2.le, hk.1⟩
      have huk_mem := periodFold_mem_Icc (KPQR_pos h2p hq0 (conjExp (2 * p)) hk_ico) x
      set uk := periodFold (KPQR (2 * p) q (conjExp (2 * p)) k) x with huk_def
      have hH_pos : 0 < HPQR (2 * p) q (conjExp (2 * p)) (-y₁) k := by
        rw [← HPQR_zero (2 * p) q (conjExp (2 * p)) k]
        exact strictMonoOn_HPQR h2p hq0 hk_ico ⟨le_rfl, zero_le_one⟩ hy₁_neg_mem (by linarith)
      have huk_neg : uk < 0 := by linarith
      rw [snPQR_def]; dsimp only; rw [← huk_def, ite_eq_left_iff.mpr fun h ↦ absurd huk_neg h]
      have hsurj := (bijOn_HPQR h2p hq0 (conjExp (2 * p)) hk_ico).surjOn
        (⟨by linarith, by linarith [huk_mem.1]⟩ : -uk ∈ Set.Icc 0 _)
      rw [← Function.invFunOn_eq hsurj] at huk
      have hlt_inv := (strictMonoOn_HPQR h2p hq0 hk_ico).lt_iff_lt
        hy₁_neg_mem (Function.invFunOn_mem hsurj) |>.mp huk
      linarith

/-- Remark 2 limit: $\lim_{k \to 1^-} \sn_{2p, q, (2p)^*}(x, k) = \sin_{p,q} x$ for all
$p, q > 1$ and $x \in \mathbb{R}$. -/
theorem tendsto_snPQR_allenCahn_one {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (x : ℝ) :
    Tendsto (fun k ↦ snPQR (2 * p) q (conjExp (2 * p)) x k)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (sinPQ p q x)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have h2p : 1 < 2 * p := by linarith
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [inter_mem_nhdsWithin (Set.Iio 1) (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    tendsto_snPQR_allenCahn_one_upper hp hq x hε,
    tendsto_snPQR_allenCahn_one_upper hp hq (-x) hε] with k hk hup_k hlo_k
  rw [snPQR_neg h2p hq0 (conjExp (2 * p)) ⟨hk.2.le, hk.1⟩ x, sinPQ_neg hp hq0 x] at hlo_k
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Remark 2 (Eq. (3.8)): for $p, q > 1$ and $x \in \mathbb{R}$, $y = \sin_{p,q}$ satisfies
$$(\phi_{2p}(y'(x)))' = -\frac{2q}{(2p)^*} \phi_q(y(x)) (1 - |y(x)|^q).$$ -/
theorem hasDerivAt_signedPower_two_mul_deriv_sinPQ {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (x : ℝ) :
    let y := sinPQ p q
    HasDerivAt (fun t ↦ signedPower (2 * p) (deriv y t))
      (-(2 * q / conjExp (2 * p)) * signedPower q (y x) * (1 - |y x| ^ q)) x := by
  intro y
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hd_abs_y : HasDerivAt (fun t ↦ |y t| ^ q) (q * signedPower q (y x) * deriv y x) x := by
    refine ((hasDerivAt_abs_rpow hq (y x)).comp x (hasDerivAt_sinPQ_global hp hq0 x)).congr_deriv ?_
    rw [(hasDerivAt_sinPQ_global hp hq0 x).deriv]
  refine ((hd_abs_y.const_sub 1).mul
    (hasDerivAt_signedPower_deriv_sinPQ hp hq x)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by
      dsimp only [Pi.mul_apply, y]
      rw [signedPower_two_mul hp, (hasDerivAt_sinPQ_global hp hq0 t).deriv]
      congr 1; linarith [abs_cosPQ_rpow_add_abs_sinPQ_rpow hp hq0 t]) |>.congr_deriv ?_
  have hself : deriv y x * signedPower p (deriv y x) = 1 - |y x| ^ q := by
    rw [mul_comm, signedPower_mul_self hp, (hasDerivAt_sinPQ_global hp hq0 x).deriv]
    linarith [abs_cosPQ_rpow_add_abs_sinPQ_rpow hp hq0 x]
  have hcoeff : q + q / conjExp p = 2 * q / conjExp (2 * p) := by
    rw [conjExp_def, conjExp_def]
    have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
    have h2p1 : 2 * p - 1 ≠ 0 := by linarith
    field_simp [hp0.ne', hp1, h2p1]; ring
  linear_combination (-q * signedPower q (y x)) * hself +
    (-signedPower q (y x) * (1 - |y x| ^ q)) * hcoeff

/-- Second derivative of $\sin_{p,q}$ at any point $x \in \mathbb{R}$ where
$(\sin_{p,q} x)' \ne 0$. -/
theorem hasDerivAt_deriv_sinPQ_of_ne_zero {p q : ℝ} (hp : 1 < p) (hq : 1 < q) {x : ℝ}
    (hy' : deriv (sinPQ p q) x ≠ 0) :
    HasDerivAt (deriv (sinPQ p q))
      (-(q / p) * signedPower q (sinPQ p q x) * |deriv (sinPQ p q) x| ^ (2 - p)) x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hphi_ne : signedPower p (deriv (sinPQ p q) x) ≠ 0 := fun h0 ↦ hy' (by
    have h := signedPower_conjExp_signedPower hp (deriv (sinPQ p q) x)
    rw [h0, signedPower_zero] at h; exact h.symm)
  refine ((hasDerivAt_signedPower_of_ne_zero (α := conjExp p)
    (hasDerivAt_signedPower_deriv_sinPQ hp hq x) hphi_ne).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦
      (signedPower_conjExp_signedPower hp (deriv (sinPQ p q) t)).symm)).congr_deriv ?_
  have habs_eq : |signedPower p (deriv (sinPQ p q) x)| = |deriv (sinPQ p q) x| ^ (p - 1) := by
    rcases lt_trichotomy (deriv (sinPQ p q) x) 0 with hneg | heq | hpos'
    · rw [signedPower_of_neg p hneg, abs_neg,
        abs_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr hneg) _), abs_of_neg hneg]
    · exact absurd heq hy'
    · rw [signedPower_pos p hpos', abs_of_pos (Real.rpow_pos_of_pos hpos' _), abs_of_pos hpos']
  have habs_phi : |signedPower p (deriv (sinPQ p q) x)| ^ (conjExp p - 2) =
      |deriv (sinPQ p q) x| ^ (2 - p) := by
    rw [habs_eq, ← Real.rpow_mul (abs_nonneg _)]; congr 1
    rw [conjExp_def]; field_simp [sub_ne_zero.mpr hp.ne']; ring
  have hcoeff : (conjExp p - 1) * (q / conjExp p) = q / p := by
    rw [conjExp_def]; field_simp [hp0.ne', sub_ne_zero.mpr hp.ne']; ring
  rw [habs_phi]
  linear_combination (-signedPower q (sinPQ p q x) * |deriv (sinPQ p q) x| ^ (2 - p)) * hcoeff

/-- Remark 2 pointwise relation where $y' \ne 0$: for $p, q > 1$ and $x \in \mathbb{R}$ with
$y'(x) \ne 0$ ($y = \sin_{p,q}$), $(|y'|^{2p-2} y')'(x) = (2p - 1) |y'(x)|^{2p - 2} y''(x)$,
$1 - |y(x)|^q = |y'(x)|^p$, and dividing Eq. (3.8) by $|y'(x)|^p$ recovers Eq. (3.7). -/
theorem deriv_signedPower_two_mul_deriv_sinPQ_of_ne_zero {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    {x : ℝ} (hy' : deriv (sinPQ p q) x ≠ 0) :
    let y := sinPQ p q
    deriv (fun t ↦ signedPower (2 * p) (deriv y t)) x =
      (2 * p - 1) * |deriv y x| ^ (2 * p - 2) * deriv (deriv y) x ∧
    1 - |y x| ^ q = |deriv y x| ^ p ∧
    deriv (fun t ↦ signedPower (2 * p) (deriv y t)) x =
      ((2 * p - 1) / (p - 1)) * |deriv y x| ^ p *
        deriv (fun t ↦ signedPower p (deriv y t)) x := by
  intro y
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  have hd2 := hasDerivAt_deriv_sinPQ_of_ne_zero hp hq hy'
  have h_id1 : deriv (fun t ↦ signedPower (2 * p) (deriv y t)) x =
      (2 * p - 1) * |deriv y x| ^ (2 * p - 2) * deriv (deriv y) x := by
    dsimp only [y]; rw [(hasDerivAt_signedPower_of_ne_zero (α := 2 * p) hd2 hy').deriv, hd2.deriv]
  have h_id2 : 1 - |y x| ^ q = |deriv y x| ^ p := by
    rw [(hasDerivAt_sinPQ_global hp hq0 x).deriv]
    linarith [abs_cosPQ_rpow_add_abs_sinPQ_rpow hp hq0 x]
  have h_id3 : deriv (fun t ↦ signedPower (2 * p) (deriv y t)) x =
      ((2 * p - 1) / (p - 1)) * |deriv y x| ^ p *
        deriv (fun t ↦ signedPower p (deriv y t)) x := by
    rw [(hasDerivAt_signedPower_two_mul_deriv_sinPQ hp hq x).deriv,
      (hasDerivAt_signedPower_deriv_sinPQ hp hq x).deriv, h_id2, conjExp_def, conjExp_def]
    have h2p1 : 2 * p - 1 ≠ 0 := by linarith
    field_simp [hp0.ne', hp1, h2p1]
  exact ⟨h_id1, h_id2, h_id3⟩

end Papers.arxiv_2510_11443
