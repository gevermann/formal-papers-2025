module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Precup, Andrei Stan, "Hybrid
   Nehari-Schauder type fixed point results and applications", arXiv:2512.05054,
   https://arxiv.org/abs/2512.05054. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05054.NehariSchauder
public import PaperLib.Analysis.IntegralOperator.CompactKernel
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Section 3: Application to a System of Nonlinear Integral Equations

This module formalizes Section 3 (`\section{Application}`) of *Hybrid Nehari-Schauder type fixed
point results and applications* (`arXiv:2512.05054`) on the Banach space $C([0,1], \mathbb{R})$
endowed with the supremum norm:
$$
u(t) = \int_0^1 k_1(t, \theta) f(u(\theta), v(\theta))\, d\theta := T_1(u, v)(t), \qquad
v(t) = \int_0^1 k_2(t, \theta) g(u(\theta), v(\theta))\, d\theta := T_2(u, v)(t).
$$
All theorems are proved under standard Lean axioms on the genuine canonical carrier
`C(unitInterval, ℝ)`. Counterexamples to literal `(H5)`, power-law nonlinearities, and the
end-to-end concrete witness live in `Papers.arxiv_2512_05054.IntegralExamples`.

## Main declarations

- `subintervalSet`, `integralOp`, `continuous_integralOp`,
  `isCompletelyContinuousOn_integralOp`: compact subinterval $[a, b] \subseteq [0, 1]$, nonlinear
  integral operator, continuity, and complete continuity via Atkinson--Fredholm kernel compactness.
- `harnackCone`, `mem_harnackCone_iff_sInf`, `isNondegenerateCone_harnackCone`: the Harnack-type
  cone $K_1 \subseteq C([0,1], \mathbb{R})$.
- `integralNehariFunctional`, `continuous_integralNehariFunctional`,
  `hasScalingZeroProperty_integralNehariFunctional`, `integralNehariFunctional_scale_eq`:
  the $L^2([0,1])$-type comparison functional $\mathcal{F}$ and its scaling representation.
- `kernelAlpha1`, `kernelAlpha2`, `kernelAlpha3`, `exists_eq_kernelAlpha1`,
  `exists_eq_kernelAlpha3`, `kernelAlpha2_eq_intervalIntegral`: kernel constants
  $\alpha_1, \alpha_2, \alpha_3$ and compactness attainment.
- `HasHarnackKernelH1`, `HasZeroRatioBoundH2`, `ExistsZeroRatioBoundH2`,
  `HasInfinityRatioBoundH3`, `HasStrictMonoRatioH4`, `HasLiteralUpperBoundH5`,
  `HasRepairedBoundH5`: conditions `(H1)`--`(H5)` and the repaired two-sided radius-scaled `(H5)`.
- `mapsTo_integralOp_second_closedBall`, `mapsTo_integralOp_first_harnackCone`,
  `hasSphereScaleBounds_integralOp`, `hasUniqueNehariScale_integralOp`,
  `exists_solution_integralSystem`: invariance, `(h2)`, `(h1)`, and the Section 3 existence
  theorem.

## Source correspondence

Corresponds to Section 3 (`\section{Application}`) of `bjourdoc.tex`:
- System `(3.1)`: `integralOp`, `exists_solution_integralSystem`.
- Cone $K_1$, ball $B_R$, functional $\mathcal{F}$, and constants $\alpha_1, \alpha_2, \alpha_3$:
  `harnackCone`, `Metric.closedBall`, `integralNehariFunctional`, `kernelAlpha1`, `kernelAlpha2`,
  `kernelAlpha3`.
  - Note: in the source display defining $\mathcal{F}(u, \tilde{u})$, the outer integrand factor
    is printed as $u(t)$, whereas equation `(3.6)` and all subsequent
    evaluations in Section 3 evaluate
    $\mathcal{F}(T_1(\sigma u, v), \sigma u) = \int_0^1 (T_1(\sigma u, v)(t) - \sigma u(t))
    \sigma u(t)\, dt$. `integralNehariFunctional` uses the form matching `(3.6)`.
  - Note: in the check of `(h2)`, the source intermediate lines print `c_2 / \alpha_1` and
    `c_2 (1 / \alpha_1) \Phi(\cdot)` in place of `c_2 \alpha_1`, and once omit the subscript `2`
    in `\alpha_2`. The proofs here establish the exact estimates.
- Conditions `(H1)`--`(H5)`:
  `HasHarnackKernelH1`, `ExistsZeroRatioBoundH2`, `HasInfinityRatioBoundH3`,
  `HasStrictMonoRatioH4`, `HasLiteralUpperBoundH5`, `HasRepairedBoundH5`.

## Formalization Notes

Condition `(H5)` in Section 3 of `arXiv:2512.05054` requires only the one-sided bound
$g(x, y) \le \alpha$ for $x \ge 0$ and $|y| \le R$, where $\alpha < 1 / \alpha_3$, omitting both
a lower bound ($|g(x, y)| \le \alpha$) and the radius factor $R$ ($\alpha \le R / \alpha_3$).
Replacing `(H5)` with the repaired condition `HasRepairedBoundH5`
($\exists \alpha,\; \alpha \alpha_3 \le R \wedge \forall x \ge 0,\; |y| \le R \implies
|g(x, y)| \le \alpha$) restores $T_2(K_1 \times B_R) \subseteq B_R$ and the full existence proof
(`exists_solution_integralSystem`); see `README.md#formalization-notes` and
`Papers.arxiv_2512_05054.IntegralExamples` for counterexamples.
-/

@[expose] public section

namespace Papers.arxiv_2512_05054

open Bornology Filter MeasureTheory Metric Set Topology

/-! ### Section 3.1: Unit interval, integral operators, and complete continuity -/

section CarriersAndOperators

/-- The subset $\{t \in [0, 1] : t \in [a, b]\}$ as a set in `unitInterval`. -/
def subintervalSet (a b : ℝ) : Set unitInterval := {t : unitInterval | (t : ℝ) ∈ Set.Icc a b}

lemma subintervalSet_def (a b : ℝ) :
    subintervalSet a b = {t : unitInterval | (t : ℝ) ∈ Set.Icc a b} := rfl

@[simp, grind =]
lemma mem_subintervalSet_iff {a b : ℝ} {t : unitInterval} :
    t ∈ subintervalSet a b ↔ (t : ℝ) ∈ Set.Icc a b := Iff.rfl

private lemma isCompact_subintervalSet (a b : ℝ) : IsCompact (subintervalSet a b) :=
  (isClosed_Icc.preimage continuous_subtype_val).isCompact

private lemma measurableSet_subintervalSet (a b : ℝ) : MeasurableSet (subintervalSet a b) :=
  measurableSet_Icc.preimage measurable_subtype_coe

private lemma nonempty_subintervalSet {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (subintervalSet a b).Nonempty := ⟨⟨a, ha, hab.trans hb⟩, le_rfl, hab⟩

private lemma subintervalSet_eq_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    subintervalSet a b = Set.Icc (⟨a, ha, hab.trans hb⟩ : unitInterval) ⟨b, ha.trans hab, hb⟩ := rfl

private lemma continuous_integrable_unitIcc {φ : unitInterval → ℝ} (hφ : Continuous φ) :
    Integrable φ := hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace φ)

private lemma volume_real_unitIcc_univ :
    (volume : Measure unitInterval).real (Set.univ : Set unitInterval) = 1 := by simp [Measure.real]

private lemma norm_one_unitIcc : ‖(1 : C(unitInterval, ℝ))‖ = 1 := by simp

private lemma mem_Icc_of_mem_closedBall {v : C(unitInterval, ℝ)} {R : ℝ}
    (hv : v ∈ Metric.closedBall (0 : C(unitInterval, ℝ)) R) (θ : unitInterval) :
    v θ ∈ Set.Icc (-R) R := by
  rw [Metric.mem_closedBall, dist_zero_right] at hv
  exact abs_le.1 <| by
    simpa only [Real.norm_eq_abs] using (ContinuousMap.norm_coe_le_norm v θ).trans hv

private lemma integrable_kernel_row (k : C(unitInterval × unitInterval, ℝ)) (t : unitInterval) :
    Integrable (fun θ : unitInterval ↦ k (t, θ)) :=
  continuous_integrable_unitIcc
    (k.continuous.comp
      (continuous_const.prodMk continuous_id : Continuous fun θ : unitInterval ↦ (t, θ)))

private lemma integrable_kernel_mul (k : C(unitInterval × unitInterval, ℝ)) (w : C(unitInterval, ℝ))
    (t : unitInterval) : Integrable (fun θ : unitInterval ↦ k (t, θ) * w θ) :=
  continuous_integrable_unitIcc
    ((k.continuous.comp
      (continuous_const.prodMk continuous_id : Continuous fun θ : unitInterval ↦ (t, θ))).mul
      w.continuous)

private lemma integrable_fredholm_mul (k : C(unitInterval × unitInterval, ℝ)) (w u : C(unitInterval,
    ℝ)) :
    Integrable (fun t : unitInterval ↦ (∫ θ : unitInterval, k (t, θ) * w θ) * u t) := by
  change Integrable (fun t : unitInterval ↦
    (IntegralEquation.fredholmIntegralCLM (volume : Measure unitInterval) k w t) * u t)
  exact continuous_integrable_unitIcc
    ((IntegralEquation.fredholmIntegralCLM (volume : Measure unitInterval) k w).continuous.mul
      u.continuous)

private lemma continuous_setIntegral_kernel (k : C(unitInterval × unitInterval, ℝ)) (a b : ℝ) :
    Continuous (fun t : unitInterval ↦ ∫ θ in subintervalSet a b, k (t, θ)) := by
  rw [Metric.continuous_iff]; intro t₀ ε hε
  obtain ⟨δ, hδ, hb⟩ := (isL1ContinuousKernel_iff_forall_continuous.1
    (IsL1ContinuousKernel.continuous (volume : Measure unitInterval) k)).2 t₀ ε hε
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, ← integral_sub (integrable_kernel_row k t).integrableOn
    (integrable_kernel_row k t₀).integrableOn]
  calc |∫ θ in subintervalSet a b, (k (t, θ) - k (t₀, θ))|
      = ‖∫ θ in subintervalSet a b, (k (t, θ) - k (t₀, θ))‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ θ in subintervalSet a b, ‖k (t, θ) - k (t₀, θ)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ θ : unitInterval, |k (t, θ) - k (t₀, θ)| := by
        have hint_abs : Integrable (fun θ : unitInterval ↦ |k (t, θ) - k (t₀, θ)|) :=
          ((integrable_kernel_row k t).sub (integrable_kernel_row k t₀)).abs
        simpa only [Real.norm_eq_abs] using
          setIntegral_le_integral hint_abs (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
    _ < ε := hb t ht

private lemma integral_sq_pos_of_ne_zero {u : C(unitInterval, ℝ)} (hu : u ≠ 0) :
    0 < ∫ t : unitInterval, (u t) ^ 2 := by
  have hex : ∃ t₀ : unitInterval, u t₀ ≠ 0 := by
    by_contra h; push Not at h; exact hu (ContinuousMap.ext h)
  obtain ⟨t₀, ht₀⟩ := hex
  let φ : unitInterval → ℝ := fun t ↦ (u t) ^ 2
  have hφ_cont : Continuous φ := u.continuous.pow 2
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hφ_cont t₀ ((u t₀) ^ 2 / 2) (by positivity)
  let r : ℝ := min (δ / 2) (1 / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ) (by norm_num)
  let x : unitInterval := if ht : (t₀ : ℝ) ≤ 1 / 2 then t₀ else
    ⟨(t₀ : ℝ) - r, by linarith [min_le_right (δ / 2) (1 / 2)], by linarith [t₀.2.2]⟩
  let y : unitInterval := if ht : (t₀ : ℝ) ≤ 1 / 2 then
    ⟨(t₀ : ℝ) + r, by linarith [t₀.2.1], by linarith [min_le_right (δ / 2) (1 / 2)]⟩ else t₀
  have hxy_sub : (y : ℝ) - (x : ℝ) = r := by dsimp only [x, y]; split_ifs <;> ring
  have hIcc_ball : Set.Icc x y ⊆ Metric.ball t₀ δ := fun t ht ↦ by
    change |(t : ℝ) - (t₀ : ℝ)| < δ
    have hxt : (x : ℝ) ≤ (t : ℝ) := ht.1; have hty : (t : ℝ) ≤ (y : ℝ) := ht.2
    have hle : |(t : ℝ) - (t₀ : ℝ)| ≤ r := by
      dsimp only [x, y] at hxt hty
      split_ifs at hxt hty with ht₀ <;> rw [abs_le] <;> constructor <;> linarith
    exact hle.trans_lt ((min_le_left (δ / 2) (1 / 2)).trans_lt (half_lt_self hδ))
  have hvol : (volume : Measure unitInterval).real (Set.Icc x y) = r := by
    rw [Measure.real, unitInterval.volume_Icc, hxy_sub, ENNReal.toReal_ofReal hr_pos.le]
  have hset_int : ((u t₀) ^ 2 / 2) * r ≤ ∫ t in Set.Icc x y, φ t := by
    calc ((u t₀) ^ 2 / 2) * r
        = ((volume : Measure unitInterval).real (Set.Icc x y)) • ((u t₀) ^ 2 / 2) := by
            rw [hvol, smul_eq_mul, mul_comm]
      _ = ∫ _ in Set.Icc x y, (u t₀) ^ 2 / 2 := (setIntegral_const _).symm
      _ ≤ ∫ t in Set.Icc x y, φ t := setIntegral_mono_on integrableOn_const
            (continuous_integrable_unitIcc hφ_cont).integrableOn measurableSet_Icc fun t ht ↦ by
              have hd := hball t (hIcc_ball ht); rw [Real.dist_eq, abs_lt] at hd; linarith [hd.1]
  exact (mul_pos (half_pos (sq_pos_of_ne_zero ht₀)) hr_pos).trans_le
    (hset_int.trans (setIntegral_le_integral (continuous_integrable_unitIcc hφ_cont)
      (Filter.Eventually.of_forall fun t ↦ sq_nonneg (u t))))

private lemma sq_integral_le_integral_sq_unitIcc (u : C(unitInterval, ℝ)) :
    (∫ t : unitInterval, u t) ^ 2 ≤ ∫ t : unitInterval, (u t) ^ 2 := by
  let c : ℝ := ∫ t : unitInterval, u t
  have h0 : 0 ≤ ∫ t : unitInterval, ((u t) ^ 2 - 2 * c * u t + c ^ 2) := integral_nonneg fun t ↦ by
    have : (u t) ^ 2 - 2 * c * u t + c ^ 2 = (u t - c) ^ 2 := by ring
    rw [this]; exact sq_nonneg _
  have hu1 := continuous_integrable_unitIcc u.continuous
  have hu2 := continuous_integrable_unitIcc (u.continuous.pow 2)
  rw [integral_add (f := fun t : unitInterval ↦ (u t) ^ 2 - 2 * c * u t) (g := fun _ ↦ c ^ 2)
      (hu2.sub (hu1.const_mul (2 * c))) (integrable_const _),
    integral_sub (f := fun t : unitInterval ↦ (u t) ^ 2) (g := fun t : unitInterval ↦ 2 * c * u t)
      hu2 (hu1.const_mul (2 * c)),
    integral_const_mul, integral_const, volume_real_unitIcc_univ, one_smul] at h0
  change 0 ≤ (∫ t : unitInterval, (u t) ^ 2) - 2 * c * c + c ^ 2 at h0
  linarith

/-- Nonlinear Hammerstein-type integral operator
$T(u, v)(t) = \int_0^1 k(t, \theta) h(u(\theta), v(\theta))\, d\theta$ on
$C([0,1], \mathbb{R}) \times C([0,1], \mathbb{R}) \to C([0,1], \mathbb{R})$. -/
noncomputable def integralOp (k : C(unitInterval × unitInterval, ℝ)) (h : C(ℝ × ℝ, ℝ))
    (p : C(unitInterval, ℝ) × C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  IntegralEquation.fredholmIntegralCLM (volume : Measure unitInterval) k
    ⟨fun θ : unitInterval ↦ h (p.1 θ, p.2 θ),
      h.continuous.comp (p.1.continuous.prodMk p.2.continuous)⟩

lemma integralOp_def (k : C(unitInterval × unitInterval, ℝ)) (h : C(ℝ × ℝ, ℝ))
    (p : C(unitInterval, ℝ) × C(unitInterval, ℝ)) :
    integralOp k h p = IntegralEquation.fredholmIntegralCLM (volume : Measure unitInterval) k
      ⟨fun θ : unitInterval ↦ h (p.1 θ, p.2 θ),
        h.continuous.comp (p.1.continuous.prodMk p.2.continuous)⟩ := rfl

@[simp, grind =]
lemma integralOp_apply (k : C(unitInterval × unitInterval, ℝ)) (h : C(ℝ × ℝ, ℝ))
    (p : C(unitInterval, ℝ) × C(unitInterval, ℝ)) (t : unitInterval) :
    integralOp k h p t = ∫ θ : unitInterval, k (t, θ) * h (p.1 θ, p.2 θ) := rfl

private lemma continuous_nemytskiiPair (h : C(ℝ × ℝ, ℝ)) :
    Continuous (fun p : C(unitInterval, ℝ) × C(unitInterval, ℝ) ↦
      (⟨fun θ : unitInterval ↦ h (p.1 θ, p.2 θ),
        h.continuous.comp (p.1.continuous.prodMk p.2.continuous)⟩ : C(unitInterval, ℝ))) := by
  have hprod_lip : LipschitzWith 1 (fun p : C(unitInterval, ℝ) × C(unitInterval,
    ℝ) ↦ p.1.prodMk p.2) := by
    rw [lipschitzWith_iff_dist_le_mul]; intro p q
    rw [NNReal.coe_one, one_mul, ContinuousMap.dist_le dist_nonneg]; intro θ
    rw [ContinuousMap.prod_eval, ContinuousMap.prod_eval, Prod.dist_eq, Prod.dist_eq]
    exact max_le ((ContinuousMap.dist_apply_le_dist θ).trans (le_max_left _ _))
      ((ContinuousMap.dist_apply_le_dist θ).trans (le_max_right _ _))
  exact (ContinuousMap.continuous_postcomp h).comp hprod_lip.continuous

/-- Continuity of `integralOp k h` on $C([0,1], \mathbb{R}) \times C([0,1], \mathbb{R})$. -/
theorem continuous_integralOp (k : C(unitInterval × unitInterval, ℝ)) (h : C(ℝ × ℝ, ℝ)) :
    Continuous (integralOp k h) :=
  (IntegralEquation.fredholmIntegralCLM (volume : Measure unitInterval) k).continuous.comp
    (continuous_nemytskiiPair h)

/-- Complete continuity of `integralOp k h` on any domain $S$ (in particular on $K_1 \times D$),
derived from the Atkinson--Fredholm compactness of continuous-kernel integral operators. -/
theorem isCompletelyContinuousOn_integralOp (k : C(unitInterval × unitInterval, ℝ))
    (h : C(ℝ × ℝ, ℝ)) (S : Set (C(unitInterval, ℝ) × C(unitInterval, ℝ))) :
    FixedPoint.IsCompletelyContinuousOn (integralOp k h) S := by
  refine ⟨(continuous_integralOp k h).continuousOn, fun B _ hBb ↦ ?_⟩
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hBb; let R₀ : ℝ := max R 0
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (h.continuous.continuousOn : ContinuousOn h (Set.Icc (-R₀) R₀ ×ˢ Set.Icc (-R₀) R₀))
  let N : C(unitInterval, ℝ) × C(unitInterval, ℝ) → C(unitInterval, ℝ) := fun p ↦
    ⟨fun θ : unitInterval ↦ h (p.1 θ, p.2 θ),
      h.continuous.comp (p.1.continuous.prodMk p.2.continuous)⟩
  have hNB_bdd : Bornology.IsBounded (N '' B) := by
    rw [isBounded_iff_forall_norm_le]; refine ⟨max M 0, ?_⟩
    rintro _ ⟨p, hp, rfl⟩; refine (ContinuousMap.norm_le _ (le_max_right M 0)).2 fun θ ↦ ?_
    have hp_norm := (hR p hp).trans (le_max_left R 0)
    have h1 : |p.1 θ| ≤ R₀ := by
      simpa only [Real.norm_eq_abs] using
        (ContinuousMap.norm_coe_le_norm p.1 θ).trans ((norm_fst_le p).trans hp_norm)
    have h2 : |p.2 θ| ≤ R₀ := by
      simpa only [Real.norm_eq_abs] using
        (ContinuousMap.norm_coe_le_norm p.2 θ).trans ((norm_snd_le p).trans hp_norm)
    exact (hM (p.1 θ, p.2 θ) ⟨abs_le.1 h1, abs_le.1 h2⟩).trans (le_max_left M 0)
  have hW_compact : IsCompactOperator
      (IntegralEquation.fredholmIntegralCLM (volume : Measure unitInterval) k) := by
    rw [← l1ContinuousKernelCLM_eq_fredholmIntegralCLM (volume : Measure unitInterval) k]
    exact isCompactOperator_l1ContinuousKernelCLM (volume : Measure unitInterval)
      (fun x y ↦ k (x, y)) (IsL1ContinuousKernel.continuous (volume : Measure unitInterval) k)
  have himg_eq : integralOp k h '' B =
      IntegralEquation.fredholmIntegralCLM (volume : Measure unitInterval) k '' (N '' B) := by
    ext y; simp [integralOp_def, N]
  exact himg_eq ▸ hW_compact.isCompact_closure_image_of_bounded hNB_bdd

end CarriersAndOperators

/-! ### Section 3.2: Harnack cone, Nehari functional, and kernel constants -/

section ConeFunctionalConstants

/-- Harnack-type cone in $C([0,1], \mathbb{R})$ associated with a subinterval $[a, b] \subseteq
[0, 1]$ and constant $c_1$:
$$K_1 := \{u \in C([0,1], \mathbb{R}) : u \ge 0 \text{ and } \forall t \in [a, b],\;
c_1 \|u\|_\infty \le u(t)\}.$$ -/
def harnackCone (a b c₁ : ℝ) : Set C(unitInterval, ℝ) :=
  {u : C(unitInterval, ℝ) | (∀ t : unitInterval, 0 ≤ u t) ∧
    ∀ t ∈ subintervalSet a b, c₁ * ‖u‖ ≤ u t}

lemma harnackCone_def (a b c₁ : ℝ) : harnackCone a b c₁ =
    {u : C(unitInterval, ℝ) | (∀ t : unitInterval, 0 ≤ u t) ∧
      ∀ t ∈ subintervalSet a b, c₁ * ‖u‖ ≤ u t} := rfl

@[simp, grind =]
lemma mem_harnackCone_iff {a b c₁ : ℝ} {u : C(unitInterval, ℝ)} : u ∈ harnackCone a b c₁ ↔
    (∀ t : unitInterval, 0 ≤ u t) ∧ ∀ t ∈ subintervalSet a b, c₁ * ‖u‖ ≤ u t := Iff.rfl

/-- Equivalence between `u ∈ harnackCone a b c₁` and the minimum form
$\min_{t \in [a, b]} u(t) \ge c_1 \|u\|_\infty$ for $[a, b] \subseteq [0, 1]$ nonempty. -/
theorem mem_harnackCone_iff_sInf {a b c₁ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    {u : C(unitInterval, ℝ)} : u ∈ harnackCone a b c₁ ↔
      (∀ t : unitInterval, 0 ≤ u t) ∧ c₁ * ‖u‖ ≤ sInf (u '' subintervalSet a b) := by
  have himg_ne := (nonempty_subintervalSet ha hab hb).image u
  have himg_bdd := ((isCompact_subintervalSet a b).image u.continuous).bddBelow
  rw [mem_harnackCone_iff, and_congr_right_iff]; intro _
  rw [le_csInf_iff himg_bdd himg_ne]
  exact ⟨fun h _ ⟨t, ht, hteq⟩ ↦ hteq ▸ h t ht, fun h t ht ↦ h (u t) ⟨t, ht, rfl⟩⟩

/-- `harnackCone a b c₁` is a non-degenerate cone in $C([0,1], \mathbb{R})$ whenever
$0 \le c_1 \le 1$. -/
theorem isNondegenerateCone_harnackCone {a b c₁ : ℝ} (hc₁_nonneg : 0 ≤ c₁) (hc₁_le : c₁ ≤ 1) :
    IsNondegenerateCone (harnackCone a b c₁) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have heq : harnackCone a b c₁ = (⋂ t : unitInterval, {u : C(unitInterval, ℝ) | 0 ≤ u t}) ∩
        (⋂ t ∈ subintervalSet a b, {u : C(unitInterval, ℝ) | c₁ * ‖u‖ ≤ u t}) := by
      ext u; simp [mem_harnackCone_iff]
    rw [heq]
    exact (isClosed_iInter fun t ↦
        isClosed_le continuous_const (ContinuousMap.evalCLM ℝ t).continuous).inter
      (isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦
        isClosed_le (continuous_const.mul continuous_norm) (ContinuousMap.evalCLM ℝ t).continuous)
  · intro u hu v hv α β hα hβ _
    refine ⟨fun t ↦ add_nonneg (mul_nonneg hα (hu.1 t)) (mul_nonneg hβ (hv.1 t)), fun t ht ↦ ?_⟩
    have hnorm : ‖α • u + β • v‖ ≤ α * ‖u‖ + β * ‖v‖ := (norm_add_le _ _).trans_eq
      (by rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ])
    calc c₁ * ‖α • u + β • v‖ ≤ c₁ * (α * ‖u‖ + β * ‖v‖) :=
          mul_le_mul_of_nonneg_left hnorm hc₁_nonneg
      _ = α * (c₁ * ‖u‖) + β * (c₁ * ‖v‖) := by ring
      _ ≤ α * u t + β * v t := add_le_add (mul_le_mul_of_nonneg_left (hu.2 t ht) hα)
          (mul_le_mul_of_nonneg_left (hv.2 t ht) hβ)
      _ = (α • u + β • v) t := rfl
  · intro r hr u hu
    refine ⟨fun t ↦ mul_nonneg hr (hu.1 t), fun t ht ↦ ?_⟩
    calc c₁ * ‖r • u‖ = r * (c₁ * ‖u‖) := by rw [norm_smul, Real.norm_of_nonneg hr]; ring
      _ ≤ r * u t := mul_le_mul_of_nonneg_left (hu.2 t ht) hr
      _ = (r • u) t := rfl
  · refine ⟨(1 : C(unitInterval, ℝ)), ⟨fun _ ↦ zero_le_one, fun t _ ↦ ?_⟩, ?_⟩
    · simpa only [norm_one_unitIcc, mul_one, ContinuousMap.one_apply] using hc₁_le
    · intro h0; have hev := congrArg (fun φ : C(unitInterval, ℝ) ↦ φ 0) h0; norm_num at hev

/-- Nehari comparison functional on $C([0,1], \mathbb{R})$:
$\mathcal{F}(w, z) = \int_0^1 (w(t) - z(t)) z(t)\, dt$. -/
noncomputable def integralNehariFunctional (p : C(unitInterval, ℝ) × C(unitInterval, ℝ)) : ℝ :=
  ∫ t : unitInterval, (p.1 t - p.2 t) * p.2 t

lemma integralNehariFunctional_def (p : C(unitInterval, ℝ) × C(unitInterval, ℝ)) :
    integralNehariFunctional p = ∫ t : unitInterval, (p.1 t - p.2 t) * p.2 t := rfl

@[simp, grind =]
lemma integralNehariFunctional_apply (w z : C(unitInterval, ℝ)) :
    integralNehariFunctional (w, z) = ∫ t : unitInterval, (w t - z t) * z t := rfl

/-- Continuity of `integralNehariFunctional` on $C([0,1], \mathbb{R}) \times C([0,1], \mathbb{R})$.
-/
theorem continuous_integralNehariFunctional : Continuous integralNehariFunctional := by
  have heq : integralNehariFunctional =
      fun p : C(unitInterval, ℝ) × C(unitInterval, ℝ) ↦
        IntegralEquation.integralFunctionalCLM (volume : Measure unitInterval) ((p.1 -
          p.2) * p.2) :=
    funext fun _ ↦ rfl
  rw [heq]
  exact (IntegralEquation.integralFunctionalCLM (volume : Measure unitInterval)).continuous.comp
    ((continuous_fst.sub continuous_snd).mul continuous_snd)

/-- `integralNehariFunctional` satisfies `HasScalingZeroProperty` on every subset of
$C([0,1], \mathbb{R})$. -/
theorem hasScalingZeroProperty_integralNehariFunctional (S : Set C(unitInterval, ℝ)) :
    HasScalingZeroProperty S integralNehariFunctional := by
  intro u _ hu0 lam _
  have hsq_pos : 0 < ∫ t : unitInterval, (u t) ^ 2 := integral_sq_pos_of_ne_zero hu0
  have heq : integralNehariFunctional (lam • u, u) = (lam - 1) * ∫ t : unitInterval, (u t) ^ 2 := by
    rw [integralNehariFunctional_apply]
    have hfun : (fun t : unitInterval ↦ ((lam • u) t - u t) * u t) =
        fun t : unitInterval ↦ (lam - 1) * (u t) ^ 2 := by
      ext t; simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
    rw [hfun, integral_const_mul]
  rw [heq, mul_eq_zero, or_iff_left hsq_pos.ne', sub_eq_zero]

/-- Scaling identity for `integralNehariFunctional`: for $\sigma > 0$,
$$\mathcal{F}(T_1(\sigma u, v), \sigma u) = \sigma^2 \left(
\int_0^1 \left(\int_0^1 \frac{1}{\sigma} k_1(t, \theta) f(\sigma u(\theta), v(\theta))\,
d\theta\right) u(t)\, dt - \int_0^1 u(t)^2\, dt\right).$$ -/
theorem integralNehariFunctional_scale_eq (k₁ : C(unitInterval × unitInterval, ℝ)) (f : C(ℝ × ℝ, ℝ))
    (u v : C(unitInterval, ℝ)) {σ : ℝ} (hσ : 0 < σ) :
    integralNehariFunctional (integralOp k₁ f (σ • u, v), σ • u) =
      σ ^ 2 * ((∫ t : unitInterval,
        (∫ θ : unitInterval, σ⁻¹ * k₁ (t, θ) * f (σ * u θ, v θ)) * u t) -
        (∫ t : unitInterval, (u t) ^ 2)) := by
  let T₁u := integralOp k₁ f (σ • u, v); let A : C(unitInterval, ℝ) := σ⁻¹ • T₁u
  have h1 : ∀ t : unitInterval, T₁u t =
    σ * ∫ θ : unitInterval, σ⁻¹ * k₁ (t, θ) * f (σ * u θ, v θ) :=
    fun t ↦ by
      rw [integralOp_apply, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
      simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul]
  have hA : ∀ t : unitInterval, A t = ∫ θ : unitInterval, σ⁻¹ * k₁ (t, θ) * f (σ * u θ, v θ) :=
    fun t ↦ by
    simp only [A, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, h1 t]
    rw [← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul]
  rw [integralNehariFunctional_apply]
  have hfun : (fun t : unitInterval ↦ (T₁u t - (σ • u) t) * (σ • u) t) =
      fun t : unitInterval ↦ σ ^ 2 * (A t * u t - (u t) ^ 2) := by
    ext t; simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, h1 t, hA t]; ring
  rw [hfun, integral_const_mul,
    integral_sub (f := fun t : unitInterval ↦ A t * u t) (g := fun t : unitInterval ↦ (u t) ^ 2)
      (continuous_integrable_unitIcc (A.continuous.mul u.continuous))
      (continuous_integrable_unitIcc (u.continuous.pow 2))]
  simp only [hA]

/-- Constant $\alpha_1 := \max_{t \in [0, 1]} \Phi(t)$. -/
noncomputable def kernelAlpha1 (Φ : C(unitInterval, ℝ)) : ℝ := sSup (Set.range Φ)

lemma kernelAlpha1_def (Φ : C(unitInterval, ℝ)) : kernelAlpha1 Φ = sSup (Set.range Φ) := rfl

private lemma bddAbove_range_unitIcc (Φ : C(unitInterval, ℝ)) : BddAbove (Set.range Φ) :=
  (isCompact_univ.image Φ.continuous).bddAbove.mono (by simp)

/-- Pointwise upper bound $\Phi(t) \le \alpha_1$ on $[0, 1]$. -/
lemma apply_le_kernelAlpha1 (Φ : C(unitInterval, ℝ)) (t : unitInterval) : Φ t ≤ kernelAlpha1 Φ :=
  le_csSup (bddAbove_range_unitIcc Φ) ⟨t, rfl⟩

/-- Nonnegativity of `kernelAlpha1 Φ` whenever $\Phi \ge 0$. -/
lemma kernelAlpha1_nonneg {Φ : C(unitInterval, ℝ)} (hΦ : ∀ t : unitInterval, 0 ≤ Φ t) : 0 ≤
    kernelAlpha1 Φ :=
  (hΦ 0).trans (apply_le_kernelAlpha1 Φ 0)

/-- Compactness attainment of $\alpha_1$: there exists $t_0 \in [0, 1]$ with
$\alpha_1 = \Phi(t_0)$. -/
theorem exists_eq_kernelAlpha1 (Φ : C(unitInterval, ℝ)) : ∃ t₀ : unitInterval, kernelAlpha1 Φ =
    Φ t₀ := by
  obtain ⟨y, hy, hmax⟩ := (isCompact_univ.image Φ.continuous).exists_isMaxOn
    (Set.univ_nonempty.image Φ) continuousOn_id
  rcases hy with ⟨t₀, -, rfl⟩
  exact ⟨t₀, le_antisymm
    (csSup_le (Set.range_nonempty Φ) fun _ ⟨t, h⟩ ↦ h ▸ hmax ⟨t, Set.mem_univ t, rfl⟩)
    (apply_le_kernelAlpha1 Φ t₀)⟩

/-- Constant $\alpha_2 := \int_a^b \int_a^b k_1(t, \theta)\, d\theta\, dt$. -/
noncomputable def kernelAlpha2 (k₁ : C(unitInterval × unitInterval, ℝ)) (a b : ℝ) : ℝ :=
  ∫ t in subintervalSet a b, ∫ θ in subintervalSet a b, k₁ (t, θ)

lemma kernelAlpha2_def (k₁ : C(unitInterval × unitInterval, ℝ)) (a b : ℝ) :
    kernelAlpha2 k₁ a b = ∫ t in subintervalSet a b, ∫ θ in subintervalSet a b, k₁ (t, θ) := rfl

/-- Nonnegativity of `kernelAlpha2 k₁ a b` whenever $k_1 \ge 0$. -/
lemma kernelAlpha2_nonneg {k₁ : C(unitInterval × unitInterval, ℝ)} (hk₁ : ∀ p, 0 ≤ k₁ p) (a b : ℝ) :
    0 ≤ kernelAlpha2 k₁ a b :=
  setIntegral_nonneg (measurableSet_subintervalSet a b) fun t _ ↦
    setIntegral_nonneg (measurableSet_subintervalSet a b) fun θ _ ↦ hk₁ (t, θ)

/-- Bridge relating `kernelAlpha2 k₁ a b` to iterated interval integrals $\int_a^b \int_a^b$ on
$\mathbb{R}$ when $0 \le a \le b \le 1$. -/
theorem kernelAlpha2_eq_intervalIntegral (k₁ : C(unitInterval × unitInterval, ℝ)) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    kernelAlpha2 k₁ a b =
      ∫ t in a..b, ∫ θ in a..b,
        k₁ (Set.projIcc (0 : ℝ) 1 zero_le_one t, Set.projIcc (0 : ℝ) 1 zero_le_one θ) := by
  let g : ℝ → ℝ → ℝ := fun t θ ↦
    k₁ (Set.projIcc (0 : ℝ) 1 zero_le_one t, Set.projIcc (0 : ℝ) 1 zero_le_one θ)
  have hcoe : ∀ t θ : unitInterval, g t θ = k₁ (t, θ) := fun t θ ↦ by
    simp only [g, Set.projIcc_of_mem zero_le_one t.2, Set.projIcc_of_mem zero_le_one θ.2]
  have hIcc_sub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := fun x hx ↦ ⟨ha.trans hx.1, hx.2.trans hb⟩
  have hinner : ∀ t : unitInterval,
      ∫ θ in subintervalSet a b, k₁ (t, θ) = ∫ θ in a..b, g t θ := fun t ↦ by
    have heq := unitInterval.measurePreserving_coe.setIntegral_preimage_emb
      unitInterval.measurableEmbedding_coe (fun θ : ℝ ↦ g t θ) (Set.Icc a b)
    have hcongr : ∫ θ in subintervalSet a b, g (t : ℝ) (θ : ℝ) =
        ∫ θ in subintervalSet a b, k₁ (t, θ) :=
      setIntegral_congr_fun (measurableSet_subintervalSet a b) fun θ _ ↦ hcoe t θ
    change ∫ θ in subintervalSet a b, g (t : ℝ) (θ : ℝ) = _ at heq
    rw [hcongr, Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.mpr hIcc_sub,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab] at heq
    exact heq
  have houter := unitInterval.measurePreserving_coe.setIntegral_preimage_emb
    unitInterval.measurableEmbedding_coe (fun t : ℝ ↦ ∫ θ in a..b, g t θ) (Set.Icc a b)
  have hcongr : ∫ t in subintervalSet a b, (∫ θ in a..b, g (t : ℝ) θ) =
      ∫ t in subintervalSet a b, ∫ θ in subintervalSet a b, k₁ (t, θ) :=
    setIntegral_congr_fun (measurableSet_subintervalSet a b) fun t _ ↦ (hinner t).symm
  change ∫ t in subintervalSet a b, (∫ θ in a..b, g (t : ℝ) θ) = _ at houter
  rw [hcongr, Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.mpr hIcc_sub,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab] at houter
  dsimp only [g] at houter
  exact houter

/-- Constant $\alpha_3 := \max_{t \in [0, 1]} \int_0^1 k_2(t, \theta)\, d\theta$. -/
noncomputable def kernelAlpha3 (k₂ : C(unitInterval × unitInterval, ℝ)) : ℝ :=
  sSup (Set.range fun t : unitInterval ↦ ∫ θ : unitInterval, k₂ (t, θ))

lemma kernelAlpha3_def (k₂ : C(unitInterval × unitInterval, ℝ)) :
    kernelAlpha3 k₂ = sSup (Set.range fun t : unitInterval ↦ ∫ θ : unitInterval, k₂ (t, θ)) := rfl

private lemma continuous_rowIntegral (k₂ : C(unitInterval × unitInterval, ℝ)) :
    Continuous fun t : unitInterval ↦ ∫ θ : unitInterval, k₂ (t, θ) := by
  have hrow : (fun t : unitInterval ↦ ∫ θ : unitInterval, k₂ (t, θ)) =
      IntegralEquation.fredholmIntegralCLM (volume : Measure unitInterval) k₂ 1 := by
    ext t; simp [IntegralEquation.fredholmIntegralCLM_apply]
  rw [hrow]
  exact (IntegralEquation.fredholmIntegralCLM (volume : Measure unitInterval) k₂ 1).continuous

/-- Pointwise upper bound $\int_0^1 k_2(t, \theta)\, d\theta \le \alpha_3$. -/
lemma integral_le_kernelAlpha3 (k₂ : C(unitInterval × unitInterval, ℝ)) (t : unitInterval) :
    ∫ θ : unitInterval, k₂ (t, θ) ≤ kernelAlpha3 k₂ :=
  le_csSup (bddAbove_range_unitIcc ⟨_, continuous_rowIntegral k₂⟩) ⟨t, rfl⟩

/-- Nonnegativity of `kernelAlpha3 k₂` whenever $k_2 \ge 0$. -/
lemma kernelAlpha3_nonneg {k₂ : C(unitInterval × unitInterval, ℝ)} (hk₂ : ∀ p, 0 ≤ k₂ p) :
    0 ≤ kernelAlpha3 k₂ :=
  (integral_nonneg fun θ ↦ hk₂ (0, θ)).trans (integral_le_kernelAlpha3 k₂ 0)

/-- Compactness attainment of $\alpha_3$: there exists $t_0 \in [0, 1]$ with
$\alpha_3 = \int_0^1 k_2(t_0, \theta)\, d\theta$. -/
theorem exists_eq_kernelAlpha3 (k₂ : C(unitInterval × unitInterval, ℝ)) :
    ∃ t₀ : unitInterval, kernelAlpha3 k₂ = ∫ θ : unitInterval, k₂ (t₀, θ) :=
  exists_eq_kernelAlpha1 ⟨_, continuous_rowIntegral k₂⟩

end ConeFunctionalConstants

/-! ### Section 3.3: Conditions (H1)--(H5) and the repaired (H5) bound -/

section ConditionsH

/-- Condition `(H1)` on $k_1$: there exist $\Phi \in C([0,1], \mathbb{R}_+)$, $[a, b] \subseteq
[0, 1]$, and $c_1 > 0$ such that $c_1 \Phi(\theta) \le k_1(t, \theta) \le \Phi(\theta)$
for $t \in [a, b]$ and $k_1(t, \theta) \le \Phi(\theta)$ on $[0, 1]^2$. -/
def HasHarnackKernelH1 (k₁ : C(unitInterval × unitInterval, ℝ)) (Φ : C(unitInterval, ℝ))
    (a b c₁ : ℝ) : Prop :=
  (∀ t : unitInterval, 0 ≤ Φ t) ∧ 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ 0 < c₁ ∧
    (∀ t θ : unitInterval, k₁ (t, θ) ≤ Φ θ) ∧
    (∀ t ∈ subintervalSet a b, ∀ θ : unitInterval, c₁ * Φ θ ≤ k₁ (t, θ))

lemma hasHarnackKernelH1_def (k₁ : C(unitInterval × unitInterval, ℝ)) (Φ : C(unitInterval,
    ℝ)) (a b c₁ : ℝ) :
    HasHarnackKernelH1 k₁ Φ a b c₁ = ((∀ t : unitInterval, 0 ≤ Φ t) ∧ 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧
      0 < c₁ ∧ (∀ t θ : unitInterval, k₁ (t, θ) ≤ Φ θ) ∧
      (∀ t ∈ subintervalSet a b, ∀ θ : unitInterval, c₁ * Φ θ ≤ k₁ (t, θ))) := rfl

@[simp, grind =]
lemma hasHarnackKernelH1_iff {k₁ : C(unitInterval × unitInterval, ℝ)} {Φ : C(unitInterval,
    ℝ)} {a b c₁ : ℝ} :
    HasHarnackKernelH1 k₁ Φ a b c₁ ↔ (∀ t : unitInterval, 0 ≤ Φ t) ∧ 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧
      0 < c₁ ∧ (∀ t θ : unitInterval, k₁ (t, θ) ≤ Φ θ) ∧
      (∀ t ∈ subintervalSet a b, ∀ θ : unitInterval, c₁ * Φ θ ≤ k₁ (t, θ)) := Iff.rfl

namespace HasHarnackKernelH1

variable {k₁ : C(unitInterval × unitInterval, ℝ)} {Φ : C(unitInterval, ℝ)} {a b c₁ : ℝ}

lemma nonneg_Phi (h : HasHarnackKernelH1 k₁ Φ a b c₁) : ∀ t : unitInterval, 0 ≤ Φ t := h.1
lemma zero_le_a (h : HasHarnackKernelH1 k₁ Φ a b c₁) : 0 ≤ a := h.2.1
lemma a_le_b (h : HasHarnackKernelH1 k₁ Φ a b c₁) : a ≤ b := h.2.2.1
lemma b_le_one (h : HasHarnackKernelH1 k₁ Φ a b c₁) : b ≤ 1 := h.2.2.2.1
lemma c₁_pos (h : HasHarnackKernelH1 k₁ Φ a b c₁) : 0 < c₁ := h.2.2.2.2.1
lemma le_Phi (h : HasHarnackKernelH1 k₁ Φ a b c₁) : ∀ t θ : unitInterval, k₁ (t, θ) ≤ Φ θ :=
  h.2.2.2.2.2.1
lemma c₁_mul_le (h : HasHarnackKernelH1 k₁ Φ a b c₁) :
    ∀ t ∈ subintervalSet a b, ∀ θ : unitInterval, c₁ * Φ θ ≤ k₁ (t, θ) := h.2.2.2.2.2.2

/-- Under `(H1)` and $\alpha_1 > 0$, necessarily $c_1 \le 1$. -/
lemma c₁_le_one (hH1 : HasHarnackKernelH1 k₁ Φ a b c₁) (hα₁ : 0 < kernelAlpha1 Φ) : c₁ ≤ 1 := by
  obtain ⟨θ₀, hθ₀⟩ := exists_eq_kernelAlpha1 Φ
  obtain ⟨t, ht⟩ := nonempty_subintervalSet hH1.zero_le_a hH1.a_le_b hH1.b_le_one
  exact le_of_mul_le_mul_right
    (by simpa only [one_mul] using (hH1.c₁_mul_le t ht θ₀).trans (hH1.le_Phi t θ₀)) (by linarith)

/-- Under `(H1)` and $\alpha_2 > 0$, necessarily $a < b$ and $\alpha_1 > 0$. -/
lemma lt_and_alpha1_pos (hH1 : HasHarnackKernelH1 k₁ Φ a b c₁) (hα₂ : 0 < kernelAlpha2 k₁ a b) :
    a < b ∧ 0 < kernelAlpha1 Φ := by
  have hab : a < b := lt_of_le_of_ne hH1.a_le_b fun heq ↦ by
    subst heq
    have hvol0 : (volume : Measure unitInterval) (subintervalSet a a) = 0 := by
      rw [subintervalSet_eq_Icc hH1.zero_le_a le_rfl hH1.b_le_one, unitInterval.volume_Icc,
        sub_self, ENNReal.ofReal_zero]
    rw [kernelAlpha2_def, Measure.restrict_eq_zero.mpr hvol0, integral_zero_measure] at hα₂
    exact hα₂.false
  have hα₁ : 0 < kernelAlpha1 Φ := by
    by_contra hnot
    have hΦ0 : ∀ θ : unitInterval, Φ θ = 0 := fun θ ↦
      le_antisymm ((apply_le_kernelAlpha1 Φ θ).trans (not_lt.mp hnot)) (hH1.nonneg_Phi θ)
    have hα2_le : kernelAlpha2 k₁ a b ≤ 0 :=
      setIntegral_nonpos (measurableSet_subintervalSet a b) fun t _ ↦
        setIntegral_nonpos (measurableSet_subintervalSet a b) fun θ _ ↦
          (hH1.le_Phi t θ).trans_eq (hΦ0 θ)
    linarith
  exact ⟨hab, hα₁⟩

end HasHarnackKernelH1

/-- Condition `(H2)` with explicit constant $c_2 \in (0, 1/\alpha_1)$:
$\lim_{x \searrow 0} f(x, y)/x \le c_2$ for all $|y| \le R$. -/
def HasZeroRatioBoundH2 (f : C(ℝ × ℝ, ℝ)) (R α₁ c₂ : ℝ) : Prop :=
  0 < α₁ ∧ 0 < c₂ ∧ c₂ < 1 / α₁ ∧
    ∀ y ∈ Set.Icc (-R) R, ∃ L : ℝ, L ≤ c₂ ∧ Tendsto (fun x : ℝ ↦ f (x, y) / x) (𝓝[>] 0) (𝓝 L)

lemma hasZeroRatioBoundH2_def (f : C(ℝ × ℝ, ℝ)) (R α₁ c₂ : ℝ) :
    HasZeroRatioBoundH2 f R α₁ c₂ = (0 < α₁ ∧ 0 < c₂ ∧ c₂ < 1 / α₁ ∧ ∀ y ∈ Set.Icc (-R) R,
      ∃ L : ℝ, L ≤ c₂ ∧ Tendsto (fun x : ℝ ↦ f (x, y) / x) (𝓝[>] 0) (𝓝 L)) := rfl

@[simp, grind =]
lemma hasZeroRatioBoundH2_iff {f : C(ℝ × ℝ, ℝ)} {R α₁ c₂ : ℝ} :
    HasZeroRatioBoundH2 f R α₁ c₂ ↔ 0 < α₁ ∧ 0 < c₂ ∧ c₂ < 1 / α₁ ∧ ∀ y ∈ Set.Icc (-R) R,
      ∃ L : ℝ, L ≤ c₂ ∧ Tendsto (fun x : ℝ ↦ f (x, y) / x) (𝓝[>] 0) (𝓝 L) := Iff.rfl

/-- Existential form of `(H2)`: there exists $c_2 \in (0, 1/\alpha_1)$ satisfying
`HasZeroRatioBoundH2`. -/
def ExistsZeroRatioBoundH2 (f : C(ℝ × ℝ, ℝ)) (R α₁ : ℝ) : Prop :=
  ∃ c₂ : ℝ, HasZeroRatioBoundH2 f R α₁ c₂

lemma existsZeroRatioBoundH2_def (f : C(ℝ × ℝ, ℝ)) (R α₁ : ℝ) :
    ExistsZeroRatioBoundH2 f R α₁ = ∃ c₂ : ℝ, HasZeroRatioBoundH2 f R α₁ c₂ := rfl

@[simp, grind =]
lemma existsZeroRatioBoundH2_iff {f : C(ℝ × ℝ, ℝ)} {R α₁ : ℝ} :
    ExistsZeroRatioBoundH2 f R α₁ ↔ ∃ c₂ : ℝ, HasZeroRatioBoundH2 f R α₁ c₂ := Iff.rfl

/-- Condition `(H3)`: there exists $c_3 \in (0, \infty]$ with $c_3 > 1 / (c_1^2 \alpha_2)$ such
that $\lim_{x \to \infty} f(x, y)/x \ge c_3$ for all $|y| \le R$. -/
def HasInfinityRatioBoundH3 (f : C(ℝ × ℝ, ℝ)) (R c₁ α₂ : ℝ) : Prop :=
  0 < c₁ ∧ 0 < α₂ ∧ ∃ c₃ : EReal, ((1 / (c₁ ^ 2 * α₂) : ℝ) : EReal) < c₃ ∧
    ∀ y ∈ Set.Icc (-R) R, ∃ L : EReal, c₃ ≤ L ∧
      Tendsto (fun x : ℝ ↦ ((f (x, y) / x : ℝ) : EReal)) atTop (𝓝 L)

lemma hasInfinityRatioBoundH3_def (f : C(ℝ × ℝ, ℝ)) (R c₁ α₂ : ℝ) :
    HasInfinityRatioBoundH3 f R c₁ α₂ = (0 < c₁ ∧ 0 < α₂ ∧
      ∃ c₃ : EReal, ((1 / (c₁ ^ 2 * α₂) : ℝ) : EReal) < c₃ ∧ ∀ y ∈ Set.Icc (-R) R,
        ∃ L : EReal, c₃ ≤ L ∧ Tendsto (fun x : ℝ ↦ ((f (x, y) / x : ℝ) : EReal)) atTop (𝓝 L)) :=
  rfl

@[simp, grind =]
lemma hasInfinityRatioBoundH3_iff {f : C(ℝ × ℝ, ℝ)} {R c₁ α₂ : ℝ} :
    HasInfinityRatioBoundH3 f R c₁ α₂ ↔ 0 < c₁ ∧ 0 < α₂ ∧
      ∃ c₃ : EReal, ((1 / (c₁ ^ 2 * α₂) : ℝ) : EReal) < c₃ ∧ ∀ y ∈ Set.Icc (-R) R,
        ∃ L : EReal, c₃ ≤ L ∧ Tendsto (fun x : ℝ ↦ ((f (x, y) / x : ℝ) : EReal)) atTop (𝓝 L) :=
  Iff.rfl

/-- Pure-real equivalence for `HasInfinityRatioBoundH3`, separating $+\infty$ limits from finite
real limits exceeding $1 / (c_1^2 \alpha_2)$. -/
theorem hasInfinityRatioBoundH3_iff_real {f : C(ℝ × ℝ, ℝ)} {R c₁ α₂ : ℝ} :
    HasInfinityRatioBoundH3 f R c₁ α₂ ↔
      0 < c₁ ∧ 0 < α₂ ∧ ∃ c₃ : ℝ, 1 / (c₁ ^ 2 * α₂) < c₃ ∧
        ∀ y ∈ Set.Icc (-R) R,
          Tendsto (fun x : ℝ ↦ f (x, y) / x) atTop atTop ∨
          ∃ L : ℝ, c₃ ≤ L ∧ Tendsto (fun x : ℝ ↦ f (x, y) / x) atTop (𝓝 L) := by
  constructor
  · rintro ⟨hc₁, hα₂, c₃, hc₃, hlim⟩; refine ⟨hc₁, hα₂, ?_⟩
    cases c₃ using EReal.rec with
    | bot => exact absurd hc₃ (not_lt_of_ge bot_le)
    | top =>
      refine ⟨1 / (c₁ ^ 2 * α₂) + 1, lt_add_one _, fun y hy ↦ Or.inl ?_⟩
      obtain ⟨L, htop, hL⟩ := hlim y hy
      rw [top_le_iff.mp htop] at hL; exact EReal.tendsto_coe_nhds_top_iff.mp hL
    | coe r =>
      refine ⟨r, EReal.coe_lt_coe_iff.mp hc₃, fun y hy ↦ ?_⟩
      obtain ⟨L, hrL, hL⟩ := hlim y hy
      cases L using EReal.rec with
      | bot => exact absurd hrL (not_le_of_gt (EReal.bot_lt_coe r))
      | top => exact Or.inl (EReal.tendsto_coe_nhds_top_iff.mp hL)
      | coe l => exact Or.inr ⟨l, EReal.coe_le_coe_iff.mp hrL, EReal.tendsto_coe.mp hL⟩
  · rintro ⟨hc₁, hα₂, c₃, hc₃, hlim⟩
    refine ⟨hc₁, hα₂, (c₃ : EReal), EReal.coe_lt_coe_iff.mpr hc₃, fun y hy ↦ ?_⟩
    rcases hlim y hy with htop | ⟨L, hcL, hL⟩
    · exact ⟨⊤, le_top, EReal.tendsto_coe_nhds_top_iff.mpr htop⟩
    · exact ⟨(L : EReal), EReal.coe_le_coe_iff.mpr hcL, EReal.tendsto_coe.mpr hL⟩

/-- Condition `(H4)`: for each $|y| \le R$, $x \mapsto f(x, y) / x$ is strictly increasing on
$(0, \infty)$. -/
def HasStrictMonoRatioH4 (f : C(ℝ × ℝ, ℝ)) (R : ℝ) : Prop :=
  ∀ y ∈ Set.Icc (-R) R, StrictMonoOn (fun x : ℝ ↦ f (x, y) / x) (Set.Ioi 0)

lemma hasStrictMonoRatioH4_def (f : C(ℝ × ℝ, ℝ)) (R : ℝ) : HasStrictMonoRatioH4 f R =
    (∀ y ∈ Set.Icc (-R) R, StrictMonoOn (fun x : ℝ ↦ f (x, y) / x) (Set.Ioi 0)) := rfl

@[simp, grind =]
lemma hasStrictMonoRatioH4_iff {f : C(ℝ × ℝ, ℝ)} {R : ℝ} : HasStrictMonoRatioH4 f R ↔
    ∀ y ∈ Set.Icc (-R) R, StrictMonoOn (fun x : ℝ ↦ f (x, y) / x) (Set.Ioi 0) := Iff.rfl

/-- Literal source condition `(H5)` from the paper: there exists $\alpha < 1/\alpha_3$ such that
$g(x, y) \le \alpha$ for all $x \ge 0$ and $|y| \le R$. (Omitted lower bound and radius factor
$R$; see `HasRepairedBoundH5`.) -/
def HasLiteralUpperBoundH5 (g : C(ℝ × ℝ, ℝ)) (R α₃ : ℝ) : Prop :=
  ∃ α : ℝ, α < 1 / α₃ ∧ ∀ x ≥ 0, ∀ y ∈ Set.Icc (-R) R, g (x, y) ≤ α

lemma hasLiteralUpperBoundH5_def (g : C(ℝ × ℝ, ℝ)) (R α₃ : ℝ) : HasLiteralUpperBoundH5 g R α₃ =
    (∃ α : ℝ, α < 1 / α₃ ∧ ∀ x ≥ 0, ∀ y ∈ Set.Icc (-R) R, g (x, y) ≤ α) := rfl

@[simp, grind =]
lemma hasLiteralUpperBoundH5_iff {g : C(ℝ × ℝ, ℝ)} {R α₃ : ℝ} : HasLiteralUpperBoundH5 g R α₃ ↔
    ∃ α : ℝ, α < 1 / α₃ ∧ ∀ x ≥ 0, ∀ y ∈ Set.Icc (-R) R, g (x, y) ≤ α := Iff.rfl

/-- Repaired condition `(H5)`: there exists $\alpha \in \mathbb{R}$ with $\alpha \alpha_3 \le R$
such that $|g(x, y)| \le \alpha$ for all $x \ge 0$ and $|y| \le R$. -/
def HasRepairedBoundH5 (g : C(ℝ × ℝ, ℝ)) (R α₃ : ℝ) : Prop :=
  ∃ α : ℝ, α * α₃ ≤ R ∧ ∀ x ≥ 0, ∀ y ∈ Set.Icc (-R) R, |g (x, y)| ≤ α

lemma hasRepairedBoundH5_def (g : C(ℝ × ℝ, ℝ)) (R α₃ : ℝ) : HasRepairedBoundH5 g R α₃ =
    (∃ α : ℝ, α * α₃ ≤ R ∧ ∀ x ≥ 0, ∀ y ∈ Set.Icc (-R) R, |g (x, y)| ≤ α) := rfl

@[simp, grind =]
lemma hasRepairedBoundH5_iff {g : C(ℝ × ℝ, ℝ)} {R α₃ : ℝ} : HasRepairedBoundH5 g R α₃ ↔
    ∃ α : ℝ, α * α₃ ≤ R ∧ ∀ x ≥ 0, ∀ y ∈ Set.Icc (-R) R, |g (x, y)| ≤ α := Iff.rfl

/-- Sufficient condition for `HasRepairedBoundH5` when $\alpha_3 > 0$ and $\alpha < R / \alpha_3$.
-/
lemma hasRepairedBoundH5_of_lt_div {g : C(ℝ × ℝ, ℝ)} {R α₃ α : ℝ} (hα₃ : 0 < α₃)
    (hα : α < R / α₃) (hg : ∀ x ≥ 0, ∀ y ∈ Set.Icc (-R) R, |g (x, y)| ≤ α) :
    HasRepairedBoundH5 g R α₃ := ⟨α, (le_div_iff₀ hα₃).mp hα.le, hg⟩

end ConditionsH

/-! ### Section 3.4: Verification of invariance, (h1), (h2), and main theorem -/

section MainVerification

/-- Under the repaired `(H5)` condition and $k_2 \ge 0$, the second operator $T_2$ maps
$K_1 \times B_R$ into $B_R$. -/
theorem mapsTo_integralOp_second_closedBall {k₂ : C(unitInterval × unitInterval, ℝ)}
    (hk₂ : ∀ p, 0 ≤ k₂ p) {g : C(ℝ × ℝ, ℝ)} {a b c₁ R : ℝ} (hR : 0 ≤ R)
    (hH5 : HasRepairedBoundH5 g R (kernelAlpha3 k₂)) :
    MapsTo (integralOp k₂ g)
      (harnackCone a b c₁ ×ˢ Metric.closedBall (0 : C(unitInterval, ℝ)) R)
      (Metric.closedBall (0 : C(unitInterval, ℝ)) R) := by
  rintro ⟨u, v⟩ ⟨hu, hv⟩
  obtain ⟨α, hα_le, hg⟩ := hH5
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (ContinuousMap.norm_le _ hR).2 fun t ↦ ?_
  rw [integralOp_apply, Real.norm_eq_abs]
  have hint_g := integrable_kernel_mul k₂ ⟨fun θ ↦ g (u θ, v θ),
    g.continuous.comp (u.continuous.prodMk v.continuous)⟩ t
  have hint_k := integrable_kernel_row k₂ t
  have hpt : ∀ θ : unitInterval, ‖k₂ (t, θ) * g (u θ, v θ)‖ ≤ α * k₂ (t, θ) := fun θ ↦ by
    have hgθ := hg (u θ) (hu.1 θ) (v θ) (mem_Icc_of_mem_closedBall hv θ)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hk₂ (t, θ)), mul_comm]
    exact mul_le_mul_of_nonneg_right hgθ (hk₂ (t, θ))
  calc |∫ θ : unitInterval, k₂ (t, θ) * g (u θ, v θ)|
      = ‖∫ θ : unitInterval, k₂ (t, θ) * g (u θ, v θ)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ θ : unitInterval, ‖k₂ (t, θ) * g (u θ, v θ)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ θ : unitInterval, α * k₂ (t, θ) := integral_mono hint_g.norm (hint_k.const_mul α) hpt
    _ = α * ∫ θ : unitInterval, k₂ (t, θ) := integral_const_mul _ _
    _ ≤ α * kernelAlpha3 k₂ := by
        have hα0 : 0 ≤ α := (abs_nonneg (g (u 0, v 0))).trans <|
          hg (u 0) (hu.1 0) (v 0) (mem_Icc_of_mem_closedBall hv 0)
        exact mul_le_mul_of_nonneg_left (integral_le_kernelAlpha3 k₂ t) hα0
    _ ≤ R := hα_le

/-- Under `(H1)` and $f(x, y) \ge 0$ for $x \ge 0$, the first operator $T_1$ maps
$K_1 \times B_R$ into $K_1$. -/
theorem mapsTo_integralOp_first_harnackCone {k₁ : C(unitInterval × unitInterval, ℝ)}
    (hk₁ : ∀ p, 0 ≤ k₁ p) {Φ : C(unitInterval, ℝ)} {f : C(ℝ × ℝ, ℝ)}
    (hf_nonneg : ∀ x ≥ 0, ∀ y : ℝ, 0 ≤ f (x, y)) {a b c₁ R : ℝ}
    (hH1 : HasHarnackKernelH1 k₁ Φ a b c₁) :
    MapsTo (integralOp k₁ f)
      (harnackCone a b c₁ ×ˢ Metric.closedBall (0 : C(unitInterval, ℝ)) R)
      (harnackCone a b c₁) := by
  rintro ⟨u, v⟩ ⟨hu, _⟩
  have hnonneg : ∀ t : unitInterval, 0 ≤ integralOp k₁ f (u, v) t := fun t ↦ by
    rw [integralOp_apply]
    exact integral_nonneg fun θ ↦ mul_nonneg (hk₁ (t, θ)) (hf_nonneg (u θ) (hu.1 θ) (v θ))
  refine ⟨hnonneg, fun t ht ↦ ?_⟩
  have hdiv : ‖integralOp k₁ f (u, v)‖ ≤ integralOp k₁ f (u, v) t / c₁ := by
    refine (ContinuousMap.norm_le _ (div_nonneg (hnonneg t) hH1.c₁_pos.le)).2 fun t' ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg t'), le_div_iff₀ hH1.c₁_pos, mul_comm,
      integralOp_apply, integralOp_apply, ← integral_const_mul]
    have hint : ∀ s : unitInterval, Integrable (fun θ : unitInterval ↦ k₁ (s, θ) * f (u θ, v θ)) :=
      fun s ↦ integrable_kernel_mul k₁ ⟨fun θ ↦ f (u θ, v θ),
        f.continuous.comp (u.continuous.prodMk v.continuous)⟩ s
    refine integral_mono ((hint t').const_mul c₁) (hint t) fun θ ↦ ?_
    have hfθ := hf_nonneg (u θ) (hu.1 θ) (v θ)
    calc c₁ * (k₁ (t', θ) * f (u θ, v θ)) = (c₁ * k₁ (t', θ)) * f (u θ, v θ) := by ring
      _ ≤ (c₁ * Φ θ) * f (u θ, v θ) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hH1.le_Phi t' θ) hH1.c₁_pos.le) hfθ
      _ ≤ k₁ (t, θ) * f (u θ, v θ) := mul_le_mul_of_nonneg_right (hH1.c₁_mul_le t ht θ) hfθ
  simpa only [mul_comm] using (le_div_iff₀ hH1.c₁_pos).1 hdiv

private lemma apply_zero_eq_zero_of_H2 {f : C(ℝ × ℝ, ℝ)} {R α₁ : ℝ}
    (hH2 : ExistsZeroRatioBoundH2 f R α₁) {y : ℝ} (hy : y ∈ Set.Icc (-R) R) : f (0, y) = 0 := by
  obtain ⟨_, _, _, _, hlim⟩ := hH2; obtain ⟨L, -, hL⟩ := hlim y hy
  have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) := continuousWithinAt_id.tendsto
  have hmul : Tendsto (fun x : ℝ ↦ (f (x, y) / x) * x) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hL.mul hid
  have hlim0 := hmul.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦
    div_mul_cancel₀ _ hx.ne')
  have hcont0 : Tendsto (fun x : ℝ ↦ f (x, y)) (𝓝[>] 0) (𝓝 (f (0, y))) :=
    (f.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  exact tendsto_nhds_unique hcont0 hlim0

private lemma exists_uniform_small_bound_of_H2_H4 {f : C(ℝ × ℝ, ℝ)} {R α₁ : ℝ} (hR : 0 < R)
    (hH2 : ExistsZeroRatioBoundH2 f R α₁) (hH4 : HasStrictMonoRatioH4 f R) :
    ∃ c₂' δ₀ : ℝ, 0 < c₂' ∧ c₂' < 1 / α₁ ∧ 0 < δ₀ ∧
      ∀ x ∈ Set.Ico 0 δ₀, ∀ y ∈ Set.Icc (-R) R, f (x, y) ≤ c₂' * x := by
  have ⟨c₂, _, hc₂_pos, hc₂_lt, hlim⟩ := hH2
  let c₂' : ℝ := (c₂ + 1 / α₁) / 2
  have hc₂_lt' : c₂ < c₂' := by dsimp only [c₂']; linarith
  have hc₂'_lt : c₂' < 1 / α₁ := by dsimp only [c₂']; linarith
  have hcover : ∀ y ∈ Set.Icc (-R) R, ∃ x_y : ℝ, 0 < x_y ∧
      ∃ U : Set ℝ, IsOpen U ∧ y ∈ U ∧ ∀ y' ∈ U, f (x_y, y') / x_y < c₂' := fun y hy ↦ by
    obtain ⟨L, hLc₂, hL⟩ := hlim y hy
    have hev := hL.eventually (gt_mem_nhds (hLc₂.trans_lt hc₂_lt'))
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    let x_y : ℝ := ε / 2; have hx_pos : 0 < x_y := half_pos hε
    exact ⟨x_y, hx_pos, (fun y' : ℝ ↦ f (x_y, y') / x_y) ⁻¹' Set.Iio c₂',
      isOpen_Iio.preimage
        ((f.continuous.comp (continuous_const.prodMk continuous_id)).div_const x_y),
      hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]; exact half_lt_self hε) hx_pos,
      fun _ hy' ↦ hy'⟩
  let x_sub : Set.Icc (-R) R → ℝ := fun y ↦ Classical.choose (hcover y.1 y.2)
  let U_sub : Set.Icc (-R) R → Set ℝ := fun y ↦
    Classical.choose (Classical.choose_spec (hcover y.1 y.2)).2
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover U_sub
    (fun y ↦ (Classical.choose_spec (Classical.choose_spec (hcover y.1 y.2)).2).1)
    (fun y hy ↦ Set.mem_iUnion.2 ⟨⟨y, hy⟩,
      (Classical.choose_spec (Classical.choose_spec (hcover y hy)).2).2.1⟩)
  have hs_ne : s.Nonempty :=
    let ⟨y, hy_s, _⟩ := Set.mem_iUnion₂.1 (hs (⟨by linarith, hR.le⟩ : (0 : ℝ) ∈ Set.Icc (-R) R))
    ⟨y, hy_s⟩
  let δ₀ : ℝ := s.inf' hs_ne x_sub
  refine ⟨c₂', δ₀, hc₂_pos.trans hc₂_lt', hc₂'_lt, (Finset.lt_inf'_iff hs_ne).2 fun y _ ↦
    (Classical.choose_spec (hcover y.1 y.2)).1, fun x hx y hy ↦ ?_⟩
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · rw [apply_zero_eq_zero_of_H2 hH2 hy, mul_zero]
  · obtain ⟨y₀, hy₀_s, hy_mem⟩ := Set.mem_iUnion₂.1 (hs hy)
    have hx_le := hx.2.le.trans (Finset.inf'_le x_sub hy₀_s)
    exact (div_le_iff₀ hx_pos).1 (((hH4 y hy).monotoneOn hx_pos (hx_pos.trans_le hx_le) hx_le).trans
      ((Classical.choose_spec (Classical.choose_spec (hcover y₀.1 y₀.2)).2).2.2 y hy_mem).le)

private lemma exists_uniform_large_bound_of_H3_H4 {f : C(ℝ × ℝ, ℝ)} {R c₁ α₂ : ℝ} (hR : 0 < R)
    (hH3 : HasInfinityRatioBoundH3 f R c₁ α₂) (hH4 : HasStrictMonoRatioH4 f R) :
    ∃ c₄ M₀ : ℝ, 1 / (c₁ ^ 2 * α₂) < c₄ ∧ 0 < M₀ ∧
      ∀ x ≥ M₀, ∀ y ∈ Set.Icc (-R) R, c₄ * x ≤ f (x, y) := by
  obtain ⟨hc₁, hα₂, c₃, hc₃_gt, hlim⟩ := (hasInfinityRatioBoundH3_iff_real).1 hH3
  let c₄ : ℝ := (1 / (c₁ ^ 2 * α₂) + c₃) / 2
  have hc₄_gt : 1 / (c₁ ^ 2 * α₂) < c₄ := by dsimp only [c₄]; linarith
  have hc₄_lt : c₄ < c₃ := by dsimp only [c₄]; linarith
  have hcover : ∀ y ∈ Set.Icc (-R) R, ∃ X_y : ℝ, 0 < X_y ∧
      ∃ V : Set ℝ, IsOpen V ∧ y ∈ V ∧ ∀ y' ∈ V, c₄ < f (X_y, y') / X_y := fun y hy ↦ by
    have hev : ∀ᶠ x in atTop, c₄ < f (x, y) / x := by
      rcases hlim y hy with htop | ⟨L, hcL, hL⟩
      · exact htop.eventually (eventually_gt_atTop c₄)
      · exact hL.eventually (lt_mem_nhds (hc₄_lt.trans_le hcL))
    obtain ⟨B, hB⟩ := eventually_atTop.1 hev
    let X_y : ℝ := max B 1
    exact ⟨X_y, lt_of_lt_of_le zero_lt_one (le_max_right B 1),
      (fun y' : ℝ ↦ f (X_y, y') / X_y) ⁻¹' Set.Ioi c₄,
      isOpen_Ioi.preimage
        ((f.continuous.comp (continuous_const.prodMk continuous_id)).div_const X_y),
      hB X_y (le_max_left B 1), fun _ hy' ↦ hy'⟩
  let X_sub : Set.Icc (-R) R → ℝ := fun y ↦ Classical.choose (hcover y.1 y.2)
  let V_sub : Set.Icc (-R) R → Set ℝ := fun y ↦
    Classical.choose (Classical.choose_spec (hcover y.1 y.2)).2
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover V_sub
    (fun y ↦ (Classical.choose_spec (Classical.choose_spec (hcover y.1 y.2)).2).1)
    (fun y hy ↦ Set.mem_iUnion.2 ⟨⟨y, hy⟩,
      (Classical.choose_spec (Classical.choose_spec (hcover y hy)).2).2.1⟩)
  have hs_ne : s.Nonempty :=
    let ⟨y, hy_s, _⟩ := Set.mem_iUnion₂.1 (hs (⟨by linarith, hR.le⟩ : (0 : ℝ) ∈ Set.Icc (-R) R))
    ⟨y, hy_s⟩
  let M₀ : ℝ := s.sup' hs_ne X_sub
  obtain ⟨y_wit, hy_wit_s⟩ := hs_ne
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le
    (Classical.choose_spec (hcover y_wit.1 y_wit.2)).1 (Finset.le_sup' X_sub hy_wit_s)
  refine ⟨c₄, M₀, hc₄_gt, hM₀_pos, fun x hx y hy ↦ ?_⟩
  obtain ⟨y₀, hy₀_s, hy_mem⟩ := Set.mem_iUnion₂.1 (hs hy)
  have hX_le := Finset.le_sup' X_sub hy₀_s
  have hX_pos := (Classical.choose_spec (hcover y₀.1 y₀.2)).1
  exact (le_div_iff₀ (hM₀_pos.trans_le hx)).1
    (((Classical.choose_spec (Classical.choose_spec (hcover y₀.1 y₀.2)).2).2.2 y hy_mem).le.trans
      ((hH4 y hy).monotoneOn hX_pos (hX_pos.trans_le (hX_le.trans hx)) (hX_le.trans hx)))

private noncomputable def scaledKernelRatio (f : C(ℝ × ℝ, ℝ)) (u v : C(unitInterval, ℝ))
    (σ : ℝ) : C(unitInterval, ℝ) :=
  ⟨fun θ ↦ σ⁻¹ * f (σ * u θ, v θ),
    continuous_const.mul
      (f.continuous.comp ((continuous_const.mul u.continuous).prodMk v.continuous))⟩

private noncomputable def normalizedNehariRatio (k₁ : C(unitInterval × unitInterval, ℝ))
    (f : C(ℝ × ℝ, ℝ)) (u v : C(unitInterval, ℝ)) (σ : ℝ) : ℝ :=
  (∫ t : unitInterval, (∫ θ : unitInterval, k₁ (t, θ) * scaledKernelRatio f u v σ θ) * u t) -
    (∫ t : unitInterval, (u t) ^ 2)

private lemma normalizedNehariRatio_eq_zero_iff (k₁ : C(unitInterval × unitInterval, ℝ))
    (f : C(ℝ × ℝ, ℝ)) (u v : C(unitInterval, ℝ)) {σ : ℝ} (hσ : 0 < σ) :
    integralNehariFunctional (integralOp k₁ f (σ • u, v), σ • u) = 0 ↔
      normalizedNehariRatio k₁ f u v σ = 0 := by
  rw [integralNehariFunctional_scale_eq k₁ f u v hσ]
  have hcongr : (∫ t : unitInterval, (∫ θ : unitInterval, σ⁻¹ * k₁ (t, θ) * f (σ * u θ,
    v θ)) * u t) =
      ∫ t : unitInterval, (∫ θ : unitInterval, k₁ (t, θ) * scaledKernelRatio f u v σ θ) * u t :=
    integral_congr_ae (Filter.Eventually.of_forall fun t ↦ congrArg (· * u t)
      (integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ by
        dsimp only [scaledKernelRatio, ContinuousMap.coe_mk]; ring)))
  rw [hcongr]
  change σ ^ 2 * normalizedNehariRatio k₁ f u v σ = 0 ↔ normalizedNehariRatio k₁ f u v σ = 0
  rw [mul_eq_zero, or_iff_right (pow_ne_zero 2 hσ.ne')]

private lemma continuousOn_normalizedNehariRatio (k₁ : C(unitInterval × unitInterval, ℝ))
    (f : C(ℝ × ℝ, ℝ)) (u v : C(unitInterval, ℝ)) :
    ContinuousOn (normalizedNehariRatio k₁ f u v) (Set.Ioi 0) := by
  have heq : ∀ σ ∈ Set.Ioi (0 : ℝ), normalizedNehariRatio k₁ f u v σ =
      σ⁻¹ * IntegralEquation.integralFunctionalCLM (volume : Measure unitInterval)
        (integralOp k₁ f (σ • u, v) * u) - ∫ t : unitInterval, (u t) ^ 2 := fun σ _ ↦ by
    rw [normalizedNehariRatio, IntegralEquation.integralFunctionalCLM_apply, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only [ContinuousMap.mul_apply, integralOp_apply, scaledKernelRatio, ContinuousMap.coe_mk]
    rw [← mul_assoc, ← integral_const_mul]
    exact congrArg (· * u t) (integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ by
      simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]; ring))
  refine ContinuousOn.congr ?_ heq
  have hcomp : Continuous (fun σ : ℝ ↦
      IntegralEquation.integralFunctionalCLM (volume : Measure unitInterval)
        (integralOp k₁ f (σ • u, v) * u)) :=
    (IntegralEquation.integralFunctionalCLM (volume : Measure unitInterval)).continuous.comp
      (((continuous_integralOp k₁ f).comp ((continuous_id.smul continuous_const).prodMk
        continuous_const)).mul continuous_const)
  exact ((continuousOn_inv₀.mono fun σ (hσ : σ ∈ Set.Ioi (0 : ℝ)) ↦
      Set.mem_compl_singleton_iff.2 hσ.ne').mul hcomp.continuousOn).sub continuousOn_const

private lemma normalizedNehariRatio_neg_of_lt {k₁ : C(unitInterval × unitInterval, ℝ)}
    (hk₁ : ∀ p, 0 ≤ k₁ p) {Φ : C(unitInterval, ℝ)} {f : C(ℝ × ℝ, ℝ)} {a b c₁ R : ℝ} (hR : 0 < R)
    (hH1 : HasHarnackKernelH1 k₁ Φ a b c₁) (hH2 : ExistsZeroRatioBoundH2 f R (kernelAlpha1 Φ))
    (hH4 : HasStrictMonoRatioH4 f R) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ u ∈ coneUnitSphere (harnackCone a b c₁),
      ∀ v ∈ Metric.closedBall (0 : C(unitInterval, ℝ)) R, ∀ σ : ℝ, 0 < σ → σ < δ₀ →
      normalizedNehariRatio k₁ f u v σ < 0 := by
  obtain ⟨c₂', δ₀, hc₂'_pos, hc₂'_lt, hδ₀_pos, hsmall⟩ :=
    exists_uniform_small_bound_of_H2_H4 hR hH2 hH4
  obtain ⟨_, hα₁, _, _, _⟩ := hH2
  refine ⟨δ₀, hδ₀_pos, fun u hu v hv σ hσ hσδ ↦ ?_⟩
  have hu_cone := hu.1; have hu_norm := hu.2
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_norm; exact zero_ne_one hu_norm
  have hinner : ∀ t : unitInterval,
      ∫ θ : unitInterval, k₁ (t, θ) * scaledKernelRatio f u v σ θ ≤
        c₂' * kernelAlpha1 Φ * ∫ θ : unitInterval, u θ := fun t ↦ by
    calc ∫ θ : unitInterval, k₁ (t, θ) * scaledKernelRatio f u v σ θ
        ≤ ∫ θ : unitInterval, c₂' * kernelAlpha1 Φ * u θ := by
          refine integral_mono (integrable_kernel_mul k₁ (scaledKernelRatio f u v σ) t)
            ((continuous_integrable_unitIcc u.continuous).const_mul _) fun θ ↦ ?_
          have huθ_le : u θ ≤ 1 := by
            have := (ContinuousMap.norm_coe_le_norm u θ).trans_eq hu_norm
            rw [Real.norm_eq_abs] at this; exact (abs_le.1 this).2
          have hf_bd := hsmall (σ * u θ)
            ⟨mul_nonneg hσ.le (hu_cone.1 θ), (mul_le_of_le_one_right hσ.le huθ_le).trans_lt hσδ⟩
            (v θ) (mem_Icc_of_mem_closedBall hv θ)
          have h1 : k₁ (t, θ) * (σ⁻¹ * f (σ * u θ, v θ)) ≤
              k₁ (t, θ) * (σ⁻¹ * (c₂' * (σ * u θ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf_bd (inv_nonneg.2 hσ.le))
              (hk₁ (t, θ))
          have h2 : k₁ (t, θ) * (σ⁻¹ * (c₂' * (σ * u θ))) = c₂' * k₁ (t, θ) * u θ := by
            field_simp [hσ.ne']
          have h3 : c₂' * k₁ (t, θ) * u θ ≤ c₂' * kernelAlpha1 Φ * u θ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              ((hH1.le_Phi t θ).trans (apply_le_kernelAlpha1 Φ θ)) hc₂'_pos.le) (hu_cone.1 θ)
          exact h1.trans (h2.le.trans h3)
      _ = c₂' * kernelAlpha1 Φ * ∫ θ : unitInterval, u θ := integral_const_mul _ _
  have houter : ∫ t : unitInterval, (∫ θ : unitInterval, k₁ (t,
    θ) * scaledKernelRatio f u v σ θ) * u t ≤
      c₂' * kernelAlpha1 Φ * ∫ t : unitInterval, (u t) ^ 2 := by
    calc ∫ t : unitInterval, (∫ θ : unitInterval, k₁ (t, θ) * scaledKernelRatio f u v σ θ) * u t
        ≤ ∫ t : unitInterval, (c₂' * kernelAlpha1 Φ * ∫ θ : unitInterval, u θ) * u t :=
          integral_mono (integrable_fredholm_mul k₁ (scaledKernelRatio f u v σ) u)
            ((continuous_integrable_unitIcc u.continuous).const_mul _)
            fun t ↦ mul_le_mul_of_nonneg_right (hinner t) (hu_cone.1 t)
      _ = c₂' * kernelAlpha1 Φ * (∫ t : unitInterval, u t) ^ 2 := by rw [integral_const_mul]; ring
      _ ≤ c₂' * kernelAlpha1 Φ * ∫ t : unitInterval, (u t) ^ 2 :=
          mul_le_mul_of_nonneg_left (sq_integral_le_integral_sq_unitIcc u)
            (mul_nonneg hc₂'_pos.le hα₁.le)
  have hdiff : c₂' * kernelAlpha1 Φ * (∫ t : unitInterval, (u t) ^ 2) -
      ∫ t : unitInterval, (u t) ^ 2 < 0 := by
    have : c₂' * kernelAlpha1 Φ * (∫ t : unitInterval, (u t) ^ 2) - ∫ t : unitInterval, (u t) ^ 2 =
        (c₂' * kernelAlpha1 Φ - 1) * ∫ t : unitInterval, (u t) ^ 2 := by ring
    rw [this]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr ((lt_div_iff₀ hα₁).1 hc₂'_lt))
      (integral_sq_pos_of_ne_zero hu_ne)
  unfold normalizedNehariRatio; linarith

private lemma subinterval_mul_kernel_le {k : C(unitInterval × unitInterval, ℝ)} (hk : ∀ p, 0 ≤ k p)
    {w : C(unitInterval, ℝ)} (hw_nonneg : ∀ θ : unitInterval, 0 ≤ w θ) {a b m : ℝ}
    (hm : ∀ θ ∈ subintervalSet a b, m ≤ w θ) (t : unitInterval) :
    m * ∫ θ in subintervalSet a b, k (t, θ) ≤ ∫ θ : unitInterval, k (t, θ) * w θ := by
  have hmono : ∫ θ in subintervalSet a b, m * k (t, θ) ≤
      ∫ θ in subintervalSet a b, k (t, θ) * w θ :=
    setIntegral_mono_on ((integrable_kernel_row k t).const_mul m).integrableOn
      (integrable_kernel_mul k w t).integrableOn (measurableSet_subintervalSet a b)
      fun θ hθ ↦ by rw [mul_comm m]; exact mul_le_mul_of_nonneg_left (hm θ hθ) (hk (t, θ))
  rw [integral_const_mul] at hmono
  exact hmono.trans (setIntegral_le_integral (integrable_kernel_mul k w t)
    (Filter.Eventually.of_forall fun θ ↦ mul_nonneg (hk (t, θ)) (hw_nonneg θ)))

private lemma kernel_pairing_lb {k : C(unitInterval × unitInterval, ℝ)} (hk : ∀ p, 0 ≤ k p)
    {u w : C(unitInterval, ℝ)} (hu_nonneg : ∀ t : unitInterval, 0 ≤ u t)
    (hw_nonneg : ∀ θ : unitInterval, 0 ≤ w θ) {a b c₁ L m : ℝ} (hc₁ : 0 ≤ c₁)
    (hu_sub : ∀ t ∈ subintervalSet a b, c₁ * L ≤ u t) (hL : 0 ≤ L)
    (hw_sub : ∀ θ ∈ subintervalSet a b, m ≤ w θ) :
    (c₁ * L * m) * kernelAlpha2 k a b ≤
      ∫ t : unitInterval, (∫ θ : unitInterval, k (t, θ) * w θ) * u t := by
  have hint_outer := integrable_fredholm_mul k w u
  have hsub : (c₁ * L * m) * kernelAlpha2 k a b ≤
      ∫ t in subintervalSet a b, (∫ θ : unitInterval, k (t, θ) * w θ) * u t := by
    rw [kernelAlpha2_def, ← integral_const_mul]
    refine setIntegral_mono_on (((continuous_integrable_unitIcc
      (continuous_setIntegral_kernel k a b)).const_mul _).integrableOn)
      hint_outer.integrableOn (measurableSet_subintervalSet a b) fun t ht ↦ by
        calc (c₁ * L * m) * ∫ θ in subintervalSet a b, k (t, θ)
            = (m * ∫ θ in subintervalSet a b, k (t, θ)) * (c₁ * L) := by ring
          _ ≤ (∫ θ : unitInterval, k (t, θ) * w θ) * u t := mul_le_mul
              (subinterval_mul_kernel_le hk hw_nonneg hw_sub t) (hu_sub t ht)
              (mul_nonneg hc₁ hL) (integral_nonneg fun θ ↦ mul_nonneg (hk (t, θ)) (hw_nonneg θ))
  exact hsub.trans (setIntegral_le_integral hint_outer (Filter.Eventually.of_forall fun t ↦
    mul_nonneg (integral_nonneg fun θ ↦ mul_nonneg (hk (t, θ)) (hw_nonneg θ)) (hu_nonneg t)))

private lemma normalizedNehariRatio_pos_of_ge {k₁ : C(unitInterval × unitInterval, ℝ)}
    (hk₁ : ∀ p, 0 ≤ k₁ p) {f : C(ℝ × ℝ, ℝ)} (hf_nonneg : ∀ x ≥ 0, ∀ y : ℝ, 0 ≤ f (x, y))
    {a b c₁ R : ℝ} (hR : 0 < R) (hH3 : HasInfinityRatioBoundH3 f R c₁ (kernelAlpha2 k₁ a b))
    (hH4 : HasStrictMonoRatioH4 f R) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ u ∈ coneUnitSphere (harnackCone a b c₁),
      ∀ v ∈ Metric.closedBall (0 : C(unitInterval, ℝ)) R, ∀ σ : ℝ, σ₀ ≤ σ →
      0 < normalizedNehariRatio k₁ f u v σ := by
  obtain ⟨c₄, M₀, hc₄_gt, hM₀_pos, hlarge⟩ := exists_uniform_large_bound_of_H3_H4 hR hH3 hH4
  obtain ⟨hc₁, hα₂, _⟩ := hH3
  let σ₀ : ℝ := M₀ / c₁; have hσ₀_pos : 0 < σ₀ := div_pos hM₀_pos hc₁
  refine ⟨σ₀, hσ₀_pos, fun u hu v hv σ hσ ↦ ?_⟩
  have hu_cone := hu.1; have hu_norm := hu.2; have hσ_pos := hσ₀_pos.trans_le hσ
  have houter_lb : (c₁ * 1 * (c₁ * c₄)) * kernelAlpha2 k₁ a b ≤
      ∫ t : unitInterval, (∫ θ : unitInterval, k₁ (t, θ) * scaledKernelRatio f u v σ θ) * u t := by
    refine kernel_pairing_lb hk₁ hu_cone.1 (fun θ ↦ mul_nonneg (inv_nonneg.2 hσ_pos.le)
        (hf_nonneg (σ * u θ) (mul_nonneg hσ_pos.le (hu_cone.1 θ)) (v θ)))
      hc₁.le (fun t ht ↦ by simpa only [hu_norm] using hu_cone.2 t ht) zero_le_one
      (fun θ hθ ↦ ?_)
    have huθ : c₁ ≤ u θ := by simpa only [hu_norm, mul_one] using hu_cone.2 θ hθ
    have hσu_ge : M₀ ≤ σ * u θ := by
      calc M₀ = σ₀ * c₁ := (div_mul_cancel₀ M₀ hc₁.ne').symm
        _ ≤ σ * c₁ := mul_le_mul_of_nonneg_right hσ hc₁.le
        _ ≤ σ * u θ := mul_le_mul_of_nonneg_left huθ hσ_pos.le
    have hf_ge := hlarge (σ * u θ) hσu_ge (v θ) (mem_Icc_of_mem_closedBall hv θ)
    dsimp only [scaledKernelRatio, ContinuousMap.coe_mk]
    calc c₁ * c₄ ≤ u θ * c₄ := mul_le_mul_of_nonneg_right huθ (lt_trans (by positivity) hc₄_gt).le
      _ = σ⁻¹ * (c₄ * (σ * u θ)) := by field_simp [hσ_pos.ne']
      _ ≤ σ⁻¹ * f (σ * u θ, v θ) := mul_le_mul_of_nonneg_left hf_ge (inv_nonneg.2 hσ_pos.le)
  have hu_sq_le : ∫ t : unitInterval, (u t) ^ 2 ≤ 1 := by
    calc ∫ t : unitInterval, (u t) ^ 2
        ≤ ∫ _ : unitInterval, (1 : ℝ) := integral_mono
          (continuous_integrable_unitIcc (u.continuous.pow 2)) (integrable_const 1) fun t ↦ by
            have hle1 : |u t| ≤ 1 := by
              simpa only [Real.norm_eq_abs] using
                (ContinuousMap.norm_coe_le_norm u t).trans_eq hu_norm
            rw [← sq_abs (u t)]; nlinarith [abs_nonneg (u t)]
      _ = 1 := by rw [integral_const, volume_real_unitIcc_univ, one_smul]
  have hgt1 : 1 < (c₁ * 1 * (c₁ * c₄)) * kernelAlpha2 k₁ a b := by
    have := (div_lt_iff₀ (mul_pos (pow_pos hc₁ 2) hα₂)).1 hc₄_gt; linarith
  unfold normalizedNehariRatio; linarith

private lemma strictMonoOn_normalizedNehariRatio {k₁ : C(unitInterval × unitInterval, ℝ)}
    (hk₁ : ∀ p, 0 ≤ k₁ p) {Φ : C(unitInterval, ℝ)} {f : C(ℝ × ℝ, ℝ)} {a b c₁ R : ℝ}
    (hH1 : HasHarnackKernelH1 k₁ Φ a b c₁) (hH2 : ExistsZeroRatioBoundH2 f R (kernelAlpha1 Φ))
    (hH4 : HasStrictMonoRatioH4 f R) (hα₂ : 0 < kernelAlpha2 k₁ a b)
    {u : C(unitInterval, ℝ)} (hu : u ∈ harnackCone a b c₁) (hu0 : u ≠ 0)
    {v : C(unitInterval, ℝ)} (hv : v ∈ Metric.closedBall (0 : C(unitInterval, ℝ)) R) :
    StrictMonoOn (normalizedNehariRatio k₁ f u v) (Set.Ioi 0) := by
  intro σ₁ (hσ₁ : 0 < σ₁) σ₂ (hσ₂ : 0 < σ₂) hσ_lt
  let g₁C := scaledKernelRatio f u v σ₁; let g₂C := scaledKernelRatio f u v σ₂
  have hratio_lt : ∀ {θ : unitInterval}, 0 < u θ → g₁C θ < g₂C θ := fun {θ} hpos ↦ by
    have hmono := (hH4 (v θ) (mem_Icc_of_mem_closedBall hv θ))
      (mul_pos hσ₁ hpos) (mul_pos hσ₂ hpos) (mul_lt_mul_of_pos_right hσ_lt hpos)
    have h1 : g₁C θ = (f (σ₁ * u θ, v θ) / (σ₁ * u θ)) * u θ := by
      dsimp only [g₁C, scaledKernelRatio, ContinuousMap.coe_mk]; field_simp [hσ₁.ne', hpos.ne']
    have h2 : g₂C θ = (f (σ₂ * u θ, v θ) / (σ₂ * u θ)) * u θ := by
      dsimp only [g₂C, scaledKernelRatio, ContinuousMap.coe_mk]; field_simp [hσ₂.ne', hpos.ne']
    rw [h1, h2]; exact mul_lt_mul_of_pos_right hmono hpos
  have hg_le : ∀ θ : unitInterval, g₁C θ ≤ g₂C θ := fun θ ↦ by
    rcases eq_or_lt_of_le (hu.1 θ) with hzero | hpos
    · have hf0 := apply_zero_eq_zero_of_H2 hH2 (mem_Icc_of_mem_closedBall hv θ)
      dsimp only [g₁C, g₂C, scaledKernelRatio, ContinuousMap.coe_mk]
      simp only [← hzero, mul_zero, hf0, le_rfl]
    · exact (hratio_lt hpos).le
  have hnorm_pos := norm_pos_iff.mpr hu0
  obtain ⟨θ_min, hθ_min_mem, hθ_min_le⟩ := (isCompact_subintervalSet a b).exists_isMinOn
    (nonempty_subintervalSet hH1.zero_le_a hH1.a_le_b hH1.b_le_one)
    (g₂C - g₁C).continuous.continuousOn
  let m_g : ℝ := g₂C θ_min - g₁C θ_min
  have hm_g_pos : 0 < m_g :=
    sub_pos.mpr (hratio_lt ((mul_pos hH1.c₁_pos hnorm_pos).trans_le (hu.2 θ_min hθ_min_mem)))
  have hdiff_eq : normalizedNehariRatio k₁ f u v σ₂ - normalizedNehariRatio k₁ f u v σ₁ =
      ∫ t : unitInterval, (∫ θ : unitInterval, k₁ (t, θ) * (g₂C θ - g₁C θ)) * u t := by
    rw [normalizedNehariRatio, normalizedNehariRatio]
    have hsub1 : (∫ t : unitInterval, (∫ θ : unitInterval, k₁ (t, θ) * g₂C θ) * u t) -
          (∫ t : unitInterval, (∫ θ : unitInterval, k₁ (t, θ) * g₁C θ) * u t) =
        ∫ t : unitInterval, (∫ θ : unitInterval, k₁ (t, θ) * (g₂C θ - g₁C θ)) * u t := by
      rw [← integral_sub (integrable_fredholm_mul k₁ g₂C u) (integrable_fredholm_mul k₁ g₁C u)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only; rw [← sub_mul, ← integral_sub (integrable_kernel_mul k₁ g₂C t)
        (integrable_kernel_mul k₁ g₁C t)]
      exact congrArg (· * u t)
        (integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ by ring))
    change (∫ t : unitInterval, (∫ θ : unitInterval, k₁ (t, θ) * g₂C θ) * u t) -
      (∫ t : unitInterval, (u t) ^ 2) -
        ((∫ t : unitInterval, (∫ θ : unitInterval, k₁ (t, θ) * g₁C θ) * u t) -
          (∫ t : unitInterval, (u t) ^ 2)) = _
    linarith
  have hlb := kernel_pairing_lb hk₁ hu.1 (w := g₂C - g₁C) (fun θ ↦ sub_nonneg.2 (hg_le θ))
    hH1.c₁_pos.le hu.2 (norm_nonneg u) (fun θ hθ ↦ hθ_min_le hθ)
  exact sub_pos.mp (hdiff_eq ▸
    (mul_pos (mul_pos (mul_pos hH1.c₁_pos hnorm_pos) hm_g_pos) hα₂).trans_le hlb)

/-- Verification of `(h1)` (existence and uniqueness of the positive radial scaling factor
$s(u, v) > 0$) for the Hammerstein-type integral operator $T_1$. -/
theorem hasUniqueNehariScale_integralOp {k₁ : C(unitInterval × unitInterval, ℝ)}
    (hk₁ : ∀ p, 0 ≤ k₁ p) {Φ : C(unitInterval, ℝ)} {f : C(ℝ × ℝ, ℝ)}
    (hf_nonneg : ∀ x ≥ 0, ∀ y : ℝ, 0 ≤ f (x, y)) {a b c₁ R : ℝ} (hR : 0 < R)
    (hH1 : HasHarnackKernelH1 k₁ Φ a b c₁)
    (hH2 : ExistsZeroRatioBoundH2 f R (kernelAlpha1 Φ))
    (hH3 : HasInfinityRatioBoundH3 f R c₁ (kernelAlpha2 k₁ a b))
    (hH4 : HasStrictMonoRatioH4 f R) :
    HasUniqueNehariScale (harnackCone a b c₁) (Metric.closedBall (0 : C(unitInterval, ℝ)) R)
      integralNehariFunctional (integralOp k₁ f) := by
  obtain ⟨δ₀, hδ₀_pos, hneg⟩ := normalizedNehariRatio_neg_of_lt hk₁ hR hH1 hH2 hH4
  obtain ⟨σ₀, hσ₀_pos, hpos⟩ := normalizedNehariRatio_pos_of_ge hk₁ hf_nonneg hR hH3 hH4
  obtain ⟨_, hα₂, _⟩ := hH3
  have hcone := isNondegenerateCone_harnackCone (a := a) (b := b)
    hH1.c₁_pos.le (hH1.c₁_le_one hH2.choose_spec.1)
  intro u hu hu0 v hv
  let w : C(unitInterval, ℝ) := ‖u‖⁻¹ • u; have hnu := norm_pos_iff.mpr hu0
  have hw_mem : w ∈ coneUnitSphere (harnackCone a b c₁) :=
    ⟨hcone.smul_mem (inv_nonneg.2 hnu.le) hu, by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnu.le), inv_mul_cancel₀ hnu.ne']⟩
  let s_lo := δ₀ / 2; let s_hi := max σ₀ δ₀; have hs_lo_pos := half_pos hδ₀_pos
  obtain ⟨σ_w, hσ_w_mem, hσ_w_zero⟩ := intermediate_value_Icc
    ((half_lt_self hδ₀_pos).le.trans (le_max_right σ₀ δ₀))
    ((continuousOn_normalizedNehariRatio k₁ f w v).mono fun _ hx ↦ hs_lo_pos.trans_le hx.1)
    ⟨(hneg w hw_mem v hv s_lo hs_lo_pos (half_lt_self hδ₀_pos)).le,
      (hpos w hw_mem v hv s_hi (le_max_left σ₀ δ₀)).le⟩
  have hσ_w_pos := hs_lo_pos.trans_le hσ_w_mem.1
  let σ_star := ‖u‖⁻¹ * σ_w; have hσ_star_pos := mul_pos (inv_pos.mpr hnu) hσ_w_pos
  have hσ_star_F : integralNehariFunctional (integralOp k₁ f (σ_star • u, v), σ_star • u) = 0 := by
    have hσ_eq : σ_star • u = σ_w • w := by
      dsimp only [σ_star, w]; rw [mul_comm ‖u‖⁻¹ σ_w, mul_smul]
    rw [hσ_eq, normalizedNehariRatio_eq_zero_iff k₁ f w v hσ_w_pos]; exact hσ_w_zero
  refine ⟨σ_star, ⟨hσ_star_pos, hσ_star_F⟩, fun σ' hσ' ↦ ?_⟩
  exact (strictMonoOn_normalizedNehariRatio hk₁ hH1 hH2 hH4 hα₂ hu hu0 hv).injOn
    hσ'.1 hσ_star_pos (((normalizedNehariRatio_eq_zero_iff k₁ f u v hσ'.1).1 hσ'.2).trans
      ((normalizedNehariRatio_eq_zero_iff k₁ f u v hσ_star_pos).1 hσ_star_F).symm)

/-- Verification of `(h2)` (uniform strict positive lower and upper bounds on $s$ over
$S_{K_1}^1 \times B_R$) for the Hammerstein-type integral operator $T_1$. -/
theorem hasSphereScaleBounds_integralOp {k₁ : C(unitInterval × unitInterval, ℝ)}
    (hk₁ : ∀ p, 0 ≤ k₁ p) {Φ : C(unitInterval, ℝ)} {f : C(ℝ × ℝ, ℝ)}
    (hf_nonneg : ∀ x ≥ 0, ∀ y : ℝ, 0 ≤ f (x, y)) {a b c₁ R : ℝ} (hR : 0 < R)
    (hH1 : HasHarnackKernelH1 k₁ Φ a b c₁)
    (hH2 : ExistsZeroRatioBoundH2 f R (kernelAlpha1 Φ))
    (hH3 : HasInfinityRatioBoundH3 f R c₁ (kernelAlpha2 k₁ a b))
    (hH4 : HasStrictMonoRatioH4 f R) :
    HasSphereScaleBounds (harnackCone a b c₁) (Metric.closedBall (0 : C(unitInterval, ℝ)) R)
      integralNehariFunctional (integralOp k₁ f) := by
  obtain ⟨δ₀, hδ₀_pos, hneg⟩ := normalizedNehariRatio_neg_of_lt hk₁ hR hH1 hH2 hH4
  obtain ⟨σ₀, _, hpos⟩ := normalizedNehariRatio_pos_of_ge hk₁ hf_nonneg hR hH3 hH4
  have h1 := hasUniqueNehariScale_integralOp hk₁ hf_nonneg hR hH1 hH2 hH3 hH4
  have hcone := isNondegenerateCone_harnackCone (a := a) (b := b)
    hH1.c₁_pos.le (hH1.c₁_le_one hH2.choose_spec.1)
  have hne : (coneUnitSphere (harnackCone a b c₁) ×ˢ
      Metric.closedBall (0 : C(unitInterval, ℝ)) R).Nonempty :=
    hcone.nonempty_coneUnitSphere.prod (Metric.nonempty_closedBall.2 hR.le)
  refine hasSphereScaleBounds_of_bounds hne (b := σ₀) hδ₀_pos fun u hu v hv ↦ ?_
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have hn : ‖u‖ = 1 := hu.2; rw [h0, norm_zero] at hn; exact zero_ne_one hn
  have hs_pos := nehariScale_pos h1 hu.1 hu_ne hv
  have hs_zero := (normalizedNehariRatio_eq_zero_iff k₁ f u v hs_pos).1
    (nehariScale_spec h1 hu.1 hu_ne hv)
  refine ⟨?_, ?_⟩
  · by_contra hlt; exact absurd (hneg u hu v hv _ hs_pos (not_le.1 hlt)) (by linarith)
  · by_contra hgt; exact absurd (hpos u hu v hv _ (not_le.1 hgt).le) (by linarith)

/-- **Existence Theorem for the Nonlinear Integral System**: under the standing assumptions
($k_1, k_2 \ge 0$ continuous, $f, g$ continuous, $f \ge 0$ on $[0, \infty) \times \mathbb{R}$,
$R > 0$), `(H1)`--`(H4)`, and the repaired condition `HasRepairedBoundH5`, the system
$u = T_1(u, v)$, $v = T_2(u, v)$ admits a solution $(u, v) \in K_1 \times B_R$ with $u = 0$ or
$(u, v) \in U_b$ (and in $U_b$ whenever no $(0, \bar{v}) \in \{0\} \times B_R$ is a fixed point).
-/
theorem exists_solution_integralSystem {k₁ k₂ : C(unitInterval × unitInterval, ℝ)}
    (hk₁ : ∀ p, 0 ≤ k₁ p) (hk₂ : ∀ p, 0 ≤ k₂ p) {Φ : C(unitInterval, ℝ)}
    {f g : C(ℝ × ℝ, ℝ)} (hf_nonneg : ∀ x ≥ 0, ∀ y : ℝ, 0 ≤ f (x, y))
    {a b c₁ R : ℝ} (hR : 0 < R)
    (hH1 : HasHarnackKernelH1 k₁ Φ a b c₁)
    (hH2 : ExistsZeroRatioBoundH2 f R (kernelAlpha1 Φ))
    (hH3 : HasInfinityRatioBoundH3 f R c₁ (kernelAlpha2 k₁ a b))
    (hH4 : HasStrictMonoRatioH4 f R)
    (hH5 : HasRepairedBoundH5 g R (kernelAlpha3 k₂)) :
    ∃ u ∈ harnackCone a b c₁, ∃ v ∈ Metric.closedBall (0 : C(unitInterval, ℝ)) R,
      integralOp k₁ f (u, v) = u ∧ integralOp k₂ g (u, v) = v ∧
      (u = 0 ∨ (u, v) ∈ nehariBoundary (harnackCone a b c₁)
        (Metric.closedBall (0 : C(unitInterval, ℝ)) R) integralNehariFunctional (integralOp k₁ f)) ∧
      ((∀ v' ∈ Metric.closedBall (0 : C(unitInterval, ℝ)) R,
          integralOp k₁ f (0, v') ≠ 0 ∨ integralOp k₂ g (0, v') ≠ v') →
        (u, v) ∈ nehariBoundary (harnackCone a b c₁)
          (Metric.closedBall (0 : C(unitInterval, ℝ)) R) integralNehariFunctional
          (integralOp k₁ f)) :=
  exists_fixedPoint_nehariSchauder_of_components
    (isNondegenerateCone_harnackCone hH1.c₁_pos.le (hH1.c₁_le_one hH2.choose_spec.1))
    (Metric.nonempty_closedBall.2 hR.le) Metric.isBounded_closedBall Metric.isClosed_closedBall
    (convex_closedBall 0 R) (isCompletelyContinuousOn_integralOp k₁ f _)
    (isCompletelyContinuousOn_integralOp k₂ g _)
    (mapsTo_integralOp_first_harnackCone hk₁ hf_nonneg hH1)
    (mapsTo_integralOp_second_closedBall hk₂ hR.le hH5)
    continuous_integralNehariFunctional.continuousOn
    (hasScalingZeroProperty_integralNehariFunctional _)
    (hasUniqueNehariScale_integralOp hk₁ hf_nonneg hR hH1 hH2 hH3 hH4)
    (hasSphereScaleBounds_integralOp hk₁ hf_nonneg hR hH1 hH2 hH3 hH4)

end MainVerification

end Papers.arxiv_2512_05054
