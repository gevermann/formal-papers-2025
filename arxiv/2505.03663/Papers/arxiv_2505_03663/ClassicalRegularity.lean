module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hind El Baggari, Ilham Ouelddris,
   "Logarithmic Convexity and impulse Approximate Controllability for Degenerate Parabolic
   Equations with Robin Boundary Conditions", arXiv:2505.03663v1,
   https://arxiv.org/abs/2505.03663v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03663.Semigroup

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Classical Regularity of Degenerate Robin Semigroup Orbits on $D(\mathcal{A}^2)$

Proves that for any initial datum $u_0 \in D(\mathcal{A}^2)$ of the degenerate Robin operator
`degenerateRobinPMap α β₀ β₁ hα`, the canonical pointwise representative `classicalOrbitRep` of the
contraction semigroup orbit $t \mapsto e^{t\mathcal{A}} u_0$ satisfies the full classical solution
predicate `IsClassicalDegenerateRobinSol` on $(0, T)$, including $C^{1,3}$ interior regularity,
PDE satisfaction, energy dissipation identity, boundary decay, and continuity and differentiation
under the integral sign for the weighted Carleman functionals.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2505.03663».classicalOrbitRep`: canonical continuous representative of the
  semigroup orbit $e^{t\mathcal{A}} u_0$ for $u_0 \in D(\mathcal{A}^2)$.
* `Papers.«arxiv-2505.03663».classicalOrbitRep_ae_eq`: almost-everywhere agreement of
  `classicalOrbitRep` with `degenerateRobinSemigroup.realOperator t u₀` on $(0, 1)$.
* `Papers.«arxiv-2505.03663».isClassicalDegenerateRobinSol_of_mem_domainPow_two`: every orbit
  starting in $D(\mathcal{A}^2)$ is a classical degenerate Robin solution on $(0, T)$.
* `Papers.«arxiv-2505.03663».exists_classicalDegenerateRobinSol_ne_zero`: non-vacuity witness
  producing a non-zero initial datum and classical solution.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Interval

namespace Papers.arxiv_2505_03663

/-! ### Private Measure, Inequality, Calculus, and Domain-Transport Helpers -/

private abbrev unitMeasure : Measure ℝ :=
  volume.restrict (Ioo (0 : ℝ) 1)

private lemma intervalIntegral_zero_one_eq_Ioo (f : ℝ → ℝ) :
    ∫ x in (0 : ℝ)..1, f x = ∫ x in Ioo (0 : ℝ) 1, f x := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

private lemma inner_L2Unit_eq_intervalIntegral (u v : L2Unit) :
    ⟪u, v⟫_ℝ = ∫ x in (0 : ℝ)..1, (u : ℝ → ℝ) x * (v : ℝ → ℝ) x := by
  rw [L2.inner_def, intervalIntegral_zero_one_eq_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma rpow_alpha_mul_neg {α x : ℝ} (hx : 0 < x) : x ^ α * x ^ (-α) = 1 := by
  rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]

private lemma rpow_one_sub_eq_mul_neg {α x : ℝ} (hx : 0 < x) : x ^ (1 - α) = x * x ^ (-α) := by
  rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_one]

private lemma abs_mul_le_mul {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

private lemma abs_add_le_add {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a + b| ≤ A + B :=
  (abs_add_le a b).trans (add_le_add ha hb)

private lemma abs_div_two_le {a A : ℝ} (ha : |a| ≤ A) : |a / 2| ≤ A / 2 := by
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith

private lemma abs_pow_two_le {a A : ℝ} (ha : |a| ≤ A) : |a ^ 2| ≤ A ^ 2 := by
  rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2

private lemma abs_div_pow_le {a d A h : ℝ} {n : ℕ} (ha : |a| ≤ A) (hh : 0 < h) (hd : h ≤ d) :
    |a / d ^ n| ≤ A / h ^ n := by
  rw [abs_div, abs_of_pos (pow_pos (lt_of_lt_of_le hh hd) n)]
  exact div_le_div₀ ((abs_nonneg a).trans ha) ha (pow_pos hh n) (pow_le_pow_left₀ hh.le hd n)

private lemma abs_rpow_le_one {p x : ℝ} (hp : 0 ≤ p) (hx : x ∈ Ioo (0 : ℝ) 1) :
    |x ^ p| ≤ 1 := by
  rw [abs_of_nonneg (Real.rpow_nonneg hx.1.le p)]
  exact Real.rpow_le_one hx.1.le hx.2.le hp

private lemma integrableOn_const_Ioo (c : ℝ) :
    IntegrableOn (fun _ : ℝ ↦ c) (Ioo (0 : ℝ) 1) volume :=
  integrableOn_const (hs := measure_Ioo_lt_top.ne)

private lemma integrableOn_rpow_neg_alpha {α : ℝ} (hα : IsDegeneracyRate α) :
    IntegrableOn (fun x : ℝ ↦ x ^ (-α)) (Ioo (0 : ℝ) 1) volume := by
  have h : IntervalIntegrable (fun x : ℝ ↦ x ^ (-α)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith [hα.2])
  rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h

private lemma contDiffOn_succ_of_hasDerivAt_Ioo {f f' : ℝ → ℝ} {n : ℕ}
    (hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hf' : ContDiffOn ℝ n f' (Ioo (0 : ℝ) 1)) :
    ContDiffOn ℝ (n + 1 : ℕ) f (Ioo (0 : ℝ) 1) := by
  rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast]
  rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun x hx ↦ (hd x hx).differentiableAt.differentiableWithinAt, ?_, ?_⟩
  · intro h; simp at h
  · exact hf'.congr fun x hx ↦ (hd x hx).deriv

private lemma memDegenerateRobinDomain_of_eqOn_Icc {α β₀ β₁ : ℝ} {u₁ u₂ : ℝ → ℝ}
    (hu₁ : MemDegenerateRobinDomain α β₀ β₁ u₁) (heq : EqOn u₁ u₂ (Icc (0 : ℝ) 1)) :
    MemDegenerateRobinDomain α β₀ β₁ u₂ := by
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, deriv u₂ x = deriv u₁ x := fun x hx ↦ by
    have hev : u₂ =ᶠ[𝓝 x] u₁ := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact (heq (Ioo_subset_Icc_self hy)).symm
    exact hev.deriv_eq
  have hlp : MemLp u₂ 2 unitMeasure :=
    hu₁.1.1.1.ae_eq (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
      heq (Ioo_subset_Icc_self hx))
  have hac : AbsolutelyContinuousOnInterval u₂ 0 1 :=
    hu₁.1.1.2.1.congr fun x hx ↦ by rw [uIcc_of_le zero_le_one] at hx; exact heq hx
  have hdlp : MemLp (fun x ↦ x ^ (α / 2) * deriv u₂ x) 2 unitMeasure :=
    hu₁.1.1.2.2.1.ae_eq (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ by
      dsimp only; rw [hderiv x hx])
  have hu₂1 : u₂ 1 = 0 := by rw [← heq ⟨zero_le_one, le_rfl⟩]; exact hu₁.1.1.2.2.2
  obtain ⟨g, hg_ac, hg_eq, hg_lp⟩ := hu₁.1.2
  have hg_eq2 : ∀ x ∈ Ioo (0 : ℝ) 1, g x = x ^ α * deriv u₂ x := fun x hx ↦ by
    rw [hderiv x hx]; exact hg_eq x hx
  have hg_cont : ContinuousOn g (Icc 0 1) := by
    have h := hg_ac.continuousOn; rwa [uIcc_of_le zero_le_one] at h
  refine ⟨⟨⟨hlp, hac, hdlp, hu₂1⟩, g, hg_ac, hg_eq2, hg_lp⟩, ?_⟩
  rw [robinBoundaryFlux_eq_of_eqOn hg_cont hg_eq2, ← heq ⟨le_rfl, zero_le_one⟩,
    ← robinBoundaryFlux_eq_of_eqOn hg_cont hg_eq]
  exact hu₁.2

private lemma continuousOn_intervalIntegral_zero_one {F : ℝ → ℝ → ℝ} {bound : ℝ → ℝ} {T : ℝ}
    (hF_cont_x : ∀ r ∈ Icc 0 T, ContinuousOn (F r) (Ioo (0 : ℝ) 1))
    (h_bound : ∀ r ∈ Icc 0 T, ∀ x ∈ Ioo (0 : ℝ) 1, |F r x| ≤ bound x)
    (hbound_int : IntegrableOn bound (Ioo (0 : ℝ) 1) volume)
    (hF_cont_r : ∀ x ∈ Ioo (0 : ℝ) 1, ContinuousOn (fun r ↦ F r x) (Icc 0 T)) :
    ContinuousOn (fun r ↦ ∫ x in (0 : ℝ)..1, F r x) (Icc 0 T) := by
  have heq : (fun r ↦ ∫ x in (0 : ℝ)..1, F r x) = fun r ↦ ∫ x, F r x ∂unitMeasure :=
    funext fun r ↦ intervalIntegral_zero_one_eq_Ioo (F r)
  rw [heq]
  exact MeasureTheory.continuousOn_of_dominated
    (fun r hr ↦ (hF_cont_x r hr).aestronglyMeasurable measurableSet_Ioo)
    (fun r hr ↦ ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ by
      rw [Real.norm_eq_abs]; exact h_bound r hr x hx)
    hbound_int (ae_restrict_of_forall_mem measurableSet_Ioo hF_cont_r)

private lemma hasDerivAt_intervalIntegral_zero_one {F F' : ℝ → ℝ → ℝ} {bound : ℝ → ℝ}
    {T t : ℝ} (ht : t ∈ Ioo 0 T)
    (hF_cont : ∀ r ∈ Ioo 0 T, ContinuousOn (F r) (Ioo (0 : ℝ) 1))
    (hF_int : IntegrableOn (F t) (Ioo (0 : ℝ) 1) volume)
    (hF'_cont : ContinuousOn (F' t) (Ioo (0 : ℝ) 1))
    (h_bound : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo 0 T, |F' r x| ≤ bound x)
    (hbound_int : IntegrableOn bound (Ioo (0 : ℝ) 1) volume)
    (h_diff : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo 0 T, HasDerivAt (fun y ↦ F y x) (F' r x) r) :
    HasDerivAt (fun r ↦ ∫ x in (0 : ℝ)..1, F r x)
      (∫ x in (0 : ℝ)..1, deriv (fun r ↦ F r x) t) t := by
  have heq1 : (fun r ↦ ∫ x in (0 : ℝ)..1, F r x) = fun r ↦ ∫ x, F r x ∂unitMeasure :=
    funext fun r ↦ intervalIntegral_zero_one_eq_Ioo (F r)
  have heq2 : (∫ x in (0 : ℝ)..1, deriv (fun r ↦ F r x) t) = ∫ x, F' t x ∂unitMeasure := by
    rw [intervalIntegral_zero_one_eq_Ioo]
    exact integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
      (h_diff x hx t ht).deriv)
  rw [heq1, heq2]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioo_mem_nhds ht.1 ht.2)
    (by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
      exact (hF_cont r hr).aestronglyMeasurable measurableSet_Ioo)
    hF_int (hF'_cont.aestronglyMeasurable measurableSet_Ioo)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx r hr ↦ by
      rw [Real.norm_eq_abs]; exact h_bound x hx r hr)
    hbound_int (ae_restrict_of_forall_mem measurableSet_Ioo h_diff)).2

/-! ### Iterated-Domain Orbit Decomposition and Graph-Bounded Regularity -/

private lemma mem_domain_of_mem_domainPow_two {α β₀ β₁ : ℝ} {hα : IsDegeneracyRate α}
    {u₀ : L2Unit} (hu₀ : u₀ ∈ (degenerateRobinPMap α β₀ β₁ hα).domainPow 2) :
    u₀ ∈ (degenerateRobinPMap α β₀ β₁ hα).domain :=
  LinearPMap.domainPow_succ_le_domain (degenerateRobinPMap α β₀ β₁ hα) 1 hu₀

private lemma apply_mem_domain_of_mem_domainPow_two {α β₀ β₁ : ℝ} {hα : IsDegeneracyRate α}
    {u₀ : L2Unit} (hu₀ : u₀ ∈ (degenerateRobinPMap α β₀ β₁ hα).domainPow 2) :
    degenerateRobinPMap α β₀ β₁ hα ⟨u₀, mem_domain_of_mem_domainPow_two hu₀⟩ ∈
      (degenerateRobinPMap α β₀ β₁ hα).domain := by
  have h := LinearPMap.apply_mem_domainPow hu₀
  rwa [LinearPMap.domainPow_one] at h

private def orbitDom {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α) (hβ : 0 ≤ β₀ * β₁)
    (hβ₁ : β₁ ≠ 0) {u₀ : L2Unit}
    (hu₀ : u₀ ∈ (degenerateRobinPMap α β₀ β₁ hα).domainPow 2) (t : ℝ) :
    (degenerateRobinPMap α β₀ β₁ hα).domain :=
  ⟨(degenerateRobinSemigroup hα hβ hβ₁).realOperator t u₀,
    mem_domain_of_mem_domainPow_two
      (degenerateRobinSemigroup_realOperator_mem_domainPow hα hβ hβ₁ hu₀)⟩

private def orbitDerivDom {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α) (hβ : 0 ≤ β₀ * β₁)
    (hβ₁ : β₁ ≠ 0) {u₀ : L2Unit}
    (hu₀ : u₀ ∈ (degenerateRobinPMap α β₀ β₁ hα).domainPow 2) (t : ℝ) :
    (degenerateRobinPMap α β₀ β₁ hα).domain :=
  ⟨(degenerateRobinSemigroup hα hβ hβ₁).realOperator t
      (degenerateRobinPMap α β₀ β₁ hα ⟨u₀, mem_domain_of_mem_domainPow_two hu₀⟩),
    by
      have h1 : degenerateRobinPMap α β₀ β₁ hα ⟨u₀, mem_domain_of_mem_domainPow_two hu₀⟩ ∈
          (degenerateRobinPMap α β₀ β₁ hα).domainPow 1 := by
        rw [LinearPMap.domainPow_one]; exact apply_mem_domain_of_mem_domainPow_two hu₀
      have h2 := degenerateRobinSemigroup_realOperator_mem_domainPow hα hβ hβ₁ (t := t) h1
      rwa [LinearPMap.domainPow_one] at h2⟩

private lemma degenerateRobinPMap_orbitDom {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α)
    (hβ : 0 ≤ β₀ * β₁) (hβ₁ : β₁ ≠ 0) {u₀ : L2Unit}
    (hu₀ : u₀ ∈ (degenerateRobinPMap α β₀ β₁ hα).domainPow 2) (t : ℝ) :
    degenerateRobinPMap α β₀ β₁ hα (orbitDom hα hβ hβ₁ hu₀ t) =
      (orbitDerivDom hα hβ hβ₁ hu₀ t : L2Unit) :=
  degenerateRobinPMap_realOperator hα hβ hβ₁ t ⟨u₀, mem_domain_of_mem_domainPow_two hu₀⟩

private lemma degenerateRobinPMap_orbitDerivDom {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α)
    (hβ : 0 ≤ β₀ * β₁) (hβ₁ : β₁ ≠ 0) {u₀ : L2Unit}
    (hu₀ : u₀ ∈ (degenerateRobinPMap α β₀ β₁ hα).domainPow 2) (t : ℝ) :
    degenerateRobinPMap α β₀ β₁ hα (orbitDerivDom hα hβ hβ₁ hu₀ t) =
      (degenerateRobinSemigroup hα hβ hβ₁).realOperator t
        (degenerateRobinPMap α β₀ β₁ hα
          ⟨degenerateRobinPMap α β₀ β₁ hα ⟨u₀, mem_domain_of_mem_domainPow_two hu₀⟩,
            apply_mem_domain_of_mem_domainPow_two hu₀⟩) :=
  degenerateRobinPMap_realOperator hα hβ hβ₁ t
    ⟨degenerateRobinPMap α β₀ β₁ hα ⟨u₀, mem_domain_of_mem_domainPow_two hu₀⟩,
      apply_mem_domain_of_mem_domainPow_two hu₀⟩

private lemma norm_realOperator_apply_le {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α)
    (hβ : 0 ≤ β₀ * β₁) (hβ₁ : β₁ ≠ 0) (t : ℝ) (z : L2Unit) :
    ‖(degenerateRobinSemigroup hα hβ hβ₁).realOperator t z‖ ≤ ‖z‖ := by
  calc ‖(degenerateRobinSemigroup hα hβ hβ₁).realOperator t z‖
      ≤ ‖(degenerateRobinSemigroup hα hβ hβ₁).realOperator t‖ * ‖z‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right
        ((degenerateRobinSemigroup hα hβ hβ₁).contracting_real t) (norm_nonneg z)
    _ = ‖z‖ := one_mul _

private lemma continuous_orbit_of_graphBounded {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α)
    (hβ : 0 ≤ β₀ * β₁) (hβ₁ : β₁ ≠ 0)
    (F : (degenerateRobinPMap α β₀ β₁ hα).domain → ℝ)
    (hsub : ∀ a b, F (a - b) = F a - F b)
    (hbound : ∃ C > (0 : ℝ), ∀ z,
      |F z| ≤ C * (‖(z : L2Unit)‖ + ‖degenerateRobinPMap α β₀ β₁ hα z‖))
    (z₀ : (degenerateRobinPMap α β₀ β₁ hα).domain)
    (zDom : ℝ → (degenerateRobinPMap α β₀ β₁ hα).domain)
    (hz_val : ∀ r, (zDom r : L2Unit) =
      (degenerateRobinSemigroup hα hβ hβ₁).realOperator r (z₀ : L2Unit))
    (hz_map : ∀ r, degenerateRobinPMap α β₀ β₁ hα (zDom r) =
      (degenerateRobinSemigroup hα hβ hβ₁).realOperator r
        (degenerateRobinPMap α β₀ β₁ hα z₀)) :
    Continuous (fun r ↦ F (zDom r)) := by
  obtain ⟨C, _, hC⟩ := hbound
  let S := degenerateRobinSemigroup hα hβ hβ₁
  rw [continuous_iff_continuousAt]
  intro t
  have h1 : Tendsto (fun r ↦ ‖S.realOperator r (z₀ : L2Unit) - S.realOperator t (z₀ : L2Unit)‖)
      (𝓝 t) (𝓝 0) := by
    have hc := (S.toStronglyContinuousSemigroup.continuous_realOperator_apply
      (z₀ : L2Unit)).continuousAt (x := t)
    have ht0 := (hc.sub (continuousAt_const (y := S.realOperator t (z₀ : L2Unit)))).norm.tendsto
    simpa [sub_self] using ht0
  have h2 : Tendsto (fun r ↦ ‖S.realOperator r (degenerateRobinPMap α β₀ β₁ hα z₀) -
      S.realOperator t (degenerateRobinPMap α β₀ β₁ hα z₀)‖) (𝓝 t) (𝓝 0) := by
    have hc := (S.toStronglyContinuousSemigroup.continuous_realOperator_apply
      (degenerateRobinPMap α β₀ β₁ hα z₀)).continuousAt (x := t)
    have ht0 := (hc.sub (continuousAt_const
      (y := S.realOperator t (degenerateRobinPMap α β₀ β₁ hα z₀)))).norm.tendsto
    simpa [sub_self] using ht0
  have hdiff : Tendsto (fun r ↦ F (zDom r) - F (zDom t)) (𝓝 t) (𝓝 0) := by
    refine squeeze_zero_norm (fun r ↦ ?_) (by simpa using (h1.add h2).const_mul C)
    rw [Real.norm_eq_abs, ← hsub (zDom r) (zDom t)]
    have hb := hC (zDom r - zDom t)
    have hcoe : ((zDom r - zDom t : (degenerateRobinPMap α β₀ β₁ hα).domain) : L2Unit) =
        S.realOperator r (z₀ : L2Unit) - S.realOperator t (z₀ : L2Unit) := by
      simp [hz_val, S]
    have hmap : degenerateRobinPMap α β₀ β₁ hα (zDom r - zDom t) =
        S.realOperator r (degenerateRobinPMap α β₀ β₁ hα z₀) -
          S.realOperator t (degenerateRobinPMap α β₀ β₁ hα z₀) := by
      rw [LinearPMap.map_sub, hz_map, hz_map]
    rwa [hcoe, hmap] at hb
  simpa [ContinuousAt] using hdiff.add_const (F (zDom t))

private lemma hasDerivAt_orbit_of_graphBounded {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α)
    (hβ : 0 ≤ β₀ * β₁) (hβ₁ : β₁ ≠ 0) {u₀ : L2Unit}
    (hu₀ : u₀ ∈ (degenerateRobinPMap α β₀ β₁ hα).domainPow 2)
    (F : (degenerateRobinPMap α β₀ β₁ hα).domain → ℝ)
    (hsub : ∀ a b, F (a - b) = F a - F b)
    (hsmul : ∀ (c : ℝ) a, F (c • a) = c * F a)
    (hbound : ∃ C > (0 : ℝ), ∀ z,
      |F z| ≤ C * (‖(z : L2Unit)‖ + ‖degenerateRobinPMap α β₀ β₁ hα z‖))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r ↦ F (orbitDom hα hβ hβ₁ hu₀ r))
      (F (orbitDerivDom hα hβ hβ₁ hu₀ t)) t := by
  obtain ⟨C, _, hC⟩ := hbound
  let u0Dom : (degenerateRobinPMap α β₀ β₁ hα).domain :=
    ⟨u₀, mem_domain_of_mem_domainPow_two hu₀⟩
  let v0Dom : (degenerateRobinPMap α β₀ β₁ hα).domain :=
    ⟨degenerateRobinPMap α β₀ β₁ hα u0Dom, apply_mem_domain_of_mem_domainPow_two hu₀⟩
  have hd1 := hasDerivAt_iff_tendsto_slope.mp
    (degenerateRobinSemigroup_hasDerivAt hα hβ hβ₁ u0Dom ht)
  have hd2 := hasDerivAt_iff_tendsto_slope.mp
    (degenerateRobinSemigroup_hasDerivAt hα hβ hβ₁ v0Dom ht)
  have h1 : Tendsto (fun r ↦
      ‖slope (fun s ↦ (degenerateRobinSemigroup hα hβ hβ₁).realOperator s u₀) t r -
        (degenerateRobinSemigroup hα hβ hβ₁).realOperator t
          (degenerateRobinPMap α β₀ β₁ hα u0Dom)‖) (𝓝[≠] t) (𝓝 0) := by
    have ht0 := (hd1.sub (tendsto_const_nhds
      (x := (degenerateRobinSemigroup hα hβ hβ₁).realOperator t
        (degenerateRobinPMap α β₀ β₁ hα u0Dom)))).norm
    simpa [sub_self] using ht0
  have h2 : Tendsto (fun r ↦
      ‖slope (fun s ↦ (degenerateRobinSemigroup hα hβ hβ₁).realOperator s (v0Dom : L2Unit)) t r -
        (degenerateRobinSemigroup hα hβ hβ₁).realOperator t
          (degenerateRobinPMap α β₀ β₁ hα v0Dom)‖) (𝓝[≠] t) (𝓝 0) := by
    have ht0 := (hd2.sub (tendsto_const_nhds
      (x := (degenerateRobinSemigroup hα hβ hβ₁).realOperator t
        (degenerateRobinPMap α β₀ β₁ hα v0Dom)))).norm
    simpa [sub_self] using ht0
  rw [hasDerivAt_iff_tendsto_slope]
  have hdiff : Tendsto (fun r ↦ slope (fun s ↦ F (orbitDom hα hβ hβ₁ hu₀ s)) t r -
      F (orbitDerivDom hα hβ hβ₁ hu₀ t)) (𝓝[≠] t) (𝓝 0) := by
    refine squeeze_zero_norm (fun r ↦ ?_) (by simpa using (h1.add h2).const_mul C)
    let q : (degenerateRobinPMap α β₀ β₁ hα).domain :=
      (r - t)⁻¹ • (orbitDom hα hβ hβ₁ hu₀ r - orbitDom hα hβ hβ₁ hu₀ t) -
        orbitDerivDom hα hβ hβ₁ hu₀ t
    have hFq : F q = slope (fun s ↦ F (orbitDom hα hβ hβ₁ hu₀ s)) t r -
        F (orbitDerivDom hα hβ hβ₁ hu₀ t) := by
      dsimp only [q]; rw [hsub, hsmul, hsub, slope_def_module, smul_eq_mul]
    rw [Real.norm_eq_abs, ← hFq]
    have hb := hC q
    have hq_coe : (q : L2Unit) =
        slope (fun s ↦ (degenerateRobinSemigroup hα hβ hβ₁).realOperator s u₀) t r -
          (degenerateRobinSemigroup hα hβ hβ₁).realOperator t
            (degenerateRobinPMap α β₀ β₁ hα u0Dom) := by
      dsimp only [q]; rw [slope_def_module]; rfl
    have hq_map : degenerateRobinPMap α β₀ β₁ hα q =
        slope (fun s ↦ (degenerateRobinSemigroup hα hβ hβ₁).realOperator s (v0Dom : L2Unit)) t r -
          (degenerateRobinSemigroup hα hβ hβ₁).realOperator t
            (degenerateRobinPMap α β₀ β₁ hα v0Dom) := by
      dsimp only [q]
      rw [LinearPMap.map_sub, LinearPMap.map_smul, LinearPMap.map_sub,
        degenerateRobinPMap_orbitDom, degenerateRobinPMap_orbitDom,
        degenerateRobinPMap_orbitDerivDom, slope_def_module]
      rfl
    rwa [hq_coe, hq_map] at hb
  simpa using hdiff.add_const (F (orbitDerivDom hα hβ hβ₁ hu₀ t))

/-! ### Classical Orbit Representative and Spatial/Temporal Regularity -/

/-- Canonical continuous pointwise representative of the contraction semigroup orbit
$t \mapsto e^{t\mathcal{A}} u_0$ for $u_0 \in D(\mathcal{A}^2)$. -/
def classicalOrbitRep {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α) (hβ : 0 ≤ β₀ * β₁)
    (hβ₁ : β₁ ≠ 0) {u₀ : L2Unit}
    (hu₀ : u₀ ∈ (degenerateRobinPMap α β₀ β₁ hα).domainPow 2) (t x : ℝ) : ℝ :=
  canonRep hα (orbitDom hα hβ hβ₁ hu₀ t) x

/-- At every time $t \in \mathbb{R}$, `classicalOrbitRep` agrees almost everywhere on $(0, 1)$
with `(degenerateRobinSemigroup hα hβ hβ₁).realOperator t u₀`. -/
theorem classicalOrbitRep_ae_eq {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α) (hβ : 0 ≤ β₀ * β₁)
    (hβ₁ : β₁ ≠ 0) {u₀ : L2Unit}
    (hu₀ : u₀ ∈ (degenerateRobinPMap α β₀ β₁ hα).domainPow 2) (t : ℝ) :
    ((degenerateRobinSemigroup hα hβ hβ₁).realOperator t u₀ : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) 1)] classicalOrbitRep hα hβ hβ₁ hu₀ t :=
  canonRep_ae_eq hα (orbitDom hα hβ hβ₁ hu₀ t)

private lemma exists_orbit_uniform_bounds {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α)
    (hβ : 0 ≤ β₀ * β₁) (hβ₁ : β₁ ≠ 0) {u₀ : L2Unit}
    (hu₀ : u₀ ∈ (degenerateRobinPMap α β₀ β₁ hα).domainPow 2) :
    ∃ M > (0 : ℝ), ∀ r : ℝ, ∀ x ∈ Icc (0 : ℝ) 1,
      |classicalOrbitRep hα hβ hβ₁ hu₀ r x| ≤ M ∧
      |canonRep hα (orbitDerivDom hα hβ hβ₁ hu₀ r) x| ≤ M ∧
      |canonFlux hα (orbitDom hα hβ hβ₁ hu₀ r) x| ≤ M ∧
      |canonFlux hα (orbitDerivDom hα hβ hβ₁ hu₀ r) x| ≤ M := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_canonRep_sup_bound hα hβ hβ₁
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_canonFlux_sup_bound hα hβ hβ₁
  let u0Dom : (degenerateRobinPMap α β₀ β₁ hα).domain :=
    ⟨u₀, mem_domain_of_mem_domainPow_two hu₀⟩
  let v0Dom : (degenerateRobinPMap α β₀ β₁ hα).domain :=
    ⟨degenerateRobinPMap α β₀ β₁ hα u0Dom, apply_mem_domain_of_mem_domainPow_two hu₀⟩
  let B : ℝ := ‖u₀‖ + ‖degenerateRobinPMap α β₀ β₁ hα u0Dom‖ +
    ‖degenerateRobinPMap α β₀ β₁ hα v0Dom‖
  have hB_nn : 0 ≤ B := by positivity
  refine ⟨(C₁ + C₂) * B + 1, by positivity, fun r x hx ↦ ?_⟩
  have hnu : ‖(orbitDom hα hβ hβ₁ hu₀ r : L2Unit)‖ ≤ ‖u₀‖ :=
    norm_realOperator_apply_le hα hβ hβ₁ r u₀
  have hnv : ‖(orbitDerivDom hα hβ hβ₁ hu₀ r : L2Unit)‖ ≤
      ‖degenerateRobinPMap α β₀ β₁ hα u0Dom‖ :=
    norm_realOperator_apply_le hα hβ hβ₁ r (degenerateRobinPMap α β₀ β₁ hα u0Dom)
  have hnw : ‖degenerateRobinPMap α β₀ β₁ hα (orbitDerivDom hα hβ hβ₁ hu₀ r)‖ ≤
      ‖degenerateRobinPMap α β₀ β₁ hα v0Dom‖ := by
    rw [degenerateRobinPMap_orbitDerivDom]; exact norm_realOperator_apply_le hα hβ hβ₁ r _
  have hgu : ‖(orbitDom hα hβ hβ₁ hu₀ r : L2Unit)‖ +
      ‖degenerateRobinPMap α β₀ β₁ hα (orbitDom hα hβ hβ₁ hu₀ r)‖ ≤ B := by
    rw [degenerateRobinPMap_orbitDom]; dsimp only [B]
    linarith [norm_nonneg (degenerateRobinPMap α β₀ β₁ hα v0Dom)]
  have hgv : ‖(orbitDerivDom hα hβ hβ₁ hu₀ r : L2Unit)‖ +
      ‖degenerateRobinPMap α β₀ β₁ hα (orbitDerivDom hα hβ hβ₁ hu₀ r)‖ ≤ B := by
    dsimp only [B]; linarith [norm_nonneg u₀]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (hC₁ _ x hx).trans ((mul_le_mul_of_nonneg_left hgu hC₁_pos.le).trans (by nlinarith))
  · exact (hC₁ _ x hx).trans ((mul_le_mul_of_nonneg_left hgv hC₁_pos.le).trans (by nlinarith))
  · exact (hC₂ _ x hx).trans ((mul_le_mul_of_nonneg_left hgu hC₂_pos.le).trans (by nlinarith))
  · exact (hC₂ _ x hx).trans ((mul_le_mul_of_nonneg_left hgv hC₂_pos.le).trans (by nlinarith))

private lemma classicalOrbitRep_continuous_time {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α)
    (hβ : 0 ≤ β₀ * β₁) (hβ₁ : β₁ ≠ 0) {u₀ : L2Unit}
    (hu₀ : u₀ ∈ (degenerateRobinPMap α β₀ β₁ hα).domainPow 2) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    Continuous (fun r ↦ classicalOrbitRep hα hβ hβ₁ hu₀ r x) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_canonRep_sup_bound hα hβ hβ₁
  exact continuous_orbit_of_graphBounded hα hβ hβ₁ (fun z ↦ canonRep hα z x)
    (fun a b ↦ canonRep_sub hα a b hx) ⟨C, hC_pos, fun z ↦ hC z x hx⟩
    ⟨u₀, mem_domain_of_mem_domainPow_two hu₀⟩ (orbitDom hα hβ hβ₁ hu₀)
    (fun _ ↦ rfl) (fun r ↦ degenerateRobinPMap_orbitDom hα hβ hβ₁ hu₀ r)

private lemma orbitDerivRep_continuous_time {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α)
    (hβ : 0 ≤ β₀ * β₁) (hβ₁ : β₁ ≠ 0) {u₀ : L2Unit}
    (hu₀ : u₀ ∈ (degenerateRobinPMap α β₀ β₁ hα).domainPow 2) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    Continuous (fun r ↦ canonRep hα (orbitDerivDom hα hβ hβ₁ hu₀ r) x) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_canonRep_sup_bound hα hβ hβ₁
  exact continuous_orbit_of_graphBounded hα hβ hβ₁ (fun z ↦ canonRep hα z x)
    (fun a b ↦ canonRep_sub hα a b hx) ⟨C, hC_pos, fun z ↦ hC z x hx⟩
    ⟨degenerateRobinPMap α β₀ β₁ hα ⟨u₀, mem_domain_of_mem_domainPow_two hu₀⟩,
      apply_mem_domain_of_mem_domainPow_two hu₀⟩
    (orbitDerivDom hα hβ hβ₁ hu₀) (fun _ ↦ rfl)
    (fun r ↦ degenerateRobinPMap_orbitDerivDom hα hβ hβ₁ hu₀ r)

private lemma canonFlux_orbitDom_continuous_time {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α)
    (hβ : 0 ≤ β₀ * β₁) (hβ₁ : β₁ ≠ 0) {u₀ : L2Unit}
    (hu₀ : u₀ ∈ (degenerateRobinPMap α β₀ β₁ hα).domainPow 2) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    Continuous (fun r ↦ canonFlux hα (orbitDom hα hβ hβ₁ hu₀ r) x) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_canonFlux_sup_bound hα hβ hβ₁
  exact continuous_orbit_of_graphBounded hα hβ hβ₁ (fun z ↦ canonFlux hα z x)
    (fun a b ↦ canonFlux_sub hα a b hx) ⟨C, hC_pos, fun z ↦ hC z x hx⟩
    ⟨u₀, mem_domain_of_mem_domainPow_two hu₀⟩ (orbitDom hα hβ hβ₁ hu₀)
    (fun _ ↦ rfl) (fun r ↦ degenerateRobinPMap_orbitDom hα hβ hβ₁ hu₀ r)

private lemma classicalOrbitRep_hasDerivAt_time {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α)
    (hβ : 0 ≤ β₀ * β₁) (hβ₁ : β₁ ≠ 0) {u₀ : L2Unit}
    (hu₀ : u₀ ∈ (degenerateRobinPMap α β₀ β₁ hα).domainPow 2)
    {t x : ℝ} (ht : 0 < t) (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun r ↦ classicalOrbitRep hα hβ hβ₁ hu₀ r x)
      (canonRep hα (orbitDerivDom hα hβ hβ₁ hu₀ t) x) t := by
  obtain ⟨C, hC_pos, hC⟩ := exists_canonRep_sup_bound hα hβ hβ₁
  exact hasDerivAt_orbit_of_graphBounded hα hβ hβ₁ hu₀ (fun z ↦ canonRep hα z x)
    (fun a b ↦ canonRep_sub hα a b hx) (fun c a ↦ canonRep_smul hα c a hx)
    ⟨C, hC_pos, fun z ↦ hC z x hx⟩ ht

private lemma canonFlux_orbitDom_hasDerivAt_time {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α)
    (hβ : 0 ≤ β₀ * β₁) (hβ₁ : β₁ ≠ 0) {u₀ : L2Unit}
    (hu₀ : u₀ ∈ (degenerateRobinPMap α β₀ β₁ hα).domainPow 2)
    {t x : ℝ} (ht : 0 < t) (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun r ↦ canonFlux hα (orbitDom hα hβ hβ₁ hu₀ r) x)
      (canonFlux hα (orbitDerivDom hα hβ hβ₁ hu₀ t) x) t := by
  obtain ⟨C, hC_pos, hC⟩ := exists_canonFlux_sup_bound hα hβ hβ₁
  exact hasDerivAt_orbit_of_graphBounded hα hβ hβ₁ hu₀ (fun z ↦ canonFlux hα z x)
    (fun a b ↦ canonFlux_sub hα a b hx) (fun c a ↦ canonFlux_smul hα c a hx)
    ⟨C, hC_pos, fun z ↦ hC z x hx⟩ ht

private lemma classicalOrbitRep_hasDerivAt_space {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α)
    (hβ : 0 ≤ β₀ * β₁) (hβ₁ : β₁ ≠ 0) {u₀ : L2Unit}
    (hu₀ : u₀ ∈ (degenerateRobinPMap α β₀ β₁ hα).domainPow 2)
    (t : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (classicalOrbitRep hα hβ hβ₁ hu₀ t)
      (x ^ (-α) * canonFlux hα (orbitDom hα hβ hβ₁ hu₀ t) x) x :=
  hasDerivAt_of_memH2Alpha_Ioo hα (canonRep_mem hα (orbitDom hα hβ hβ₁ hu₀ t)).1
    (canonFlux_continuousOn hα _) (canonFlux_eq hα _) hx

private lemma canonFlux_orbitDom_hasDerivAt_space {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α)
    (hβ : 0 ≤ β₀ * β₁) (hβ₁ : β₁ ≠ 0) {u₀ : L2Unit}
    (hu₀ : u₀ ∈ (degenerateRobinPMap α β₀ β₁ hα).domainPow 2)
    (t : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (canonFlux hα (orbitDom hα hβ hβ₁ hu₀ t))
      (canonRep hα (orbitDerivDom hα hβ hβ₁ hu₀ t) x) x := by
  set g := canonFlux hα (orbitDom hα hβ hβ₁ hu₀ t)
  set v := canonRep hα (orbitDerivDom hα hβ hβ₁ hu₀ t)
  have hg_ac : AbsolutelyContinuousOnInterval g 0 1 := canonFlux_ac hα _
  have hv_cont : ContinuousOn v (Icc 0 1) := canonRep_continuousOn hα _
  have hae : deriv g =ᵐ[unitMeasure] v := by
    have h1 := degenerateRobinPMap_apply_ae_eq hα (orbitDom hα hβ hβ₁ hu₀ t)
    rw [degenerateRobinPMap_orbitDom] at h1
    filter_upwards [h1, canonRep_ae_eq hα (orbitDerivDom hα hβ hβ₁ hu₀ t),
      ae_restrict_mem measurableSet_Ioo] with y hy1 hy2 hy
    have hop := degenerateRobinOp_eq_deriv_of_eqOn
      (canonFlux_eq hα (orbitDom hα hβ hβ₁ hu₀ t)) hy
    rw [← hop, ← hy1, hy2]
  set a : ℝ := x / 2
  set b : ℝ := (x + 1) / 2
  have ha0 : 0 < a := by dsimp only [a]; linarith [hx.1]
  have hax : a < x := by dsimp only [a]; linarith [hx.1]
  have hxb : x < b := by dsimp only [b]; linarith [hx.2]
  have hb1 : b < 1 := by dsimp only [b]; linarith [hx.2]
  have hv_ab : ContinuousOn v (Icc a b) := hv_cont.mono (Icc_subset_Icc ha0.le hb1.le)
  have hint_v : IntervalIntegrable v volume a x :=
    (hv_ab.mono (Icc_subset_Icc le_rfl hxb.le)).intervalIntegrable_of_Icc hax.le
  have hmeas_v : StronglyMeasurableAtFilter v (𝓝 x) volume :=
    (hv_ab.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x ⟨hax, hxb⟩
  have hderiv_int : HasDerivAt (fun y ↦ g a + ∫ s in a..y, v s) (v x) x :=
    (intervalIntegral.integral_hasDerivAt_right hint_v hmeas_v
      (hv_ab.continuousAt (Icc_mem_nhds hax hxb))).const_add (g a)
  refine hderiv_int.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hax hxb] with y hy
  have hsub := (hg_ac.mono (by
    rw [uIcc_of_le hy.1.le, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc ha0.le (hy.2.le.trans hb1.le))).integral_deriv_eq_sub
  have hcongr : ∫ s in a..y, deriv g s = ∫ s in a..y, v s := by
    rw [intervalIntegral.integral_of_le hy.1.le, intervalIntegral.integral_of_le hy.1.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo ha0.le (hy.2.le.trans hb1.le)) hae)
  linarith

private lemma classicalOrbitRep_contDiffOn_three {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α)
    (hβ : 0 ≤ β₀ * β₁) (hβ₁ : β₁ ≠ 0) {u₀ : L2Unit}
    (hu₀ : u₀ ∈ (degenerateRobinPMap α β₀ β₁ hα).domainPow 2) (t : ℝ) :
    ContDiffOn ℝ 3 (classicalOrbitRep hα hβ hβ₁ hu₀ t) (Ioo (0 : ℝ) 1) := by
  have hrpow : ∀ n : ℕ, ContDiffOn ℝ n (fun x : ℝ ↦ x ^ (-α)) (Ioo (0 : ℝ) 1) := fun n x hx ↦
    (Real.contDiffAt_rpow_const_of_ne hx.1.ne').contDiffWithinAt
  have hv_cd1 : ContDiffOn ℝ 1 (canonRep hα (orbitDerivDom hα hβ hβ₁ hu₀ t)) (Ioo 0 1) :=
    contDiffOn_succ_of_hasDerivAt_Ioo (n := 0) (fun x hx ↦
      hasDerivAt_of_memH2Alpha_Ioo hα (canonRep_mem hα _).1
        (canonFlux_continuousOn hα _) (canonFlux_eq hα _) hx)
      ((hrpow 0).mul (contDiffOn_zero.mpr
        ((canonFlux_continuousOn hα _).mono Ioo_subset_Icc_self)))
  have hg_cd2 : ContDiffOn ℝ 2 (canonFlux hα (orbitDom hα hβ hβ₁ hu₀ t)) (Ioo 0 1) :=
    contDiffOn_succ_of_hasDerivAt_Ioo (n := 1)
      (fun x hx ↦ canonFlux_orbitDom_hasDerivAt_space hα hβ hβ₁ hu₀ t hx) hv_cd1
  exact contDiffOn_succ_of_hasDerivAt_Ioo (n := 2)
    (fun x hx ↦ classicalOrbitRep_hasDerivAt_space hα hβ hβ₁ hu₀ t hx)
    ((hrpow 2).mul hg_cd2)

private lemma classicalOrbitRep_tendsto_deriv_one {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α)
    (hβ : 0 ≤ β₀ * β₁) (hβ₁ : β₁ ≠ 0) {u₀ : L2Unit}
    (hu₀ : u₀ ∈ (degenerateRobinPMap α β₀ β₁ hα).domainPow 2) (t : ℝ) :
    ∃ m : ℝ, Tendsto (deriv (classicalOrbitRep hα hβ hβ₁ hu₀ t))
      (nhdsWithin 1 (Iio 1)) (nhds m) := by
  refine ⟨canonFlux hα (orbitDom hα hβ hβ₁ hu₀ t) 1, ?_⟩
  have h1 : Tendsto (fun x : ℝ ↦ x ^ (-α)) (𝓝[<] 1) (𝓝 1) := by
    have hc := (Real.continuousAt_rpow_const (1 : ℝ) (-α) (Or.inl one_ne_zero)).tendsto
    rw [Real.one_rpow] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (canonFlux hα (orbitDom hα hβ hβ₁ hu₀ t)) (𝓝[<] 1)
      (𝓝 (canonFlux hα (orbitDom hα hβ hβ₁ hu₀ t) 1)) := by
    have hcont := (canonFlux_continuousOn hα (orbitDom hα hβ hβ₁ hu₀ t)).continuousWithinAt
      ⟨zero_le_one, le_rfl⟩
    have hnhds : 𝓝[Ioo (0 : ℝ) 1] (1 : ℝ) = 𝓝[<] 1 :=
      nhdsWithin_eq_nhdsWithin' (Ioi_mem_nhds zero_lt_one)
        (by ext x; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.2, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h2, h1⟩, h2⟩⟩)
    exact hcont.tendsto.mono_left (hnhds ▸ nhdsWithin_mono 1 Ioo_subset_Icc_self)
  have hmul := h1.mul h2
  rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
  exact ((classicalOrbitRep_hasDerivAt_space hα hβ hβ₁ hu₀ t hx).deriv).symm

private lemma classicalOrbitRep_tendsto_zero_weight {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α)
    (hβ : 0 ≤ β₀ * β₁) (hβ₁ : β₁ ≠ 0) {u₀ : L2Unit}
    (hu₀ : u₀ ∈ (degenerateRobinPMap α β₀ β₁ hα).domainPow 2)
    (t : ℝ) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x ↦ x ^ p * classicalOrbitRep hα hβ hβ₁ hu₀ t x ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ x ^ p) (𝓝[>] 0) (𝓝 0) := by
    have hc := ((Real.continuous_rpow_const hp.le).continuousAt (x := (0 : ℝ))).tendsto
    rw [Real.zero_rpow hp.ne'] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun x ↦ classicalOrbitRep hα hβ hβ₁ hu₀ t x ^ 2) (𝓝[>] 0)
      (𝓝 (classicalOrbitRep hα hβ hβ₁ hu₀ t 0 ^ 2)) := by
    have hcont := (canonRep_continuousOn hα (orbitDom hα hβ hβ₁ hu₀ t)).continuousWithinAt
      ⟨le_rfl, zero_le_one⟩
    have hnhds : 𝓝[Ioo (0 : ℝ) 1] (0 : ℝ) = 𝓝[>] 0 :=
      nhdsWithin_eq_nhdsWithin' (Iio_mem_nhds zero_lt_one) (by ext x; simp [and_comm])
    exact (hcont.tendsto.mono_left (hnhds ▸ nhdsWithin_mono 0 Ioo_subset_Icc_self)).pow 2
  simpa [zero_mul] using h1.mul h2

private lemma classicalOrbitRep_energy_hasDerivAt {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α)
    (hβ : 0 ≤ β₀ * β₁) (hβ₁ : β₁ ≠ 0) {u₀ : L2Unit}
    (hu₀ : u₀ ∈ (degenerateRobinPMap α β₀ β₁ hα).domainPow 2)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ ‖(degenerateRobinSemigroup hα hβ hβ₁).realOperator s u₀‖ ^ 2)
      (2 * ∫ x in (0 : ℝ)..1,
        deriv (fun s ↦ classicalOrbitRep hα hβ hβ₁ hu₀ s x) t *
          classicalOrbitRep hα hβ hβ₁ hu₀ t x) t := by
  let S := degenerateRobinSemigroup hα hβ hβ₁
  let u0Dom : (degenerateRobinPMap α β₀ β₁ hα).domain :=
    ⟨u₀, mem_domain_of_mem_domainPow_two hu₀⟩
  have hd := degenerateRobinSemigroup_hasDerivAt hα hβ hβ₁ u0Dom ht
  have hfun : (fun s ↦ ‖S.realOperator s u₀‖ ^ 2) =
      fun s ↦ ⟪S.realOperator s u₀, S.realOperator s u₀⟫_ℝ :=
    funext fun s ↦ (real_inner_self_eq_norm_sq _).symm
  rw [hfun]
  refine (hd.inner ℝ hd).congr_deriv ?_
  have hsym : ⟪S.realOperator t u₀, S.realOperator t (degenerateRobinPMap α β₀ β₁ hα u0Dom)⟫_ℝ +
      ⟪S.realOperator t (degenerateRobinPMap α β₀ β₁ hα u0Dom), S.realOperator t u₀⟫_ℝ =
      2 * ⟪(orbitDerivDom hα hβ hβ₁ hu₀ t : L2Unit),
        (orbitDom hα hβ hβ₁ hu₀ t : L2Unit)⟫_ℝ := by
    change ⟪(orbitDom hα hβ hβ₁ hu₀ t : L2Unit),
        (orbitDerivDom hα hβ hβ₁ hu₀ t : L2Unit)⟫_ℝ +
      ⟪(orbitDerivDom hα hβ hβ₁ hu₀ t : L2Unit),
        (orbitDom hα hβ hβ₁ hu₀ t : L2Unit)⟫_ℝ = _
    rw [real_inner_comm (orbitDom hα hβ hβ₁ hu₀ t : L2Unit)]; ring
  rw [hsym, inner_L2Unit_eq_intervalIntegral]
  congr 1
  rw [intervalIntegral_zero_one_eq_Ioo, intervalIntegral_zero_one_eq_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [canonRep_ae_eq hα (orbitDerivDom hα hβ hβ₁ hu₀ t),
    canonRep_ae_eq hα (orbitDom hα hβ hβ₁ hu₀ t),
    ae_restrict_mem measurableSet_Ioo] with x hv hu hx
  rw [hv, hu, (classicalOrbitRep_hasDerivAt_time hα hβ hβ₁ hu₀ ht (Ioo_subset_Icc_self hx)).deriv]
  rfl

/-! ### Carleman Weight Definitions, Derivatives, and Uniform Bounds -/

private def carlemanPhi (α T s h r x : ℝ) : ℝ :=
  s * (-(1 / (2 * (2 - α) ^ 2)) * x ^ (2 - α) / (T - r + h))

private def carlemanHalfW (α T s h r x : ℝ) : ℝ :=
  Real.exp (carlemanPhi α T s h r x / 2)

private def carlemanC (α T s h r : ℝ) : ℝ :=
  -(s / (2 * (2 - α) * (T - r + h)))

private def carlemanPot (α T s h r x : ℝ) : ℝ :=
  (1 / 2) * (s * (-(1 / (2 * (2 - α) ^ 2)) * x ^ (2 - α)) / (T - r + h) ^ 2) +
    (1 / 4) * x ^ α * (s * (-(1 / (2 * (2 - α))) * x ^ (1 - α)) / (T - r + h)) ^ 2

private def carlemanPhiDerivR (α T s h r x : ℝ) : ℝ :=
  s * (-(1 / (2 * (2 - α) ^ 2)) * x ^ (2 - α) / (T - r + h) ^ 2)

private def carlemanCDerivR (α T s h r : ℝ) : ℝ :=
  -(s / (2 * (2 - α) * (T - r + h) ^ 2))

private def carlemanPotDerivR (α T s h r x : ℝ) : ℝ :=
  (1 / 2) * (2 * (s * (-(1 / (2 * (2 - α) ^ 2)) * x ^ (2 - α))) / (T - r + h) ^ 3) +
    (1 / 4) * x ^ α *
      (2 * (s * (-(1 / (2 * (2 - α))) * x ^ (1 - α))) ^ 2 / (T - r + h) ^ 3)

private lemma carlemanDenom_ge {T h r : ℝ} (hr : r ∈ Icc 0 T) : h ≤ T - r + h := by
  linarith [hr.2]

private lemma carlemanDenom_pos {T h r : ℝ} (hh : h ∈ Ioc (0 : ℝ) 1) (hr : r ∈ Icc 0 T) :
    0 < T - r + h :=
  lt_of_lt_of_le hh.1 (carlemanDenom_ge hr)

private lemma carlemanPhi_nonpos {α T s h r x : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hh : h ∈ Ioc (0 : ℝ) 1) (hr : r ∈ Icc 0 T) (hx : x ∈ Ioo (0 : ℝ) 1) :
    carlemanPhi α T s h r x ≤ 0 := by
  dsimp only [carlemanPhi]
  have hd : 0 < T - r + h := carlemanDenom_pos hh hr
  have h1 : 0 ≤ (1 / (2 * (2 - α) ^ 2)) * x ^ (2 - α) / (T - r + h) :=
    div_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hx.1.le _)) hd.le
  have h2 : -(1 / (2 * (2 - α) ^ 2)) * x ^ (2 - α) / (T - r + h) =
      -((1 / (2 * (2 - α) ^ 2)) * x ^ (2 - α) / (T - r + h)) := by ring
  rw [h2, mul_neg]
  exact neg_nonpos.mpr (mul_nonneg hs.1.le h1)

private lemma carlemanExp_abs_le {α T s h r x : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hh : h ∈ Ioc (0 : ℝ) 1) (hr : r ∈ Icc 0 T) (hx : x ∈ Ioo (0 : ℝ) 1) :
    |Real.exp (carlemanPhi α T s h r x)| ≤ 1 := by
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (carlemanPhi_nonpos hs hh hr hx)

private lemma carlemanHalfW_abs_le {α T s h r x : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hh : h ∈ Ioc (0 : ℝ) 1) (hr : r ∈ Icc 0 T) (hx : x ∈ Ioo (0 : ℝ) 1) :
    |carlemanHalfW α T s h r x| ≤ 1 := by
  dsimp only [carlemanHalfW]
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (carlemanPhi_nonpos hs hh hr hx) (by norm_num))

private lemma carlemanC_abs_le {α T s h r : ℝ} (hα : IsDegeneracyRate α)
    (hs : s ∈ Ioo (0 : ℝ) 1) (hh : h ∈ Ioc (0 : ℝ) 1) (hr : r ∈ Icc 0 T) :
    |carlemanC α T s h r| ≤ 1 / (2 * (2 - α) * h) := by
  have h2α : 0 < 2 - α := by linarith [hα.2]
  have hh0 : 0 < h := hh.1
  have hden_pos : 0 < T - r + h := carlemanDenom_pos hh hr
  dsimp only [carlemanC]
  rw [abs_neg, abs_div, abs_of_pos hs.1, abs_of_pos (by positivity)]
  exact div_le_div₀ zero_le_one hs.2.le (by positivity)
    (mul_le_mul_of_nonneg_left (carlemanDenom_ge hr) (by positivity))

private lemma carlemanCDerivR_abs_le {α T s h r : ℝ} (hα : IsDegeneracyRate α)
    (hs : s ∈ Ioo (0 : ℝ) 1) (hh : h ∈ Ioc (0 : ℝ) 1) (hr : r ∈ Icc 0 T) :
    |carlemanCDerivR α T s h r| ≤ 1 / (2 * (2 - α) * h ^ 2) := by
  have h2α : 0 < 2 - α := by linarith [hα.2]
  have hh0 : 0 < h := hh.1
  have hden_pos : 0 < T - r + h := carlemanDenom_pos hh hr
  dsimp only [carlemanCDerivR]
  rw [abs_neg, abs_div, abs_of_pos hs.1, abs_of_pos (by positivity)]
  exact div_le_div₀ zero_le_one hs.2.le (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh0.le (carlemanDenom_ge hr) 2) (by positivity))

private lemma carlemanPhiDerivR_abs_le {α T s h r x : ℝ} (hα : IsDegeneracyRate α)
    (hs : s ∈ Ioo (0 : ℝ) 1) (hh : h ∈ Ioc (0 : ℝ) 1) (hr : r ∈ Icc 0 T)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    |carlemanPhiDerivR α T s h r x| ≤ 1 * ((1 / (2 * (2 - α) ^ 2) * 1) / h ^ 2) := by
  have h2α : 0 < 2 - α := by linarith [hα.2]
  dsimp only [carlemanPhiDerivR]
  refine abs_mul_le_mul (by rw [abs_of_pos hs.1]; exact hs.2.le)
    (abs_div_pow_le (abs_mul_le_mul ?_ (abs_rpow_le_one h2α.le hx)) hh.1 (carlemanDenom_ge hr))
  rw [abs_neg, abs_of_pos (by positivity)]

private lemma carlemanPot_abs_le {α T s h r x : ℝ} (hα : IsDegeneracyRate α)
    (hs : s ∈ Ioo (0 : ℝ) 1) (hh : h ∈ Ioc (0 : ℝ) 1) (hr : r ∈ Icc 0 T)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    |carlemanPot α T s h r x| ≤
      (1 / 2) * ((1 * (1 / (2 * (2 - α) ^ 2) * 1)) / h ^ 2) +
        ((1 / 4) * 1) * ((1 * (1 / (2 * (2 - α)) * 1)) / h ^ 1) ^ 2 := by
  have h2α : 0 < 2 - α := by linarith [hα.2]
  have hs1 : |s| ≤ 1 := by rw [abs_of_pos hs.1]; exact hs.2.le
  dsimp only [carlemanPot]
  refine abs_add_le_add
    (abs_mul_le_mul (by norm_num) (abs_div_pow_le (abs_mul_le_mul hs1 (abs_mul_le_mul
      (by rw [abs_neg, abs_of_pos (by positivity)]) (abs_rpow_le_one h2α.le hx)))
      hh.1 (carlemanDenom_ge hr)))
    (abs_mul_le_mul (abs_mul_le_mul (by norm_num) (abs_rpow_le_one hα.1.le hx))
      (abs_pow_two_le ?_))
  simpa only [pow_one] using abs_div_pow_le (n := 1) (abs_mul_le_mul hs1 (abs_mul_le_mul
    (by rw [abs_neg, abs_of_pos (by positivity)]) (abs_rpow_le_one (by linarith [hα.2]) hx)))
    hh.1 (carlemanDenom_ge hr)

private lemma carlemanPotDerivR_abs_le {α T s h r x : ℝ} (hα : IsDegeneracyRate α)
    (hs : s ∈ Ioo (0 : ℝ) 1) (hh : h ∈ Ioc (0 : ℝ) 1) (hr : r ∈ Icc 0 T)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    |carlemanPotDerivR α T s h r x| ≤
      (1 / 2) * ((2 * (1 * (1 / (2 * (2 - α) ^ 2) * 1))) / h ^ 3) +
        ((1 / 4) * 1) * ((2 * (1 * (1 / (2 * (2 - α)) * 1)) ^ 2) / h ^ 3) := by
  have h2α : 0 < 2 - α := by linarith [hα.2]
  have hs1 : |s| ≤ 1 := by rw [abs_of_pos hs.1]; exact hs.2.le
  dsimp only [carlemanPotDerivR]
  refine abs_add_le_add
    (abs_mul_le_mul (by norm_num) (abs_div_pow_le (abs_mul_le_mul (by norm_num)
      (abs_mul_le_mul hs1 (abs_mul_le_mul (by rw [abs_neg, abs_of_pos (by positivity)])
        (abs_rpow_le_one h2α.le hx)))) hh.1 (carlemanDenom_ge hr)))
    (abs_mul_le_mul (abs_mul_le_mul (by norm_num) (abs_rpow_le_one hα.1.le hx))
      (abs_div_pow_le (abs_mul_le_mul (by norm_num) (abs_pow_two_le (abs_mul_le_mul hs1
        (abs_mul_le_mul (by rw [abs_neg, abs_of_pos (by positivity)])
          (abs_rpow_le_one (by linarith [hα.2]) hx))))) hh.1 (carlemanDenom_ge hr)))

private lemma carlemanPhi_hasDerivAt_space {α T s h r x : ℝ} (hα : IsDegeneracyRate α)
    (hx : 0 < x) :
    HasDerivAt (fun y ↦ carlemanPhi α T s h r y) (carlemanC α T s h r * x ^ (1 - α)) x := by
  have h2α : 2 - α ≠ 0 := by linarith [hα.2]
  have hmul := ((Real.hasDerivAt_rpow_const (p := 2 - α) (Or.inl hx.ne')).const_mul
    (-(1 / (2 * (2 - α) ^ 2)))).div_const (T - r + h) |>.const_mul s
  refine hmul.congr_deriv ?_
  dsimp only [carlemanC]; rw [show 2 - α - 1 = 1 - α by ring]; field_simp [h2α]

private lemma carlemanPhi_hasDerivAt_time {α T s h r x : ℝ} (hden : T - r + h ≠ 0) :
    HasDerivAt (fun y ↦ carlemanPhi α T s h y x) (carlemanPhiDerivR α T s h r x) r := by
  have hlin : HasDerivAt (fun y ↦ T - y + h) (-1) r := by
    simpa using ((hasDerivAt_const r T).sub (hasDerivAt_id r)).add_const h
  have hdiv := ((hasDerivAt_const r (-(1 / (2 * (2 - α) ^ 2)) * x ^ (2 - α))).div
    hlin hden).const_mul s
  refine hdiv.congr_deriv ?_
  dsimp only [carlemanPhiDerivR]; ring

private lemma carlemanC_hasDerivAt_time {α T s h r : ℝ} (hα : IsDegeneracyRate α)
    (hden : T - r + h ≠ 0) :
    HasDerivAt (fun y ↦ carlemanC α T s h y) (carlemanCDerivR α T s h r) r := by
  have h2α : 2 - α ≠ 0 := by linarith [hα.2]
  have hlin : HasDerivAt (fun y ↦ 2 * (2 - α) * (T - y + h)) (-(2 * (2 - α))) r := by
    have h1 : HasDerivAt (fun y ↦ T - y + h) (-1) r := by
      simpa using ((hasDerivAt_const r T).sub (hasDerivAt_id r)).add_const h
    simpa using h1.const_mul (2 * (2 - α))
  have hdiv := ((hasDerivAt_const r s).div hlin
    (mul_ne_zero (mul_ne_zero two_ne_zero h2α) hden)).neg
  refine hdiv.congr_deriv ?_
  dsimp only [carlemanCDerivR]; field_simp [h2α, hden]; ring

private lemma carlemanPot_hasDerivAt_time {α T s h r x : ℝ} (hden : T - r + h ≠ 0) :
    HasDerivAt (fun y ↦ carlemanPot α T s h y x) (carlemanPotDerivR α T s h r x) r := by
  let a : ℝ := s * (-(1 / (2 * (2 - α) ^ 2)) * x ^ (2 - α))
  let b : ℝ := s * (-(1 / (2 * (2 - α))) * x ^ (1 - α))
  have hlin : HasDerivAt (fun y ↦ T - y + h) (-1) r := by
    simpa using ((hasDerivAt_const r T).sub (hasDerivAt_id r)).add_const h
  have hsq : HasDerivAt (fun y ↦ (T - y + h) ^ 2) (-2 * (T - r + h)) r :=
    (hlin.fun_pow 2).congr_deriv (by ring)
  have hd1 := ((hasDerivAt_const r a).div hsq (pow_ne_zero 2 hden)).const_mul (1 / 2)
  have hd2 := (((hasDerivAt_const r b).div hlin hden).fun_pow 2).const_mul ((1 / 4) * x ^ α)
  refine (hd1.add hd2).congr_deriv ?_
  change (1 / 2) * ((0 * (T - r + h) ^ 2 - a * (-2 * (T - r + h))) / ((T - r + h) ^ 2) ^ 2) +
    (1 / 4) * x ^ α * ((2 : ℕ) * (b / (T - r + h)) ^ (2 - 1) *
      ((0 * (T - r + h) - b * (-1)) / (T - r + h) ^ 2)) =
    (1 / 2) * (2 * a / (T - r + h) ^ 3) + (1 / 4) * x ^ α * (2 * b ^ 2 / (T - r + h) ^ 3)
  push_cast; field_simp [hden]; ring

private lemma carlemanHalfW_cont_x {α T s h r : ℝ} (hα : IsDegeneracyRate α) :
    ContinuousOn (fun x ↦ carlemanHalfW α T s h r x) (Ioo (0 : ℝ) 1) :=
  Real.continuous_exp.comp_continuousOn
    ((continuousOn_const.mul ((continuousOn_const.mul
      (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith [hα.2])).continuousOn).div_const _))
      |>.div_const _)

private lemma carlemanPot_cont_x {α T s h r : ℝ} (hα : IsDegeneracyRate α) :
    ContinuousOn (fun x ↦ carlemanPot α T s h r x) (Ioo (0 : ℝ) 1) := by
  have hp1 : ContinuousOn (fun x : ℝ ↦ x ^ (1 - α)) (Ioo 0 1) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith [hα.2])).continuousOn
  have hp2 : ContinuousOn (fun x : ℝ ↦ x ^ (2 - α)) (Ioo 0 1) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith [hα.2])).continuousOn
  have hpa : ContinuousOn (fun x : ℝ ↦ x ^ α) (Ioo 0 1) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr hα.1.le).continuousOn
  exact (continuousOn_const.mul ((continuousOn_const.mul
    (continuousOn_const.mul hp2)).div_const _)).add
    ((continuousOn_const.mul hpa).mul
      (((continuousOn_const.mul (continuousOn_const.mul hp1)).div_const _).pow 2))

private def carlemanFluxW {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α) (hβ : 0 ≤ β₀ * β₁)
    (hβ₁ : β₁ ≠ 0) {u₀ : L2Unit}
    (hu₀ : u₀ ∈ (degenerateRobinPMap α β₀ β₁ hα).domainPow 2) (T s h r x : ℝ) : ℝ :=
  carlemanHalfW α T s h r x *
    ((carlemanC α T s h r / 2) * x * classicalOrbitRep hα hβ hβ₁ hu₀ r x +
      canonFlux hα (orbitDom hα hβ hβ₁ hu₀ r) x)

private lemma carlemanWeighted_hasDerivAt_space {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α)
    (hβ : 0 ≤ β₀ * β₁) (hβ₁ : β₁ ≠ 0) {u₀ : L2Unit}
    (hu₀ : u₀ ∈ (degenerateRobinPMap α β₀ β₁ hα).domainPow 2)
    (T s h r : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y ↦ carlemanHalfW α T s h r y * classicalOrbitRep hα hβ hβ₁ hu₀ r y)
      (x ^ (-α) * carlemanFluxW hα hβ hβ₁ hu₀ T s h r x) x := by
  have hd_w := ((carlemanPhi_hasDerivAt_space (T := T) (s := s) (h := h) (r := r) hα
    hx.1).div_const 2).exp
  refine (hd_w.mul (classicalOrbitRep_hasDerivAt_space hα hβ hβ₁ hu₀ r hx)).congr_deriv ?_
  dsimp only [carlemanFluxW, carlemanHalfW]; rw [rpow_one_sub_eq_mul_neg hx.1]; ring

private lemma carlemanOp_eq {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α) (hβ : 0 ≤ β₀ * β₁)
    (hβ₁ : β₁ ≠ 0) {u₀ : L2Unit}
    (hu₀ : u₀ ∈ (degenerateRobinPMap α β₀ β₁ hα).domainPow 2)
    (T s h r : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    degenerateRobinOp α
        (fun y ↦ carlemanHalfW α T s h r y * classicalOrbitRep hα hβ hβ₁ hu₀ r y) x =
      carlemanHalfW α T s h r x * (carlemanC α T s h r * x ^ (1 - α) / 2) *
        ((carlemanC α T s h r / 2) * x * classicalOrbitRep hα hβ hβ₁ hu₀ r x +
          canonFlux hα (orbitDom hα hβ hβ₁ hu₀ r) x) +
      carlemanHalfW α T s h r x *
        ((carlemanC α T s h r / 2) * classicalOrbitRep hα hβ hβ₁ hu₀ r x +
          (carlemanC α T s h r / 2) * x ^ (1 - α) *
            canonFlux hα (orbitDom hα hβ hβ₁ hu₀ r) x +
          canonRep hα (orbitDerivDom hα hβ hβ₁ hu₀ r) x) := by
  have hflux_eq : ∀ y ∈ Ioo (0 : ℝ) 1, carlemanFluxW hα hβ hβ₁ hu₀ T s h r y =
      y ^ α * deriv (fun z ↦ carlemanHalfW α T s h r z *
        classicalOrbitRep hα hβ hβ₁ hu₀ r z) y := fun y hy ↦ by
    rw [(carlemanWeighted_hasDerivAt_space hα hβ hβ₁ hu₀ T s h r hy).deriv,
      ← mul_assoc, rpow_alpha_mul_neg hy.1, one_mul]
  rw [degenerateRobinOp_eq_deriv_of_eqOn hflux_eq hx]
  have hd_w : HasDerivAt (fun y ↦ carlemanHalfW α T s h r y)
      (carlemanHalfW α T s h r x * (carlemanC α T s h r * x ^ (1 - α) / 2)) x :=
    ((carlemanPhi_hasDerivAt_space (T := T) (s := s) (h := h) (r := r) hα
      hx.1).div_const 2).exp
  have hd_xu : HasDerivAt (fun y ↦ (carlemanC α T s h r / 2) * y *
      classicalOrbitRep hα hβ hβ₁ hu₀ r y)
      ((carlemanC α T s h r / 2) * classicalOrbitRep hα hβ hβ₁ hu₀ r x +
        (carlemanC α T s h r / 2) * x ^ (1 - α) *
          canonFlux hα (orbitDom hα hβ hβ₁ hu₀ r) x) x := by
    have h1 := ((hasDerivAt_id x).const_mul (carlemanC α T s h r / 2)).mul
      (classicalOrbitRep_hasDerivAt_space hα hβ hβ₁ hu₀ r hx)
    refine h1.congr_deriv ?_
    dsimp only [id_eq]; rw [rpow_one_sub_eq_mul_neg hx.1]; ring
  exact (hd_w.mul (hd_xu.add (canonFlux_orbitDom_hasDerivAt_space hα hβ hβ₁ hu₀ r hx))).deriv

/-! ### Carleman Integral Continuity and Differentiation Under the Integral Sign -/

private lemma carleman_continuousOn_one {α β₀ β₁ T s h : ℝ} (hα : IsDegeneracyRate α)
    (hβ : 0 ≤ β₀ * β₁) (hβ₁ : β₁ ≠ 0) (hs : s ∈ Ioo (0 : ℝ) 1) (hh : h ∈ Ioc (0 : ℝ) 1)
    {u₀ : L2Unit} (hu₀ : u₀ ∈ (degenerateRobinPMap α β₀ β₁ hα).domainPow 2) :
    ContinuousOn (fun r ↦ ∫ x in (0 : ℝ)..1,
      Real.exp (carlemanPhi α T s h r x) * classicalOrbitRep hα hβ hβ₁ hu₀ r x ^ 2)
      (Icc 0 T) := by
  obtain ⟨M, _, hM⟩ := exists_orbit_uniform_bounds hα hβ hβ₁ hu₀
  refine continuousOn_intervalIntegral_zero_one (bound := fun _ ↦ 1 * M ^ 2) ?_ ?_
    (integrableOn_const_Ioo _) ?_
  · intro r _
    have hphi_x : ContinuousOn (fun x ↦ carlemanPhi α T s h r x) (Ioo 0 1) :=
      continuousOn_const.mul ((continuousOn_const.mul
        (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith [hα.2])).continuousOn).div_const _)
    exact (Real.continuous_exp.comp_continuousOn hphi_x).mul
      (((canonRep_continuousOn hα _).mono Ioo_subset_Icc_self).pow 2)
  · intro r hr x hx
    exact abs_mul_le_mul (carlemanExp_abs_le hs hh hr hx)
      (abs_pow_two_le (hM r x (Ioo_subset_Icc_self hx)).1)
  · intro x hx
    have hphi_r : ContinuousOn (fun r ↦ carlemanPhi α T s h r x) (Icc 0 T) :=
      continuousOn_const.mul (continuousOn_const.div
        ((continuousOn_const.sub continuousOn_id).add continuousOn_const)
        fun r hr ↦ (carlemanDenom_pos hh hr).ne')
    exact (Real.continuous_exp.comp_continuousOn hphi_r).mul
      ((classicalOrbitRep_continuous_time hα hβ hβ₁ hu₀
        (Ioo_subset_Icc_self hx)).continuousOn.pow 2)

private lemma carleman_continuousOn_two {α β₀ β₁ T s h : ℝ} (hα : IsDegeneracyRate α)
    (hβ : 0 ≤ β₀ * β₁) (hβ₁ : β₁ ≠ 0) (hs : s ∈ Ioo (0 : ℝ) 1) (hh : h ∈ Ioc (0 : ℝ) 1)
    {u₀ : L2Unit} (hu₀ : u₀ ∈ (degenerateRobinPMap α β₀ β₁ hα).domainPow 2) :
    ContinuousOn (fun r ↦ ∫ x in (0 : ℝ)..1,
      (-(degenerateRobinOp α
          (fun y ↦ carlemanHalfW α T s h r y * classicalOrbitRep hα hβ hβ₁ hu₀ r y) x +
        carlemanPot α T s h r x *
          (carlemanHalfW α T s h r x * classicalOrbitRep hα hβ hβ₁ hu₀ r x))) *
      (carlemanHalfW α T s h r x * classicalOrbitRep hα hβ hβ₁ hu₀ r x)) (Icc 0 T) := by
  obtain ⟨M, _, hM⟩ := exists_orbit_uniform_bounds hα hβ hβ₁ hu₀
  have h2α : 0 < 2 - α := by linarith [hα.2]
  let K : ℝ := 1 / (2 * (2 - α) * h)
  let P : ℝ := (1 / 2) * ((1 * (1 / (2 * (2 - α) ^ 2) * 1)) / h ^ 2) +
    ((1 / 4) * 1) * ((1 * (1 / (2 * (2 - α)) * 1)) / h ^ 1) ^ 2
  let G : ℝ → ℝ → ℝ := fun r x ↦
    (-(carlemanHalfW α T s h r x * (carlemanC α T s h r * x ^ (1 - α) / 2) *
          ((carlemanC α T s h r / 2) * x * classicalOrbitRep hα hβ hβ₁ hu₀ r x +
            canonFlux hα (orbitDom hα hβ hβ₁ hu₀ r) x) +
        carlemanHalfW α T s h r x *
          ((carlemanC α T s h r / 2) * classicalOrbitRep hα hβ hβ₁ hu₀ r x +
            (carlemanC α T s h r / 2) * x ^ (1 - α) *
              canonFlux hα (orbitDom hα hβ hβ₁ hu₀ r) x +
            canonRep hα (orbitDerivDom hα hβ hβ₁ hu₀ r) x) +
        carlemanPot α T s h r x *
          (carlemanHalfW α T s h r x * classicalOrbitRep hα hβ hβ₁ hu₀ r x))) *
      (carlemanHalfW α T s h r x * classicalOrbitRep hα hβ hβ₁ hu₀ r x)
  have hcongr : EqOn (fun r ↦ ∫ x in (0 : ℝ)..1,
      (-(degenerateRobinOp α
          (fun y ↦ carlemanHalfW α T s h r y * classicalOrbitRep hα hβ hβ₁ hu₀ r y) x +
        carlemanPot α T s h r x *
          (carlemanHalfW α T s h r x * classicalOrbitRep hα hβ hβ₁ hu₀ r x))) *
      (carlemanHalfW α T s h r x * classicalOrbitRep hα hβ hβ₁ hu₀ r x))
      (fun r ↦ ∫ x in (0 : ℝ)..1, G r x) (Icc 0 T) := fun r _ ↦
    intervalIntegral.integral_congr_uIoo (by
      rw [uIoo_of_le zero_le_one]; intro x hx; dsimp only [G]
      rw [carlemanOp_eq hα hβ hβ₁ hu₀ T s h r hx])
  refine (continuousOn_intervalIntegral_zero_one (F := G)
    (bound := fun _ ↦
      (1 * (K * 1 / 2) * (K / 2 * 1 * M + M) +
        1 * (K / 2 * M + K / 2 * 1 * M + M) + P * (1 * M)) * (1 * M))
    ?_ ?_ (integrableOn_const_Ioo _) ?_).congr hcongr
  · intro r _
    have hhw := carlemanHalfW_cont_x (T := T) (s := s) (h := h) (r := r) hα
    have hp1 : ContinuousOn (fun x : ℝ ↦ x ^ (1 - α)) (Ioo 0 1) :=
      (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith [hα.2])).continuousOn
    have hpot := carlemanPot_cont_x (T := T) (s := s) (h := h) (r := r) hα
    have hu := (canonRep_continuousOn hα (orbitDom hα hβ hβ₁ hu₀ r)).mono Ioo_subset_Icc_self
    have hv := (canonRep_continuousOn hα (orbitDerivDom hα hβ hβ₁ hu₀ r)).mono Ioo_subset_Icc_self
    have hg := (canonFlux_continuousOn hα (orbitDom hα hβ hβ₁ hu₀ r)).mono Ioo_subset_Icc_self
    dsimp only [G]
    exact (((((hhw.mul ((continuousOn_const.mul hp1).div_const _)).mul
      (((continuousOn_const.mul continuousOn_id).mul hu).add hg)).add
      (hhw.mul (((continuousOn_const.mul hu).add
        ((continuousOn_const.mul hp1).mul hg)).add hv))).add
      (hpot.mul (hhw.mul hu))).neg).mul (hhw.mul hu)
  · intro r hr x hx
    have hhw := carlemanHalfW_abs_le (α := α) (T := T) hs hh hr hx
    have hC := carlemanC_abs_le (T := T) hα hs hh hr
    have hpot := carlemanPot_abs_le (T := T) hα hs hh hr hx
    have hx01 : |x| ≤ 1 := by rw [abs_of_pos hx.1]; exact hx.2.le
    have hx1 := abs_rpow_le_one (p := 1 - α) (by linarith [hα.2]) hx
    obtain ⟨huM, hvM, hgM, _⟩ := hM r x (Ioo_subset_Icc_self hx)
    dsimp only [G]; rw [abs_mul, abs_neg, ← abs_mul]
    exact abs_mul_le_mul
      (abs_add_le_add (abs_add_le_add
        (abs_mul_le_mul (abs_mul_le_mul hhw (abs_div_two_le (abs_mul_le_mul hC hx1)))
          (abs_add_le_add (abs_mul_le_mul (abs_mul_le_mul (abs_div_two_le hC) hx01) huM) hgM))
        (abs_mul_le_mul hhw (abs_add_le_add (abs_add_le_add
          (abs_mul_le_mul (abs_div_two_le hC) huM)
          (abs_mul_le_mul (abs_mul_le_mul (abs_div_two_le hC) hx1) hgM)) hvM)))
        (abs_mul_le_mul hpot (abs_mul_le_mul hhw huM)))
      (abs_mul_le_mul hhw huM)
  · intro x hx
    have hden_ne : ∀ r ∈ Icc 0 T, T - r + h ≠ 0 := fun r hr ↦ (carlemanDenom_pos hh hr).ne'
    have hden_cont : ContinuousOn (fun r ↦ T - r + h) (Icc 0 T) :=
      (continuousOn_const.sub continuousOn_id).add continuousOn_const
    have hhw : ContinuousOn (fun r ↦ carlemanHalfW α T s h r x) (Icc 0 T) :=
      Real.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul (continuousOn_const.div hden_cont hden_ne)).div_const _)
    have hC_cont : ContinuousOn (fun r ↦ carlemanC α T s h r) (Icc 0 T) :=
      (continuousOn_const.div (continuousOn_const.mul hden_cont) fun r hr ↦
        mul_ne_zero (mul_ne_zero two_ne_zero h2α.ne') (hden_ne r hr)).neg
    have hpot : ContinuousOn (fun r ↦ carlemanPot α T s h r x) (Icc 0 T) :=
      (continuousOn_const.mul (continuousOn_const.div (hden_cont.pow 2)
        fun r hr ↦ pow_ne_zero 2 (hden_ne r hr))).add
      (continuousOn_const.mul ((continuousOn_const.div hden_cont hden_ne).pow 2))
    have hu : ContinuousOn (fun r ↦ classicalOrbitRep hα hβ hβ₁ hu₀ r x) (Icc 0 T) :=
      (classicalOrbitRep_continuous_time hα hβ hβ₁ hu₀ (Ioo_subset_Icc_self hx)).continuousOn
    have hv : ContinuousOn (fun r ↦ canonRep hα (orbitDerivDom hα hβ hβ₁ hu₀ r) x) (Icc 0 T) :=
      (orbitDerivRep_continuous_time hα hβ hβ₁ hu₀ (Ioo_subset_Icc_self hx)).continuousOn
    have hg : ContinuousOn (fun r ↦ canonFlux hα (orbitDom hα hβ hβ₁ hu₀ r) x) (Icc 0 T) :=
      (canonFlux_orbitDom_continuous_time hα hβ hβ₁ hu₀ (Ioo_subset_Icc_self hx)).continuousOn
    dsimp only [G]
    exact (((((hhw.mul ((hC_cont.mul continuousOn_const).div_const _)).mul
      (((hC_cont.div_const _).mul continuousOn_const |>.mul hu).add hg)).add
      (hhw.mul ((((hC_cont.div_const _).mul hu).add
        (((hC_cont.div_const _).mul continuousOn_const).mul hg)).add hv))).add
      (hpot.mul (hhw.mul hu))).neg).mul (hhw.mul hu)

private lemma carleman_hasDerivAt_one {α β₀ β₁ T s h t : ℝ} (hα : IsDegeneracyRate α)
    (hβ : 0 ≤ β₀ * β₁) (hβ₁ : β₁ ≠ 0) (hs : s ∈ Ioo (0 : ℝ) 1) (hh : h ∈ Ioc (0 : ℝ) 1)
    (ht : t ∈ Ioo 0 T) {u₀ : L2Unit}
    (hu₀ : u₀ ∈ (degenerateRobinPMap α β₀ β₁ hα).domainPow 2) :
    HasDerivAt (fun r ↦ ∫ x in (0 : ℝ)..1,
        Real.exp (carlemanPhi α T s h r x) * classicalOrbitRep hα hβ hβ₁ hu₀ r x ^ 2)
      (∫ x in (0 : ℝ)..1, deriv (fun r ↦
        Real.exp (carlemanPhi α T s h r x) * classicalOrbitRep hα hβ hβ₁ hu₀ r x ^ 2) t) t := by
  obtain ⟨M, _, hM⟩ := exists_orbit_uniform_bounds hα hβ hβ₁ hu₀
  have h2α : 0 < 2 - α := by linarith [hα.2]
  let Kφ : ℝ := 1 * ((1 / (2 * (2 - α) ^ 2) * 1) / h ^ 2)
  let F' : ℝ → ℝ → ℝ := fun r x ↦
    Real.exp (carlemanPhi α T s h r x) * carlemanPhiDerivR α T s h r x *
      classicalOrbitRep hα hβ hβ₁ hu₀ r x ^ 2 +
    Real.exp (carlemanPhi α T s h r x) *
      (2 * classicalOrbitRep hα hβ hβ₁ hu₀ r x *
        canonRep hα (orbitDerivDom hα hβ hβ₁ hu₀ r) x)
  have hF_cont : ∀ r : ℝ, ContinuousOn (fun x ↦ Real.exp (carlemanPhi α T s h r x) *
      classicalOrbitRep hα hβ hβ₁ hu₀ r x ^ 2) (Ioo 0 1) := fun r ↦
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul ((continuousOn_const.mul
      (continuous_id.rpow_const fun _ ↦ Or.inr h2α.le).continuousOn).div_const _))).mul
      (((canonRep_continuousOn hα _).mono Ioo_subset_Icc_self).pow 2)
  refine hasDerivAt_intervalIntegral_zero_one (F' := F')
    (bound := fun _ ↦ 1 * Kφ * M ^ 2 + 1 * (2 * M * M)) ht (fun r _ ↦ hF_cont r) ?_ ?_ ?_
    (integrableOn_const_Ioo _) ?_
  · refine (integrableOn_const_Ioo (1 * M ^ 2)).mono'
      ((hF_cont t).aestronglyMeasurable measurableSet_Ioo)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_mul_le_mul (carlemanExp_abs_le hs hh (Ioo_subset_Icc_self ht) hx)
      (abs_pow_two_le (hM t x (Ioo_subset_Icc_self hx)).1)
  · have hp2 : ContinuousOn (fun x : ℝ ↦ x ^ (2 - α)) (Ioo 0 1) :=
      (continuous_id.rpow_const fun _ ↦ Or.inr h2α.le).continuousOn
    have hexp : ContinuousOn (fun x ↦ Real.exp (carlemanPhi α T s h t x)) (Ioo 0 1) :=
      Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul ((continuousOn_const.mul hp2).div_const _))
    have hu := (canonRep_continuousOn hα (orbitDom hα hβ hβ₁ hu₀ t)).mono Ioo_subset_Icc_self
    have hv := (canonRep_continuousOn hα (orbitDerivDom hα hβ hβ₁ hu₀ t)).mono Ioo_subset_Icc_self
    dsimp only [F', carlemanPhiDerivR]
    exact ((hexp.mul (continuousOn_const.mul ((continuousOn_const.mul hp2).div_const _))).mul
      (hu.pow 2)).add (hexp.mul ((continuousOn_const.mul hu).mul hv))
  · intro x hx r hr
    have hr_icc : r ∈ Icc 0 T := Ioo_subset_Icc_self hr
    have hexp := carlemanExp_abs_le (α := α) (T := T) hs hh hr_icc hx
    obtain ⟨huM, hvM, _, _⟩ := hM r x (Ioo_subset_Icc_self hx)
    dsimp only [F']
    exact abs_add_le_add
      (abs_mul_le_mul (abs_mul_le_mul hexp (carlemanPhiDerivR_abs_le hα hs hh hr_icc hx))
        (abs_pow_two_le huM))
      (abs_mul_le_mul hexp (abs_mul_le_mul (abs_mul_le_mul (by norm_num) huM) hvM))
  · intro x hx r hr
    have hden_ne : T - r + h ≠ 0 := (carlemanDenom_pos hh (Ioo_subset_Icc_self hr)).ne'
    have hexp_d := (carlemanPhi_hasDerivAt_time (α := α) (T := T) (s := s) (h := h) (x := x)
      hden_ne).exp
    have hu_d := (classicalOrbitRep_hasDerivAt_time hα hβ hβ₁ hu₀ hr.1
      (Ioo_subset_Icc_self hx)).fun_pow 2
    refine (hexp_d.mul hu_d).congr_deriv ?_
    dsimp only [F']; ring

private lemma carleman_hasDerivAt_two {α β₀ β₁ T s h t : ℝ} (hα : IsDegeneracyRate α)
    (hβ : 0 ≤ β₀ * β₁) (hβ₁ : β₁ ≠ 0) (hs : s ∈ Ioo (0 : ℝ) 1) (hh : h ∈ Ioc (0 : ℝ) 1)
    (ht : t ∈ Ioo 0 T) {u₀ : L2Unit}
    (hu₀ : u₀ ∈ (degenerateRobinPMap α β₀ β₁ hα).domainPow 2) :
    HasDerivAt (fun r ↦ ∫ x in (0 : ℝ)..1,
        x ^ α * deriv (fun y ↦
          carlemanHalfW α T s h r y * classicalOrbitRep hα hβ hβ₁ hu₀ r y) x ^ 2)
      (∫ x in (0 : ℝ)..1, deriv (fun r ↦
        x ^ α * deriv (fun y ↦
          carlemanHalfW α T s h r y * classicalOrbitRep hα hβ hβ₁ hu₀ r y) x ^ 2) t) t := by
  obtain ⟨M, _, hM⟩ := exists_orbit_uniform_bounds hα hβ hβ₁ hu₀
  have h2α : 0 < 2 - α := by linarith [hα.2]
  let G : ℝ → ℝ → ℝ := fun r x ↦ x ^ (-α) * carlemanFluxW hα hβ hβ₁ hu₀ T s h r x ^ 2
  have hG_eq : ∀ r : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1,
      x ^ α * deriv (fun y ↦
        carlemanHalfW α T s h r y * classicalOrbitRep hα hβ hβ₁ hu₀ r y) x ^ 2 = G r x := by
    intro r x hx; dsimp only [G]
    rw [(carlemanWeighted_hasDerivAt_space hα hβ hβ₁ hu₀ T s h r hx).deriv, mul_pow]
    calc x ^ α * ((x ^ (-α)) ^ 2 * carlemanFluxW hα hβ hβ₁ hu₀ T s h r x ^ 2)
        = (x ^ α * x ^ (-α)) * x ^ (-α) * carlemanFluxW hα hβ hβ₁ hu₀ T s h r x ^ 2 := by ring
      _ = x ^ (-α) * carlemanFluxW hα hβ hβ₁ hu₀ T s h r x ^ 2 := by
          rw [rpow_alpha_mul_neg hx.1, one_mul]
  have hfun_eq : (fun r ↦ ∫ x in (0 : ℝ)..1,
      x ^ α * deriv (fun y ↦
        carlemanHalfW α T s h r y * classicalOrbitRep hα hβ hβ₁ hu₀ r y) x ^ 2) =
      fun r ↦ ∫ x in (0 : ℝ)..1, G r x :=
    funext fun r ↦ intervalIntegral.integral_congr_uIoo (by
      rw [uIoo_of_le zero_le_one]; exact fun x hx ↦ hG_eq r x hx)
  have hderiv_eq : (∫ x in (0 : ℝ)..1, deriv (fun r ↦
      x ^ α * deriv (fun y ↦
        carlemanHalfW α T s h r y * classicalOrbitRep hα hβ hβ₁ hu₀ r y) x ^ 2) t) =
      ∫ x in (0 : ℝ)..1, deriv (fun r ↦ G r x) t :=
    intervalIntegral.integral_congr_uIoo (by
      rw [uIoo_of_le zero_le_one]; intro x hx; dsimp only
      rw [show (fun r ↦ x ^ α * deriv (fun y ↦
        carlemanHalfW α T s h r y * classicalOrbitRep hα hβ hβ₁ hu₀ r y) x ^ 2) =
        fun r ↦ G r x from funext fun r ↦ hG_eq r x hx])
  rw [hfun_eq, hderiv_eq]
  let fwD : ℝ → ℝ → ℝ := fun r x ↦
    carlemanHalfW α T s h r x * (carlemanPhiDerivR α T s h r x / 2) *
      ((carlemanC α T s h r / 2) * x * classicalOrbitRep hα hβ hβ₁ hu₀ r x +
        canonFlux hα (orbitDom hα hβ hβ₁ hu₀ r) x) +
    carlemanHalfW α T s h r x *
      ((carlemanCDerivR α T s h r / 2) * x * classicalOrbitRep hα hβ hβ₁ hu₀ r x +
        (carlemanC α T s h r / 2) * x * canonRep hα (orbitDerivDom hα hβ hβ₁ hu₀ r) x +
        canonFlux hα (orbitDerivDom hα hβ hβ₁ hu₀ r) x)
  let G' : ℝ → ℝ → ℝ := fun r x ↦
    x ^ (-α) * (2 * carlemanFluxW hα hβ hβ₁ hu₀ T s h r x * fwD r x)
  let K : ℝ := 1 / (2 * (2 - α) * h)
  let K₂ : ℝ := 1 / (2 * (2 - α) * h ^ 2)
  let Kφ : ℝ := 1 * ((1 / (2 * (2 - α) ^ 2) * 1) / h ^ 2)
  let Mfw : ℝ := K / 2 * 1 * M + M
  let MfwD : ℝ := 1 * (Kφ / 2) * Mfw + 1 * (K₂ / 2 * 1 * M + K / 2 * 1 * M + M)
  have hmid_bound : ∀ r ∈ Icc 0 T, ∀ x ∈ Ioo (0 : ℝ) 1,
      |(carlemanC α T s h r / 2) * x * classicalOrbitRep hα hβ hβ₁ hu₀ r x +
        canonFlux hα (orbitDom hα hβ hβ₁ hu₀ r) x| ≤ Mfw := fun r hr x hx ↦
    abs_add_le_add (abs_mul_le_mul (abs_mul_le_mul (abs_div_two_le (carlemanC_abs_le hα hs hh hr))
      (by rw [abs_of_pos hx.1]; exact hx.2.le)) (hM r x (Ioo_subset_Icc_self hx)).1)
      (hM r x (Ioo_subset_Icc_self hx)).2.2.1
  have hfw_bound : ∀ r ∈ Icc 0 T, ∀ x ∈ Ioo (0 : ℝ) 1,
      |carlemanFluxW hα hβ hβ₁ hu₀ T s h r x| ≤ 1 * Mfw := fun r hr x hx ↦
    abs_mul_le_mul (carlemanHalfW_abs_le hs hh hr hx) (hmid_bound r hr x hx)
  have hrpow_cont : ContinuousOn (fun x : ℝ ↦ x ^ (-α)) (Ioo 0 1) := fun x hx ↦
    (Real.continuousAt_rpow_const x (-α) (Or.inl hx.1.ne')).continuousWithinAt
  have hfw_cont : ∀ r : ℝ, ContinuousOn (fun x ↦ carlemanFluxW hα hβ hβ₁ hu₀ T s h r x)
      (Ioo 0 1) := fun r ↦
    (carlemanHalfW_cont_x hα).mul (((continuousOn_const.mul continuousOn_id).mul
      ((canonRep_continuousOn hα _).mono Ioo_subset_Icc_self)).add
      ((canonFlux_continuousOn hα _).mono Ioo_subset_Icc_self))
  refine hasDerivAt_intervalIntegral_zero_one (F := G) (F' := G')
    (bound := fun x ↦ (2 * (1 * Mfw) * MfwD) * x ^ (-α)) ht
    (fun r _ ↦ hrpow_cont.mul ((hfw_cont r).pow 2)) ?_ ?_ ?_
    ((integrableOn_rpow_neg_alpha hα).const_mul _) ?_
  · refine ((integrableOn_rpow_neg_alpha hα).const_mul ((1 * Mfw) ^ 2)).mono'
      ((hrpow_cont.mul ((hfw_cont t).pow 2)).aestronglyMeasurable measurableSet_Ioo)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_)
    dsimp only [G]; rw [Real.norm_eq_abs, mul_comm ((1 * Mfw) ^ 2)]
    exact abs_mul_le_mul (by rw [abs_of_nonneg (Real.rpow_nonneg hx.1.le _)])
      (abs_pow_two_le (hfw_bound t (Ioo_subset_Icc_self ht) x hx))
  · have hp2 : ContinuousOn (fun x : ℝ ↦ x ^ (2 - α)) (Ioo 0 1) :=
      (continuous_id.rpow_const fun _ ↦ Or.inr h2α.le).continuousOn
    have hhw := carlemanHalfW_cont_x (T := T) (s := s) (h := h) (r := t) hα
    have hu := (canonRep_continuousOn hα (orbitDom hα hβ hβ₁ hu₀ t)).mono Ioo_subset_Icc_self
    have hv := (canonRep_continuousOn hα (orbitDerivDom hα hβ hβ₁ hu₀ t)).mono Ioo_subset_Icc_self
    have hg := (canonFlux_continuousOn hα (orbitDom hα hβ hβ₁ hu₀ t)).mono Ioo_subset_Icc_self
    have hgv := (canonFlux_continuousOn hα (orbitDerivDom hα hβ hβ₁ hu₀ t)).mono Ioo_subset_Icc_self
    have hfwD_cont : ContinuousOn (fwD t) (Ioo 0 1) :=
      ((hhw.mul ((continuousOn_const.mul ((continuousOn_const.mul hp2).div_const _)).div_const _))
        |>.mul (((continuousOn_const.mul continuousOn_id).mul hu).add hg)).add
      (hhw.mul ((((continuousOn_const.mul continuousOn_id).mul hu).add
        ((continuousOn_const.mul continuousOn_id).mul hv)).add hgv))
    exact hrpow_cont.mul ((continuousOn_const.mul (hfw_cont t)).mul hfwD_cont)
  · intro x hx r hr
    have hr_icc : r ∈ Icc 0 T := Ioo_subset_Icc_self hr
    have hhw := carlemanHalfW_abs_le (α := α) (T := T) hs hh hr_icc hx
    have hx01 : |x| ≤ 1 := by rw [abs_of_pos hx.1]; exact hx.2.le
    obtain ⟨huM, hvM, _, hgvM⟩ := hM r x (Ioo_subset_Icc_self hx)
    have hfwD_le : |fwD r x| ≤ MfwD :=
      abs_add_le_add
        (abs_mul_le_mul (abs_mul_le_mul hhw
          (abs_div_two_le (carlemanPhiDerivR_abs_le hα hs hh hr_icc hx)))
          (hmid_bound r hr_icc x hx))
        (abs_mul_le_mul hhw (abs_add_le_add (abs_add_le_add
          (abs_mul_le_mul (abs_mul_le_mul (abs_div_two_le (carlemanCDerivR_abs_le hα hs hh hr_icc))
            hx01) huM)
          (abs_mul_le_mul (abs_mul_le_mul (abs_div_two_le (carlemanC_abs_le hα hs hh hr_icc))
            hx01) hvM)) hgvM))
    dsimp only [G']; rw [mul_comm (2 * (1 * Mfw) * MfwD)]
    exact abs_mul_le_mul (by rw [abs_of_nonneg (Real.rpow_nonneg hx.1.le _)])
      (abs_mul_le_mul (abs_mul_le_mul (by norm_num) (hfw_bound r hr_icc x hx)) hfwD_le)
  · intro x hx r hr
    have hden_ne : T - r + h ≠ 0 := (carlemanDenom_pos hh (Ioo_subset_Icc_self hr)).ne'
    have hhw_d : HasDerivAt (fun y ↦ carlemanHalfW α T s h y x)
        (carlemanHalfW α T s h r x * (carlemanPhiDerivR α T s h r x / 2)) r :=
      ((carlemanPhi_hasDerivAt_time (α := α) (T := T) (s := s) (h := h) (x := x)
        hden_ne).div_const 2).exp
    have hC_d := (carlemanC_hasDerivAt_time (T := T) (s := s) (h := h) hα hden_ne).div_const 2
    have hu_d := classicalOrbitRep_hasDerivAt_time hα hβ hβ₁ hu₀ hr.1 (Ioo_subset_Icc_self hx)
    have hg_d := canonFlux_orbitDom_hasDerivAt_time hα hβ hβ₁ hu₀ hr.1 (Ioo_subset_Icc_self hx)
    have hfw_d : HasDerivAt (fun y ↦ carlemanFluxW hα hβ hβ₁ hu₀ T s h y x) (fwD r x) r := by
      refine (hhw_d.mul (((hC_d.mul_const x).mul hu_d).add hg_d)).congr_deriv ?_
      dsimp only [fwD, Pi.add_apply, Pi.mul_apply]
    refine ((hfw_d.fun_pow 2).const_mul (x ^ (-α))).congr_deriv ?_
    dsimp only [G']; ring

private lemma carleman_hasDerivAt_three {α β₀ β₁ T s h t : ℝ} (hα : IsDegeneracyRate α)
    (hβ : 0 ≤ β₀ * β₁) (hβ₁ : β₁ ≠ 0) (hs : s ∈ Ioo (0 : ℝ) 1) (hh : h ∈ Ioc (0 : ℝ) 1)
    (ht : t ∈ Ioo 0 T) {u₀ : L2Unit}
    (hu₀ : u₀ ∈ (degenerateRobinPMap α β₀ β₁ hα).domainPow 2) :
    HasDerivAt (fun r ↦ ∫ x in (0 : ℝ)..1,
        carlemanPot α T s h r x *
          (carlemanHalfW α T s h r x * classicalOrbitRep hα hβ hβ₁ hu₀ r x) ^ 2)
      (∫ x in (0 : ℝ)..1, deriv (fun r ↦
        carlemanPot α T s h r x *
          (carlemanHalfW α T s h r x * classicalOrbitRep hα hβ hβ₁ hu₀ r x) ^ 2) t) t := by
  obtain ⟨M, _, hM⟩ := exists_orbit_uniform_bounds hα hβ hβ₁ hu₀
  have h2α : 0 < 2 - α := by linarith [hα.2]
  let wD : ℝ → ℝ → ℝ := fun r x ↦
    carlemanHalfW α T s h r x * (carlemanPhiDerivR α T s h r x / 2) *
      classicalOrbitRep hα hβ hβ₁ hu₀ r x +
    carlemanHalfW α T s h r x * canonRep hα (orbitDerivDom hα hβ hβ₁ hu₀ r) x
  let F' : ℝ → ℝ → ℝ := fun r x ↦
    carlemanPotDerivR α T s h r x *
      (carlemanHalfW α T s h r x * classicalOrbitRep hα hβ hβ₁ hu₀ r x) ^ 2 +
    carlemanPot α T s h r x *
      (2 * (carlemanHalfW α T s h r x * classicalOrbitRep hα hβ hβ₁ hu₀ r x) * wD r x)
  let P : ℝ := (1 / 2) * ((1 * (1 / (2 * (2 - α) ^ 2) * 1)) / h ^ 2) +
    ((1 / 4) * 1) * ((1 * (1 / (2 * (2 - α)) * 1)) / h ^ 1) ^ 2
  let Pd : ℝ := (1 / 2) * ((2 * (1 * (1 / (2 * (2 - α) ^ 2) * 1))) / h ^ 3) +
    ((1 / 4) * 1) * ((2 * (1 * (1 / (2 * (2 - α)) * 1)) ^ 2) / h ^ 3)
  let Kφ : ℝ := 1 * ((1 / (2 * (2 - α) ^ 2) * 1) / h ^ 2)
  let MwD : ℝ := 1 * (Kφ / 2) * M + 1 * M
  have hcont_F : ∀ r : ℝ, ContinuousOn (fun x ↦ carlemanPot α T s h r x *
      (carlemanHalfW α T s h r x * classicalOrbitRep hα hβ hβ₁ hu₀ r x) ^ 2) (Ioo 0 1) := fun r ↦
    (carlemanPot_cont_x hα).mul (((carlemanHalfW_cont_x hα).mul
      ((canonRep_continuousOn hα _).mono Ioo_subset_Icc_self)).pow 2)
  refine hasDerivAt_intervalIntegral_zero_one (F' := F')
    (bound := fun _ ↦ Pd * (1 * M) ^ 2 + P * (2 * (1 * M) * MwD)) ht (fun r _ ↦ hcont_F r)
    ?_ ?_ ?_ (integrableOn_const_Ioo _) ?_
  · refine (integrableOn_const_Ioo (P * (1 * M) ^ 2)).mono'
      ((hcont_F t).aestronglyMeasurable measurableSet_Ioo)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_mul_le_mul (carlemanPot_abs_le hα hs hh (Ioo_subset_Icc_self ht) hx)
      (abs_pow_two_le (abs_mul_le_mul (carlemanHalfW_abs_le hs hh (Ioo_subset_Icc_self ht) hx)
        (hM t x (Ioo_subset_Icc_self hx)).1))
  · have hp1 : ContinuousOn (fun x : ℝ ↦ x ^ (1 - α)) (Ioo 0 1) :=
      (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith [hα.2])).continuousOn
    have hp2 : ContinuousOn (fun x : ℝ ↦ x ^ (2 - α)) (Ioo 0 1) :=
      (continuous_id.rpow_const fun _ ↦ Or.inr h2α.le).continuousOn
    have hpa : ContinuousOn (fun x : ℝ ↦ x ^ α) (Ioo 0 1) :=
      (continuous_id.rpow_const fun _ ↦ Or.inr hα.1.le).continuousOn
    have hhw := carlemanHalfW_cont_x (T := T) (s := s) (h := h) (r := t) hα
    have hpot := carlemanPot_cont_x (T := T) (s := s) (h := h) (r := t) hα
    have hpotD : ContinuousOn (fun x ↦ carlemanPotDerivR α T s h t x) (Ioo 0 1) :=
      (continuousOn_const.mul ((continuousOn_const.mul (continuousOn_const.mul
        (continuousOn_const.mul hp2))).div_const _)).add
      ((continuousOn_const.mul hpa).mul ((continuousOn_const.mul ((continuousOn_const.mul
        (continuousOn_const.mul hp1)).pow 2)).div_const _))
    have hu := (canonRep_continuousOn hα (orbitDom hα hβ hβ₁ hu₀ t)).mono Ioo_subset_Icc_self
    have hv := (canonRep_continuousOn hα (orbitDerivDom hα hβ hβ₁ hu₀ t)).mono Ioo_subset_Icc_self
    have hwD : ContinuousOn (wD t) (Ioo 0 1) :=
      ((hhw.mul ((continuousOn_const.mul ((continuousOn_const.mul hp2).div_const _)).div_const _))
        |>.mul hu).add (hhw.mul hv)
    dsimp only [F']
    exact (hpotD.mul ((hhw.mul hu).pow 2)).add
      (hpot.mul ((continuousOn_const.mul (hhw.mul hu)).mul hwD))
  · intro x hx r hr
    have hr_icc : r ∈ Icc 0 T := Ioo_subset_Icc_self hr
    have hhw := carlemanHalfW_abs_le (α := α) (T := T) hs hh hr_icc hx
    obtain ⟨huM, hvM, _, _⟩ := hM r x (Ioo_subset_Icc_self hx)
    have hhwu := abs_mul_le_mul hhw huM
    have hwD_le : |wD r x| ≤ MwD :=
      abs_add_le_add (abs_mul_le_mul (abs_mul_le_mul hhw
        (abs_div_two_le (carlemanPhiDerivR_abs_le hα hs hh hr_icc hx))) huM)
        (abs_mul_le_mul hhw hvM)
    dsimp only [F']
    exact abs_add_le_add
      (abs_mul_le_mul (carlemanPotDerivR_abs_le hα hs hh hr_icc hx) (abs_pow_two_le hhwu))
      (abs_mul_le_mul (carlemanPot_abs_le hα hs hh hr_icc hx)
        (abs_mul_le_mul (abs_mul_le_mul (by norm_num) hhwu) hwD_le))
  · intro x hx r hr
    have hden_ne : T - r + h ≠ 0 := (carlemanDenom_pos hh (Ioo_subset_Icc_self hr)).ne'
    have hpot_d := carlemanPot_hasDerivAt_time (α := α) (T := T) (s := s) (h := h) (x := x) hden_ne
    have hhw_d : HasDerivAt (fun y ↦ carlemanHalfW α T s h y x)
        (carlemanHalfW α T s h r x * (carlemanPhiDerivR α T s h r x / 2)) r :=
      ((carlemanPhi_hasDerivAt_time (α := α) (T := T) (s := s) (h := h) (x := x)
        hden_ne).div_const 2).exp
    have hu_d := classicalOrbitRep_hasDerivAt_time hα hβ hβ₁ hu₀ hr.1 (Ioo_subset_Icc_self hx)
    have hw_d : HasDerivAt (fun y ↦ carlemanHalfW α T s h y x *
        classicalOrbitRep hα hβ hβ₁ hu₀ y x) (wD r x) r := hhw_d.mul hu_d
    refine (hpot_d.mul (hw_d.fun_pow 2)).congr_deriv ?_
    dsimp only [F']; ring

/-! ### Main Classical Regularity Theorem and Non-Vacuity Witness -/

/-- For any initial datum $u_0 \in D(\mathcal{A}^2)$, the canonical representative
`classicalOrbitRep hα hβ hβ₁ hu₀` of the contraction semigroup orbit satisfies the full classical
solution predicate `IsClassicalDegenerateRobinSol α β₀ β₁ T u₀` on $(0, T)$. -/
theorem isClassicalDegenerateRobinSol_of_mem_domainPow_two {α β₀ β₁ T : ℝ}
    (hα : IsDegeneracyRate α) (hβ : 0 ≤ β₀ * β₁) (hβ₁ : β₁ ≠ 0) (_hT : 0 < T)
    {u₀ : L2Unit} (hu₀ : u₀ ∈ (degenerateRobinPMap α β₀ β₁ hα).domainPow 2) :
    IsClassicalDegenerateRobinSol α β₀ β₁ T u₀ (classicalOrbitRep hα hβ hβ₁ hu₀) := by
  let S := degenerateRobinSemigroup hα hβ hβ₁
  refine ⟨fun t ↦ S.realOperator t u₀,
    (S.toStronglyContinuousSemigroup.continuous_realOperator_apply u₀).continuousOn,
    S.toStronglyContinuousSemigroup.realOperator_zero_apply u₀,
    fun t _ ↦ classicalOrbitRep_ae_eq hα hβ hβ₁ hu₀ t,
    fun t ht ↦ classicalOrbitRep_energy_hasDerivAt hα hβ hβ₁ hu₀ ht.1,
    ?_,
    fun t _ ↦ canonRep_mem hα (orbitDom hα hβ hβ₁ hu₀ t),
    fun t _ ↦ ⟨classicalOrbitRep_tendsto_zero_weight hα hβ hβ₁ hu₀ t (by linarith [hα.2]),
      classicalOrbitRep_tendsto_zero_weight hα hβ hβ₁ hu₀ t (by linarith [hα.2])⟩,
    ?_,
    ?_⟩
  · intro t ht x hx
    rw [(classicalOrbitRep_hasDerivAt_time hα hβ hβ₁ hu₀ ht.1 (Ioo_subset_Icc_self hx)).deriv]
    change canonRep hα (orbitDerivDom hα hβ hβ₁ hu₀ t) x -
      degenerateRobinOp α (canonRep hα (orbitDom hα hβ hβ₁ hu₀ t)) x = 0
    rw [degenerateRobinOp_eq_deriv_of_eqOn (canonFlux_eq hα (orbitDom hα hβ hβ₁ hu₀ t)) hx,
      (canonFlux_orbitDom_hasDerivAt_space hα hβ hβ₁ hu₀ t hx).deriv, sub_self]
  · intro t ht
    refine ⟨classicalOrbitRep_contDiffOn_three hα hβ hβ₁ hu₀ t,
      classicalOrbitRep_tendsto_deriv_one hα hβ hβ₁ hu₀ t,
      fun x hx ↦ (classicalOrbitRep_hasDerivAt_time hα hβ hβ₁ hu₀ ht.1 hx).differentiableAt,
      ?_, ?_⟩
    · intro x hx
      have hderiv_r : ∀ r : ℝ, deriv (classicalOrbitRep hα hβ hβ₁ hu₀ r) x =
          x ^ (-α) * canonFlux hα (orbitDom hα hβ hβ₁ hu₀ r) x := fun r ↦
        (classicalOrbitRep_hasDerivAt_space hα hβ hβ₁ hu₀ r hx).deriv
      have hd_rt : HasDerivAt (fun r ↦ deriv (classicalOrbitRep hα hβ hβ₁ hu₀ r) x)
          (x ^ (-α) * canonFlux hα (orbitDerivDom hα hβ hβ₁ hu₀ t) x) t := by
        simp_rw [hderiv_r]
        exact (canonFlux_orbitDom_hasDerivAt_time hα hβ hβ₁ hu₀ ht.1
          (Ioo_subset_Icc_self hx)).const_mul (x ^ (-α))
      refine ⟨hd_rt.differentiableAt, ?_⟩
      rw [hd_rt.deriv]
      have hev : (fun y ↦ deriv (fun r ↦ classicalOrbitRep hα hβ hβ₁ hu₀ r y) t) =ᶠ[𝓝 x]
          canonRep hα (orbitDerivDom hα hβ hβ₁ hu₀ t) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        exact (classicalOrbitRep_hasDerivAt_time hα hβ hβ₁ hu₀ ht.1
          (Ioo_subset_Icc_self hy)).deriv
      rw [hev.deriv_eq, (hasDerivAt_of_memH2Alpha_Ioo hα
        (canonRep_mem hα (orbitDerivDom hα hβ hβ₁ hu₀ t)).1
        (canonFlux_continuousOn hα _) (canonFlux_eq hα _) hx).deriv]
    · refine memDegenerateRobinDomain_of_eqOn_Icc
        (canonRep_mem hα (orbitDerivDom hα hβ hβ₁ hu₀ t)) fun x hx ↦ ?_
      exact ((classicalOrbitRep_hasDerivAt_time hα hβ hβ₁ hu₀ ht.1 hx).deriv).symm
  · intro s hs h hh
    refine ⟨carleman_continuousOn_one hα hβ hβ₁ hs hh hu₀,
      carleman_continuousOn_two hα hβ hβ₁ hs hh hu₀,
      fun t ht ↦ ⟨carleman_hasDerivAt_one hα hβ hβ₁ hs hh ht hu₀,
        carleman_hasDerivAt_two hα hβ hβ₁ hs hh ht hu₀,
        carleman_hasDerivAt_three hα hβ hβ₁ hs hh ht hu₀⟩⟩

/-- Non-vacuity witness for classical degenerate Robin solutions: for every $\alpha \in (0, 1)$,
$\beta_0 \beta_1 \ge 0$, $\beta_1 \ne 0$, and $T > 0$, there exists a non-zero initial datum
$u_0 \in L^2(0, 1)$ admitting a classical solution on $(0, T)$. -/
theorem exists_classicalDegenerateRobinSol_ne_zero {α β₀ β₁ T : ℝ}
    (hα : IsDegeneracyRate α) (hβ : 0 ≤ β₀ * β₁) (hβ₁ : β₁ ≠ 0) (hT : 0 < T) :
    ∃ u₀ : L2Unit, u₀ ≠ 0 ∧ ∃ u : ℝ → ℝ → ℝ, IsClassicalDegenerateRobinSol α β₀ β₁ T u₀ u := by
  obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := exists_mem_domainPow_two_ne_zero hα hβ hβ₁
  exact ⟨u₀, hu₀_ne, classicalOrbitRep hα hβ hβ₁ hu₀_mem,
    isClassicalDegenerateRobinSol_of_mem_domainPow_two hα hβ hβ₁ hT hu₀_mem⟩

end Papers.arxiv_2505_03663
