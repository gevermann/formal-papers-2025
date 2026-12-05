module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: He Liu, Xiongbo Zheng, Xiaole Li, Mingze
   Ji, "A Family of Block-Centered Schemes for Contaminant Transport Equations with Adsorption
   via Integral Method with Variational Limit", arXiv:2507.06551,
   https://arxiv.org/abs/2507.06551. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2507_06551.Convergence
public import Papers.arxiv_2507_06551.Defs
public import Papers.arxiv_2507_06551.DiscreteOperators
public import Papers.arxiv_2507_06551.StabilityAndConvergence
public import Papers.arxiv_2507_06551.VariationalLimit

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Smooth PDE Convergence Theorems (Theorem 4.3, `s = 4, 6, 8` and `HOS1`–`HOS4`)

Formalization of the smooth PDE convergence theorems in Theorem 4.3
(`Manuscript.tex:1051-1129`) with all spatial and temporal derivative bounds derived via
compactness on `[0, xR] × [0, T]`:

* **`periodic_convergence_of_op_bounds`** and **`periodic_convergence_of_op_bounds_succ`**:
  order-`s` $O(h^{2s} + \Delta t^2)$ $L^2((0, T]; L^2)$ convergence from continuous stencil
  operator bounds.
* **`periodic_convergence_s4`**, **`periodic_convergence_s6`**, **`periodic_convergence_s8`**:
  explicit specializations to $s = 4, 6, 8$.
* **`hos1_convergence`**, **`hos2_convergence`**, **`hos3_convergence`**,
  **`hos4_convergence`**: specializations to the `HOS1`–`HOS4` schemes (with repaired `HOS4`
  pairing `(hos4StagM, hos4StagA2)` / `(hos4NodeM, hos4NodeA2)`).
-/

public section

namespace Papers.arxiv_2507_06551

open scoped BigOperators

/-! ### 1. Compactness & Periodicity Helpers -/

section SmoothPdeConvergence

private lemma periodic_deriv_bound_of_continuous {xR T : ℝ} (hxR : 0 < xR) (hT : 0 < T)
    (g : ℝ → ℝ → ℝ)
    (hper : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ g x t) xR)
    (hcont : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Set.Icc 0 xR ×ˢ Set.Icc 0 T)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, |g x t| ≤ M := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) xR ×ˢ Set.Icc (0 : ℝ) T) :=
    isCompact_Icc.prod isCompact_Icc
  have hne : (Set.Icc (0 : ℝ) xR ×ˢ Set.Icc (0 : ℝ) T).Nonempty :=
    ⟨(0, 0), ⟨le_rfl, hxR.le⟩, ⟨le_rfl, hT.le⟩⟩
  obtain ⟨p₀, -, hmax⟩ := hcomp.exists_isMaxOn hne hcont.abs
  refine ⟨|g p₀.1 p₀.2|, abs_nonneg _, fun x t ht ↦ ?_⟩
  obtain ⟨y, hy, hy_eq⟩ := (hper t ht).exists_mem_Ico₀ hxR x
  have hymem : (y, t) ∈ Set.Icc (0 : ℝ) xR ×ˢ Set.Icc (0 : ℝ) T :=
    ⟨Set.Ico_subset_Icc_self hy, ht⟩
  simpa [hy_eq] using hmax hymem

private lemma periodic_iteratedDeriv_xt {f : ℝ → ℝ → ℝ} {xR t : ℝ} (k : ℕ)
    (hf : Function.Periodic (fun x ↦ f x t) xR) :
    Function.Periodic (fun x ↦ iteratedDeriv k (fun y ↦ f y t) x) xR := fun x ↦ by
  have hcomp : (fun z ↦ f (z + xR) t) = fun z ↦ f z t := funext hf
  simpa [hcomp] using
    (congrFun (iteratedDeriv_comp_add_const (n := k) (f := fun y ↦ f y t) (s := xR)) x).symm

private lemma periodic_deriv_in_time {f : ℝ → ℝ → ℝ} {xR : ℝ}
    (hf : ∀ t : ℝ, Function.Periodic (fun x ↦ f x t) xR) (t : ℝ) :
    Function.Periodic (fun x ↦ deriv (fun τ ↦ f x τ) t) xR := fun x ↦ by
  have heq : (fun τ ↦ f (x + xR) τ) = fun τ ↦ f x τ := funext fun τ ↦ hf τ x
  dsimp only; rw [heq]

private lemma periodic_iteratedDeriv_in_time {f : ℝ → ℝ → ℝ} {xR : ℝ} (k : ℕ)
    (hf : ∀ t : ℝ, Function.Periodic (fun x ↦ f x t) xR) (t : ℝ) :
    Function.Periodic (fun x ↦ iteratedDeriv k (fun τ ↦ f x τ) t) xR := fun x ↦ by
  have heq : (fun τ ↦ f (x + xR) τ) = fun τ ↦ f x τ := funext fun τ ↦ hf τ x
  dsimp only; rw [heq]

private lemma abs_sub_le_of_deriv_le_Icc {g : ℝ → ℝ} {T M1 t₁ t₂ : ℝ}
    (hg : ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 1 g t)
    (hM1 : ∀ t ∈ Set.Icc 0 T, |deriv g t| ≤ M1)
    (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T) :
    |g t₁ - g t₂| ≤ M1 * |t₁ - t₂| := by
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_deriv_le
      (fun t ht ↦ (hg t ht).differentiableAt one_ne_zero)
      (fun t ht ↦ by simpa only [Real.norm_eq_abs] using hM1 t ht) ht₂ ht₁

/-! ### 2. General Smooth PDE Convergence Theorem -/

/-- Order-`s` smooth PDE convergence theorem (Theorem 4.3, `Manuscript.tex:1051-1129`) derived from
continuous stencil operator bounds, with all uniform spatial/temporal derivative bounds extracted
via compactness on `[0, xR] × [0, T]`. -/
theorem periodic_convergence_of_op_bounds {s : ℕ}
    {xR T m a2 mStar a2Star Dmin Dmax Cnode Cstag : ℝ}
    (hxR : 0 < xR) (hT : 0 < T)
    (hm : 0 < coercivityRadius m a2) (hmStar : 0 < coercivityRadius mStar a2Star)
    (hm_sharp : m ^ 2 < 7 / 2)
    (hNode : ∀ {w : ℝ → ℝ} {h x M : ℝ}, 0 < h → ContDiff ℝ (s + 1) w →
      (∀ t ∈ Set.Icc (x - 2 * h) (x + 2 * h), |iteratedDeriv (s + 1) w t| ≤ M) →
      |contAvgOp mStar a2Star (deriv w) h x - contNodeDiffOp mStar w h x| ≤ Cnode * M * h ^ s)
    (hStag : ∀ {w : ℝ → ℝ} {h x M : ℝ}, 0 < h → ContDiff ℝ (s + 1) w →
      (∀ t ∈ Set.Icc (x - 2 * h) (x + 2 * h), |iteratedDeriv (s + 1) w t| ≤ M) →
      |contAvgOp m a2 (deriv w) h x - contStagDiffOp m w h x| ≤ Cstag * M * h ^ s)
    {u D φ : ℝ → ℝ} (h3 : IsModelH3 xR Dmin Dmax u D) (hu_cd : ContDiff ℝ (s + 1) u)
    (h4 : IsModelH4 φ) {c z fCont : ℝ → ℝ → ℝ}
    (hc_per : ∀ t : ℝ, Function.Periodic (fun x ↦ c x t) xR)
    (hc_xcd : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ (s + 1) (fun x ↦ c x t))
    (hz_per : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ z x t) xR ∧
      ContDiff ℝ (s + 1) (fun x ↦ z x t))
    (hc_tcd : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 2 (fun τ ↦ c x τ) t)
    (hphi_tcd : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 2 (fun τ ↦ φ (c x τ)) t)
    (hcx_tcd : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 1 (fun τ ↦ deriv (fun y ↦ c y τ) x) t)
    (hc_xcont : ∀ k ≤ s + 1, ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun y ↦ c y p.2) p.1) (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hz_xcont : ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDeriv (s + 1) (fun y ↦ z y p.2) p.1) (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hc_t1cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ c p.1 τ) p.2) (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hc_t2cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (fun τ ↦ c p.1 τ) p.2) (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hphi_t2cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (fun τ ↦ φ (c p.1 τ)) p.2) (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hcx_t1cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ deriv (fun y ↦ c y τ) p.1) p.2)
      (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hpde2 : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, deriv (fun y ↦ c y t) x = -(z x t / D x))
    (hpde1 : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      deriv (fun τ ↦ c x τ) t + deriv (fun τ ↦ φ (c x τ)) t +
        deriv (fun y ↦ z y t) x + deriv (fun y ↦ u y * c y t) x = fCont x t) :
    ∃ τ₀ K : ℝ, 0 < τ₀ ∧ 0 < K ∧
      ∀ (J N : ℕ) [NeZero J] {h dt : ℝ},
        h = xR / J → 0 < dt → dt ≤ τ₀ → (N : ℝ) * dt ≤ T →
        ∀ {C Z : ℕ → ZMod J → ℝ},
          (∀ i : ZMod J, C 0 i = c (gridNode xR J i.val) 0) →
          IsPeriodicSchemeSolution m a2 mStar h dt (avgInvOp J mStar a2Star hmStar) φ
            (fun i ↦ u (gridNode xR J i.val)) (fun i ↦ D (gridCenter xR J i.val))
            (fun k i ↦ fCont (gridNode xR J i.val) (k * dt)) C Z N →
          ∑ n ∈ Finset.range N, dt * gridNormSq h
              (C (n + 1) - fun i ↦ c (gridNode xR J i.val) ((n + 1 : ℕ) * dt)) ≤
            K * (h ^ (2 * s) + dt ^ 2) := by
  have hc_k : ∀ k : ℕ, ∃ Mk : ℝ, 0 ≤ Mk ∧
      (k ≤ s + 1 → ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, |iteratedDeriv k (fun y ↦ c y t) x| ≤ Mk) := by
    intro k
    by_cases hk : k ≤ s + 1
    · obtain ⟨M, hM0, hM⟩ := periodic_deriv_bound_of_continuous hxR hT
        (fun x t ↦ iteratedDeriv k (fun y ↦ c y t) x)
        (fun t _ ↦ periodic_iteratedDeriv_xt k (hc_per t)) (hc_xcont k hk)
      exact ⟨M, hM0, fun _ ↦ hM⟩
    · exact ⟨0, le_rfl, fun hk' ↦ absurd hk' hk⟩
  choose Mc_k hMc_k0 hMc_k using hc_k
  let Mc := ∑ k ∈ Finset.range (s + 2), Mc_k k
  have hc_bnd : ∀ k ≤ s + 1, ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDeriv k (fun y ↦ c y t) x| ≤ Mc := fun k hk x t ht ↦
    (hMc_k k hk x t ht).trans (Finset.single_le_sum (fun j _ ↦ hMc_k0 j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  obtain ⟨Mz, -, hz_bnd⟩ := periodic_deriv_bound_of_continuous hxR hT
    (fun x t ↦ iteratedDeriv (s + 1) (fun y ↦ z y t) x)
    (fun t ht ↦ periodic_iteratedDeriv_xt (s + 1) (hz_per t ht).1) hz_xcont
  obtain ⟨Mct, -, hc_t1⟩ := periodic_deriv_bound_of_continuous hxR hT
    (fun x t ↦ deriv (fun τ ↦ c x τ) t)
    (fun t _ ↦ periodic_deriv_in_time hc_per t) hc_t1cont
  obtain ⟨Mctt, -, hc_t2⟩ := periodic_deriv_bound_of_continuous hxR hT
    (fun x t ↦ iteratedDeriv 2 (fun τ ↦ c x τ) t)
    (fun t _ ↦ periodic_iteratedDeriv_in_time 2 hc_per t) hc_t2cont
  have hphic_per : ∀ t : ℝ, Function.Periodic (fun x ↦ φ (c x t)) xR := fun t x ↦
    congrArg φ (hc_per t x)
  obtain ⟨Mphitt, -, hphi_t2⟩ := periodic_deriv_bound_of_continuous hxR hT
    (fun x t ↦ iteratedDeriv 2 (fun τ ↦ φ (c x τ)) t)
    (fun t _ ↦ periodic_iteratedDeriv_in_time 2 hphic_per t) hphi_t2cont
  have hcx_per : ∀ τ : ℝ, Function.Periodic (fun x ↦ deriv (fun y ↦ c y τ) x) xR :=
    fun τ ↦ by simpa [iteratedDeriv_one] using periodic_iteratedDeriv_xt 1 (hc_per τ)
  obtain ⟨Lcx, -, hc_xt⟩ := periodic_deriv_bound_of_continuous hxR hT
    (fun x t ↦ deriv (fun τ ↦ deriv (fun y ↦ c y τ) x) t)
    (fun t _ ↦ periodic_deriv_in_time hcx_per t) hcx_t1cont
  have hcx_lip : ∀ x : ℝ, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      |deriv (fun y ↦ c y t₁) x - deriv (fun y ↦ c y t₂) x| ≤ Lcx * |t₁ - t₂| :=
    fun x t₁ ht₁ t₂ ht₂ ↦ abs_sub_le_of_deriv_le_Icc (hcx_tcd x) (hc_xt x) ht₁ ht₂
  obtain ⟨K₁, K₂, hK₁, hK₂, htrunc⟩ :=
    periodic_truncation_R1_R2_of_op_bounds hxR hT hmStar hNode hStag h3 hu_cd
      (fun t ht ↦ ⟨hc_per t, hc_xcd t ht⟩) hz_per hc_bnd hz_bnd hc_tcd hphi_tcd
      hc_t1 hc_t2 hphi_t2 hcx_lip hpde2 hpde1
  obtain ⟨τ₀, Kstab, hτ₀, hKstab, hconv⟩ :=
    periodic_convergence_of_residuals hxR hT hm hmStar hm_sharp h3 h4
  refine ⟨τ₀, Kstab * (T * (K₁ + K₂)) + 1, hτ₀, by positivity, ?_⟩
  intro J N _ h dt hh hdt_pos hdt_le hNdt C Z hC0 hsol
  have hh_nn : 0 ≤ h := by rw [hh]; positivity
  let cGrid : ℕ → ZMod J → ℝ := fun k i ↦ c (gridNode xR J i.val) (k * dt)
  let zGrid : ℕ → ZMod J → ℝ := fun k i ↦ z (gridCenter xR J i.val) (k * dt)
  have hc0_eq : C 0 = cGrid 0 := by
    ext i; simpa [cGrid] using hC0 i
  have hres := hconv J N hh hdt_pos hdt_le hNdt (c := cGrid) (z := zGrid) hc0_eq hsol
  obtain ⟨hr1, hr2⟩ := htrunc J N hh hdt_pos hNdt
  have hRN1 : ∑ n ∈ Finset.range N, dt * gridNormSq h (periodicResidual1 m a2 mStar h dt
      (avgInvOp J mStar a2Star hmStar) φ (fun _ i ↦ u (gridNode xR J i.val))
      (fun k i ↦ fCont (gridNode xR J i.val) (k * dt)) cGrid zGrid n) ≤
      T * (K₁ * (h ^ (2 * s) + dt ^ 2)) := by
    have h1 := Finset.sum_le_sum fun n hn ↦
      mul_le_mul_of_nonneg_left (hr1 n (Finset.mem_range.mp hn)) hdt_pos.le
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      show (N : ℝ) * (dt * (K₁ * (h ^ (2 * s) + dt ^ 2))) =
        ((N : ℝ) * dt) * (K₁ * (h ^ (2 * s) + dt ^ 2)) by ring] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hNdt (by positivity))
  have hRN2 : ∑ n ∈ Finset.range N, dt * gridNormSq h (periodicResidual2 m a2 h
      (fun i ↦ D (gridCenter xR J i.val)) (cGrid (n + 1)) (zGrid (n + 1))) ≤
      T * (K₂ * (h ^ (2 * s) + dt ^ 2)) := by
    have h1 := Finset.sum_le_sum fun n hn ↦
      mul_le_mul_of_nonneg_left (hr2 (n + 1) (Finset.mem_range.mp hn)) hdt_pos.le
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      show (N : ℝ) * (dt * (K₂ * h ^ (2 * s))) =
        ((N : ℝ) * dt) * (K₂ * h ^ (2 * s)) by ring] at h1
    have h2 : ((N : ℝ) * dt) * (K₂ * h ^ (2 * s)) ≤ T * (K₂ * h ^ (2 * s)) :=
      mul_le_mul_of_nonneg_right hNdt (by positivity)
    exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg dt)) hK₂) hT.le)
  have hsum_le : Kstab * (T * (K₁ * (h ^ (2 * s) + dt ^ 2)) +
      T * (K₂ * (h ^ (2 * s) + dt ^ 2))) ≤
      (Kstab * (T * (K₁ + K₂)) + 1) * (h ^ (2 * s) + dt ^ 2) := by
    have h1 : Kstab * (T * (K₁ * (h ^ (2 * s) + dt ^ 2)) +
        T * (K₂ * (h ^ (2 * s) + dt ^ 2))) =
        (Kstab * (T * (K₁ + K₂))) * (h ^ (2 * s) + dt ^ 2) := by ring
    exact h1.le.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (by positivity))
  exact hres.trans ((mul_le_mul_of_nonneg_left (add_le_add hRN1 hRN2) hKstab.le).trans hsum_le)

/-- Literal `0..N` range variant of `periodic_convergence_of_op_bounds` matching
`Manuscript.tex:1066`. -/
theorem periodic_convergence_of_op_bounds_succ {s : ℕ}
    {xR T m a2 mStar a2Star Dmin Dmax Cnode Cstag : ℝ}
    (hxR : 0 < xR) (hT : 0 < T)
    (hm : 0 < coercivityRadius m a2) (hmStar : 0 < coercivityRadius mStar a2Star)
    (hm_sharp : m ^ 2 < 7 / 2)
    (hNode : ∀ {w : ℝ → ℝ} {h x M : ℝ}, 0 < h → ContDiff ℝ (s + 1) w →
      (∀ t ∈ Set.Icc (x - 2 * h) (x + 2 * h), |iteratedDeriv (s + 1) w t| ≤ M) →
      |contAvgOp mStar a2Star (deriv w) h x - contNodeDiffOp mStar w h x| ≤ Cnode * M * h ^ s)
    (hStag : ∀ {w : ℝ → ℝ} {h x M : ℝ}, 0 < h → ContDiff ℝ (s + 1) w →
      (∀ t ∈ Set.Icc (x - 2 * h) (x + 2 * h), |iteratedDeriv (s + 1) w t| ≤ M) →
      |contAvgOp m a2 (deriv w) h x - contStagDiffOp m w h x| ≤ Cstag * M * h ^ s)
    {u D φ : ℝ → ℝ} (h3 : IsModelH3 xR Dmin Dmax u D) (hu_cd : ContDiff ℝ (s + 1) u)
    (h4 : IsModelH4 φ) {c z fCont : ℝ → ℝ → ℝ}
    (hc_per : ∀ t : ℝ, Function.Periodic (fun x ↦ c x t) xR)
    (hc_xcd : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ (s + 1) (fun x ↦ c x t))
    (hz_per : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ z x t) xR ∧
      ContDiff ℝ (s + 1) (fun x ↦ z x t))
    (hc_tcd : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 2 (fun τ ↦ c x τ) t)
    (hphi_tcd : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 2 (fun τ ↦ φ (c x τ)) t)
    (hcx_tcd : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 1 (fun τ ↦ deriv (fun y ↦ c y τ) x) t)
    (hc_xcont : ∀ k ≤ s + 1, ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun y ↦ c y p.2) p.1) (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hz_xcont : ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDeriv (s + 1) (fun y ↦ z y p.2) p.1) (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hc_t1cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ c p.1 τ) p.2) (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hc_t2cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (fun τ ↦ c p.1 τ) p.2) (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hphi_t2cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (fun τ ↦ φ (c p.1 τ)) p.2) (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hcx_t1cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ deriv (fun y ↦ c y τ) p.1) p.2)
      (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hpde2 : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, deriv (fun y ↦ c y t) x = -(z x t / D x))
    (hpde1 : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      deriv (fun τ ↦ c x τ) t + deriv (fun τ ↦ φ (c x τ)) t +
        deriv (fun y ↦ z y t) x + deriv (fun y ↦ u y * c y t) x = fCont x t) :
    ∃ τ₀ K : ℝ, 0 < τ₀ ∧ 0 < K ∧
      ∀ (J N : ℕ) [NeZero J] {h dt : ℝ},
        h = xR / J → 0 < dt → dt ≤ τ₀ → ((N + 1 : ℕ) : ℝ) * dt ≤ T →
        ∀ {C Z : ℕ → ZMod J → ℝ},
          (∀ i : ZMod J, C 0 i = c (gridNode xR J i.val) 0) →
          IsPeriodicSchemeSolution m a2 mStar h dt (avgInvOp J mStar a2Star hmStar) φ
            (fun i ↦ u (gridNode xR J i.val)) (fun i ↦ D (gridCenter xR J i.val))
            (fun k i ↦ fCont (gridNode xR J i.val) (k * dt)) C Z (N + 1) →
          ∑ n ∈ Finset.range (N + 1), dt * gridNormSq h
              (C (n + 1) - fun i ↦ c (gridNode xR J i.val) ((n + 1 : ℕ) * dt)) ≤
            K * (h ^ (2 * s) + dt ^ 2) := by
  obtain ⟨τ₀, K, hτ₀, hK, hconv⟩ := periodic_convergence_of_op_bounds (s := s) hxR hT hm hmStar
    hm_sharp hNode hStag h3 hu_cd h4 hc_per hc_xcd hz_per hc_tcd hphi_tcd hcx_tcd hc_xcont
    hz_xcont hc_t1cont hc_t2cont hphi_t2cont hcx_t1cont hpde2 hpde1
  exact ⟨τ₀, K, hτ₀, hK, fun J N _ h dt hh hdt_pos hdt_le hNdt C Z hC0 hsol ↦
    hconv J (N + 1) hh hdt_pos hdt_le hNdt hC0 hsol⟩

/-! ### 3. Specializations to `s = 4, 6, 8` and `HOS1`–`HOS4` -/

/-- Fourth-order ($s = 4$) smooth periodic PDE convergence for arbitrary parameters satisfying
$R_a, R_a^* > 0$ and $m^2 < 7/2$. -/
theorem periodic_convergence_s4 {xR T m a2 mStar a2Star Dmin Dmax : ℝ}
    (hxR : 0 < xR) (hT : 0 < T)
    (hm : 0 < coercivityRadius m a2) (hmStar : 0 < coercivityRadius mStar a2Star)
    (hm_sharp : m ^ 2 < 7 / 2)
    {u D φ : ℝ → ℝ} (h3 : IsModelH3 xR Dmin Dmax u D) (hu_cd : ContDiff ℝ 5 u)
    (h4 : IsModelH4 φ) {c z fCont : ℝ → ℝ → ℝ}
    (hc_per : ∀ t : ℝ, Function.Periodic (fun x ↦ c x t) xR)
    (hc_xcd : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 5 (fun x ↦ c x t))
    (hz_per : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ z x t) xR ∧
      ContDiff ℝ 5 (fun x ↦ z x t))
    (hc_tcd : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 2 (fun τ ↦ c x τ) t)
    (hphi_tcd : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 2 (fun τ ↦ φ (c x τ)) t)
    (hcx_tcd : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 1 (fun τ ↦ deriv (fun y ↦ c y τ) x) t)
    (hc_xcont : ∀ k ≤ 5, ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun y ↦ c y p.2) p.1) (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hz_xcont : ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDeriv 5 (fun y ↦ z y p.2) p.1) (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hc_t1cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ c p.1 τ) p.2) (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hc_t2cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (fun τ ↦ c p.1 τ) p.2) (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hphi_t2cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (fun τ ↦ φ (c p.1 τ)) p.2) (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hcx_t1cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ deriv (fun y ↦ c y τ) p.1) p.2)
      (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hpde2 : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, deriv (fun y ↦ c y t) x = -(z x t / D x))
    (hpde1 : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      deriv (fun τ ↦ c x τ) t + deriv (fun τ ↦ φ (c x τ)) t +
        deriv (fun y ↦ z y t) x + deriv (fun y ↦ u y * c y t) x = fCont x t) :
    ∃ τ₀ K : ℝ, 0 < τ₀ ∧ 0 < K ∧
      ∀ (J N : ℕ) [NeZero J] {h dt : ℝ},
        h = xR / J → 0 < dt → dt ≤ τ₀ → (N : ℝ) * dt ≤ T →
        ∀ {C Z : ℕ → ZMod J → ℝ},
          (∀ i : ZMod J, C 0 i = c (gridNode xR J i.val) 0) →
          IsPeriodicSchemeSolution m a2 mStar h dt (avgInvOp J mStar a2Star hmStar) φ
            (fun i ↦ u (gridNode xR J i.val)) (fun i ↦ D (gridCenter xR J i.val))
            (fun k i ↦ fCont (gridNode xR J i.val) (k * dt)) C Z N →
          ∑ n ∈ Finset.range N, dt * gridNormSq h
              (C (n + 1) - fun i ↦ c (gridNode xR J i.val) ((n + 1 : ℕ) * dt)) ≤
            K * (h ^ 8 + dt ^ 2) :=
  periodic_convergence_of_op_bounds (s := 4) hxR hT hm hmStar hm_sharp
    (fun hh hw hM ↦ contAvgOp_sub_contNodeDiffOp_bound_s4 hh hw hM)
    (fun hh hw hM ↦ contAvgOp_sub_contStagDiffOp_bound_s4 hh hw hM)
    h3 hu_cd h4 hc_per hc_xcd hz_per hc_tcd hphi_tcd hcx_tcd
    hc_xcont hz_xcont hc_t1cont hc_t2cont hphi_t2cont hcx_t1cont hpde2 hpde1

/-- Sixth-order ($s = 6$) smooth periodic PDE convergence when $a_2^* = (m^*)^2/72 - 1/30$,
$a_2 = m^2/288 - 3/640$, $R_a, R_a^* > 0$, and $m^2 < 7/2$. -/
theorem periodic_convergence_s6 {xR T m a2 mStar a2Star Dmin Dmax : ℝ}
    (hxR : 0 < xR) (hT : 0 < T)
    (hm : 0 < coercivityRadius m a2) (hmStar : 0 < coercivityRadius mStar a2Star)
    (hm_sharp : m ^ 2 < 7 / 2)
    (ha2Star : a2Star = mStar ^ 2 / 72 - 1 / 30) (ha2 : a2 = m ^ 2 / 288 - 3 / 640)
    {u D φ : ℝ → ℝ} (h3 : IsModelH3 xR Dmin Dmax u D) (hu_cd : ContDiff ℝ 7 u)
    (h4 : IsModelH4 φ) {c z fCont : ℝ → ℝ → ℝ}
    (hc_per : ∀ t : ℝ, Function.Periodic (fun x ↦ c x t) xR)
    (hc_xcd : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 7 (fun x ↦ c x t))
    (hz_per : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ z x t) xR ∧
      ContDiff ℝ 7 (fun x ↦ z x t))
    (hc_tcd : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 2 (fun τ ↦ c x τ) t)
    (hphi_tcd : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 2 (fun τ ↦ φ (c x τ)) t)
    (hcx_tcd : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 1 (fun τ ↦ deriv (fun y ↦ c y τ) x) t)
    (hc_xcont : ∀ k ≤ 7, ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun y ↦ c y p.2) p.1) (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hz_xcont : ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDeriv 7 (fun y ↦ z y p.2) p.1) (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hc_t1cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ c p.1 τ) p.2) (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hc_t2cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (fun τ ↦ c p.1 τ) p.2) (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hphi_t2cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (fun τ ↦ φ (c p.1 τ)) p.2) (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hcx_t1cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ deriv (fun y ↦ c y τ) p.1) p.2)
      (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hpde2 : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, deriv (fun y ↦ c y t) x = -(z x t / D x))
    (hpde1 : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      deriv (fun τ ↦ c x τ) t + deriv (fun τ ↦ φ (c x τ)) t +
        deriv (fun y ↦ z y t) x + deriv (fun y ↦ u y * c y t) x = fCont x t) :
    ∃ τ₀ K : ℝ, 0 < τ₀ ∧ 0 < K ∧
      ∀ (J N : ℕ) [NeZero J] {h dt : ℝ},
        h = xR / J → 0 < dt → dt ≤ τ₀ → (N : ℝ) * dt ≤ T →
        ∀ {C Z : ℕ → ZMod J → ℝ},
          (∀ i : ZMod J, C 0 i = c (gridNode xR J i.val) 0) →
          IsPeriodicSchemeSolution m a2 mStar h dt (avgInvOp J mStar a2Star hmStar) φ
            (fun i ↦ u (gridNode xR J i.val)) (fun i ↦ D (gridCenter xR J i.val))
            (fun k i ↦ fCont (gridNode xR J i.val) (k * dt)) C Z N →
          ∑ n ∈ Finset.range N, dt * gridNormSq h
              (C (n + 1) - fun i ↦ c (gridNode xR J i.val) ((n + 1 : ℕ) * dt)) ≤
            K * (h ^ 12 + dt ^ 2) :=
  periodic_convergence_of_op_bounds (s := 6) hxR hT hm hmStar hm_sharp
    (fun hh hw hM ↦ contAvgOp_sub_contNodeDiffOp_bound_s6 hh ha2Star hw hM)
    (fun hh hw hM ↦ contAvgOp_sub_contStagDiffOp_bound_s6 hh ha2 hw hM)
    h3 hu_cd h4 hc_per hc_xcd hz_per hc_tcd hphi_tcd hcx_tcd
    hc_xcont hz_xcont hc_t1cont hc_t2cont hphi_t2cont hcx_t1cont hpde2 hpde1

/-- Eighth-order ($s = 8$) smooth periodic PDE convergence for HOS4 parameters
`(hos4StagM, hos4StagA2)` and `(hos4NodeM, hos4NodeA2)`. -/
theorem periodic_convergence_s8 {xR T m a2 mStar a2Star Dmin Dmax : ℝ}
    (hxR : 0 < xR) (hT : 0 < T)
    (hm : 0 < coercivityRadius m a2) (hmStar : 0 < coercivityRadius mStar a2Star)
    (hm_sharp : m ^ 2 < 7 / 2)
    (hmStag_sq : m ^ 2 = 243 / 119) (ha2 : a2 = 183 / 76160)
    (hmNode_sq : mStar ^ 2 = 24 / 7) (ha2Star : a2Star = 1 / 70)
    {u D φ : ℝ → ℝ} (h3 : IsModelH3 xR Dmin Dmax u D) (hu_cd : ContDiff ℝ 9 u)
    (h4 : IsModelH4 φ) {c z fCont : ℝ → ℝ → ℝ}
    (hc_per : ∀ t : ℝ, Function.Periodic (fun x ↦ c x t) xR)
    (hc_xcd : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 9 (fun x ↦ c x t))
    (hz_per : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ z x t) xR ∧
      ContDiff ℝ 9 (fun x ↦ z x t))
    (hc_tcd : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 2 (fun τ ↦ c x τ) t)
    (hphi_tcd : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 2 (fun τ ↦ φ (c x τ)) t)
    (hcx_tcd : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 1 (fun τ ↦ deriv (fun y ↦ c y τ) x) t)
    (hc_xcont : ∀ k ≤ 9, ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun y ↦ c y p.2) p.1) (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hz_xcont : ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDeriv 9 (fun y ↦ z y p.2) p.1) (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hc_t1cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ c p.1 τ) p.2) (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hc_t2cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (fun τ ↦ c p.1 τ) p.2) (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hphi_t2cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (fun τ ↦ φ (c p.1 τ)) p.2) (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hcx_t1cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ deriv (fun y ↦ c y τ) p.1) p.2)
      (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hpde2 : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, deriv (fun y ↦ c y t) x = -(z x t / D x))
    (hpde1 : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      deriv (fun τ ↦ c x τ) t + deriv (fun τ ↦ φ (c x τ)) t +
        deriv (fun y ↦ z y t) x + deriv (fun y ↦ u y * c y t) x = fCont x t) :
    ∃ τ₀ K : ℝ, 0 < τ₀ ∧ 0 < K ∧
      ∀ (J N : ℕ) [NeZero J] {h dt : ℝ},
        h = xR / J → 0 < dt → dt ≤ τ₀ → (N : ℝ) * dt ≤ T →
        ∀ {C Z : ℕ → ZMod J → ℝ},
          (∀ i : ZMod J, C 0 i = c (gridNode xR J i.val) 0) →
          IsPeriodicSchemeSolution m a2 mStar h dt (avgInvOp J mStar a2Star hmStar) φ
            (fun i ↦ u (gridNode xR J i.val)) (fun i ↦ D (gridCenter xR J i.val))
            (fun k i ↦ fCont (gridNode xR J i.val) (k * dt)) C Z N →
          ∑ n ∈ Finset.range N, dt * gridNormSq h
              (C (n + 1) - fun i ↦ c (gridNode xR J i.val) ((n + 1 : ℕ) * dt)) ≤
            K * (h ^ 16 + dt ^ 2) :=
  periodic_convergence_of_op_bounds (s := 8) hxR hT hm hmStar hm_sharp
    (fun hh hw hM ↦ contAvgOp_sub_contNodeDiffOp_bound_s8 hh hmNode_sq ha2Star hw hM)
    (fun hh hw hM ↦ contAvgOp_sub_contStagDiffOp_bound_s8 hh hmStag_sq ha2 hw hM)
    h3 hu_cd h4 hc_per hc_xcd hz_per hc_tcd hphi_tcd hcx_tcd
    hc_xcont hz_xcont hc_t1cont hc_t2cont hphi_t2cont hcx_t1cont hpde2 hpde1

/-- HOS1 ($O(h^4 + \Delta t)$) smooth periodic PDE convergence theorem. -/
theorem hos1_convergence {xR T Dmin Dmax : ℝ} (hxR : 0 < xR) (hT : 0 < T)
    (hm : 0 < coercivityRadius hos1M hos1A2)
    {u D φ : ℝ → ℝ} (h3 : IsModelH3 xR Dmin Dmax u D) (hu_cd : ContDiff ℝ 5 u)
    (h4 : IsModelH4 φ) {c z fCont : ℝ → ℝ → ℝ}
    (hc_per : ∀ t : ℝ, Function.Periodic (fun x ↦ c x t) xR)
    (hc_xcd : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 5 (fun x ↦ c x t))
    (hz_per : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ z x t) xR ∧
      ContDiff ℝ 5 (fun x ↦ z x t))
    (hc_tcd : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 2 (fun τ ↦ c x τ) t)
    (hphi_tcd : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 2 (fun τ ↦ φ (c x τ)) t)
    (hcx_tcd : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 1 (fun τ ↦ deriv (fun y ↦ c y τ) x) t)
    (hc_xcont : ∀ k ≤ 5, ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun y ↦ c y p.2) p.1) (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hz_xcont : ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDeriv 5 (fun y ↦ z y p.2) p.1) (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hc_t1cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ c p.1 τ) p.2) (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hc_t2cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (fun τ ↦ c p.1 τ) p.2) (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hphi_t2cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (fun τ ↦ φ (c p.1 τ)) p.2) (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hcx_t1cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ deriv (fun y ↦ c y τ) p.1) p.2)
      (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hpde2 : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, deriv (fun y ↦ c y t) x = -(z x t / D x))
    (hpde1 : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      deriv (fun τ ↦ c x τ) t + deriv (fun τ ↦ φ (c x τ)) t +
        deriv (fun y ↦ z y t) x + deriv (fun y ↦ u y * c y t) x = fCont x t) :
    ∃ τ₀ K : ℝ, 0 < τ₀ ∧ 0 < K ∧
      ∀ (J N : ℕ) [NeZero J] {h dt : ℝ},
        h = xR / J → 0 < dt → dt ≤ τ₀ → (N : ℝ) * dt ≤ T →
        ∀ {C Z : ℕ → ZMod J → ℝ},
          (∀ i : ZMod J, C 0 i = c (gridNode xR J i.val) 0) →
          IsPeriodicSchemeSolution hos1M hos1A2 hos1M h dt (avgInvOp J hos1M hos1A2 hm) φ
            (fun i ↦ u (gridNode xR J i.val)) (fun i ↦ D (gridCenter xR J i.val))
            (fun k i ↦ fCont (gridNode xR J i.val) (k * dt)) C Z N →
          ∑ n ∈ Finset.range N, dt * gridNormSq h
              (C (n + 1) - fun i ↦ c (gridNode xR J i.val) ((n + 1 : ℕ) * dt)) ≤
            K * (h ^ 8 + dt ^ 2) :=
  periodic_convergence_s4 hxR hT hm hm hos1M_sq_lt h3 hu_cd h4 hc_per hc_xcd hz_per
    hc_tcd hphi_tcd hcx_tcd hc_xcont hz_xcont hc_t1cont hc_t2cont hphi_t2cont hcx_t1cont
    hpde2 hpde1

/-- HOS2 ($O(h^4 + \Delta t)$) smooth periodic PDE convergence theorem. -/
theorem hos2_convergence {xR T Dmin Dmax : ℝ} (hxR : 0 < xR) (hT : 0 < T)
    (hm : 0 < coercivityRadius hos2M hos2A2)
    {u D φ : ℝ → ℝ} (h3 : IsModelH3 xR Dmin Dmax u D) (hu_cd : ContDiff ℝ 5 u)
    (h4 : IsModelH4 φ) {c z fCont : ℝ → ℝ → ℝ}
    (hc_per : ∀ t : ℝ, Function.Periodic (fun x ↦ c x t) xR)
    (hc_xcd : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 5 (fun x ↦ c x t))
    (hz_per : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ z x t) xR ∧
      ContDiff ℝ 5 (fun x ↦ z x t))
    (hc_tcd : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 2 (fun τ ↦ c x τ) t)
    (hphi_tcd : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 2 (fun τ ↦ φ (c x τ)) t)
    (hcx_tcd : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 1 (fun τ ↦ deriv (fun y ↦ c y τ) x) t)
    (hc_xcont : ∀ k ≤ 5, ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun y ↦ c y p.2) p.1) (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hz_xcont : ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDeriv 5 (fun y ↦ z y p.2) p.1) (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hc_t1cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ c p.1 τ) p.2) (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hc_t2cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (fun τ ↦ c p.1 τ) p.2) (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hphi_t2cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (fun τ ↦ φ (c p.1 τ)) p.2) (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hcx_t1cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ deriv (fun y ↦ c y τ) p.1) p.2)
      (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hpde2 : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, deriv (fun y ↦ c y t) x = -(z x t / D x))
    (hpde1 : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      deriv (fun τ ↦ c x τ) t + deriv (fun τ ↦ φ (c x τ)) t +
        deriv (fun y ↦ z y t) x + deriv (fun y ↦ u y * c y t) x = fCont x t) :
    ∃ τ₀ K : ℝ, 0 < τ₀ ∧ 0 < K ∧
      ∀ (J N : ℕ) [NeZero J] {h dt : ℝ},
        h = xR / J → 0 < dt → dt ≤ τ₀ → (N : ℝ) * dt ≤ T →
        ∀ {C Z : ℕ → ZMod J → ℝ},
          (∀ i : ZMod J, C 0 i = c (gridNode xR J i.val) 0) →
          IsPeriodicSchemeSolution hos2M hos2A2 hos2M h dt (avgInvOp J hos2M hos2A2 hm) φ
            (fun i ↦ u (gridNode xR J i.val)) (fun i ↦ D (gridCenter xR J i.val))
            (fun k i ↦ fCont (gridNode xR J i.val) (k * dt)) C Z N →
          ∑ n ∈ Finset.range N, dt * gridNormSq h
              (C (n + 1) - fun i ↦ c (gridNode xR J i.val) ((n + 1 : ℕ) * dt)) ≤
            K * (h ^ 8 + dt ^ 2) :=
  periodic_convergence_s4 hxR hT hm hm hos2M_sq_lt h3 hu_cd h4 hc_per hc_xcd hz_per
    hc_tcd hphi_tcd hcx_tcd hc_xcont hz_xcont hc_t1cont hc_t2cont hphi_t2cont hcx_t1cont
    hpde2 hpde1

/-- HOS3 ($O(h^6 + \Delta t)$) smooth periodic PDE convergence theorem. -/
theorem hos3_convergence {xR T Dmin Dmax : ℝ} (hxR : 0 < xR) (hT : 0 < T)
    (hm : 0 < coercivityRadius hos3M hos3A2)
    {u D φ : ℝ → ℝ} (h3 : IsModelH3 xR Dmin Dmax u D) (hu_cd : ContDiff ℝ 7 u)
    (h4 : IsModelH4 φ) {c z fCont : ℝ → ℝ → ℝ}
    (hc_per : ∀ t : ℝ, Function.Periodic (fun x ↦ c x t) xR)
    (hc_xcd : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 7 (fun x ↦ c x t))
    (hz_per : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ z x t) xR ∧
      ContDiff ℝ 7 (fun x ↦ z x t))
    (hc_tcd : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 2 (fun τ ↦ c x τ) t)
    (hphi_tcd : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 2 (fun τ ↦ φ (c x τ)) t)
    (hcx_tcd : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 1 (fun τ ↦ deriv (fun y ↦ c y τ) x) t)
    (hc_xcont : ∀ k ≤ 7, ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun y ↦ c y p.2) p.1) (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hz_xcont : ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDeriv 7 (fun y ↦ z y p.2) p.1) (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hc_t1cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ c p.1 τ) p.2) (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hc_t2cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (fun τ ↦ c p.1 τ) p.2) (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hphi_t2cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (fun τ ↦ φ (c p.1 τ)) p.2) (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hcx_t1cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ deriv (fun y ↦ c y τ) p.1) p.2)
      (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hpde2 : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, deriv (fun y ↦ c y t) x = -(z x t / D x))
    (hpde1 : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      deriv (fun τ ↦ c x τ) t + deriv (fun τ ↦ φ (c x τ)) t +
        deriv (fun y ↦ z y t) x + deriv (fun y ↦ u y * c y t) x = fCont x t) :
    ∃ τ₀ K : ℝ, 0 < τ₀ ∧ 0 < K ∧
      ∀ (J N : ℕ) [NeZero J] {h dt : ℝ},
        h = xR / J → 0 < dt → dt ≤ τ₀ → (N : ℝ) * dt ≤ T →
        ∀ {C Z : ℕ → ZMod J → ℝ},
          (∀ i : ZMod J, C 0 i = c (gridNode xR J i.val) 0) →
          IsPeriodicSchemeSolution hos3M hos3A2 hos3M h dt (avgInvOp J hos3M hos3A2 hm) φ
            (fun i ↦ u (gridNode xR J i.val)) (fun i ↦ D (gridCenter xR J i.val))
            (fun k i ↦ fCont (gridNode xR J i.val) (k * dt)) C Z N →
          ∑ n ∈ Finset.range N, dt * gridNormSq h
              (C (n + 1) - fun i ↦ c (gridNode xR J i.val) ((n + 1 : ℕ) * dt)) ≤
            K * (h ^ 12 + dt ^ 2) :=
  periodic_convergence_s6 hxR hT hm hm hos3M_sq_lt
    (by rw [hos3A2_eq, hos3M_sq]; norm_num) (by rw [hos3A2_eq, hos3M_sq]; norm_num)
    h3 hu_cd h4 hc_per hc_xcd hz_per hc_tcd hphi_tcd hcx_tcd
    hc_xcont hz_xcont hc_t1cont hc_t2cont hphi_t2cont hcx_t1cont hpde2 hpde1

/-- Repaired HOS4 ($O(h^8 + \Delta t)$) smooth periodic PDE convergence theorem using
`(hos4StagM, hos4StagA2)` for $(\mathcal{A}, \delta)$ and `(hos4NodeM, hos4NodeA2)` for
$(\mathcal{A}^*, \mathcal{H})$ (Erratum #3). -/
theorem hos4_convergence {xR T Dmin Dmax : ℝ} (hxR : 0 < xR) (hT : 0 < T)
    (hm : 0 < coercivityRadius hos4StagM hos4StagA2)
    (hmStar : 0 < coercivityRadius hos4NodeM hos4NodeA2)
    {u D φ : ℝ → ℝ} (h3 : IsModelH3 xR Dmin Dmax u D) (hu_cd : ContDiff ℝ 9 u)
    (h4 : IsModelH4 φ) {c z fCont : ℝ → ℝ → ℝ}
    (hc_per : ∀ t : ℝ, Function.Periodic (fun x ↦ c x t) xR)
    (hc_xcd : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 9 (fun x ↦ c x t))
    (hz_per : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ z x t) xR ∧
      ContDiff ℝ 9 (fun x ↦ z x t))
    (hc_tcd : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 2 (fun τ ↦ c x τ) t)
    (hphi_tcd : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 2 (fun τ ↦ φ (c x τ)) t)
    (hcx_tcd : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 1 (fun τ ↦ deriv (fun y ↦ c y τ) x) t)
    (hc_xcont : ∀ k ≤ 9, ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun y ↦ c y p.2) p.1) (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hz_xcont : ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDeriv 9 (fun y ↦ z y p.2) p.1) (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hc_t1cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ c p.1 τ) p.2) (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hc_t2cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (fun τ ↦ c p.1 τ) p.2) (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hphi_t2cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (fun τ ↦ φ (c p.1 τ)) p.2) (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hcx_t1cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ deriv (fun y ↦ c y τ) p.1) p.2)
      (Set.Icc 0 xR ×ˢ Set.Icc 0 T))
    (hpde2 : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, deriv (fun y ↦ c y t) x = -(z x t / D x))
    (hpde1 : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      deriv (fun τ ↦ c x τ) t + deriv (fun τ ↦ φ (c x τ)) t +
        deriv (fun y ↦ z y t) x + deriv (fun y ↦ u y * c y t) x = fCont x t) :
    ∃ τ₀ K : ℝ, 0 < τ₀ ∧ 0 < K ∧
      ∀ (J N : ℕ) [NeZero J] {h dt : ℝ},
        h = xR / J → 0 < dt → dt ≤ τ₀ → (N : ℝ) * dt ≤ T →
        ∀ {C Z : ℕ → ZMod J → ℝ},
          (∀ i : ZMod J, C 0 i = c (gridNode xR J i.val) 0) →
          IsPeriodicSchemeSolution hos4StagM hos4StagA2 hos4NodeM h dt
            (avgInvOp J hos4NodeM hos4NodeA2 hmStar) φ
            (fun i ↦ u (gridNode xR J i.val)) (fun i ↦ D (gridCenter xR J i.val))
            (fun k i ↦ fCont (gridNode xR J i.val) (k * dt)) C Z N →
          ∑ n ∈ Finset.range N, dt * gridNormSq h
              (C (n + 1) - fun i ↦ c (gridNode xR J i.val) ((n + 1 : ℕ) * dt)) ≤
            K * (h ^ 16 + dt ^ 2) :=
  periodic_convergence_s8 hxR hT hm hmStar hos4StagM_sq_lt
    hos4StagM_sq hos4StagA2_eq hos4NodeM_sq hos4NodeA2_eq
    h3 hu_cd h4 hc_per hc_xcd hz_per hc_tcd hphi_tcd hcx_tcd
    hc_xcont hz_xcont hc_t1cont hc_t2cont hphi_t2cont hcx_t1cont hpde2 hpde1

end SmoothPdeConvergence

end Papers.arxiv_2507_06551
