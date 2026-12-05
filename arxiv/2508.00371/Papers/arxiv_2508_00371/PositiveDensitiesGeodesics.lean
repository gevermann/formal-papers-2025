module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Bauer, Alice Le Brigant, Cy Maor,
   "A Riemannian viewpoint on the Amari-Cencov α-connections and Proudman-Johnson equations",
   arXiv:2508.00371 (v1), https://arxiv.org/abs/2508.00371v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00371.PositiveDensities
public import Papers.arxiv_2508_00371.AlphaConnections

import Papers.arxiv_2508_00371.ProbMetricity
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Explicit $\nabla^{(\alpha)}$-Geodesics and Completeness Dichotomy on $\mathrm{Dens}_+(M)$

Formalization of **Corollary 3.6** (`alpha_v2.tex`, lines 522–538) and **Lemma 2.3(f)**
(`alpha_v2.tex`, lines 305–314) for `arXiv:2508.00371v1` under standard Lean axioms:
`densAlphaGeodesicOne`, `densAlphaGeoDom`, `densAlphaGeodesicNeOne`, global completeness for
$\alpha = 1$, uniqueness and maximal domain for $\alpha \ne 1$ via $(\Phi_\alpha \circ \mu)'' = 0$,
forward-time characterization `Ici_subset_densAlphaGeoDom_iff`, finite-time exit incompleteness
`not_geodesic_complete_densAlphaConn_of_ne_one`, and three `AddCircle (1 : ℝ)` errata witnesses.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_00371

open Bundle FiberBundle Filter Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold NNReal Topology

section GeodesicsOnDens

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

private lemma one_sub_ne {α : ℝ} (hα : α ≠ 1) : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm

private lemma sign_mul_abs_div_two {α : ℝ} (hα : α ≠ 1) :
    Real.sign (1 - α) * (|1 - α| / 2) = (1 - α) / 2 := by
  rcases lt_or_gt_of_ne (one_sub_ne hα) with h | h <;>
    simp [Real.sign_of_neg, Real.sign_of_pos, abs_of_neg, abs_of_pos, h]; ring

private lemma two_div_abs_mul_half' {α : ℝ} (hα : α ≠ 1) :
    (2 / |1 - α|) * ((1 - α) / 2) = Real.sign (1 - α) := by
  rcases lt_or_gt_of_ne (one_sub_ne hα) with h | h
  · rw [abs_of_neg h, Real.sign_of_neg h]; field_simp [h.ne]
  · rw [abs_of_pos h, Real.sign_of_pos h]; field_simp [h.ne']

private lemma isConst_of_hasDerivAt_zero_convex'' {f : ℝ → ℝ} {S : Set ℝ}
    (hS : Convex ℝ S) (hd : ∀ t ∈ S, HasDerivAt f 0 t) {t₀ t₁ : ℝ}
    (ht₀ : t₀ ∈ S) (ht₁ : t₁ ∈ S) : f t₁ = f t₀ := by
  have aux {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) : f a = f b := by
    have hsub := hS.ordConnected.out ha hb
    obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hab
      (fun t ht ↦ (hd t (hsub ht)).continuousAt.continuousWithinAt)
      fun t ht ↦ hd t (hsub (Ioo_subset_Icc_self ht))
    exact (sub_eq_zero.mp ((div_eq_zero_iff.mp hslope.symm).resolve_right
      (sub_ne_zero.mpr hab.ne'))).symm
  rcases lt_trichotomy t₁ t₀ with h | rfl | h
  exacts [aux ht₁ ht₀ h, rfl, (aux ht₀ ht₁ h).symm]

omit [FiniteDimensional ℝ E] in
private lemma funSMulₗ_mul_left' (f g : C^∞⟮I, M; ℝ⟯) (μ : SmoothForm I M ℝ k) :
    SmoothForm.funSMulₗ (f * g) μ = SmoothForm.funSMulₗ f (SmoothForm.funSMulₗ g μ) := by
  ext x v; simp [mul_assoc]

/-! ### Explicit geodesics for $\alpha = 1$ -/

/-- Explicit $\nabla^{(1)}$-geodesic on $\mathrm{Dens}_+(M)$ starting at $\mu_0$ with initial
velocity $a$: $\mu(t) = \Phi_1^{-1}(\Phi_1(\mu_0) + t\,T_{\mu_0}\Phi_1(a)) = e^{t a/\mu_0}\mu_0$.
-/
def densAlphaGeodesicOne [NeZero k] (o : Manifold.Orientation I M (Fin k))
    (lam μ₀ : PositiveDensity o) (a : SmoothForm I M ℝ k) (t : ℝ) : PositiveDensity o :=
  densPhiAlphaInv_one o lam (densPhiAlpha o 1 lam μ₀ + t • densPhiAlphaDeriv o 1 lam μ₀ a)

theorem densAlphaGeodesicOne_def [NeZero k] (o : Manifold.Orientation I M (Fin k))
    (lam μ₀ : PositiveDensity o) (a : SmoothForm I M ℝ k) (t : ℝ) :
    densAlphaGeodesicOne o lam μ₀ a t = densPhiAlphaInv_one o lam
      (densPhiAlpha o 1 lam μ₀ + t • densPhiAlphaDeriv o 1 lam μ₀ a) := (rfl)

@[grind =] theorem densPhiAlpha_densAlphaGeodesicOne [NeZero k]
    (o : Manifold.Orientation I M (Fin k)) (lam μ₀ : PositiveDensity o)
    (a : SmoothForm I M ℝ k) (t : ℝ) :
    densPhiAlpha o 1 lam (densAlphaGeodesicOne o lam μ₀ a t) =
      densPhiAlpha o 1 lam μ₀ + t • densPhiAlphaDeriv o 1 lam μ₀ a :=
  densPhiAlpha_densPhiAlphaInv_one o lam _

/-- Background-density-independent expression for `densAlphaGeodesicOne`:
$\mu(t) = \exp(t\, a / \mu_0)\,\mu_0$. -/
theorem toSmoothForm_densAlphaGeodesicOne_eq_funSMulₗ [NeZero k]
    (o : Manifold.Orientation I M (Fin k)) (lam μ₀ : PositiveDensity o)
    (a : SmoothForm I M ℝ k) (t : ℝ) :
    (densAlphaGeodesicOne o lam μ₀ a t).toSmoothForm =
      SmoothForm.funSMulₗ (smoothExp (t • smoothTopFormRatio o a μ₀)) μ₀.toSmoothForm := by
  rw [densAlphaGeodesicOne_def, toSmoothForm_densPhiAlphaInv_one, densPhiAlpha_one,
    densPhiAlphaDeriv_one, smoothExp_add, smoothExp_smoothLog, mul_comm, funSMulₗ_mul_left',
    funSMulₗ_smoothTopFormRatio]

@[simp, grind =] theorem densAlphaGeodesicOne_zero [NeZero k]
    (o : Manifold.Orientation I M (Fin k)) (lam μ₀ : PositiveDensity o)
    (a : SmoothForm I M ℝ k) : densAlphaGeodesicOne o lam μ₀ a 0 = μ₀ := by
  rw [densAlphaGeodesicOne_def, zero_smul, add_zero, densPhiAlphaInv_one_densPhiAlpha]

theorem densAlphaGeodesicOne_congr_lam [NeZero k] (o : Manifold.Orientation I M (Fin k))
    (lam₁ lam₂ μ₀ : PositiveDensity o) (a : SmoothForm I M ℝ k) (t : ℝ) :
    densAlphaGeodesicOne o lam₁ μ₀ a t = densAlphaGeodesicOne o lam₂ μ₀ a t :=
  PositiveDensity.ext <| by simp only [toSmoothForm_densAlphaGeodesicOne_eq_funSMulₗ]

/-! ### Maximal domain and explicit geodesics for $\alpha \ne 1$ -/

/-- Maximal existence domain in $\mathbb{R}$ for the $\nabla^{(\alpha)}$-geodesic starting at
$\mu_0$ with initial velocity $a$ when $\alpha \ne 1$. -/
def densAlphaGeoDom [NeZero k] (o : Manifold.Orientation I M (Fin k)) (α : ℝ)
    (lam μ₀ : PositiveDensity o) (a : SmoothForm I M ℝ k) : Set ℝ :=
  {t : ℝ | ∀ x : M, 0 < (smoothTopFormRatio o μ₀.toSmoothForm lam x) ^ ((1 - α) / 2) +
    t * ((1 - α) / 2) * (smoothTopFormRatio o μ₀.toSmoothForm lam x) ^ (-(1 + α) / 2) *
      smoothTopFormRatio o a lam x}

theorem densAlphaGeoDom_def [NeZero k] (o : Manifold.Orientation I M (Fin k)) (α : ℝ)
    (lam μ₀ : PositiveDensity o) (a : SmoothForm I M ℝ k) :
    densAlphaGeoDom o α lam μ₀ a = {t : ℝ | ∀ x : M,
      0 < (smoothTopFormRatio o μ₀.toSmoothForm lam x) ^ ((1 - α) / 2) +
        t * ((1 - α) / 2) * (smoothTopFormRatio o μ₀.toSmoothForm lam x) ^ (-(1 + α) / 2) *
          smoothTopFormRatio o a lam x} := (rfl)

/-- Background-density-independent characterization of `densAlphaGeoDom`. -/
theorem densAlphaGeoDom_iff [NeZero k] (o : Manifold.Orientation I M (Fin k)) (α : ℝ)
    (lam μ₀ : PositiveDensity o) (a : SmoothForm I M ℝ k) (t : ℝ) :
    t ∈ densAlphaGeoDom o α lam μ₀ a ↔
      ∀ x : M, 0 < 1 + t * ((1 - α) / 2) * smoothTopFormRatio o a μ₀ x := by
  refine forall_congr' fun x ↦ ?_
  have hu := smoothTopFormRatio_pos o μ₀ lam x
  have hp : (smoothTopFormRatio o μ₀.toSmoothForm lam x) ^ (-(1 + α) / 2) =
      (smoothTopFormRatio o μ₀.toSmoothForm lam x) ^ ((1 - α) / 2) *
        (smoothTopFormRatio o μ₀.toSmoothForm lam x)⁻¹ := by
    rw [← Real.rpow_neg_one _, ← Real.rpow_add hu]; congr 1; ring
  rw [show (smoothTopFormRatio o μ₀.toSmoothForm lam x) ^ ((1 - α) / 2) +
      t * ((1 - α) / 2) * (smoothTopFormRatio o μ₀.toSmoothForm lam x) ^ (-(1 + α) / 2) *
        smoothTopFormRatio o a lam x = (smoothTopFormRatio o μ₀.toSmoothForm lam x) ^
        ((1 - α) / 2) * (1 + t * ((1 - α) / 2) * smoothTopFormRatio o a μ₀ x) by
    rw [hp, smoothTopFormRatio_eq_div o a μ₀ lam x, div_eq_mul_inv]; ring]
  exact mul_pos_iff_of_pos_left (Real.rpow_pos_of_pos hu _)

theorem densAlphaGeoDom_smul_pos [NeZero k] (o : Manifold.Orientation I M (Fin k)) (α : ℝ)
    (lam μ₀ : PositiveDensity o) (a : SmoothForm I M ℝ k) {t : ℝ}
    (ht : t ∈ densAlphaGeoDom o α lam μ₀ a) (x : M) :
    0 < (1 + t • (((1 - α) / 2) • smoothTopFormRatio o a μ₀)) x := by
  simpa only [ContMDiffMap.coe_add, ContMDiffMap.coe_smul, ContMDiffMap.coe_one, Pi.add_apply,
    Pi.smul_apply, Pi.one_apply, smul_eq_mul, ← mul_assoc] using
    (densAlphaGeoDom_iff o α lam μ₀ a t).mp ht x

@[simp] theorem zero_mem_densAlphaGeoDom [NeZero k] (o : Manifold.Orientation I M (Fin k))
    (α : ℝ) (lam μ₀ : PositiveDensity o) (a : SmoothForm I M ℝ k) :
    (0 : ℝ) ∈ densAlphaGeoDom o α lam μ₀ a :=
  (densAlphaGeoDom_iff o α lam μ₀ a 0).mpr fun _ ↦ by norm_num

theorem convex_densAlphaGeoDom [NeZero k] (o : Manifold.Orientation I M (Fin k)) (α : ℝ)
    (lam μ₀ : PositiveDensity o) (a : SmoothForm I M ℝ k) :
    Convex ℝ (densAlphaGeoDom o α lam μ₀ a) := by
  intro t₁ ht₁ t₂ ht₂ c₁ c₂ hc₁ hc₂ hsum; rw [densAlphaGeoDom_iff] at ht₁ ht₂ ⊢; intro x
  have hlin : 1 + (c₁ • t₁ + c₂ • t₂) * ((1 - α) / 2) * smoothTopFormRatio o a μ₀ x =
      c₁ * (1 + t₁ * ((1 - α) / 2) * smoothTopFormRatio o a μ₀ x) +
        c₂ * (1 + t₂ * ((1 - α) / 2) * smoothTopFormRatio o a μ₀ x) := by
    simp only [smul_eq_mul]; linear_combination -hsum
  rw [hlin]; rcases eq_or_lt_of_le hc₁ with rfl | hc₁_pos
  · rw [zero_add] at hsum; subst hsum; simp [ht₂ x]
  · exact add_pos_of_pos_of_nonneg (mul_pos hc₁_pos (ht₁ x)) (mul_nonneg hc₂ (ht₂ x).le)

theorem isOpen_densAlphaGeoDom [NeZero k] [CompactSpace M]
    (o : Manifold.Orientation I M (Fin k)) (α : ℝ) (lam μ₀ : PositiveDensity o)
    (a : SmoothForm I M ℝ k) : IsOpen (densAlphaGeoDom o α lam μ₀ a) := by
  rw [isOpen_iff_mem_nhds]; intro t₀ ht₀; rw [densAlphaGeoDom_iff] at ht₀
  have hev : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ (univ : Set M),
      0 < 1 + t * ((1 - α) / 2) * smoothTopFormRatio o a μ₀ x :=
    isCompact_univ.eventually_forall_of_forall_eventually fun x _ ↦
      (continuous_const.add ((continuous_fst.mul continuous_const).mul ((map_continuous
        (smoothTopFormRatio o a μ₀)).comp continuous_snd))).continuousAt.eventually
          (lt_mem_nhds (ht₀ x))
  filter_upwards [hev] with t ht
  exact (densAlphaGeoDom_iff o α lam μ₀ a t).mpr fun x ↦ ht x trivial

private lemma densPhiAlpha_ray_apply_eq [NeZero k] (o : Manifold.Orientation I M (Fin k))
    {α : ℝ} (hα : α ≠ 1) (lam μ₀ : PositiveDensity o) (a : SmoothForm I M ℝ k) (t : ℝ) (x : M) :
    (densPhiAlpha o α lam μ₀ + t • densPhiAlphaDeriv o α lam μ₀ a) x =
      (2 / |1 - α|) * ((smoothTopFormRatio o μ₀.toSmoothForm lam x) ^ ((1 - α) / 2) +
        t * ((1 - α) / 2) * (smoothTopFormRatio o μ₀.toSmoothForm lam x) ^ (-(1 + α) / 2) *
          smoothTopFormRatio o a lam x) := by
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, densPhiAlpha_apply_ne_one o hα, densPhiAlphaDeriv_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h hα]
  rw [mul_add]; congr 1; rw [← two_div_abs_mul_half' hα]; ring

theorem densPhiAlpha_ray_pos [NeZero k] (o : Manifold.Orientation I M (Fin k))
    {α : ℝ} (hα : α ≠ 1) (lam μ₀ : PositiveDensity o) (a : SmoothForm I M ℝ k)
    {t : ℝ} (ht : t ∈ densAlphaGeoDom o α lam μ₀ a) (x : M) :
    0 < (densPhiAlpha o α lam μ₀ + t • densPhiAlphaDeriv o α lam μ₀ a) x := by
  rw [densPhiAlpha_ray_apply_eq o hα]
  exact mul_pos (div_pos two_pos (abs_pos.mpr (one_sub_ne hα))) (ht x)

/-- Explicit $\nabla^{(\alpha)}$-geodesic on $\mathrm{Dens}_+(M)$ for $\alpha \ne 1$, evaluated via
$\Phi_\alpha^{-1}(\Phi_\alpha(\mu_0) + t\,T_{\mu_0}\Phi_\alpha(a))$ on `densAlphaGeoDom` and
falling back to $\mu_0$ outside. -/
def densAlphaGeodesicNeOne [NeZero k] (o : Manifold.Orientation I M (Fin k))
    {α : ℝ} (hα : α ≠ 1) (lam μ₀ : PositiveDensity o) (a : SmoothForm I M ℝ k)
    (t : ℝ) : PositiveDensity o :=
  @dite _ (t ∈ densAlphaGeoDom o α lam μ₀ a) (Classical.propDecidable _)
    (fun ht ↦ densPhiAlphaInv_ne_one o hα lam
      (densPhiAlpha o α lam μ₀ + t • densPhiAlphaDeriv o α lam μ₀ a)
      (densPhiAlpha_ray_pos o hα lam μ₀ a ht)) (fun _ ↦ μ₀)

theorem densAlphaGeodesicNeOne_def [NeZero k] (o : Manifold.Orientation I M (Fin k))
    {α : ℝ} (hα : α ≠ 1) (lam μ₀ : PositiveDensity o) (a : SmoothForm I M ℝ k) (t : ℝ) :
    densAlphaGeodesicNeOne o hα lam μ₀ a t =
      @dite _ (t ∈ densAlphaGeoDom o α lam μ₀ a) (Classical.propDecidable _)
        (fun ht ↦ densPhiAlphaInv_ne_one o hα lam
          (densPhiAlpha o α lam μ₀ + t • densPhiAlphaDeriv o α lam μ₀ a)
          (densPhiAlpha_ray_pos o hα lam μ₀ a ht)) (fun _ ↦ μ₀) := (rfl)

theorem densAlphaGeodesicNeOne_of_mem [NeZero k] (o : Manifold.Orientation I M (Fin k))
    {α : ℝ} (hα : α ≠ 1) (lam μ₀ : PositiveDensity o) (a : SmoothForm I M ℝ k)
    {t : ℝ} (ht : t ∈ densAlphaGeoDom o α lam μ₀ a) :
    densAlphaGeodesicNeOne o hα lam μ₀ a t = densPhiAlphaInv_ne_one o hα lam
      (densPhiAlpha o α lam μ₀ + t • densPhiAlphaDeriv o α lam μ₀ a)
      (densPhiAlpha_ray_pos o hα lam μ₀ a ht) := by
  rw [densAlphaGeodesicNeOne_def]; split_ifs; rfl

theorem densAlphaGeodesicNeOne_of_notMem [NeZero k] (o : Manifold.Orientation I M (Fin k))
    {α : ℝ} (hα : α ≠ 1) (lam μ₀ : PositiveDensity o) (a : SmoothForm I M ℝ k)
    {t : ℝ} (ht : t ∉ densAlphaGeoDom o α lam μ₀ a) :
    densAlphaGeodesicNeOne o hα lam μ₀ a t = μ₀ := by
  rw [densAlphaGeodesicNeOne_def]; split_ifs; rfl

@[simp, grind =] theorem densAlphaGeodesicNeOne_zero [NeZero k]
    (o : Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam μ₀ : PositiveDensity o) (a : SmoothForm I M ℝ k) :
    densAlphaGeodesicNeOne o hα lam μ₀ a 0 = μ₀ := by
  apply (densPhiAlphaEquiv_ne_one o hα lam).injective; refine Subtype.ext ?_; ext x
  simp [densAlphaGeodesicNeOne_of_mem o hα lam μ₀ a (zero_mem_densAlphaGeoDom o α lam μ₀ a)]

theorem densPhiAlpha_densAlphaGeodesicNeOne_of_mem [NeZero k]
    (o : Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam μ₀ : PositiveDensity o) (a : SmoothForm I M ℝ k)
    {t : ℝ} (ht : t ∈ densAlphaGeoDom o α lam μ₀ a) :
    densPhiAlpha o α lam (densAlphaGeodesicNeOne o hα lam μ₀ a t) =
      densPhiAlpha o α lam μ₀ + t • densPhiAlphaDeriv o α lam μ₀ a := by
  rw [densAlphaGeodesicNeOne_of_mem o hα lam μ₀ a ht, densPhiAlpha_densPhiAlphaInv_ne_one]

/-- Background-density-independent expression for `densAlphaGeodesicNeOne` on `densAlphaGeoDom`:
$\mu(t) = (1 + t \frac{1-\alpha}{2} \frac{a}{\mu_0})^{2/(1-\alpha)} \mu_0$. -/
theorem toSmoothForm_densAlphaGeodesicNeOne_of_mem [NeZero k]
    (o : Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam μ₀ : PositiveDensity o) (a : SmoothForm I M ℝ k)
    {t : ℝ} (ht : t ∈ densAlphaGeoDom o α lam μ₀ a) :
    (densAlphaGeodesicNeOne o hα lam μ₀ a t).toSmoothForm = SmoothForm.funSMulₗ
      (smoothRpow (1 + t • (((1 - α) / 2) • smoothTopFormRatio o a μ₀))
        (densAlphaGeoDom_smul_pos o α lam μ₀ a ht) (2 / (1 - α))) μ₀.toSmoothForm := by
  rw [densAlphaGeodesicNeOne_of_mem o hα lam μ₀ a ht, toSmoothForm_densPhiAlphaInv_ne_one,
    ← funSMulₗ_smoothTopFormRatio o μ₀.toSmoothForm lam, ← funSMulₗ_mul_left']
  refine congrArg (fun f ↦ SmoothForm.funSMulₗ f lam.toSmoothForm) ?_; ext x
  have hu := smoothTopFormRatio_pos o μ₀ lam x; have h1 := one_sub_ne hα
  have hdom := (densAlphaGeoDom_iff o α lam μ₀ a t).mp ht x
  simp only [ContMDiffMap.coe_mul, ContMDiffMap.coe_smul, ContMDiffMap.coe_add,
    ContMDiffMap.coe_one, Pi.mul_apply, Pi.smul_apply, Pi.add_apply, Pi.one_apply, smul_eq_mul,
    smoothRpow_apply]
  have hinner : (|1 - α| / 2) *
      (densPhiAlpha o α lam μ₀ x + t * densPhiAlphaDeriv o α lam μ₀ a x) =
      (smoothTopFormRatio o μ₀.toSmoothForm lam x) ^ ((1 - α) / 2) *
        (1 + t * (((1 - α) / 2) * smoothTopFormRatio o a μ₀ x)) := by
    rw [densPhiAlpha_apply_ne_one o hα, densPhiAlphaDeriv_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h hα, mul_add]
    have hc : (|1 - α| / 2) * (2 / |1 - α|) = 1 := by field_simp [abs_ne_zero.mpr h1]
    have hp : (smoothTopFormRatio o μ₀.toSmoothForm lam x) ^ (-(1 + α) / 2) =
        (smoothTopFormRatio o μ₀.toSmoothForm lam x) ^ ((1 - α) / 2) *
          (smoothTopFormRatio o μ₀.toSmoothForm lam x)⁻¹ := by
      rw [← Real.rpow_neg_one _, ← Real.rpow_add hu]; congr 1; ring
    rw [← mul_assoc, hc, one_mul, hp, smoothTopFormRatio_eq_div o a μ₀ lam x,
      ← sign_mul_abs_div_two hα, div_eq_mul_inv (smoothTopFormRatio o a lam x)]; ring
  change ((|1 - α| / 2) *
      (densPhiAlpha o α lam μ₀ x + t * densPhiAlphaDeriv o α lam μ₀ a x)) ^ (2 / (1 - α)) = _
  rw [hinner, Real.mul_rpow (Real.rpow_pos_of_pos hu _).le (by simpa [mul_assoc] using hdom.le),
    ← Real.rpow_mul hu.le, show ((1 - α) / 2) * (2 / (1 - α)) = 1 by field_simp [h1],
    Real.rpow_one]; ring

/-! ### Derivatives of $\Phi_\alpha \circ \mu$ along geodesics and uniqueness -/

/-- Chain rule for $t \mapsto \Phi_\alpha(\mu(t))$ along any differentiable curve $\mu$ in
$\mathrm{Dens}_+(M)$ for all $\alpha \in \mathbb{R}$. -/
theorem hasDerivAt_densPhiAlpha_comp [NeZero k] (o : Manifold.Orientation I M (Fin k))
    (α : ℝ) (lam : PositiveDensity o) {μ : ℝ → PositiveDensity o} {μ' : SmoothForm I M ℝ k}
    {t : ℝ} (hμ : HasSmoothFormDerivAt (fun s ↦ (μ s).toSmoothForm) μ' t) (x : M) :
    HasDerivAt (fun s ↦ densPhiAlpha o α lam (μ s) x)
      (densPhiAlphaDeriv o α lam (μ t) μ' x) t := by
  have hr := (hasSmoothFormDerivAt_iff_smoothTopFormRatio o lam _ μ' t).mp hμ x
  have hu := smoothTopFormRatio_pos o (μ t) lam x
  by_cases hα : α = 1
  · subst hα; simp_rw [densPhiAlpha_apply_one, densPhiAlphaDeriv_one]
    exact (hr.log hu.ne').congr_deriv (by rw [smoothTopFormRatio_eq_div o μ' (μ t) lam x])
  · simp_rw [densPhiAlpha_apply_ne_one o hα]
    rw [densPhiAlphaDeriv_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hα]
    refine ((hr.rpow_const (p := (1 - α) / 2) (Or.inl hu.ne')).const_mul
      (2 / |1 - α|)).congr_deriv ?_
    rw [show (1 - α) / 2 - 1 = -(1 + α) / 2 by ring, ← two_div_abs_mul_half' hα]; ring

/-- Along any $\nabla^{(\alpha)}$-geodesic $\mu$, the second derivative
$(\Phi_\alpha \circ \mu)''$ vanishes identically for all $\alpha \in \mathbb{R}$. -/
theorem hasDerivAt_densPhiAlphaDeriv_zero_of_isDensAlphaGeodesicWith [NeZero k]
    (o : Manifold.Orientation I M (Fin k)) (α : ℝ) (lam : PositiveDensity o)
    {μ : ℝ → PositiveDensity o} {μ' μ'' : ℝ → SmoothForm I M ℝ k} {S : Set ℝ}
    (hgeo : IsDensAlphaGeodesicWith o α μ μ' μ'' S) {t : ℝ} (ht : t ∈ S) (x : M) :
    HasDerivAt (fun s ↦ densPhiAlphaDeriv o α lam (μ s) (μ' s) x) 0 t := by
  rw [isDensAlphaGeodesicWith_def, hasDensCurveJetsOn_def] at hgeo
  have hr := (hasSmoothFormDerivAt_iff_smoothTopFormRatio o lam _ _ t).mp (hgeo.1.1 t ht) x
  have hv := (hasSmoothFormDerivAt_iff_smoothTopFormRatio o lam _ _ t).mp (hgeo.1.2.1 t ht) x
  have hu := smoothTopFormRatio_pos o (μ t) lam x
  have hacc : smoothTopFormRatio o (μ'' t) lam x = ((1 + α) / 2) * (smoothTopFormRatio o
      (μ' t) lam x / smoothTopFormRatio o (μ t).toSmoothForm lam x) *
      smoothTopFormRatio o (μ' t) lam x := by
    rw [hgeo.2 t ht, smoothTopFormRatio_smul, smoothTopFormRatio_funSMulₗ_left]
    simp only [ContMDiffMap.coe_smul, ContMDiffMap.coe_mul, Pi.smul_apply, Pi.mul_apply,
      smul_eq_mul, smoothTopFormRatio_eq_div o (μ' t) (μ t) lam x]; ring
  by_cases hα : α = 1
  · subst hα; have heq : (fun s ↦ densPhiAlphaDeriv o 1 lam (μ s) (μ' s) x) = fun s ↦
        smoothTopFormRatio o (μ' s) lam x / smoothTopFormRatio o (μ s).toSmoothForm lam x :=
      funext fun s ↦ by rw [densPhiAlphaDeriv_one, smoothTopFormRatio_eq_div o (μ' s) (μ s) lam x]
    rw [heq]; refine (hv.div hr hu.ne').congr_deriv ?_; rw [hacc]; field_simp [hu.ne']; ring
  · simp_rw [densPhiAlphaDeriv_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hα]
    refine (((hr.rpow_const (p := -(1 + α) / 2) (Or.inl hu.ne')).mul hv).const_mul
      (Real.sign (1 - α))).congr_deriv ?_
    rw [hacc, Real.rpow_sub_one hu.ne']; field_simp [hu.ne']; ring

private lemma densPhiAlpha_affine_of_isDensAlphaGeodesicWith [NeZero k]
    (o : Manifold.Orientation I M (Fin k)) (α : ℝ) (lam μ₀ : PositiveDensity o)
    (a : SmoothForm I M ℝ k) {μ : ℝ → PositiveDensity o} {μ' μ'' : ℝ → SmoothForm I M ℝ k}
    {S : Set ℝ} (hS : Convex ℝ S) (h0 : (0 : ℝ) ∈ S)
    (hgeo : IsDensAlphaGeodesicWith o α μ μ' μ'' S) (hμ0 : μ 0 = μ₀) (hμ'0 : μ' 0 = a)
    {t : ℝ} (ht : t ∈ S) :
    densPhiAlpha o α lam (μ t) = densPhiAlpha o α lam μ₀ + t • densPhiAlphaDeriv o α lam μ₀ a := by
  ext x; have hgeo' := hgeo; rw [isDensAlphaGeodesicWith_def, hasDensCurveJetsOn_def] at hgeo'
  have hv_const (s : ℝ) (hs : s ∈ S) :
      densPhiAlphaDeriv o α lam (μ s) (μ' s) x = densPhiAlphaDeriv o α lam μ₀ a x := by
    simpa [hμ0, hμ'0] using isConst_of_hasDerivAt_zero_convex'' hS
      (fun u hu ↦ hasDerivAt_densPhiAlphaDeriv_zero_of_isDensAlphaGeodesicWith o α lam hgeo hu x)
      h0 hs
  have hdiff_zero (s : ℝ) (hs : s ∈ S) :
      HasDerivAt (fun u ↦ densPhiAlpha o α lam (μ u) x - u * densPhiAlphaDeriv o α lam μ₀ a x)
        0 s := by
    have h1 := hasDerivAt_densPhiAlpha_comp o α lam (hgeo'.1.1 s hs) x
    rw [hv_const s hs] at h1
    simpa only [id_eq, one_mul, sub_self] using
      h1.fun_sub ((hasDerivAt_id s).mul_const (densPhiAlphaDeriv o α lam μ₀ a x))
  have hc := isConst_of_hasDerivAt_zero_convex'' hS hdiff_zero h0 ht
  simp only [zero_mul, sub_zero, hμ0] at hc
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]; linarith

/-! ### Geodesic verification and uniqueness for $\alpha = 1$ -/

/-- Explicit verification of `IsDensAlphaGeodesicWith` for `densAlphaGeodesicOne` on `Set.univ`.
-/
theorem isDensAlphaGeodesicWith_densAlphaGeodesicOne [NeZero k]
    (o : Manifold.Orientation I M (Fin k)) (lam μ₀ : PositiveDensity o)
    (a : SmoothForm I M ℝ k) :
    let μ := densAlphaGeodesicOne o lam μ₀ a
    let r := smoothTopFormRatio o a μ₀
    let μ' : ℝ → SmoothForm I M ℝ k := fun t ↦ SmoothForm.funSMulₗ r (μ t).toSmoothForm
    let μ'' : ℝ → SmoothForm I M ℝ k := fun t ↦ SmoothForm.funSMulₗ (r * r) (μ t).toSmoothForm
    IsDensAlphaGeodesicWith o 1 μ μ' μ'' Set.univ := by
  intro μ r μ' μ''
  have hμ (t : ℝ) (x : M) : smoothTopFormRatio o (μ t).toSmoothForm μ₀ x = Real.exp (t * r x) := by
    rw [show μ t = densAlphaGeodesicOne o lam μ₀ a t from rfl,
      toSmoothForm_densAlphaGeodesicOne_eq_funSMulₗ, smoothTopFormRatio_funSMulₗ, smoothExp_apply]
    rfl
  have hμ' (t : ℝ) (x : M) : smoothTopFormRatio o (μ' t) μ₀ x = r x * Real.exp (t * r x) := by
    simp [μ', smoothTopFormRatio_funSMulₗ_left, hμ]
  have hμ'' (t : ℝ) (x : M) :
      smoothTopFormRatio o (μ'' t) μ₀ x = r x * r x * Real.exp (t * r x) := by
    simp [μ'', smoothTopFormRatio_funSMulₗ_left, hμ]
  rw [isDensAlphaGeodesicWith_def, hasDensCurveJetsOn_def]
  refine ⟨⟨fun t _ ↦ ?_, fun t _ ↦ ?_, fun lam₀ ↦ ?_⟩, fun t _ ↦ ?_⟩
  · rw [hasSmoothFormDerivAt_iff_smoothTopFormRatio o μ₀]; intro x; simp_rw [hμ, hμ']
    exact (((hasDerivAt_id t).mul_const (r x)).exp).congr_deriv (by simp; ring)
  · rw [hasSmoothFormDerivAt_iff_smoothTopFormRatio o μ₀]; intro x; simp_rw [hμ', hμ'']
    exact ((((hasDerivAt_id t).mul_const (r x)).exp).const_mul (r x)).congr_deriv (by simp; ring)
  · have hr0 : Continuous fun p : ℝ × M ↦ smoothTopFormRatio o μ₀.toSmoothForm lam₀ p.2 :=
      (map_continuous (smoothTopFormRatio o μ₀.toSmoothForm lam₀)).comp continuous_snd
    have hr : Continuous fun p : ℝ × M ↦ r p.2 := (map_continuous r).comp continuous_snd
    have hexp : Continuous fun p : ℝ × M ↦ Real.exp (p.1 * r p.2) :=
      Real.continuous_exp.comp (continuous_fst.mul hr)
    refine ⟨(hexp.mul hr0).continuousOn.congr fun p _ ↦ ?_,
      ((hr.mul hexp).mul hr0).continuousOn.congr fun p _ ↦ ?_,
      (((hr.mul hr).mul hexp).mul hr0).continuousOn.congr fun p _ ↦ ?_⟩ <;>
    · rw [← smoothTopFormRatio_mul_ratio o _ μ₀ lam₀, ContMDiffMap.coe_mul, Pi.mul_apply]
      first | rw [hμ]; rfl | rw [hμ']; rfl | rw [hμ'']; rfl
  · rw [smoothTopFormRatio_eq_of_funSMulₗ o rfl, show (1 + (1 : ℝ)) / 2 = 1 by norm_num, one_smul]
    exact funSMulₗ_mul_left' r r (μ t).toSmoothForm

/-- `densAlphaGeodesicOne o lam μ₀ a` is a global $\nabla^{(1)}$-geodesic on `Set.univ`. -/
theorem isDensAlphaGeodesic_densAlphaGeodesicOne [NeZero k]
    (o : Manifold.Orientation I M (Fin k)) (lam μ₀ : PositiveDensity o)
    (a : SmoothForm I M ℝ k) :
    IsDensAlphaGeodesic o 1 (densAlphaGeodesicOne o lam μ₀ a) Set.univ :=
  (isDensAlphaGeodesic_def _ _ _ _).mpr
    ⟨_, _, isDensAlphaGeodesicWith_densAlphaGeodesicOne o lam μ₀ a⟩

/-- Initial velocity of `densAlphaGeodesicOne o lam μ₀ a` at `t = 0` equals `a`. -/
theorem hasSmoothFormDerivAt_densAlphaGeodesicOne_zero [NeZero k]
    (o : Manifold.Orientation I M (Fin k)) (lam μ₀ : PositiveDensity o)
    (a : SmoothForm I M ℝ k) :
    HasSmoothFormDerivAt (fun t ↦ (densAlphaGeodesicOne o lam μ₀ a t).toSmoothForm) a 0 := by
  have hw := isDensAlphaGeodesicWith_densAlphaGeodesicOne o lam μ₀ a
  rw [isDensAlphaGeodesicWith_def, hasDensCurveJetsOn_def] at hw
  simpa only [densAlphaGeodesicOne_zero, funSMulₗ_smoothTopFormRatio] using hw.1.1 0 (mem_univ 0)

/-- **Corollary 3.6 ($\alpha = 1$, uniqueness and completeness):** any $\nabla^{(1)}$-geodesic on a
convex set $S$ containing $0$ with $\mu(0) = \mu_0$ and $\dot{\mu}(0) = a$ agrees with
`densAlphaGeodesicOne o lam μ₀ a` on $S$. -/
theorem eq_densAlphaGeodesicOne_of_isDensAlphaGeodesic [NeZero k]
    (o : Manifold.Orientation I M (Fin k)) (lam μ₀ : PositiveDensity o)
    (a : SmoothForm I M ℝ k) {μ : ℝ → PositiveDensity o} {S : Set ℝ}
    (hS : Convex ℝ S) (h0 : (0 : ℝ) ∈ S) (hgeo : IsDensAlphaGeodesic o 1 μ S)
    (hμ0 : μ 0 = μ₀) (hμ'0 : HasSmoothFormDerivAt (fun t ↦ (μ t).toSmoothForm) a 0) :
    ∀ t ∈ S, μ t = densAlphaGeodesicOne o lam μ₀ a t := by
  obtain ⟨μ', μ'', hw⟩ := (isDensAlphaGeodesic_def _ _ _ _).mp hgeo; have hw' := hw
  rw [isDensAlphaGeodesicWith_def, hasDensCurveJetsOn_def] at hw'
  have hinit : μ' 0 = a := (hw'.1.1 0 h0).unique hμ'0
  intro t ht; exact (densPhiAlphaInv_one_densPhiAlpha o lam (μ t)).symm.trans (congrArg
    (densPhiAlphaInv_one o lam)
    (densPhiAlpha_affine_of_isDensAlphaGeodesicWith o 1 lam μ₀ a hS h0 hw hμ0 hinit ht))

/-! ### Geodesic verification and uniqueness for $\alpha \ne 1$ -/

/-- Explicit verification of `IsDensAlphaGeodesicWith` for `densAlphaGeodesicNeOne` on
`densAlphaGeoDom`. -/
theorem isDensAlphaGeodesicWith_densAlphaGeodesicNeOne [NeZero k] [CompactSpace M]
    (o : Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam μ₀ : PositiveDensity o) (a : SmoothForm I M ℝ k) :
    let S := densAlphaGeoDom o α lam μ₀ a
    let r := smoothTopFormRatio o a μ₀
    let c := ((1 - α) / 2) • r
    let μ := densAlphaGeodesicNeOne o hα lam μ₀ a
    let μ' : ℝ → SmoothForm I M ℝ k := fun t ↦
      @dite _ (t ∈ S) (Classical.propDecidable _)
        (fun ht ↦ SmoothForm.funSMulₗ (r * smoothRpow (1 + t • c)
          (densAlphaGeoDom_smul_pos o α lam μ₀ a ht) ((1 + α) / (1 - α))) μ₀.toSmoothForm)
        (fun _ ↦ 0)
    let μ'' : ℝ → SmoothForm I M ℝ k := fun t ↦
      @dite _ (t ∈ S) (Classical.propDecidable _)
        (fun ht ↦ SmoothForm.funSMulₗ (((1 + α) / 2) • (r * r * smoothRpow (1 + t • c)
          (densAlphaGeoDom_smul_pos o α lam μ₀ a ht) (2 * α / (1 - α)))) μ₀.toSmoothForm)
        (fun _ ↦ 0)
    IsDensAlphaGeodesicWith o α μ μ' μ'' S := by
  intro S r c μ μ' μ''
  have hS_open : IsOpen S := isOpen_densAlphaGeoDom o α lam μ₀ a; have h1 := one_sub_ne hα
  have hf_eq (t : ℝ) (x : M) : (1 + t • c) x = 1 + t * ((1 - α) / 2) * r x := by
    simp only [c, ContMDiffMap.coe_add, ContMDiffMap.coe_smul, ContMDiffMap.coe_one,
      Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]; ring
  have hμ {t : ℝ} (ht : t ∈ S) (x : M) :
      smoothTopFormRatio o (μ t).toSmoothForm μ₀ x =
        (1 + t * ((1 - α) / 2) * r x) ^ (2 / (1 - α)) := by
    rw [show μ t = densAlphaGeodesicNeOne o hα lam μ₀ a t from rfl,
      toSmoothForm_densAlphaGeodesicNeOne_of_mem o hα lam μ₀ a ht,
      smoothTopFormRatio_funSMulₗ, smoothRpow_apply, hf_eq]
  have hμ' {t : ℝ} (ht : t ∈ S) (x : M) :
      smoothTopFormRatio o (μ' t) μ₀ x =
        r x * (1 + t * ((1 - α) / 2) * r x) ^ ((1 + α) / (1 - α)) := by
    dsimp only [μ']; split_ifs; simp [smoothTopFormRatio_funSMulₗ, smoothRpow_apply, hf_eq]
  have hμ'' {t : ℝ} (ht : t ∈ S) (x : M) : smoothTopFormRatio o (μ'' t) μ₀ x =
      ((1 + α) / 2) * (r x * r x * (1 + t * ((1 - α) / 2) * r x) ^ (2 * α / (1 - α))) := by
    dsimp only [μ'']; split_ifs; simp [smoothTopFormRatio_funSMulₗ, smoothRpow_apply, hf_eq]
  have hlin (t : ℝ) (x : M) :
      HasDerivAt (fun s ↦ 1 + s * ((1 - α) / 2) * r x) (((1 - α) / 2) * r x) t := by
    simpa only [id_eq, one_mul, mul_assoc] using
      ((hasDerivAt_id t).mul_const (((1 - α) / 2) * r x)).const_add 1
  rw [isDensAlphaGeodesicWith_def, hasDensCurveJetsOn_def]
  refine ⟨⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun lam₀ ↦ ?_⟩, fun t ht ↦ ?_⟩
  · rw [hasSmoothFormDerivAt_iff_smoothTopFormRatio o μ₀]; intro x
    have hpos := (densAlphaGeoDom_iff o α lam μ₀ a t).mp ht x
    refine (((hlin t x).rpow_const (p := 2 / (1 - α)) (Or.inl hpos.ne')).congr_of_eventuallyEq
      (by filter_upwards [hS_open.mem_nhds ht] with s hs using hμ hs x)).congr_deriv ?_
    rw [hμ' ht x, show 2 / (1 - α) - 1 = (1 + α) / (1 - α) by field_simp [h1]; ring]
    field_simp [h1]
  · rw [hasSmoothFormDerivAt_iff_smoothTopFormRatio o μ₀]; intro x
    have hpos := (densAlphaGeoDom_iff o α lam μ₀ a t).mp ht x
    refine ((((hlin t x).rpow_const (p := (1 + α) / (1 - α))
      (Or.inl hpos.ne')).const_mul (r x)).congr_of_eventuallyEq
      (by filter_upwards [hS_open.mem_nhds ht] with s hs using hμ' hs x)).congr_deriv ?_
    rw [hμ'' ht x, show (1 + α) / (1 - α) - 1 = 2 * α / (1 - α) by field_simp [h1]; ring]
    field_simp [h1]
  · have hr0 : Continuous fun p : ℝ × M ↦ smoothTopFormRatio o μ₀.toSmoothForm lam₀ p.2 :=
      (map_continuous (smoothTopFormRatio o μ₀.toSmoothForm lam₀)).comp continuous_snd
    have hr : Continuous fun p : ℝ × M ↦ r p.2 := (map_continuous r).comp continuous_snd
    have hf : Continuous fun p : ℝ × M ↦ 1 + p.1 * ((1 - α) / 2) * r p.2 :=
      continuous_const.add ((continuous_fst.mul continuous_const).mul hr)
    have hp : ∀ p ∈ S ×ˢ (univ : Set M), 0 < 1 + p.1 * ((1 - α) / 2) * r p.2 :=
      fun p hp ↦ (densAlphaGeoDom_iff o α lam μ₀ a p.1).mp hp.1 p.2
    refine ⟨((hf.continuousOn.rpow_const (p := 2 / (1 - α))
        fun p q ↦ Or.inl (hp p q).ne').mul hr0.continuousOn).congr fun p q ↦ ?_,
      ((hr.continuousOn.mul (hf.continuousOn.rpow_const (p := (1 + α) / (1 - α))
        fun p q ↦ Or.inl (hp p q).ne')).mul hr0.continuousOn).congr fun p q ↦ ?_,
      (((continuousOn_const (c := (1 + α) / 2)).mul ((hr.continuousOn.mul hr.continuousOn).mul
        (hf.continuousOn.rpow_const (p := 2 * α / (1 - α))
          fun p q ↦ Or.inl (hp p q).ne'))).mul hr0.continuousOn).congr fun p q ↦ ?_⟩ <;>
    · rw [← smoothTopFormRatio_mul_ratio o _ μ₀ lam₀, ContMDiffMap.coe_mul, Pi.mul_apply]
      first | rw [hμ q.1 p.2]; rfl | rw [hμ' q.1 p.2]; rfl | rw [hμ'' q.1 p.2]; rfl
  · rw [← funSMulₗ_smoothTopFormRatio o (μ'' t) μ₀, ← funSMulₗ_smoothTopFormRatio o
      (((1 + α) / 2) • SmoothForm.funSMulₗ (smoothTopFormRatio o (μ' t) (μ t)) (μ' t)) μ₀]
    refine congrArg (fun f ↦ SmoothForm.funSMulₗ f μ₀.toSmoothForm) ?_; ext x
    have hpos := (densAlphaGeoDom_iff o α lam μ₀ a t).mp ht x
    rw [hμ'' ht x, smoothTopFormRatio_smul, smoothTopFormRatio_funSMulₗ_left]
    simp only [ContMDiffMap.coe_smul, ContMDiffMap.coe_mul, Pi.smul_apply, Pi.mul_apply,
      smul_eq_mul, smoothTopFormRatio_eq_div o (μ' t) (μ t) μ₀ x, hμ ht x, hμ' ht x]
    rw [← show (1 + t * ((1 - α) / 2) * r x) ^ ((1 + α) / (1 - α)) *
        (1 + t * ((1 - α) / 2) * r x) ^ ((1 + α) / (1 - α)) /
        (1 + t * ((1 - α) / 2) * r x) ^ (2 / (1 - α)) =
        (1 + t * ((1 - α) / 2) * r x) ^ (2 * α / (1 - α)) by
      rw [← Real.rpow_add hpos, ← Real.rpow_sub hpos]; congr 1; field_simp [h1]; ring]
    ring

/-- `densAlphaGeodesicNeOne o hα lam μ₀ a` is a $\nabla^{(\alpha)}$-geodesic on its maximal
domain `densAlphaGeoDom o α lam μ₀ a`. -/
theorem isDensAlphaGeodesic_densAlphaGeodesicNeOne [NeZero k] [CompactSpace M]
    (o : Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam μ₀ : PositiveDensity o) (a : SmoothForm I M ℝ k) :
    IsDensAlphaGeodesic o α (densAlphaGeodesicNeOne o hα lam μ₀ a)
      (densAlphaGeoDom o α lam μ₀ a) :=
  (isDensAlphaGeodesic_def _ _ _ _).mpr
    ⟨_, _, isDensAlphaGeodesicWith_densAlphaGeodesicNeOne o hα lam μ₀ a⟩

/-- Initial velocity of `densAlphaGeodesicNeOne o hα lam μ₀ a` at `t = 0` equals `a`. -/
theorem hasSmoothFormDerivAt_densAlphaGeodesicNeOne_zero [NeZero k] [CompactSpace M]
    (o : Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam μ₀ : PositiveDensity o) (a : SmoothForm I M ℝ k) :
    HasSmoothFormDerivAt (fun t ↦ (densAlphaGeodesicNeOne o hα lam μ₀ a t).toSmoothForm) a 0 := by
  have hw := isDensAlphaGeodesicWith_densAlphaGeodesicNeOne o hα lam μ₀ a
  rw [isDensAlphaGeodesicWith_def, hasDensCurveJetsOn_def] at hw
  have hd := hw.1.1 0 (zero_mem_densAlphaGeoDom o α lam μ₀ a)
  split_ifs at hd with hz
  · rw [hasSmoothFormDerivAt_iff_smoothTopFormRatio o μ₀] at hd ⊢; intro x
    simpa [smoothTopFormRatio_funSMulₗ, smoothRpow_apply] using hd x
  · exact absurd (zero_mem_densAlphaGeoDom o α lam μ₀ a) hz

/-- **Corollary 3.6 ($\alpha \ne 1$, uniqueness):** any $\nabla^{(\alpha)}$-geodesic on a convex
set $S$ containing $0$ with $\mu(0) = \mu_0$ and $\dot{\mu}(0) = a$ satisfies
$S \subseteq \mathrm{densAlphaGeoDom}$ and agrees with `densAlphaGeodesicNeOne` on $S$. -/
theorem eq_densAlphaGeodesicNeOne_of_isDensAlphaGeodesic [NeZero k]
    (o : Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam μ₀ : PositiveDensity o) (a : SmoothForm I M ℝ k) {μ : ℝ → PositiveDensity o}
    {S : Set ℝ} (hS : Convex ℝ S) (h0 : (0 : ℝ) ∈ S) (hgeo : IsDensAlphaGeodesic o α μ S)
    (hμ0 : μ 0 = μ₀) (hμ'0 : HasSmoothFormDerivAt (fun t ↦ (μ t).toSmoothForm) a 0) :
    S ⊆ densAlphaGeoDom o α lam μ₀ a ∧
      ∀ t ∈ S, μ t = densAlphaGeodesicNeOne o hα lam μ₀ a t := by
  obtain ⟨μ', μ'', hw⟩ := (isDensAlphaGeodesic_def _ _ _ _).mp hgeo; have hw' := hw
  rw [isDensAlphaGeodesicWith_def, hasDensCurveJetsOn_def] at hw'
  have hinit : μ' 0 = a := (hw'.1.1 0 h0).unique hμ'0
  have hsub : S ⊆ densAlphaGeoDom o α lam μ₀ a := fun t ht x ↦ by
    have hphi := densPhiAlpha_affine_of_isDensAlphaGeodesicWith o α lam μ₀ a hS h0 hw hμ0 hinit ht
    have hpos := densPhiAlpha_pos_of_ne_one o hα lam (μ t) x
    rw [hphi, densPhiAlpha_ray_apply_eq o hα] at hpos
    exact (mul_pos_iff_of_pos_left (div_pos two_pos (abs_pos.mpr (one_sub_ne hα)))).mp hpos
  refine ⟨hsub, fun t ht ↦ (densPhiAlphaEquiv_ne_one o hα lam).injective (Subtype.ext ?_)⟩
  simp only [densPhiAlphaEquiv_ne_one_apply,
    densPhiAlpha_affine_of_isDensAlphaGeodesicWith o α lam μ₀ a hS h0 hw hμ0 hinit ht,
    densPhiAlpha_densAlphaGeodesicNeOne_of_mem o hα lam μ₀ a (hsub ht)]

/-! ### Forward-time characterization and geodesic incompleteness ($\alpha \ne 1$) -/

/-- For $\alpha \ne 1$, the $\nabla^{(\alpha)}$-geodesic starting at $(\mu_0, a)$ exists for all
forward times $t \ge 0$ if and only if $(1 - \alpha)\,(a / \lambda) \ge 0$ everywhere on $M$. -/
theorem Ici_subset_densAlphaGeoDom_iff [NeZero k] (o : Manifold.Orientation I M (Fin k))
    {α : ℝ} (hα : α ≠ 1) (lam μ₀ : PositiveDensity o) (a : SmoothForm I M ℝ k) :
    Ici (0 : ℝ) ⊆ densAlphaGeoDom o α lam μ₀ a ↔
      ∀ x : M, 0 ≤ (1 - α) * smoothTopFormRatio o a lam x := by
  have hratio (x : M) : 0 ≤ (1 - α) * smoothTopFormRatio o a lam x ↔
      0 ≤ ((1 - α) / 2) * smoothTopFormRatio o a μ₀ x := by
    have hu := smoothTopFormRatio_pos o μ₀ lam x
    rw [smoothTopFormRatio_eq_div o a μ₀ lam x,
      show ((1 - α) / 2) * (smoothTopFormRatio o a lam x /
        smoothTopFormRatio o μ₀.toSmoothForm lam x) = ((1 - α) * smoothTopFormRatio o a lam x) *
        (2 * smoothTopFormRatio o μ₀.toSmoothForm lam x)⁻¹ by ring]
    exact (mul_nonneg_iff_of_pos_right (inv_pos.mpr (by positivity))).symm
  refine ⟨fun hsub x ↦ ?_, fun hnn t ht ↦ (densAlphaGeoDom_iff o α lam μ₀ a t).mpr fun x ↦
    by linarith [mul_nonneg (mem_Ici.mp ht) ((hratio x).mp (hnn x))]⟩
  rw [hratio]; by_contra hneg; push Not at hneg
  have ha_ne : smoothTopFormRatio o a μ₀ x ≠ 0 := fun h0 ↦ by simp [h0] at hneg
  let t : ℝ := -1 / (((1 - α) / 2) * smoothTopFormRatio o a μ₀ x)
  have hm := (densAlphaGeoDom_iff o α lam μ₀ a t).mp
    (hsub (div_pos_of_neg_of_neg (by norm_num) hneg).le) x
  have hz : 1 + t * ((1 - α) / 2) * smoothTopFormRatio o a μ₀ x = 0 := by
    dsimp only [t]; field_simp [hneg.ne, ha_ne]; ring
  linarith

/-- Specialization of `Ici_subset_densAlphaGeoDom_iff` for $\alpha < 1$. -/
theorem Ici_subset_densAlphaGeoDom_iff_of_lt_one [NeZero k]
    (o : Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α < 1)
    (lam μ₀ : PositiveDensity o) (a : SmoothForm I M ℝ k) :
    Ici (0 : ℝ) ⊆ densAlphaGeoDom o α lam μ₀ a ↔
      ∀ x : M, 0 ≤ smoothTopFormRatio o a lam x := by
  rw [Ici_subset_densAlphaGeoDom_iff o hα.ne lam μ₀ a]
  exact forall_congr' fun x ↦ mul_nonneg_iff_of_pos_left (sub_pos.mpr hα)

/-- **Lemma 2.3(f):** for $\alpha \in (-1, 1)$, the $\nabla^{(\alpha)}$-geodesic starting at
$(\mu_0, a)$ exists for all $t \ge 0$ iff $a / \lambda \ge 0$ everywhere on $M$. -/
theorem Ici_subset_densAlphaGeoDom_iff_of_mem_Ioo [NeZero k]
    (o : Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ∈ Ioo (-1 : ℝ) 1)
    (lam μ₀ : PositiveDensity o) (a : SmoothForm I M ℝ k) :
    Ici (0 : ℝ) ⊆ densAlphaGeoDom o α lam μ₀ a ↔
      ∀ x : M, 0 ≤ smoothTopFormRatio o a lam x :=
  Ici_subset_densAlphaGeoDom_iff_of_lt_one o hα.2 lam μ₀ a

/-- Specialization of `Ici_subset_densAlphaGeoDom_iff` for $\alpha > 1$ (sign reversal):
the geodesic exists for all $t \ge 0$ iff $a / \lambda \le 0$ everywhere on $M$. -/
theorem Ici_subset_densAlphaGeoDom_iff_of_one_lt [NeZero k]
    (o : Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : 1 < α)
    (lam μ₀ : PositiveDensity o) (a : SmoothForm I M ℝ k) :
    Ici (0 : ℝ) ⊆ densAlphaGeoDom o α lam μ₀ a ↔
      ∀ x : M, smoothTopFormRatio o a lam x ≤ 0 := by
  rw [Ici_subset_densAlphaGeoDom_iff o hα.ne' lam μ₀ a]; have hneg : 1 - α < 0 := sub_neg.mpr hα
  exact forall_congr' fun x ↦ ⟨fun h ↦ by_contra fun hp ↦ by
    linarith [mul_neg_of_neg_of_pos hneg (not_le.mp hp)], fun _ ↦ by nlinarith⟩

/-- Finite-time exit criterion: whenever $(1 - \alpha)\,(a / \lambda)(x_0) < 0$ at some point
$x_0 \in M$, no $\nabla^{(\alpha)}$-geodesic starting at $(\mu_0, a)$ can exist on all of
`Ici (0 : ℝ)`. -/
theorem not_exists_isDensAlphaGeodesic_Ici_of_neg [NeZero k]
    (o : Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam μ₀ : PositiveDensity o) (a : SmoothForm I M ℝ k) {x₀ : M}
    (hx₀ : (1 - α) * smoothTopFormRatio o a lam x₀ < 0) :
    ¬ ∃ μ : ℝ → PositiveDensity o, IsDensAlphaGeodesic o α μ (Ici 0) ∧
      μ 0 = μ₀ ∧ HasSmoothFormDerivAt (fun t ↦ (μ t).toSmoothForm) a 0 := by
  rintro ⟨μ, hgeo, hμ0, hμ'0⟩
  have hsub := (eq_densAlphaGeodesicNeOne_of_isDensAlphaGeodesic o hα lam μ₀ a
    (convex_Ici 0) self_mem_Ici hgeo hμ0 hμ'0).1
  linarith [(Ici_subset_densAlphaGeoDom_iff o hα lam μ₀ a).mp hsub x₀]

/-- For every $\alpha \ne 1$ and any positive density $\mu_0$ on a nonempty manifold, there exists
an initial velocity $a$ whose $\nabla^{(\alpha)}$-geodesic fails to extend to `Ici 0`. -/
theorem not_geodesic_complete_densAlphaConn_of_ne_one_of_pos [NeZero k] [Nonempty M]
    (o : Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1) (μ₀ : PositiveDensity o) :
    ∃ a : SmoothForm I M ℝ k, ¬ ∃ μ : ℝ → PositiveDensity o,
      IsDensAlphaGeodesic o α μ (Ici 0) ∧ μ 0 = μ₀ ∧
        HasSmoothFormDerivAt (fun t ↦ (μ t).toSmoothForm) a 0 := by
  let a : SmoothForm I M ℝ k := if α < 1 then -μ₀.toSmoothForm else μ₀.toSmoothForm
  refine ⟨a, not_exists_isDensAlphaGeodesic_Ici_of_neg o hα μ₀ μ₀ a
    (x₀ := Classical.arbitrary M) ?_⟩
  dsimp only [a]; split_ifs with hlt
  · rw [smoothTopFormRatio_neg, smoothTopFormRatio_self]; simp [hlt]
  · rw [smoothTopFormRatio_self]; simp [lt_of_le_of_ne (not_lt.mp hlt) hα.symm]

/-- **Geodesic incompleteness of $\nabla^{(\alpha)}$ ($\alpha \ne 1$):** on every compact nonempty
Hausdorff oriented manifold of positive dimension, for every $\alpha \ne 1$, there exist
$(\mu_0, a)$ whose $\nabla^{(\alpha)}$-geodesic leaves $\mathrm{Dens}_+(M)$ in finite forward
time. -/
theorem not_geodesic_complete_densAlphaConn_of_ne_one [NeZero k] [CompactSpace M] [T2Space M]
    [Nonempty M] (o : Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1) :
    ∃ (μ₀ : PositiveDensity o) (a : SmoothForm I M ℝ k),
      ¬ ∃ μ : ℝ → PositiveDensity o, IsDensAlphaGeodesic o α μ (Ici 0) ∧
        μ 0 = μ₀ ∧ HasSmoothFormDerivAt (fun t ↦ (μ t).toSmoothForm) a 0 :=
  let ⟨μ₀⟩ := exists_positiveDensity o
  ⟨μ₀, not_geodesic_complete_densAlphaConn_of_ne_one_of_pos o hα μ₀⟩

end GeodesicsOnDens

section ErrataAddCircle

private lemma addCircle_two_smul_ne :
    let : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    let lam := addCirclePosDensity (1 : ℝ)
    (2 : ℝ) • lam.toSmoothForm ≠ lam.toSmoothForm := fun heq ↦ by
  let x₀ : AddCircle (1 : ℝ) := ((0 : ℝ) : AddCircle (1 : ℝ))
  let v₀ : Fin 1 → TangentSpace 𝓘(ℝ) x₀ := fun _ ↦ (1 : ℝ)
  have hval := DFunLike.congr_fun (congrArg (fun η ↦ η.1 x₀) heq) v₀
  rw [SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, Manifold.toSmoothForm_addCirclePosDensity, AddCircle.timeForm_apply] at hval
  norm_num at hval

/-- **Erratum witness 1 (Lemma 2.3(f) & Corollary 3.6, missing $(1 - \alpha)/2$ prefactor):**
on `AddCircle (1 : ℝ)` at $\alpha = 0$ with $\lambda = \mu_0 = dt$ and $a = dt$, the literal
formula $\mu_{\mathrm{TeX}}(t) = \bigl((\mu_0/\lambda)^{1/2} + t(\mu_0/\lambda)^{-1/2}
(a/\lambda)\bigr)^2 \lambda = (1 + t)^2 \lambda$ has initial velocity $2a \ne a$, whereas the
repaired formula `densAlphaGeodesicNeOne` has initial velocity $a$. -/
theorem erratum_lemma2_3f_cor3_6_missing_prefactor_addCircle :
    let : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    let o := AddCircle.orientation (1 : ℝ)
    let lam := addCirclePosDensity (1 : ℝ)
    let a := lam.toSmoothForm
    let μ_tex : ℝ → PositiveDensity o := fun t ↦
      @dite _ (0 < 1 + t) (Classical.propDecidable _)
        (fun ht ↦ ⟨SmoothForm.funSMulₗ (smoothRpow
          (smoothRpow (smoothTopFormRatio o lam.toSmoothForm lam)
            (smoothTopFormRatio_pos o lam lam) ((1 - (0 : ℝ)) / 2) + t •
            (smoothRpow (smoothTopFormRatio o lam.toSmoothForm lam)
              (smoothTopFormRatio_pos o lam lam) (-(1 + (0 : ℝ)) / 2) *
              smoothTopFormRatio o a lam))
          (fun x ↦ by simpa [a, smoothTopFormRatio_self] using ht) (2 / (1 - (0 : ℝ))))
          lam.toSmoothForm, lam.isPositive.funSMulₗ (smoothRpow_pos _ _ _)⟩) (fun _ ↦ lam)
    μ_tex 0 = lam ∧ HasSmoothFormDerivAt (fun t ↦ (μ_tex t).toSmoothForm) ((2 : ℝ) • a) 0 ∧
      (2 : ℝ) • a ≠ a ∧ ¬ HasSmoothFormDerivAt (fun t ↦ (μ_tex t).toSmoothForm) a 0 ∧
      HasSmoothFormDerivAt
        (fun t ↦ (densAlphaGeodesicNeOne o zero_ne_one lam lam a t).toSmoothForm) a 0 := by
  extract_lets this o lam a μ_tex
  have h0 : μ_tex 0 = lam := PositiveDensity.ext <| by
    have hpos : (0 : ℝ) < 1 + 0 := by norm_num
    dsimp only [μ_tex]; split_ifs; ext x v; simp [smoothTopFormRatio_self]
  have hd_tex : HasSmoothFormDerivAt (fun t ↦ (μ_tex t).toSmoothForm) ((2 : ℝ) • a) 0 := by
    rw [hasSmoothFormDerivAt_iff_smoothTopFormRatio o lam]; intro x
    have hev : (fun t ↦ smoothTopFormRatio o (μ_tex t).toSmoothForm lam x) =ᶠ[𝓝 (0 : ℝ)]
        fun t ↦ (1 + t) ^ (2 : ℕ) := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with t ht
      have hpos : 0 < 1 + t := by linarith [mem_Ioi.mp ht]
      dsimp only [μ_tex]; split_ifs
      simp [a, smoothTopFormRatio_funSMulₗ, smoothRpow_apply, smoothTopFormRatio_self]
    exact (((((hasDerivAt_id (0 : ℝ)).const_add 1).fun_pow 2).congr_of_eventuallyEq
      hev).congr_deriv (by simp [a, smoothTopFormRatio_smul, smoothTopFormRatio_self]))
  exact ⟨h0, hd_tex, addCircle_two_smul_ne, fun h ↦ addCircle_two_smul_ne (hd_tex.unique h),
    hasSmoothFormDerivAt_densAlphaGeodesicNeOne_zero o zero_ne_one lam lam a⟩

/-- **Erratum witness 2 (Corollary 3.6 at $\alpha = 1$, missing $\log(\mu_0/\lambda)$ term):**
on `AddCircle (1 : ℝ)` at $\alpha = 1$ with $\lambda = dt$, $\mu_0 = 2\,dt$, and $a = dt$, the
literal formula $\mu_{\mathrm{TeX}}(t) = \exp(t\,(\mu_0/\lambda)^{-1}(a/\lambda))\,\lambda$
evaluates at $t = 0$ to $\lambda \ne \mu_0$, whereas `densAlphaGeodesicOne` satisfies
$\mu(0) = \mu_0$. -/
theorem erratum_cor3_6_alpha_one_missing_log_addCircle :
    let : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    let o := AddCircle.orientation (1 : ℝ)
    let lam := addCirclePosDensity (1 : ℝ)
    let μ₀ : PositiveDensity o := ⟨(2 : ℝ) • lam.toSmoothForm, lam.isPositive.smul zero_lt_two⟩
    let a := lam.toSmoothForm
    let μ_tex : ℝ → PositiveDensity o := fun t ↦
      ⟨SmoothForm.funSMulₗ (smoothExp (t • (smoothRpow (smoothTopFormRatio o μ₀.toSmoothForm lam)
        (smoothTopFormRatio_pos o μ₀ lam) (-1) * smoothTopFormRatio o a lam)))
        lam.toSmoothForm, lam.isPositive.funSMulₗ (smoothExp_pos _)⟩
    μ_tex 0 = lam ∧ lam ≠ μ₀ ∧ densAlphaGeodesicOne o lam μ₀ a 0 = μ₀ := by
  extract_lets this o lam μ₀ a μ_tex
  have h0 : μ_tex 0 = lam := PositiveDensity.ext <| by
    simp only [μ_tex, zero_smul, smoothExp_zero]; ext x v; simp
  exact ⟨h0, fun heq ↦ addCircle_two_smul_ne (congrArg PositiveDensity.toSmoothForm heq).symm,
    densAlphaGeodesicOne_zero o lam μ₀ a⟩

/-- **Erratum witness 3 (Corollary 3.6 for $\alpha > 1$, reversed sign condition):**
on `AddCircle (1 : ℝ)` at $\alpha = 2 > 1$ with $\lambda = \mu_0 = dt$:
1. for $a = dt$ ($a/\lambda = 1 \ge 0$), no $\nabla^{(2)}$-geodesic with $\mu(0) = \mu_0$ and
   $\dot{\mu}(0) = a$ extends to `[0, 2]` (it blows up before $t = 2$);
2. for $a' = -dt$ ($a'/\lambda = -1 \le 0$), the repaired geodesic `densAlphaGeodesicNeOne` exists
   for all forward times $t \ge 0$. -/
theorem erratum_cor3_6_gt_one_blowup_addCircle :
    let : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    let o := AddCircle.orientation (1 : ℝ)
    let lam := addCirclePosDensity (1 : ℝ)
    let a := lam.toSmoothForm
    let a' := -lam.toSmoothForm
    have h2 : (2 : ℝ) ≠ 1 := by norm_num
    (∀ x, 0 ≤ smoothTopFormRatio o a lam x) ∧
      (¬ ∃ μ : ℝ → PositiveDensity o, IsDensAlphaGeodesic o 2 μ (Icc 0 2) ∧
        μ 0 = lam ∧ HasSmoothFormDerivAt (fun t ↦ (μ t).toSmoothForm) a 0) ∧
      (∀ x, smoothTopFormRatio o a' lam x ≤ 0) ∧
      IsDensAlphaGeodesic o 2 (densAlphaGeodesicNeOne o h2 lam lam a') (Ici 0) ∧
      densAlphaGeodesicNeOne o h2 lam lam a' 0 = lam ∧
      HasSmoothFormDerivAt (fun t ↦ (densAlphaGeodesicNeOne o h2 lam lam a' t).toSmoothForm)
        a' 0 := by
  extract_lets this o lam a a' h2
  have ha_nn : ∀ x, 0 ≤ smoothTopFormRatio o a lam x := fun x ↦ by simp [a, smoothTopFormRatio_self]
  have hno : ¬ ∃ μ : ℝ → PositiveDensity o, IsDensAlphaGeodesic o 2 μ (Icc 0 2) ∧
      μ 0 = lam ∧ HasSmoothFormDerivAt (fun t ↦ (μ t).toSmoothForm) a 0 := by
    rintro ⟨μ, hgeo, hμ0, hμ'0⟩
    have hsub := (eq_densAlphaGeodesicNeOne_of_isDensAlphaGeodesic o h2 lam lam a
      (convex_Icc 0 2) (left_mem_Icc.mpr zero_le_two) hgeo hμ0 hμ'0).1
    have hm := (densAlphaGeoDom_iff o 2 lam lam a 2).mp (hsub (right_mem_Icc.mpr zero_le_two))
      ((0 : ℝ) : AddCircle (1 : ℝ))
    simp [a, smoothTopFormRatio_self] at hm; norm_num at hm
  have ha'_le : ∀ x, smoothTopFormRatio o a' lam x ≤ 0 := fun x ↦ by
    simp [a', smoothTopFormRatio_neg, smoothTopFormRatio_self]
  have hIci : Ici (0 : ℝ) ⊆ densAlphaGeoDom o 2 lam lam a' :=
    (Ici_subset_densAlphaGeoDom_iff_of_one_lt o (by norm_num : (1 : ℝ) < 2) lam lam a').mpr ha'_le
  obtain ⟨μ', μ'', hw⟩ := (isDensAlphaGeodesic_def _ _ _ _).mp
    (isDensAlphaGeodesic_densAlphaGeodesicNeOne o h2 lam lam a')
  rw [isDensAlphaGeodesicWith_def, hasDensCurveJetsOn_def] at hw
  have hm := prod_mono hIci (Subset.rfl : (univ : Set (AddCircle (1 : ℝ))) ⊆ univ)
  refine ⟨ha_nn, hno, ha'_le, (isDensAlphaGeodesic_def _ _ _ _).mpr ⟨μ', μ'',
    (isDensAlphaGeodesicWith_def _ _ _ _ _ _).mpr ⟨(hasDensCurveJetsOn_def _ _ _ _ _).mpr
      ⟨fun t ht ↦ hw.1.1 t (hIci ht), fun t ht ↦ hw.1.2.1 t (hIci ht), fun lam₀ ↦
        ⟨(hw.1.2.2 lam₀).1.mono hm, (hw.1.2.2 lam₀).2.1.mono hm,
          (hw.1.2.2 lam₀).2.2.mono hm⟩⟩, fun t ht ↦ hw.2 t (hIci ht)⟩⟩,
    densAlphaGeodesicNeOne_zero o h2 lam lam a',
    hasSmoothFormDerivAt_densAlphaGeodesicNeOne_zero o h2 lam lam a'⟩

end ErrataAddCircle

end Papers.arxiv_2508_00371

end
