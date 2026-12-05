module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Bailo, Julie Binard, Pierre Degond,
   Pascal Noble, "A Particle method for stationary transport equations", arXiv:2511.08774,
   https://arxiv.org/abs/2511.08774v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_08774.CubicSplineKernel
public import Papers.arxiv_2511_08774.EulerConvergence
public import Papers.arxiv_2511_08774.QuadratureError

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Int.Interval
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Convergence of the Particle Method for Stationary Transport (`th_cv_scheme`, Section 3.4)

Formalization in Lean with standard Lean axioms of the Section 3.4 error decomposition
(`remark_terms_th`), the sharpened convergence theorem `th_cv_scheme` (`sample.tex:949-980`),
the Introduction convergence theorem `th_cv_scheme_intro` (`sample.tex:176-187`), and a joint
non-vacuity witness satisfying all hypotheses of `th_cv_scheme`.

## Main declarations

* `Papers.arxiv_2511_08774.remark_terms_th`: exact splitting identity decomposing
  `u(x) - \widetilde{u}_h^{\varepsilon,\Delta s}(x)` into interpolation, quadrature, and time
  discretization errors (Remark `remark_terms_th`).
* `Papers.arxiv_2511_08774.th_cv_scheme`: Section 3.4 convergence theorem under the tube
  extension `ℓ < ℓ'` (`Ω_{ℓ'} ⊆ Ω`, `HasRegData`, PDE, and `a₀, S ∈ C^d` on `V' = Φ(Ω_{ℓ'})`,
  and `∇(Φ⁻¹) ∈ L^∞(V)` on `V = Φ(Ω_ℓ)`).
* `Papers.arxiv_2511_08774.th_cv_scheme_intro`: Introduction convergence theorem derived from
  `prop_caract_domain` and `th_cv_scheme`.
* `Papers.arxiv_2511_08774.exists_th_cv_scheme_nonvacuous_witness`: joint non-vacuity witness
  satisfying every hypothesis and the conclusion of `th_cv_scheme` on `d = 2`, `U = Set.univ`,
  `ζ = cubicSplineBase`, and `X = {(1, 0)}`.

## Source correspondence

Formalizes Theorem `th_cv_scheme_intro` (Section 1, `sample.tex:176-187`), Theorem `th_cv_scheme`
(Section 3.4, `sample.tex:949-980`), and Remark `remark_terms_th` (Section 3.4,
`sample.tex:982-991`) of R. Bailo, J. Binard, P. Degond, P. Noble,
*A Particle method for stationary transport equations* (`arXiv:2511.08774v1`).

## Formalization notes

See `Papers/arxiv_2511_08774/ConvergenceErrata.lean` for the boundary-re-entry counterexample
showing that literal `th_cv_scheme` fails when regularity and `HasRegData` are imposed only on
`V = Φ(Ω_ℓ)` without extending to a larger tube `V' = Φ(Ω_{ℓ'})` (`ℓ < ℓ'`). Here `th_cv_scheme`
uses the sharp tube extension `ℓ < ℓ'`.
-/

public section

noncomputable section

open Manifold MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff Interval NNReal

namespace Papers.arxiv_2511_08774

open TauCeti

/-! ### 1. Error Decomposition Identity (Remark `remark_terms_th`) -/

section ErrorDecomposition

/-- **Remark `remark_terms_th`** (Section 3.4, `sample.tex:982-991`): exact decomposition of the
total scheme error into the interpolation error `u(x) - (u * ζ^h)(x)`, the quadrature error
`(u * ζ^h)(x) - Π_h^{ε,Δs}(u)(x)`, and the time-discretization error
`Π_h^{ε,Δs}(u)(x) - \widetilde{u}_h^{\varepsilon,\Delta s}(x)`. -/
theorem remark_terms_th {d : ℕ} (hd : 2 ≤ d) (U : Set (CoordinateSpace d))
    (a : CoordinateSpace d → CoordinateSpace d) (g : CoordinateSpace (d - 1) → ℝ)
    (S a₀ u : CoordinateSpace d → ℝ) (ζ : ℝ → ℝ) (ℓ h ε Δs : ℝ) (x : CoordinateSpace d) :
    u x - fullyDiscrApprox hd a g S a₀ ζ ℓ h ε Δs x =
      (u x - kernelConv d ζ h u x) +
      (kernelConv d ζ h u x - discrApprox hd U a u ζ ℓ h ε Δs x) +
      (discrApprox hd U a u ζ ℓ h ε Δs x - fullyDiscrApprox hd a g S a₀ ζ ℓ h ε Δs x) := by
  ring

end ErrorDecomposition

/-! ### 2. Geometric, Flow-Extension, Monotonicity, and Kernel/Lattice Helpers -/

section ConvergenceHelpers

variable {d : ℕ}

private lemma omegaTube_subset_of_le {ℓ ℓ' : ℝ} (h : ℓ ≤ ℓ') :
    omegaTube d ℓ ⊆ omegaTube d ℓ' := by
  intro p hp
  rw [mem_omegaTube_iff] at hp ⊢
  linarith

private lemma neg_le_firstCoord_sub_of_norm_sub_le (hd : 2 ≤ d) {x y : CoordinateSpace d}
    {r : ℝ} (hy : ‖y - x‖ ≤ r) : -r ≤ firstCoord y - firstCoord x := by
  have h1 : |firstCoord (x - y)| ≤ ‖x - y‖ := by
    rw [firstCoord_apply hd]
    exact PiLp.norm_apply_le (x - y) ⟨0, by omega⟩
  have hsub : firstCoord (x - y) = firstCoord x - firstCoord y := by
    rw [firstCoord_apply hd, firstCoord_apply hd, firstCoord_apply hd, PiLp.sub_apply]
  rw [norm_sub_rev] at hy
  rw [hsub] at h1
  exact (abs_le.mp ((abs_sub_comm (firstCoord x) (firstCoord y)).symm ▸ h1.trans hy)).1

private lemma cthickening_subset_halfSpaceStrip_of_min (hd : 2 ≤ d)
    {X : Set (CoordinateSpace d)} (hX : IsCompact X) (hX_ne : X.Nonempty)
    {η δ r : ℝ} (hη : 0 < η) (hmin : ∀ x ∈ X, η ≤ firstCoord x) (hr0 : 0 ≤ r)
    (hr : r ≤ δ + η / 2) :
    Metric.cthickening r X ⊆ halfSpaceStrip d δ := by
  intro y hy
  rw [TauCeti.mem_cthickening_iff_infDist_le hX_ne hr0] at hy
  obtain ⟨x, hxX, hxy⟩ := hX.exists_infDist_eq_dist hX_ne y
  have hxy_le : ‖y - x‖ ≤ r := by
    rw [← dist_eq_norm, ← hxy]
    exact hy
  have hge := neg_le_firstCoord_sub_of_norm_sub_le hd (hxy_le.trans hr)
  have hxη := hmin x hxX
  rw [mem_halfSpaceStrip_iff]
  linarith

private lemma convex_halfSpaceStrip (hd : 2 ≤ d) (δ : ℝ) :
    Convex ℝ (halfSpaceStrip d δ) := by
  intro x hx y hy a b ha hb hab
  rw [mem_halfSpaceStrip_iff] at hx hy ⊢
  have hfc : firstCoord (a • x + b • y) = a * firstCoord x + b * firstCoord y := by
    simp only [firstCoord_apply hd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hfc]
  have h1 : a * (-δ) ≤ a * firstCoord x := mul_le_mul_of_nonneg_left hx.le ha
  have h2 : b * (-δ) ≤ b * firstCoord y := mul_le_mul_of_nonneg_left hy.le hb
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    linarith
  · have h1_lt : a * (-δ) < a * firstCoord x := mul_lt_mul_of_pos_left hx ha_pos
    have hsum : a * (-δ) + b * (-δ) = -δ := by rw [← add_mul, hab, one_mul]
    linarith

private lemma pos_of_halfSpaceStrip_subset {hd : 2 ≤ d} {U : Set (CoordinateSpace d)}
    (hU : IsOpen U) {a : CoordinateSpace d → CoordinateSpace d} (ha1 : ContDiffOn ℝ 1 a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β) {ℓ δ : ℝ} (hδ : 0 < δ)
    (hΩ : omegaTube d ℓ ⊆ charDomain hd U a)
    (hstrip : halfSpaceStrip d δ ⊆ charFlow hd U a '' omegaTube d ℓ) : 0 < ℓ := by
  have h0_strip : toCoord hd 0 (0 : CoordinateSpace (d - 1)) ∈ halfSpaceStrip d δ := by
    rw [mem_halfSpaceStrip_iff, firstCoord_toCoord hd]
    linarith
  obtain ⟨⟨s₀, ξ₀⟩, hs₀_tube, hs₀_eq⟩ := hstrip h0_strip
  have hs₀_lt : -ℓ < s₀ := mem_omegaTube_iff.mp hs₀_tube
  have hs₀_le : s₀ ≤ 0 := by
    by_contra hpos
    rw [not_le] at hpos
    have hfc := firstCoord_charFlow_pos_of_pos hU ha1 hinc (hΩ hs₀_tube) hpos
    rw [hs₀_eq, firstCoord_toCoord hd] at hfc
    exact lt_irrefl 0 hfc
  linarith

private lemma charFlow_eqOn_tube_image {hd : 2 ≤ d} {U : Set (CoordinateSpace d)}
    (hU : IsOpen U) {a : CoordinateSpace d → CoordinateSpace d} (ha1 : ContDiffOn ℝ 1 a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β) {ℓ' : ℝ} (hℓ' : 0 < ℓ')
    (hΩ' : omegaTube d ℓ' ⊆ charDomain hd U a) :
    let V' : Set (CoordinateSpace d) := charFlow hd U a '' omegaTube d ℓ'
    omegaTube d ℓ' ⊆ charDomain hd V' a ∧
      EqOn (charFlow hd V' a) (charFlow hd U a) (omegaTube d ℓ') ∧
      charFlow hd V' a '' omegaTube d ℓ' = V' := by
  intro V'
  have hV'_open : IsOpen V' :=
    isOpen_image_charFlow_of_isOpen hU ha1 hinc (isOpen_omegaTube ℓ') hΩ'
  have hV'U : V' ⊆ U := by
    rintro _ ⟨p, hp, rfl⟩
    exact charFlow_mem hU ha1 (hΩ' hp)
  have hsub_and_eq : ∀ p ∈ omegaTube d ℓ',
      p ∈ charDomain hd V' a ∧ charFlow hd V' a p = charFlow hd U a p := by
    rintro ⟨s, ξ⟩ hp
    have hs_gt : -ℓ' < s := mem_omegaTube_iff.mp hp
    let t₁ : ℝ := min ((-ℓ' + s) / 2) (-ℓ' / 2)
    let t₂ : ℝ := max 1 (s + 1)
    have ht₁_gt : -ℓ' < t₁ := lt_min (by linarith) (by linarith)
    have h0 : (0 : ℝ) ∈ Ioo t₁ t₂ :=
      ⟨lt_of_le_of_lt (min_le_right _ _) (by linarith), lt_max_of_lt_left one_pos⟩
    have hs : s ∈ Ioo t₁ t₂ :=
      ⟨lt_of_le_of_lt (min_le_left _ _) (by linarith), lt_max_of_lt_right (by linarith)⟩
    let γ : ℝ → CoordinateSpace d := fun τ ↦ charFlow hd U a (τ, ξ)
    have hγ0 : γ 0 = toCoord hd 0 ξ := charFlow_zero U a ξ
    have hγ : ∀ τ ∈ Ioo t₁ t₂, γ τ ∈ V' ∧ HasDerivAt γ (a (γ τ)) τ := fun τ hτ ↦ by
      have hτ_tube : (τ, ξ) ∈ omegaTube d ℓ' := mem_omegaTube_iff.mpr (ht₁_gt.trans hτ.1)
      exact ⟨⟨(τ, ξ), hτ_tube, rfl⟩, hasDerivAt_charFlow hU ha1 (hΩ' hτ_tube)⟩
    have hres := charFlow_eq_of_hasDerivAt hd hV'_open (ha1.mono hV'U) h0 hγ0 hγ
    exact ⟨hres.1 hs, hres.2 hs⟩
  refine ⟨fun p hp ↦ (hsub_and_eq p hp).1, fun p hp ↦ (hsub_and_eq p hp).2, ?_⟩
  exact Set.image_congr fun p hp ↦ (hsub_and_eq p hp).2

private lemma contDiffOn_sol_of_pde_tube {hd : 2 ≤ d} {U : Set (CoordinateSpace d)}
    (hU : IsOpen U) {a : CoordinateSpace d → CoordinateSpace d}
    (ha : ContDiffOn ℝ ((d : ℕ∞) + 1 : ℕ∞) a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β) {g : CoordinateSpace (d - 1) → ℝ}
    (hg : ContDiff ℝ d g) {S a₀ u : CoordinateSpace d → ℝ} {ℓ' : ℝ} (hℓ' : 0 < ℓ')
    (hΩ' : omegaTube d ℓ' ⊆ charDomain hd U a)
    (hS : ContDiffOn ℝ d S (charFlow hd U a '' omegaTube d ℓ'))
    (ha₀ : ContDiffOn ℝ d a₀ (charFlow hd U a '' omegaTube d ℓ'))
    (hu_diff : ∀ x ∈ charFlow hd U a '' omegaTube d ℓ', DifferentiableAt ℝ u x)
    (hpde : ∀ x ∈ charFlow hd U a '' omegaTube d ℓ',
      MeasureTheory.fderivDivergence (fun y ↦ u y • a y) x + a₀ x * u x = S x)
    (hbc : ∀ ξ : CoordinateSpace (d - 1), u (toCoord hd 0 ξ) = g ξ) :
    ContDiffOn ℝ d u (charFlow hd U a '' omegaTube d ℓ') := by
  let V' : Set (CoordinateSpace d) := charFlow hd U a '' omegaTube d ℓ'
  have ha1 : ContDiffOn ℝ 1 a U :=
    ha.of_le (by exact_mod_cast (le_add_self : (1 : ℕ∞) ≤ (d : ℕ∞) + 1))
  have hV'_open : IsOpen V' :=
    isOpen_image_charFlow_of_isOpen hU ha1 hinc (isOpen_omegaTube ℓ') hΩ'
  have hV'U : V' ⊆ U := by
    rintro _ ⟨p, hp, rfl⟩
    exact charFlow_mem hU ha1 (hΩ' hp)
  obtain ⟨hΩ_V', _, hV'_eq⟩ := charFlow_eqOn_tube_image hU ha1 hinc hℓ' hΩ'
  have hprop := prop_caract_domain hV'_open (by omega : 1 ≤ d) (ha.mono hV'U) hinc hg hS ha₀
    hℓ' hΩ_V'
  obtain ⟨hu₀_cd, _, _, huniq⟩ := hprop.2
  rw [hV'_eq] at hu₀_cd huniq
  exact hu₀_cd.congr (huniq u hu_diff hpde hbc)

private lemma charPartialHomeomorph_symm_eqOn {hd : 2 ≤ d} {U : Set (CoordinateSpace d)}
    (hU : IsOpen U) {a : CoordinateSpace d → CoordinateSpace d} (ha1 : ContDiffOn ℝ 1 a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β) {ℓ ℓ' : ℝ} (hℓ' : ℓ ≤ ℓ')
    (hΩ' : omegaTube d ℓ' ⊆ charDomain hd U a)
    (hΩ : omegaTube d ℓ ⊆ charDomain hd U a) :
    let Φ_eph := charPartialHomeomorph hU ha1 hinc (isOpen_omegaTube ℓ) hΩ
    let Φ_eph' := charPartialHomeomorph hU ha1 hinc (isOpen_omegaTube ℓ') hΩ'
    EqOn Φ_eph.symm Φ_eph'.symm (charFlow hd U a '' omegaTube d ℓ) := by
  intro Φ_eph Φ_eph' y hy
  have hp_tube : Φ_eph.symm y ∈ omegaTube d ℓ := Φ_eph.map_target hy
  have hp_eq : Φ_eph (Φ_eph.symm y) = y := Φ_eph.right_inv hy
  rw [charPartialHomeomorph_apply] at hp_eq
  have hp_tube' : Φ_eph.symm y ∈ omegaTube d ℓ' := omegaTube_subset_of_le hℓ' hp_tube
  have hp_left' := Φ_eph'.left_inv hp_tube'
  rw [charPartialHomeomorph_apply, hp_eq] at hp_left'
  exact hp_left'.symm

private lemma continuousOn_radial_of_contDiff (hd : 2 ≤ d) {ζ : ℝ → ℝ}
    (hζ_cd : ContDiff ℝ d (fun z : CoordinateSpace d ↦ ζ ‖z‖)) :
    ContinuousOn ζ (Ici 0) := by
  let e₀ : CoordinateSpace d := toCoord hd 1 0
  have he₀ : ‖e₀‖ = 1 := by
    have h := norm_sub_toCoord_zero_tailCoord hd e₀
    rw [tailCoord_toCoord hd, firstCoord_toCoord hd] at h
    have h0 : toCoord hd 0 (0 : CoordinateSpace (d - 1)) = 0 := map_zero (coordEquiv hd)
    simpa [e₀, h0, abs_one] using h
  have hcont : Continuous (fun r : ℝ ↦ ζ ‖r • e₀‖) :=
    hζ_cd.continuous.comp (continuous_id.smul continuous_const)
  refine hcont.continuousOn.congr fun r hr ↦ ?_
  dsimp only
  rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg hr]

private lemma eulerPos_forward_monotone {hd : 2 ≤ d} {U : Set (CoordinateSpace d)}
    (hU : IsOpen U) {a : CoordinateSpace d → CoordinateSpace d} (ha1 : ContDiffOn ℝ 1 a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β) {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ)
    (hΩ : omegaTube d ℓ ⊆ charDomain hd U a)
    (hstrip : halfSpaceStrip d δ ⊆ charFlow hd U a '' omegaTube d ℓ)
    {M_inv Ma Mda : ℝ} (hMinv : 0 < M_inv) (hMa_nn : 0 ≤ Ma) (hMda_nn : 0 ≤ Mda)
    (hinv : ∀ y ∈ charFlow hd U a '' omegaTube d ℓ,
      ‖fderiv ℝ (charPartialHomeomorph hU ha1 hinc (isOpen_omegaTube ℓ) hΩ).symm y‖ ≤ M_inv)
    (hMa : ∀ y ∈ charFlow hd U a '' omegaTube d ℓ, ‖a y‖ ≤ Ma)
    (hMda : ∀ y ∈ charFlow hd U a '' omegaTube d ℓ, ‖fderiv ℝ a y‖ ≤ Mda) :
    let Φ_eph := charPartialHomeomorph hU ha1 hinc (isOpen_omegaTube ℓ) hΩ
    let V : Set (CoordinateSpace d) := charFlow hd U a '' omegaTube d ℓ
    ∃ Δ_mono > 0, ∀ {Δs : ℝ}, 0 < Δs → Δs ≤ Δ_mono →
      ∀ (ε : ℝ) (k : Fin (d - 1) → ℤ) (n : ℕ),
        eulerPos hd a ε Δs k n ∈ V ∧
        (n : ℝ) * (Δs / 2) ≤ (Φ_eph.symm (eulerPos hd a ε Δs k n)).1 := by
  intro Φ_eph V
  let Δ_mono : ℝ := min (δ / (2 * (Ma + 1))) (1 / (2 * (M_inv * (Mda * Ma + 1) + 1)))
  have hΔ_mono : 0 < Δ_mono := lt_min (by positivity) (by positivity)
  have hV_open : IsOpen V := isOpen_image_charFlow_of_isOpen hU ha1 hinc (isOpen_omegaTube ℓ) hΩ
  have hha1' : ContDiffOn ℝ ((0 : ℕ∞) + 1 : ℕ∞) a U := by simpa using ha1
  have hΦ_symm_cd : ContDiffOn ℝ 1 Φ_eph.symm V :=
    contDiffOn_charPartialHomeomorph_symm hU hha1' hinc (isOpen_omegaTube ℓ) hΩ
  have hΦ_symm_diff : ∀ y ∈ V, DifferentiableAt ℝ Φ_eph.symm y := fun y hy ↦
    (hΦ_symm_cd.differentiableOn one_ne_zero).differentiableAt (hV_open.mem_nhds hy)
  have ha_diff : ∀ y ∈ V, DifferentiableAt ℝ a y := fun y hy ↦
    (ha1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds
      (by rcases hy with ⟨p, hp, rfl⟩; exact charFlow_mem hU ha1 (hΩ hp)))
  refine ⟨Δ_mono, hΔ_mono, fun {Δs} hΔs hΔ_le ε k n ↦ ?_⟩
  have hΔ_Ma : Δs ≤ δ / (2 * (Ma + 1)) := hΔ_le.trans (min_le_left _ _)
  have hΔ_lip : Δs ≤ 1 / (2 * (M_inv * (Mda * Ma + 1) + 1)) := hΔ_le.trans (min_le_right _ _)
  have hMaΔ_le : Ma * Δs ≤ δ / 2 := by
    rw [div_mul_eq_div_div, le_div_iff₀ (by positivity)] at hΔ_Ma
    nlinarith [hΔs.le]
  induction n with
  | zero =>
    have h0_tube : ((0 : ℝ), transverseNode d ε k) ∈ omegaTube d ℓ := by
      simp [mem_omegaTube_iff, hℓ]
    have h0_eq : eulerPos hd a ε Δs k 0 = charFlow hd U a (0, transverseNode d ε k) := by
      rw [eulerPos_zero, charFlow_zero]
    have h0_V : eulerPos hd a ε Δs k 0 ∈ V := ⟨_, h0_tube, h0_eq.symm⟩
    have hleft : Φ_eph.symm (eulerPos hd a ε Δs k 0) = (0, transverseNode d ε k) := by
      rw [h0_eq, ← charPartialHomeomorph_apply hU ha1 hinc (isOpen_omegaTube ℓ) hΩ]
      exact Φ_eph.left_inv h0_tube
    refine ⟨h0_V, ?_⟩
    simp only [Nat.cast_zero, zero_mul]
    rw [hleft]
  | succ n ihn =>
    obtain ⟨hyV, hyn⟩ := ihn
    let y : CoordinateSpace d := eulerPos hd a ε Δs k n
    let p : ℝ × CoordinateSpace (d - 1) := Φ_eph.symm y
    have hp_tube : p ∈ omegaTube d ℓ := Φ_eph.map_target hyV
    have hp_eq : charFlow hd U a p = y := by
      rw [← charPartialHomeomorph_apply hU ha1 hinc (isOpen_omegaTube ℓ) hΩ]
      exact Φ_eph.right_inv hyV
    have hp_nn : 0 ≤ p.1 := (mul_nonneg (Nat.cast_nonneg n) (half_pos hΔs).le).trans hyn
    let γ : ℝ → CoordinateSpace d := fun τ ↦ charFlow hd U a (p.1 + τ, p.2)
    have hγ_mem : ∀ τ ∈ Icc (0 : ℝ) Δs,
        (p.1 + τ, p.2) ∈ omegaTube d ℓ ∧ 0 ≤ firstCoord (γ τ) ∧ γ τ ∈ V := fun τ hτ ↦ by
      have hτ_nn : 0 ≤ p.1 + τ := add_nonneg hp_nn hτ.1
      have hτ_tube : (p.1 + τ, p.2) ∈ omegaTube d ℓ := mem_omegaTube_iff.mpr (by linarith)
      have hfc : 0 ≤ firstCoord (γ τ) :=
        firstCoord_charFlow_nonneg_of_nonneg hU ha1 hinc (hΩ hτ_tube) hτ_nn
      exact ⟨hτ_tube, hfc, ⟨_, hτ_tube, rfl⟩⟩
    have hy_nn : 0 ≤ firstCoord y := by
      have h0 := (hγ_mem 0 ⟨le_rfl, hΔs.le⟩).2.1
      simpa [γ, add_zero, hp_eq] using h0
    have hball_strip : closedBall y (δ / 2) ⊆ halfSpaceStrip d δ := fun z hz ↦ by
      rw [mem_closedBall_iff_norm] at hz
      have hge := neg_le_firstCoord_sub_of_norm_sub_le hd hz
      rw [mem_halfSpaceStrip_iff]
      linarith
    have hball_V : closedBall y (δ / 2) ⊆ V := hball_strip.trans hstrip
    have hγ_deriv : ∀ τ ∈ Icc (0 : ℝ) Δs, HasDerivAt γ (a (γ τ)) τ := fun τ hτ ↦ by
      have h_lin : HasDerivAt (fun r : ℝ ↦ p.1 + r) 1 τ := (hasDerivAt_id' τ).const_add p.1
      have h_flow : HasDerivAt (fun s : ℝ ↦ charFlow hd U a (s, p.2))
          (a (charFlow hd U a (p.1 + τ, p.2))) (p.1 + τ) :=
        hasDerivAt_charFlow hU ha1 (hΩ (hγ_mem τ hτ).1)
      exact (h_flow.scomp τ h_lin).congr_deriv (one_smul ℝ _)
    have hγ_dist : ∀ τ ∈ Icc (0 : ℝ) Δs, ‖γ τ - y‖ ≤ Ma * Δs := fun τ hτ ↦ by
      have hle := (convex_Icc 0 Δs).norm_image_sub_le_of_norm_deriv_le
        (fun r hr ↦ (hγ_deriv r hr).differentiableAt)
        (fun r hr ↦ by rw [(hγ_deriv r hr).deriv]; exact hMa _ (hγ_mem r hr).2.2)
        ⟨le_rfl, hΔs.le⟩ hτ
      have hγ0 : γ 0 = y := by simp [γ, hp_eq]
      rw [hγ0, sub_zero, Real.norm_eq_abs, abs_of_nonneg hτ.1] at hle
      exact hle.trans (mul_le_mul_of_nonneg_left hτ.2 hMa_nn)
    have hγ_ball : ∀ τ ∈ Icc (0 : ℝ) Δs, γ τ ∈ closedBall y (δ / 2) := fun τ hτ ↦ by
      rw [mem_closedBall_iff_norm]
      exact (hγ_dist τ hτ).trans hMaΔ_le
    let y' : CoordinateSpace d := eulerPos hd a ε Δs k ((n + 1 : ℕ) : ℤ)
    have hy'_eq : y' = y + Δs • a y := by
      dsimp only [y', y]
      push_cast
      exact eulerPos_add_one_of_nonneg hd a ε Δs k (Int.natCast_nonneg n)
    have hy'_ball : y' ∈ closedBall y (δ / 2) := by
      rw [mem_closedBall_iff_norm, hy'_eq, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hΔs.le, mul_comm]
      exact (mul_le_mul_of_nonneg_right (hMa y hyV) hΔs.le).trans hMaΔ_le
    have hψ_bound : ‖γ Δs - y'‖ ≤ Mda * Ma * Δs ^ 2 := by
      let ψ : ℝ → CoordinateSpace d := fun τ ↦ γ τ - (y + τ • a y)
      have hψ_deriv : ∀ τ ∈ Icc (0 : ℝ) Δs, HasDerivAt ψ (a (γ τ) - a y) τ := fun τ hτ ↦ by
        have hlin : HasDerivAt (fun r : ℝ ↦ y + r • a y) (a y) τ :=
          (((hasDerivAt_id' τ).smul_const (a y)).const_add y).congr_deriv (one_smul ℝ (a y))
        exact (hγ_deriv τ hτ).sub hlin
      have hψ_norm : ∀ τ ∈ Icc (0 : ℝ) Δs, ‖deriv ψ τ‖ ≤ Mda * (Ma * Δs) := fun τ hτ ↦ by
        rw [(hψ_deriv τ hτ).deriv]
        have hlip := (convex_closedBall y (δ / 2)).norm_image_sub_le_of_norm_fderiv_le
          (fun z hz ↦ ha_diff z (hball_V hz)) (fun z hz ↦ hMda z (hball_V hz))
          (mem_closedBall_self (half_pos hδ).le) (hγ_ball τ hτ)
        exact hlip.trans (mul_le_mul_of_nonneg_left (hγ_dist τ hτ) hMda_nn)
      have hle := (convex_Icc 0 Δs).norm_image_sub_le_of_norm_deriv_le
        (fun r hr ↦ (hψ_deriv r hr).differentiableAt) hψ_norm ⟨le_rfl, hΔs.le⟩
        ⟨hΔs.le, le_rfl⟩
      have hψ0 : ψ 0 = 0 := by simp [ψ, γ, hp_eq]
      rw [hψ0, sub_zero, Real.norm_eq_abs, sub_zero, abs_of_nonneg hΔs.le] at hle
      simpa [ψ, hy'_eq, sq, mul_assoc] using hle
    have hinv_diff : ‖Φ_eph.symm y' - Φ_eph.symm (γ Δs)‖ ≤ M_inv * (Mda * Ma * Δs ^ 2) := by
      have hlip := (convex_closedBall y (δ / 2)).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz ↦ hΦ_symm_diff z (hball_V hz)) (fun z hz ↦ hinv z (hball_V hz))
        (hγ_ball Δs ⟨hΔs.le, le_rfl⟩) hy'_ball
      rw [norm_sub_rev] at hψ_bound
      exact hlip.trans (mul_le_mul_of_nonneg_left hψ_bound hMinv.le)
    have hfst_diff : |(Φ_eph.symm y').1 - (Φ_eph.symm (γ Δs)).1| ≤
        M_inv * (Mda * Ma * Δs ^ 2) := by
      have hle : ‖(Φ_eph.symm y' - Φ_eph.symm (γ Δs)).1‖ ≤ ‖Φ_eph.symm y' - Φ_eph.symm (γ Δs)‖ :=
        le_max_left _ _
      simpa [Real.norm_eq_abs] using hle.trans hinv_diff
    have hγ_inv : (Φ_eph.symm (γ Δs)).1 = p.1 + Δs := by
      have hleft : Φ_eph.symm (γ Δs) = (p.1 + Δs, p.2) := by
        dsimp only [γ]
        rw [← charPartialHomeomorph_apply hU ha1 hinc (isOpen_omegaTube ℓ) hΩ]
        exact Φ_eph.left_inv (hγ_mem Δs ⟨hΔs.le, le_rfl⟩).1
      rw [hleft]
    have hstep_half : M_inv * (Mda * Ma) * Δs ≤ 1 / 2 := by
      have hden : 0 < M_inv * (Mda * Ma + 1) + 1 := by positivity
      have hmul : Δs * (M_inv * (Mda * Ma + 1) + 1) ≤ 1 / 2 := by
        have h1 : Δs * (2 * (M_inv * (Mda * Ma + 1) + 1)) ≤ 1 :=
          (le_div_iff₀ (by positivity)).mp hΔ_lip
        linarith
      have hle_den : M_inv * (Mda * Ma) ≤ M_inv * (Mda * Ma + 1) + 1 := by
        nlinarith [hMinv.le]
      calc M_inv * (Mda * Ma) * Δs = Δs * (M_inv * (Mda * Ma)) := by ring
        _ ≤ Δs * (M_inv * (Mda * Ma + 1) + 1) := mul_le_mul_of_nonneg_left hle_den hΔs.le
        _ ≤ 1 / 2 := hmul
    have hmono_step : p.1 + Δs / 2 ≤ (Φ_eph.symm y').1 := by
      have h1 : (Φ_eph.symm (γ Δs)).1 - M_inv * (Mda * Ma * Δs ^ 2) ≤ (Φ_eph.symm y').1 := by
        linarith [(abs_le.mp hfst_diff).1]
      rw [hγ_inv] at h1
      have h2 : M_inv * (Mda * Ma * Δs ^ 2) ≤ Δs / 2 := by
        calc M_inv * (Mda * Ma * Δs ^ 2) = (M_inv * (Mda * Ma) * Δs) * Δs := by ring
          _ ≤ (1 / 2 : ℝ) * Δs := mul_le_mul_of_nonneg_right hstep_half hΔs.le
          _ = Δs / 2 := by ring
      linarith
    refine ⟨hball_V hy'_ball, ?_⟩
    dsimp only [y'] at hmono_step ⊢
    push_cast at hmono_step ⊢
    linarith

private lemma exists_lipschitz_radial_kernel (hd : 2 ≤ d) {ζ : ℝ → ℝ}
    (hζ : IsRadialKernel d ζ) (hζ_cd : ContDiff ℝ d (fun z : CoordinateSpace d ↦ ζ ‖z‖)) :
    ∃ M_ζ > 0, ∀ {h : ℝ}, 0 < h → ∀ (x y₁ y₂ : CoordinateSpace d),
      |scaledKernel d ζ h (x - y₁) - scaledKernel d ζ h (x - y₂)| ≤
        M_ζ * ‖y₁ - y₂‖ / h ^ (d + 1) := by
  let ζ_fn : CoordinateSpace d → ℝ := fun z ↦ ζ ‖z‖
  have hζ1 : ContDiff ℝ 1 ζ_fn := hζ_cd.of_le (by exact_mod_cast (by omega : 1 ≤ d))
  have hcont_fd : Continuous (fun z ↦ ‖fderiv ℝ ζ_fn z‖) :=
    (hζ1.continuous_fderiv one_ne_zero).norm
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : CoordinateSpace d) 1).bddAbove_image
    hcont_fd.continuousOn
  let M_ζ : ℝ := max M₀ 1
  have hMζ_pos : 0 < M_ζ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hbd_all : ∀ z : CoordinateSpace d, ‖fderiv ℝ ζ_fn z‖ ≤ M_ζ := fun z ↦ by
    by_cases hz : z ∈ closedBall (0 : CoordinateSpace d) 1
    · exact (hM₀ ⟨z, hz, rfl⟩).trans (le_max_left _ _)
    · rw [mem_closedBall_zero_iff, not_le] at hz
      have hev : ζ_fn =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
        exact hζ.support_unit ‖w‖ hw
      have hfd0 : fderiv ℝ ζ_fn z = 0 := by
        rw [hev.fderiv_eq]
        exact (hasFDerivAt_const (0 : ℝ) z).fderiv
      rw [hfd0, norm_zero]
      exact hMζ_pos.le
  have hlip : ∀ u v : CoordinateSpace d, |ζ ‖u‖ - ζ ‖v‖| ≤ M_ζ * ‖u - v‖ := fun u v ↦ by
    simpa only [Real.norm_eq_abs] using
      convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ (hζ1.differentiable one_ne_zero).differentiableAt)
        (fun z _ ↦ hbd_all z) trivial trivial
  refine ⟨M_ζ, hMζ_pos, fun {h} hh x y₁ y₂ ↦ ?_⟩
  rw [scaledKernel_apply, scaledKernel_apply, ← mul_sub, abs_mul,
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hh.le) d)]
  have heq_norm : ∀ y : CoordinateSpace d, ‖x - y‖ / h = ‖h⁻¹ • (x - y)‖ := fun y ↦ by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le), inv_mul_eq_div]
  rw [heq_norm y₁, heq_norm y₂]
  have hsub_smul : h⁻¹ • (x - y₁) - h⁻¹ • (x - y₂) = h⁻¹ • (y₂ - y₁) := by
    rw [← smul_sub]
    congr 1
    abel
  have hnorm_smul : ‖h⁻¹ • (x - y₁) - h⁻¹ • (x - y₂)‖ = h⁻¹ * ‖y₁ - y₂‖ := by
    rw [hsub_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le), norm_sub_rev]
  calc h⁻¹ ^ d * |ζ ‖h⁻¹ • (x - y₁)‖ - ζ ‖h⁻¹ • (x - y₂)‖|
      ≤ h⁻¹ ^ d * (M_ζ * ‖h⁻¹ • (x - y₁) - h⁻¹ • (x - y₂)‖) :=
        mul_le_mul_of_nonneg_left (hlip _ _) (pow_nonneg (inv_nonneg.mpr hh.le) d)
    _ = h⁻¹ ^ d * (M_ζ * (h⁻¹ * ‖y₁ - y₂‖)) := by rw [hnorm_smul]
    _ = M_ζ * ‖y₁ - y₂‖ / h ^ (d + 1) := by
        rw [pow_succ, inv_pow, div_eq_mul_inv, mul_inv]
        ring

private lemma card_int_Icc_le {c R s : ℝ} (hR : 0 ≤ R) (hs : 0 < s) :
    ((Finset.Icc ⌊(c - R) / s⌋ ⌈(c + R) / s⌉).card : ℝ) ≤ 2 * R / s + 3 := by
  let a : ℤ := ⌊(c - R) / s⌋
  let b : ℤ := ⌈(c + R) / s⌉
  have ha_lt : (c - R) / s - 1 < (a : ℝ) := Int.sub_one_lt_floor _
  have hb_lt : (b : ℝ) < (c + R) / s + 1 := Int.ceil_lt_add_one _
  have hrhs_nn : 0 ≤ 2 * R / s + 3 := by positivity
  rw [Int.card_Icc]
  rcases le_total 0 (b + 1 - a) with hpos | hneg
  · have hcast : (((b + 1 - a).toNat : ℤ) : ℝ) = (b : ℝ) + 1 - (a : ℝ) := by
      rw [Int.toNat_of_nonneg hpos]
      push_cast
      ring
    have hcast' : ((b + 1 - a).toNat : ℝ) = (b : ℝ) + 1 - (a : ℝ) := by
      exact_mod_cast hcast
    rw [hcast']
    have hdiff : (c + R) / s - (c - R) / s = 2 * R / s := by ring
    linarith
  · have htoNat : (b + 1 - a).toNat = 0 := Int.toNat_eq_zero.mpr hneg
    rw [htoNat, Nat.cast_zero]
    exact hrhs_nn

end ConvergenceHelpers

/-! ### 3. Main Convergence Theorems `th_cv_scheme` and `th_cv_scheme_intro` -/

section MainConvergence

private lemma th_cv_scheme_bound_core {d : ℕ} {hd : 2 ≤ d} {U : Set (CoordinateSpace d)}
    (hU : IsOpen U) {a : CoordinateSpace d → CoordinateSpace d}
    (ha : ContDiffOn ℝ ((d : ℕ∞) + 1 : ℕ∞) a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β)
    {g : CoordinateSpace (d - 1) → ℝ} (hg : ContDiff ℝ d g)
    {S a₀ u : CoordinateSpace d → ℝ} {ℓ ℓ' δ : ℝ} (hℓ' : ℓ < ℓ') (hδ : 0 < δ)
    (hΩ' : omegaTube d ℓ' ⊆ charDomain hd U a)
    (hreg' : HasRegData (charFlow hd U a '' omegaTube d ℓ') a g a₀ S)
    (hS : ContDiffOn ℝ d S (charFlow hd U a '' omegaTube d ℓ'))
    (ha₀ : ContDiffOn ℝ d a₀ (charFlow hd U a '' omegaTube d ℓ'))
    (hstrip : halfSpaceStrip d δ ⊆ charFlow hd U a '' omegaTube d ℓ)
    (hinv : ∃ M_inv > 0, ∀ y ∈ charFlow hd U a '' omegaTube d ℓ,
      ‖fderiv ℝ (charPartialHomeomorph hU
        (ha.of_le (by exact_mod_cast (le_add_self : (1 : ℕ∞) ≤ (d : ℕ∞) + 1)))
        hinc (isOpen_omegaTube ℓ)
        (fun p hp ↦ hΩ' (omegaTube_subset_of_le hℓ'.le hp))).symm y‖ ≤ M_inv)
    {ζ : ℝ → ℝ} (hζ : IsRadialKernel d ζ)
    (hζ_cd : ContDiff ℝ d (fun z : CoordinateSpace d ↦ ζ ‖z‖))
    {X : Set (CoordinateSpace d)} (hX : IsCompact X) (hX_ne : X.Nonempty)
    (hX_pos : X ⊆ upperHalfSpace d) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hu_diff : ∀ x ∈ charFlow hd U a '' omegaTube d ℓ', DifferentiableAt ℝ u x)
    (hpde : ∀ x ∈ charFlow hd U a '' omegaTube d ℓ',
      MeasureTheory.fderivDivergence (fun y ↦ u y • a y) x + a₀ x * u x = S x)
    (hbc : ∀ ξ : CoordinateSpace (d - 1), u (toCoord hd 0 ξ) = g ξ) :
    ∃ C₀ > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∃ C₃ > 0,
      ∀ {h ε Δs : ℝ}, 0 < h → h ≤ δ → 0 < ε → ε ≤ B * h →
        0 < Δs → Δs ≤ A * ε → C₀ * Δs ≤ h →
        ∀ x ∈ X, |u x - fullyDiscrApprox hd a g S a₀ ζ ℓ h ε Δs x| ≤
          C₁ * h ^ 2 + C₂ * (ε / h) ^ d + C₃ * (Δs / h) := by
  have ha1 : ContDiffOn ℝ 1 a U :=
    ha.of_le (by exact_mod_cast (le_add_self : (1 : ℕ∞) ≤ (d : ℕ∞) + 1))
  have ha2 : ContDiffOn ℝ 2 a U :=
    ha.of_le ((by exact_mod_cast hd : ((2 : ℕ) : ℕ∞ω) ≤ d).trans
      (by exact_mod_cast (Nat.le_succ d) : (d : ℕ∞ω) ≤ (((d : ℕ∞) + 1 : ℕ∞) : ℕ∞ω)))
  have hΩ : omegaTube d ℓ ⊆ charDomain hd U a := (omegaTube_subset_of_le hℓ'.le).trans hΩ'
  have hℓ : 0 < ℓ := pos_of_halfSpaceStrip_subset hU ha1 hinc hδ hΩ hstrip
  have hℓ'_pos : 0 < ℓ' := hℓ.trans hℓ'
  let V : Set (CoordinateSpace d) := charFlow hd U a '' omegaTube d ℓ
  let V' : Set (CoordinateSpace d) := charFlow hd U a '' omegaTube d ℓ'
  have hV_open : IsOpen V := isOpen_image_charFlow_of_isOpen hU ha1 hinc (isOpen_omegaTube ℓ) hΩ
  have hV'_open : IsOpen V' := isOpen_image_charFlow_of_isOpen hU ha1 hinc (isOpen_omegaTube ℓ') hΩ'
  have hVV' : V ⊆ V' := image_mono (omegaTube_subset_of_le hℓ'.le)
  let Φ_eph := charPartialHomeomorph hU ha1 hinc (isOpen_omegaTube ℓ) hΩ
  let Φ_eph' := charPartialHomeomorph hU ha1 hinc (isOpen_omegaTube ℓ') hΩ'
  have hu_cd' : ContDiffOn ℝ d u V' :=
    contDiffOn_sol_of_pde_tube hU ha hinc hg hℓ'_pos hΩ' hS ha₀ hu_diff hpde hbc
  have hu_cd : ContDiffOn ℝ d u V := hu_cd'.mono hVV'
  have hu2 : ContDiffOn ℝ 2 u V := hu_cd.of_le (by exact_mod_cast hd)
  have hζc : ContinuousOn ζ (Ici 0) := continuousOn_radial_of_contDiff hd hζ_cd
  obtain ⟨C₁, hC₁, hI_bd⟩ :=
    uniform_diff_u_uh_on_compact_le hU ha2 hinc hδ hΩ hstrip hζ hζc hu2 hX hX_pos
  obtain ⟨C₂, hC₂, hQ_bd⟩ :=
    exists_quadrature_err_on_compact hU ha hinc hℓ' hδ hΩ' hstrip hζ hζ_cd hu_cd hX hX_pos hA
  obtain ⟨C_W, hC_W, hW_bd⟩ :=
    exists_discrApprox_one_bound_on_compact hU ha hinc hℓ' hδ hΩ' hstrip hζ hζ_cd hX hX_pos
      (B := B) hA
  obtain ⟨M_ζ, hM_ζ, hζ_lip⟩ := exists_lipschitz_radial_kernel hd hζ hζ_cd
  obtain ⟨M_inv, hMinv_pos, hMinv⟩ := hinv
  obtain ⟨x_min, hx_min_X, hx_min⟩ :=
    hX.exists_isMinOn hX_ne (continuous_firstCoord hd).continuousOn
  let η_X : ℝ := firstCoord x_min
  have hη_pos : 0 < η_X := mem_upperHalfSpace_iff.mp (hX_pos hx_min_X)
  let r_ext : ℝ := δ + η_X / 2
  have hr_ext_pos : 0 < r_ext := by positivity
  let K_ext : Set (CoordinateSpace d) := Metric.cthickening r_ext X
  have hK_comp : IsCompact K_ext := hX.cthickening
  have hK_strip : K_ext ⊆ halfSpaceStrip d δ :=
    cthickening_subset_halfSpaceStrip_of_min hd hX hX_ne hη_pos hx_min hr_ext_pos.le le_rfl
  have hK_V : K_ext ⊆ V := hK_strip.trans hstrip
  have hK_ne : K_ext.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hX_ne
    exact ⟨x₀, Metric.self_subset_cthickening X hx₀⟩
  have hcont_s : ContinuousOn (fun y : CoordinateSpace d ↦ (Φ_eph.symm y).1) K_ext :=
    continuous_fst.comp_continuousOn (Φ_eph.continuousOn_symm.mono hK_V)
  obtain ⟨y_max, _, hy_max⟩ := hK_comp.exists_isMaxOn hK_ne hcont_s
  let s_max : ℝ := (Φ_eph.symm y_max).1
  let T_X' : ℝ := max (s_max + 1) 1
  have hTX'_pos : 0 < T_X' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hs_lt_TX' : ∀ y ∈ K_ext, (Φ_eph.symm y).1 < T_X' := fun y hy ↦
    lt_of_le_of_lt (hy_max hy) (lt_of_lt_of_le (by linarith) (le_max_left _ _))
  let t' : ℝ := (-ℓ' + (-ℓ)) / 2
  let T' : ℝ := 2 * T_X' + 1
  have ht'ℓ' : -ℓ' < t' := by dsimp only [t']; linarith
  have ht'ℓ : t' < -ℓ := by dsimp only [t']; linarith
  have ht'0 : t' < 0 := by linarith
  have h0T' : 0 < T' := by dsimp only [T']; linarith
  obtain ⟨Δ₀, hΔ₀, C_Φ, hC_Φ, _, _, C_ρ, hC_ρ, _, _, C_ρ0, hC_ρ0, heul⟩ :=
    lemma_euler_cv hU ha2 hinc hℓ'_pos hΩ' hreg' hu_diff hpde hbc ht'ℓ' ht'0 h0T'
  obtain ⟨C_w0, hC_w0, _, _, _, _, _, _, _, _, hwk_rho⟩ :=
    lemma_bound_wk_rhok hU ha2 hinc hℓ'_pos hΩ' hreg' hu_diff hpde hbc ht'ℓ' ht'0 h0T'
  obtain ⟨Ma, hMa_nn, hMa'⟩ := hreg'.exists_norm_a_le hV'_open
  obtain ⟨Mda, hMda_nn, hMda'⟩ := hreg'.exists_norm_fderiv_a_le hV'_open
  obtain ⟨Δ_mono, hΔ_mono, heul_mono⟩ := eulerPos_forward_monotone hU ha1 hinc hℓ hδ hΩ hstrip
    hMinv_pos hMa_nn hMda_nn hMinv (fun y hy ↦ hMa' y (hVV' hy)) (fun y hy ↦ hMda' y (hVV' hy))
  let C_cnt : ℝ := (4 * M_inv + 3 * A * B) * (4 * M_inv + 3 * B) ^ (d - 1)
  have hC_cnt_pos : 0 < C_cnt := by positivity
  let C₀ : ℝ := max 1 (max C_Φ (max (δ / Δ₀) (max (δ / Δ_mono) (2 * δ * C_Φ / η_X))))
  let C₃ : ℝ := (C_ρ / C_w0) * (1 + C_W * B ^ d) * δ + C_cnt * C_ρ0 * M_ζ * C_Φ
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hC₃_pos : 0 < C₃ := by positivity
  refine ⟨C₀, hC₀_pos, C₁, hC₁, C₂, hC₂, C₃, hC₃_pos,
    fun {h ε Δs} hh hhδ hε hεB hΔs hΔA hC₀Δ x hxX ↦ ?_⟩
  have hΔ_le_Δ₀ : Δs ≤ Δ₀ := by
    have hc : δ / Δ₀ ≤ C₀ :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have h1 : (δ / Δ₀) * Δs ≤ δ := (mul_le_mul_of_nonneg_right hc hΔs.le).trans (hC₀Δ.trans hhδ)
    have h2 : δ * Δs ≤ δ * Δ₀ := by
      calc δ * Δs = (δ / Δ₀) * Δs * Δ₀ := by field_simp [hΔ₀.ne']
        _ ≤ δ * Δ₀ := mul_le_mul_of_nonneg_right h1 hΔ₀.le
    exact le_of_mul_le_mul_left h2 hδ
  have hΔ_le_Δmono : Δs ≤ Δ_mono := by
    have hc : δ / Δ_mono ≤ C₀ := (le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have h1 : (δ / Δ_mono) * Δs ≤ δ :=
      (mul_le_mul_of_nonneg_right hc hΔs.le).trans (hC₀Δ.trans hhδ)
    have h2 : δ * Δs ≤ δ * Δ_mono := by
      calc δ * Δs = (δ / Δ_mono) * Δs * Δ_mono := by field_simp [hΔ_mono.ne']
        _ ≤ δ * Δ_mono := mul_le_mul_of_nonneg_right h1 hΔ_mono.le
    exact le_of_mul_le_mul_left h2 hδ
  have hCΦΔ_le_h : C_Φ * Δs ≤ h := by
    have hc : C_Φ ≤ C₀ := (le_max_left _ _).trans (le_max_right _ _)
    exact (mul_le_mul_of_nonneg_right hc hΔs.le).trans hC₀Δ
  have hCΦΔ_le_η : C_Φ * Δs ≤ η_X / 2 := by
    have h1 : (2 * δ * C_Φ / η_X) * Δs ≤ δ := by
      have hc : 2 * δ * C_Φ / η_X ≤ C₀ := (le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      exact (mul_le_mul_of_nonneg_right hc hΔs.le).trans (hC₀Δ.trans hhδ)
    have h2 : (2 * C_Φ * Δs / η_X) * δ ≤ 1 * δ := by
      calc (2 * C_Φ * Δs / η_X) * δ = (2 * δ * C_Φ / η_X) * Δs := by ring
        _ ≤ 1 * δ := by linarith
    have h3 : 2 * C_Φ * Δs / η_X ≤ 1 := le_of_mul_le_mul_right h2 hδ
    have h4 : 2 * C_Φ * Δs ≤ η_X := (div_le_one hη_pos).mp h3
    linarith
  let σ : ℝ := (Φ_eph.symm x).1
  let ξ : CoordinateSpace (d - 1) := (Φ_eph.symm x).2
  let R : ℝ := 2 * M_inv * h
  let J₀ : Finset ℤ := Finset.Icc ⌊(σ - R) / Δs⌋ ⌈(σ + R) / Δs⌉
  let J : Finset ℤ := J₀.filter fun j ↦ lowerTimeIndex ℓ Δs ≤ j ∧ j ≤ ⌊2 * T_X' / Δs⌋
  let K : Finset (Fin (d - 1) → ℤ) :=
    Fintype.piFinset fun r : Fin (d - 1) ↦ Finset.Icc ⌊(ξ r - R) / ε⌋ ⌈(ξ r + R) / ε⌉
  have hfl_low_base : ⌊t' / Δs⌋ ≤ lowerTimeIndex ℓ Δs := by
    have h1 : (⌊t' / Δs⌋ : ℝ) * Δs ≤ t' := by
      calc (⌊t' / Δs⌋ : ℝ) * Δs ≤ (t' / Δs) * Δs :=
          mul_le_mul_of_nonneg_right (Int.floor_le _) hΔs.le
        _ = t' := div_mul_cancel₀ _ hΔs.ne'
    have h2 := gridTime_lowerTimeIndex_ge (ℓ := ℓ) hΔs
    rw [gridTime_apply] at h2
    have h3 : (⌊t' / Δs⌋ : ℝ) * Δs < (lowerTimeIndex ℓ Δs : ℝ) * Δs :=
      h1.trans_lt (ht'ℓ.trans_le h2)
    exact Int.cast_le.mp (lt_of_mul_lt_mul_right h3 hΔs.le).le
  have hJ_low : ∀ j ∈ J, lowerTimeIndex ℓ Δs ≤ j := fun j hj ↦ (Finset.mem_filter.mp hj).2.1
  have hJ_rng : ∀ j ∈ J, ⌊t' / Δs⌋ ≤ j ∧ j ≤ ⌊T' / Δs⌋ := fun j hj ↦ by
    have hjl : lowerTimeIndex ℓ Δs ≤ j := (Finset.mem_filter.mp hj).2.1
    have hjh : j ≤ ⌊2 * T_X' / Δs⌋ := (Finset.mem_filter.mp hj).2.2
    have hfl_hi : ⌊2 * T_X' / Δs⌋ ≤ ⌊T' / Δs⌋ :=
      Int.floor_mono (div_le_div_of_nonneg_right (by dsimp only [T']; linarith) hΔs.le)
    exact ⟨hfl_low_base.trans hjl, hjh.trans hfl_hi⟩
  have hJ_Icc : ∀ j ∈ J, gridTime Δs j ∈ Icc t' T' := fun j hj ↦ by
    have hj_l := hJ_low j hj
    have hj_h := (Finset.mem_filter.mp hj).2.2
    refine ⟨?_, ?_⟩
    · have h1 := gridTime_lowerTimeIndex_ge (ℓ := ℓ) hΔs
      have h2 : gridTime Δs (lowerTimeIndex ℓ Δs) ≤ gridTime Δs j := by
        rw [gridTime_apply, gridTime_apply]
        exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr hj_l) hΔs.le
      linarith
    · rw [gridTime_apply]
      have h1 : (j : ℝ) ≤ (⌊2 * T_X' / Δs⌋ : ℝ) := Int.cast_le.mpr hj_h
      have h2 : (⌊2 * T_X' / Δs⌋ : ℝ) ≤ 2 * T_X' / Δs := Int.floor_le _
      have h3 : (j : ℝ) * Δs ≤ 2 * T_X' :=
        (mul_le_mul_of_nonneg_right (h1.trans h2) hΔs.le).trans_eq (div_mul_cancel₀ _ hΔs.ne')
      dsimp only [T']
      linarith
  have hΦ_symm_diff : ∀ y ∈ V, DifferentiableAt ℝ Φ_eph.symm y := fun y hy ↦ by
    have hha1' : ContDiffOn ℝ ((0 : ℕ∞) + 1 : ℕ∞) a U := by simpa using ha1
    exact ((contDiffOn_charPartialHomeomorph_symm hU hha1' hinc (isOpen_omegaTube ℓ)
      hΩ).differentiableOn one_ne_zero).differentiableAt (hV_open.mem_nhds hy)
  have hx_strip : x ∈ halfSpaceStrip d δ :=
    closedUpperHalfSpace_subset_halfSpaceStrip hδ (upperHalfSpace_subset_closedUpperHalfSpace
      (hX_pos hxX))
  have hactive_supp : ∀ (j : ℤ) (k : Fin (d - 1) → ℤ), lowerTimeIndex ℓ Δs ≤ j →
      (partPos hd U a ε k (gridTime Δs j) ∈ closedBall x h ∨
        eulerPos hd a ε Δs k j ∈ closedBall x h) →
      j ∈ J ∧ k ∈ K := by
    intro j k hj_lo hmem
    have hs_ge_negℓ : -ℓ ≤ gridTime Δs j := by
      have h1 := gridTime_lowerTimeIndex_ge (ℓ := ℓ) hΔs
      have h2 : gridTime Δs (lowerTimeIndex ℓ Δs) ≤ gridTime Δs j := by
        rw [gridTime_apply, gridTime_apply]
        exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr hj_lo) hΔs.le
      exact h1.trans h2
    have hpt_tube' : (gridTime Δs j, transverseNode d ε k) ∈ omegaTube d ℓ' :=
      mem_omegaTube_iff.mpr (lt_of_lt_of_le (neg_lt_neg hℓ') hs_ge_negℓ)
    have hj_upper : j ≤ ⌊2 * T_X' / Δs⌋ := by
      rcases le_or_gt j 0 with hj0 | hj0
      · exact hj0.trans (Int.floor_nonneg.mpr (div_nonneg (by positivity) hΔs.le))
      · rcases hmem with hp_ball | he_ball
        · have hp_K : partPos hd U a ε k (gridTime Δs j) ∈ K_ext :=
            Metric.closedBall_subset_cthickening hxX r_ext
              (closedBall_subset_closedBall (hhδ.trans (by dsimp only [r_ext]; linarith)) hp_ball)
          have hp_V : partPos hd U a ε k (gridTime Δs j) ∈ V := hK_V hp_K
          have hsymm_eq : Φ_eph.symm (partPos hd U a ε k (gridTime Δs j)) =
              (gridTime Δs j, transverseNode d ε k) := by
            rw [charPartialHomeomorph_symm_eqOn hU ha1 hinc hℓ'.le hΩ' hΩ hp_V, partPos_def,
              ← charPartialHomeomorph_apply hU ha1 hinc (isOpen_omegaTube ℓ') hΩ']
            exact Φ_eph'.left_inv hpt_tube'
          have hs_lt : gridTime Δs j < 2 * T_X' := by
            have h1 := hs_lt_TX' _ hp_K
            rw [hsymm_eq] at h1
            linarith
          exact Int.le_floor.mpr ((le_div_iff₀ hΔs).mpr (by simpa [gridTime_apply] using hs_lt.le))
        · lift j to ℕ using hj0.le
          have hm := heul_mono hΔs hΔ_le_Δmono ε k j
          have he_K : eulerPos hd a ε Δs k j ∈ K_ext :=
            Metric.closedBall_subset_cthickening hxX r_ext
              (closedBall_subset_closedBall (hhδ.trans (by dsimp only [r_ext]; linarith)) he_ball)
          have hs_lt := hs_lt_TX' _ he_K
          have hmul : (j : ℝ) * Δs < 2 * T_X' := by linarith [hm.2]
          exact Int.le_floor.mpr ((le_div_iff₀ hΔs).mpr hmul.le)
    have hfl_low : ⌊t' / Δs⌋ ≤ j := hfl_low_base.trans hj_lo
    have hfl_hi : j ≤ ⌊T' / Δs⌋ :=
      hj_upper.trans (Int.floor_mono (div_le_div_of_nonneg_right (by dsimp only [T']; linarith)
        hΔs.le))
    have heul_jk := heul hΔs hΔ_le_Δ₀ hε.le k j hfl_low hfl_hi
    have hp_dist_2h : ‖partPos hd U a ε k (gridTime Δs j) - x‖ ≤ 2 * h := by
      rcases hmem with hp_ball | he_ball
      · rw [mem_closedBall_iff_norm] at hp_ball
        linarith
      · rw [mem_closedBall_iff_norm] at he_ball
        calc ‖partPos hd U a ε k (gridTime Δs j) - x‖
            ≤ ‖partPos hd U a ε k (gridTime Δs j) - eulerPos hd a ε Δs k j‖ +
                ‖eulerPos hd a ε Δs k j - x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ C_Φ * Δs + h := add_le_add heul_jk.2.1 he_ball
          _ ≤ h + h := add_le_add hCΦΔ_le_h le_rfl
          _ = 2 * h := by ring
    have hp_dist_ext : ‖partPos hd U a ε k (gridTime Δs j) - x‖ ≤ r_ext := by
      rcases hmem with hp_ball | he_ball
      · rw [mem_closedBall_iff_norm] at hp_ball
        dsimp only [r_ext]
        linarith
      · rw [mem_closedBall_iff_norm] at he_ball
        calc ‖partPos hd U a ε k (gridTime Δs j) - x‖
            ≤ ‖partPos hd U a ε k (gridTime Δs j) - eulerPos hd a ε Δs k j‖ +
                ‖eulerPos hd a ε Δs k j - x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ C_Φ * Δs + h := add_le_add heul_jk.2.1 he_ball
          _ ≤ η_X / 2 + δ := add_le_add hCΦΔ_le_η hhδ
          _ = r_ext := by dsimp only [r_ext]; ring
    have hp_K : partPos hd U a ε k (gridTime Δs j) ∈ K_ext :=
      Metric.closedBall_subset_cthickening hxX r_ext (mem_closedBall_iff_norm.mpr hp_dist_ext)
    have hp_strip : partPos hd U a ε k (gridTime Δs j) ∈ halfSpaceStrip d δ := hK_strip hp_K
    have hp_V : partPos hd U a ε k (gridTime Δs j) ∈ V := hstrip hp_strip
    have hsymm_eq : Φ_eph.symm (partPos hd U a ε k (gridTime Δs j)) =
        (gridTime Δs j, transverseNode d ε k) := by
      rw [charPartialHomeomorph_symm_eqOn hU ha1 hinc hℓ'.le hΩ' hΩ hp_V, partPos_def,
        ← charPartialHomeomorph_apply hU ha1 hinc (isOpen_omegaTube ℓ') hΩ']
      exact Φ_eph'.left_inv hpt_tube'
    have hlip_inv : ‖Φ_eph.symm (partPos hd U a ε k (gridTime Δs j)) - Φ_eph.symm x‖ ≤ R := by
      have h1 := (convex_halfSpaceStrip hd δ).norm_image_sub_le_of_norm_fderiv_le
        (fun y hy ↦ hΦ_symm_diff y (hstrip hy)) (fun y hy ↦ hMinv y (hstrip hy))
        hx_strip hp_strip
      exact h1.trans (by dsimp only [R]; nlinarith [hMinv_pos])
    rw [hsymm_eq] at hlip_inv
    have hfst : |(gridTime Δs j) - σ| ≤ R := by
      have h1 : ‖((gridTime Δs j, transverseNode d ε k) - Φ_eph.symm x).1‖ ≤
          ‖(gridTime Δs j, transverseNode d ε k) - Φ_eph.symm x‖ := le_max_left _ _
      simpa [Real.norm_eq_abs, σ] using h1.trans hlip_inv
    have hsnd : ‖transverseNode d ε k - ξ‖ ≤ R := by
      have h1 : ‖((gridTime Δs j, transverseNode d ε k) - Φ_eph.symm x).2‖ ≤
          ‖(gridTime Δs j, transverseNode d ε k) - Φ_eph.symm x‖ := le_max_right _ _
      simpa [ξ] using h1.trans hlip_inv
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hj_lo, hj_upper⟩,
      Fintype.mem_piFinset.mpr fun r ↦ Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
    · have h1 : (σ - R) / Δs ≤ (j : ℝ) := (div_le_iff₀ hΔs).mpr (by
        rw [← gridTime_apply]; linarith [(abs_le.mp hfst).1])
      exact Int.cast_le.mp ((Int.floor_le _).trans h1)
    · have h1 : (j : ℝ) ≤ (σ + R) / Δs := (le_div_iff₀ hΔs).mpr (by
        rw [← gridTime_apply]; linarith [(abs_le.mp hfst).2])
      exact Int.cast_le.mp (h1.trans (Int.le_ceil _))
    · have h1 : |((k r : ℝ) * ε - ξ r)| ≤ R := by
        simpa [transverseNode_apply] using (PiLp.norm_apply_le (transverseNode d ε k - ξ) r).trans
          hsnd
      have h2 : (ξ r - R) / ε ≤ (k r : ℝ) := (div_le_iff₀ hε).mpr (by linarith [(abs_le.mp h1).1])
      exact Int.cast_le.mp ((Int.floor_le _).trans h2)
    · have h1 : |((k r : ℝ) * ε - ξ r)| ≤ R := by
        simpa [transverseNode_apply] using (PiLp.norm_apply_le (transverseNode d ε k - ξ) r).trans
          hsnd
      have h2 : (k r : ℝ) ≤ (ξ r + R) / ε := (le_div_iff₀ hε).mpr (by linarith [(abs_le.mp h1).2])
      exact Int.cast_le.mp (h2.trans (Int.le_ceil _))
  have hdiscr_sum : discrApprox hd U a u ζ ℓ h ε Δs x =
      ∑ j ∈ J, ∑ k ∈ K,
        scaledPartRho hd U a u ε Δs k (gridTime Δs j) *
          scaledKernel d ζ h (x - partPos hd U a ε k (gridTime Δs j)) :=
    discrApprox_eq_sum_of_finite hζ hh hJ_low fun j k hjl hm ↦
      hactive_supp j k hjl (Or.inl hm)
  have hdiscr1_sum : discrApprox hd U a (1 : CoordinateSpace d → ℝ) ζ ℓ h ε Δs x =
      ∑ j ∈ J, ∑ k ∈ K,
        scaledPartWeight hd U a ε Δs k (gridTime Δs j) *
          scaledKernel d ζ h (x - partPos hd U a ε k (gridTime Δs j)) := by
    have h1 := discrApprox_eq_sum_of_finite (u := (1 : CoordinateSpace d → ℝ)) hζ hh hJ_low
      fun j k hjl hm ↦ hactive_supp j k hjl (Or.inl hm)
    refine h1.trans (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [scaledPartRho_eq_mul, partVal_def, Pi.one_apply, mul_one]
  have hfull_sum : fullyDiscrApprox hd a g S a₀ ζ ℓ h ε Δs x =
      ∑ j ∈ J, ∑ k ∈ K,
        eulerRho hd a g S a₀ ε Δs k j *
          scaledKernel d ζ h (x - eulerPos hd a ε Δs k j) := by
    rw [fullyDiscrApprox_def]
    exact fullyDiscrApproxWith_eq_sum_of_finite hζ hh hJ_low fun j k hjl hm ↦
      hactive_supp j k hjl (Or.inr hm)
  have hsplit_F : discrApprox hd U a u ζ ℓ h ε Δs x - fullyDiscrApprox hd a g S a₀ ζ ℓ h ε Δs x =
      (∑ j ∈ J, ∑ k ∈ K,
        (scaledPartRho hd U a u ε Δs k (gridTime Δs j) - eulerRho hd a g S a₀ ε Δs k j) *
          scaledKernel d ζ h (x - partPos hd U a ε k (gridTime Δs j))) +
      (∑ j ∈ J, ∑ k ∈ K,
        eulerRho hd a g S a₀ ε Δs k j *
          (scaledKernel d ζ h (x - partPos hd U a ε k (gridTime Δs j)) -
            scaledKernel d ζ h (x - eulerPos hd a ε Δs k j))) := by
    rw [hdiscr_sum, hfull_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hF_rho :
      |∑ j ∈ J, ∑ k ∈ K,
          (scaledPartRho hd U a u ε Δs k (gridTime Δs j) - eulerRho hd a g S a₀ ε Δs k j) *
            scaledKernel d ζ h (x - partPos hd U a ε k (gridTime Δs j))| ≤
        (C_ρ / C_w0) * (1 + C_W * B ^ d) * δ * (Δs / h) := by
    have hsum_le :
        |∑ j ∈ J, ∑ k ∈ K,
            (scaledPartRho hd U a u ε Δs k (gridTime Δs j) - eulerRho hd a g S a₀ ε Δs k j) *
              scaledKernel d ζ h (x - partPos hd U a ε k (gridTime Δs j))| ≤
          ∑ j ∈ J, ∑ k ∈ K,
            (C_ρ / C_w0) * Δs * scaledPartWeight hd U a ε Δs k (gridTime Δs j) *
              scaledKernel d ζ h (x - partPos hd U a ε k (gridTime Δs j)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      have hjl : ⌊t' / Δs⌋ ≤ j := (hJ_rng j hj).1
      have hjh : j ≤ ⌊T' / Δs⌋ := (hJ_rng j hj).2
      have hrho_err := (heul hΔs hΔ_le_Δ₀ hε.le k j hjl hjh).2.2.2.1
      have hw_low := ((hwk_rho hε.le k).1 (gridTime Δs j) (hJ_Icc j hj)).1
      have hk_nn := scaledKernel_nonneg hζ hh.le (x - partPos hd U a ε k (gridTime Δs j))
      have hcoef : C_ρ * Δs ^ 2 * ε ^ (d - 1) ≤
          (C_ρ / C_w0) * Δs * scaledPartWeight hd U a ε Δs k (gridTime Δs j) := by
        rw [scaledPartWeight_apply]
        have h1 : (C_ρ / C_w0) * Δs * (Δs * (C_w0 * ε ^ (d - 1))) ≤
            (C_ρ / C_w0) * Δs * (Δs * partWeight hd U a ε k (gridTime Δs j)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw_low hΔs.le) (by positivity)
        have h2 : (C_ρ / C_w0) * Δs * (Δs * (C_w0 * ε ^ (d - 1))) = C_ρ * Δs ^ 2 * ε ^ (d - 1) := by
          field_simp [hC_w0.ne']
        exact h2 ▸ h1
      rw [abs_mul, abs_of_nonneg hk_nn]
      exact mul_le_mul_of_nonneg_right (hrho_err.trans hcoef) hk_nn
    have hfactor :
        ∑ j ∈ J, ∑ k ∈ K,
            (C_ρ / C_w0) * Δs * scaledPartWeight hd U a ε Δs k (gridTime Δs j) *
              scaledKernel d ζ h (x - partPos hd U a ε k (gridTime Δs j)) =
          (C_ρ / C_w0) * Δs * discrApprox hd U a (1 : CoordinateSpace d → ℝ) ζ ℓ h ε Δs x := by
      rw [hdiscr1_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have h1_bd := (hW_bd x hxX hh hhδ hε hεB hΔs hΔA).2
    have hΔ_div : Δs ≤ δ * (Δs / h) := by
      have h1 : Δs / h * h ≤ Δs / h * δ := mul_le_mul_of_nonneg_left hhδ (div_pos hΔs hh).le
      rw [div_mul_cancel₀ _ hh.ne'] at h1
      linarith
    calc |∑ j ∈ J, ∑ k ∈ K,
            (scaledPartRho hd U a u ε Δs k (gridTime Δs j) - eulerRho hd a g S a₀ ε Δs k j) *
              scaledKernel d ζ h (x - partPos hd U a ε k (gridTime Δs j))|
        ≤ (C_ρ / C_w0) * Δs * discrApprox hd U a (1 : CoordinateSpace d → ℝ) ζ ℓ h ε Δs x :=
          hsum_le.trans_eq hfactor
      _ ≤ (C_ρ / C_w0) * Δs * (1 + C_W * B ^ d) :=
          mul_le_mul_of_nonneg_left h1_bd (by positivity)
      _ = (C_ρ / C_w0) * (1 + C_W * B ^ d) * Δs := by ring
      _ ≤ (C_ρ / C_w0) * (1 + C_W * B ^ d) * (δ * (Δs / h)) :=
          mul_le_mul_of_nonneg_left hΔ_div (by positivity)
      _ = (C_ρ / C_w0) * (1 + C_W * B ^ d) * δ * (Δs / h) := by ring
  have hF_zeta :
      |∑ j ∈ J, ∑ k ∈ K,
          eulerRho hd a g S a₀ ε Δs k j *
            (scaledKernel d ζ h (x - partPos hd U a ε k (gridTime Δs j)) -
              scaledKernel d ζ h (x - eulerPos hd a ε Δs k j))| ≤
        C_cnt * C_ρ0 * M_ζ * C_Φ * (Δs / h) := by
    let term_bd : ℝ := (C_ρ0 * Δs * ε ^ (d - 1)) * (M_ζ * (C_Φ * Δs) / h ^ (d + 1))
    have hsum_le :
        |∑ j ∈ J, ∑ k ∈ K,
            eulerRho hd a g S a₀ ε Δs k j *
              (scaledKernel d ζ h (x - partPos hd U a ε k (gridTime Δs j)) -
                scaledKernel d ζ h (x - eulerPos hd a ε Δs k j))| ≤
          (J.card : ℝ) * (K.card : ℝ) * term_bd := by
      have hterm : ∀ j ∈ J, ∀ k ∈ K,
          |eulerRho hd a g S a₀ ε Δs k j *
            (scaledKernel d ζ h (x - partPos hd U a ε k (gridTime Δs j)) -
              scaledKernel d ζ h (x - eulerPos hd a ε Δs k j))| ≤ term_bd := fun j hj k _ ↦ by
        have hjl : ⌊t' / Δs⌋ ≤ j := (hJ_rng j hj).1
        have hjh : j ≤ ⌊T' / Δs⌋ := (hJ_rng j hj).2
        have heul_jk := heul hΔs hΔ_le_Δ₀ hε.le k j hjl hjh
        have hrho_bd := heul_jk.2.2.2.2.2
        have hpos_bd := heul_jk.2.1
        have hker_bd := (hζ_lip hh x _ _).trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpos_bd hM_ζ.le)
            (pow_pos hh (d + 1)).le)
        rw [abs_mul]
        exact mul_le_mul hrho_bd hker_bd (abs_nonneg _) (by positivity)
      calc |∑ j ∈ J, ∑ k ∈ K,
              eulerRho hd a g S a₀ ε Δs k j *
                (scaledKernel d ζ h (x - partPos hd U a ε k (gridTime Δs j)) -
                  scaledKernel d ζ h (x - eulerPos hd a ε Δs k j))|
          ≤ ∑ j ∈ J, ∑ k ∈ K, |eulerRho hd a g S a₀ ε Δs k j *
              (scaledKernel d ζ h (x - partPos hd U a ε k (gridTime Δs j)) -
                scaledKernel d ζ h (x - eulerPos hd a ε Δs k j))| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _j ∈ J, ∑ _k ∈ K, term_bd :=
            Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun k hk ↦ hterm j hj k hk
        _ = (J.card : ℝ) * (K.card : ℝ) * term_bd := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            ring
    have hR_nn : 0 ≤ R := by dsimp only [R]; positivity
    have hJ_card : (J.card : ℝ) ≤ (4 * M_inv + 3 * A * B) * (h / Δs) := by
      have hsub : J.card ≤ J₀.card := Finset.card_filter_le _ _
      have h1 : (J₀.card : ℝ) ≤ 2 * R / Δs + 3 := card_int_Icc_le hR_nn hΔs
      have h2 : 3 ≤ 3 * (A * B * (h / Δs)) := by
        have hΔBh : Δs ≤ A * B * h :=
          hΔA.trans ((mul_le_mul_of_nonneg_left hεB hA.le).trans_eq (by ring))
        have : 1 ≤ A * B * (h / Δs) := by
          rw [mul_div_assoc', le_div_iff₀ hΔs]
          linarith
        linarith
      calc (J.card : ℝ) ≤ (J₀.card : ℝ) := by exact_mod_cast hsub
        _ ≤ 2 * R / Δs + 3 := h1
        _ ≤ 4 * M_inv * (h / Δs) + 3 * (A * B * (h / Δs)) := by
            dsimp only [R]; linarith [show 2 * (2 * M_inv * h) / Δs = 4 * M_inv * (h / Δs) by ring]
        _ = (4 * M_inv + 3 * A * B) * (h / Δs) := by ring
    have hK_card : (K.card : ℝ) ≤ (4 * M_inv + 3 * B) ^ (d - 1) * (h / ε) ^ (d - 1) := by
      have hcard_eq : K.card = ∏ r : Fin (d - 1),
          (Finset.Icc ⌊(ξ r - R) / ε⌋ ⌈(ξ r + R) / ε⌉).card :=
        Fintype.card_piFinset _
      have hprod_le : ∀ r : Fin (d - 1),
          ((Finset.Icc ⌊(ξ r - R) / ε⌋ ⌈(ξ r + R) / ε⌉).card : ℝ) ≤
            (4 * M_inv + 3 * B) * (h / ε) := fun r ↦ by
        have h1 : ((Finset.Icc ⌊(ξ r - R) / ε⌋ ⌈(ξ r + R) / ε⌉).card : ℝ) ≤ 2 * R / ε + 3 :=
          card_int_Icc_le hR_nn hε
        have h2 : 1 ≤ B * (h / ε) := by
          rw [mul_div_assoc', le_div_iff₀ hε]
          linarith
        calc ((Finset.Icc ⌊(ξ r - R) / ε⌋ ⌈(ξ r + R) / ε⌉).card : ℝ)
            ≤ 2 * R / ε + 3 := h1
          _ ≤ 4 * M_inv * (h / ε) + 3 * (B * (h / ε)) := by
              dsimp only [R]; linarith [show 2 * (2 * M_inv * h) / ε = 4 * M_inv * (h / ε) by ring]
          _ = (4 * M_inv + 3 * B) * (h / ε) := by ring
      have hcast_eq : (K.card : ℝ) = ∏ r : Fin (d - 1),
          ((Finset.Icc ⌊(ξ r - R) / ε⌋ ⌈(ξ r + R) / ε⌉).card : ℝ) := by
        exact_mod_cast hcard_eq
      rw [hcast_eq]
      calc ∏ r : Fin (d - 1), ((Finset.Icc ⌊(ξ r - R) / ε⌋ ⌈(ξ r + R) / ε⌉).card : ℝ)
          ≤ ∏ _r : Fin (d - 1), ((4 * M_inv + 3 * B) * (h / ε)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) (fun r _ ↦ hprod_le r)
        _ = ((4 * M_inv + 3 * B) * (h / ε)) ^ (d - 1) := by
            simp [Finset.prod_const, Fintype.card_fin]
        _ = (4 * M_inv + 3 * B) ^ (d - 1) * (h / ε) ^ (d - 1) := mul_pow _ _ _
    have hJK_card : (J.card : ℝ) * (K.card : ℝ) ≤ C_cnt * ((h / Δs) * (h / ε) ^ (d - 1)) := by
      have h1 := mul_le_mul hJ_card hK_card (Nat.cast_nonneg _) (by positivity)
      dsimp only [C_cnt]
      linarith
    have hpow_d : h ^ d = h * h ^ (d - 1) := by
      have hd1 : d = 1 + (d - 1) := by omega
      nth_rw 1 [hd1, pow_add, pow_one]
    have hterm_simp :
        C_cnt * ((h / Δs) * (h / ε) ^ (d - 1)) * term_bd =
          C_cnt * C_ρ0 * M_ζ * C_Φ * (Δs / h) := by
      dsimp only [term_bd]
      rw [div_pow, pow_succ h d, hpow_d]
      field_simp [hh.ne', hε.ne', hΔs.ne']
    calc |∑ j ∈ J, ∑ k ∈ K,
            eulerRho hd a g S a₀ ε Δs k j *
              (scaledKernel d ζ h (x - partPos hd U a ε k (gridTime Δs j)) -
                scaledKernel d ζ h (x - eulerPos hd a ε Δs k j))|
        ≤ (J.card : ℝ) * (K.card : ℝ) * term_bd := hsum_le
      _ ≤ (C_cnt * ((h / Δs) * (h / ε) ^ (d - 1))) * term_bd :=
          mul_le_mul_of_nonneg_right hJK_card (by dsimp only [term_bd]; positivity)
      _ = C_cnt * C_ρ0 * M_ζ * C_Φ * (Δs / h) := hterm_simp
  have hI_term := hI_bd x hxX hh hhδ
  have hQ_term := hQ_bd x hxX hh hhδ hε hΔs hΔA
  have hF_term : |discrApprox hd U a u ζ ℓ h ε Δs x - fullyDiscrApprox hd a g S a₀ ζ ℓ h ε Δs x| ≤
      C₃ * (Δs / h) := by
    rw [hsplit_F]
    refine (abs_add_le _ _).trans ((add_le_add hF_rho hF_zeta).trans_eq ?_)
    dsimp only [C₃]
    ring
  rw [remark_terms_th hd U a g S a₀ u ζ ℓ h ε Δs x]
  calc |(u x - kernelConv d ζ h u x) +
          (kernelConv d ζ h u x - discrApprox hd U a u ζ ℓ h ε Δs x) +
          (discrApprox hd U a u ζ ℓ h ε Δs x - fullyDiscrApprox hd a g S a₀ ζ ℓ h ε Δs x)|
      ≤ |(u x - kernelConv d ζ h u x) +
            (kernelConv d ζ h u x - discrApprox hd U a u ζ ℓ h ε Δs x)| +
          |discrApprox hd U a u ζ ℓ h ε Δs x - fullyDiscrApprox hd a g S a₀ ζ ℓ h ε Δs x| :=
        abs_add_le _ _
    _ ≤ (|u x - kernelConv d ζ h u x| +
            |kernelConv d ζ h u x - discrApprox hd U a u ζ ℓ h ε Δs x|) +
          |discrApprox hd U a u ζ ℓ h ε Δs x - fullyDiscrApprox hd a g S a₀ ζ ℓ h ε Δs x| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (C₁ * h ^ 2 + C₂ * (ε / h) ^ d) + C₃ * (Δs / h) :=
        add_le_add (add_le_add hI_term hQ_term) hF_term
    _ = C₁ * h ^ 2 + C₂ * (ε / h) ^ d + C₃ * (Δs / h) := by ring

/-- **Theorem `th_cv_scheme`** (Section 3.4, `sample.tex:949-980`, with sharp tube extension
`ℓ < ℓ'`): under `a ∈ C^{d+1}(U)`, `g ∈ C^d(ℝ^{d-1})`, `a₀, S ∈ C^d(V')`, `HasRegData` and
classical PDE solution `u` on the extended tube `V' = Φ(Ω_{ℓ'})` (`ℓ < ℓ'`), `U_δ ⊆ V = Φ(Ω_ℓ)`,
`∇(Φ⁻¹) ∈ L^∞(V)`, radial kernel `ζ ∈ C^d(ℝ^d)` (`IsRadialKernel d ζ`), compact `X ⊂ ℝ^d_+`,
and mesh ratios `0 < h ≤ δ`, `0 < ε ≤ B h`, `0 < Δs ≤ A ε`:
1. there exist `-ℓ < t_X < 0 < T_X` and compact `Ξ_X ⊂ ℝ^{d-1}` with
   `⋃ x ∈ X, closedBall x δ ⊆ Φ((t_X, T_X) × Ξ_X)`;
2. there exist constants `C₀, C₁, C₂, C₃ > 0` independent of `h, ε, Δs` such that whenever
   `C₀ Δs ≤ h`, every `x ∈ X` satisfies
   `|u(x) - \widetilde{u}_h^{\varepsilon,\Delta s}(x)| ≤ C₁ h² + C₂ (ε/h)^d + C₃ (Δs/h)`. -/
theorem th_cv_scheme {d : ℕ} {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ ((d : ℕ∞) + 1 : ℕ∞) a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β)
    {g : CoordinateSpace (d - 1) → ℝ} (hg : ContDiff ℝ d g)
    {S a₀ u : CoordinateSpace d → ℝ} {ℓ ℓ' δ : ℝ} (hℓ' : ℓ < ℓ') (hδ : 0 < δ)
    (hΩ' : omegaTube d ℓ' ⊆ charDomain hd U a)
    (hreg' : HasRegData (charFlow hd U a '' omegaTube d ℓ') a g a₀ S)
    (hS : ContDiffOn ℝ d S (charFlow hd U a '' omegaTube d ℓ'))
    (ha₀ : ContDiffOn ℝ d a₀ (charFlow hd U a '' omegaTube d ℓ'))
    (hstrip : halfSpaceStrip d δ ⊆ charFlow hd U a '' omegaTube d ℓ)
    (hinv : ∃ M_inv > 0, ∀ y ∈ charFlow hd U a '' omegaTube d ℓ,
      ‖fderiv ℝ (charPartialHomeomorph hU
        (ha.of_le (by exact_mod_cast (le_add_self : (1 : ℕ∞) ≤ (d : ℕ∞) + 1)))
        hinc (isOpen_omegaTube ℓ)
        (fun p hp ↦ hΩ' (mem_omegaTube_iff.mpr
          (lt_of_le_of_lt (neg_le_neg hℓ'.le) (mem_omegaTube_iff.mp hp))))).symm y‖ ≤ M_inv)
    {ζ : ℝ → ℝ} (hζ : IsRadialKernel d ζ)
    (hζ_cd : ContDiff ℝ d (fun z : CoordinateSpace d ↦ ζ ‖z‖))
    {X : Set (CoordinateSpace d)} (hX : IsCompact X) (hX_pos : X ⊆ upperHalfSpace d)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hu_diff : ∀ x ∈ charFlow hd U a '' omegaTube d ℓ', DifferentiableAt ℝ u x)
    (hpde : ∀ x ∈ charFlow hd U a '' omegaTube d ℓ',
      MeasureTheory.fderivDivergence (fun y ↦ u y • a y) x + a₀ x * u x = S x)
    (hbc : ∀ ξ : CoordinateSpace (d - 1), u (toCoord hd 0 ξ) = g ξ) :
    (∃ t_X T_X : ℝ, -ℓ < t_X ∧ t_X < 0 ∧ 0 < T_X ∧
      ∃ Ξ_X : Set (CoordinateSpace (d - 1)), IsCompact Ξ_X ∧
        (⋃ x ∈ X, closedBall x δ) ⊆ charFlow hd U a '' (Ioo t_X T_X ×ˢ Ξ_X)) ∧
    (∃ C₀ > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∃ C₃ > 0,
      ∀ {h ε Δs : ℝ}, 0 < h → h ≤ δ → 0 < ε → ε ≤ B * h →
        0 < Δs → Δs ≤ A * ε → C₀ * Δs ≤ h →
        ∀ x ∈ X, |u x - fullyDiscrApprox hd a g S a₀ ζ ℓ h ε Δs x| ≤
          C₁ * h ^ 2 + C₂ * (ε / h) ^ d + C₃ * (Δs / h)) := by
  have ha1 : ContDiffOn ℝ 1 a U :=
    ha.of_le (by exact_mod_cast (le_add_self : (1 : ℕ∞) ≤ (d : ℕ∞) + 1))
  have hΩ : omegaTube d ℓ ⊆ charDomain hd U a := (omegaTube_subset_of_le hℓ'.le).trans hΩ'
  have hℓ : 0 < ℓ := pos_of_halfSpaceStrip_subset hU ha1 hinc hδ hΩ hstrip
  refine ⟨exists_tube_box_cover_of_isCompact hU ha1 hinc hℓ hδ hΩ hstrip hX hX_pos, ?_⟩
  rcases eq_empty_or_nonempty X with rfl | hX_ne
  · exact ⟨1, one_pos, 1, one_pos, 1, one_pos, 1, one_pos, fun _ _ _ _ _ _ _ _ hx ↦ False.elim hx⟩
  exact th_cv_scheme_bound_core hU ha hinc hg hℓ' hδ hΩ' hreg' hS ha₀ hstrip hinv hζ hζ_cd hX
    hX_ne hX_pos hA hB hu_diff hpde hbc

/-- **Theorem `th_cv_scheme_intro`** (Introduction, `sample.tex:176-187`): for smooth data
`a ∈ C^{d+1}(U)`, `g ∈ C^d(ℝ^{d-1})`, `S, a₀ ∈ C^d(U)` satisfying the extended tube, regularity,
inverse-flow, and strip conditions, the canonical characteristic solution `u = charSolRep ∘ Φ⁻¹`
satisfies the uniform `O(h² + (ε/h)^d + Δs/h)` convergence estimate on every compact subset
`X ⊂ ℝ^d_+`. -/
theorem th_cv_scheme_intro {d : ℕ} {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ ((d : ℕ∞) + 1 : ℕ∞) a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β)
    {g : CoordinateSpace (d - 1) → ℝ} (hg : ContDiff ℝ d g)
    {S a₀ : CoordinateSpace d → ℝ} (hS : ContDiffOn ℝ d S U) (ha₀ : ContDiffOn ℝ d a₀ U)
    {ℓ ℓ' δ : ℝ} (hℓ' : ℓ < ℓ') (hδ : 0 < δ)
    (hΩ' : omegaTube d ℓ' ⊆ charDomain hd U a)
    (hreg' : HasRegData (charFlow hd U a '' omegaTube d ℓ') a g a₀ S)
    (hstrip : halfSpaceStrip d δ ⊆ charFlow hd U a '' omegaTube d ℓ)
    (hinv : ∃ M_inv > 0, ∀ y ∈ charFlow hd U a '' omegaTube d ℓ',
      ‖fderiv ℝ (charPartialHomeomorph hU
        (ha.of_le (by exact_mod_cast (le_add_self : (1 : ℕ∞) ≤ (d : ℕ∞) + 1)))
        hinc (isOpen_omegaTube ℓ') hΩ').symm y‖ ≤ M_inv)
    {ζ : ℝ → ℝ} (hζ : IsRadialKernel d ζ)
    (hζ_cd : ContDiff ℝ d (fun z : CoordinateSpace d ↦ ζ ‖z‖))
    {X : Set (CoordinateSpace d)} (hX : IsCompact X) (hX_pos : X ⊆ upperHalfSpace d)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    have ha1 : ContDiffOn ℝ 1 a U :=
      ha.of_le (by exact_mod_cast (le_add_self : (1 : ℕ∞) ≤ (d : ℕ∞) + 1))
    let Φ_eph' := charPartialHomeomorph hU ha1 hinc (isOpen_omegaTube ℓ') hΩ'
    let u : CoordinateSpace d → ℝ :=
      fun x ↦ charSolRep hd U a g S a₀ (Φ_eph'.symm x).1 (Φ_eph'.symm x).2
    ∃ C₀ > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∃ C₃ > 0,
      ∀ {h ε Δs : ℝ}, 0 < h → h ≤ δ → 0 < ε → ε ≤ B * h →
        0 < Δs → Δs ≤ A * ε → C₀ * Δs ≤ h →
        ∀ x ∈ X, |u x - fullyDiscrApprox hd a g S a₀ ζ ℓ h ε Δs x| ≤
          C₁ * h ^ 2 + C₂ * (ε / h) ^ d + C₃ * (Δs / h) := by
  intro ha1 Φ_eph' u
  have hΩ : omegaTube d ℓ ⊆ charDomain hd U a := (omegaTube_subset_of_le hℓ'.le).trans hΩ'
  have hℓ : 0 < ℓ := pos_of_halfSpaceStrip_subset hU ha1 hinc hδ hΩ hstrip
  have hℓ'_pos : 0 < ℓ' := hℓ.trans hℓ'
  have hV_open : IsOpen (charFlow hd U a '' omegaTube d ℓ) :=
    isOpen_image_charFlow_of_isOpen hU ha1 hinc (isOpen_omegaTube ℓ) hΩ
  have hV'_open : IsOpen (charFlow hd U a '' omegaTube d ℓ') :=
    isOpen_image_charFlow_of_isOpen hU ha1 hinc (isOpen_omegaTube ℓ') hΩ'
  obtain ⟨⟨hV'U, _⟩, hu_cd, hpde, hbc, _⟩ :=
    prop_caract_domain hU (by omega : 1 ≤ d) ha hinc hg hS ha₀ hℓ'_pos hΩ'
  have hu_diff : ∀ x ∈ charFlow hd U a '' omegaTube d ℓ', DifferentiableAt ℝ u x := fun x hx ↦
    (hu_cd.differentiableOn (by exact_mod_cast (by omega : d ≠ 0))).differentiableAt
      (hV'_open.mem_nhds hx)
  have hinv_V : ∃ M_inv > 0, ∀ y ∈ charFlow hd U a '' omegaTube d ℓ,
      ‖fderiv ℝ (charPartialHomeomorph hU ha1 hinc (isOpen_omegaTube ℓ) hΩ).symm y‖ ≤ M_inv := by
    obtain ⟨M_inv, hMinv_pos, hMinv⟩ := hinv
    refine ⟨M_inv, hMinv_pos, fun y hy ↦ ?_⟩
    have heq := charPartialHomeomorph_symm_eqOn hU ha1 hinc hℓ'.le hΩ' hΩ
    have hev : (charPartialHomeomorph hU ha1 hinc (isOpen_omegaTube ℓ) hΩ).symm =ᶠ[𝓝 y]
        Φ_eph'.symm :=
      Filter.eventuallyEq_of_mem (hV_open.mem_nhds hy) fun z hz ↦ heq hz
    rw [hev.fderiv_eq]
    exact hMinv y (image_mono (omegaTube_subset_of_le hℓ'.le) hy)
  exact (th_cv_scheme hU ha hinc hg hℓ' hδ hΩ' hreg' (hS.mono hV'U) (ha₀.mono hV'U) hstrip hinv_V
    hζ hζ_cd hX hX_pos hA hB hu_diff hpde hbc).2

end MainConvergence

/-! ### 4. Joint Non-Vacuity Witness for `th_cv_scheme` -/

section NonvacuousWitness

/-- **Joint non-vacuity witness for `th_cv_scheme`**: in `d = 2` on `U = Set.univ` with constant
velocity `a ≡ (1, 0)`, boundary datum `g ≡ 1`, `a₀ ≡ 0`, `S ≡ 0`, cubic spline kernel
`ζ = cubicSplineBase`, `ℓ = 1 < ℓ' = 2`, `δ = 1 / 2`, `X = {(1, 0)}`, `A = B = 1`, and constant
solution `u ≡ 1`, every hypothesis of `th_cv_scheme` is satisfied simultaneously together with both
conclusions. -/
theorem exists_th_cv_scheme_nonvacuous_witness :
    let hd : 2 ≤ 2 := by norm_num
    let U : Set (CoordinateSpace 2) := Set.univ
    let a : CoordinateSpace 2 → CoordinateSpace 2 := fun _ ↦ toCoord hd 1 (0 : CoordinateSpace 1)
    let g : CoordinateSpace (2 - 1) → ℝ := fun _ ↦ 1
    let S : CoordinateSpace 2 → ℝ := fun _ ↦ 0
    let a₀ : CoordinateSpace 2 → ℝ := fun _ ↦ 0
    let u : CoordinateSpace 2 → ℝ := fun _ ↦ 1
    let ℓ : ℝ := 1
    let ℓ' : ℝ := 2
    let δ : ℝ := 1 / 2
    let ζ : ℝ → ℝ := cubicSplineBase
    let X : Set (CoordinateSpace 2) := {toCoord hd 1 (0 : CoordinateSpace 1)}
    let A : ℝ := 1
    let B : ℝ := 1
    ∃ (hU : IsOpen U) (ha : ContDiffOn ℝ ((2 : ℕ∞) + 1 : ℕ∞) a U)
      (hinc : HasIncomingBound hd a 1 1) (hg : ContDiff ℝ 2 g) (hℓ' : ℓ < ℓ') (hδ : 0 < δ)
      (hΩ' : omegaTube 2 ℓ' ⊆ charDomain hd U a),
      HasRegData (charFlow hd U a '' omegaTube 2 ℓ') a g a₀ S ∧
      ContDiffOn ℝ 2 S (charFlow hd U a '' omegaTube 2 ℓ') ∧
      ContDiffOn ℝ 2 a₀ (charFlow hd U a '' omegaTube 2 ℓ') ∧
      halfSpaceStrip 2 δ ⊆ charFlow hd U a '' omegaTube 2 ℓ ∧
      (∃ M_inv > 0, ∀ y ∈ charFlow hd U a '' omegaTube 2 ℓ,
        ‖fderiv ℝ (charPartialHomeomorph hU
          (ha.of_le (by exact_mod_cast (le_add_self : (1 : ℕ∞) ≤ (2 : ℕ∞) + 1)))
          hinc (isOpen_omegaTube ℓ) (fun p hp ↦ hΩ' (mem_omegaTube_iff.mpr
            (lt_of_le_of_lt (neg_le_neg hℓ'.le) (mem_omegaTube_iff.mp hp))))).symm y‖ ≤
          M_inv) ∧
      IsRadialKernel 2 ζ ∧
      ContDiff ℝ 2 (fun z : CoordinateSpace 2 ↦ ζ ‖z‖) ∧
      IsCompact X ∧
      X ⊆ upperHalfSpace 2 ∧
      0 < A ∧ 0 < B ∧
      (∀ x ∈ charFlow hd U a '' omegaTube 2 ℓ', DifferentiableAt ℝ u x) ∧
      (∀ x ∈ charFlow hd U a '' omegaTube 2 ℓ',
        MeasureTheory.fderivDivergence (fun y ↦ u y • a y) x + a₀ x * u x = S x) ∧
      (∀ ξ : CoordinateSpace 1, u (toCoord hd 0 ξ) = g ξ) ∧
      (∃ C₀ > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∃ C₃ > 0,
        ∀ {h ε Δs : ℝ}, 0 < h → h ≤ δ → 0 < ε → ε ≤ B * h →
          0 < Δs → Δs ≤ A * ε → C₀ * Δs ≤ h →
          ∀ x ∈ X, |u x - fullyDiscrApprox hd a g S a₀ ζ ℓ h ε Δs x| ≤
            C₁ * h ^ 2 + C₂ * (ε / h) ^ 2 + C₃ * (Δs / h)) := by
  intro hd U a g S a₀ u ℓ ℓ' δ ζ X A B
  let e₁ : CoordinateSpace 2 := toCoord hd 1 (0 : CoordinateSpace 1)
  have he₁_norm : ‖e₁‖ = 1 := by
    have h := norm_sub_toCoord_zero_tailCoord hd e₁
    rw [tailCoord_toCoord hd, firstCoord_toCoord hd] at h
    have h0 : toCoord hd 0 (0 : CoordinateSpace 1) = 0 := map_zero (coordEquiv hd)
    simpa [e₁, h0, abs_one] using h
  have hinc : HasIncomingBound hd a 1 1 := by
    refine ⟨one_pos, fun ξ ↦ ⟨?_, ?_⟩⟩
    · dsimp only [a]; rw [firstCoord_toCoord hd]
    · dsimp only [a]; rw [he₁_norm]
  have ha : ContDiffOn ℝ ((2 : ℕ∞) + 1 : ℕ∞) a U := contDiffOn_const
  have ha1 : ContDiffOn ℝ 1 a U :=
    ha.of_le (by exact_mod_cast (le_add_self : (1 : ℕ∞) ≤ (2 : ℕ∞) + 1))
  have hflow_eq : ∀ (s : ℝ) (ξ : CoordinateSpace 1),
      (s, ξ) ∈ charDomain hd U a ∧ charFlow hd U a (s, ξ) = toCoord hd s ξ := by
    intro s ξ
    let t₁ : ℝ := min (-1 : ℝ) (s - 1)
    let t₂ : ℝ := max (1 : ℝ) (s + 1)
    have h0 : (0 : ℝ) ∈ Ioo t₁ t₂ :=
      ⟨lt_of_le_of_lt (min_le_left _ _) (by norm_num), lt_max_of_lt_left one_pos⟩
    have hs : s ∈ Ioo t₁ t₂ :=
      ⟨lt_of_le_of_lt (min_le_right _ _) (by linarith), lt_max_of_lt_right (by linarith)⟩
    let γ : ℝ → CoordinateSpace 2 := fun τ ↦ toCoord hd τ ξ
    have hγ0 : γ 0 = toCoord hd 0 ξ := rfl
    have hγ : ∀ τ ∈ Ioo t₁ t₂, γ τ ∈ U ∧ HasDerivAt γ (a (γ τ)) τ := fun τ _ ↦ by
      refine ⟨trivial, ?_⟩
      have heq : γ = fun r : ℝ ↦ r • e₁ + toCoord hd 0 ξ := by
        ext r
        dsimp only [γ, e₁]
        rw [toCoord_def, toCoord_def, toCoord_def, ← (coordEquiv hd).map_smul,
          ← (coordEquiv hd).map_add, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one,
          smul_zero, add_zero, zero_add]
      rw [heq]
      have hd_lin := ((hasDerivAt_id τ).smul_const e₁).add_const (toCoord hd 0 ξ)
      simpa [a] using hd_lin
    have hres := charFlow_eq_of_hasDerivAt hd isOpen_univ ha1 h0 hγ0 hγ
    exact ⟨hres.1 hs, hres.2 hs⟩
  have hΩ' : omegaTube 2 ℓ' ⊆ charDomain hd U a := fun p _ ↦ (hflow_eq p.1 p.2).1
  have hΩ : omegaTube 2 ℓ ⊆ charDomain hd U a := (omegaTube_subset_of_le (by norm_num)).trans hΩ'
  have hstrip : halfSpaceStrip 2 δ ⊆ charFlow hd U a '' omegaTube 2 ℓ := by
    intro y hy
    rw [mem_halfSpaceStrip_iff] at hy
    refine ⟨(firstCoord y, tailCoord y),
      mem_omegaTube_iff.mpr (by dsimp only [ℓ, δ] at hy ⊢; linarith), ?_⟩
    rw [(hflow_eq _ _).2, toCoord_firstCoord_tailCoord]
  have hV_open : IsOpen (charFlow hd U a '' omegaTube 2 ℓ) :=
    isOpen_image_charFlow_of_isOpen isOpen_univ ha1 hinc (isOpen_omegaTube ℓ) hΩ
  have hV'_open : IsOpen (charFlow hd U a '' omegaTube 2 ℓ') :=
    isOpen_image_charFlow_of_isOpen isOpen_univ ha1 hinc (isOpen_omegaTube ℓ') hΩ'
  have hreg' : HasRegData (charFlow hd U a '' omegaTube 2 ℓ') a g a₀ S := by
    have hfd_a : fderiv ℝ a = 0 := funext fun y ↦ (hasFDerivAt_const e₁ y).fderiv
    have hfd2_a : iteratedFDeriv ℝ 2 a = 0 := by
      ext y m; simp [a, iteratedFDeriv_const_of_ne (by norm_num : 2 ≠ 0)]
    have hfd_a0 : fderiv ℝ a₀ = 0 := funext fun y ↦ (hasFDerivAt_const (0 : ℝ) y).fderiv
    have hfd_S : fderiv ℝ S = 0 := funext fun y ↦ (hasFDerivAt_const (0 : ℝ) y).fderiv
    exact HasRegData.of_contDiffOn hV'_open contDiffOn_const (memLp_top_const _)
      (by rw [hfd_a]; exact memLp_top_const 0)
      (by rw [hfd2_a]; exact memLp_top_const 0)
      continuous_const (memLp_top_const _)
      contDiffOn_const (memLp_top_const _) (by rw [hfd_a0]; exact memLp_top_const 0)
      contDiffOn_const (memLp_top_const _) (by rw [hfd_S]; exact memLp_top_const 0)
  have hinv : ∃ M_inv > 0, ∀ y ∈ charFlow hd U a '' omegaTube 2 ℓ,
      ‖fderiv ℝ (charPartialHomeomorph isOpen_univ ha1 hinc (isOpen_omegaTube ℓ) hΩ).symm y‖ ≤
        M_inv := by
    let Φ_eph := charPartialHomeomorph isOpen_univ ha1 hinc (isOpen_omegaTube ℓ) hΩ
    let L_inv : CoordinateSpace 2 →L[ℝ] ℝ × CoordinateSpace 1 := (coordEquiv hd).symm
    refine ⟨max ‖L_inv‖ 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun y hy ↦ ?_⟩
    have hev : Φ_eph.symm =ᶠ[𝓝 y] L_inv := by
      filter_upwards [hV_open.mem_nhds hy] with z hz
      obtain ⟨p, hp, hzp⟩ := hz
      have hzp' : z = toCoord hd p.1 p.2 := by rw [← hzp, (hflow_eq p.1 p.2).2]
      have hz_p : Φ_eph.symm z = p := by
        rw [← hzp, ← charPartialHomeomorph_apply isOpen_univ ha1 hinc (isOpen_omegaTube ℓ) hΩ]
        exact Φ_eph.left_inv hp
      rw [hz_p, hzp']
      exact ((coordEquiv hd).left_inv p).symm
    rw [hev.fderiv_eq, L_inv.fderiv]
    exact le_max_left _ _
  have hX_pos : X ⊆ upperHalfSpace 2 := by
    rintro _ rfl
    rw [mem_upperHalfSpace_iff, firstCoord_toCoord hd]
    exact one_pos
  have hu_diff : ∀ x ∈ charFlow hd U a '' omegaTube 2 ℓ', DifferentiableAt ℝ u x :=
    fun _ _ ↦ differentiableAt_const 1
  have hpde : ∀ x ∈ charFlow hd U a '' omegaTube 2 ℓ',
      MeasureTheory.fderivDivergence (fun y ↦ u y • a y) x + a₀ x * u x = S x := by
    intro x _
    have hconst : (fun y : CoordinateSpace 2 ↦ u y • a y) = fun _ ↦ e₁ := by
      ext y i; simp [u, a, e₁]
    rw [hconst, MeasureTheory.fderivDivergence_apply]
    simp [a₀, S]
  have hbc : ∀ ξ : CoordinateSpace 1, u (toCoord hd 0 ξ) = g ξ := fun _ ↦ rfl
  have hcv := (th_cv_scheme isOpen_univ ha hinc (contDiff_const : ContDiff ℝ 2 g)
    (by norm_num : ℓ < ℓ') (by norm_num : 0 < δ) hΩ' hreg'
    (contDiffOn_const : ContDiffOn ℝ 2 S (charFlow hd U a '' omegaTube 2 ℓ'))
    (contDiffOn_const : ContDiffOn ℝ 2 a₀ (charFlow hd U a '' omegaTube 2 ℓ'))
    hstrip hinv isRadialKernel_cubicSplineBase contDiff_cubicSplineBase_norm isCompact_singleton
    hX_pos one_pos one_pos hu_diff hpde hbc).2
  exact ⟨isOpen_univ, ha, hinc, contDiff_const, by norm_num, by norm_num, hΩ', hreg',
    contDiffOn_const, contDiffOn_const, hstrip, hinv, isRadialKernel_cubicSplineBase,
    contDiff_cubicSplineBase_norm, isCompact_singleton, hX_pos, one_pos, one_pos, hu_diff, hpde,
    hbc, hcv⟩

end NonvacuousWitness

end Papers.arxiv_2511_08774

end
