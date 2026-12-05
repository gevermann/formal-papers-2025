module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton A. Gerasimov, Dmitry R. Lebedev,
   and Sergey V. Oblezin, "Global $GL_2$ Hecke-Baxter operator", arXiv:2507.09979 (v2),
   https://arxiv.org/abs/2507.09979. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_09979.GL2ZDistSpectral

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Cusp Polynomial Growth, Joint Continuity, and Eisenstein Asymptotics on $\mathcal{H}_+$

This module establishes the upper-half-plane continuity and cusp estimates needed for the spectral
uniqueness proof of Lemma 3.1 Part 2 (`HBGL2Qv2.tex:1095-1107, 1119-1142`, `\label{SphVect2}`)
from Anton A. Gerasimov, Dmitry R. Lebedev, and Sergey V. Oblezin, *Global $\mathrm{GL}_2$
Hecke-Baxter operator* (`arXiv:2507.09979v2`):

- `HeckeBaxter.smoothPS_continuousOn_param_prod`: joint continuity of `(x, y) ↦ ν (G x y)` on
  `ℝ × Ioi 0` for any finite-order functional `ν` on `IsSmoothPrincipalSeries γ₁ γ₂`.
- `HeckeBaxter.uhpQuad_bounds`, `HeckeBaxter.uhpQuad_cpow_iteratedDeriv_bound`, and
  `HeckeBaxter.smoothPS_uhpGL_poly_bound`: uniform $O_2(\mathbb{R})$ $C^k$-norm polynomial cusp
  growth bounds on `uhpSpherical γ₁ γ₂ x y` for `|x| ≤ 1`, `1 ≤ y`.
- `HeckeBaxter.gl2Eisenstein_uhpGL_asymptotic`: uniform cusp asymptotic
  `‖gl2Eisenstein γ₁ γ₂ (uhpGL x y) - y ^ s_E‖ ≤ C * y ^ ((1 - σ) / 2)` for `1 < σ` and
  `1 ≤ y`.

All declarations are verified under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_09979
namespace HeckeBaxter

open Matrix Filter Real Complex
open scoped Topology

/-! ### 1. Joint continuity on `ℝ × Ioi 0` for finite-order distributions -/

private lemma isOpen_uhpDom₃ :
    IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) :=
  isOpen_univ.prod (isOpen_Ioi.prod isOpen_univ)

private def partialTh (g : ℝ × ℝ × ℝ → ℂ) (p : ℝ × ℝ × ℝ) : ℂ := fderiv ℝ g p (0, 0, 1)

private lemma contDiffOn_partialTh {f : ℝ × ℝ × ℝ → ℂ}
    (hf : ContDiffOn ℝ ⊤ f ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ))) :
    ContDiffOn ℝ ⊤ (partialTh f) ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) :=
  (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (0 : ℝ), (1 : ℝ))).contDiff.comp_contDiffOn
    (hf.fderiv_of_isOpen isOpen_uhpDom₃ le_top)

private lemma hasDerivAt_partialTh {g : ℝ × ℝ × ℝ → ℂ}
    (hg : ContDiffOn ℝ ⊤ g ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)))
    {x y θ : ℝ} (hy : 0 < y) :
    HasDerivAt (fun ψ : ℝ ↦ g (x, y, ψ)) (partialTh g (x, y, θ)) θ := by
  have hmem : (x, y, θ) ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ) :=
    ⟨trivial, hy, trivial⟩
  have hg_diff : DifferentiableAt ℝ g (x, y, θ) :=
    (hg.contDiffAt (isOpen_uhpDom₃.mem_nhds hmem)).differentiableAt (by simp)
  have hline : HasDerivAt (fun ψ : ℝ ↦ (x, y, ψ)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) θ := by
    simpa using ((hasDerivAt_const θ x).hasFDerivAt.prodMk
      ((hasDerivAt_const θ y).hasFDerivAt.prodMk (hasDerivAt_id θ).hasFDerivAt)).hasDerivAt
  exact hg_diff.hasFDerivAt.comp_hasDerivAt θ hline

private lemma contDiffOn_partialTh_iterate {f : ℝ × ℝ × ℝ → ℂ}
    (hf : ContDiffOn ℝ ⊤ f ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ))) :
    ∀ j : ℕ, ContDiffOn ℝ ⊤ ((partialTh^[j]) f)
      ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ))
  | 0 => hf
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    exact contDiffOn_partialTh (contDiffOn_partialTh_iterate hf j)

private lemma iteratedDeriv_eq_partialTh_iterate {f : ℝ × ℝ × ℝ → ℂ}
    (hf : ContDiffOn ℝ ⊤ f ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ))) :
    ∀ j : ℕ, ∀ {x y θ : ℝ}, 0 < y →
      iteratedDeriv j (fun ψ : ℝ ↦ f (x, y, ψ)) θ = (partialTh^[j]) f (x, y, θ)
  | 0, _, _, _, _ => by simp
  | j + 1, x, y, θ, hy => by
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have hcongr : (iteratedDeriv j fun ψ' : ℝ ↦ f (x, y, ψ')) =
        fun ψ ↦ (partialTh^[j]) f (x, y, ψ) :=
      funext fun ψ ↦ iteratedDeriv_eq_partialTh_iterate hf j hy
    rw [hcongr]
    exact (hasDerivAt_partialTh (contDiffOn_partialTh_iterate hf j) hy).deriv

/-- Joint continuity of `(x, y) ↦ ν (G x y)` on `ℝ × Set.Ioi 0` for any finite-order linear
functional `ν` on `IsSmoothPrincipalSeries γ₁ γ₂`. -/
theorem smoothPS_continuousOn_param_prod {γ₁ γ₂ : ℂ} {k : ℕ} {C : ℝ}
    {ν : (GL (Fin 2) ℝ → ℂ) → ℂ}
    (hν_add : ∀ {F₁ F₂ : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F₁ → IsSmoothPrincipalSeries γ₁ γ₂ F₂ →
      ν (F₁ + F₂) = ν F₁ + ν F₂)
    (hν_smul : ∀ (a : ℂ) {F : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F → ν (a • F) = a * ν F)
    (hν_bd : IsSmoothPSBounded γ₁ γ₂ k C ν)
    {G : ℝ → ℝ → GL (Fin 2) ℝ → ℂ}
    (hG_ps : ∀ x : ℝ, ∀ y > 0, IsSmoothPrincipalSeries γ₁ γ₂ (G x y))
    (hG_smooth : ContDiffOn ℝ ⊤
      (fun p : ℝ × ℝ × ℝ ↦ G p.1 p.2.1 (rotO2 false p.2.2))
      ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ))) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ν (G p.1 p.2)) ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
  have hν_sub : ∀ {F₁ F₂}, IsSmoothPrincipalSeries γ₁ γ₂ F₁ → IsSmoothPrincipalSeries γ₁ γ₂ F₂ →
      ν (F₁ - F₂) = ν F₁ - ν F₂ := fun h1 h2 ↦ by
    have h := hν_add h1 (isSmoothPrincipalSeries_smul (-1) h2)
    rw [hν_smul (-1) h2] at h
    simpa only [sub_eq_add_neg, neg_smul, one_smul, neg_one_mul] using h
  have hC_nn : 0 ≤ C := by
    have h0 : ‖ν (0 : GL (Fin 2) ℝ → ℂ)‖ ≤ C * 1 :=
      hν_bd (isSmoothPrincipalSeries_zero γ₁ γ₂) 1 fun _ _ _ ↦ by simp
    have hν0 : ν (0 : GL (Fin 2) ℝ → ℂ) = 0 := by
      simpa using hν_smul 0 (isSmoothPrincipalSeries_zero γ₁ γ₂)
    rw [hν0, norm_zero, mul_one] at h0
    exact h0
  let f : ℝ × ℝ × ℝ → ℂ := fun p ↦ G p.1 p.2.1 (rotO2 false p.2.2)
  have hopen2 : IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) := isOpen_univ.prod isOpen_Ioi
  rw [hopen2.continuousOn_iff]
  intro p₀ hp₀
  rcases p₀ with ⟨x₀, y₀⟩
  have hy₀ : 0 < y₀ := hp₀.2
  rw [Metric.continuousAt_iff]
  intro ε hε
  set η : ℝ := ε / (2 * (C + 1))
  have hη : 0 < η := by positivity
  let r₀ : ℝ := min 1 (y₀ / 2)
  have hr₀ : 0 < r₀ := lt_min zero_lt_one (half_pos hy₀)
  let K : Set (ℝ × ℝ × ℝ) :=
    Set.Icc (x₀ - 1) (x₀ + 1) ×ˢ Set.Icc (y₀ / 2) (y₀ + 1) ×ˢ Set.Icc (0 : ℝ) Real.pi
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hK_sub : K ⊆ (Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ) := by
    rintro ⟨x, y, θ⟩ ⟨_, hy, _⟩
    exact ⟨trivial, lt_of_lt_of_le (half_pos hy₀) hy.1, trivial⟩
  have h_unif : ∀ j : ℕ, ∃ δ > 0, ∀ x y θ : ℝ,
      dist (x, y) (x₀, y₀) < min δ r₀ → θ ∈ Set.Icc (0 : ℝ) Real.pi →
      ‖(partialTh^[j]) f (x, y, θ) - (partialTh^[j]) f (x₀, y₀, θ)‖ ≤ η := fun j ↦ by
    have hcont : ContinuousOn ((partialTh^[j]) f) K :=
      (contDiffOn_partialTh_iterate hG_smooth j).continuousOn.mono hK_sub
    obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.mp
      (hK.uniformContinuousOn_of_continuous hcont) η hη
    refine ⟨δ, hδ, fun x y θ hxy hθ ↦ ?_⟩
    have hdx : |x - x₀| < min δ r₀ :=
      lt_of_le_of_lt (le_max_left _ _) (by simpa [Prod.dist_eq, Real.dist_eq] using hxy)
    have hdy : |y - y₀| < min δ r₀ :=
      lt_of_le_of_lt (le_max_right _ _) (by simpa [Prod.dist_eq, Real.dist_eq] using hxy)
    have hx_mem : x ∈ Set.Icc (x₀ - 1) (x₀ + 1) := by
      have h1 := abs_lt.mp (lt_of_lt_of_le hdx (le_trans (min_le_right _ _) (min_le_left _ _)))
      exact ⟨by linarith, by linarith⟩
    have hy_mem : y ∈ Set.Icc (y₀ / 2) (y₀ + 1) := by
      have h1 := abs_lt.mp (lt_of_lt_of_le hdy (le_trans (min_le_right _ _) (min_le_right _ _)))
      have h2 := abs_lt.mp (lt_of_lt_of_le hdy (le_trans (min_le_right _ _) (min_le_left _ _)))
      exact ⟨by linarith, by linarith⟩
    have hx0_mem : x₀ ∈ Set.Icc (x₀ - 1) (x₀ + 1) := ⟨by linarith, by linarith⟩
    have hy0_mem : y₀ ∈ Set.Icc (y₀ / 2) (y₀ + 1) := ⟨by linarith, by linarith⟩
    have hdist3 : dist (x, y, θ) (x₀, y₀, θ) < δ := by
      have hsub : dist (x, y, θ) (x₀, y₀, θ) = dist (x, y) (x₀, y₀) := by
        simp [Prod.dist_eq, Real.dist_eq]
      rw [hsub]
      exact lt_of_lt_of_le hxy (min_le_left _ _)
    have hd := hunif (x, y, θ) ⟨hx_mem, hy_mem, hθ⟩ (x₀, y₀, θ) ⟨hx0_mem, hy0_mem, hθ⟩ hdist3
    rw [← dist_eq_norm]
    exact hd.le
  choose δ_fn hδ_pos hδ_bound using h_unif
  let S : Finset ℕ := Finset.range (k + 1)
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩
  set δ := min (S.inf' hS_ne δ_fn) r₀
  have hδ : 0 < δ := lt_min ((Finset.lt_inf'_iff hS_ne).mpr fun j _ ↦ hδ_pos j) hr₀
  refine ⟨δ, hδ, fun {p} hp ↦ ?_⟩
  rcases p with ⟨x, y⟩
  have hdy : |y - y₀| < y₀ / 2 := by
    have h1 := lt_of_le_of_lt (le_max_right (dist x x₀) (dist y y₀)) hp
    have h2 : δ ≤ y₀ / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    simpa [Real.dist_eq] using lt_of_lt_of_le h1 h2
  have hy : 0 < y := by linarith [(abs_lt.mp hdy).1]
  let H : GL (Fin 2) ℝ → ℂ := G x y - G x₀ y₀
  have hH_ps : IsSmoothPrincipalSeries γ₁ γ₂ H :=
    isSmoothPrincipalSeries_sub (hG_ps x y hy) (hG_ps x₀ y₀ hy₀)
  have hderiv_le : ∀ j ≤ k, ∀ θ : ℝ,
      ‖iteratedDeriv j (fun ψ ↦ H (rotO2 false ψ)) θ‖ ≤ η := fun j hj θ ↦ by
    have hper : Function.Periodic (fun ψ ↦ H (rotO2 false ψ)) Real.pi :=
      isInPrincipalSeries_rotO2_periodic hH_ps.1
    have hper_j : Function.Periodic (iteratedDeriv j (fun ψ ↦ H (rotO2 false ψ))) Real.pi :=
      hper.iteratedDeriv j
    set m : ℤ := ⌊θ / Real.pi⌋
    set θ' : ℝ := θ - m * Real.pi
    have hθ'_mem : θ' ∈ Set.Icc (0 : ℝ) Real.pi := by
      have h1 : (m : ℝ) ≤ θ / Real.pi := Int.floor_le (θ / Real.pi)
      have h2 : θ / Real.pi < m + 1 := Int.lt_floor_add_one (θ / Real.pi)
      rw [le_div_iff₀ Real.pi_pos] at h1
      rw [div_lt_iff₀ Real.pi_pos] at h2
      exact ⟨by linarith, by linarith⟩
    have hθ_eq : iteratedDeriv j (fun ψ ↦ H (rotO2 false ψ)) θ =
        iteratedDeriv j (fun ψ ↦ H (rotO2 false ψ)) θ' := by
      have hid : θ = θ' + m • Real.pi := by simp [θ', zsmul_eq_mul]
      rw [hid, hper_j.zsmul m θ']
    rw [hθ_eq]
    have h1 : ContDiffAt ℝ (j : WithTop ℕ∞) (fun ψ ↦ G x y (rotO2 false ψ)) θ' :=
      (hG_ps x y hy).2.contDiffAt.of_le le_top
    have h2 : ContDiffAt ℝ (j : WithTop ℕ∞) (fun ψ ↦ G x₀ y₀ (rotO2 false ψ)) θ' :=
      (hG_ps x₀ y₀ hy₀).2.contDiffAt.of_le le_top
    have hH_sub : (fun ψ ↦ H (rotO2 false ψ)) =
        (fun ψ ↦ G x y (rotO2 false ψ)) - (fun ψ ↦ G x₀ y₀ (rotO2 false ψ)) := rfl
    rw [hH_sub, iteratedDeriv_sub h1 h2,
      show (fun ψ ↦ G x y (rotO2 false ψ)) = fun ψ ↦ f (x, y, ψ) from rfl,
      show (fun ψ ↦ G x₀ y₀ (rotO2 false ψ)) = fun ψ ↦ f (x₀, y₀, ψ) from rfl,
      iteratedDeriv_eq_partialTh_iterate hG_smooth j hy,
      iteratedDeriv_eq_partialTh_iterate hG_smooth j hy₀]
    have hj_mem : j ∈ S := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    have hδ_le : δ ≤ min (δ_fn j) r₀ :=
      min_le_min_right r₀ (Finset.inf'_le δ_fn hj_mem)
    exact hδ_bound j x y θ' (lt_of_lt_of_le hp hδ_le) hθ'_mem
  have hν_le : ‖ν (G x y) - ν (G x₀ y₀)‖ ≤ C * η := by
    rw [← hν_sub (hG_ps x y hy) (hG_ps x₀ y₀ hy₀)]
    exact hν_bd hH_ps η hderiv_le
  rw [dist_eq_norm]
  calc ‖ν (G x y) - ν (G x₀ y₀)‖ ≤ C * η := hν_le
    _ = (C / (2 * (C + 1))) * ε := by dsimp [η]; ring
    _ < ε := by
        have hlt : C / (2 * (C + 1)) < 1 := by rw [div_lt_one (by positivity)]; linarith
        nlinarith

/-! ### 2. Polynomial cusp growth bounds on `uhpQuad` and `uhpSpherical` -/

/-- Uniform two-sided bounds `1 / 3 ≤ uhpQuad x y a b ≤ 3 * y²` for unit vectors `(a, b)` when
`|x| ≤ 1` and `1 ≤ y`. -/
theorem uhpQuad_bounds {x y a b : ℝ} (hx : |x| ≤ 1) (hy : 1 ≤ y) (hab : a ^ 2 + b ^ 2 = 1) :
    1 / 3 ≤ uhpQuad x y a b ∧ uhpQuad x y a b ≤ 3 * y ^ 2 := by
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [(abs_le.mp hx).1, (abs_le.mp hx).2]
  have hy2 : 1 ≤ y ^ 2 := by nlinarith
  have hax2 : a ^ 2 * x ^ 2 ≤ a ^ 2 := mul_le_of_le_one_right (sq_nonneg a) hx2
  have hb2 : b ^ 2 ≤ 2 * (a * x + b) ^ 2 + 2 * a ^ 2 * x ^ 2 := by
    nlinarith [sq_nonneg (2 * a * x + b)]
  have ha2y : a ^ 2 ≤ a ^ 2 * y ^ 2 := le_mul_of_one_le_right (sq_nonneg a) hy2
  have hq_def : ∀ u v c d : ℝ,
      uhpQuad u v c d = c ^ 2 * v ^ 2 + (c * u + d) ^ 2 := fun _ _ _ _ ↦ rfl
  have hlow : 1 / 3 ≤ uhpQuad x y a b := by
    rw [hq_def]
    linarith [sq_nonneg (a * x + b)]
  have ha2_le : a ^ 2 ≤ 1 := by linarith [sq_nonneg b]
  have ha2y_le : a ^ 2 * y ^ 2 ≤ y ^ 2 := mul_le_of_le_one_left (by positivity) ha2_le
  have haxb_le : (a * x + b) ^ 2 ≤ 2 * y ^ 2 := by
    have h1 : (a * x + b) ^ 2 ≤ 2 * a ^ 2 * x ^ 2 + 2 * b ^ 2 := by
      nlinarith [sq_nonneg (a * x - b)]
    linarith
  exact ⟨hlow, by rw [hq_def]; linarith⟩

private lemma uhpQuad_rot_trig (x y ψ : ℝ) :
    uhpQuad x y (Real.cos ψ) (-Real.sin ψ) =
      ((y ^ 2 + x ^ 2 + 1) / 2) + ((y ^ 2 + x ^ 2 - 1) / 2) * Real.cos (2 * ψ) -
        x * Real.sin (2 * ψ) := by
  have hsc : Real.cos ψ ^ 2 + Real.sin ψ ^ 2 = 1 := Real.cos_sq_add_sin_sq ψ
  have hq_def : uhpQuad x y (Real.cos ψ) (-Real.sin ψ) =
      (Real.cos ψ) ^ 2 * y ^ 2 + ((Real.cos ψ) * x + (-Real.sin ψ)) ^ 2 := rfl
  rw [hq_def, Real.cos_two_mul, Real.sin_two_mul]
  linear_combination hsc

private lemma norm_iteratedDeriv_cos_sin_two_mul :
    ∀ (m : ℕ) (θ : ℝ),
      ‖iteratedDeriv m (fun ψ : ℝ ↦ (Real.cos (2 * ψ) : ℂ)) θ‖ ≤ (2 : ℝ) ^ m ∧
      ‖iteratedDeriv m (fun ψ : ℝ ↦ (Real.sin (2 * ψ) : ℂ)) θ‖ ≤ (2 : ℝ) ^ m
  | 0, θ => by
    simp only [iteratedDeriv_zero, Complex.norm_real, Real.norm_eq_abs, pow_zero]
    exact ⟨Real.abs_cos_le_one _, Real.abs_sin_le_one _⟩
  | m + 1, θ => by
    have ih := norm_iteratedDeriv_cos_sin_two_mul m θ
    have hcd_cos : ContDiff ℝ ⊤ (fun ψ : ℝ ↦ (Real.cos (2 * ψ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
    have hcd_sin : ContDiff ℝ ⊤ (fun ψ : ℝ ↦ (Real.sin (2 * ψ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
    have hd_cos : deriv (fun ψ : ℝ ↦ (Real.cos (2 * ψ) : ℂ)) =
        fun ψ : ℝ ↦ (-2 : ℂ) * (Real.sin (2 * ψ) : ℂ) := by
      ext ψ
      have h1 := ((Real.hasDerivAt_cos (2 * ψ)).comp ψ ((hasDerivAt_id ψ).const_mul 2)).ofReal_comp
      exact h1.deriv.trans (by push_cast; ring)
    have hd_sin : deriv (fun ψ : ℝ ↦ (Real.sin (2 * ψ) : ℂ)) =
        fun ψ : ℝ ↦ (2 : ℂ) * (Real.cos (2 * ψ) : ℂ) := by
      ext ψ
      have h1 := ((Real.hasDerivAt_sin (2 * ψ)).comp ψ ((hasDerivAt_id ψ).const_mul 2)).ofReal_comp
      exact h1.deriv.trans (by push_cast; ring)
    rw [iteratedDeriv_succ', iteratedDeriv_succ', hd_cos, hd_sin,
      iteratedDeriv_const_mul (-2 : ℂ) (hcd_sin.contDiffAt.of_le le_top),
      iteratedDeriv_const_mul (2 : ℂ) (hcd_cos.contDiffAt.of_le le_top), norm_mul, norm_mul]
    have h2n : ‖(-2 : ℂ)‖ = 2 := by norm_num
    have h2p : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2n, h2p, pow_succ']
    exact ⟨mul_le_mul_of_nonneg_left ih.2 zero_le_two,
      mul_le_mul_of_nonneg_left ih.1 zero_le_two⟩

private lemma norm_iteratedDeriv_uhpQuad_rot (m : ℕ) {x y : ℝ} (hx : |x| ≤ 1) (hy : 1 ≤ y)
    (θ : ℝ) :
    ‖iteratedDeriv m (fun ψ : ℝ ↦ (uhpQuad x y (Real.cos ψ) (-Real.sin ψ) : ℂ)) θ‖ ≤
      (2 : ℝ) ^ (m + 2) * y ^ 2 := by
  let fC : ℝ → ℂ := fun _ ↦ (((y ^ 2 + x ^ 2 + 1) / 2 : ℝ) : ℂ)
  let f1 : ℝ → ℂ := fun ψ ↦ (((y ^ 2 + x ^ 2 - 1) / 2 : ℝ) : ℂ) * (Real.cos (2 * ψ) : ℂ)
  let f2 : ℝ → ℂ := fun ψ ↦ (x : ℂ) * (Real.sin (2 * ψ) : ℂ)
  have heq : (fun ψ : ℝ ↦ (uhpQuad x y (Real.cos ψ) (-Real.sin ψ) : ℂ)) = fC + (f1 - f2) := by
    ext ψ; dsimp [fC, f1, f2]; rw [uhpQuad_rot_trig]; push_cast; ring
  rw [heq]
  have hcd_cos : ContDiff ℝ ⊤ (fun ψ : ℝ ↦ (Real.cos (2 * ψ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  have hcd_sin : ContDiff ℝ ⊤ (fun ψ : ℝ ↦ (Real.sin (2 * ψ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have hcd_c : ContDiffAt ℝ (m : WithTop ℕ∞) fC θ := contDiffAt_const
  have hcd_t1 : ContDiffAt ℝ (m : WithTop ℕ∞) f1 θ :=
    (contDiff_const.mul hcd_cos).contDiffAt.of_le le_top
  have hcd_t2 : ContDiffAt ℝ (m : WithTop ℕ∞) f2 θ :=
    (contDiff_const.mul hcd_sin).contDiffAt.of_le le_top
  have hcd_sub : ContDiffAt ℝ (m : WithTop ℕ∞) (f1 - f2) θ := hcd_t1.sub hcd_t2
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [(abs_le.mp hx).1, (abs_le.mp hx).2]
  have hy2 : 1 ≤ y ^ 2 := by nlinarith
  rcases m with _ | m
  · simp only [iteratedDeriv_zero, zero_add]
    have hval : (fC + (f1 - f2)) θ = (uhpQuad x y (Real.cos θ) (-Real.sin θ) : ℂ) := by
      dsimp [fC, f1, f2]; rw [uhpQuad_rot_trig]; push_cast; ring
    rw [hval, Complex.norm_real, Real.norm_of_nonneg (uhpQuad_pos (by linarith)
      (by rw [neg_sq, Real.cos_sq_add_sin_sq]; exact zero_lt_one)).le]
    have h3 : uhpQuad x y (Real.cos θ) (-Real.sin θ) ≤ 3 * y ^ 2 :=
      (uhpQuad_bounds hx hy (by rw [neg_sq, Real.cos_sq_add_sin_sq])).2
    linarith [show (2 : ℝ) ^ 2 = 4 by norm_num]
  · have hzero : iteratedDeriv (m + 1) fC θ = 0 := by
      dsimp [fC]; rw [iteratedDeriv_const]; simp
    rw [iteratedDeriv_add hcd_c hcd_sub, iteratedDeriv_sub hcd_t1 hcd_t2, hzero, zero_add,
      iteratedDeriv_const_mul _ (hcd_cos.contDiffAt.of_le le_top),
      iteratedDeriv_const_mul _ (hcd_sin.contDiffAt.of_le le_top)]
    have htrig := norm_iteratedDeriv_cos_sin_two_mul (m + 1) θ
    have hcoeff : |((y ^ 2 + x ^ 2 - 1) / 2)| ≤ y ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith
    calc ‖((((y ^ 2 + x ^ 2 - 1) / 2 : ℝ) : ℂ) *
            iteratedDeriv (m + 1) (fun ψ ↦ (Real.cos (2 * ψ) : ℂ)) θ) -
            ((x : ℂ) * iteratedDeriv (m + 1) (fun ψ ↦ (Real.sin (2 * ψ) : ℂ)) θ)‖
        ≤ ‖(((y ^ 2 + x ^ 2 - 1) / 2 : ℝ) : ℂ)‖ *
              ‖iteratedDeriv (m + 1) (fun ψ ↦ (Real.cos (2 * ψ) : ℂ)) θ‖ +
            ‖(x : ℂ)‖ * ‖iteratedDeriv (m + 1) (fun ψ ↦ (Real.sin (2 * ψ) : ℂ)) θ‖ := by
          refine (norm_sub_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ y ^ 2 * (2 : ℝ) ^ (m + 1) + 1 * (2 : ℝ) ^ (m + 1) := by
          rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
          exact add_le_add (mul_le_mul hcoeff htrig.1 (norm_nonneg _) (by positivity))
            (mul_le_mul hx htrig.2 (norm_nonneg _) zero_le_one)
      _ ≤ y ^ 2 * (2 : ℝ) ^ (m + 1) + y ^ 2 * (2 : ℝ) ^ (m + 1) := by gcongr
      _ ≤ (2 : ℝ) ^ (m + 1 + 2) * y ^ 2 := by
          rw [show (2 : ℝ) ^ (m + 1 + 2) = 4 * (2 : ℝ) ^ (m + 1) by rw [pow_add]; ring]
          nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) (m + 1)]

/-- Uniform polynomial growth bound in `y` for the `j`-th angular `θ`-derivative of
`(uhpQuad x y (cos θ) (-sin θ)) ^ w` for `|x| ≤ 1` and `1 ≤ y`. -/
theorem uhpQuad_cpow_iteratedDeriv_bound :
    ∀ (j : ℕ) (w : ℂ), ∃ K : ℝ, 0 ≤ K ∧ ∀ {x y : ℝ}, |x| ≤ 1 → 1 ≤ y → ∀ θ : ℝ,
      ‖iteratedDeriv j (fun ψ : ℝ ↦
        ((uhpQuad x y (Real.cos ψ) (-Real.sin ψ) : ℝ) : ℂ) ^ w) θ‖ ≤
        K * y ^ (2 * max w.re 0 + 2 * (j : ℝ)) := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro w
    rcases j with _ | j
    · refine ⟨(3 : ℝ) ^ |w.re|, by positivity, fun {x y} hx hy θ ↦ ?_⟩
      have hQ := uhpQuad_bounds hx hy (by rw [neg_sq, Real.cos_sq_add_sin_sq] :
        Real.cos θ ^ 2 + (-Real.sin θ) ^ 2 = 1)
      have hQ_pos : 0 < uhpQuad x y (Real.cos θ) (-Real.sin θ) := by linarith
      rw [iteratedDeriv_zero, Complex.norm_cpow_eq_rpow_re_of_pos hQ_pos]
      have hy_pos : 0 < y := by linarith
      by_cases hw : 0 ≤ w.re
      · have hmax : 2 * max w.re 0 + 2 * ((0 : ℕ) : ℝ) = 2 * w.re := by
          simp [max_eq_left hw]
        rw [hmax, abs_of_nonneg hw]
        calc (uhpQuad x y (Real.cos θ) (-Real.sin θ)) ^ w.re
            ≤ (3 * y ^ 2) ^ w.re := Real.rpow_le_rpow hQ_pos.le hQ.2 hw
          _ = (3 : ℝ) ^ w.re * (y ^ 2) ^ w.re := Real.mul_rpow zero_le_three (sq_nonneg y)
          _ = (3 : ℝ) ^ w.re * y ^ (2 * w.re) := by
              rw [← Real.rpow_natCast y 2, ← Real.rpow_mul hy_pos.le, Nat.cast_ofNat,
                mul_comm 2 w.re]
      · have hw_le : w.re ≤ 0 := (not_le.mp hw).le
        have hmax : 2 * max w.re 0 + 2 * ((0 : ℕ) : ℝ) = 0 := by
          simp [max_eq_right hw_le]
        rw [hmax, Real.rpow_zero, mul_one, abs_of_nonpos hw_le]
        calc (uhpQuad x y (Real.cos θ) (-Real.sin θ)) ^ w.re
            ≤ (1 / 3 : ℝ) ^ w.re := Real.rpow_le_rpow_of_nonpos (by norm_num) hQ.1 hw_le
          _ = (3 : ℝ) ^ (-w.re) := by
              rw [one_div, Real.inv_rpow zero_le_three, Real.rpow_neg zero_le_three]
    · have hih_ex : ∀ i : ℕ, ∃ K₁ : ℝ, 0 ≤ K₁ ∧ (i ≤ j → ∀ {x y : ℝ}, |x| ≤ 1 → 1 ≤ y →
          ∀ θ : ℝ, ‖iteratedDeriv i (fun ψ : ℝ ↦
            ((uhpQuad x y (Real.cos ψ) (-Real.sin ψ) : ℝ) : ℂ) ^ (w - 1)) θ‖ ≤
            K₁ * y ^ (2 * max (w - 1).re 0 + 2 * (i : ℝ))) := fun i ↦ by
        by_cases hi : i ≤ j
        · obtain ⟨K₁, hK₁, hbd⟩ := ih i (Nat.lt_succ_of_le hi) (w - 1)
          exact ⟨K₁, hK₁, fun _ ↦ hbd⟩
        · exact ⟨0, le_rfl, fun hle ↦ absurd hle hi⟩
      choose K₁ hK₁_nn hK₁_bd using hih_ex
      let K : ℝ := ‖w‖ * ∑ i ∈ Finset.range (j + 1),
        ((j.choose i : ℕ) : ℝ) * K₁ i * (2 : ℝ) ^ (j - i + 3)
      have hK0 : 0 ≤ K := mul_nonneg (norm_nonneg _)
        (Finset.sum_nonneg fun i _ ↦ by have hi0 := hK₁_nn i; positivity)
      refine ⟨K, hK0, fun {x y} hx hy θ ↦ ?_⟩
      have hy0 : 0 < y := by linarith
      have hy1 : (1 : ℝ) ≤ y := hy
      let Q : ℝ → ℝ := fun ψ ↦ uhpQuad x y (Real.cos ψ) (-Real.sin ψ)
      have hQ_cd : ContDiff ℝ ⊤ Q := by
        have hc : ContDiff ℝ ⊤ Real.cos := Real.contDiff_cos
        have hs : ContDiff ℝ ⊤ Real.sin := Real.contDiff_sin
        exact ((hc.pow 2).mul contDiff_const).add (((hc.mul contDiff_const).add hs.neg).pow 2)
      have hQ_pos : ∀ ψ : ℝ, 0 < Q ψ := fun ψ ↦
        uhpQuad_pos hy0 (by rw [neg_sq, Real.cos_sq_add_sin_sq]; exact zero_lt_one)
      have hQ_deriv : ∀ ψ : ℝ,
          HasDerivAt (fun t : ℝ ↦ ((Q t : ℝ) : ℂ) ^ w)
            (w * (((Q ψ : ℝ) : ℂ) ^ (w - 1)) * deriv (fun t : ℝ ↦ (Q t : ℂ)) ψ) ψ := fun ψ ↦ by
        have hQd : HasDerivAt Q (deriv Q ψ) ψ :=
          (hQ_cd.contDiffAt.differentiableAt (by simp)).hasDerivAt
        have hQc : deriv (fun t : ℝ ↦ (Q t : ℂ)) ψ = ((deriv Q ψ : ℝ) : ℂ) := by
          have h1 : HasDerivAt (fun t : ℝ ↦ (Q t : ℂ)) ((deriv Q ψ : ℝ) : ℂ) ψ := hQd.ofReal_comp
          exact h1.deriv
        rw [hQc]
        by_cases hw : w = 0
        · simp only [hw, zero_mul]
          have hev : (fun t : ℝ ↦ ((Q t : ℝ) : ℂ) ^ (0 : ℂ)) = fun _ ↦ 1 := by ext t; simp
          rw [hev]; exact hasDerivAt_const ψ 1
        · have hbase := hasDerivAt_ofReal_cpow_const (hQ_pos ψ).ne' (r := w) hw
          refine (hbase.hasFDerivAt.comp_hasDerivAt ψ hQd).congr_deriv ?_
          simp only [ContinuousLinearMap.toSpanSingleton_apply, Complex.real_smul]; ring
      have hderiv_eq : deriv (fun ψ : ℝ ↦ ((Q ψ : ℝ) : ℂ) ^ w) =
          fun ψ : ℝ ↦ w * (((fun ψ : ℝ ↦ ((Q ψ : ℝ) : ℂ) ^ (w - 1)) *
            (deriv fun t : ℝ ↦ (Q t : ℂ))) ψ) := by
        ext ψ; exact (hQ_deriv ψ).deriv.trans (mul_assoc _ _ _)
      have hf_cd : ContDiff ℝ ⊤ (fun ψ : ℝ ↦ ((Q ψ : ℝ) : ℂ) ^ (w - 1)) := by
        rw [← contDiffOn_univ, isOpen_univ.contDiffOn_iff]
        intro ψ _
        exact contDiffAt_ofReal_cpow_const hQ_cd.contDiffAt (hQ_pos ψ) (w - 1)
      have hg_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) (deriv (fun t : ℝ ↦ (Q t : ℂ))) := by
        have hQc_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun t : ℝ ↦ (Q t : ℂ)) :=
          (Complex.ofRealCLM.contDiff.comp hQ_cd).of_le le_top
        exact (contDiff_infty_iff_deriv.mp hQc_cd).2
      have hfg_cd : ContDiffAt ℝ (j : WithTop ℕ∞)
          ((fun ψ : ℝ ↦ ((Q ψ : ℝ) : ℂ) ^ (w - 1)) * (deriv fun t : ℝ ↦ (Q t : ℂ))) θ :=
        ((hf_cd.of_le le_top).mul hg_cd).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
      rw [iteratedDeriv_succ', hderiv_eq, iteratedDeriv_const_mul w hfg_cd,
        iteratedDeriv_mul (hf_cd.contDiffAt.of_le le_top)
          (hg_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
        norm_mul]
      calc ‖w‖ * ‖∑ i ∈ Finset.range (j + 1),
              (j.choose i : ℂ) * iteratedDeriv i (fun ψ : ℝ ↦ ((Q ψ : ℝ) : ℂ) ^ (w - 1)) θ *
                iteratedDeriv (j - i) (deriv fun t : ℝ ↦ (Q t : ℂ)) θ‖
          ≤ ‖w‖ * ∑ i ∈ Finset.range (j + 1),
              ‖(j.choose i : ℂ) * iteratedDeriv i (fun ψ : ℝ ↦ ((Q ψ : ℝ) : ℂ) ^ (w - 1)) θ *
                iteratedDeriv (j - i) (deriv fun t : ℝ ↦ (Q t : ℂ)) θ‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
        _ ≤ ‖w‖ * ∑ i ∈ Finset.range (j + 1),
              ((j.choose i : ℕ) : ℝ) * (K₁ i * y ^ (2 * max (w.re - 1) 0 + 2 * (i : ℝ))) *
                ((2 : ℝ) ^ (j - i + 3) * y ^ 2) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) (norm_nonneg _)
            have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [norm_mul, norm_mul, Complex.norm_natCast, ← iteratedDeriv_succ'
              (f := fun t : ℝ ↦ (Q t : ℂ)) (n := j - i)]
            have h1 := hK₁_bd i hi_le hx hy θ
            have h1' : ‖iteratedDeriv i (fun ψ : ℝ ↦ ((Q ψ : ℝ) : ℂ) ^ (w - 1)) θ‖ ≤
                K₁ i * y ^ (2 * max (w.re - 1) 0 + 2 * (i : ℝ)) := by
              simpa [Q] using h1
            have h2 := norm_iteratedDeriv_uhpQuad_rot (j - i + 1) hx hy θ
            have hexp : j - i + 1 + 2 = j - i + 3 := by omega
            rw [hexp] at h2
            have hi0 := hK₁_nn i
            exact mul_le_mul (mul_le_mul_of_nonneg_left h1' (Nat.cast_nonneg _)) h2
              (norm_nonneg _) (by positivity)
        _ ≤ ‖w‖ * ∑ i ∈ Finset.range (j + 1),
              (((j.choose i : ℕ) : ℝ) * K₁ i * (2 : ℝ) ^ (j - i + 3)) *
                y ^ (2 * max w.re 0 + 2 * ((j + 1 : ℕ) : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) (norm_nonneg _)
            have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hy2 : y ^ 2 = y ^ (2 : ℝ) := (Real.rpow_natCast y 2).symm.trans (by norm_num)
            have heq_y : ((j.choose i : ℕ) : ℝ) *
                (K₁ i * y ^ (2 * max (w.re - 1) 0 + 2 * (i : ℝ))) *
                ((2 : ℝ) ^ (j - i + 3) * y ^ 2) =
                (((j.choose i : ℕ) : ℝ) * K₁ i * (2 : ℝ) ^ (j - i + 3)) *
                  y ^ (2 * max (w.re - 1) 0 + 2 * (i : ℝ) + 2) := by
              rw [hy2, show y ^ (2 * max (w.re - 1) 0 + 2 * (i : ℝ) + 2) =
                y ^ (2 * max (w.re - 1) 0 + 2 * (i : ℝ)) * y ^ (2 : ℝ) from
                Real.rpow_add hy0 _ _]
              ring
            rw [heq_y]
            have hi0 := hK₁_nn i
            refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hy1 ?_)
              (by positivity)
            have hmax_le : max (w.re - 1) 0 ≤ max w.re 0 :=
              max_le (by linarith [le_max_left w.re 0]) (le_max_right _ _)
            have hiR : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hi_le
            push_cast; linarith
        _ = K * y ^ (2 * max w.re 0 + 2 * ((j + 1 : ℕ) : ℝ)) := by
            rw [← Finset.sum_mul]; dsimp [K]; ring

/-- Polynomial cusp growth bound `‖ν (uhpSpherical γ₁ γ₂ x y)‖ ≤ C' * y ^ M` for `|x| ≤ 1` and
`1 ≤ y`, valid for any finite-order linear functional `ν` on `IsSmoothPrincipalSeries γ₁ γ₂`. -/
theorem smoothPS_uhpGL_poly_bound {γ₁ γ₂ : ℂ} {k : ℕ} {C : ℝ}
    {ν : (GL (Fin 2) ℝ → ℂ) → ℂ} (hν_bd : IsSmoothPSBounded γ₁ γ₂ k C ν) :
    ∃ (C' : ℝ) (M : ℕ), 0 ≤ C' ∧
      ∀ {x y : ℝ}, |x| ≤ 1 → 1 ≤ y → ‖ν (uhpSpherical γ₁ γ₂ x y)‖ ≤ C' * y ^ M := by
  let s : ℂ := sEisenstein γ₁ γ₂
  choose K_fn hK_nn hK_bd using fun j : ℕ ↦ uhpQuad_cpow_iteratedDeriv_bound j (-s)
  let K : ℝ := ∑ j ∈ Finset.range (k + 1), K_fn j
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun j _ ↦ hK_nn j
  let E : ℝ := max (s.re + 2 * max (-s).re 0 + 2 * (k : ℝ)) 0
  let M : ℕ := Nat.ceil E
  have hEM : E ≤ (M : ℝ) := Nat.le_ceil E
  let C₀ : ℝ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  refine ⟨C₀ * K, M, mul_nonneg hC₀ hK0, fun {x y} hx hy ↦ ?_⟩
  have hy0 : 0 < y := by linarith
  have hderiv : ∀ j ≤ k, ∀ θ : ℝ,
      ‖iteratedDeriv j (fun ψ ↦ uhpSpherical γ₁ γ₂ x y (rotO2 false ψ)) θ‖ ≤ K * y ^ M := by
    intro j hj θ
    have heq : (fun ψ : ℝ ↦ uhpSpherical γ₁ γ₂ x y (rotO2 false ψ)) =
        fun ψ : ℝ ↦ (y : ℂ) ^ s *
          ((uhpQuad x y (Real.cos ψ) (-Real.sin ψ) : ℝ) : ℂ) ^ (-s) := by
      ext ψ
      have hdet : |((rotO2 false ψ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det| = 1 := by
        rw [rotO2_false_coe, Matrix.det_fin_two_of]
        simp only [neg_mul, sub_neg_eq_add, ← sq]
        rw [Real.cos_sq_add_sin_sq, abs_one]
      have hrow : ((rotO2 false ψ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = Real.cos ψ ∧
          ((rotO2 false ψ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = -Real.sin ψ := by
        simp [rotO2_false_coe]
      rw [uhpSpherical_eq γ₁ γ₂ hy0, hdet, Complex.ofReal_one, Complex.one_cpow, one_mul,
        hrow.1, hrow.2]
    have hQ_cd : ContDiff ℝ ⊤
        (fun ψ : ℝ ↦ ((uhpQuad x y (Real.cos ψ) (-Real.sin ψ) : ℝ) : ℂ) ^ (-s)) := by
      rw [← contDiffOn_univ, isOpen_univ.contDiffOn_iff]
      intro ψ _
      have hQ0 : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ uhpQuad x y (Real.cos t) (-Real.sin t)) ψ :=
        (((Real.contDiff_cos.pow 2).mul contDiff_const).add
          (((Real.contDiff_cos.mul contDiff_const).add Real.contDiff_sin.neg).pow 2)).contDiffAt
      exact contDiffAt_ofReal_cpow_const hQ0
        (uhpQuad_pos hy0 (by rw [neg_sq, Real.cos_sq_add_sin_sq]; exact zero_lt_one)) (-s)
    rw [heq, iteratedDeriv_const_mul ((y : ℂ) ^ s) (hQ_cd.contDiffAt.of_le le_top), norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hy0]
    have hKj : K_fn j ≤ K :=
      Finset.single_le_sum (fun i _ ↦ hK_nn i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    have h1 := hK_bd j hx hy θ
    have hjR : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hj
    calc y ^ s.re * ‖iteratedDeriv j (fun ψ : ℝ ↦
            ((uhpQuad x y (Real.cos ψ) (-Real.sin ψ) : ℝ) : ℂ) ^ (-s)) θ‖
        ≤ y ^ s.re * (K_fn j * y ^ (2 * max (-s).re 0 + 2 * (j : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hy0.le _)
      _ = K_fn j * (y ^ s.re * y ^ (2 * max (-s).re 0 + 2 * (j : ℝ))) := by ring
      _ = K_fn j * y ^ (s.re + 2 * max (-s).re 0 + 2 * (j : ℝ)) := by
          rw [← Real.rpow_add hy0]; ring_nf
      _ ≤ K * y ^ (M : ℝ) := by
          refine mul_le_mul hKj (Real.rpow_le_rpow_of_exponent_le hy ?_)
            (Real.rpow_nonneg hy0.le _) hK0
          exact le_trans (by linarith [le_max_left (s.re + 2 * max (-s).re 0 + 2 * (k : ℝ)) 0]) hEM
      _ = K * y ^ M := by rw [Real.rpow_natCast]
  calc ‖ν (uhpSpherical γ₁ γ₂ x y)‖
      ≤ C * (K * y ^ M) := hν_bd (isSmoothPrincipalSeries_uhpSpherical γ₁ γ₂ x y) (K * y ^ M)
          hderiv
    _ ≤ C₀ * (K * y ^ M) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ = (C₀ * K) * y ^ M := by ring

/-! ### 3. Uniform Eisenstein cusp asymptotic `gl2Eisenstein_uhpGL_asymptotic` -/

private lemma nat_rpow_tail_bound {σ : ℝ} (hσ : 0 < σ) {R : ℕ} (hR : 1 ≤ R) (N : ℕ) :
    ∑ j ∈ Finset.range N, ((R + 1 + j : ℕ) : ℝ) ^ (-(1 + σ)) ≤ (1 / σ) * (R : ℝ) ^ (-σ) := by
  let t : ℕ → ℝ := fun j ↦ ((R + j : ℕ) : ℝ) ^ (-σ)
  have hterm : ∀ j : ℕ, ((R + 1 + j : ℕ) : ℝ) ^ (-(1 + σ)) ≤ (1 / σ) * (t j - t (j + 1)) := by
    intro j
    have ha_pos : (0 : ℝ) < (R + j : ℕ) := by exact_mod_cast (by omega : 0 < R + j)
    have hab : ((R + j : ℕ) : ℝ) < ((R + 1 + j : ℕ) : ℝ) := by
      exact_mod_cast (by omega : R + j < R + 1 + j)
    have hc : ContinuousOn (fun u : ℝ ↦ u ^ (-σ))
        (Set.Icc ((R + j : ℕ) : ℝ) (R + 1 + j : ℕ)) :=
      fun u hu ↦ (Real.continuousAt_rpow_const u (-σ)
        (Or.inl (lt_of_lt_of_le ha_pos hu.1).ne')).continuousWithinAt
    have hd : ∀ u ∈ Set.Ioo ((R + j : ℕ) : ℝ) (R + 1 + j : ℕ),
        HasDerivAt (fun u : ℝ ↦ u ^ (-σ)) ((-σ) * u ^ (-σ - 1)) u := fun u hu ↦
      Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le ha_pos hu.1.le).ne')
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope _ _ hab hc hd
    have hdiff_sub : ((R + 1 + j : ℕ) : ℝ) - ((R + j : ℕ) : ℝ) = 1 := by push_cast; ring
    rw [hdiff_sub, div_one] at hc_eq
    have ht_eq : t (j + 1) = ((R + 1 + j : ℕ) : ℝ) ^ (-σ) := by
      dsimp [t]; rw [show R + (j + 1) = R + 1 + j by omega]
    have hc_pos : 0 < c := lt_trans ha_pos hc_mem.1
    have hpow_le : ((R + 1 + j : ℕ) : ℝ) ^ (-(1 + σ)) ≤ c ^ (-σ - 1) := by
      rw [show -(1 + σ) = -σ - 1 by ring]
      exact Real.rpow_le_rpow_of_nonpos hc_pos hc_mem.2.le (by linarith)
    calc ((R + 1 + j : ℕ) : ℝ) ^ (-(1 + σ))
        ≤ c ^ (-σ - 1) := hpow_le
      _ = (1 / σ) * (t j - t (j + 1)) := by
          rw [ht_eq]; dsimp [t]
          have h1 : σ * c ^ (-σ - 1) =
              ((R + j : ℕ) : ℝ) ^ (-σ) - ((R + 1 + j : ℕ) : ℝ) ^ (-σ) := by
            linarith [hc_eq]
          rw [← h1]; field_simp [hσ.ne']
  calc ∑ j ∈ Finset.range N, ((R + 1 + j : ℕ) : ℝ) ^ (-(1 + σ))
      ≤ ∑ j ∈ Finset.range N, (1 / σ) * (t j - t (j + 1)) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (1 / σ) * ∑ j ∈ Finset.range N, (t j - t (j + 1)) := (Finset.mul_sum _ _ _).symm
    _ = (1 / σ) * (t 0 - t N) := by rw [Finset.sum_range_sub']
    _ ≤ (1 / σ) * t 0 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have htnn : 0 ≤ t N := Real.rpow_nonneg (Nat.cast_nonneg _) _
        linarith
    _ = (1 / σ) * (R : ℝ) ^ (-σ) := by simp [t]

private lemma row_shifted_sum_bound {σ x y : ℝ} (hσ : 0 < σ) (hy : 1 ≤ y) {n : ℕ} (hn : 1 ≤ n) :
    let f : ℤ → ℝ := fun m ↦ (((m : ℝ) + (n : ℝ) * x) ^ 2 + ((n : ℝ) * y) ^ 2) ^ (-(1 + σ) / 2)
    Summable f ∧ ∑' m : ℤ, f m ≤ (6 + 2 / σ) * ((n : ℝ) ^ σ)⁻¹ * y ^ (-σ) := by
  intro f
  have hy0 : 0 < y := by linarith
  have hny : 1 ≤ (n : ℝ) * y := by
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hny_pos : 0 < (n : ℝ) * y := by linarith
  let p0 : ℤ := Int.floor ((n : ℝ) * x)
  let α : ℝ := (n : ℝ) * x - (p0 : ℝ)
  have hα0 : 0 ≤ α := sub_nonneg.mpr (Int.floor_le _)
  have hα1 : α < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)
  let g : ℤ → ℝ := fun m ↦ (((m : ℝ) + α) ^ 2 + ((n : ℝ) * y) ^ 2) ^ (-(1 + σ) / 2)
  have hf_eq : f = fun m : ℤ ↦ g (m + p0) := by
    ext m; dsimp [f, g, α]; congr 2; push_cast; ring_nf
  let h : ℕ → ℝ := fun k ↦
    if k = 0 then 0 else (((k : ℝ) ^ 2 + ((n : ℝ) * y) ^ 2) ^ (-(1 + σ) / 2))
  have hh_nn : ∀ k : ℕ, 0 ≤ h k := fun k ↦ by
    dsimp [h]; split_ifs
    · exact le_rfl
    · exact Real.rpow_nonneg (by positivity) _
  let R : ℕ := Nat.ceil ((n : ℝ) * y)
  have hR1 : 1 ≤ R := Nat.ceil_pos.mpr hny_pos
  have hR_ge : (n : ℝ) * y ≤ (R : ℝ) := Nat.le_ceil _
  have hR_le : (R : ℝ) ≤ 2 * ((n : ℝ) * y) := by
    have hlt : (R : ℝ) < (n : ℝ) * y + 1 := Nat.ceil_lt_add_one hny_pos.le
    linarith
  have hh_range : ∀ N : ℕ, ∑ k ∈ Finset.range N, h k ≤ (2 + 1 / σ) * ((n : ℝ) * y) ^ (-σ) := by
    intro N
    have hsplit : Finset.range N = (Finset.range N).filter (· ≤ R) ∪
        (Finset.range N).filter (R < ·) := by
      ext k; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hk
        by_cases hkr : k ≤ R
        · exact Or.inl ⟨hk, hkr⟩
        · exact Or.inr ⟨hk, lt_of_not_ge hkr⟩
      · rintro (h | h) <;> exact h.1
    have hdisj : Disjoint ((Finset.range N).filter (· ≤ R)) ((Finset.range N).filter (R < ·)) :=
      Finset.disjoint_filter.mpr fun k _ h1 h2 ↦ by omega
    rw [hsplit, Finset.sum_union hdisj]
    have hlow : ∑ k ∈ (Finset.range N).filter (· ≤ R), h k ≤ 2 * ((n : ℝ) * y) ^ (-σ) := by
      have hsub : (Finset.range N).filter (· ≤ R) ⊆ Finset.range (R + 1) := fun k hk ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2)
      have hle1 : ∑ k ∈ (Finset.range N).filter (· ≤ R), h k ≤ ∑ k ∈ Finset.range (R + 1), h k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hh_nn k
      have hterm : ∀ k ∈ Finset.range (R + 1), h k ≤ ((n : ℝ) * y) ^ (-(1 + σ)) := fun k _ ↦ by
        dsimp [h]; split_ifs with hk0
        · exact Real.rpow_nonneg hny_pos.le _
        · calc (((k : ℝ) ^ 2 + ((n : ℝ) * y) ^ 2) ^ (-(1 + σ) / 2))
              ≤ (((n : ℝ) * y) ^ 2) ^ (-(1 + σ) / 2) :=
                Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hny_pos)
                  (le_add_of_nonneg_left (sq_nonneg _)) (by linarith)
            _ = ((n : ℝ) * y) ^ (-(1 + σ)) := by
                rw [← Real.rpow_natCast ((n : ℝ) * y) 2, ← Real.rpow_mul hny_pos.le,
                  Nat.cast_ofNat]
                ring_nf
      calc ∑ k ∈ (Finset.range N).filter (· ≤ R), h k
          ≤ ∑ k ∈ Finset.range (R + 1), h k := hle1
        _ = h 0 + ∑ k ∈ Finset.Ico 1 (R + 1), h k := by
            rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ R)]
        _ = ∑ k ∈ Finset.Ico 1 (R + 1), h k := by simp [h]
        _ ≤ (R : ℝ) * ((n : ℝ) * y) ^ (-(1 + σ)) := by
            calc ∑ k ∈ Finset.Ico 1 (R + 1), h k
                ≤ ∑ _ ∈ Finset.Ico 1 (R + 1), ((n : ℝ) * y) ^ (-(1 + σ)) :=
                  Finset.sum_le_sum fun k hk ↦ hterm k
                    (Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
              _ = (R : ℝ) * ((n : ℝ) * y) ^ (-(1 + σ)) := by
                  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.add_sub_cancel]
        _ ≤ (2 * ((n : ℝ) * y)) * ((n : ℝ) * y) ^ (-(1 + σ)) :=
            mul_le_mul_of_nonneg_right hR_le (Real.rpow_nonneg hny_pos.le _)
        _ = 2 * ((n : ℝ) * y) ^ (-σ) := by
            rw [mul_assoc]
            nth_rw 1 [← Real.rpow_one ((n : ℝ) * y)]
            rw [← Real.rpow_add hny_pos, show (1 : ℝ) + -(1 + σ) = -σ by ring]
    have hhigh : ∑ k ∈ (Finset.range N).filter (R < ·), h k ≤ (1 / σ) * ((n : ℝ) * y) ^ (-σ) := by
      let S := (Finset.range N).image (fun j ↦ R + 1 + j)
      have hsub : (Finset.range N).filter (R < ·) ⊆ S := fun k hk ↦ by
        obtain ⟨hkN, hkR⟩ := Finset.mem_filter.mp hk
        rw [Finset.mem_range] at hkN
        exact Finset.mem_image.mpr ⟨k - (R + 1), Finset.mem_range.mpr (by omega), by omega⟩
      have hle1 : ∑ k ∈ (Finset.range N).filter (R < ·), h k ≤ ∑ k ∈ S, h k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hh_nn k
      have hS_eq : ∑ k ∈ S, h k = ∑ j ∈ Finset.range N, h (R + 1 + j) :=
        Finset.sum_image fun a _ b _ hab ↦ by omega
      have hterm : ∀ j : ℕ, h (R + 1 + j) ≤ ((R + 1 + j : ℕ) : ℝ) ^ (-(1 + σ)) := fun j ↦ by
        have hk0 : R + 1 + j ≠ 0 := by omega
        have hk_pos : (0 : ℝ) < (R + 1 + j : ℕ) := Nat.cast_pos.mpr (by omega)
        dsimp [h]; rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hk0]
        calc ((((R + 1 + j : ℕ) : ℝ) ^ 2 + ((n : ℝ) * y) ^ 2) ^ (-(1 + σ) / 2))
            ≤ (((R + 1 + j : ℕ) : ℝ) ^ 2) ^ (-(1 + σ) / 2) :=
              Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hk_pos)
                (le_add_of_nonneg_right (sq_nonneg _)) (by linarith)
          _ = ((R + 1 + j : ℕ) : ℝ) ^ (-(1 + σ)) := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hk_pos.le, Nat.cast_ofNat]
              ring_nf
      have hR_pow : (R : ℝ) ^ (-σ) ≤ ((n : ℝ) * y) ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos hny_pos hR_ge (by linarith)
      calc ∑ k ∈ (Finset.range N).filter (R < ·), h k
          ≤ ∑ j ∈ Finset.range N, h (R + 1 + j) := hle1.trans_eq hS_eq
        _ ≤ ∑ j ∈ Finset.range N, ((R + 1 + j : ℕ) : ℝ) ^ (-(1 + σ)) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
        _ ≤ (1 / σ) * (R : ℝ) ^ (-σ) := nat_rpow_tail_bound hσ hR1 N
        _ ≤ (1 / σ) * ((n : ℝ) * y) ^ (-σ) := mul_le_mul_of_nonneg_left hR_pow (by positivity)
    linarith
  have hh_sum : Summable h := summable_of_sum_range_le hh_nn hh_range
  have hh_tsum : ∑' k : ℕ, h k ≤ (2 + 1 / σ) * ((n : ℝ) * y) ^ (-σ) :=
    Real.tsum_le_of_sum_range_le hh_nn hh_range
  have hg_pos : ∀ k : ℕ, g (k : ℤ) ≤ h k + (if k = 0 then ((n : ℝ) * y) ^ (-(1 + σ)) else 0) := by
    intro k
    rcases k with _ | k
    · change ((((0 : ℤ) : ℝ) + α) ^ 2 + ((n : ℝ) * y) ^ 2) ^ (-(1 + σ) / 2) ≤
        h 0 + ((n : ℝ) * y) ^ (-(1 + σ))
      rw [Int.cast_zero, zero_add]
      calc (α ^ 2 + ((n : ℝ) * y) ^ 2) ^ (-(1 + σ) / 2)
          ≤ (((n : ℝ) * y) ^ 2) ^ (-(1 + σ) / 2) :=
            Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hny_pos)
              (le_add_of_nonneg_left (sq_nonneg _)) (by linarith)
        _ = ((n : ℝ) * y) ^ (-(1 + σ)) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hny_pos.le, Nat.cast_ofNat]; ring_nf
        _ ≤ h 0 + ((n : ℝ) * y) ^ (-(1 + σ)) := le_add_of_nonneg_left (hh_nn 0)
    · dsimp [g, h]
      rw [add_zero]
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hg_neg : ∀ k : ℕ,
      g (-((k + 1 : ℕ) : ℤ)) ≤ h k + (if k = 0 then ((n : ℝ) * y) ^ (-(1 + σ)) else 0) := by
    intro k
    rcases k with _ | k
    · change ((((-1 : ℤ) : ℝ) + α) ^ 2 + ((n : ℝ) * y) ^ 2) ^ (-(1 + σ) / 2) ≤
        h 0 + ((n : ℝ) * y) ^ (-(1 + σ))
      calc ((((-1 : ℤ) : ℝ) + α) ^ 2 + ((n : ℝ) * y) ^ 2) ^ (-(1 + σ) / 2)
          ≤ (((n : ℝ) * y) ^ 2) ^ (-(1 + σ) / 2) :=
            Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hny_pos)
              (le_add_of_nonneg_left (sq_nonneg _)) (by linarith)
        _ = ((n : ℝ) * y) ^ (-(1 + σ)) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hny_pos.le, Nat.cast_ofNat]; ring_nf
        _ ≤ h 0 + ((n : ℝ) * y) ^ (-(1 + σ)) := le_add_of_nonneg_left (hh_nn 0)
    · dsimp [g, h]
      rw [add_zero]
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have h0_sum : Summable (fun k : ℕ ↦ if k = 0 then ((n : ℝ) * y) ^ (-(1 + σ)) else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun k hk ↦
      ite_eq_right_iff.mpr fun hc ↦ absurd hc (Finset.notMem_singleton.mp hk)
  have hsum_pos_b : Summable (fun k : ℕ ↦ h k + if k = 0 then ((n : ℝ) * y) ^ (-(1 + σ)) else 0) :=
    hh_sum.add h0_sum
  have hg_pos_sum : Summable (fun k : ℕ ↦ g (k : ℤ)) :=
    Summable.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (by positivity) _) hg_pos hsum_pos_b
  have hg_neg1_sum : Summable (fun k : ℕ ↦ g (-((k + 1 : ℕ) : ℤ))) :=
    Summable.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (by positivity) _) hg_neg hsum_pos_b
  have hg_neg_sum : Summable (fun k : ℕ ↦ g (-(k : ℤ))) := by
    rw [← summable_nat_add_iff 1]
    exact hg_neg1_sum.congr fun k ↦ by congr 1
  have hg_sum : Summable g := summable_int_iff_summable_nat_and_neg.mpr ⟨hg_pos_sum, hg_neg_sum⟩
  have hf_sum : Summable f := by
    rw [hf_eq]; exact (Equiv.addRight p0).summable_iff.mpr hg_sum
  have htsum_eq : ∑' m : ℤ, f m = ∑' m : ℤ, g m := by
    rw [hf_eq]; exact (Equiv.addRight p0).tsum_eq g
  have htsum_int : ∑' m : ℤ, g m = ∑' k : ℕ, g (k : ℤ) + ∑' k : ℕ, g (-((k + 1 : ℕ) : ℤ)) :=
    tsum_of_nat_of_neg_add_one hg_pos_sum (hg_neg1_sum.congr fun k ↦ by congr 1)
  have htsum_pos_le : ∑' k : ℕ, g (k : ℤ) ≤
      (2 + 1 / σ) * ((n : ℝ) * y) ^ (-σ) + ((n : ℝ) * y) ^ (-(1 + σ)) := by
    have h1 := hg_pos_sum.tsum_le_tsum hg_pos hsum_pos_b
    have h2 : ∑' k : ℕ, (h k + if k = 0 then ((n : ℝ) * y) ^ (-(1 + σ)) else 0) =
        ∑' k : ℕ, h k + ((n : ℝ) * y) ^ (-(1 + σ)) := by
      rw [Summable.tsum_add hh_sum h0_sum, tsum_ite_eq]
    linarith
  have htsum_neg_le : ∑' k : ℕ, g (-((k + 1 : ℕ) : ℤ)) ≤
      (2 + 1 / σ) * ((n : ℝ) * y) ^ (-σ) + ((n : ℝ) * y) ^ (-(1 + σ)) := by
    have h1 := hg_neg1_sum.tsum_le_tsum hg_neg hsum_pos_b
    have h2 : ∑' k : ℕ, (h k + if k = 0 then ((n : ℝ) * y) ^ (-(1 + σ)) else 0) =
        ∑' k : ℕ, h k + ((n : ℝ) * y) ^ (-(1 + σ)) := by
      rw [Summable.tsum_add hh_sum h0_sum, tsum_ite_eq]
    linarith
  have hny_le : ((n : ℝ) * y) ^ (-(1 + σ)) ≤ ((n : ℝ) * y) ^ (-σ) :=
    Real.rpow_le_rpow_of_exponent_le hny (by linarith)
  have hmul_pow : ((n : ℝ) * y) ^ (-σ) = ((n : ℝ) ^ σ)⁻¹ * y ^ (-σ) := by
    rw [Real.mul_rpow (Nat.cast_nonneg _) hy0.le, Real.rpow_neg (Nat.cast_nonneg _)]
  have htot : ∑' m : ℤ, f m ≤ (6 + 2 / σ) * ((n : ℝ) * y) ^ (-σ) := by
    rw [htsum_eq, htsum_int]
    calc ∑' k : ℕ, g (k : ℤ) + ∑' k : ℕ, g (-((k + 1 : ℕ) : ℤ))
        ≤ ((2 + 1 / σ) * ((n : ℝ) * y) ^ (-σ) + ((n : ℝ) * y) ^ (-(1 + σ))) +
          ((2 + 1 / σ) * ((n : ℝ) * y) ^ (-σ) + ((n : ℝ) * y) ^ (-(1 + σ))) :=
          add_le_add htsum_pos_le htsum_neg_le
      _ ≤ ((2 + 1 / σ) * ((n : ℝ) * y) ^ (-σ) + ((n : ℝ) * y) ^ (-σ)) +
          ((2 + 1 / σ) * ((n : ℝ) * y) ^ (-σ) + ((n : ℝ) * y) ^ (-σ)) := by linarith
      _ = (6 + 2 / σ) * ((n : ℝ) * y) ^ (-σ) := by ring
  rw [hmul_pow] at htot
  exact ⟨hf_sum, htot.trans_eq (by ring)⟩

/-- Uniform cusp asymptotic of `gl2Eisenstein` on `uhpGL x y` (`HBGL2Qv2.tex:1386, 1445-1452`):
for `1 < σ := (γ₁ - γ₂).im` and `1 ≤ y`,
`‖gl2Eisenstein γ₁ γ₂ (uhpGL x y) - (y : ℂ) ^ sEisenstein γ₁ γ₂‖ ≤ C * y ^ ((1 - σ) / 2)`. -/
theorem gl2Eisenstein_uhpGL_asymptotic {γ₁ γ₂ : ℂ} (hγ : 1 < (γ₁ - γ₂).im) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x y : ℝ}, 1 ≤ y →
      ‖gl2Eisenstein γ₁ γ₂ (uhpGL x y) - (y : ℂ) ^ sEisenstein γ₁ γ₂‖ ≤
        C * y ^ ((1 - (γ₁ - γ₂).im) / 2) := by
  set σ : ℝ := (γ₁ - γ₂).im
  have hσ_pos : 0 < σ := lt_trans zero_lt_one hγ
  have hζ_sum : Summable (fun n : ℕ ↦ ((n : ℝ) ^ σ)⁻¹) := Real.summable_nat_rpow_inv.mpr hγ
  set Z : ℝ := ∑' n : ℕ, ((n : ℝ) ^ σ)⁻¹
  have hZ0 : 0 ≤ Z := tsum_nonneg fun n ↦ by positivity
  set C : ℝ := (6 + 2 / σ) * Z
  refine ⟨C, mul_nonneg (by positivity) hZ0, fun {x y} hy ↦ ?_⟩
  have hy0 : 0 < y := by linarith
  let τ : UpperHalfPlane := ⟨⟨x, y⟩, hy0⟩
  have huhp := uhpGL_eq_upperHalfPlaneRep (x := x) (y := y) hy0
  have heis := gl2Eisenstein_upperHalfPlaneRep γ₁ γ₂ τ 1 zero_lt_one
  rw [← huhp, Complex.ofReal_one, Complex.one_cpow, one_mul] at heis
  set s : ℂ := sEisenstein γ₁ γ₂
  have hs_re : s.re = (1 + σ) / 2 := sEisenstein_re γ₁ γ₂
  let p₀ : { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 } := ⟨(1, 0), isPrimitiveRep_one_zero⟩
  let term : { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 } → ℂ := fun p ↦
    ((y : ℂ) ^ s) / ((‖(p.1.1 : ℂ) + (p.1.2 : ℂ) * (τ : ℂ)‖ : ℝ) : ℂ) ^ (2 * s)
  have hterm_eq : ∀ p, term p = ((τ.im : ℂ) ^ ((Complex.I * (γ₂ - γ₁) + 1) / 2)) /
      ((‖(p.1.1 : ℂ) + (p.1.2 : ℂ) * (τ : ℂ)‖ : ℝ) : ℂ) ^ (Complex.I * (γ₂ - γ₁) + 1) := by
    intro p
    have hs2 : 2 * s = Complex.I * (γ₂ - γ₁) + 1 := by
      change 2 * ((Complex.I * (γ₂ - γ₁) + 1) / 2) = _; ring
    dsimp only [term]; rw [hs2]; rfl
  have hp₀_val : term p₀ = (y : ℂ) ^ s := by
    simp [term, p₀]
  let tail : { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 } → ℂ := fun p ↦
    if p = p₀ then 0 else term p
  have hPhi_inj : Function.Injective
      (fun p : { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 } ↦ (p.1.2.natAbs, p.1.1)) := by
    intro p q hpq
    have hm : p.1.1 = q.1.1 := congrArg Prod.snd hpq
    have hn_abs : p.1.2.natAbs = q.1.2.natAbs := congrArg Prod.fst hpq
    have hn_nn_p : 0 ≤ p.1.2 := by
      rcases p.2.2 with hpos | ⟨h0, _⟩ <;> linarith
    have hn_nn_q : 0 ≤ q.1.2 := by
      rcases q.2.2 with hpos | ⟨h0, _⟩ <;> linarith
    have hn : p.1.2 = q.1.2 := by omega
    exact Subtype.ext (Prod.ext hm hn)
  let H : ℕ × ℤ → ℝ := fun q ↦
    if q.1 = 0 then 0 else (((q.2 : ℝ) + (q.1 : ℝ) * x) ^ 2 + ((q.1 : ℝ) * y) ^ 2) ^ (-(1 + σ) / 2)
  have hH_nn : 0 ≤ H := fun q ↦ by
    dsimp [H]; split_ifs
    · exact le_rfl
    · exact Real.rpow_nonneg (by positivity) _
  have hH_slice : ∀ n : ℕ, Summable (fun m : ℤ ↦ H (n, m)) ∧
      ∑' m : ℤ, H (n, m) ≤ (6 + 2 / σ) * ((n : ℝ) ^ σ)⁻¹ * y ^ (-σ) := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · constructor
      · simp [H]
      · simp [H, Real.zero_rpow hσ_pos.ne', _root_.inv_zero]
    · exact ⟨(row_shifted_sum_bound hσ_pos hy hn).1.congr fun m ↦ by
          dsimp [H]; rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hn.ne'],
        by simpa [H, ite_eq_right_iff.mpr fun hc ↦ absurd hc hn.ne'] using
          (row_shifted_sum_bound hσ_pos hy hn).2⟩
  have hH_n_sum : Summable (fun n : ℕ ↦ ∑' m : ℤ, H (n, m)) :=
    Summable.of_nonneg_of_le (fun n ↦ tsum_nonneg fun m ↦ hH_nn (n, m))
      (fun n ↦ (hH_slice n).2) ((hζ_sum.mul_left (6 + 2 / σ)).mul_right (y ^ (-σ)))
  have hH_sum : Summable H := (summable_prod_of_nonneg hH_nn).mpr ⟨fun n ↦ (hH_slice n).1, hH_n_sum⟩
  have hnorm_tail : ∀ p, ‖tail p‖ ≤ y ^ s.re * H (p.1.2.natAbs, p.1.1) := fun p ↦ by
    by_cases hp : p = p₀
    · simp only [tail, hp, ↓reduceIte, norm_zero]
      exact mul_nonneg (Real.rpow_nonneg hy0.le _) (hH_nn _)
    · have hp_n_pos : 0 < p.1.2 := by
        rcases p.2.2 with hpos | ⟨h0, hm⟩
        · exact hpos
        · exfalso; exact hp (Subtype.ext (Prod.ext hm h0))
      have hna : p.1.2.natAbs ≠ 0 := by omega
      have hna_cast : ((p.1.2.natAbs : ℕ) : ℝ) = (p.1.2 : ℝ) := by
        have hnat : (p.1.2.natAbs : ℤ) = p.1.2 := Int.natAbs_of_nonneg hp_n_pos.le
        rw [← Int.cast_natCast, hnat]
      have hnorm_sq : ‖(p.1.1 : ℂ) + (p.1.2 : ℂ) * (τ : ℂ)‖ ^ 2 =
          ((p.1.1 : ℝ) + (p.1.2 : ℝ) * x) ^ 2 + ((p.1.2 : ℝ) * y) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [τ]; ring
      have hden_pos : 0 < ‖(p.1.1 : ℂ) + (p.1.2 : ℂ) * (τ : ℂ)‖ := by
        rw [norm_pos_iff]; intro h0
        have him : (p.1.2 : ℝ) * y = 0 := by
          have him0 := congrArg Complex.im h0
          simpa [τ] using him0
        rcases mul_eq_zero.mp him with h1 | h2
        · exact absurd h1 (Int.cast_ne_zero.mpr hp_n_pos.ne')
        · exact hy0.ne' h2
      have hden_eq : ‖((‖(p.1.1 : ℂ) + (p.1.2 : ℂ) * (τ : ℂ)‖ : ℝ) : ℂ) ^ (2 * s)‖ =
          (((p.1.1 : ℝ) + (p.1.2 : ℝ) * x) ^ 2 + ((p.1.2 : ℝ) * y) ^ 2) ^ ((1 + σ) / 2) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hden_pos,
          show (2 * s).re = 2 * s.re by simp, hs_re, ← hnorm_sq,
          ← Real.rpow_natCast ‖(p.1.1 : ℂ) + (p.1.2 : ℂ) * (τ : ℂ)‖ 2,
          ← Real.rpow_mul hden_pos.le, Nat.cast_ofNat]
      dsimp only [tail, H, term]
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hp,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc hna, hna_cast, norm_div,
        Complex.norm_cpow_eq_rpow_re_of_pos hy0, hden_eq, div_eq_mul_inv,
        ← Real.rpow_neg (by positivity), ← neg_div]
  have hdom_sum : Summable (fun p : { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 } ↦
      y ^ s.re * H (p.1.2.natAbs, p.1.1)) :=
    (hH_sum.comp_injective hPhi_inj).mul_left (y ^ s.re)
  have htail_sum : Summable tail := Summable.of_norm_bounded hdom_sum hnorm_tail
  have heis_sub : gl2Eisenstein γ₁ γ₂ (uhpGL x y) - (y : ℂ) ^ s = ∑' p, tail p := by
    rw [heis]
    have hsingle : HasSum (Pi.single p₀ ((y : ℂ) ^ s)) ((y : ℂ) ^ s) :=
      hasSum_single p₀ fun p hp ↦ Pi.single_eq_of_ne hp _
    have hterm_has : HasSum (fun p ↦ term p) (∑' p, tail p + (y : ℂ) ^ s) := by
      have heq_sum : (fun p ↦ term p) =
          fun p ↦ tail p + (Pi.single p₀ ((y : ℂ) ^ s) : _ → ℂ) p := by
        ext p; dsimp [tail]; split_ifs with h <;> simp [h, hp₀_val]
      rw [heq_sum]
      exact htail_sum.hasSum.add hsingle
    have hterm_coe := hterm_has.congr_fun fun p ↦ (hterm_eq p).symm
    have hdiff := (hterm_coe.sub hsingle).tsum_eq
    rw [Summable.tsum_sub hterm_coe.summable hsingle.summable, hsingle.tsum_eq,
      add_sub_cancel_right] at hdiff
    exact hdiff
  have hsum_le : ∑' p, ‖tail p‖ ≤ y ^ s.re * ∑' q : ℕ × ℤ, H q := by
    have h1 := htail_sum.norm.tsum_le_tsum_of_inj (fun p ↦ (p.1.2.natAbs, p.1.1)) hPhi_inj
      (fun q _ ↦ mul_nonneg (Real.rpow_nonneg hy0.le _) (hH_nn q)) hnorm_tail
      (hH_sum.mul_left _)
    rwa [tsum_mul_left] at h1
  have hprod_le : ∑' q : ℕ × ℤ, H q ≤ C * y ^ (-σ) := by
    rw [hH_sum.tsum_prod' fun n ↦ (hH_slice n).1]
    calc ∑' n : ℕ, ∑' m : ℤ, H (n, m)
        ≤ ∑' n : ℕ, ((6 + 2 / σ) * ((n : ℝ) ^ σ)⁻¹ * y ^ (-σ)) :=
          hH_n_sum.tsum_le_tsum (fun n ↦ (hH_slice n).2)
            ((hζ_sum.mul_left (6 + 2 / σ)).mul_right (y ^ (-σ)))
      _ = C * y ^ (-σ) := by rw [tsum_mul_right, tsum_mul_left]
  calc ‖gl2Eisenstein γ₁ γ₂ (uhpGL x y) - (y : ℂ) ^ s‖
      = ‖∑' p, tail p‖ := by rw [heis_sub]
    _ ≤ ∑' p, ‖tail p‖ := norm_tsum_le_tsum_norm htail_sum.norm
    _ ≤ y ^ s.re * (C * y ^ (-σ)) := hsum_le.trans (mul_le_mul_of_nonneg_left hprod_le
        (Real.rpow_nonneg hy0.le _))
    _ = C * (y ^ s.re * y ^ (-σ)) := by ring
    _ = C * y ^ ((1 - σ) / 2) := by
        rw [← Real.rpow_add hy0, hs_re]
        congr 2; ring

end HeckeBaxter
end Papers.arxiv_2507_09979
