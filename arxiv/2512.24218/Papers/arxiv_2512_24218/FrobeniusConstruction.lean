module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhki Hosoya, "An Equivalence Result on the
   Order of Differentiability in Frobenius' Theorem", arXiv:2512.24218 (v3),
   https://arxiv.org/abs/2512.24218, DOI: https://doi.org/10.23952/cot.2027.11. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2512_24218.Defs
public import Papers.arxiv_2512_24218.EuclideanDefs
public import Papers.arxiv_2512_24218.SubmanifoldDefs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Papers.arxiv_2512_24218.ImplicitRadialInversion
import Papers.arxiv_2512_24218.JacobiIntegrability
import Papers.arxiv_2512_24218.NikliborcPDE
import Papers.arxiv_2512_24218.ParametrizedRadialODE

/-!
# Constructive Frobenius Integration via Parametrized Radial ODEs

Core constructive proof for Theorem 1 (`\label{MAIN}`, `LI4.tex` lines 417-465) of Yuhki Hosoya's
"An Equivalence Result on the Order of Differentiability in Frobenius' Theorem"
(`arXiv:2512.24218v3`). Given a `C^k` locally Lipschitz nowhere-vanishing Jacobi-integrable field
`g : U → ℝ^n \ {0}` and `x^* ∈ U` with `g_n(x^*) ≠ 0`, solves `c(1; x^*, \tilde{x}, z) = x_n` via
the parametrized radial ODE flow and `TotalDiffEq.ImplicitRadialInversion` to produce a `C^k`
regular solution `u` on an open neighborhood `V` of `x^*` whose every level set `{x ∈ V | u x = c}`
is an `(n - 1)`-dimensional `C^{k+1}` embedded Euclidean submanifold.

## Main declarations

- `TotalDiffEq.exists_isRegularSolutionAround_contDiffOn_lastCoord`

## Source correspondence

Read against `LI4.tex` (`arXiv:2512.24218v3`):
- Section 3.4, proof of Theorem 1 (`\label{MAIN}`,
  lines 417-465): reduction to `g_n(x^*) ≠ 0`, Nikliborc ratio ODE setup, shrinking box radius
  `δ`, implicit solution regularity, and level-set manifold regularity.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff Manifold NNReal RealInnerProductSpace

namespace Papers.arxiv_2512_24218

namespace TotalDiffEq

section FrobeniusCore

private lemma add_smul_lastIdx_eq_joinLast {n : ℕ} [NeZero n]
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    x + t • eVec (lastIdx n) = joinLast (projInit x) (coordLast x + t) := by
  rw [← joinLast_projInit_coordLast x]
  ext k
  rcases eq_lastIdx_or_exists_castInit k with rfl | ⟨i, rfl⟩ <;>
    simp [castInit_ne_lastIdx, coordLast_def]

private lemma radialODE_value_at_center {m : ℕ}
    {Uf : Set (EuclideanSpace ℝ (Fin m) × ℝ)} (hUf_open : IsOpen Uf)
    {f : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m)} (hf_lip : LocallyLipschitzOn Uf f)
    {yStar : EuclideanSpace ℝ (Fin m)} {zStar ε : ℝ} (hε_pos : 0 < ε)
    (hbox_U : closedBall yStar ε ×ˢ closedBall zStar ε ⊆ Uf)
    {c : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ → ℝ}
    (hc_sol : ∀ a ∈ closedBall yStar ε, ∀ b ∈ closedBall yStar ε, ∀ z ∈ closedBall zStar ε,
      IsRadialODESolutionOnUnit Uf f a b z (fun t ↦ c t a b z))
    {z : ℝ} (hz : z ∈ closedBall zStar ε) :
    c 1 yStar yStar z = z := by
  have hconst : IsRadialODESolutionOnUnit Uf f yStar yStar z (fun _ ↦ z) := by
    rw [isRadialODESolutionOnUnit_iff]
    refine ⟨continuousOn_const, rfl, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · have hray : (1 - t) • yStar + t • yStar = yStar := by
        rw [← add_smul, sub_add_cancel, one_smul]
      rw [hray]
      exact hbox_U ⟨mem_closedBall_self hε_pos.le, hz⟩
    · simpa using (hasDerivAt_const t z).hasDerivWithinAt (s := Ici t)
  exact eqOn_Icc_of_isRadialODESolutionOnUnit hUf_open hf_lip
    (hc_sol yStar (mem_closedBall_self hε_pos.le) yStar (mem_closedBall_self hε_pos.le) z hz)
    hconst (right_mem_Icc.2 zero_le_one)

private lemma exists_radial_box_radii {m : ℕ}
    {Uf : Set (EuclideanSpace ℝ (Fin m) × ℝ)} (hUf_open : IsOpen Uf)
    {f : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m)} (hf_lip : LocallyLipschitzOn Uf f)
    {yStar : EuclideanSpace ℝ (Fin m)} {zStar ε ε₁ : ℝ} {L_ode : ℝ≥0}
    (hε_pos : 0 < ε) (hε₁_pos : 0 < ε₁) (hε₁_le : ε₁ ≤ ε) (h1L : 1 ≤ (L_ode : ℝ))
    (hbox_U : closedBall yStar ε ×ˢ closedBall zStar ε ⊆ Uf)
    {c : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ → ℝ}
    (hc_sol : ∀ a ∈ closedBall yStar ε, ∀ b ∈ closedBall yStar ε, ∀ z ∈ closedBall zStar ε,
      IsRadialODESolutionOnUnit Uf f a b z (fun t ↦ c t a b z))
    (hlip_c : LipschitzOnWith L_ode
      (fun p : ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × ℝ ↦
        c p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Icc 0 1 ×ˢ closedBall yStar ε ×ˢ closedBall yStar ε ×ˢ closedBall zStar ε)) :
    ∃ ρ δ : ℝ, 0 < ρ ∧ ρ < ε₁ ∧ ρ ≤ ε ∧ 0 < δ ∧ δ ≤ ρ ∧ δ < ε₁ ∧
      (L_ode : ℝ) * (2 * ρ) ≤ 1 / 2 ∧
      ContinuousOn (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦ c 1 yStar q.1 q.2)
        (closedBall yStar ε ×ˢ closedBall zStar ε) ∧
      ∀ y ∈ ball yStar δ,
        c 1 yStar y (zStar - ρ / 2) < zStar - ρ / 4 ∧
        zStar + ρ / 4 < c 1 yStar y (zStar + ρ / 2) := by
  let ρ : ℝ := min (ε₁ / 2) (1 / (4 * (L_ode : ℝ)))
  have hL_pos : (0 : ℝ) < (L_ode : ℝ) := by linarith
  have hρ_pos : 0 < ρ := lt_min (half_pos hε₁_pos) (by positivity)
  have hρ_lt_ε₁ : ρ < ε₁ := (min_le_left _ _).trans_lt (half_lt_self hε₁_pos)
  have hρ_le_ε : ρ ≤ ε := hρ_lt_ε₁.le.trans hε₁_le
  have hLρ : (L_ode : ℝ) * (2 * ρ) ≤ 1 / 2 := by
    calc (L_ode : ℝ) * (2 * ρ)
        ≤ (L_ode : ℝ) * (2 * (1 / (4 * (L_ode : ℝ)))) := by
          gcongr; exact min_le_right _ _
      _ = 1 / 2 := by field_simp [hL_pos.ne']; norm_num
  have hF_cont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦ c 1 yStar q.1 q.2)
      (closedBall yStar ε ×ˢ closedBall zStar ε) := by
    have hmaps : MapsTo (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦ ((1 : ℝ), yStar, q.1, q.2))
        (closedBall yStar ε ×ˢ closedBall zStar ε)
        (Icc 0 1 ×ˢ closedBall yStar ε ×ˢ closedBall yStar ε ×ˢ closedBall zStar ε) := by
      rintro ⟨y, z⟩ ⟨hy, hz⟩
      exact ⟨right_mem_Icc.2 zero_le_one, mem_closedBall_self hε_pos.le, hy, hz⟩
    exact hlip_c.continuousOn.comp
      ((continuous_const (y := (1 : ℝ))).prodMk (continuous_const.prodMk
        (continuous_fst.prodMk continuous_snd))).continuousOn hmaps
  have hmem_ball_lo : zStar - ρ / 2 ∈ ball zStar ε := by
    rw [mem_ball, Real.dist_eq, show zStar - ρ / 2 - zStar = -(ρ / 2) by ring, abs_neg,
      abs_of_pos (half_pos hρ_pos)]
    exact (half_lt_self hρ_pos).trans_le hρ_le_ε
  have hmem_ball_hi : zStar + ρ / 2 ∈ ball zStar ε := by
    rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hρ_pos)]
    exact (half_lt_self hρ_pos).trans_le hρ_le_ε
  have hF_at_pm (z : ℝ) (hz : z ∈ ball zStar ε) :
      ContinuousAt (fun y : EuclideanSpace ℝ (Fin m) ↦ c 1 yStar y z) yStar := by
    have hnhds : closedBall yStar ε ×ˢ closedBall zStar ε ∈ 𝓝 (yStar, z) :=
      Filter.mem_of_superset ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self hε_pos, hz⟩)
        (Set.prod_mono ball_subset_closedBall ball_subset_closedBall)
    have hcont_at : ContinuousAt (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦ c 1 yStar q.1 q.2)
        (yStar, z) := hF_cont.continuousAt hnhds
    exact hcont_at.comp (f := fun y : EuclideanSpace ℝ (Fin m) ↦ (y, z))
      ((continuous_id.prodMk continuous_const).continuousAt (x := yStar))
  have hF_lo_at : ContinuousAt (fun y ↦ c 1 yStar y (zStar - ρ / 2)) yStar :=
    hF_at_pm (zStar - ρ / 2) hmem_ball_lo
  have hF_hi_at : ContinuousAt (fun y ↦ c 1 yStar y (zStar + ρ / 2)) yStar :=
    hF_at_pm (zStar + ρ / 2) hmem_ball_hi
  have hval_lo : c 1 yStar yStar (zStar - ρ / 2) = zStar - ρ / 2 :=
    radialODE_value_at_center hUf_open hf_lip hε_pos hbox_U hc_sol
      (ball_subset_closedBall hmem_ball_lo)
  have hval_hi : c 1 yStar yStar (zStar + ρ / 2) = zStar + ρ / 2 :=
    radialODE_value_at_center hUf_open hf_lip hε_pos hbox_U hc_sol
      (ball_subset_closedBall hmem_ball_hi)
  have hlt_lo : c 1 yStar yStar (zStar - ρ / 2) < zStar - ρ / 4 := by
    rw [hval_lo]; linarith [hρ_pos]
  have hlt_hi : zStar + ρ / 4 < c 1 yStar yStar (zStar + ρ / 2) := by
    rw [hval_hi]; linarith [hρ_pos]
  have hnhds_y : {y : EuclideanSpace ℝ (Fin m) |
      c 1 yStar y (zStar - ρ / 2) < zStar - ρ / 4 ∧
      zStar + ρ / 4 < c 1 yStar y (zStar + ρ / 2)} ∈ 𝓝 yStar :=
    (hF_lo_at.tendsto.eventually (isOpen_Iio.mem_nhds hlt_lo)).and
      (hF_hi_at.tendsto.eventually (isOpen_Ioi.mem_nhds hlt_hi))
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.mem_nhds_iff.1 hnhds_y
  let δ : ℝ := min δ₀ (ρ / 2)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (half_pos hρ_pos)
  have hδ_le_ρ : δ ≤ ρ := (min_le_right _ _).trans (half_le_self hρ_pos.le)
  exact ⟨ρ, δ, hρ_pos, hρ_lt_ε₁, hρ_le_ε, hδ_pos, hδ_le_ρ, hδ_le_ρ.trans_lt hρ_lt_ε₁, hLρ,
    hF_cont, fun y hy ↦ hδ₀_sub (ball_subset_ball (min_le_left _ _) hy)⟩

private lemma vertical_step_lowerBound_of_radial {n : ℕ} [NeZero n]
    {yStar : EuclideanSpace ℝ (Fin (n - 1))} {zStar ε ρ δ : ℝ} (L_ode : ℝ≥0)
    (hε_pos : 0 < ε) (hWy_sub_ε : ball yStar δ ⊆ closedBall yStar ε)
    (hJz_sub_ε : Ioo (zStar - ρ / 2) (zStar + ρ / 2) ⊆ closedBall zStar ε)
    {c : ℝ → EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)) → ℝ → ℝ}
    (hlip_c : LipschitzOnWith L_ode
      (fun p : ℝ × EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦
        c p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Icc 0 1 ×ˢ closedBall yStar ε ×ˢ closedBall yStar ε ×ˢ closedBall zStar ε))
    (hF_mono : ∀ y ∈ ball yStar δ,
      StrictMonoOn (fun z : ℝ ↦ c 1 yStar y z) (Icc (zStar - ρ / 2) (zStar + ρ / 2)))
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_spec : ∀ x ∈ {x : EuclideanSpace ℝ (Fin n) |
        projInit x ∈ ball yStar δ ∧ coordLast x ∈ Ioo (zStar - ρ / 4) (zStar + ρ / 4)},
      u₀ x ∈ Ioo (zStar - ρ / 2) (zStar + ρ / 2) ∧
        c 1 yStar (projInit x) (u₀ x) = coordLast x)
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hx : x ∈ {x : EuclideanSpace ℝ (Fin n) |
      projInit x ∈ ball yStar δ ∧ coordLast x ∈ Ioo (zStar - ρ / 4) (zStar + ρ / 4)})
    (hxt : x + t • eVec (lastIdx n) ∈ {x : EuclideanSpace ℝ (Fin n) |
      projInit x ∈ ball yStar δ ∧ coordLast x ∈ Ioo (zStar - ρ / 4) (zStar + ρ / 4)})
    (ht : 0 < t) :
    t ≤ (L_ode : ℝ) * (u₀ (x + t • eVec (lastIdx n)) - u₀ x) := by
  have hxt_eq : x + t • eVec (lastIdx n) = joinLast (projInit x) (coordLast x + t) :=
    add_smul_lastIdx_eq_joinLast x t
  have hy : projInit x ∈ ball yStar δ := hx.1
  have hz₁ : u₀ x ∈ Ioo (zStar - ρ / 2) (zStar + ρ / 2) := (hu₀_spec x hx).1
  have hz₂ : u₀ (x + t • eVec (lastIdx n)) ∈ Ioo (zStar - ρ / 2) (zStar + ρ / 2) :=
    (hu₀_spec _ hxt).1
  have hF1 : c 1 yStar (projInit x) (u₀ x) = coordLast x := (hu₀_spec x hx).2
  have hF2 : c 1 yStar (projInit x) (u₀ (x + t • eVec (lastIdx n))) = coordLast x + t := by
    have hspec := (hu₀_spec _ hxt).2
    rw [hxt_eq, projInit_joinLast, coordLast_joinLast, ← hxt_eq] at hspec
    exact hspec
  have hle_z : u₀ x ≤ u₀ (x + t • eVec (lastIdx n)) := by
    by_contra! hgt
    have hF_lt := hF_mono (projInit x) hy (Ioo_subset_Icc_self hz₂)
      (Ioo_subset_Icc_self hz₁) hgt
    dsimp only at hF_lt
    rw [hF1, hF2] at hF_lt
    linarith
  have hdist := hlip_c.dist_le_mul ((1 : ℝ), yStar, projInit x, u₀ (x + t • eVec (lastIdx n)))
    ⟨right_mem_Icc.2 zero_le_one, mem_closedBall_self hε_pos.le,
      hWy_sub_ε hy, hJz_sub_ε hz₂⟩
    ((1 : ℝ), yStar, projInit x, u₀ x)
    ⟨right_mem_Icc.2 zero_le_one, mem_closedBall_self hε_pos.le,
      hWy_sub_ε hy, hJz_sub_ε hz₁⟩
  have h0 : 0 ≤ u₀ (x + t • eVec (lastIdx n)) - u₀ x := sub_nonneg.2 hle_z
  rw [Prod.dist_eq, dist_self, Prod.dist_eq, dist_self, Prod.dist_eq, dist_self,
    Real.dist_eq, Real.dist_eq, abs_of_nonneg h0,
    max_eq_right h0, max_eq_right h0, max_eq_right h0] at hdist
  have hdist_F : c 1 yStar (projInit x) (u₀ (x + t • eVec (lastIdx n))) -
      c 1 yStar (projInit x) (u₀ x) ≤
      (L_ode : ℝ) * (u₀ (x + t • eVec (lastIdx n)) - u₀ x) :=
    (le_abs_self _).trans hdist
  linarith [hF1, hF2, hdist_F]

private lemma exists_isRegularSolutionAround_of_radial_flow {n : ℕ} [NeZero n] {k : ℕ∞}
    {U S : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hSU : S ⊆ U) (hS_last : ∀ x ∈ S, coordLast (g x) ≠ 0)
    (hg_lip : LocallyLipschitzOn U g) (hg0 : ∀ x ∈ U, g x ≠ 0)
    {Uf : Set (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)} (hUf_open : IsOpen Uf)
    {f : EuclideanSpace ℝ (Fin (n - 1)) × ℝ → EuclideanSpace ℝ (Fin (n - 1))}
    (hf_def : f = nikliborcRatioField g)
    (hf_lip : LocallyLipschitzOn Uf f) (hf_cd : ContDiffOn ℝ k f Uf)
    (hf_int : IsNikliborcIntegrable Uf f)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ U) (hlast : coordLast (g xStar) ≠ 0)
    {ε ε₁ ρ δ : ℝ} (L_ode : ℝ≥0)
    (hε_pos : 0 < ε) (hε₁_pos : 0 < ε₁) (hε₁_le : ε₁ ≤ ε) (h1L : 1 ≤ (L_ode : ℝ))
    (hρ_pos : 0 < ρ) (hρ_lt_ε₁ : ρ < ε₁) (hρ_le_ε : ρ ≤ ε)
    (hδ_pos : 0 < δ) (hδ_le_ρ : δ ≤ ρ) (hδ_lt_ε₁ : δ < ε₁)
    (hLρ : (L_ode : ℝ) * (2 * ρ) ≤ 1 / 2)
    (hbox_U : closedBall (projInit xStar) ε ×ˢ closedBall (coordLast xStar) ε ⊆ Uf)
    (hUf_sub : ∀ {y z}, (y, z) ∈ Uf → joinLast y z ∈ S)
    {c : ℝ → EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)) → ℝ → ℝ}
    (hc_sol : ∀ a ∈ closedBall (projInit xStar) ε, ∀ b ∈ closedBall (projInit xStar) ε,
      ∀ z ∈ closedBall (coordLast xStar) ε,
        IsRadialODESolutionOnUnit Uf f a b z (fun t ↦ c t a b z))
    (hlip_c : LipschitzOnWith L_ode
      (fun p : ℝ × EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦
        c p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Icc 0 1 ×ˢ closedBall (projInit xStar) ε ×ˢ closedBall (projInit xStar) ε ×ˢ
        closedBall (coordLast xStar) ε))
    (hc_mono : ∀ a ∈ closedBall (projInit xStar) ε, ∀ b ∈ closedBall (projInit xStar) ε,
      ∀ z₁ ∈ closedBall (coordLast xStar) ε, ∀ z₂ ∈ closedBall (coordLast xStar) ε,
        z₁ < z₂ → ∀ t ∈ Icc (0 : ℝ) 1, c t a b z₁ < c t a b z₂)
    (hc_lower : ∀ a ∈ closedBall (projInit xStar) ε, ∀ b ∈ closedBall (projInit xStar) ε,
      ∀ z₁ ∈ closedBall (coordLast xStar) ε, ∀ z₂ ∈ closedBall (coordLast xStar) ε,
        z₁ ≤ z₂ → (L_ode : ℝ) * ‖b - a‖ ≤ 1 / 2 →
          (1 / 2 : ℝ) * (z₂ - z₁) ≤ c 1 a b z₂ - c 1 a b z₁)
    (hc_cd : ContDiffOn ℝ k
      (fun q : EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦
        c 1 q.1 q.2.1 q.2.2)
      (ball (projInit xStar) ε₁ ×ˢ ball (projInit xStar) ε₁ ×ˢ ball (coordLast xStar) ε₁))
    (hF_cont : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦ c 1 (projInit xStar) q.1 q.2)
      (closedBall (projInit xStar) ε ×ˢ closedBall (coordLast xStar) ε))
    (hsep_raw : ∀ y ∈ ball (projInit xStar) δ,
      c 1 (projInit xStar) y (coordLast xStar - ρ / 2) < coordLast xStar - ρ / 4 ∧
      coordLast xStar + ρ / 4 < c 1 (projInit xStar) y (coordLast xStar + ρ / 2)) :
    ∃ (V : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ),
      IsRegularSolutionAround U g xStar V u ∧ ContDiffOn ℝ k u V ∧
        ∀ c₀ : ℝ, IsEuclideanSubmanifold ((k : ℕ∞ω) + 1) (n - 1) {x ∈ V | u x = c₀} := by
  let yStar : EuclideanSpace ℝ (Fin (n - 1)) := projInit xStar
  let zStar : ℝ := coordLast xStar
  let V' : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | projInit x ∈ ball yStar δ ∧ coordLast x ∈ Ioo (zStar - ρ / 4) (zStar + ρ / 4)}
  have hV'_open : IsOpen V' :=
    (isOpen_ball.preimage continuous_projInit).inter (isOpen_Ioo.preimage continuous_coordLast)
  have hx'V' : xStar ∈ V' :=
    ⟨mem_ball_self hδ_pos, ⟨by linarith [hρ_pos], by linarith [hρ_pos]⟩⟩
  have hV'_conv : Convex ℝ V' := fun a ha b hb s t hs ht hst ↦
    ⟨(convex_ball yStar δ) ha.1 hb.1 hs ht hst,
     (convex_Ioo (zStar - ρ / 4) (zStar + ρ / 4)) ha.2 hb.2 hs ht hst⟩
  have hV'_conn : IsConnected V' := ⟨⟨xStar, hx'V'⟩, hV'_conv.isPreconnected⟩
  have hWy_sub_ρ : ball yStar δ ⊆ ball yStar ρ := ball_subset_ball hδ_le_ρ
  have hWy_sub_ε₁ : ball yStar δ ⊆ ball yStar ε₁ := ball_subset_ball hδ_lt_ε₁.le
  have hWy_sub_ε : ball yStar δ ⊆ closedBall yStar ε :=
    (ball_subset_ball (hδ_le_ρ.trans hρ_le_ε)).trans ball_subset_closedBall
  have hJz_icc_sub_ε₁ : Icc (zStar - ρ / 2) (zStar + ρ / 2) ⊆ ball zStar ε₁ := fun z hz ↦ by
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hz.1, hρ_lt_ε₁], by linarith [hz.2, hρ_lt_ε₁]⟩
  have hJz_icc_sub_ε : Icc (zStar - ρ / 2) (zStar + ρ / 2) ⊆ closedBall zStar ε :=
    hJz_icc_sub_ε₁.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall hε₁_le))
  have hJz_sub_ε₁ : Ioo (zStar - ρ / 2) (zStar + ρ / 2) ⊆ ball zStar ε₁ :=
    Ioo_subset_Icc_self.trans hJz_icc_sub_ε₁
  have hJz_sub_ε : Ioo (zStar - ρ / 2) (zStar + ρ / 2) ⊆ closedBall zStar ε :=
    Ioo_subset_Icc_self.trans hJz_icc_sub_ε
  have hV'_S : V' ⊆ S := fun x hx ↦ by
    have hy : projInit x ∈ closedBall yStar ε := hWy_sub_ε hx.1
    have hz : coordLast x ∈ closedBall zStar ε :=
      hJz_sub_ε ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
    have hmem : joinLast (projInit x) (coordLast x) ∈ S := hUf_sub (hbox_U ⟨hy, hz⟩)
    rwa [joinLast_projInit_coordLast] at hmem
  have hV'_U : V' ⊆ U := hV'_S.trans hSU
  have hF_mono : ∀ y ∈ ball yStar δ,
      StrictMonoOn (fun z : ℝ ↦ c 1 yStar y z) (Icc (zStar - ρ / 2) (zStar + ρ / 2)) :=
    fun y hy z₁ hz₁ z₂ hz₂ hlt ↦ hc_mono yStar (mem_closedBall_self hε_pos.le) y (hWy_sub_ε hy)
      z₁ (hJz_icc_sub_ε hz₁) z₂ (hJz_icc_sub_ε hz₂) hlt 1 (right_mem_Icc.2 zero_le_one)
  have hF_cont_line : ∀ y ∈ ball yStar δ,
      ContinuousOn (fun z : ℝ ↦ c 1 yStar y z) (Icc (zStar - ρ / 2) (zStar + ρ / 2)) :=
    fun y hy ↦ hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun z hz ↦
      ⟨hWy_sub_ε hy, hJz_icc_sub_ε hz⟩
  have hF_lower_Wy : ∀ y ∈ ball yStar δ,
      ∀ z₁ ∈ Ioo (zStar - ρ / 2) (zStar + ρ / 2),
      ∀ z₂ ∈ Ioo (zStar - ρ / 2) (zStar + ρ / 2), z₁ ≤ z₂ →
      (1 / 2 : ℝ) * (z₂ - z₁) ≤ c 1 yStar y z₂ - c 1 yStar y z₁ := by
    intro y hy z₁ hz₁ z₂ hz₂ hle
    have hLy : (L_ode : ℝ) * ‖y - yStar‖ ≤ 1 / 2 := by
      have hdist : ‖y - yStar‖ < ρ := by simpa [dist_eq_norm] using hWy_sub_ρ hy
      calc (L_ode : ℝ) * ‖y - yStar‖ ≤ (L_ode : ℝ) * (2 * ρ) := by gcongr; linarith
        _ ≤ 1 / 2 := hLρ
    exact hc_lower yStar (mem_closedBall_self hε_pos.le) y (hWy_sub_ε hy)
      z₁ (hJz_sub_ε hz₁) z₂ (hJz_sub_ε hz₂) hle hLy
  have hF_lip_y : ∀ y₁ ∈ ball yStar δ, ∀ y₂ ∈ ball yStar δ,
      ∀ z ∈ Ioo (zStar - ρ / 2) (zStar + ρ / 2),
      |c 1 yStar y₁ z - c 1 yStar y₂ z| ≤ (L_ode : ℝ) * ‖y₁ - y₂‖ := by
    intro y₁ hy₁ y₂ hy₂ z hz
    rw [← Real.dist_eq]
    refine (hlip_c.dist_le_mul ((1 : ℝ), yStar, y₁, z)
      ⟨right_mem_Icc.2 zero_le_one, mem_closedBall_self hε_pos.le,
        hWy_sub_ε hy₁, hJz_sub_ε hz⟩
      ((1 : ℝ), yStar, y₂, z)
      ⟨right_mem_Icc.2 zero_le_one, mem_closedBall_self hε_pos.le,
        hWy_sub_ε hy₂, hJz_sub_ε hz⟩).trans_eq ?_
    simp [dist_eq_norm]
  have hF_cd_dom : (k : ℕ∞ω) ≠ 0 →
      ContDiffOn ℝ k (fun q : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦ c 1 yStar q.1 q.2)
        (ball yStar δ ×ˢ Ioo (zStar - ρ / 2) (zStar + ρ / 2)) := fun _ ↦ by
    have hcomp : ContDiffOn ℝ k (fun q : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦
        (yStar, q.1, q.2)) (ball yStar δ ×ˢ Ioo (zStar - ρ / 2) (zStar + ρ / 2)) :=
      contDiffOn_const.prodMk (contDiffOn_fst.prodMk contDiffOn_snd)
    refine hc_cd.comp hcomp ?_
    rintro ⟨y, z⟩ ⟨hy, hz⟩
    exact ⟨mem_ball_self hε₁_pos, hWy_sub_ε₁ hy, hJz_sub_ε₁ hz⟩
  obtain ⟨u₀, hu₀_spec, hu₀_lip, hu₀_cd⟩ :=
    exists_implicit_of_lowerBound_lip_cd (n := n) (k := k) hρ_pos L_ode hF_cont_line
      (fun y hy x_n hx_n ↦ ⟨(hsep_raw y hy).1.trans hx_n.1, hx_n.2.trans (hsep_raw y hy).2⟩)
      hF_mono hF_lower_Wy hF_lip_y hF_cd_dom
  have hlevel_prop : ∀ c₀ : ℝ,
      IsEuclideanSubmanifold ((k : ℕ∞ω) + 1) (n - 1) {x ∈ V' | u₀ x = c₀} ∧
      IsNormalVectorField {x ∈ V' | u₀ x = c₀} g := fun c₀ ↦
    levelSet_submanifold_and_normal_of_radial hUf_open hf_def hf_lip hf_cd hf_int
      hε_pos hρ_pos hρ_le_ε hc_sol hWy_sub_ρ hJz_sub_ε hV'_S hS_last hu₀_spec hF_mono c₀
  have hL_pos : (0 : ℝ) < (L_ode : ℝ) := by linarith
  exact exists_isRegularSolutionAround_of_lastCoord_bound hV'_open hV'_conn hV'_U
    hg_lip hg0 hxStar hx'V' hlast hu₀_lip hu₀_cd hlevel_prop hL_pos
    (fun hx hxt ht ↦ vertical_step_lowerBound_of_radial L_ode hε_pos hWy_sub_ε hJz_sub_ε
      hlip_c hF_mono hu₀_spec hx hxt ht)

/-- Core construction for Theorem 1 (`\label{MAIN}`, `LI4.tex:417-465`) when the last component
`coordLast (g xStar)` is nonzero: builds a `C^k` regular solution `u` on an open box `V ⊆ U`
around `xStar` whose every level set `{x ∈ V | u x = c}` is an `(n - 1)`-dimensional `C^{k+1}`
embedded Euclidean submanifold. -/
theorem exists_isRegularSolutionAround_contDiffOn_lastCoord {n : ℕ} [NeZero n]
    {k : ℕ∞} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LocallyLipschitzOn U g) (hg_cd : ContDiffOn ℝ k g U)
    (hg0 : ∀ x ∈ U, g x ≠ 0) (hg_jac : SatisfiesJacobi U g)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ U)
    (hlast : coordLast (g xStar) ≠ 0) :
    ∃ (V : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ),
      IsRegularSolutionAround U g xStar V u ∧ ContDiffOn ℝ k u V ∧
        ∀ c : ℝ, IsEuclideanSubmanifold ((k : ℕ∞ω) + 1) (n - 1) {x ∈ V | u x = c} := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ U | coordLast (g x) ≠ 0}
  have hS_open : IsOpen S :=
    (continuous_coordLast.comp_continuousOn hg_lip.continuousOn).isOpen_inter_preimage hU
      isOpen_compl_singleton
  let f : EuclideanSpace ℝ (Fin (n - 1)) × ℝ → EuclideanSpace ℝ (Fin (n - 1)) :=
    nikliborcRatioField g
  let Uf : Set (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) := {p | joinLast p.1 p.2 ∈ S}
  have hUf_open : IsOpen Uf := isOpen_setOf_joinLast_mem hS_open
  have hf_lip : LocallyLipschitzOn Uf f :=
    locallyLipschitzOn_nikliborcRatioField (hg_lip.mono (sep_subset U _)) fun _ hx ↦ hx.2
  have hf_cd : ContDiffOn ℝ k f Uf :=
    contDiffOn_nikliborcRatioField (hg_cd.mono (sep_subset U _)) fun _ hx ↦ hx.2
  have hJac_S : SatisfiesJacobi S g := by
    rw [satisfiesJacobi_iff] at hg_jac ⊢
    exact hg_jac.mono fun _ hx hxS ↦ hx hxS.1
  have hf_int : IsNikliborcIntegrable Uf f :=
    (satisfiesJacobi_iff_isNikliborcIntegrable_ratio hS_open (hg_lip.mono (sep_subset U _))
      fun _ hx ↦ hx.2).1 hJac_S
  have hyz_mem : (projInit xStar, coordLast xStar) ∈ Uf := by
    change joinLast (projInit xStar) (coordLast xStar) ∈ S
    rw [joinLast_projInit_coordLast]
    exact ⟨hxStar, hlast⟩
  obtain ⟨ε, L_ode, c, hε_pos, h1L, hbox_U, hc_sol, hlip_c, hc_mono, hc_lower⟩ :=
    exists_paramRadialODE_lipschitzOn hUf_open hf_lip hyz_mem
  obtain ⟨ε₁, hε₁_pos, hε₁_le, hc_cd⟩ :=
    exists_paramRadialODE_contDiffOn hUf_open hf_lip hf_cd hyz_mem hε_pos hc_sol
  obtain ⟨ρ, δ, hρ_pos, hρ_lt_ε₁, hρ_le_ε, hδ_pos, hδ_le_ρ, hδ_lt_ε₁, hLρ, hF_cont, hsep_raw⟩ :=
    exists_radial_box_radii hUf_open hf_lip hε_pos hε₁_pos hε₁_le h1L hbox_U hc_sol hlip_c
  exact exists_isRegularSolutionAround_of_radial_flow (sep_subset U _) (fun _ hx ↦ hx.2)
    hg_lip hg0 hUf_open rfl hf_lip hf_cd hf_int hxStar hlast L_ode hε_pos hε₁_pos hε₁_le h1L
    hρ_pos hρ_lt_ε₁ hρ_le_ε hδ_pos hδ_le_ρ hδ_lt_ε₁ hLρ hbox_U (fun hp ↦ hp) hc_sol hlip_c
    hc_mono hc_lower hc_cd hF_cont hsep_raw

end FrobeniusCore

end TotalDiffEq

end Papers.arxiv_2512_24218
