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
public import Papers.arxiv_2512_24218.JacobiIntegrability
public import Papers.arxiv_2512_24218.NikliborcPDE
public import Papers.arxiv_2512_24218.SubmanifoldDefs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2512_24218.NormalSolutionLemmas

/-!
# Implicit Radial Inversion and Level-Set Manifold Regularity

Implicit inversion and level-set submanifold regularity helpers for Theorem 1 (`\label{MAIN}`,
`LI4.tex` lines 427-465) of Yuhki Hosoya's "An Equivalence Result on the Order of Differentiability
in Frobenius' Theorem" (`arXiv:2512.24218v3`).

## Main declarations

- `TotalDiffEq.exists_implicit_of_lowerBound_lip_cd`: existence, Lipschitz estimate, and `C^k`
  regularity for the implicit inverse `u₀(x) = z` of `F(projInit x, z) = coordLast x` under the
  quantitative lower bound `(1 / 2) * (z₂ - z₁) ≤ F(y, z₂) - F(y, z₁)`.
- `TotalDiffEq.levelSet_submanifold_and_normal_of_radial`: `C^{k+1}` `(n - 1)`-submanifold and
  `g`-orthogonality property of every level set `{x ∈ V' | u₀ x = c₀}` via Nikliborc PDE
  graphs.
- `TotalDiffEq.exists_isRegularSolutionAround_of_lastCoord_bound`: promotion of `u₀` (or `-u₀`)
  from the uniform vertical-step lower bound `t ≤ L_ode * (u₀(x + t e_n) - u₀(x))` to a `C^k`
  regular solution around `xStar`.

## Source correspondence

Read against `LI4.tex` (`arXiv:2512.24218v3`):
- Section 3.4, proof of Theorem 1 (`\label{MAIN}`,
  lines 427-465): implicit inversion, Lipschitz continuity, nondegeneracy, `C^k` solution
  regularity via the inverse function theorem, and `C^{k+1}` level-set manifold regularity via
  Nikliborc PDE graphs.

## Formalization Notes

None.
-/

public section

noncomputable section

open ContinuousLinearMap Filter Function InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff Gradient Manifold NNReal RealInnerProductSpace

namespace Papers.arxiv_2512_24218

namespace TotalDiffEq

section ImplicitInversionHelpers

private lemma norm_projInit_le {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    ‖projInit x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  have hsum : ∑ i : Fin (n - 1), (projInit x i) ^ 2 =
      ∑ i : Fin (n - 1), (x (castInit n i)) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [projInit_apply]
  rw [hsum]
  have hsub : Finset.image (castInit n) (Finset.univ : Finset (Fin (n - 1))) ⊆ Finset.univ :=
    Finset.subset_univ _
  calc ∑ i : Fin (n - 1), (x (castInit n i)) ^ 2
      = ∑ k ∈ Finset.image (castInit n) Finset.univ, (x k) ^ 2 := by
        rw [Finset.sum_image (fun a _ b _ h ↦ castInit_injective n h)]
    _ ≤ ∑ k : Fin n, (x k) ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
        sq_nonneg _

private lemma abs_coordLast_le {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    |coordLast x| ≤ ‖x‖ := by
  simpa [coordLast_def, Real.norm_eq_abs] using PiLp.norm_apply_le x (lastIdx n)

private def lowerTriangularCLE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] ℝ) {c : ℝ} (hc : c ≠ 0) : (E × ℝ) ≃L[ℝ] (E × ℝ) where
  toFun p := (p.1, A p.1 + c * p.2)
  invFun q := (q.1, c⁻¹ * (q.2 - A q.1))
  map_add' p₁ p₂ := by ext <;> simp [map_add]; ring
  map_smul' r p := by ext <;> simp [map_smul, smul_eq_mul]; ring
  left_inv p := by ext <;> simp [inv_mul_cancel_left₀ hc]
  right_inv q := by ext <;> simp [mul_inv_cancel_left₀ hc]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma contDiffAt_implicit_of_lowerBound {m : ℕ} {k : ℕ∞} (hk : (k : ℕ∞ω) ≠ 0)
    {W_y : Set (EuclideanSpace ℝ (Fin m))} (hW_y : IsOpen W_y)
    {J_z J_x : Set ℝ} (hJ_z : IsOpen J_z) (hJ_x : IsOpen J_x)
    {F : EuclideanSpace ℝ (Fin m) × ℝ → ℝ}
    (hF_cd : ContDiffOn ℝ k F (W_y ×ˢ J_z))
    {u_fn : EuclideanSpace ℝ (Fin m) × ℝ → ℝ}
    (hu_maps : ∀ y ∈ W_y, ∀ x_n ∈ J_x, u_fn (y, x_n) ∈ J_z)
    (hu_eq : ∀ y ∈ W_y, ∀ x_n ∈ J_x, F (y, u_fn (y, x_n)) = x_n)
    (hu_uniq : ∀ y ∈ W_y, ∀ z ∈ J_z, F (y, z) ∈ J_x → u_fn (y, F (y, z)) = z)
    (hF_lower : ∀ y ∈ W_y, ∀ z₁ ∈ J_z, ∀ z₂ ∈ J_z, z₁ ≤ z₂ →
      (1 / 2 : ℝ) * (z₂ - z₁) ≤ F (y, z₂) - F (y, z₁)) :
    ContDiffOn ℝ k u_fn (W_y ×ˢ J_x) := by
  rintro ⟨y₀, x₀⟩ hmem
  have hy₀ : y₀ ∈ W_y := hmem.1
  have hx₀ : x₀ ∈ J_x := hmem.2
  let z₀ : ℝ := u_fn (y₀, x₀)
  have hz₀ : z₀ ∈ J_z := hu_maps y₀ hy₀ x₀ hx₀
  have hFz₀ : F (y₀, z₀) = x₀ := hu_eq y₀ hy₀ x₀ hx₀
  let G : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m) × ℝ := fun q ↦ (q.1, F q)
  have hyz₀ : (y₀, z₀) ∈ W_y ×ˢ J_z := ⟨hy₀, hz₀⟩
  have hG_cd : ContDiffAt ℝ k G (y₀, z₀) :=
    contDiffAt_fst.prodMk (hF_cd.contDiffAt ((hW_y.prod hJ_z).mem_nhds hyz₀))
  have hF_diff : DifferentiableAt ℝ F (y₀, z₀) :=
    (hF_cd.contDiffAt ((hW_y.prod hJ_z).mem_nhds hyz₀)).differentiableAt hk
  let DF := fderiv ℝ F (y₀, z₀)
  let A : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
    DF.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) ℝ)
  let c₀ : ℝ := DF (0, 1)
  have hline_F : HasDerivAt (fun t : ℝ ↦ F (y₀, z₀ + t)) c₀ 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ (y₀, z₀ + t))
        ((0 : EuclideanSpace ℝ (Fin m)), (1 : ℝ)) (0 : ℝ) :=
      (hasDerivAt_const (0 : ℝ) y₀).prodMk ((hasDerivAt_id (0 : ℝ)).const_add z₀)
    exact hF_diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hc₀_ge : (1 / 2 : ℝ) ≤ c₀ := by
    have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (F (y₀, z₀ + t) - F (y₀, z₀))) (𝓝[>] 0) (𝓝 c₀) := by
      simpa [smul_eq_mul, add_zero] using hline_F.tendsto_slope_zero_right
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.1 hJ_z z₀ hz₀
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, (1 / 2 : ℝ) ≤ t⁻¹ * (F (y₀, z₀ + t) - F (y₀, z₀)) := by
      filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
      have hz_mem : z₀ + t ∈ J_z := hδ_sub (by simpa [Real.dist_eq, abs_of_pos ht.1] using ht.2)
      have hlb := hF_lower y₀ hy₀ z₀ hz₀ (z₀ + t) hz_mem (by linarith [ht.1])
      rw [add_sub_cancel_left] at hlb
      calc (1 / 2 : ℝ) = t⁻¹ * ((1 / 2 : ℝ) * t) := by field_simp [ht.1.ne']
        _ ≤ t⁻¹ * (F (y₀, z₀ + t) - F (y₀, z₀)) :=
          mul_le_mul_of_nonneg_left hlb (inv_nonneg.2 ht.1.le)
    exact ge_of_tendsto htend hev
  have hc₀_ne : c₀ ≠ 0 := by linarith
  let L := lowerTriangularCLE A hc₀_ne
  have hDF_eq : DF = A.comp (ContinuousLinearMap.fst ℝ _ ℝ) +
      c₀ • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) ℝ := by
    apply ContinuousLinearMap.ext
    rintro ⟨dy, dz⟩
    have hsplit : (dy, dz) =
        ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) ℝ dy + dz • (0, (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hsplit, DF.map_add, DF.map_smul, smul_eq_mul]
    simp [A, c₀, mul_comm]
  have hG_fd : HasFDerivAt G (L : _ →L[ℝ] _) (y₀, z₀) := by
    have hfst := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) ℝ).hasFDerivAt
      (x := (y₀, z₀))
    have hL_eq : (L : (EuclideanSpace ℝ (Fin m) × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin m) × ℝ)) =
        (ContinuousLinearMap.fst ℝ _ ℝ).prod DF := by
      apply ContinuousLinearMap.ext
      rintro ⟨dy, dz⟩
      ext <;> simp [L, lowerTriangularCLE, hDF_eq]
    rw [hL_eq]
    exact hfst.prodMk hF_diff.hasFDerivAt
  have hinv_cd : ContDiffAt ℝ k (hG_cd.localInverse hG_fd hk) (y₀, x₀) := by
    simpa [G, hFz₀] using hG_cd.to_localInverse hG_fd hk
  let H : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m) × ℝ := fun p ↦ (p.1, u_fn p)
  have hleft : ∀ᶠ q in 𝓝 (y₀, z₀), H (G q) = q := by
    have hpre_W : (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦ q.1) ⁻¹' W_y ∈ 𝓝 (y₀, z₀) :=
      (hW_y.preimage continuous_fst).mem_nhds hy₀
    have hpre_J : (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦ q.2) ⁻¹' J_z ∈ 𝓝 (y₀, z₀) :=
      (hJ_z.preimage continuous_snd).mem_nhds hz₀
    have hpre_x : (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦ F q) ⁻¹' J_x ∈ 𝓝 (y₀, z₀) :=
      hF_diff.continuousAt.tendsto.eventually (hJ_x.mem_nhds (by simpa [hFz₀] using hx₀))
    filter_upwards [hpre_W, hpre_J, hpre_x] with q hqW hqJ hqJx
    ext
    · rfl
    · exact hu_uniq q.1 hqW q.2 hqJ hqJx
  have hH_eq : ∀ᶠ p in 𝓝 (y₀, x₀), H p = hG_cd.localInverse hG_fd hk p := by
    have hstrict := hG_cd.hasStrictFDerivAt hG_fd hk
    simpa [G, hFz₀, ContDiffAt.localInverse] using hstrict.localInverse_unique hleft
  have hH_cd : ContDiffAt ℝ k H (y₀, x₀) := hinv_cd.congr_of_eventuallyEq hH_eq
  exact (contDiffAt_snd.comp (y₀, x₀) hH_cd).contDiffWithinAt

end ImplicitInversionHelpers

section ImplicitRadialInversion

/-- Quantitative implicit-function inversion (`LI4.tex` lines 433-464): given `F(y, z)` with
endpoint separation, continuity along `z`, `z`-monotonicity, quantitative vertical lower bound
`(1 / 2) * (z₂ - z₁) ≤ F(y, z₂) - F(y, z₁)`, `y`-Lipschitz estimate `L_ode`, and `C^k` regularity
for `k ≥ 1`, constructs `u₀` solving `F(projInit x, u₀ x) = coordLast x` on the product
neighborhood `{x | projInit x ∈ ball yStar δ ∧ coordLast x ∈ Ioo (zStar - ρ / 4) (zStar + ρ / 4)}`
which is both locally Lipschitz and `C^k`. -/
theorem exists_implicit_of_lowerBound_lip_cd {n : ℕ} [NeZero n] {k : ℕ∞}
    {yStar : EuclideanSpace ℝ (Fin (n - 1))} {zStar δ ρ : ℝ}
    (hρ_pos : 0 < ρ) (L_ode : ℝ≥0)
    {F : EuclideanSpace ℝ (Fin (n - 1)) × ℝ → ℝ}
    (hF_cont : ∀ y ∈ ball yStar δ,
      ContinuousOn (fun z : ℝ ↦ F (y, z)) (Icc (zStar - ρ / 2) (zStar + ρ / 2)))
    (hsep : ∀ y ∈ ball yStar δ, ∀ x_n ∈ Ioo (zStar - ρ / 4) (zStar + ρ / 4),
      F (y, zStar - ρ / 2) < x_n ∧ x_n < F (y, zStar + ρ / 2))
    (hF_mono : ∀ y ∈ ball yStar δ,
      StrictMonoOn (fun z : ℝ ↦ F (y, z)) (Icc (zStar - ρ / 2) (zStar + ρ / 2)))
    (hF_lower : ∀ y ∈ ball yStar δ,
      ∀ z₁ ∈ Ioo (zStar - ρ / 2) (zStar + ρ / 2),
      ∀ z₂ ∈ Ioo (zStar - ρ / 2) (zStar + ρ / 2), z₁ ≤ z₂ →
      (1 / 2 : ℝ) * (z₂ - z₁) ≤ F (y, z₂) - F (y, z₁))
    (hF_lip_y : ∀ y₁ ∈ ball yStar δ, ∀ y₂ ∈ ball yStar δ,
      ∀ z ∈ Ioo (zStar - ρ / 2) (zStar + ρ / 2),
      |F (y₁, z) - F (y₂, z)| ≤ (L_ode : ℝ) * ‖y₁ - y₂‖)
    (hF_cd : (k : ℕ∞ω) ≠ 0 →
      ContDiffOn ℝ k F (ball yStar δ ×ˢ Ioo (zStar - ρ / 2) (zStar + ρ / 2))) :
    ∃ u₀ : EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ x ∈ {x : EuclideanSpace ℝ (Fin n) |
          projInit x ∈ ball yStar δ ∧ coordLast x ∈ Ioo (zStar - ρ / 4) (zStar + ρ / 4)},
        u₀ x ∈ Ioo (zStar - ρ / 2) (zStar + ρ / 2) ∧
          F (projInit x, u₀ x) = coordLast x) ∧
      LocallyLipschitzOn {x : EuclideanSpace ℝ (Fin n) |
        projInit x ∈ ball yStar δ ∧ coordLast x ∈ Ioo (zStar - ρ / 4) (zStar + ρ / 4)} u₀ ∧
      ContDiffOn ℝ k u₀ {x : EuclideanSpace ℝ (Fin n) |
        projInit x ∈ ball yStar δ ∧ coordLast x ∈ Ioo (zStar - ρ / 4) (zStar + ρ / 4)} := by
  classical
  let Wy : Set (EuclideanSpace ℝ (Fin (n - 1))) := ball yStar δ
  let Jz : Set ℝ := Ioo (zStar - ρ / 2) (zStar + ρ / 2)
  let Jx : Set ℝ := Ioo (zStar - ρ / 4) (zStar + ρ / 4)
  let V' : Set (EuclideanSpace ℝ (Fin n)) := {x | projInit x ∈ Wy ∧ coordLast x ∈ Jx}
  have hV'_open : IsOpen V' :=
    (isOpen_ball.preimage continuous_projInit).inter (isOpen_Ioo.preimage continuous_coordLast)
  have hex_u : ∀ x : EuclideanSpace ℝ (Fin n),
      ∃ z : ℝ, x ∈ V' → z ∈ Jz ∧ F (projInit x, z) = coordLast x := by
    intro x
    by_cases hx : x ∈ V'
    · have hb := hsep (projInit x) hx.1 (coordLast x) hx.2
      obtain ⟨z, hz_icc, hz_eq⟩ := intermediate_value_Icc
        (by linarith [hρ_pos] : zStar - ρ / 2 ≤ zStar + ρ / 2) (hF_cont (projInit x) hx.1)
        ⟨hb.1.le, hb.2.le⟩
      have hne1 : z ≠ zStar - ρ / 2 := fun h ↦ by rw [h] at hz_eq; linarith [hb.1]
      have hne2 : z ≠ zStar + ρ / 2 := fun h ↦ by rw [h] at hz_eq; linarith [hb.2]
      exact ⟨z, fun _ ↦ ⟨⟨lt_of_le_of_ne hz_icc.1 hne1.symm, lt_of_le_of_ne hz_icc.2 hne2⟩,
        hz_eq⟩⟩
    · exact ⟨zStar, fun h ↦ absurd h hx⟩
  obtain ⟨u₀, hu₀_spec⟩ : ∃ u₀ : EuclideanSpace ℝ (Fin n) → ℝ,
      ∀ x ∈ V', u₀ x ∈ Jz ∧ F (projInit x, u₀ x) = coordLast x :=
    ⟨fun x ↦ Classical.choose (hex_u x), fun x hx ↦ Classical.choose_spec (hex_u x) hx⟩
  have hu₀_iff : ∀ x ∈ V', ∀ z ∈ Jz, u₀ x = z ↔ F (projInit x, z) = coordLast x := by
    intro x hx z hz
    refine ⟨fun heq ↦ heq ▸ (hu₀_spec x hx).2, fun hFz ↦ ?_⟩
    exact (hF_mono (projInit x) hx.1).injOn (Ioo_subset_Icc_self (hu₀_spec x hx).1)
      (Ioo_subset_Icc_self hz) ((hu₀_spec x hx).2.trans hFz.symm)
  have hu₀_lip_with : LipschitzOnWith (2 + 2 * L_ode) u₀ V' := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro a ha b hb
    let y₁ := projInit a
    let y₂ := projInit b
    let a_n := coordLast a
    let b_n := coordLast b
    let m := joinLast y₂ a_n
    have hmV' : m ∈ V' :=
      ⟨by dsimp only [m]; rw [projInit_joinLast]; exact hb.1,
       by dsimp only [m]; rw [coordLast_joinLast]; exact ha.2⟩
    have hvert : |u₀ m - u₀ b| ≤ 2 * |a_n - b_n| := by
      rcases le_total (u₀ m) (u₀ b) with hle | hle
      · have hlb := hF_lower y₂ hb.1 (u₀ m) (hu₀_spec m hmV').1 (u₀ b) (hu₀_spec b hb).1 hle
        have hF1 : F (y₂, u₀ m) = a_n := by simpa [m] using (hu₀_spec m hmV').2
        have hF2 : F (y₂, u₀ b) = b_n := (hu₀_spec b hb).2
        rw [hF1, hF2] at hlb
        rw [abs_of_nonpos (sub_nonpos.2 hle), neg_sub]
        linarith [le_abs_self (b_n - a_n), abs_sub_comm b_n a_n]
      · have hlb := hF_lower y₂ hb.1 (u₀ b) (hu₀_spec b hb).1 (u₀ m) (hu₀_spec m hmV').1 hle
        have hF1 : F (y₂, u₀ m) = a_n := by simpa [m] using (hu₀_spec m hmV').2
        have hF2 : F (y₂, u₀ b) = b_n := (hu₀_spec b hb).2
        rw [hF1, hF2] at hlb
        rw [abs_of_nonneg (sub_nonneg.2 hle)]
        linarith [le_abs_self (a_n - b_n)]
    have hhoriz : |u₀ a - u₀ m| ≤ 2 * (L_ode : ℝ) * ‖y₁ - y₂‖ := by
      have hF_lip := hF_lip_y y₁ ha.1 y₂ hb.1 (u₀ a) (hu₀_spec a ha).1
      have hFm : F (y₂, u₀ m) = F (y₁, u₀ a) := by
        have h1 : F (y₂, u₀ m) = a_n := by simpa [m] using (hu₀_spec m hmV').2
        have h2 : F (y₁, u₀ a) = a_n := (hu₀_spec a ha).2
        exact h1.trans h2.symm
      rcases le_total (u₀ a) (u₀ m) with hle | hle
      · have hlb := hF_lower y₂ hb.1 (u₀ a) (hu₀_spec a ha).1 (u₀ m) (hu₀_spec m hmV').1 hle
        rw [hFm] at hlb
        rw [abs_of_nonpos (sub_nonpos.2 hle), neg_sub]
        have hle' : F (y₁, u₀ a) - F (y₂, u₀ a) ≤ |F (y₁, u₀ a) - F (y₂, u₀ a)| := le_abs_self _
        linarith
      · have hlb := hF_lower y₂ hb.1 (u₀ m) (hu₀_spec m hmV').1 (u₀ a) (hu₀_spec a ha).1 hle
        rw [hFm] at hlb
        rw [abs_of_nonneg (sub_nonneg.2 hle)]
        have hle' : F (y₂, u₀ a) - F (y₁, u₀ a) ≤ |F (y₁, u₀ a) - F (y₂, u₀ a)| := by
          rw [abs_sub_comm]; exact le_abs_self _
        linarith
    have hnorm_v : |a_n - b_n| ≤ ‖a - b‖ := by
      simpa [a_n, b_n, coordLast_sub] using abs_coordLast_le (a - b)
    have hnorm_h : ‖y₁ - y₂‖ ≤ ‖a - b‖ := by
      simpa [y₁, y₂, projInit_sub] using norm_projInit_le (a - b)
    rw [Real.dist_eq, dist_eq_norm]
    calc |u₀ a - u₀ b| ≤ |u₀ a - u₀ m| + |u₀ m - u₀ b| := abs_sub_le _ _ _
      _ ≤ 2 * (L_ode : ℝ) * ‖y₁ - y₂‖ + 2 * |a_n - b_n| := add_le_add hhoriz hvert
      _ ≤ 2 * (L_ode : ℝ) * ‖a - b‖ + 2 * ‖a - b‖ := by gcongr
      _ = ((2 + 2 * L_ode : ℝ≥0) : ℝ) * ‖a - b‖ := by
          simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat]
          ring
  have hu₀_lip : LocallyLipschitzOn V' u₀ := fun x hx ↦
    ⟨2 + 2 * L_ode, V', nhdsWithin_le_nhds (hV'_open.mem_nhds hx), hu₀_lip_with⟩
  have hu₀_cd : ContDiffOn ℝ k u₀ V' := by
    by_cases hk0 : (k : ℕ∞ω) = 0
    · rw [hk0, contDiffOn_zero]
      exact hu₀_lip.continuousOn
    · let u_fn : EuclideanSpace ℝ (Fin (n - 1)) × ℝ → ℝ := fun q ↦ u₀ (joinLast q.1 q.2)
      have hu_fn_cd : ContDiffOn ℝ k u_fn (Wy ×ˢ Jx) := by
        refine contDiffAt_implicit_of_lowerBound hk0 isOpen_ball isOpen_Ioo isOpen_Ioo (hF_cd hk0)
          ?_ ?_ ?_ hF_lower
        · intro y hy x_n hx_n
          have hmem : joinLast y x_n ∈ V' :=
            ⟨by dsimp only [Wy]; rw [projInit_joinLast]; exact hy,
             by dsimp only [Jx]; rw [coordLast_joinLast]; exact hx_n⟩
          exact (hu₀_spec (joinLast y x_n) hmem).1
        · intro y hy x_n hx_n
          have hmem : joinLast y x_n ∈ V' :=
            ⟨by dsimp only [Wy]; rw [projInit_joinLast]; exact hy,
             by dsimp only [Jx]; rw [coordLast_joinLast]; exact hx_n⟩
          simpa using (hu₀_spec (joinLast y x_n) hmem).2
        · intro y hy z hz hFz
          have hmem : joinLast y (F (y, z)) ∈ V' :=
            ⟨by dsimp only [Wy]; rw [projInit_joinLast]; exact hy,
             by dsimp only [Jx]; rw [coordLast_joinLast]; exact hFz⟩
          exact (hu₀_iff _ hmem z hz).2 (by simp)
      have hmaps : MapsTo (fun x : EuclideanSpace ℝ (Fin n) ↦ (projInit x, coordLast x))
          V' (Wy ×ˢ Jx) := fun _ hx ↦ ⟨hx.1, hx.2⟩
      have hu_eq : ∀ x ∈ V', u₀ x = u_fn (projInit x, coordLast x) := fun x _ ↦ by
        simp [u_fn, joinLast_projInit_coordLast]
      exact (hu_fn_cd.comp (contDiff_projInit.prodMk contDiff_coordLast).contDiffOn hmaps).congr
        hu_eq
  exact ⟨u₀, hu₀_spec, hu₀_lip, hu₀_cd⟩

/-- Level-set `C^{k+1}` `(n - 1)`-submanifold and `g`-orthogonality property (`LI4.tex`
lines 435-437, 462-463) for the implicit radial inverse `u₀` on `V'`, via Nikliborc PDE
graphs `y ↦ (y, c 1 yStar y c₀)`. -/
theorem levelSet_submanifold_and_normal_of_radial {n : ℕ} [NeZero n] {k : ℕ∞}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {Uf : Set (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)} (hUf_open : IsOpen Uf)
    {f : EuclideanSpace ℝ (Fin (n - 1)) × ℝ → EuclideanSpace ℝ (Fin (n - 1))}
    (hf_def : f = nikliborcRatioField g)
    (hf_lip : LocallyLipschitzOn Uf f) (hf_cd : ContDiffOn ℝ k f Uf)
    (hf_int : IsNikliborcIntegrable Uf f)
    {yStar : EuclideanSpace ℝ (Fin (n - 1))} {zStar ε ρ δ : ℝ}
    (hε_pos : 0 < ε) (hρ_pos : 0 < ρ) (hρ_le_ε : ρ ≤ ε)
    {c : ℝ → EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)) → ℝ → ℝ}
    (hc_sol : ∀ a ∈ closedBall yStar ε, ∀ b ∈ closedBall yStar ε, ∀ z ∈ closedBall zStar ε,
      IsRadialODESolutionOnUnit Uf f a b z (fun t ↦ c t a b z))
    (hWy_sub_ρ : ball yStar δ ⊆ ball yStar ρ)
    (hJz_sub_ε : Ioo (zStar - ρ / 2) (zStar + ρ / 2) ⊆ closedBall zStar ε)
    (hV'_S : {x : EuclideanSpace ℝ (Fin n) |
      projInit x ∈ ball yStar δ ∧ coordLast x ∈ Ioo (zStar - ρ / 4) (zStar + ρ / 4)} ⊆ S)
    (hS_last : ∀ x ∈ S, coordLast (g x) ≠ 0)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_spec : ∀ x ∈ {x : EuclideanSpace ℝ (Fin n) |
        projInit x ∈ ball yStar δ ∧ coordLast x ∈ Ioo (zStar - ρ / 4) (zStar + ρ / 4)},
      u₀ x ∈ Ioo (zStar - ρ / 2) (zStar + ρ / 2) ∧
        c 1 yStar (projInit x) (u₀ x) = coordLast x)
    (hu₀_mono : ∀ y ∈ ball yStar δ,
      StrictMonoOn (fun z : ℝ ↦ c 1 yStar y z) (Icc (zStar - ρ / 2) (zStar + ρ / 2)))
    (c₀ : ℝ) :
    IsEuclideanSubmanifold ((k : ℕ∞ω) + 1) (n - 1)
        {x ∈ {x : EuclideanSpace ℝ (Fin n) |
          projInit x ∈ ball yStar δ ∧ coordLast x ∈ Ioo (zStar - ρ / 4) (zStar + ρ / 4)} |
          u₀ x = c₀} ∧
      IsNormalVectorField
        {x ∈ {x : EuclideanSpace ℝ (Fin n) |
          projInit x ∈ ball yStar δ ∧ coordLast x ∈ Ioo (zStar - ρ / 4) (zStar + ρ / 4)} |
          u₀ x = c₀} g := by
  let Wy : Set (EuclideanSpace ℝ (Fin (n - 1))) := ball yStar δ
  let Jz : Set ℝ := Ioo (zStar - ρ / 2) (zStar + ρ / 2)
  let Jx : Set ℝ := Ioo (zStar - ρ / 4) (zStar + ρ / 4)
  let V' : Set (EuclideanSpace ℝ (Fin n)) := {x | projInit x ∈ Wy ∧ coordLast x ∈ Jx}
  let F : EuclideanSpace ℝ (Fin (n - 1)) × ℝ → ℝ := fun q ↦ c 1 yStar q.1 q.2
  have hu₀_iff : ∀ x ∈ V', ∀ z ∈ Jz, u₀ x = z ↔ F (projInit x, z) = coordLast x := by
    intro x hx z hz
    refine ⟨fun heq ↦ heq ▸ (hu₀_spec x hx).2, fun hFz ↦ ?_⟩
    exact (hu₀_mono (projInit x) hx.1).injOn (Ioo_subset_Icc_self (hu₀_spec x hx).1)
      (Ioo_subset_Icc_self hz) ((hu₀_spec x hx).2.trans hFz.symm)
  by_cases hc₀ : c₀ ∈ Jz
  · let E : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun y ↦ F (y, c₀)
    have hode : ∀ y ∈ ball yStar ρ, ∃ γ : ℝ → ℝ,
        IsRadialODESolutionOnUnit Uf f yStar y c₀ γ := fun y hy ↦
      ⟨fun t ↦ c t yStar y c₀, hc_sol yStar (mem_closedBall_self hε_pos.le) y
        (ball_subset_closedBall (ball_subset_ball hρ_le_ε hy)) c₀ (hJz_sub_ε hc₀)⟩
    obtain ⟨uc, huc_pde⟩ := isNikliborcPDESolution_of_forall_exists_isRadialODESolutionOnUnit
      hUf_open hf_lip hf_int isOpen_ball ((convex_ball yStar ρ).starConvex (mem_ball_self hρ_pos))
      hode
    have huc_eq : EqOn uc E (ball yStar ρ) := fun y hy ↦
      eq_one_of_isNikliborcPDESolution hUf_open hf_lip isOpen_ball
        ((convex_ball yStar ρ).starConvex (mem_ball_self hρ_pos)) huc_pde hy
        (hc_sol yStar (mem_closedBall_self hε_pos.le) y
          (ball_subset_closedBall (ball_subset_ball hρ_le_ε hy)) c₀ (hJz_sub_ε hc₀))
    have huc_cd : ContDiffOn ℝ ((k : ℕ∞ω) + 1) uc (ball yStar ρ) :=
      contDiffOn_succ_of_isNikliborcPDESolution_enat hUf_open isOpen_ball huc_pde hf_cd
    have hE_cd : ContDiffOn ℝ ((k : ℕ∞ω) + 1) E Wy :=
      (huc_cd.congr huc_eq.symm).mono hWy_sub_ρ
    have hE_grad : ∀ y ∈ Wy, gradient E y = f (y, E y) := by
      intro y hy
      have hyρ : y ∈ ball yStar ρ := hWy_sub_ρ hy
      have hev : E =ᶠ[𝓝 y] uc :=
        eventually_of_mem (isOpen_ball.mem_nhds hyρ) fun w hw ↦ (huc_eq hw).symm
      have hgrad_eq : gradient E y = gradient uc y := by simp only [gradient, hev.fderiv_eq]
      rw [hgrad_eq, (isNikliborcPDESolution_iff.1 huc_pde).2.2.2 y hyρ, huc_eq hyρ]
    let Wc : Set (EuclideanSpace ℝ (Fin (n - 1))) := {y ∈ Wy | E y ∈ Jx}
    have hWc_open : IsOpen Wc :=
      hE_cd.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_Ioo
    have hEc_cd : ContDiffOn ℝ ((k : ℕ∞ω) + 1) E Wc := hE_cd.mono (sep_subset Wy _)
    have hlevel_eq : {x ∈ V' | u₀ x = c₀} = {joinLast y (E y) | y ∈ Wc} := by
      ext x
      simp only [mem_ofPred_eq]
      constructor
      · rintro ⟨hxV', hux⟩
        have hFx : F (projInit x, c₀) = coordLast x := (hu₀_iff x hxV' c₀ hc₀).1 hux
        refine ⟨projInit x, ⟨hxV'.1, ?_⟩, ?_⟩
        · simpa [E, hFx] using hxV'.2
        · simp [E, hFx]
      · rintro ⟨y, ⟨hyW, hyJx⟩, rfl⟩
        have hmem : joinLast y (E y) ∈ V' := ⟨by simpa using hyW, by simpa using hyJx⟩
        exact ⟨hmem, (hu₀_iff _ hmem c₀ hc₀).2 (by simp [E])⟩
    rw [hlevel_eq]
    have hr1 : (1 : ℕ∞ω) ≤ (k : ℕ∞ω) + 1 := by simp
    refine ⟨isEuclideanSubmanifold_graph_joinLast hr1 hWc_open hEc_cd, ?_⟩
    rintro x ⟨y, hyWc, rfl⟩ v hv
    rw [mem_euclideanTangentSpace_graph_joinLast hr1 hWc_open hEc_cd hyWc] at hv
    have hj_mem : joinLast y (E y) ∈ V' :=
      ⟨by dsimp only [Wy]; rw [projInit_joinLast]; exact hyWc.1,
       by dsimp only [Jx]; rw [coordLast_joinLast]; exact hyWc.2⟩
    have hlast_ne : coordLast (g (joinLast y (E y))) ≠ 0 := hS_last _ (hV'_S hj_mem)
    have hfd_sum : fderiv ℝ E y (projInit v) =
        ∑ i : Fin (n - 1), f (y, E y) i * projInit v i := by
      rw [← inner_gradient_left, hE_grad y hyWc.1, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [RCLike.inner_apply, mul_comm]
    have hsplit_sum : ∑ j : Fin n,
        joinLast (projInit v) (fderiv ℝ E y (projInit v)) j * g (joinLast y (E y)) j =
        (∑ i : Fin (n - 1), projInit v i * g (joinLast y (E y)) (castInit n i)) +
          fderiv ℝ E y (projInit v) * g (joinLast y (E y)) (lastIdx n) := by
      have hinj : Function.Injective (castInit n) := castInit_injective n
      have hpart : (Finset.univ : Finset (Fin n)) =
          insert (lastIdx n) (Finset.image (castInit n) Finset.univ) := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
        exact eq_lastIdx_or_exists_castInit j |>.imp id fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩
      have hnot : lastIdx n ∉
          Finset.image (castInit n) (Finset.univ : Finset (Fin (n - 1))) := by
        simp [castInit_ne_lastIdx]
      rw [hpart, Finset.sum_insert hnot, Finset.sum_image (fun a _ b _ h ↦ hinj h)]
      simp [joinLast_lastIdx, joinLast_castInit, add_comm]
    have hinner_val :
        ⟪g (joinLast y (E y)), joinLast (projInit v) (fderiv ℝ E y (projInit v))⟫ =
        (∑ i : Fin (n - 1), projInit v i * g (joinLast y (E y)) (castInit n i)) +
          fderiv ℝ E y (projInit v) * g (joinLast y (E y)) (lastIdx n) := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial]
      exact hsplit_sum
    rw [hv, hinner_val, hfd_sum, Finset.sum_mul]
    have hsum_cancel :
        ∑ i : Fin (n - 1), f (y, E y) i * projInit v i * g (joinLast y (E y)) (lastIdx n) =
        -(∑ i : Fin (n - 1), projInit v i * g (joinLast y (E y)) (castInit n i)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hlast' : g (joinLast y (E y)) (lastIdx n) ≠ 0 := by
        simpa [coordLast_def] using hlast_ne
      simp only [hf_def, nikliborcRatioField_apply, coordLast_def]
      field_simp [hlast']
    linarith
  · have hemp : {x ∈ V' | u₀ x = c₀} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hx hux
      exact hc₀ (hux ▸ (hu₀_spec x hx).1)
    rw [hemp]
    exact ⟨isEuclideanSubmanifold_empty _ (Nat.sub_le n 1), fun _ h ↦ h.elim⟩

/-- Promotion from the quantitative vertical lower bound `t ≤ L_ode * (u₀(x + t e_n) - u₀(x))` to
a `C^k` regular solution `u` (either `u₀` or `-u₀`) on `V'` around `xStar` with `C^{k+1}` level
sets (`LI4.tex` lines 456-465). -/
theorem exists_isRegularSolutionAround_of_lastCoord_bound {n : ℕ} [NeZero n] {k : ℕ∞}
    {U V' : Set (EuclideanSpace ℝ (Fin n))}
    (hV'_open : IsOpen V') (hV'_conn : IsConnected V') (hV'_U : V' ⊆ U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LocallyLipschitzOn U g) (hg0 : ∀ x ∈ U, g x ≠ 0)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ U) (hx'V' : xStar ∈ V')
    (hlast : coordLast (g xStar) ≠ 0)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_lip : LocallyLipschitzOn V' u₀) (hu₀_cd : ContDiffOn ℝ k u₀ V')
    (hlevel_prop : ∀ c₀ : ℝ,
      IsEuclideanSubmanifold ((k : ℕ∞ω) + 1) (n - 1) {x ∈ V' | u₀ x = c₀} ∧
      IsNormalVectorField {x ∈ V' | u₀ x = c₀} g)
    {L_ode : ℝ} (hL_pos : 0 < L_ode)
    (hlast_step : ∀ {x : EuclideanSpace ℝ (Fin n)} {t : ℝ},
      x ∈ V' → x + t • eVec (lastIdx n) ∈ V' → 0 < t →
        t ≤ L_ode * (u₀ (x + t • eVec (lastIdx n)) - u₀ x)) :
    ∃ (V : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ),
      IsRegularSolutionAround U g xStar V u ∧ ContDiffOn ℝ k u V ∧
        ∀ c : ℝ, IsEuclideanSubmanifold ((k : ℕ∞ω) + 1) (n - 1) {x ∈ V | u x = c} := by
  have hnorm_u₀ : IsNormalSolution U g V' u₀ := by
    refine ⟨hV'_open, hV'_U, hu₀_lip, fun c₀ ↦ ?_, fun c₀ ↦ (hlevel_prop c₀).2, ?_, ?_⟩
    · exact (hlevel_prop c₀).1.mono_regularity (by simp)
    · intro x hx
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hV'_open x hx
      constructor
      · intro hmax
        rw [IsLocalMaxOn, IsMaxFilter, nhdsWithin_eq_nhds.2 (hV'_open.mem_nhds hx)] at hmax
        obtain ⟨ρ₁, hρ₁, hρ₁_le⟩ := Metric.eventually_nhds_iff.1 hmax
        let t : ℝ := min (r / 2) (ρ₁ / 2)
        have ht_pos : 0 < t := lt_min (half_pos hr) (half_pos hρ₁)
        have ht_V' : x + t • eVec (lastIdx n) ∈ V' := hball <| by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eVec, mul_one,
            Real.norm_eq_abs, abs_of_pos ht_pos]
          exact (min_le_left _ _).trans_lt (half_lt_self hr)
        have hlb := hlast_step hx ht_V' ht_pos
        have hle_max : u₀ (x + t • eVec (lastIdx n)) ≤ u₀ x := hρ₁_le <| by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eVec, mul_one, Real.norm_eq_abs,
            abs_of_pos ht_pos]
          exact (min_le_right _ _).trans_lt (half_lt_self hρ₁)
        nlinarith
      · intro hmin
        rw [IsLocalMinOn, IsMinFilter, nhdsWithin_eq_nhds.2 (hV'_open.mem_nhds hx)] at hmin
        obtain ⟨ρ₁, hρ₁, hρ₁_le⟩ := Metric.eventually_nhds_iff.1 hmin
        let t : ℝ := min (r / 2) (ρ₁ / 2)
        have ht_pos : 0 < t := lt_min (half_pos hr) (half_pos hρ₁)
        have ht_V' : x + (-t) • eVec (lastIdx n) ∈ V' := hball <| by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eVec, mul_one,
            Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
          exact (min_le_left _ _).trans_lt (half_lt_self hr)
        have hback : (x + (-t) • eVec (lastIdx n)) + t • eVec (lastIdx n) = x := by
          rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]
        have hlb := hlast_step ht_V' (hback.symm ▸ hx) ht_pos
        rw [hback] at hlb
        have hle_min : u₀ x ≤ u₀ (x + (-t) • eVec (lastIdx n)) := hρ₁_le <| by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eVec, mul_one, Real.norm_eq_abs,
            abs_neg, abs_of_pos ht_pos]
          exact (min_le_right _ _).trans_lt (half_lt_self hρ₁)
        nlinarith
    · intro x hx hdiff
      have hline : HasDerivAt (fun t : ℝ ↦ u₀ (x + t • eVec (lastIdx n)))
          (fderiv ℝ u₀ x (eVec (lastIdx n))) 0 :=
        hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0
          (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (eVec (lastIdx n))).const_add x)
          (by simp)
      have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (u₀ (x + t • eVec (lastIdx n)) - u₀ x))
          (𝓝[>] 0) (𝓝 (fderiv ℝ u₀ x (eVec (lastIdx n)))) := by
        simpa [smul_eq_mul, add_zero] using hline.tendsto_slope_zero_right
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hV'_open x hx
      have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
          L_ode⁻¹ ≤ t⁻¹ * (u₀ (x + t • eVec (lastIdx n)) - u₀ x) := by
        filter_upwards [Ioo_mem_nhdsGT hr] with t ht
        have ht_V' : x + t • eVec (lastIdx n) ∈ V' := hball <| by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eVec, mul_one,
            Real.norm_eq_abs, abs_of_pos ht.1]
          exact ht.2
        have hlb := hlast_step hx ht_V' ht.1
        have hinv : L_ode⁻¹ * t ≤ u₀ (x + t • eVec (lastIdx n)) - u₀ x := by
          rw [inv_mul_eq_div, div_le_iff₀ hL_pos]
          linarith
        calc L_ode⁻¹ = t⁻¹ * (L_ode⁻¹ * t) := by field_simp [ht.1.ne']
          _ ≤ t⁻¹ * (u₀ (x + t • eVec (lastIdx n)) - u₀ x) :=
            mul_le_mul_of_nonneg_left hinv (inv_nonneg.2 ht.1.le)
      have hge : L_ode⁻¹ ≤ fderiv ℝ u₀ x (eVec (lastIdx n)) := ge_of_tendsto htend hev
      intro h0
      have hfd0 : fderiv ℝ u₀ x (eVec (lastIdx n)) = 0 := by
        rw [← gradient_apply_eq_fderiv_eVec, h0, PiLp.zero_apply]
      linarith [inv_pos.2 hL_pos]
  obtain ⟨rStar, hrStar, hballStar⟩ := Metric.isOpen_iff.1 hV'_open xStar hx'V'
  have hmono_line : StrictMonoOn (fun t : ℝ ↦ u₀ (xStar + t • eVec (lastIdx n)))
      (Ioo (-rStar) rStar) := by
    intro t₁ ht₁ t₂ ht₂ hlt
    have hm₁ : xStar + t₁ • eVec (lastIdx n) ∈ V' := hballStar <| by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eVec, mul_one,
        Real.norm_eq_abs]
      exact abs_lt.2 ht₁
    have hm₂ : xStar + t₂ • eVec (lastIdx n) ∈ V' := hballStar <| by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eVec, mul_one,
        Real.norm_eq_abs]
      exact abs_lt.2 ht₂
    have hstep : (xStar + t₁ • eVec (lastIdx n)) + (t₂ - t₁) • eVec (lastIdx n) =
        xStar + t₂ • eVec (lastIdx n) := by
      rw [add_assoc, ← add_smul, add_sub_cancel]
    have hlb := hlast_step hm₁ (hstep.symm ▸ hm₂) (sub_pos.2 hlt)
    rw [hstep] at hlb
    nlinarith
  have hg_self_pos : 0 < ⟪g xStar, g xStar⟫ := real_inner_self_pos.2 (hg0 xStar hxStar)
  rcases lt_or_gt_of_ne hlast with hneg | hpos
  · have hsign : 0 < ⟪g xStar, -eVec (lastIdx n)⟫ * ⟪g xStar, g xStar⟫ := by
      have h1 : 0 < ⟪g xStar, -eVec (lastIdx n)⟫ := by
        rw [inner_neg_right, inner_eVec_right, ← coordLast_def]
        exact neg_pos.2 hneg
      exact mul_pos h1 hg_self_pos
    have hmono_neg : StrictMonoOn (fun t : ℝ ↦ (-u₀) (xStar + t • (-eVec (lastIdx n))))
        (Ioo (-rStar) rStar) := by
      intro t₁ ht₁ t₂ ht₂ hlt
      have hm := hmono_line ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩
        ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩ (neg_lt_neg hlt)
      simpa [neg_smul] using neg_lt_neg hm
    have hv_ne : ⟪g xStar, -eVec (lastIdx n)⟫ ≠ 0 := by
      rw [inner_neg_right, inner_eVec_right, ← coordLast_def]
      exact neg_ne_zero.2 hlast
    obtain ⟨δg, hδg, hmono_g⟩ := (strictMonoOn_Ioo_iff_same_sign hg_lip hnorm_u₀.neg hx'V'
      hv_ne hg_self_pos.ne' hrStar hmono_neg).1 hsign
    have hreg : IsRegularSolution U g V' (-u₀) :=
      isRegularSolution_of_exists_strictMonoOn_along_field hg_lip hg0 hnorm_u₀.neg hV'_conn
        ⟨xStar, hx'V', δg, hδg, hmono_g⟩
    refine ⟨V', -u₀, ⟨hx'V', hreg⟩, hu₀_cd.neg, fun c₀ ↦ ?_⟩
    have hset : {x ∈ V' | (-u₀) x = c₀} = {x ∈ V' | u₀ x = -c₀} := by
      ext x
      simp only [mem_ofPred_eq, Pi.neg_apply, neg_eq_iff_eq_neg]
    rw [hset]
    exact (hlevel_prop (-c₀)).1
  · have hsign : 0 < ⟪g xStar, eVec (lastIdx n)⟫ * ⟪g xStar, g xStar⟫ := by
      have h1 : 0 < ⟪g xStar, eVec (lastIdx n)⟫ := by
        rw [inner_eVec_right, ← coordLast_def]
        exact hpos
      exact mul_pos h1 hg_self_pos
    have hv_ne : ⟪g xStar, eVec (lastIdx n)⟫ ≠ 0 := by
      rw [inner_eVec_right, ← coordLast_def]
      exact hpos.ne'
    obtain ⟨δg, hδg, hmono_g⟩ := (strictMonoOn_Ioo_iff_same_sign hg_lip hnorm_u₀ hx'V'
      hv_ne hg_self_pos.ne' hrStar hmono_line).1 hsign
    have hreg : IsRegularSolution U g V' u₀ :=
      isRegularSolution_of_exists_strictMonoOn_along_field hg_lip hg0 hnorm_u₀ hV'_conn
        ⟨xStar, hx'V', δg, hδg, hmono_g⟩
    exact ⟨V', u₀, ⟨hx'V', hreg⟩, hu₀_cd, fun c₀ ↦ (hlevel_prop c₀).1⟩

end ImplicitRadialInversion

end TotalDiffEq

end Papers.arxiv_2512_24218
