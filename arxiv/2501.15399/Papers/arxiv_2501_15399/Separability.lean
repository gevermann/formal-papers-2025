module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Van-Bong Nguyen, Huu-Quang Nguyen, "A new
   separable property of the joint numerical range of quadratic functions and its applications
   to the Smallest Enclosing Ball Problem", arXiv:2501.15399, https://arxiv.org/abs/2501.15399.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15399.Convexity
public import Papers.arxiv_2501_15399.QuadGraph

import PaperLib.Optimization.Conic.Duality
import PaperLib.Optimization.Conic.SProcedure
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Order.IntermediateValue

/-!
# Separable Property of the Joint Numerical Range and Extended $\mathcal{S}$-Lemma

This module proves the convexity and hyperplane-separability properties of the secant hull
`secantHull (jointQuadRange a θ aᵢ θᵢ)` when either the shifted centers `{aᵢ i - a | i : Fin m}`
span a proper subspace of `EuclideanSpace ℝ (Fin n)` (`finrank < n`) or they form a basis of
`EuclideanSpace ℝ (Fin n)` (`finrank = n ∧ m = n`), and deduces the extended $\mathcal{S}$-lemma
under Slater strict feasibility (`arXiv:2501.15399`, Section 3):

1. **Convexity of the secant hull**: `convex_secantHull_jointQuadRange` proves that
   `secantHull (jointQuadRange a θ aᵢ θᵢ)` is convex whenever `finrank < n` or `finrank = n ∧ m = n`
   (even in the full-rank square case `finrank = n = m` where `jointQuadRange a θ aᵢ θᵢ` itself
   fails to be convex).
2. **Orthant disjointness transfer**: `disjoint_secantHull_jointQuadRange_negLeadOrthant` shows
   that if `jointQuadRange a θ aᵢ θᵢ` is disjoint from `negLeadOrthant m`, then so is its secant
   hull `secantHull (jointQuadRange a θ aᵢ θᵢ)`.
3. **Extended $\mathcal{S}$-lemma**: `extended_sLemma` and `extended_sLemma_forall` establish exact
   nonnegative Lagrangian multiplier equivalence for quadratic implications `unitQuad (aᵢ i) (θᵢ i)
   x ≤ 0 → unitQuad a θ x ≤ 0` under Slater strict feasibility when `finrank < n` or
   `finrank = n ∧ m = n`.

## Main declarations

- `Papers.arxiv_2501_15399.convex_secantHull_jointQuadRange`.
- `Papers.arxiv_2501_15399.disjoint_secantHull_jointQuadRange_negLeadOrthant`.
- `Papers.arxiv_2501_15399.extended_sLemma`,
  `Papers.arxiv_2501_15399.extended_sLemma_forall`.
- `Papers.arxiv_2501_15399.convex_secantHull_jointQuadRange_fin_two_example`.
- `Papers.arxiv_2501_15399.exists_extended_sLemma_sum_up_to_dim_counterexample`.

## Source correspondence

Results from Section 3 of `arXiv:2501.15399`:
- Theorem 2: `convex_secantHull_jointQuadRange` (part (i)) and
  `disjoint_secantHull_jointQuadRange_negLeadOrthant` (part (ii)).
- Corollary 1: `extended_sLemma`, `extended_sLemma_forall`.

## Formalization Notes

In display `\eqref{B3b}` of Corollary 1 (`\label{thm2}`, `BongArxiv.tex` line 527), the upper
limit of summation is printed as `\sum_{i=1}^n \mu_i g_i(x)` instead of
`\sum_{i=1}^m \mu_i g_i(x)` (even though `i = 1, 2, \ldots, m` is stated on line 525 and used in
the proof on line 550). When `n < m`, truncating the sum at `n` omits constraints `n + 1, \dots, m`
and invalidates the equivalence (see `exists_extended_sLemma_sum_up_to_dim_counterexample`).
`extended_sLemma` and `extended_sLemma_forall` formalize the intended summation over `i : Fin m`.
-/

@[expose] public section

noncomputable section

open Set
open scoped InnerProductSpace Matrix MatrixOrder Pointwise

namespace Papers.arxiv_2501_15399

section SecantHullSeparability

private lemma exists_affineEquiv_fullRank {n : ℕ} [NeZero n]
    (a : EuclideanSpace ℝ (Fin n)) (θ : ℝ)
    (aᵢ : Fin n → EuclideanSpace ℝ (Fin n)) (θᵢ : Fin n → ℝ)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin n ↦ aᵢ i - a)) = n) :
    ∃ (H : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n) × ℝ)
      (B : Matrix (Fin n) (Fin n) ℝ) (a_bar : EuclideanSpace ℝ (Fin n)) (θ_bar : ℝ),
      B.PosSemidef ∧
      0 < ⟪(WithLp.equiv 2 (Fin n → ℝ)).symm (fun _ ↦ 1),
        B.toEuclideanLin ((WithLp.equiv 2 (Fin n → ℝ)).symm (fun _ ↦ 1))⟫_ℝ ∧
      (∀ z : EuclideanSpace ℝ (Fin (n + 1)),
        H z = ((WithLp.equiv 2 (Fin n → ℝ)).symm (fun i ↦ z i.succ + z 0), -z 0)) ∧
      H '' jointQuadRange a θ aᵢ θᵢ = fnGraph (quadForm B a_bar θ_bar) ∧
      H '' secantHull (jointQuadRange a θ aᵢ θᵢ) = fnEpigraph (quadForm B a_bar θ_bar) := by
  let E := EuclideanSpace ℝ (Fin n)
  let v : Fin n → E := fun i ↦ aᵢ i - a
  let W : Submodule ℝ E := Submodule.span ℝ (Set.range v)
  have hW_top : W = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_euclideanSpace_fin]
    exact hrank
  let T : E →ₗ[ℝ] E :=
    { toFun := fun x ↦ (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i ↦ -2 * ⟪v i, x⟫_ℝ)
      map_add' := fun x y ↦ by
        ext i
        change -2 * ⟪v i, x + y⟫_ℝ = -2 * ⟪v i, x⟫_ℝ + -2 * ⟪v i, y⟫_ℝ
        rw [inner_add_right]
        ring
      map_smul' := fun c x ↦ by
        ext i
        change -2 * ⟪v i, c • x⟫_ℝ = c * (-2 * ⟪v i, x⟫_ℝ)
        rw [real_inner_smul_right]
        ring }
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx_orth : x ∈ Wᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      induction hw using Submodule.span_induction with
      | mem _ hmem =>
        obtain ⟨i, rfl⟩ := hmem
        have hi : (T x) i = 0 := by rw [hx]; rfl
        change -2 * ⟪v i, x⟫_ℝ = 0 at hi
        linarith
      | zero => simp
      | add u₁ u₂ _ _ hu₁ hu₂ => simp [inner_add_left, hu₁, hu₂]
      | smul c u₁ _ hu₁ => simp [real_inner_smul_left, hu₁]
    have hx_self : ⟪x, x⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal W x).mp hx_orth x (hW_top ▸ Submodule.mem_top)
    exact inner_self_eq_zero.mp hx_self
  let Teq : E ≃ₗ[ℝ] E := LinearEquiv.ofInjectiveEndo T hT_inj
  have hTeq_apply : ∀ (x : E) (i : Fin n), (Teq x) i = -2 * ⟪aᵢ i - a, x⟫_ℝ := by
    intro x i
    change (T x) i = -2 * ⟪v i, x⟫_ℝ
    rfl
  let H_lin : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗ[ℝ] E × ℝ :=
    { toFun := fun z ↦ ((WithLp.equiv 2 (Fin n → ℝ)).symm (fun i ↦ z i.succ + z 0), -z 0)
      invFun := fun p ↦ consEuclidean (-p.2) (fun i ↦ p.1 i + p.2)
      left_inv := fun z ↦ by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j
          simp
      right_inv := fun ⟨y, w⟩ ↦ by
        refine Prod.ext ?_ ?_
        · ext i
          simp
        · simp
      map_add' := fun z₁ z₂ ↦ by
        refine Prod.ext ?_ ?_
        · ext i
          change z₁ i.succ + z₂ i.succ + (z₁ 0 + z₂ 0) =
            (z₁ i.succ + z₁ 0) + (z₂ i.succ + z₂ 0)
          ring
        · change -(z₁ 0 + z₂ 0) = -z₁ 0 + -z₂ 0
          ring
      map_smul' := fun c z ↦ by
        refine Prod.ext ?_ ?_
        · ext i
          change c * z i.succ + c * z 0 = c * (z i.succ + z 0)
          ring
        · change -(c * z 0) = c * -z 0
          ring }
  let H : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃ[ℝ] E × ℝ := H_lin.toAffineEquiv
  let bE : Module.Basis (Fin n) ℝ E := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let M : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix bE bE Teq.symm.toLinearMap
  have hM_lin : M.toEuclideanLin = Teq.symm.toLinearMap := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.toLin_toMatrix bE bE Teq.symm.toLinearMap
  let B : Matrix (Fin n) (Fin n) ℝ := Mᵀ * M
  have hB_psd : B.PosSemidef := by
    simpa only [B, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self M
  have hB_quad : ∀ y : E, ⟪y, B.toEuclideanLin y⟫_ℝ = ‖Teq.symm y‖ ^ 2 := by
    intro y
    rw [Matrix.inner_transpose_mul_self_toEuclideanLin M y, hM_lin]
    rfl
  let onesVec : E := (WithLp.equiv 2 (Fin n → ℝ)).symm (fun _ ↦ 1)
  have hones_pos : 0 < ⟪onesVec, B.toEuclideanLin onesVec⟫_ℝ := by
    rw [hB_quad]
    have hne1 : onesVec ≠ 0 := by
      intro h0
      have hcoord : onesVec ⟨0, NeZero.pos n⟩ = 0 := by rw [h0]; rfl
      simp [onesVec] at hcoord
    have hne2 : Teq.symm onesVec ≠ 0 :=
      fun h0 ↦ hne1 (Teq.symm.injective (h0.trans (map_zero Teq.symm).symm))
    exact sq_pos_of_pos (norm_pos_iff.mpr hne2)
  have hB_ne : B ≠ 0 := by
    intro h0
    rw [h0, map_zero, LinearMap.zero_apply, inner_zero_right] at hones_pos
    exact lt_irrefl 0 hones_pos
  let θ_hat : E := (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i ↦ θᵢ i - θ)
  let x₀ : E := Teq.symm θ_hat
  let a_bar : E := Mᵀ.toEuclideanLin (x₀ + a)
  let θ_bar : ℝ := ‖x₀‖ ^ 2 + 2 * ⟪a, x₀⟫_ℝ + θ
  have hH_quadMap : ∀ x : E,
      H (jointQuadMap a θ aᵢ θᵢ x) =
        (Teq x + θ_hat, quadForm B a_bar θ_bar (Teq x + θ_hat)) := by
    intro x
    refine Prod.ext ?_ ?_
    · ext i
      change unitQuad (aᵢ i) (θᵢ i) x + (-unitQuad a θ x) = (Teq x) i + (θᵢ i - θ)
      rw [hTeq_apply x i, unitQuad_apply, unitQuad_apply, inner_sub_left]
      ring
    · change -(-unitQuad a θ x) =
        ⟪Teq x + θ_hat, B.toEuclideanLin (Teq x + θ_hat)⟫_ℝ -
          2 * ⟪a_bar, Teq x + θ_hat⟫_ℝ + θ_bar
      let y : E := Teq x + θ_hat
      have hy_symm : Teq.symm y = x + x₀ := by
        simp only [y, map_add, LinearEquiv.symm_apply_apply, x₀]
      have hquad_y : ⟪y, B.toEuclideanLin y⟫_ℝ = ‖x‖ ^ 2 + 2 * ⟪x, x₀⟫_ℝ + ‖x₀‖ ^ 2 := by
        rw [hB_quad y, hy_symm, norm_add_sq_real]
      have hlin_y : ⟪a_bar, y⟫_ℝ = ⟪x₀, x⟫_ℝ + ‖x₀‖ ^ 2 + ⟪a, x⟫_ℝ + ⟪a, x₀⟫_ℝ := by
        dsimp [a_bar]
        rw [← Matrix.inner_toEuclideanLin_eq_inner_transpose M (x₀ + a) y, hM_lin]
        change ⟪x₀ + a, Teq.symm y⟫_ℝ = _
        rw [hy_symm, inner_add_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq]
        ring
      rw [hquad_y, hlin_y, unitQuad_apply, real_inner_comm x x₀]
      dsimp [θ_bar]
      ring
  have hgraph : H '' jointQuadRange a θ aᵢ θᵢ = fnGraph (quadForm B a_bar θ_bar) := by
    ext ⟨y, w⟩
    simp only [Set.mem_image, mem_jointQuadRange_iff, mem_fnGraph_iff]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, hxy⟩
      rw [hH_quadMap x] at hxy
      rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
      rfl
    · intro hw
      let x : E := Teq.symm (y - θ_hat)
      have hx_eq : Teq x + θ_hat = y := by
        simp only [x, Teq.apply_symm_apply, sub_add_cancel]
      refine ⟨jointQuadMap a θ aᵢ θᵢ x, ⟨x, rfl⟩, ?_⟩
      rw [hH_quadMap x, hx_eq, hw]
  have hepi :
      H '' secantHull (jointQuadRange a θ aᵢ θᵢ) = fnEpigraph (quadForm B a_bar θ_bar) := by
    calc
      H '' secantHull (jointQuadRange a θ aᵢ θᵢ)
          = secantHull (H '' jointQuadRange a θ aᵢ θᵢ) :=
              image_secantHull_of_affineMap H.toAffineMap (jointQuadRange a θ aᵢ θᵢ)
      _ = secantHull (fnGraph (quadForm B a_bar θ_bar)) := by rw [hgraph]
      _ = fnEpigraph (quadForm B a_bar θ_bar) :=
              secantHull_quadForm_graph_eq_epigraph hB_psd hB_ne a_bar θ_bar
  exact ⟨H, B, a_bar, θ_bar, hB_psd, hones_pos, fun _ ↦ rfl, hgraph, hepi⟩

private lemma jointQuadRange_eq_singleton_of_zero {m : ℕ}
    (a : EuclideanSpace ℝ (Fin 0)) (θ : ℝ)
    (aᵢ : Fin m → EuclideanSpace ℝ (Fin 0)) (θᵢ : Fin m → ℝ) :
    jointQuadRange a θ aᵢ θᵢ = {jointQuadMap a θ aᵢ θᵢ 0} := by
  ext z
  simp only [mem_jointQuadRange_iff, mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl⟩
    rw [Subsingleton.elim x 0]
  · rintro rfl
    exact ⟨0, rfl⟩

/-- When the shifted centers `{aᵢ i - a | i : Fin m}` either span a proper subspace of
`EuclideanSpace ℝ (Fin n)` (`finrank < n`) or form a basis (`finrank = n ∧ m = n`), the secant
hull `secantHull (jointQuadRange a θ aᵢ θᵢ)` is convex. -/
theorem convex_secantHull_jointQuadRange {n m : ℕ} (a : EuclideanSpace ℝ (Fin n)) (θ : ℝ)
    (aᵢ : Fin m → EuclideanSpace ℝ (Fin n)) (θᵢ : Fin m → ℝ)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin m ↦ aᵢ i - a)) < n ∨
      (Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin m ↦ aᵢ i - a)) = n ∧ m = n)) :
    Convex ℝ (secantHull (jointQuadRange a θ aᵢ θᵢ)) := by
  by_cases hn : n = 0
  · subst hn
    have hconv : Convex ℝ (jointQuadRange a θ aᵢ θᵢ) := by
      rw [jointQuadRange_eq_singleton_of_zero]
      exact convex_singleton _
    rw [(secantHull_eq_self_iff _).mpr hconv]
    exact hconv
  · have : NeZero n := ⟨hn⟩
    rcases hrank with hlt | ⟨heq, hmn⟩
    · have hconv : Convex ℝ (jointQuadRange a θ aᵢ θᵢ) :=
        (convex_jointQuadRange_iff_lt a θ aᵢ θᵢ).mpr hlt
      rw [(secantHull_eq_self_iff _).mpr hconv]
      exact hconv
    · subst m
      obtain ⟨H, B, a_bar, θ_bar, hB_psd, -, -, -, hepi⟩ :=
        exists_affineEquiv_fullRank a θ aᵢ θᵢ heq
      have hsec : secantHull (jointQuadRange a θ aᵢ θᵢ) =
          H.symm '' fnEpigraph (quadForm B a_bar θ_bar) := by
        rw [← hepi]
        exact (Equiv.symm_image_image H.toEquiv _).symm
      rw [hsec]
      exact (convex_fnEpigraph_quadForm hB_psd a_bar θ_bar).affine_image H.symm.toAffineMap

/-- When the shifted centers `{aᵢ i - a | i : Fin m}` satisfy `finrank < n` or
`finrank = n ∧ m = n`, disjointness of `jointQuadRange a θ aᵢ θᵢ` from `negLeadOrthant m`
transfers to its secant hull `secantHull (jointQuadRange a θ aᵢ θᵢ)`. -/
theorem disjoint_secantHull_jointQuadRange_negLeadOrthant {n m : ℕ}
    (a : EuclideanSpace ℝ (Fin n)) (θ : ℝ)
    (aᵢ : Fin m → EuclideanSpace ℝ (Fin n)) (θᵢ : Fin m → ℝ)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin m ↦ aᵢ i - a)) < n ∨
      (Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin m ↦ aᵢ i - a)) = n ∧ m = n))
    (hdisj : Disjoint (jointQuadRange a θ aᵢ θᵢ) (negLeadOrthant m)) :
    Disjoint (secantHull (jointQuadRange a θ aᵢ θᵢ)) (negLeadOrthant m) := by
  by_cases hn : n = 0
  · subst hn
    have hconv : Convex ℝ (jointQuadRange a θ aᵢ θᵢ) := by
      rw [jointQuadRange_eq_singleton_of_zero]
      exact convex_singleton _
    rwa [(secantHull_eq_self_iff _).mpr hconv]
  · have : NeZero n := ⟨hn⟩
    rcases hrank with hlt | ⟨heq, hmn⟩
    · have hconv : Convex ℝ (jointQuadRange a θ aᵢ θᵢ) :=
        (convex_jointQuadRange_iff_lt a θ aᵢ θᵢ).mpr hlt
      rwa [(secantHull_eq_self_iff _).mpr hconv]
    · subst m
      obtain ⟨H, B, a_bar, θ_bar, -, hones_pos, hH_apply, hgraph, hepi⟩ :=
        exists_affineEquiv_fullRank a θ aᵢ θᵢ heq
      rw [Set.disjoint_left]
      intro ω hω_sec hω_orth
      have hHω_epi : H ω ∈ fnEpigraph (quadForm B a_bar θ_bar) := by
        rw [← hepi]
        exact ⟨ω, hω_sec, rfl⟩
      let onesVec : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm (fun _ ↦ 1)
      let y_bar : EuclideanSpace ℝ (Fin n) := (H ω).1
      have hHω_snd : (H ω).2 = -ω 0 := by rw [hH_apply]
      have hle0 : quadForm B a_bar θ_bar y_bar + ω 0 ≤ 0 := by
        rw [mem_fnEpigraph_iff, hHω_snd] at hHω_epi
        linarith
      let ω_t : ℝ → EuclideanSpace ℝ (Fin (n + 1)) :=
        fun t ↦ consEuclidean (ω 0 + t) (fun i ↦ ω i.succ)
      have hω_t_orth : ∀ t : ℝ, t ≤ 0 → ω_t t ∈ negLeadOrthant n := by
        intro t ht
        rw [mem_negLeadOrthant_iff] at hω_orth ⊢
        refine ⟨?_, fun i ↦ ?_⟩
        · simp only [ω_t, consEuclidean_zero]
          linarith [hω_orth.1]
        · simp only [ω_t, consEuclidean_succ]
          exact hω_orth.2 i
      have hHω_t : ∀ t : ℝ, H (ω_t t) = (y_bar + t • onesVec, -ω 0 - t) := by
        intro t
        rw [hH_apply]
        refine Prod.ext ?_ ?_
        · ext i
          have hy_bar :
              y_bar = (WithLp.equiv 2 (Fin n → ℝ)).symm (fun j ↦ ω j.succ + ω 0) := by
            simp [y_bar, hH_apply]
          rw [hy_bar]
          change ω i.succ + (ω 0 + t) = (ω i.succ + ω 0) + t * 1
          ring
        · change -(ω 0 + t) = -ω 0 - t
          ring
      let φ : ℝ → ℝ := fun t ↦ quadForm B a_bar θ_bar (y_bar + t • onesVec) + ω 0 + t
      let c : ℝ := ⟪onesVec, B.toEuclideanLin onesVec⟫_ℝ
      let b_lin : ℝ :=
        ⟪y_bar, B.toEuclideanLin onesVec⟫_ℝ + ⟪onesVec, B.toEuclideanLin y_bar⟫_ℝ -
          2 * ⟪a_bar, onesVec⟫_ℝ + 1
      have hφ_eq : ∀ t : ℝ, φ t = c * t ^ 2 + b_lin * t + φ 0 := by
        intro t
        have hquad :
            quadForm B a_bar θ_bar (y_bar + t • onesVec) =
              c * t ^ 2 +
                (⟪y_bar, B.toEuclideanLin onesVec⟫_ℝ + ⟪onesVec, B.toEuclideanLin y_bar⟫_ℝ -
                  2 * ⟪a_bar, onesVec⟫_ℝ) * t +
                quadForm B a_bar θ_bar y_bar := by
          rw [quadForm_apply, quadForm_apply, map_add, map_smul, inner_add_left, inner_add_right,
            inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
            real_inner_smul_right, inner_add_right, real_inner_smul_right]
          dsimp [c]
          ring
        have hφ0_eq : quadForm B a_bar θ_bar y_bar + ω 0 = φ 0 := by
          change quadForm B a_bar θ_bar y_bar + ω 0 =
            quadForm B a_bar θ_bar (y_bar + (0 : ℝ) • onesVec) + ω 0 + 0
          rw [zero_smul, add_zero, add_zero]
        change quadForm B a_bar θ_bar (y_bar + t • onesVec) + ω 0 + t =
          c * t ^ 2 + b_lin * t + φ 0
        rw [hquad, ← hφ0_eq]
        dsimp [b_lin]
        ring
      have hφ_cont : Continuous φ := by
        have hpoly : Continuous (fun t : ℝ ↦ c * t ^ 2 + b_lin * t + φ 0) := by fun_prop
        rw [funext hφ_eq]
        exact hpoly
      have hφ0 : φ 0 ≤ 0 := by
        change quadForm B a_bar θ_bar (y_bar + (0 : ℝ) • onesVec) + ω 0 + 0 ≤ 0
        rw [zero_smul, add_zero, add_zero]
        exact hle0
      have hc_pos : 0 < c := hones_pos
      let M_val : ℝ := (|b_lin| + |φ 0|) / c + 1
      have hc_ne : c ≠ 0 := ne_of_gt hc_pos
      have hM_ge_one : 1 ≤ M_val := by
        have hnum : 0 ≤ |b_lin| + |φ 0| := add_nonneg (abs_nonneg _) (abs_nonneg _)
        have hdiv : 0 ≤ (|b_lin| + |φ 0|) / c := div_nonneg hnum hc_pos.le
        dsimp [M_val]
        linarith
      have hM_pos : 0 < M_val := lt_of_lt_of_le zero_lt_one hM_ge_one
      have hcM : c * M_val = |b_lin| + |φ 0| + c := by
        dsimp [M_val]
        rw [mul_add, mul_div_cancel₀ _ hc_ne, mul_one]
      have hφ_negM : 0 < φ (-M_val) := by
        rw [hφ_eq]
        have hlin : |φ 0| < c * M_val - b_lin := by
          rw [hcM]
          linarith [le_abs_self b_lin, hc_pos]
        have hmul₁ : |φ 0| ≤ M_val * |φ 0| := by
          simpa using mul_le_mul_of_nonneg_right hM_ge_one (abs_nonneg (φ 0))
        have hmul₂ : M_val * |φ 0| < M_val * (c * M_val - b_lin) :=
          mul_lt_mul_of_pos_left hlin hM_pos
        have hrew : c * (-M_val) ^ 2 + b_lin * (-M_val) + φ 0 =
            M_val * (c * M_val - b_lin) + φ 0 := by
          ring
        linarith [neg_abs_le (φ 0)]
      obtain ⟨t_star, ht_star_mem, ht_star_eq⟩ :=
        intermediate_value_Icc' (neg_nonpos.mpr hM_pos.le) hφ_cont.continuousOn
          ⟨hφ0, hφ_negM.le⟩
      have ht_star_nonpos : t_star ≤ 0 := ht_star_mem.2
      have hgraph_mem : H (ω_t t_star) ∈ fnGraph (quadForm B a_bar θ_bar) := by
        rw [hHω_t t_star, mem_fnGraph_iff]
        dsimp [φ] at ht_star_eq
        linarith
      rw [← hgraph] at hgraph_mem
      obtain ⟨z, hz_range, hz_eq⟩ := hgraph_mem
      have hω_t_range : ω_t t_star ∈ jointQuadRange a θ aᵢ θᵢ := by
        rwa [← H.injective hz_eq]
      exact (Set.disjoint_left.mp hdisj) hω_t_range (hω_t_orth t_star ht_star_nonpos)

end SecantHullSeparability

section ExtendedSLemma

private lemma nonneg_of_forall_pos_neg_mul_le {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ ε : ℝ, 0 < ε → -ε * b ≤ a) : 0 ≤ a := by
  by_contra ha
  push Not at ha
  have hden : 0 < 2 * (b + 1) := by positivity
  let ε : ℝ := (-a) / (2 * (b + 1))
  have hε : 0 < ε := div_pos (neg_pos.mpr ha) hden
  have h1 := h ε hε
  have h2 : ε * b ≤ ε * (b + 1) := mul_le_mul_of_nonneg_left (by linarith) hε.le
  have h3 : ε * (b + 1) = (-a) / 2 := by
    dsimp [ε]
    field_simp
  linarith

/-- **Extended $\mathcal{S}$-Lemma**: under Slater strict feasibility
`∃ x₀, ∀ i, unitQuad (aᵢ i) (θᵢ i) x₀ < 0` and the rank/count condition `finrank < n` or
`finrank = n ∧ m = n`, unsolvability of `0 < unitQuad a θ x ∧ ∀ i, unitQuad (aᵢ i) (θᵢ i) x ≤ 0`
is equivalent to the existence of nonnegative multipliers `μ : Fin m → ℝ` such that
`0 ≤ -unitQuad a θ x + ∑ i, μ i * unitQuad (aᵢ i) (θᵢ i) x` for all `x`. -/
theorem extended_sLemma {n m : ℕ} (a : EuclideanSpace ℝ (Fin n)) (θ : ℝ)
    (aᵢ : Fin m → EuclideanSpace ℝ (Fin n)) (θᵢ : Fin m → ℝ)
    (hSlater : ∃ x₀ : EuclideanSpace ℝ (Fin n), ∀ i : Fin m, unitQuad (aᵢ i) (θᵢ i) x₀ < 0)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin m ↦ aᵢ i - a)) < n ∨
      (Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin m ↦ aᵢ i - a)) = n ∧ m = n)) :
    (¬ ∃ x : EuclideanSpace ℝ (Fin n),
        0 < unitQuad a θ x ∧ ∀ i : Fin m, unitQuad (aᵢ i) (θᵢ i) x ≤ 0) ↔
      ∃ μ : Fin m → ℝ, (∀ i : Fin m, 0 ≤ μ i) ∧
        ∀ x : EuclideanSpace ℝ (Fin n),
          0 ≤ -unitQuad a θ x + ∑ i : Fin m, μ i * unitQuad (aᵢ i) (θᵢ i) x := by
  constructor
  · intro hunsolv
    have hdisj_range : Disjoint (jointQuadRange a θ aᵢ θᵢ) (negLeadOrthant m) :=
      (disjoint_jointQuadRange_negLeadOrthant_iff a θ aᵢ θᵢ).mpr hunsolv
    let K : Set (EuclideanSpace ℝ (Fin (m + 1))) := secantHull (jointQuadRange a θ aᵢ θᵢ)
    have hK_conv : Convex ℝ K := convex_secantHull_jointQuadRange a θ aᵢ θᵢ hrank
    have hK_disj : Disjoint K (negLeadOrthant m) :=
      disjoint_secantHull_jointQuadRange_negLeadOrthant a θ aᵢ θᵢ hrank hdisj_range
    let W : Set (EuclideanSpace ℝ (Fin (m + 1))) := K - negLeadOrthant m
    have hW_conv : Convex ℝ W := by
      dsimp [W]
      rw [sub_eq_add_neg]
      exact hK_conv.add (convex_negLeadOrthant m).neg
    have hW_ne : W.Nonempty := by
      refine ⟨jointQuadMap a θ aᵢ θᵢ 0 - consEuclidean (-1) 0,
        Set.sub_mem_sub (subset_secantHull _ ⟨0, rfl⟩) ?_⟩
      simp
    have hW_0 : (0 : EuclideanSpace ℝ (Fin (m + 1))) ∉ W := by
      rintro ⟨k, hk, z, hz, hkz⟩
      have heq : k = z := sub_eq_zero.mp hkz
      exact (Set.disjoint_left.mp hK_disj) hk (heq ▸ hz)
    obtain ⟨c, hc_ne, hcW⟩ := hW_conv.exists_ne_zero_forall_inner_nonneg hW_ne hW_0
    have hc_sep : ∀ k ∈ K, ∀ z ∈ negLeadOrthant m, ⟪c, z⟫_ℝ ≤ ⟪c, k⟫_ℝ := by
      intro k hk z hz
      have hmem : k - z ∈ W := Set.sub_mem_sub hk hz
      have hinner := hcW (k - z) hmem
      rw [inner_sub_right] at hinner
      linarith
    let lam₀ : ℝ := c 0
    let lam : Fin m → ℝ := fun i ↦ c i.succ
    have hc_eq : c = consEuclidean lam₀ lam := (consEuclidean_eta c).symm
    have hz_nonpos : ∀ z ∈ negLeadOrthant m, ⟪c, z⟫_ℝ ≤ 0 := by
      intro z hz
      let k₀ : EuclideanSpace ℝ (Fin (m + 1)) := jointQuadMap a θ aᵢ θᵢ 0
      have hk₀ : k₀ ∈ K := subset_secantHull _ ⟨0, rfl⟩
      by_contra hpos
      push Not at hpos
      let t : ℝ := (|⟪c, k₀⟫_ℝ| + 1) / ⟪c, z⟫_ℝ
      have ht : 0 < t := div_pos (by positivity) hpos
      have htz : t • z ∈ negLeadOrthant m := smul_mem_negLeadOrthant ht hz
      have hle := hc_sep k₀ hk₀ (t • z) htz
      rw [real_inner_smul_right] at hle
      have hcancel : t * ⟪c, z⟫_ℝ = |⟪c, k₀⟫_ℝ| + 1 := by
        dsimp [t]
        field_simp
      linarith [le_abs_self ⟪c, k₀⟫_ℝ]
    have hlam₀_nonneg : 0 ≤ lam₀ := by
      have hmem : consEuclidean (-1) (0 : Fin m → ℝ) ∈ negLeadOrthant m := by simp
      have hle := hz_nonpos _ hmem
      rw [hc_eq, inner_consEuclidean] at hle
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hle
      linarith
    have hlam_nonneg : ∀ i : Fin m, 0 ≤ lam i := by
      intro i
      refine nonneg_of_forall_pos_neg_mul_le hlam₀_nonneg fun ε hε ↦ ?_
      let z : EuclideanSpace ℝ (Fin (m + 1)) :=
        consEuclidean (-ε) (-(Pi.single i (1 : ℝ) : Fin m → ℝ))
      have hz : z ∈ negLeadOrthant m := by
        rw [mem_negLeadOrthant_iff]
        refine ⟨by simp [z, hε], fun j ↦ ?_⟩
        simp only [z, consEuclidean_succ, Pi.neg_apply]
        by_cases hj : j = i
        · subst hj
          simp
        · simp [hj]
      have hle := hz_nonpos z hz
      rw [hc_eq, inner_consEuclidean] at hle
      simp only [Pi.neg_apply] at hle
      have hsum : ∑ j : Fin m, lam j * (-(Pi.single i (1 : ℝ) : Fin m → ℝ) j) = -lam i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          simp [hj]
        · intro hi
          exact False.elim (hi (Finset.mem_univ i))
      rw [hsum] at hle
      linarith
    have hineq_lam : ∀ x : EuclideanSpace ℝ (Fin n),
        0 ≤ -lam₀ * unitQuad a θ x + ∑ i : Fin m, lam i * unitQuad (aᵢ i) (θᵢ i) x := by
      intro x
      refine nonneg_of_forall_pos_neg_mul_le hlam₀_nonneg fun ε hε ↦ ?_
      have hk : jointQuadMap a θ aᵢ θᵢ x ∈ K := subset_secantHull _ ⟨x, rfl⟩
      have hz : consEuclidean (-ε) (0 : Fin m → ℝ) ∈ negLeadOrthant m := by simp [hε]
      have hle := hc_sep _ hk _ hz
      rw [hc_eq, inner_consEuclidean, jointQuadMap_apply, inner_consEuclidean] at hle
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hle
      linarith
    have hlam₀_pos : 0 < lam₀ := by
      refine lt_of_le_of_ne hlam₀_nonneg fun h0 ↦ ?_
      obtain ⟨x₀, hx₀⟩ := hSlater
      have hx₀_ineq := hineq_lam x₀
      rw [← h0, neg_zero, zero_mul, zero_add] at hx₀_ineq
      have hterm_nonpos : ∀ i : Fin m, lam i * unitQuad (aᵢ i) (θᵢ i) x₀ ≤ 0 := fun i ↦
        mul_nonpos_of_nonneg_of_nonpos (hlam_nonneg i) (le_of_lt (hx₀ i))
      have hlam_zero : ∀ i : Fin m, lam i = 0 := by
        intro i
        have hle_single : -(lam i * unitQuad (aᵢ i) (θᵢ i) x₀) ≤
            ∑ j : Fin m, -(lam j * unitQuad (aᵢ j) (θᵢ j) x₀) :=
          Finset.single_le_sum (fun j _ ↦ neg_nonneg.mpr (hterm_nonpos j)) (Finset.mem_univ i)
        rw [Finset.sum_neg_distrib] at hle_single
        have hterm0 : lam i * unitQuad (aᵢ i) (θᵢ i) x₀ = 0 := by
          linarith [hterm_nonpos i]
        exact (mul_eq_zero.mp hterm0).resolve_right (ne_of_lt (hx₀ i))
      apply hc_ne
      rw [hc_eq, ← h0]
      ext j
      refine Fin.cases ?_ ?_ j
      · simp
      · intro i
        simp [hlam_zero i]
    refine ⟨fun i ↦ lam i / lam₀, fun i ↦ div_nonneg (hlam_nonneg i) hlam₀_pos.le, fun x ↦ ?_⟩
    have hx := hineq_lam x
    have hmul : 0 ≤ lam₀⁻¹ *
        (-lam₀ * unitQuad a θ x + ∑ i : Fin m, lam i * unitQuad (aᵢ i) (θᵢ i) x) :=
      mul_nonneg (inv_nonneg.mpr hlam₀_pos.le) hx
    have hrew :
        lam₀⁻¹ * (-lam₀ * unitQuad a θ x + ∑ i : Fin m, lam i * unitQuad (aᵢ i) (θᵢ i) x) =
          -unitQuad a θ x + ∑ i : Fin m, (lam i / lam₀) * unitQuad (aᵢ i) (θᵢ i) x := by
      have hlam₀_ne : lam₀ ≠ 0 := ne_of_gt hlam₀_pos
      rw [mul_add, Finset.mul_sum]
      congr 1
      · field_simp
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        field_simp
    rwa [hrew] at hmul
  · rintro ⟨μ, hμ, hineq⟩ ⟨x, hx0, hxi⟩
    have hsum_nonpos : ∑ i : Fin m, μ i * unitQuad (aᵢ i) (θᵢ i) x ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hμ i) (hxi i)
    linarith [hineq x]

/-- Implication form of `extended_sLemma`: under Slater strict feasibility and `finrank < n` or
`finrank = n ∧ m = n`, `∀ x, (∀ i, unitQuad (aᵢ i) (θᵢ i) x ≤ 0) → unitQuad a θ x ≤ 0` holds
if and only if there exist `μ : Fin m → ℝ` with `0 ≤ μ i` and
`unitQuad a θ x ≤ ∑ i, μ i * unitQuad (aᵢ i) (θᵢ i) x` for all `x`. -/
theorem extended_sLemma_forall {n m : ℕ} (a : EuclideanSpace ℝ (Fin n)) (θ : ℝ)
    (aᵢ : Fin m → EuclideanSpace ℝ (Fin n)) (θᵢ : Fin m → ℝ)
    (hSlater : ∃ x₀ : EuclideanSpace ℝ (Fin n), ∀ i : Fin m, unitQuad (aᵢ i) (θᵢ i) x₀ < 0)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin m ↦ aᵢ i - a)) < n ∨
      (Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin m ↦ aᵢ i - a)) = n ∧ m = n)) :
    (∀ x : EuclideanSpace ℝ (Fin n),
        (∀ i : Fin m, unitQuad (aᵢ i) (θᵢ i) x ≤ 0) → unitQuad a θ x ≤ 0) ↔
      ∃ μ : Fin m → ℝ, (∀ i : Fin m, 0 ≤ μ i) ∧
        ∀ x : EuclideanSpace ℝ (Fin n),
          unitQuad a θ x ≤ ∑ i : Fin m, μ i * unitQuad (aᵢ i) (θᵢ i) x := by
  have heq_disj :
      (∀ x : EuclideanSpace ℝ (Fin n),
          (∀ i : Fin m, unitQuad (aᵢ i) (θᵢ i) x ≤ 0) → unitQuad a θ x ≤ 0) ↔
        (¬ ∃ x : EuclideanSpace ℝ (Fin n),
          0 < unitQuad a θ x ∧ ∀ i : Fin m, unitQuad (aᵢ i) (θᵢ i) x ≤ 0) :=
    (disjoint_jointQuadRange_negLeadOrthant_iff_forall a θ aᵢ θᵢ).symm.trans
      (disjoint_jointQuadRange_negLeadOrthant_iff a θ aᵢ θᵢ)
  rw [heq_disj, extended_sLemma a θ aᵢ θᵢ hSlater hrank]
  refine exists_congr fun μ ↦ and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  rw [neg_add_eq_sub, sub_nonneg]

/-- Planar full-rank benchmark witness (`n = m = 2`): for `a = (1, 1)`, `a₁ = (0, 1)`,
`a₂ = (1, 0)`, and `θ = θ₁ = θ₂ = 0`, `jointQuadRange a 0 aᵢ 0` is not convex, whereas its secant
hull `secantHull (jointQuadRange a 0 aᵢ 0)` is convex. -/
theorem convex_secantHull_jointQuadRange_fin_two_example :
    let a : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 1]
    let a₁ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]
    let a₂ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
    let aᵢ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![a₁, a₂]
    ¬ Convex ℝ (jointQuadRange a 0 aᵢ 0) ∧
      Convex ℝ (secantHull (jointQuadRange a 0 aᵢ 0)) := by
  intro a a₁ a₂ aᵢ
  obtain ⟨hfinrank, -, hnconv⟩ := not_convex_jointQuadRange_fin_two_example
  exact ⟨hnconv, convex_secantHull_jointQuadRange a 0 aᵢ 0 (Or.inr ⟨hfinrank, rfl⟩)⟩

/-- Counterexample to the literal summation upper bound `∑ i : Fin n, ...` in display
`\eqref{B3b}` of Corollary 1 (`\label{thm2}`, `BongArxiv.tex` line 527) when `n < m`:
in `EuclideanSpace ℝ (Fin 1)` (`n = 1`, `m = 2`) with `a = a₁ = a₂ = 0`, `θ = -1`, `θ₁ = -4`,
and `θ₂ = -1`, Slater strict feasibility and `finrank < 1` hold, and the quadratic system
`0 < unitQuad a θ x ∧ ∀ i : Fin 2, unitQuad (aᵢ i) (θᵢ i) x ≤ 0` is unsolvable, yet no
nonnegative multipliers `μ : Fin 2 → ℝ` satisfy
`0 ≤ -unitQuad a θ x + ∑ i : Fin 1, μ ⟨i.1, ...⟩ * unitQuad (aᵢ ⟨i.1, ...⟩) (θᵢ ⟨i.1, ...⟩) x`
for all `x`. -/
theorem exists_extended_sLemma_sum_up_to_dim_counterexample :
    ∃ (n m : ℕ) (hnm : n ≤ m) (a : EuclideanSpace ℝ (Fin n)) (θ : ℝ)
      (aᵢ : Fin m → EuclideanSpace ℝ (Fin n)) (θᵢ : Fin m → ℝ),
      (∃ x₀ : EuclideanSpace ℝ (Fin n), ∀ i : Fin m, unitQuad (aᵢ i) (θᵢ i) x₀ < 0) ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin m ↦ aᵢ i - a)) < n ∧
      (¬ ∃ x : EuclideanSpace ℝ (Fin n),
        0 < unitQuad a θ x ∧ ∀ i : Fin m, unitQuad (aᵢ i) (θᵢ i) x ≤ 0) ∧
      ¬ ∃ μ : Fin m → ℝ, (∀ i : Fin m, 0 ≤ μ i) ∧
        ∀ x : EuclideanSpace ℝ (Fin n),
          0 ≤ -unitQuad a θ x +
            ∑ i : Fin n, μ (Fin.castLE hnm i) *
              unitQuad (aᵢ (Fin.castLE hnm i)) (θᵢ (Fin.castLE hnm i)) x := by
  refine ⟨1, 2, by decide, 0, -1, ![0, 0], ![-4, -1], ?_, ?_, ?_, ?_⟩
  · refine ⟨0, fun i ↦ ?_⟩
    fin_cases i
    · simp [unitQuad_apply]
    · simp [unitQuad_apply]
  · have hspan : Submodule.span ℝ
        (Set.range fun i : Fin 2 ↦
          (![(0 : EuclideanSpace ℝ (Fin 1)), 0] i) - 0) = ⊥ := by
      rw [eq_bot_iff, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> simp
    rw [hspan, finrank_bot]
    omega
  · rintro ⟨x, hx0, hxi⟩
    have hx1 := hxi 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hx1
    linarith
  · rintro ⟨μ, -, hμ_ineq⟩
    let x : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![2]
    have hx := hμ_ineq x
    rw [Fin.sum_univ_one] at hx
    have hcast : Fin.castLE (by decide : 1 ≤ 2) (0 : Fin 1) = (0 : Fin 2) := rfl
    rw [hcast] at hx
    have hnorm : ‖x‖ ^ 2 = 4 := by
      simp [x, PiLp.norm_sq_eq_of_L2]
      norm_num
    have hg : unitQuad (0 : EuclideanSpace ℝ (Fin 1)) (-1) x = 3 := by
      rw [unitQuad_apply, inner_zero_left, mul_zero, sub_zero, hnorm]
      norm_num
    have hg0 :
        unitQuad ((![(0 : EuclideanSpace ℝ (Fin 1)), 0]) 0) ((![(-4 : ℝ), -1]) 0) x = 0 := by
      simp only [Matrix.cons_val_zero]
      rw [unitQuad_apply, inner_zero_left, mul_zero, sub_zero, hnorm]
      norm_num
    rw [hg, hg0, mul_zero, add_zero] at hx
    linarith

end ExtendedSLemma

end Papers.arxiv_2501_15399
