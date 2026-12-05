module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Tombinski, "Characterisation of
   geodesic-preserving functions", arXiv:2509.17814, https://arxiv.org/abs/2509.17814. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_17814.Defs

import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Complex Geodesics and Cayley Transform for Boundary Basepoints in the Unit Ball

Lempert complex-geodesic preservation, the Cayley transform biholomorphism between the Euclidean
unit ball $\mathbb{B}^n$ and the Siegel domain $\mathcal{S}_n$, and preservation of complex
geodesics through boundary points (`main__3_.tex:275-322`).

## Main declarations

* `Papers.arxiv_2509_17814.prodEuclideanBall`, `Papers.arxiv_2509_17814.prodEuclideanSphere`,
  `Papers.arxiv_2509_17814.prodE1`: open unit ball $\mathbb{B}^n$, unit sphere
  $\partial\mathbb{B}^n$, and boundary basepoint $e_1 = (1, 0)$ in $\mathbb{C} \times E$.
* `Papers.arxiv_2509_17814.ballGeodesicsThroughBoundary` and
  `Papers.arxiv_2509_17814.ballGeodesicsThroughBoundary_eq_imageFamily`: geodesic family
  $\mathfrak{G}^{\mathbb{B}^n}_\zeta$ at any boundary point $\zeta \in \partial\mathbb{B}^n$ and
  its unitary invariance.
* `Papers.arxiv_2509_17814.ball_complexGeodesic_preserved_of_gp` and
  `Papers.arxiv_2509_17814.stronglyLinearlyConvex_complexGeodesic_preserved_of_gp`:
  geodesic-preserving holomorphic maps preserve complex geodesics on the unit ball and on bounded
  strongly linearly convex domains (Lemma 16).
* `Papers.arxiv_2509_17814.mapsTo_ballCayley`, `Papers.arxiv_2509_17814.mapsTo_ballCayleyInv`,
  `Papers.arxiv_2509_17814.differentiableOn_ballCayley`,
  `Papers.arxiv_2509_17814.differentiableOn_ballCayleyInv`,
  `Papers.arxiv_2509_17814.leftInvOn_ballCayley`,
  `Papers.arxiv_2509_17814.rightInvOn_ballCayley`: biholomorphism between
  `prodEuclideanBall E` and `siegelDomainBall E`.
* `Papers.arxiv_2509_17814.gp_ball_e1_preserves_complexGeodesics` and
  `Papers.arxiv_2509_17814.gp_ball_boundary_preserves_complexGeodesics`: maps preserving
  $\mathfrak{G}^{\mathbb{B}^n}_a$ ($a \in \partial\mathbb{B}^n$) preserve complex geodesics
  passing through $a$ (Theorem 17).

## Source correspondence

* Section 3 (`main__3_.tex:275-284`): `ball_complexGeodesic_preserved_of_gp`,
  `stronglyLinearlyConvex_complexGeodesic_preserved_of_gp` (Lemma 16).
* Section 3 (`main__3_.tex:292-304`): `mapsTo_ballCayley`, `mapsTo_ballCayleyInv`,
  `differentiableOn_ballCayley`, `differentiableOn_ballCayleyInv`, `leftInvOn_ballCayley`,
  `rightInvOn_ballCayley`.
* Section 3 (`main__3_.tex:309-322`): `gp_ball_e1_preserves_complexGeodesics`,
  `gp_ball_boundary_preserves_complexGeodesics` (Theorem 17).

## Formalization Notes

None.
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2509_17814

private theorem ballCayley_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (p : ℂ × E) :
    ballCayley p = (I * (1 + p.1) / (1 - p.1), (I / (1 - p.1)) • p.2) :=
  rfl

private theorem ballCayleyInv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (q : ℂ × E) :
    ballCayleyInv q = (2 * q.1 / (I + q.1) - 1, (2 / (I + q.1)) • q.2) :=
  rfl

/-! ### 1. Euclidean unit ball in `ℂ × E` and `WithLp 2 (ℂ × E)` -/

/-- The open Euclidean unit ball $\mathbb{B}^n = \{(z_1, z') \in \mathbb{C} \times E \mid
\|z_1\|^2 + \|z'\|^2 < 1\}$. -/
def prodEuclideanBall (E : Type*) [SeminormedAddCommGroup E] : Set (ℂ × E) :=
  {p : ℂ × E | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < 1}

@[simp, grind =]
theorem mem_prodEuclideanBall_iff {E : Type*} [SeminormedAddCommGroup E] {p : ℂ × E} :
    p ∈ prodEuclideanBall E ↔ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < 1 :=
  Iff.rfl

/-- The Euclidean unit sphere $\partial\mathbb{B}^n = \{(z_1, z') \in \mathbb{C} \times E \mid
\|z_1\|^2 + \|z'\|^2 = 1\}$. -/
def prodEuclideanSphere (E : Type*) [SeminormedAddCommGroup E] : Set (ℂ × E) :=
  {p : ℂ × E | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}

/-- The distinguished boundary basepoint $e_1 = (1, 0) \in \partial\mathbb{B}^n$. -/
def prodE1 (E : Type*) [Zero E] : ℂ × E :=
  (1, 0)

theorem withLp_mem_ball_iff {E : Type*} [NormedAddCommGroup E] (x : WithLp 2 (ℂ × E)) :
    x ∈ ball (0 : WithLp 2 (ℂ × E)) 1 ↔ WithLp.ofLp x ∈ prodEuclideanBall E := by
  rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg x), WithLp.prod_norm_sq_eq_of_L2]
  rfl

/-- The family $\mathfrak{G}^{\mathbb{B}^n}_\zeta$ of geodesic lines in the Hilbert unit ball
`ball (0 : WithLp 2 (ℂ × E)) 1` accumulating at $\zeta$, realized as the union of
$\Phi(\mathfrak{G}^{\mathbb{B}^n}_{e_1})$ over all unitary automorphisms $\Phi$ mapping
$e_1 = (1, 0) \mapsto \zeta$. -/
def ballGeodesicsThroughBoundary {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ζ : WithLp 2 (ℂ × E)) : Set (Set (WithLp 2 (ℂ × E))) :=
  {γ : Set (WithLp 2 (ℂ × E)) |
    ∃ Φ : WithLp 2 (ℂ × E) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × E),
      Φ (WithLp.toLp 2 (1, 0)) = ζ ∧
      γ ∈ imageFamily (Φ ∘ WithLp.toLp 2) (ballGeodesicsThroughE1 E)}

private lemma unitary_stabilizer_e1_structure {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : WithLp 2 (ℂ × E) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × E))
    (hUe : U (WithLp.toLp 2 (1, 0)) = WithLp.toLp 2 (1, 0)) :
    ∃ V : E ≃ₗᵢ[ℂ] E, ∀ p : ℂ × E,
      U (WithLp.toLp 2 p) = WithLp.toLp 2 (p.1, V p.2) := by
  let H := WithLp 2 (ℂ × E)
  let e : H := WithLp.toLp 2 (1, 0)
  have hU_symm_e : U.symm e = e := by
    have h := congrArg U.symm hUe
    simpa [e] using h.symm
  have hfst_eq : ∀ (W : H ≃ₗᵢ[ℂ] H), W e = e → ∀ y : E,
      (WithLp.ofLp (W (WithLp.toLp 2 (0, y)))).1 = 0 := by
    intro W hWe y
    have hinner := W.inner_map_map e (WithLp.toLp 2 (0, y))
    rw [hWe] at hinner
    have hL : ⟪e, W (WithLp.toLp 2 (0, y))⟫_ℂ =
        (WithLp.ofLp (W (WithLp.toLp 2 (0, y)))).1 := by
      simp [H, e, WithLp.prod_inner_apply]
    have hR : ⟪e, WithLp.toLp 2 (0, y)⟫_ℂ = 0 := by
      simp [H, e, WithLp.prod_inner_apply]
    rw [hL, hR] at hinner
    exact hinner
  let vFun : E → E := fun y ↦ (WithLp.ofLp (U (WithLp.toLp 2 (0, y)))).2
  let vInv : E → E := fun y ↦ (WithLp.ofLp (U.symm (WithLp.toLp 2 (0, y)))).2
  have hv_lift : ∀ y : E, U (WithLp.toLp 2 (0, y)) = WithLp.toLp 2 (0, vFun y) := by
    intro y
    apply (WithLp.equiv 2 (ℂ × E)).injective
    ext
    · exact hfst_eq U hUe y
    · rfl
  have hvInv_lift : ∀ y : E, U.symm (WithLp.toLp 2 (0, y)) = WithLp.toLp 2 (0, vInv y) := by
    intro y
    apply (WithLp.equiv 2 (ℂ × E)).injective
    ext
    · exact hfst_eq U.symm hU_symm_e y
    · rfl
  refine ⟨{
    toFun := vFun
    invFun := vInv
    left_inv := fun y ↦ by
      have h := U.symm_apply_apply (WithLp.toLp 2 (0, y))
      rw [hv_lift y, hvInv_lift (vFun y)] at h
      exact congrArg (fun x : H ↦ (WithLp.ofLp x).2) h
    right_inv := fun y ↦ by
      have h := U.apply_symm_apply (WithLp.toLp 2 (0, y))
      rw [hvInv_lift y, hv_lift (vInv y)] at h
      exact congrArg (fun x : H ↦ (WithLp.ofLp x).2) h
    map_add' := fun y₁ y₂ ↦ by
      have hsum : WithLp.toLp 2 ((0 : ℂ), y₁ + y₂) =
          WithLp.toLp 2 (0, y₁) + WithLp.toLp 2 (0, y₂) := by
        apply (WithLp.equiv 2 (ℂ × E)).injective; ext <;> simp
      dsimp [vFun]
      rw [hsum, map_add]
      rfl
    map_smul' := fun c y ↦ by
      have hsm : WithLp.toLp 2 ((0 : ℂ), c • y) = c • WithLp.toLp 2 (0, y) := by
        apply (WithLp.equiv 2 (ℂ × E)).injective; ext <;> simp
      dsimp [vFun]
      rw [hsm, map_smul]
      rfl
    norm_map' := fun y ↦ by
      have hnorm : ‖U (WithLp.toLp 2 ((0 : ℂ), y))‖ = ‖WithLp.toLp 2 ((0 : ℂ), y)‖ :=
        U.norm_map (WithLp.toLp 2 ((0 : ℂ), y))
      rw [hv_lift y, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] at hnorm
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
      simp only [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
        norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hnorm
      exact hnorm
  }, fun p ↦ ?_⟩
  have hp_split : WithLp.toLp 2 p = p.1 • e + WithLp.toLp 2 (0, p.2) := by
    apply (WithLp.equiv 2 (ℂ × E)).injective
    ext <;> simp [H, e]
  rw [hp_split, map_add, map_smul, hUe, hv_lift p.2]
  apply (WithLp.equiv 2 (ℂ × E)).injective
  ext <;> simp

/-- Independence of $\mathfrak{G}^{\mathbb{B}^n}_\zeta$ from the choice of unitary automorphism
$\Phi$ mapping $e_1 = (1, 0) \mapsto \zeta$. -/
theorem ballGeodesicsThroughBoundary_eq_imageFamily {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ζ : WithLp 2 (ℂ × E)}
    (Φ : WithLp 2 (ℂ × E) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × E))
    (hΦ : Φ (WithLp.toLp 2 (1, 0)) = ζ) :
    ballGeodesicsThroughBoundary ζ =
      imageFamily (Φ ∘ WithLp.toLp 2) (ballGeodesicsThroughE1 E) := by
  ext γ
  simp only [ballGeodesicsThroughBoundary, mem_ofPred_eq, mem_imageFamily_iff]
  constructor
  · rintro ⟨Φ₁, hΦ₁, γ', ⟨_, ⟨x, α, rfl⟩, rfl⟩, rfl⟩
    let U : WithLp 2 (ℂ × E) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × E) := Φ₁.trans Φ.symm
    have hUe : U (WithLp.toLp 2 (1, 0)) = WithLp.toLp 2 (1, 0) := by
      dsimp [U]
      rw [hΦ₁, ← hΦ, Φ.symm_apply_apply]
    obtain ⟨V, hV⟩ := unitary_stabilizer_e1_structure U hUe
    refine ⟨ballCayleyInv '' siegelVerticalGeodesic x (V α),
      ⟨siegelVerticalGeodesic x (V α), ⟨x, V α, rfl⟩, rfl⟩, ?_⟩
    ext w
    simp only [Function.comp_apply, mem_image]
    constructor
    · rintro ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩
      have hcomm : U (WithLp.toLp 2 (ballCayleyInv ((x : ℂ) + I * (t : ℂ), I • α))) =
          WithLp.toLp 2 (ballCayleyInv ((x : ℂ) + I * (t : ℂ), I • V α)) := by
        rw [hV]
        simp only [ballCayleyInv_apply, map_smul]
      have hΦ_eq : Φ₁ (WithLp.toLp 2 (ballCayleyInv ((x : ℂ) + I * (t : ℂ), I • α))) =
          Φ (WithLp.toLp 2 (ballCayleyInv ((x : ℂ) + I * (t : ℂ), I • V α))) := by
        simpa [U] using congrArg Φ hcomm
      exact ⟨ballCayleyInv ((x : ℂ) + I * (t : ℂ), I • α),
        ⟨((x : ℂ) + I * (t : ℂ), I • α), ⟨t, by simpa [V.norm_map] using ht, rfl⟩, rfl⟩,
        hΦ_eq⟩
    · rintro ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩
      have hcomm : U (WithLp.toLp 2 (ballCayleyInv ((x : ℂ) + I * (t : ℂ), I • α))) =
          WithLp.toLp 2 (ballCayleyInv ((x : ℂ) + I * (t : ℂ), I • V α)) := by
        rw [hV]
        simp only [ballCayleyInv_apply, map_smul]
      have hΦ_eq : Φ₁ (WithLp.toLp 2 (ballCayleyInv ((x : ℂ) + I * (t : ℂ), I • α))) =
          Φ (WithLp.toLp 2 (ballCayleyInv ((x : ℂ) + I * (t : ℂ), I • V α))) := by
        simpa [U] using congrArg Φ hcomm
      exact ⟨ballCayleyInv ((x : ℂ) + I * (t : ℂ), I • V α),
        ⟨((x : ℂ) + I * (t : ℂ), I • V α), ⟨t, by simpa [V.norm_map] using ht, rfl⟩, rfl⟩,
        hΦ_eq.symm⟩
  · exact fun h ↦ ⟨Φ, hΦ, h⟩

/-! ### 2. Complex geodesics in the unit ball (Lemma 16) -/

private noncomputable def orthLineErr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (p₂ v₂ y : E) : E := by
  classical
  exact if v₂ = 0 then y - p₂
  else (y - p₂) - (⟪v₂, y - p₂⟫_ℂ / ((‖v₂‖ ^ 2 : ℝ) : ℂ)) • v₂

private lemma orthLineErr_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (p₂ v₂ y : E) : orthLineErr p₂ v₂ y = 0 ↔ ∃ c : ℂ, y = p₂ + c • v₂ := by
  classical
  simp only [orthLineErr]
  split_ifs with hv
  · subst hv; simp [sub_eq_zero]
  · constructor
    · intro h0
      exact ⟨⟪v₂, y - p₂⟫_ℂ / ((‖v₂‖ ^ 2 : ℝ) : ℂ), eq_add_of_sub_eq' (sub_eq_zero.mp h0)⟩
    · rintro ⟨c, rfl⟩
      have hnv : ((‖v₂‖ : ℂ) ^ 2) ≠ 0 :=
        pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv))
      have hdiv : ⟪v₂, p₂ + c • v₂ - p₂⟫_ℂ / ((‖v₂‖ ^ 2 : ℝ) : ℂ) = c := by
        rw [add_sub_cancel_left, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
        exact mul_div_cancel_right₀ c hnv
      rw [hdiv, add_sub_cancel_left, sub_self]

private lemma complexLine_slice_preserved_of_realSeg {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {f : E → E} (hf : DifferentiableOn ℂ f (ball (0 : E) 1))
    (hfm : MapsTo f (ball (0 : E) 1) (ball (0 : E) 1))
    {p₁ v₁ p₂ v₂ z₀ w₁ : E} (hz₀ : z₀ ∈ ball (0 : E) 1 ∩ {z | ∃ c : ℂ, z = p₁ + c • v₁})
    (hw₁_ne : w₁ ≠ 0) (hw₁_dir : ∃ c : ℂ, w₁ = c • v₁) {δ : ℝ} (hδ : 0 < δ)
    (hseg : ∀ t ∈ Ioo (-δ) δ, z₀ + (t : ℂ) • w₁ ∈ ball (0 : E) 1 →
      f (z₀ + (t : ℂ) • w₁) ∈ ball (0 : E) 1 ∩ {z | ∃ c : ℂ, z = p₂ + c • v₂}) :
    f '' (ball (0 : E) 1 ∩ {z | ∃ c : ℂ, z = p₁ + c • v₁}) ⊆
      ball (0 : E) 1 ∩ {z | ∃ c : ℂ, z = p₂ + c • v₂} := by
  classical
  obtain ⟨c₀, hc₀⟩ := hz₀.2
  obtain ⟨c₁, hc₁⟩ := hw₁_dir
  have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ hw₁_ne (by rw [hc₁, h0, zero_smul])
  let line : ℂ → E := fun c ↦ z₀ + c • w₁
  let U : Set ℂ := line ⁻¹' ball (0 : E) 1
  have hline_diff : Differentiable ℂ line :=
    (differentiable_const z₀).add (differentiable_id.smul_const w₁)
  have hU_open : IsOpen U := isOpen_ball.preimage hline_diff.continuous
  have hU_conv : Convex ℝ U := by
    intro a₁ ha₁ a₂ ha₂ r s hr hs hrs
    simp only [U, mem_preimage, mem_ball_zero_iff, line] at ha₁ ha₂ ⊢
    have hrsc : (r : ℂ) + (s : ℂ) = 1 := by exact_mod_cast hrs
    have haff : z₀ + (r • a₁ + s • a₂) • w₁ =
        (r : ℂ) • (z₀ + a₁ • w₁) + (s : ℂ) • (z₀ + a₂ • w₁) := by
      calc z₀ + (r • a₁ + s • a₂) • w₁
          = ((r : ℂ) + (s : ℂ)) • z₀ + ((r : ℂ) * a₁ + (s : ℂ) * a₂) • w₁ := by
              simp only [Complex.real_smul, hrsc, one_smul]
        _ = (r : ℂ) • (z₀ + a₁ • w₁) + (s : ℂ) • (z₀ + a₂ • w₁) := by module
    rw [haff]
    calc ‖(r : ℂ) • (z₀ + a₁ • w₁) + (s : ℂ) • (z₀ + a₂ • w₁)‖
        ≤ ‖(r : ℂ) • (z₀ + a₁ • w₁)‖ + ‖(s : ℂ) • (z₀ + a₂ • w₁)‖ := norm_add_le _ _
      _ = r * ‖z₀ + a₁ • w₁‖ + s * ‖z₀ + a₂ • w₁‖ := by
          simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr,
            abs_of_nonneg hs]
      _ < r * 1 + s * 1 := by
          rcases eq_or_lt_of_le hr with rfl | hr'
          · simp only [zero_add] at hrs; subst hrs; simp [ha₂]
          · rcases eq_or_lt_of_le hs with rfl | hs'
            · simp only [add_zero] at hrs; subst hrs; simp [ha₁]
            · exact add_lt_add (mul_lt_mul_of_pos_left ha₁ hr') (mul_lt_mul_of_pos_left ha₂ hs')
      _ = 1 := by linarith
  have h0U : (0 : ℂ) ∈ U := by simpa [U, line] using hz₀.1
  obtain ⟨η, hη_pos, hη⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
  let δ' : ℝ := min δ η
  have hδ'_pos : 0 < δ' := lt_min hδ hη_pos
  have herr_diff : DifferentiableOn ℂ (fun c : ℂ ↦ orthLineErr p₂ v₂ (f (line c))) U := by
    have hcomp : DifferentiableOn ℂ (fun c : ℂ ↦ f (line c) - p₂) U :=
      (hf.comp hline_diff.differentiableOn (fun _ hc ↦ hc)).sub (differentiableOn_const p₂)
    simp only [orthLineErr]
    split_ifs with hv
    · exact hcomp
    · exact hcomp.sub ((((innerSL ℂ v₂).differentiable.comp_differentiableOn hcomp).mul_const
        (((‖v₂‖ ^ 2 : ℝ) : ℂ)⁻¹)).smul_const v₂)
  have herr_zero : ∀ c ∈ U, orthLineErr p₂ v₂ (f (line c)) = 0 := by
    intro c hc
    refine ext_inner_left ℂ fun u ↦ ?_
    rw [inner_zero_right]
    have hsc_diff : DifferentiableOn ℂ (fun z : ℂ ↦ ⟪u, orthLineErr p₂ v₂ (f (line z))⟫_ℂ) U :=
      (innerSL ℂ u).differentiable.comp_differentiableOn herr_diff
    let seq : ℕ → ℂ := fun n ↦ (((δ' / 2) / ((n : ℝ) + 1) : ℝ) : ℂ)
    have hseq_tend : Tendsto seq atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n ↦ Complex.ofReal_ne_zero.mpr (by positivity)⟩
      have hreal : Tendsto (fun n : ℕ ↦ (δ' / 2) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      simpa [seq, Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hreal
    have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), ⟪u, orthLineErr p₂ v₂ (f (line z))⟫_ℂ = 0 := by
      refine hseq_tend.frequently (Filter.Frequently.of_forall fun n ↦ ?_)
      let t : ℝ := (δ' / 2) / ((n : ℝ) + 1)
      have ht_pos : 0 < t := by positivity
      have ht_lt : t < δ' :=
        (div_le_self (half_pos hδ'_pos).le
          (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans_lt (half_lt_self hδ'_pos)
      have ht_Ioo : t ∈ Ioo (-δ) δ := ⟨by linarith, ht_lt.trans_le (min_le_left _ _)⟩
      have ht_U : (t : ℂ) ∈ U := hη (mem_ball.mpr (by
        rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
        exact ht_lt.trans_le (min_le_right _ _)))
      have hmem := (hseg t ht_Ioo ht_U).2
      rw [mem_ofPred_eq, ← orthLineErr_eq_zero_iff] at hmem
      change ⟪u, orthLineErr p₂ v₂ (f (line (t : ℂ)))⟫_ℂ = 0
      dsimp only [line]
      rw [hmem, inner_zero_right]
    exact (hsc_diff.analyticOnNhd hU_open).eqOn_zero_of_preconnected_of_frequently_eq_zero
      hU_conv.isPreconnected h0U hfreq hc
  rintro _ ⟨z, ⟨hz_ball, c, rfl⟩, rfl⟩
  let d : ℂ := (c - c₀) / c₁
  have hz_eq : p₁ + c • v₁ = line d := by
    simp only [line, hc₀, hc₁, d, smul_smul, div_mul_cancel₀ _ hc₁_ne]; module
  refine ⟨hfm hz_ball, ?_⟩
  rw [mem_ofPred_eq, ← orthLineErr_eq_zero_iff, hz_eq]
  exact herr_zero d (by simpa [U, ← hz_eq] using hz_ball)

/-- Lemma 16 (unit-ball case, `main__3_.tex:275-284`): if `f : E → E` is holomorphic on
`ball (0 : E) 1`, maps `ball (0 : E) 1` into itself, and sends the real diameter of a ball
complex geodesic `S₁ = ball (0 : E) 1 ∩ {z | ∃ λ : ℂ, z = p₁ + λ • v₁}` (`p₁ ∈ ball (0 : E) 1`,
`‖v₁‖ = 1`) into a ball complex geodesic `S₂ = ball (0 : E) 1 ∩ {z | ∃ λ : ℂ, z = p₂ + λ • v₂}`,
then `f '' S₁ ⊆ S₂`. -/
theorem ball_complexGeodesic_preserved_of_gp {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {f : E → E} (hf : DifferentiableOn ℂ f (ball (0 : E) 1))
    (hfm : MapsTo f (ball (0 : E) 1) (ball (0 : E) 1))
    {p₁ v₁ p₂ v₂ : E} (hp₁ : p₁ ∈ ball (0 : E) 1) (hv₁ : ‖v₁‖ = 1)
    (hdiam : f '' (ball (0 : E) 1 ∩ {z : E | ∃ t : ℝ, z = p₁ + (t : ℂ) • v₁}) ⊆
      ball (0 : E) 1 ∩ {z : E | ∃ c : ℂ, z = p₂ + c • v₂}) :
    f '' (ball (0 : E) 1 ∩ {z : E | ∃ c : ℂ, z = p₁ + c • v₁}) ⊆
      ball (0 : E) 1 ∩ {z : E | ∃ c : ℂ, z = p₂ + c • v₂} :=
  complexLine_slice_preserved_of_realSeg hf hfm
    ⟨hp₁, 0, by simp⟩ (norm_ne_zero_iff.mp (by rw [hv₁]; exact one_ne_zero))
    ⟨1, by simp⟩ zero_lt_one
    (fun t _ ht_ball ↦ hdiam ⟨p₁ + (t : ℂ) • v₁, ⟨ht_ball, t, rfl⟩, rfl⟩)

/-- **Lemma 16** (`main__3_.tex:275-284`): if $D, G \subset \mathbb{C}^n$ are bounded strongly
linearly convex domains, $f \in GP(\mathfrak{F}_1^D, \mathfrak{F}_2^G)$ is geodesic-preserving,
and every geodesic in $\mathfrak{F}_2^G$ lies on a complex geodesic analytic locus in $G$
(Lempert's theorem), then for any $\gamma_1 \in \mathfrak{F}_1^D$ contained in a complex
geodesic $\phi_1 : \mathbb{D} \to D$ whose preimage $\phi_1^{-1}(\gamma_1)$ accumulates at a point
$t_0 \in \mathbb{D}$, there is a complex geodesic $\phi_2 : \mathbb{D} \to G$ with
$f(\phi_1(\mathbb{D})) \subseteq \phi_2(\mathbb{D})$. -/
theorem stronglyLinearlyConvex_complexGeodesic_preserved_of_gp {n : ℕ}
    {D G : Set (EuclideanSpace ℂ (Fin n))}
    (hD : IsStronglyLinearlyConvex D) (hG : IsStronglyLinearlyConvex G)
    {F₁ F₂ : Set (Set (EuclideanSpace ℂ (Fin n)))}
    (hF₁ : ∀ γ ∈ F₁, IsKobayashiGeodesicLine D γ)
    (hF₂ : ∀ γ ∈ F₂, IsKobayashiGeodesicLine G γ)
    (hLempert₂ : HasLempertComplexGeodesics G F₂)
    {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hf : IsGeodesicPreserving D G F₁ F₂ f)
    {γ₁ : Set (EuclideanSpace ℂ (Fin n))} (hγ₁ : γ₁ ∈ F₁)
    {φ₁ : ℂ → EuclideanSpace ℂ (Fin n)} (hφ₁ : IsComplexGeodesic D φ₁)
    {t₀ : ℂ} (ht₀ : t₀ ∈ ball (0 : ℂ) 1)
    (hfreq : ∃ᶠ t in 𝓝[≠] t₀, φ₁ t ∈ γ₁) :
    ∃ φ₂ : ℂ → EuclideanSpace ℂ (Fin n),
      IsComplexGeodesic G φ₂ ∧ f '' (φ₁ '' ball (0 : ℂ) 1) ⊆ φ₂ '' ball (0 : ℂ) 1 := by
  obtain ⟨γ₂, hγ₂, hsub₁₂⟩ := hf.2.2 γ₁ hγ₁
  obtain ⟨S₂, ⟨φ₂, hφ₂, hφ₂_img, m, h, hh_diff, hS₂_eq⟩, hsub₂⟩ := hLempert₂ γ₂ hγ₂
  refine ⟨φ₂, hφ₂, ?_⟩
  have hvanish : ∀ j : Fin m, ∀ t ∈ ball (0 : ℂ) 1, h j (f (φ₁ t)) = 0 := by
    intro j
    have hg_diff : DifferentiableOn ℂ (fun t : ℂ ↦ h j (f (φ₁ t))) (ball (0 : ℂ) 1) := by
      intro t ht
      have hh_at : DifferentiableAt ℂ (h j) (f (φ₁ t)) :=
        (hh_diff j).differentiableAt (hG.1.mem_nhds (hf.2.1 (hφ₁.2.1 ht)))
      have hf_at : DifferentiableAt ℂ f (φ₁ t) :=
        hf.1.differentiableAt (hD.1.mem_nhds (hφ₁.2.1 ht))
      exact (hh_at.comp (φ₁ t) hf_at).differentiableWithinAt.comp t (hφ₁.1 t ht)
        (mapsTo_univ _ _)
    have hg_an : AnalyticOnNhd ℂ (fun t : ℂ ↦ h j (f (φ₁ t))) (ball (0 : ℂ) 1) :=
      hg_diff.analyticOnNhd isOpen_ball
    obtain ⟨_, _, hγ₁D, _⟩ := hF₁ γ₁ hγ₁
    obtain ⟨_, _, hγ₂G, _⟩ := hF₂ γ₂ hγ₂
    have hfreq_j : ∃ᶠ t in 𝓝[≠] t₀, h j (f (φ₁ t)) = 0 := by
      refine hfreq.mono fun t ht ↦ ?_
      have hφt_D : φ₁ t ∈ D := hγ₁D ht
      have hft_γ₂ : f (φ₁ t) ∈ γ₂ := hsub₁₂ ⟨φ₁ t, ht, rfl⟩
      have hft_G : f (φ₁ t) ∈ G := hγ₂G hft_γ₂
      have hmem_S₂ : f (φ₁ t) ∈ S₂ := hsub₂ hft_γ₂
      rw [hS₂_eq] at hmem_S₂
      exact (⟨hφt_D, hft_G, hmem_S₂.2 j⟩ : φ₁ t ∈ D ∧ f (φ₁ t) ∈ G ∧ h j (f (φ₁ t)) = 0).2.2
    exact hg_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected ht₀ hfreq_j
  rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  rw [hφ₂_img, hS₂_eq]
  exact ⟨hf.2.1 (hφ₁.2.1 ht), fun j ↦ hvanish j t ht⟩

/-! ### 3. Cayley transform biholomorphism `prodEuclideanBall E ↔ siegelDomainBall E` -/

theorem isOpen_siegelDomainBall (E : Type*) [SeminormedAddCommGroup E] :
    IsOpen (siegelDomainBall E) :=
  isOpen_lt ((continuous_norm.comp continuous_snd).pow 2)
    (Complex.continuous_im.comp continuous_fst)

private lemma one_sub_fst_ne_zero {E : Type*} [SeminormedAddCommGroup E]
    {p : ℂ × E} (hp : p ∈ prodEuclideanBall E) : 1 - p.1 ≠ 0 := by
  intro h0
  have h1 : p.1 = 1 := (sub_eq_zero.mp h0).symm
  simp only [prodEuclideanBall, mem_ofPred_eq, h1, norm_one, one_pow] at hp
  nlinarith [sq_nonneg ‖p.2‖]

private lemma i_add_fst_ne_zero {E : Type*} [SeminormedAddCommGroup E]
    {q : ℂ × E} (hq : q ∈ siegelDomainBall E) : I + q.1 ≠ 0 := by
  intro h0
  have him := congrArg Complex.im h0
  simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at him
  rw [mem_siegelDomainBall_iff] at hq
  nlinarith [sq_nonneg ‖q.2‖]

theorem mapsTo_ballCayley {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    MapsTo (ballCayley : ℂ × E → ℂ × E) (prodEuclideanBall E) (siegelDomainBall E) := by
  intro p hp
  have h1z : 1 - p.1 ≠ 0 := one_sub_fst_ne_zero hp
  have hden_pos : 0 < Complex.normSq (1 - p.1) := Complex.normSq_pos.mpr h1z
  rw [mem_siegelDomainBall_iff, ballCayley_apply]
  have him_eq : (I * (1 + p.1) / (1 - p.1)).im = (1 - ‖p.1‖ ^ 2) / Complex.normSq (1 - p.1) := by
    rw [mul_div_assoc, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, zero_add, one_mul,
      Complex.div_re, ← add_div]
    congr 1
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hnorm_eq : ‖(I / (1 - p.1)) • p.2‖ ^ 2 = ‖p.2‖ ^ 2 / Complex.normSq (1 - p.1) := by
    rw [norm_smul, norm_div, Complex.norm_I, one_div, mul_pow, inv_pow,
      ← Complex.normSq_eq_norm_sq, inv_mul_eq_div]
  rw [him_eq, hnorm_eq, div_lt_div_iff_of_pos_right hden_pos]
  simp only [prodEuclideanBall, mem_ofPred_eq] at hp
  linarith

theorem mapsTo_ballCayleyInv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    MapsTo (ballCayleyInv : ℂ × E → ℂ × E) (siegelDomainBall E) (prodEuclideanBall E) := by
  intro q hq
  have hiw : I + q.1 ≠ 0 := i_add_fst_ne_zero hq
  have hden_pos : 0 < Complex.normSq (I + q.1) := Complex.normSq_pos.mpr hiw
  simp only [prodEuclideanBall, mem_ofPred_eq, ballCayleyInv_apply]
  have hfst : 2 * q.1 / (I + q.1) - 1 = (q.1 - I) / (I + q.1) := by
    rw [div_sub_one hiw]; congr 1; ring
  rw [hfst, norm_div, norm_smul, norm_div, Complex.norm_ofNat, div_pow, mul_pow, div_pow,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, div_mul_eq_mul_div, ← add_div,
    div_lt_one hden_pos]
  have hdiff : Complex.normSq (I + q.1) - (Complex.normSq (q.1 - I) + (2 : ℝ) ^ 2 * ‖q.2‖ ^ 2) =
      4 * (q.1.im - ‖q.2‖ ^ 2) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.I_re, Complex.I_im]
    ring
  rw [mem_siegelDomainBall_iff] at hq
  linarith

theorem differentiableOn_ballCayley {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    DifferentiableOn ℂ (ballCayley : ℂ × E → ℂ × E) (prodEuclideanBall E) := by
  intro p hp
  have h1z : 1 - p.1 ≠ 0 := one_sub_fst_ne_zero hp
  have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ I * (1 + z) / (1 - z)) p.1 :=
    (((differentiable_const I).mul
      ((differentiable_const 1).add differentiable_id)).differentiableAt).div
      (((differentiable_const 1).sub differentiable_id).differentiableAt) h1z
  have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ I / (1 - z)) p.1 :=
    (differentiable_const I).differentiableAt.div
      (((differentiable_const 1).sub differentiable_id).differentiableAt) h1z
  exact ((h1.comp p differentiableAt_fst).prodMk
    ((h2.comp p differentiableAt_fst).smul differentiableAt_snd)).differentiableWithinAt

theorem differentiableOn_ballCayleyInv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    DifferentiableOn ℂ (ballCayleyInv : ℂ × E → ℂ × E) (siegelDomainBall E) := by
  intro q hq
  have hiw : I + q.1 ≠ 0 := i_add_fst_ne_zero hq
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ 2 * w / (I + w) - 1) q.1 :=
    ((((differentiable_const 2).mul differentiable_id).differentiableAt).div
      (((differentiable_const I).add differentiable_id).differentiableAt) hiw).sub
      (differentiable_const 1).differentiableAt
  have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ 2 / (I + w)) q.1 :=
    (differentiable_const 2).differentiableAt.div
      (((differentiable_const I).add differentiable_id).differentiableAt) hiw
  exact ((h1.comp q differentiableAt_fst).prodMk
    ((h2.comp q differentiableAt_fst).smul differentiableAt_snd)).differentiableWithinAt

theorem leftInvOn_ballCayley {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    LeftInvOn (ballCayleyInv : ℂ × E → ℂ × E) ballCayley (prodEuclideanBall E) := by
  intro p hp
  have h1z : 1 - p.1 ≠ 0 := one_sub_fst_ne_zero hp
  have hden : I + I * (1 + p.1) / (1 - p.1) ≠ 0 := by
    have heq : I + I * (1 + p.1) / (1 - p.1) = 2 * I / (1 - p.1) := by field_simp [h1z]; ring
    rw [heq]; exact div_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) h1z
  simp only [ballCayley_apply, ballCayleyInv_apply]
  ext
  · dsimp only; field_simp [h1z, hden]; ring
  · dsimp only; rw [smul_smul]; convert one_smul ℂ p.2; field_simp [h1z, hden]; ring

theorem rightInvOn_ballCayley {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    RightInvOn (ballCayleyInv : ℂ × E → ℂ × E) ballCayley (siegelDomainBall E) := by
  intro q hq
  have hiw : I + q.1 ≠ 0 := i_add_fst_ne_zero hq
  have heq : 1 - (2 * q.1 / (I + q.1) - 1) = 2 * I / (I + q.1) := by field_simp [hiw]; ring
  simp only [ballCayley_apply, ballCayleyInv_apply]
  ext
  · dsimp only; rw [heq]; field_simp [hiw, I_ne_zero]; ring
  · dsimp only; rw [heq, smul_smul]; convert one_smul ℂ q.2
    field_simp [hiw, I_ne_zero]

theorem siegelVerticalGeodesics_subset (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {γ : Set (ℂ × E)} (hγ : γ ∈ siegelVerticalGeodesics E) : γ ⊆ siegelDomainBall E := by
  rcases hγ with ⟨x, α, rfl⟩
  rintro _ ⟨t, ht, rfl⟩
  rw [mem_siegelDomainBall_iff]
  simpa [norm_smul] using ht

theorem ballGeodesicsThroughE1_eq (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ballGeodesicsThroughE1 E = imageFamily ballCayleyInv (siegelVerticalGeodesics E) :=
  rfl

theorem ballCayley_image_complexSlice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (α : E) :
    ballCayley '' (prodEuclideanBall E ∩ {p : ℂ × E | p.2 = (p.1 - 1) • (-α)}) =
      siegelDomainBall E ∩ {q : ℂ × E | q.2 = I • α} := by
  ext q
  simp only [mem_image, mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨p, ⟨hp, hp2⟩, rfl⟩
    refine ⟨mapsTo_ballCayley hp, ?_⟩
    have h1z : 1 - p.1 ≠ 0 := one_sub_fst_ne_zero hp
    simp only [ballCayley_apply, hp2, smul_smul, smul_neg, ← neg_smul]
    congr 1; field_simp [h1z]; ring
  · rintro ⟨hq, hq2⟩
    refine ⟨ballCayleyInv q, ⟨mapsTo_ballCayleyInv hq, ?_⟩, rightInvOn_ballCayley hq⟩
    have hiw : I + q.1 ≠ 0 := i_add_fst_ne_zero hq
    simp only [ballCayleyInv_apply, hq2, smul_smul, smul_neg, ← neg_smul]
    congr 1; field_simp [hiw]; ring

/-! ### 4. Preservation of complex geodesics through boundary points (Theorem 17) -/

theorem differentiable_withLp_toLp (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    Differentiable ℂ (WithLp.toLp 2 : ℂ × E → WithLp 2 (ℂ × E)) := by
  refine IsBoundedLinearMap.differentiable
    ⟨⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩, ⟨Real.sqrt 2, Real.sqrt_pos.mpr (by norm_num), fun p ↦ ?_⟩⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
    WithLp.prod_norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by norm_num)]
  change ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ 2 * ‖p‖ ^ 2
  have h1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
  have h2 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
  nlinarith [norm_nonneg p.1, norm_nonneg p.2]

theorem differentiable_withLp_ofLp (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    Differentiable ℂ (WithLp.ofLp : WithLp 2 (ℂ × E) → ℂ × E) := by
  refine IsBoundedLinearMap.differentiable
    ⟨⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩, ⟨1, zero_lt_one, fun x ↦ ?_⟩⟩
  rw [one_mul, Prod.norm_def, max_le_iff]
  have hsq : ‖(WithLp.ofLp x).1‖ ^ 2 + ‖(WithLp.ofLp x).2‖ ^ 2 = ‖x‖ ^ 2 :=
    (WithLp.prod_norm_sq_eq_of_L2 x).symm
  constructor
  · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by nlinarith [sq_nonneg ‖(WithLp.ofLp x).2‖])
  · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by nlinarith [sq_nonneg ‖(WithLp.ofLp x).1‖])

theorem ballGeodesicsThroughE1_subset_ball (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {γ : Set (ℂ × E)} (hγ : γ ∈ ballGeodesicsThroughE1 E) : γ ⊆ prodEuclideanBall E := by
  rcases hγ with ⟨γ', hγ', rfl⟩
  rintro _ ⟨q, hq, rfl⟩
  exact mapsTo_ballCayleyInv (siegelVerticalGeodesics_subset E hγ' hq)

/-- Theorem 17 at $e_1 = (1, 0)$ (`main__3_.tex:309-322`): any geodesic-preserving map
`f ∈ GP(𝔊^{𝔹^n}_{e_1})` maps every complex geodesic slice through $e_1$ into another complex
geodesic slice through $e_1$. -/
theorem gp_ball_e1_preserves_complexGeodesics {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {f : ℂ × E → ℂ × E}
    (hf : IsGeodesicPreserving (prodEuclideanBall E) (prodEuclideanBall E)
      (ballGeodesicsThroughE1 E) (ballGeodesicsThroughE1 E) f)
    (α : E) :
    ∃ α' : E,
      f '' (prodEuclideanBall E ∩ {p : ℂ × E | p.2 = (p.1 - 1) • α}) ⊆
        prodEuclideanBall E ∩ {p : ℂ × E | p.2 = (p.1 - 1) • α'} := by
  let γ₁ : Set (ℂ × E) := ballCayleyInv '' siegelVerticalGeodesic 0 (-α)
  obtain ⟨_, ⟨_, ⟨x', α'', rfl⟩, rfl⟩, hsub⟩ :=
    hf.2.2 γ₁ ⟨siegelVerticalGeodesic 0 (-α), ⟨0, -α, rfl⟩, rfl⟩
  refine ⟨-α'', ?_⟩
  let eLp := WithLp.equiv 2 (ℂ × E)
  let fLp : WithLp 2 (ℂ × E) → WithLp 2 (ℂ × E) := fun x ↦ eLp.symm (f (eLp x))
  have hfLp_diff : DifferentiableOn ℂ fLp (ball (0 : WithLp 2 (ℂ × E)) 1) :=
    (differentiable_withLp_toLp E).comp_differentiableOn
      (hf.1.comp (differentiable_withLp_ofLp E).differentiableOn
        (fun x hx ↦ (withLp_mem_ball_iff x).mp hx))
  have hfLp_maps : MapsTo fLp (ball (0 : WithLp 2 (ℂ × E)) 1) (ball (0 : WithLp 2 (ℂ × E)) 1) :=
    fun x hx ↦ (withLp_mem_ball_iff _).mpr (hf.2.1 ((withLp_mem_ball_iff x).mp hx))
  let t₀ : ℝ := ‖α‖ ^ 2 + 1
  have ht₀_pos : 0 < t₀ := by positivity
  let s₀ : ℝ := (t₀ - 1) / (t₀ + 1)
  let z₀ : WithLp 2 (ℂ × E) := eLp.symm ((s₀ : ℂ), ((s₀ - 1 : ℝ) : ℂ) • α)
  let w₁ : WithLp 2 (ℂ × E) := eLp.symm ((1 : ℂ), α)
  let δ : ℝ := 1 / (t₀ * (t₀ + 1))
  have hδ_pos : 0 < δ := by positivity
  have hs_in_gamma : ∀ s : ℝ, (‖α‖ ^ 2 - 1) / (‖α‖ ^ 2 + 1) < s → s < 1 →
      ((s : ℂ), ((s - 1 : ℝ) : ℂ) • α) ∈ γ₁ := by
    intro s hs_lo hs_hi
    have h1s : 0 < 1 - s := by linarith
    let t : ℝ := (1 + s) / (1 - s)
    have ht_gt : ‖α‖ ^ 2 < t := by
      rw [lt_div_iff₀ h1s]; rw [div_lt_iff₀ (by positivity)] at hs_lo; nlinarith
    refine ⟨((0 : ℝ) + I * (t : ℂ), I • (-α)), ⟨t, by simpa [norm_neg] using ht_gt, rfl⟩, ?_⟩
    have hit_ne : I + I * (t : ℂ) ≠ 0 := by
      have : I + I * (t : ℂ) = I * ((1 + t : ℝ) : ℂ) := by push_cast; ring
      rw [this]
      exact mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith [sq_nonneg ‖α‖]))
    have h1t : (1 : ℂ) + (t : ℂ) ≠ 0 := by
      exact_mod_cast (by linarith [sq_nonneg ‖α‖] : 1 + t ≠ 0)
    have ht1 : (t : ℂ) + 1 ≠ 0 := by
      exact_mod_cast (by linarith [sq_nonneg ‖α‖] : t + 1 ≠ 0)
    simp only [ballCayleyInv_apply]
    ext
    · dsimp only
      rw [Complex.ofReal_zero, zero_add]
      have : 2 * (I * (t : ℂ)) / (I + I * (t : ℂ)) - 1 = (((t - 1) / (t + 1) : ℝ) : ℂ) := by
        push_cast; field_simp [hit_ne, h1t, ht1]; ring
      rw [this]; congr 1; dsimp [t]; field_simp [h1s.ne']; ring
    · dsimp only
      rw [Complex.ofReal_zero, zero_add, smul_smul, smul_neg, ← neg_smul]
      congr 1
      dsimp [t]; push_cast
      have h1sc : (1 : ℂ) - (s : ℂ) ≠ 0 := by exact_mod_cast h1s.ne'
      have hit_ne' : I + I * ((1 + (s : ℂ)) / (1 - (s : ℂ))) ≠ 0 := by simpa [t] using hit_ne
      field_simp [hit_ne', h1sc]; ring
  have hseg_in : ∀ r ∈ Ioo (-δ) δ, z₀ + (r : ℂ) • w₁ ∈ ball (0 : WithLp 2 (ℂ × E)) 1 →
      eLp (z₀ + (r : ℂ) • w₁) ∈ γ₁ := by
    intro r hr _
    have hs_eq : eLp (z₀ + (r : ℂ) • w₁) =
        (((s₀ + r : ℝ) : ℂ), (((s₀ + r) - 1 : ℝ) : ℂ) • α) := by
      ext
      · simp [eLp, z₀, w₁]
      · simp only [eLp, z₀, w₁, WithLp.equiv_apply, WithLp.equiv_symm_apply, WithLp.ofLp_add,
          WithLp.ofLp_smul, Prod.snd_add, Prod.smul_snd]
        push_cast; module
    rw [hs_eq]
    refine hs_in_gamma (s₀ + r) ?_ ?_
    · have h1 : (‖α‖ ^ 2 - 1) / (‖α‖ ^ 2 + 1) = (t₀ - 2) / t₀ := by dsimp [t₀]; ring_nf
      rw [h1]
      have h2 : (t₀ - 2) / t₀ < s₀ - δ := by
        dsimp [s₀, δ]
        rw [div_sub_div _ _ (by positivity) (by positivity),
          div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg t₀]
      linarith [hr.1]
    · have ht₀_ge : 1 ≤ t₀ := by dsimp [t₀]; linarith [sq_nonneg ‖α‖]
      have h2 : s₀ + δ < 1 := by
        dsimp [s₀, δ]
        rw [div_add_div _ _ (by positivity) (by positivity), div_lt_one (by positivity)]
        nlinarith [sq_nonneg t₀, ht₀_ge]
      linarith [hr.2]
  have hz₀_mem : z₀ ∈ ball (0 : WithLp 2 (ℂ × E)) 1 ∩
      {x : WithLp 2 (ℂ × E) | ∃ c : ℂ, x = eLp.symm (1, 0) + c • eLp.symm (1, α)} := by
    have hz₀_γ : eLp z₀ ∈ γ₁ := by
      have hs₀_lo : (‖α‖ ^ 2 - 1) / (‖α‖ ^ 2 + 1) < s₀ := by
        dsimp [s₀, t₀]
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg ‖α‖]
      have hs₀_hi : s₀ < 1 := by
        dsimp [s₀]; rw [div_lt_one (by positivity)]; linarith
      simpa [eLp, z₀] using hs_in_gamma s₀ hs₀_lo hs₀_hi
    refine ⟨(withLp_mem_ball_iff z₀).mpr (ballGeodesicsThroughE1_subset_ball E
      ⟨siegelVerticalGeodesic 0 (-α), ⟨0, -α, rfl⟩, rfl⟩ hz₀_γ), ((s₀ : ℂ) - 1), ?_⟩
    apply eLp.injective
    ext
    · simp [eLp, z₀]
    · simp only [eLp, z₀, WithLp.equiv_apply, WithLp.equiv_symm_apply,
        WithLp.ofLp_add, WithLp.ofLp_smul, Prod.snd_add, Prod.smul_snd, zero_add]
      push_cast; rfl
  have hsub_lp := complexLine_slice_preserved_of_realSeg hfLp_diff hfLp_maps
    (p₁ := eLp.symm (1, 0)) (v₁ := eLp.symm (1, α))
    (p₂ := eLp.symm (1, 0)) (v₂ := eLp.symm (1, -α'')) (w₁ := w₁)
    hz₀_mem
    (fun h0 ↦ by
      have := congrArg (fun x : WithLp 2 (ℂ × E) ↦ (eLp x).1) h0
      simp [eLp, w₁] at this)
    ⟨1, (one_smul ℂ w₁).symm⟩ hδ_pos (fun r hr hball ↦ by
      have hf_mem := hsub ⟨eLp (z₀ + (r : ℂ) • w₁), hseg_in r hr hball, rfl⟩
      rcases hf_mem with ⟨q, hq, hq_eq⟩
      have hq_dom : q ∈ siegelDomainBall E :=
        siegelVerticalGeodesics_subset E ⟨x', α'', rfl⟩ hq
      have hq_snd : q.2 = I • α'' := by rcases hq with ⟨t, _, rfl⟩; rfl
      rcases (ballCayley_image_complexSlice α'').symm.subset ⟨hq_dom, hq_snd⟩ with
        ⟨p', hp', hp'_eq⟩
      have hfp_eq : f (eLp (z₀ + (r : ℂ) • w₁)) = p' := by
        rw [← hq_eq, ← hp'_eq, leftInvOn_ballCayley hp'.1]
      have hfp_ball : f (eLp (z₀ + (r : ℂ) • w₁)) ∈ prodEuclideanBall E := hfp_eq ▸ hp'.1
      refine ⟨(withLp_mem_ball_iff _).mpr hfp_ball, (f (eLp (z₀ + (r : ℂ) • w₁))).1 - 1, ?_⟩
      apply eLp.injective
      ext
      · simp [fLp, eLp]
      · dsimp only [fLp]
        rw [Equiv.apply_symm_apply, hfp_eq]
        simp only [eLp, WithLp.equiv_apply, WithLp.equiv_symm_apply, WithLp.ofLp_add,
          WithLp.ofLp_smul, Prod.snd_add, Prod.smul_snd, zero_add]
        exact hp'.2)
  rintro _ ⟨p, ⟨hp_ball, hp_slice⟩, rfl⟩
  have hp_lp : eLp.symm p ∈ ball (0 : WithLp 2 (ℂ × E)) 1 ∩
      {x : WithLp 2 (ℂ × E) | ∃ c : ℂ, x = eLp.symm (1, 0) + c • eLp.symm (1, α)} := by
    refine ⟨(withLp_mem_ball_iff _).mpr hp_ball, p.1 - 1, ?_⟩
    apply eLp.injective
    ext
    · simp [eLp]
    · simp only [eLp, WithLp.equiv_apply, WithLp.equiv_symm_apply,
        WithLp.ofLp_add, WithLp.ofLp_smul, Prod.snd_add, Prod.smul_snd, zero_add]
      exact hp_slice
  obtain ⟨hf_ball, c, hc⟩ := hsub_lp ⟨eLp.symm p, hp_lp, rfl⟩
  refine ⟨(withLp_mem_ball_iff _).mp hf_ball, ?_⟩
  have h1 : (f p).1 = 1 + c := by
    simpa [fLp, eLp] using congrArg (fun x : WithLp 2 (ℂ × E) ↦ (eLp x).1) hc
  have h2 : (f p).2 = c • (-α'') := by
    simpa [fLp, eLp] using congrArg (fun x : WithLp 2 (ℂ × E) ↦ (eLp x).2) hc
  have hc_eq : c = (f p).1 - 1 := by linear_combination -h1
  rw [mem_ofPred_eq, h2, hc_eq]

/-- Theorem 17 for an arbitrary boundary basepoint `a` (`main__3_.tex:309-322`), parameterized by
a unitary linear isometry `U : H ≃ₗᵢ[ℂ] WithLp 2 (ℂ × E)` sending
`a ↦ WithLp.toLp 2 (1, 0)`. -/
theorem gp_ball_boundary_preserves_complexGeodesics {H E : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : H ≃ₗᵢ[ℂ] WithLp 2 (ℂ × E)) {a : H} (ha : U a = WithLp.toLp 2 (1, 0))
    {f : H → H}
    (hf : IsGeodesicPreserving (ball (0 : H) 1) (ball (0 : H) 1)
      (imageFamily (U.symm ∘ WithLp.toLp 2) (ballGeodesicsThroughE1 E))
      (imageFamily (U.symm ∘ WithLp.toLp 2) (ballGeodesicsThroughE1 E)) f)
    (α : E) :
    ∃ α' : E,
      f '' (ball (0 : H) 1 ∩ {z : H | ∃ c : ℂ, z = a + c • U.symm (WithLp.toLp 2 (1, α))}) ⊆
        ball (0 : H) 1 ∩ {z : H | ∃ c : ℂ, z = a + c • U.symm (WithLp.toLp 2 (1, α'))} := by
  let Φ : ℂ × E → H := U.symm ∘ WithLp.toLp 2
  let ΦInv : H → ℂ × E := WithLp.ofLp ∘ U
  have hΦ_diff : Differentiable ℂ Φ :=
    U.symm.toContinuousLinearEquiv.differentiable.comp (differentiable_withLp_toLp E)
  have hΦInv_diff : Differentiable ℂ ΦInv :=
    (differentiable_withLp_ofLp E).comp U.toContinuousLinearEquiv.differentiable
  have hΦ_maps : MapsTo Φ (prodEuclideanBall E) (ball (0 : H) 1) := fun p hp ↦ by
    dsimp only [Φ, Function.comp_apply]
    rw [mem_ball_zero_iff, U.symm.norm_map]
    exact mem_ball_zero_iff.mp ((withLp_mem_ball_iff (WithLp.toLp 2 p)).mpr hp)
  have hΦInv_maps : MapsTo ΦInv (ball (0 : H) 1) (prodEuclideanBall E) := fun z hz ↦ by
    dsimp only [ΦInv, Function.comp_apply]
    rw [← withLp_mem_ball_iff (U z), mem_ball_zero_iff, U.norm_map]
    exact mem_ball_zero_iff.mp hz
  have hconj : IsGeodesicPreserving (prodEuclideanBall E) (prodEuclideanBall E)
      (ballGeodesicsThroughE1 E) (ballGeodesicsThroughE1 E) (ΦInv ∘ f ∘ Φ) :=
    (isGeodesicPreserving_conj_iff
      hΦ_diff.differentiableOn hΦ_maps hΦInv_diff.differentiableOn hΦInv_maps
      (fun z _ ↦ by simp [Φ, ΦInv])
      hΦ_diff.differentiableOn hΦInv_diff.differentiableOn hΦInv_maps
      (fun p _ ↦ by simp [Φ, ΦInv]) (fun z _ ↦ by simp [Φ, ΦInv])
      (fun _ hγ ↦ ballGeodesicsThroughE1_subset_ball E hγ)
      (fun _ hγ ↦ ballGeodesicsThroughE1_subset_ball E hγ)
      hf.2.1).mp hf
  obtain ⟨α', hα'⟩ := gp_ball_e1_preserves_complexGeodesics hconj α
  refine ⟨α', ?_⟩
  rintro _ ⟨z, ⟨hz_ball, c, rfl⟩, rfl⟩
  have hp_mem : ΦInv (a + c • U.symm (WithLp.toLp 2 (1, α))) ∈
      prodEuclideanBall E ∩ {p : ℂ × E | p.2 = (p.1 - 1) • α} := by
    refine ⟨hΦInv_maps hz_ball, ?_⟩
    have hval : ΦInv (a + c • U.symm (WithLp.toLp 2 (1, α))) = (1 + c, c • α) := by
      simp only [ΦInv, Function.comp_apply, map_add, ha, map_smul, U.apply_symm_apply,
        WithLp.ofLp_add, WithLp.ofLp_smul]
      ext <;> simp [smul_eq_mul]
    simp [hval]
  have himg := hα' ⟨_, hp_mem, rfl⟩
  refine ⟨hf.2.1 hz_ball, (ΦInv (f (a + c • U.symm (WithLp.toLp 2 (1, α))))).1 - 1, ?_⟩
  apply U.injective
  rw [map_add, ha, map_smul, U.apply_symm_apply]
  apply (WithLp.equiv 2 (ℂ × E)).injective
  ext
  · simp [ΦInv]
  · have hΦ_id : Φ (ΦInv (a + c • U.symm (WithLp.toLp 2 (1, α)))) =
        a + c • U.symm (WithLp.toLp 2 (1, α)) := by
      dsimp only [Φ, ΦInv, Function.comp_apply]
      rw [WithLp.toLp_ofLp, U.symm_apply_apply]
    have himg2 := himg.2
    dsimp only [Function.comp_apply] at himg2
    rw [hΦ_id] at himg2
    simp only [ΦInv, Function.comp_apply, WithLp.equiv_apply, WithLp.ofLp_add,
      WithLp.ofLp_smul, Prod.snd_add, Prod.smul_snd, zero_add]
    exact himg2

end Papers.arxiv_2509_17814
