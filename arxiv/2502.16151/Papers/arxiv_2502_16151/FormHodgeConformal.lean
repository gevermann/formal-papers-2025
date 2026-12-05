module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvester G. A. Borsboom, Hessel B.
   Posthuma, "Global Gauge Symmetries and Spatial Asymptotic Boundary Conditions in Yang-Mills
   Theory", arXiv:2502.16151, https://arxiv.org/abs/2502.16151v4, DOI:
   https://doi.org/10.21468/SciPostPhys.20.6.185. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Geometry.Manifold.Riemannian.HodgeStar

/-!
# Algebraic Conformal Scaling of the Hodge Star

Formalization of the linear-algebraic conformal rescaling law for the Hodge star operator on
oriented inner product spaces (`SciPostversion2__1_.tex:483-490`):

* `formHodgeStar_conformal_rescale`: `⋆₂ β = c^(m - 2k) • ((e⁻¹)^* ⋆₁ (e^* β))`.
-/

public section

noncomputable section

open Bundle Manifold Metric Module Set
open scoped ContDiff Manifold RealInnerProductSpace

namespace Papers.arxiv_2502_16151

/-- **Algebraic conformal scaling of the Hodge star**: if `e : V₁ ≃L[ℝ] V₂` satisfies
`⟪e u, e v⟫ = c² ⟪u, v⟫` (`c > 0`) and maps `o₁` to `o₂` on `m`-dimensional spaces, then on
`k`-forms (`k + l = m`), `⋆₂ β = c^(m - 2k) • ((e⁻¹)^* ⋆₁ (e^* β))`. -/
theorem formHodgeStar_conformal_rescale
    {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [FiniteDimensional ℝ V₂] {m k l : ℕ}
    [Fact (Module.finrank ℝ V₁ = m)] [Fact (Module.finrank ℝ V₂ = m)]
    (hkl₁ : k + l = Module.finrank ℝ V₁) (hkl₂ : k + l = Module.finrank ℝ V₂)
    (o₁ : Orientation ℝ V₁ (Fin m)) (o₂ : Orientation ℝ V₂ (Fin m)) (e : V₁ ≃L[ℝ] V₂) {c : ℝ}
    (hc : 0 < c) (he : ∀ u v : V₁, ⟪e u, e v⟫ = c ^ 2 * ⟪u, v⟫)
    (ho : Orientation.map (Fin m) e.toLinearEquiv o₁ = o₂) (β : V₂ [⋀^Fin k]→L[ℝ] ℝ) :
    o₂.formHodgeStar hkl₂ β = c ^ ((m : ℤ) - 2 * (k : ℤ)) • ((o₁.formHodgeStar hkl₁
      (β.compContinuousLinearMap e.toContinuousLinearMap)).compContinuousLinearMap
        e.symm.toContinuousLinearMap) := by
  let φ_fun : V₁ →ₗ[ℝ] V₂ := (c⁻¹ : ℝ) • e.toLinearMap
  have hφ_norm (u : V₁) : ‖φ_fun u‖ = ‖u‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]; change ⟪c⁻¹ • e u, c⁻¹ • e u⟫ = ⟪u, u⟫
    rw [real_inner_smul_left, real_inner_smul_right, he u u]; field_simp [hc.ne']
  let φ : V₁ ≃ₗᵢ[ℝ] V₂ := ({ toLinearMap := φ_fun, norm_map' := hφ_norm } :
    V₁ →ₗᵢ[ℝ] V₂).toLinearIsometryEquiv
    ((Fact.out : Module.finrank ℝ V₁ = m).trans (Fact.out : Module.finrank ℝ V₂ = m).symm)
  have hφ_symm (v : V₂) : φ.symm v = c • e.symm v := φ.injective <| by
    change φ (φ.symm v) = c⁻¹ • e (c • e.symm v)
    rw [φ.apply_symm_apply, map_smul, e.apply_symm_apply, smul_smul, inv_mul_cancel₀ hc.ne',
      one_smul]
  have hmap_φ : Orientation.map (Fin m) φ.toLinearEquiv o₁ = o₂ := by
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have : Subsingleton V₂ := Module.finrank_zero_iff.mp (Fact.out : Module.finrank ℝ V₂ = 0)
      exact (congrArg (fun f ↦ Orientation.map (Fin 0) f o₁)
        (LinearEquiv.ext fun _ ↦ Subsingleton.elim _ _)).trans ho
    · have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm_pos
      let b₀ := o₁.someBasis ((Fintype.card_fin m).trans (Fact.out : Module.finrank ℝ V₁ = m).symm)
      have hb₀ : b₀.orientation = o₁ := Orientation.someBasis_orientation _ _
      let w : Fin m → ℝˣ := fun _ ↦ Units.mk0 c⁻¹ (inv_ne_zero hc.ne')
      have hw : b₀.map φ.toLinearEquiv = (b₀.map e.toLinearEquiv).unitsSMul w := by
        ext i; rw [Module.Basis.unitsSMul_apply, Module.Basis.map_apply, Module.Basis.map_apply,
          Units.smul_def, Units.val_mk0]; rfl
      have hscale : (b₀.map φ.toLinearEquiv).orientation =
          (b₀.map e.toLinearEquiv).orientation := by
        rw [hw, Module.Basis.orientation_unitsSMul, units_smul_eq_self_iff,
          Units.val_inv_eq_inv_val, Units.coe_prod]
        exact inv_pos.mpr (Finset.prod_pos fun _ _ ↦ inv_pos.mpr hc)
      rw [← hb₀, ← Module.Basis.orientation_map, hscale, Module.Basis.orientation_map, hb₀, ho]
  have hvol (u : Fin m → V₁) : o₂.volumeForm (e ∘ u) = c ^ m * o₁.volumeForm u := by
    rw [← hmap_φ, Orientation.volumeForm_map, show φ.symm ∘ (e ∘ u) =
      fun i ↦ (fun _ : Fin m ↦ c) i • u i from funext fun i ↦ by simp [hφ_symm],
      o₁.volumeForm.map_smul_univ (fun _ : Fin m ↦ c) u]; simp [smul_eq_mul]
  let b₁ : OrthonormalBasis (Fin m) ℝ V₁ := (stdOrthonormalBasis ℝ V₁).reindex (finCongr Fact.out)
  let b₂ : OrthonormalBasis (Fin m) ℝ V₂ := b₁.map φ
  have hinner (α γ : V₂ [⋀^Fin k]→L[ℝ] ℝ) : TauCeti.alternatingFormInner V₂ k α γ =
      c ^ (-2 * (k : ℤ)) * TauCeti.alternatingFormInner V₁ k
        (α.compContinuousLinearMap e.toContinuousLinearMap)
        (γ.compContinuousLinearMap e.toContinuousLinearMap) := by
    rw [TauCeti.alternatingFormInner_eq_sum b₂, TauCeti.alternatingFormInner_eq_sum b₁,
      Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hb₂_eq : b₂ ∘ powersetCard.ofFinEmbEquiv.symm s =
        fun i ↦ c⁻¹ • e (b₁ (powersetCard.ofFinEmbEquiv.symm s i)) :=
      funext fun i ↦ by simp [b₂, OrthonormalBasis.map_apply, φ, φ_fun]
    have hmul (ψ : V₂ [⋀^Fin k]→L[ℝ] ℝ) :
        ψ (fun i ↦ c⁻¹ • e (b₁ (powersetCard.ofFinEmbEquiv.symm s i))) = (c⁻¹) ^ k *
          (ψ.compContinuousLinearMap e.toContinuousLinearMap)
            (b₁ ∘ powersetCard.ofFinEmbEquiv.symm s) := by
      change ψ.toMultilinearMap (fun i ↦ (fun _ : Fin k ↦ c⁻¹) i • _) = _
      rw [ψ.toMultilinearMap.map_smul_univ]
      simp only [Finset.prod_const, Finset.card_fin, smul_eq_mul]; rfl
    rw [hb₂_eq, hmul α, hmul γ, ← show (c⁻¹) ^ k * (c⁻¹) ^ k = c ^ (-2 * (k : ℤ)) by
      rw [← mul_pow, show c⁻¹ * c⁻¹ = (c ^ 2)⁻¹ by field_simp [hc.ne'], inv_pow, ← pow_mul,
        ← zpow_natCast, ← zpow_neg]; push_cast; rfl]; ring
  let rhs := c ^ ((m : ℤ) - 2 * (k : ℤ)) • ((o₁.formHodgeStar hkl₁
    (β.compContinuousLinearMap e.toContinuousLinearMap)).compContinuousLinearMap
      e.symm.toContinuousLinearMap)
  let δ := o₂.formHodgeStar hkl₂ β - rhs
  have hwedge_eq (α : V₂ [⋀^Fin k]→L[ℝ] ℝ) (w : Fin (k + l) → V₁) :
      α.wedge (o₂.formHodgeStar hkl₂ β) (e ∘ w) = α.wedge rhs (e ∘ w) := by
    rw [Orientation.wedge_formHodgeStar_apply, hinner α β, Function.comp_assoc, hvol]
    have hrhs_eval : α.wedge rhs (e ∘ w) = c ^ ((m : ℤ) - 2 * (k : ℤ)) *
        ((α.compContinuousLinearMap e.toContinuousLinearMap).wedge
          (o₁.formHodgeStar hkl₁ (β.compContinuousLinearMap e.toContinuousLinearMap)) w) := by
      rw [ContinuousAlternatingMap.wedge_smul_right, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul]; congr 1
      conv_lhs => rw [show α = (α.compContinuousLinearMap
        e.toContinuousLinearMap).compContinuousLinearMap e.symm.toContinuousLinearMap by ext; simp]
      rw [ContinuousAlternatingMap.wedge_compContinuousLinearMap,
        ContinuousAlternatingMap.compContinuousLinearMap_apply]; congr 1; ext i; simp
    rw [hrhs_eval, Orientation.wedge_formHodgeStar_apply,
      ← show c ^ (-2 * (k : ℤ)) * c ^ m = c ^ ((m : ℤ) - 2 * (k : ℤ)) by
        rw [← zpow_natCast c m, ← zpow_add₀ hc.ne']; congr 1; omega]; ring
  have hwedge_δ (α : V₂ [⋀^Fin k]→L[ℝ] ℝ) : α.wedge δ = 0 := by
    ext v; rw [show v = e ∘ (e.symm ∘ v) from funext fun i ↦ by simp,
      show δ = o₂.formHodgeStar hkl₂ β + (-1 : ℝ) • rhs by
        dsimp [δ]; rw [sub_eq_add_neg, ← neg_one_smul ℝ rhs],
      ContinuousAlternatingMap.wedge_add_right, ContinuousAlternatingMap.wedge_smul_right,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, hwedge_eq,
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply]; simp
  have hlk₂ : l + k = Module.finrank ℝ V₂ := (Nat.add_comm l k).trans hkl₂
  let v₂ : Fin (l + k) → V₂ := ⇑b₂ ∘ finCongr (hlk₂.trans Fact.out)
  have hinner0 : TauCeti.alternatingFormInner V₂ l δ δ *
      o₂.volumeForm (v₂ ∘ finCongr (hlk₂.trans Fact.out).symm) = 0 := by
    have hswap := ContinuousAlternatingMap.wedge_comm δ (o₂.formHodgeStar hlk₂ δ) v₂
    have h0_eval := DFunLike.congr_fun (hwedge_δ (o₂.formHodgeStar hlk₂ δ))
      (v₂ ∘ Fin.cast (Nat.add_comm k l))
    rw [Orientation.wedge_formHodgeStar_apply] at hswap
    rw [ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at h0_eval
    rwa [h0_eval, smul_zero] at hswap
  have hvol_ne : o₂.volumeForm (v₂ ∘ finCongr (hlk₂.trans Fact.out).symm) ≠ 0 := by
    rw [Orientation.volumeForm_apply_ne_zero_iff,
      show v₂ ∘ finCongr (hlk₂.trans Fact.out).symm = ⇑b₂ from funext fun i ↦ by simp [v₂]]
    exact b₂.orthonormal.linearIndependent
  exact sub_eq_zero.mp (TauCeti.alternatingFormInner_self_eq_zero.mp
    ((mul_eq_zero.mp hinner0).resolve_right hvol_ne))

end Papers.arxiv_2502_16151
