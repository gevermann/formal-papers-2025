module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Eigel, Cosmas Heiß, Janina E.
   Schütte, "Multi-level Neural Networks for high-dimensional parametric obstacle problems",
   arXiv:2504.05026 (v1), https://arxiv.org/abs/2504.05026. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05026.VCycleOperators

import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Resolution V-Cycle U-Net Expressivity and Multi-Level Advantage

This module formalizes Section 5 (`Remark \ref{theorem: CNN for V-Cycle}`, `main.tex` lines
361–368; Appendix A lines 817–874; and Section 5.2 `Multi-level advantage`, `main.tex` lines
376–403, Eq. `\eqref{equation:multilevel-error}`) of Martin Eigel, Cosmas Heiß, and Janina E.
Schütte, *Multi-level Neural Networks for high-dimensional parametric obstacle problems*
(`arXiv:2504.05026v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **V-cycle U-Net expressivity (`Remark \ref{theorem: CNN for V-Cycle}`,
   `exists_unet_approx_vcmrIter_supNorm`, `exists_unet_approx_vcmrIter`)**:
   * Exact 9-channel V-cycle state recurrence `vcmrStateStepLevel` on the 2D uniform Kuhn dyadic
     hierarchy `kuhnGridHierarchy n₀ L` matching `vcmrStepLevel`
     (`vcmrStateStepLevel_eq_vcmrStepLevel`).
   * Inductive construction of a `MultilevelUNet 4 1 n n n n` approximating `m` V-cycles
     `vcmrIter (kuhnGridHierarchy n₀ L) m k k₀ ω ℓ` to arbitrary accuracy `ε > 0` on `[-M, M]^N`
     with sharp parameter count `≤ C * m * (k + k₀ + 1) * (ℓ.1 + 1)` for `1 ≤ m` (`≤ C * max m 1 *
     (k + k₀ + 1) * (ℓ.1 + 1)` for all `m ∈ ℕ`), plus fixed-`(k, k₀)` versions
     `exists_unet_approx_vcmrIter_supNorm_fixed_smoothings` and
     `exists_unet_approx_vcmrIter_fixed_smoothings` (`≤ C * m * (ℓ.1 + 1)` for `1 ≤ m`).
2. **Multi-level telescoping decomposition and exponential tolerance relaxation (Section 5.2,
   `multilevel_telescoping_decomp`, `norm_multilevel_approx_le_of_dyadic_decay`)**:
   * Telescoping sum `u_L = ∑_{ℓ=1}^L v_ℓ` (`v_ℓ = u_ℓ - u_{ℓ-1}`), weighted error bound
     `‖∑ b_ℓ Ψ_ℓ - u_L‖ ≤ ∑ b_ℓ ε_ℓ`, and exponential tolerance relaxation
     `ε_ℓ ≤ ε 2^ℓ / (L C_{f,φ})` (`\eqref{equation:multilevel-error}`).
3. **Joint intended-domain instantiation (`exists_multilevel_kuhn_joint_witness`)**:
   * Verifies monotone compatibility, obstacle admissibility, U-Net V-cycle approximation, and
     multi-level error decay jointly on a non-degenerate 2-level Kuhn hierarchy with
     `Real.softplus`.
-/

public section

open Matrix

namespace Papers.arxiv_2504_05026

/-! ### 1. Multi-Resolution V-Cycle U-Net Expressivity (`Remark \ref{theorem: CNN for V-Cycle}`) -/

section VCycleExpressivity

/-- Exact 9-channel V-cycle state recurrence `vcmrStateStepLevel` on `kuhnGridHierarchy n₀ L`
(`main.tex` lines 865–869). -/
noncomputable def vcmrStateStepLevel (n₀ L k k₀ : ℕ) (ω : ℝ) :
    (ℓVal : ℕ) → ℓVal < L + 1 →
    GridTensor 9 (kuhnLevelDim n₀ ℓVal) (kuhnLevelDim n₀ ℓVal) →
    GridTensor 9 (kuhnLevelDim n₀ ℓVal) (kuhnLevelDim n₀ ℓVal)
  | 0, _, s => (richStateStep ω)^[k + k₀ + k] s
  | ℓ + 1, hℓ, s =>
      let n_c := kuhnLevelDim n₀ ℓ
      let hDim : kuhnLevelDim n₀ (ℓ + 1) = 2 * n_c + 1 := kuhnLevelDim_succ n₀ ℓ
      let s₁ : GridTensor 9 (2 * n_c + 1) (2 * n_c + 1) := hDim ▸ ((richStateStep ω)^[k] s)
      let s_c : GridTensor 9 n_c n_c := vcmrRestrictStateOp s₁
      let s_c' : GridTensor 9 n_c n_c :=
        vcmrStateStepLevel n₀ L k k₀ ω ℓ (Nat.lt_of_succ_lt hℓ) s_c
      let p_f : GridTensor 1 (2 * n_c + 1) (2 * n_c + 1) :=
        prolongateLayer.eval3x3s2 (fun _ i j ↦ s_c' 0 i j)
      let s₂ : GridTensor 9 (2 * n_c + 1) (2 * n_c + 1) :=
        prolongateAddOutLayer.eval (hOut := 2 * n_c + 1) (wOut := 2 * n_c + 1) (s₁.concat p_f)
      (richStateStep ω)^[k] (hDim.symm ▸ s₂)

/-- Exact correspondence between `vcmrStateStepLevel` and `vcmrStepLevel (kuhnGridHierarchy n₀ L)`
for any symmetric Galerkin triangle-integral field `υ` representing `A`. -/
theorem vcmrStateStepLevel_eq_vcmrStepLevel (n₀ L k k₀ : ℕ) (ω : ℝ) :
    ∀ (ℓVal : ℕ) (hℓ : ℓVal < L + 1)
      (u f obs : GridTensor 1 (kuhnLevelDim n₀ ℓVal) (kuhnLevelDim n₀ ℓVal))
      (υ : GridTensor 6 (kuhnLevelDim n₀ ℓVal) (kuhnLevelDim n₀ ℓVal))
      (A : Matrix (Fin ((kuhnGridHierarchy n₀ L).N ⟨ℓVal, hℓ⟩))
        (Fin ((kuhnGridHierarchy n₀ L).N ⟨ℓVal, hℓ⟩)) ℝ),
      IsSymmetricTriangleField υ →
      IsGalerkinTriangleField υ A →
      let s := u.concat (υ.concat (f.concat obs))
      let r := vcmrStateStepLevel n₀ L k k₀ ω ℓVal hℓ s
      (∀ i j : Fin (kuhnLevelDim n₀ ℓVal), r 0 i j =
        vcmrStepLevel (kuhnGridHierarchy n₀ L) k k₀ ω ℓVal hℓ
          (gridToVec u) (gridToVec f) A (gridToVec obs) (finProdFinEquiv (i, j))) ∧
      (∀ c : Fin 6, ∀ i j : Fin (kuhnLevelDim n₀ ℓVal), r ⟨c.1 + 1, by omega⟩ i j = υ c i j) ∧
      (∀ i j : Fin (kuhnLevelDim n₀ ℓVal), r 7 i j = f 0 i j) ∧
      (∀ i j : Fin (kuhnLevelDim n₀ ℓVal), r 8 i j = obs 0 i j)
  | 0, hℓ, u, f, obs, υ, A, _, hgal => by
    have hbase : ∀ (m : ℕ) (_hm : m = kuhnLevelDim n₀ 0)
        (u' f' obs' : GridTensor 1 m m) (υ' : GridTensor 6 m m)
        (A' : Matrix (Fin (m * m)) (Fin (m * m)) ℝ),
        IsGalerkinTriangleField υ' A' →
        let s := u'.concat (υ'.concat (f'.concat obs'))
        let r := (richStateStep ω)^[k + k₀ + k] s
        (∀ i j : Fin m, r 0 i j =
          projectedRichardsonSmooth k ω A' (gridToVec f') (gridToVec obs')
            (projectedRichardsonSmooth k₀ ω A' (gridToVec f') (gridToVec obs')
              (projectedRichardsonSmooth k ω A' (gridToVec f') (gridToVec obs')
                (gridToVec u'))) (finProdFinEquiv (i, j))) ∧
        (∀ c : Fin 6, ∀ i j : Fin m, r ⟨c.1 + 1, by omega⟩ i j = υ' c i j) ∧
        (∀ i j : Fin m, r 7 i j = f' 0 i j) ∧
        (∀ i j : Fin m, r 8 i j = obs' 0 i j) := by
      intro m _ u' f' obs' υ' A' hgal'
      have h1 := richStateStep_iter_eq_of_galerkin ω hgal' u' f' obs' (k + k₀ + k)
      refine ⟨fun i j ↦ ?_, h1.2.1, h1.2.2.1, h1.2.2.2⟩
      rw [h1.1 i j, projectedRichardsonSmooth_def, projectedRichardsonSmooth_def,
        projectedRichardsonSmooth_def, ← Function.iterate_add_apply, ← Function.iterate_add_apply]
    exact hbase (kuhnLevelDim n₀ 0) rfl u f obs υ A hgal
  | ℓ + 1, hℓ, u, f, obs, υ, A, hsym, hgal => by
    let n_c := kuhnLevelDim n₀ ℓ
    let hDim : kuhnLevelDim n₀ (ℓ + 1) = 2 * n_c + 1 := kuhnLevelDim_succ n₀ ℓ
    have hstep_aux : ∀ (m : ℕ) (hm : m = 2 * n_c + 1)
        (u' f' obs' : GridTensor 1 m m) (υ' : GridTensor 6 m m)
        (A' : Matrix (Fin (m * m)) (Fin (m * m)) ℝ)
        (hsym' : IsSymmetricTriangleField υ') (hgal' : IsGalerkinTriangleField υ' A'),
        let P_m : Matrix (Fin (m * m)) (Fin (n_c * n_c)) ℝ :=
          (congrArg (fun t ↦ Matrix (Fin (t * t)) (Fin (n_c * n_c)) ℝ) hm).symm ▸
            kuhnProlongationMatrix n_c
        let R_m : (Fin (m * m) → ℝ) → Fin (n_c * n_c) → ℝ :=
          (congrArg (fun t ↦ (Fin (t * t) → ℝ) → Fin (n_c * n_c) → ℝ) hm).symm ▸
            kuhnMonotoneRestriction n_c
        let u₁_v := projectedRichardsonSmooth k ω A' (gridToVec f') (gridToVec obs') (gridToVec u')
        let obs_c_v := R_m (gridToVec obs' - u₁_v)
        let r_c_v := P_mᵀ *ᵥ (gridToVec f' - A' *ᵥ u₁_v)
        let A_c_v := P_mᵀ * A' * P_m
        let e_c_v := vcmrStepLevel (kuhnGridHierarchy n₀ L) k k₀ ω ℓ (Nat.lt_of_succ_lt hℓ)
          0 r_c_v A_c_v obs_c_v
        let u₂_v := u₁_v + P_m *ᵥ e_c_v
        let rhs := projectedRichardsonSmooth k ω A' (gridToVec f') (gridToVec obs') u₂_v
        let s₁_g := hm ▸ ((richStateStep ω)^[k] (u'.concat (υ'.concat (f'.concat obs'))))
        let r := (richStateStep ω)^[k] (hm.symm ▸
          prolongateAddOutLayer.eval (hOut := 2 * n_c + 1) (wOut := 2 * n_c + 1)
            (s₁_g.concat (prolongateLayer.eval3x3s2 (fun _ i j ↦
              (vcmrStateStepLevel n₀ L k k₀ ω ℓ (Nat.lt_of_succ_lt hℓ)
                (vcmrRestrictStateOp s₁_g)) 0 i j))))
        (∀ i j : Fin m, r 0 i j = rhs (finProdFinEquiv (i, j))) ∧
        (∀ c : Fin 6, ∀ i j : Fin m, r ⟨c.1 + 1, by omega⟩ i j = υ' c i j) ∧
        (∀ i j : Fin m, r 7 i j = f' 0 i j) ∧
        (∀ i j : Fin m, r 8 i j = obs' 0 i j) := by
      rintro _ rfl u' f' obs' υ' A' hsym' hgal'
      dsimp only
      have hpre := richStateStep_iter_eq_of_galerkin ω hgal' u' f' obs' k
      set s₁ := (richStateStep ω)^[k] (u'.concat (υ'.concat (f'.concat obs')))
      have hs₁_0 : ∀ i j : Fin (2 * n_c + 1), s₁ 0 i j =
          ((fun v ↦ projectedRichardsonStep A' (gridToVec f') (gridToVec obs') ω v)^[k]
            (gridToVec u')) (finProdFinEquiv (i, j)) := hpre.1
      have hs₁_mid : ∀ c : Fin 6, ∀ i j : Fin (2 * n_c + 1),
          s₁ ⟨c.1 + 1, by omega⟩ i j = υ' c i j := hpre.2.1
      have hs₁_7 : ∀ i j : Fin (2 * n_c + 1), s₁ 7 i j = f' 0 i j := hpre.2.2.1
      have hs₁_8 : ∀ i j : Fin (2 * n_c + 1), s₁ 8 i j = obs' 0 i j := hpre.2.2.2
      let u₁ : GridTensor 1 (2 * n_c + 1) (2 * n_c + 1) := fun _ i j ↦ s₁ 0 i j
      have hu₁_vec : gridToVec u₁ =
          projectedRichardsonSmooth k ω A' (gridToVec f') (gridToVec obs') (gridToVec u') := by
        ext idx
        dsimp only [u₁]
        rw [gridToVec_apply, hs₁_0, Prod.mk.eta, Equiv.apply_symm_apply,
          projectedRichardsonSmooth_def]
      have hs₁_eq : s₁ = u₁.concat (υ'.concat (f'.concat obs')) := by
        ext c i j
        refine Fin.addCases (m := 1) (n := 8) (fun c1 ↦ ?_) (fun c8 ↦ ?_) c
        · have hc1 : c1 = 0 := Subsingleton.elim c1 0
          subst hc1
          rw [GridTensor.concat_inl]; rfl
        · rw [GridTensor.concat_inr]
          refine Fin.addCases (m := 6) (n := 2) (fun c6 ↦ ?_) (fun c2 ↦ ?_) c8
          · rw [GridTensor.concat_inl]
            have hidx : (Fin.natAdd 1 (Fin.castAdd 2 c6) : Fin 9) = ⟨c6.1 + 1, by omega⟩ :=
              Fin.ext (by simp [Fin.val_natAdd, Fin.val_castAdd]; omega)
            rw [hidx]; exact hs₁_mid c6 i j
          · rw [GridTensor.concat_inr]
            refine Fin.addCases (m := 1) (n := 1) (fun c1' ↦ ?_) (fun c1'' ↦ ?_) c2
            · have hc1' : c1' = 0 := Subsingleton.elim c1' 0
              subst hc1'; rw [GridTensor.concat_inl]; exact hs₁_7 i j
            · have hc1'' : c1'' = 0 := Subsingleton.elim c1'' 0
              subst hc1''; rw [GridTensor.concat_inr]; exact hs₁_8 i j
      let υ_c := coarsenTriangleKernel.eval (hOut := n_c) (wOut := n_c) υ'
      let r_c := restrictResidualLayer.eval (hOut := n_c) (wOut := n_c) (fineResidualOp s₁)
      let obs_diff : GridTensor 1 (2 * n_c + 1) (2 * n_c + 1) := fun _ i j ↦ s₁ 8 i j - s₁ 0 i j
      let obs_c := kuhnMax7PatchOp (monotonePatchKernel.eval (hOut := n_c) (wOut := n_c) obs_diff)
      have hsc_eq : vcmrRestrictStateOp s₁ = (0 : GridTensor 1 n_c n_c).concat
          (υ_c.concat (r_c.concat obs_c)) := by
        have hυ_eq : (fun (k : Fin 6) p q ↦ s₁ ⟨k.1 + 1, by omega⟩ p q) = υ' := by
          ext k p q; exact hs₁_mid k p q
        rw [vcmrRestrictStateOp_def, hυ_eq]
      let A_c := (kuhnProlongationMatrix n_c)ᵀ * A' * kuhnProlongationMatrix n_c
      have hsym_c : IsSymmetricTriangleField υ_c :=
        isSymmetricTriangleField_coarsenTriangleKernel hsym'
      have hgal_c : IsGalerkinTriangleField υ_c A_c :=
        isGalerkinTriangleField_coarsen hsym' hgal'
      have ih_c := vcmrStateStepLevel_eq_vcmrStepLevel n₀ L k k₀ ω ℓ (Nat.lt_of_succ_lt hℓ)
        0 r_c obs_c υ_c A_c hsym_c hgal_c
      rw [← hsc_eq] at ih_c
      have hrc_vec : gridToVec r_c =
          (kuhnProlongationMatrix n_c)ᵀ *ᵥ (gridToVec f' - A' *ᵥ gridToVec u₁) := by
        dsimp only [r_c]
        rw [eval_restrictResidualLayer, gridToVec_vecToGrid]
        congr 1
        have hrf_eq : gridToVec (fineResidualOp s₁) = gridToVec f' - A' *ᵥ gridToVec u₁ := by
          ext idx
          rw [gridToVec_apply, Pi.sub_apply, gridToVec_apply, fineResidualOp_def, hs₁_7]
          have hw7 : (fun (c : Fin 7) p q ↦ s₁ ⟨c.1, by omega⟩ p q) = u₁.concat υ' := by
            ext c p q
            refine Fin.addCases (m := 1) (n := 6) (fun c1 ↦ ?_) (fun c6 ↦ ?_) c
            · have hc1 : c1 = 0 := Subsingleton.elim c1 0
              subst hc1; rw [GridTensor.concat_inl]; rfl
            · rw [GridTensor.concat_inr]
              have hidx : (Fin.natAdd 1 c6 : Fin 7) = ⟨c6.1 + 1, by omega⟩ := by
                ext; simp; omega
              rw [hidx]; exact hs₁_mid c6 p q
          rw [hw7, ← hgal'.vecToGrid_mulVec_eq u₁, vecToGrid_apply, Prod.mk.eta,
            Equiv.apply_symm_apply]
        rw [hrf_eq]
      have hobsc_vec :
          gridToVec obs_c = kuhnMonotoneRestriction n_c (gridToVec obs' - gridToVec u₁) := by
        dsimp only [obs_c]
        rw [kuhnMax7PatchOp_eval_monotonePatchKernel, gridToVec_vecToGrid]
        congr 1
        ext idx
        rw [gridToVec_apply, Pi.sub_apply, gridToVec_apply, gridToVec_apply]
        dsimp only [obs_diff, u₁]
        rw [hs₁_8]
      let e_c : GridTensor 1 n_c n_c := fun _ i j ↦
        (vcmrStateStepLevel n₀ L k k₀ ω ℓ (Nat.lt_of_succ_lt hℓ) (vcmrRestrictStateOp s₁)) 0 i j
      have h0_vec : (gridToVec (0 : GridTensor 1 n_c n_c)) = 0 := by ext; simp
      have hec_vec : gridToVec e_c =
          vcmrStepLevel (kuhnGridHierarchy n₀ L) k k₀ ω ℓ (Nat.lt_of_succ_lt hℓ)
            0
            ((kuhnProlongationMatrix n_c)ᵀ *ᵥ
              (gridToVec f' - A' *ᵥ projectedRichardsonSmooth k ω A' (gridToVec f')
                (gridToVec obs') (gridToVec u')))
            A_c
            (kuhnMonotoneRestriction n_c
              (gridToVec obs' - projectedRichardsonSmooth k ω A' (gridToVec f')
                (gridToVec obs') (gridToVec u'))) := by
        ext idx
        have hstep_congr : ∀ {a₁ a₂ b₁ b₂ c₁ c₂} {i₁ i₂},
            a₁ = a₂ → b₁ = b₂ → c₁ = c₂ → i₁ = i₂ →
            vcmrStepLevel (kuhnGridHierarchy n₀ L) k k₀ ω ℓ (Nat.lt_of_succ_lt hℓ)
              a₁ b₁ A_c c₁ i₁ =
            vcmrStepLevel (kuhnGridHierarchy n₀ L) k k₀ ω ℓ (Nat.lt_of_succ_lt hℓ)
              a₂ b₂ A_c c₂ i₂ := by
          rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl; rfl
        have hrc_u : gridToVec r_c = (kuhnProlongationMatrix n_c)ᵀ *ᵥ
            (gridToVec f' - A' *ᵥ projectedRichardsonSmooth k ω A' (gridToVec f')
              (gridToVec obs') (gridToVec u')) := by
          rw [hrc_vec, hu₁_vec]
        have hobsc_u : gridToVec obs_c = kuhnMonotoneRestriction n_c
            (gridToVec obs' - projectedRichardsonSmooth k ω A' (gridToVec f')
              (gridToVec obs') (gridToVec u')) := by
          rw [hobsc_vec, hu₁_vec]
        have hidx_eq : finProdFinEquiv ((finProdFinEquiv.symm idx).1,
            (finProdFinEquiv.symm idx).2) = idx := by
          rw [Prod.mk.eta, Equiv.apply_symm_apply]
        exact (ih_c.1 _ _).trans (hstep_congr h0_vec hrc_u hobsc_u hidx_eq)
      let p_f := prolongateLayer.eval3x3s2 e_c
      have hpf_vec : gridToVec p_f = kuhnProlongationMatrix n_c *ᵥ gridToVec e_c := by
        dsimp only [p_f]
        rw [eval3x3s2_prolongateLayer, gridToVec_vecToGrid]
      let u₂ : GridTensor 1 (2 * n_c + 1) (2 * n_c + 1) := fun _ i j ↦ u₁ 0 i j + p_f 0 i j
      have hs₂_eq : prolongateAddOutLayer.eval (hOut := 2 * n_c + 1) (wOut := 2 * n_c + 1)
          (s₁.concat p_f) = u₂.concat (υ'.concat (f'.concat obs')) := by
        rw [eval_prolongateAddOutLayer]
        ext c i j
        refine Fin.addCases (m := 1) (n := 8) (fun c1 ↦ ?_) (fun c8 ↦ ?_) c
        · have hc1 : c1 = 0 := Subsingleton.elim c1 0
          subst hc1; rw [GridTensor.concat_inl]; rfl
        · rw [GridTensor.concat_inr]
          refine Fin.addCases (m := 6) (n := 2) (fun c6 ↦ ?_) (fun c2 ↦ ?_) c8
          · rw [GridTensor.concat_inl]
            have hidx : (Fin.natAdd 1 (Fin.castAdd 2 c6) : Fin 9) = ⟨c6.1 + 1, by omega⟩ :=
              Fin.ext (by simp [Fin.val_natAdd, Fin.val_castAdd]; omega)
            rw [hidx]
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
            exact hs₁_mid c6 i j
          · rw [GridTensor.concat_inr]
            refine Fin.addCases (m := 1) (n := 1) (fun c1' ↦ ?_) (fun c1'' ↦ ?_) c2
            · have hc1' : c1' = 0 := Subsingleton.elim c1' 0
              subst hc1'; rw [GridTensor.concat_inl]; exact hs₁_7 i j
            · have hc1'' : c1'' = 0 := Subsingleton.elim c1'' 0
              subst hc1''; rw [GridTensor.concat_inr]; exact hs₁_8 i j
      have hpost := richStateStep_iter_eq_of_galerkin ω hgal' u₂ f' obs' k
      have hu₂_vec :
          gridToVec u₂ = gridToVec u₁ + kuhnProlongationMatrix n_c *ᵥ gridToVec e_c := by
        ext idx
        rw [Pi.add_apply, ← hpf_vec, gridToVec_apply, gridToVec_apply, gridToVec_apply]
      refine ⟨fun i j ↦ ?_, fun c i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
      · rw [hs₂_eq, hpost.1 i j, hu₂_vec, hec_vec, hu₁_vec]
        rfl
      · rw [hs₂_eq]; exact hpost.2.1 c i j
      · rw [hs₂_eq]; exact hpost.2.2.1 i j
      · rw [hs₂_eq]; exact hpost.2.2.2 i j
    exact hstep_aux _ hDim u f obs υ A hsym hgal

/-- Continuity of `vcmrStateStepLevel`. -/
theorem continuous_vcmrStateStepLevel (n₀ L k k₀ : ℕ) (ω : ℝ) :
    ∀ (ℓVal : ℕ) (hℓ : ℓVal < L + 1),
      Continuous (vcmrStateStepLevel n₀ L k k₀ ω ℓVal hℓ)
  | 0, _ => (continuous_richStateStep ω).iterate (k + k₀ + k)
  | ℓ + 1, hℓ => by
    let n_c := kuhnLevelDim n₀ ℓ
    let hDim : kuhnLevelDim n₀ (ℓ + 1) = 2 * n_c + 1 := kuhnLevelDim_succ n₀ ℓ
    have haux : ∀ (m : ℕ) (hm : m = 2 * n_c + 1),
        Continuous (fun s : GridTensor 9 m m ↦
          (richStateStep ω)^[k] (hm.symm ▸
            prolongateAddOutLayer.eval (hOut := 2 * n_c + 1) (wOut := 2 * n_c + 1)
              ((hm ▸ ((richStateStep ω)^[k] s)).concat
                (prolongateLayer.eval3x3s2 (fun _ i j ↦
                  (vcmrStateStepLevel n₀ L k k₀ ω ℓ (Nat.lt_of_succ_lt hℓ)
                    (vcmrRestrictStateOp (hm ▸ ((richStateStep ω)^[k] s)))) 0 i j))))) := by
      rintro _ rfl
      have hpre : Continuous ((richStateStep (n := 2 * n_c + 1) ω)^[k]) :=
        (continuous_richStateStep ω).iterate k
      have hih := continuous_vcmrStateStepLevel n₀ L k k₀ ω ℓ (Nat.lt_of_succ_lt hℓ)
      have hch0 : Continuous (fun s_c' : GridTensor 9 n_c n_c ↦
          (fun (_ : Fin 1) i j ↦ s_c' 0 i j)) :=
        continuous_pi fun _ ↦ continuous_pi fun i ↦ continuous_pi fun j ↦
          (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply (0 : Fin 9)))
      have hpf : Continuous (fun s₁ : GridTensor 9 (2 * n_c + 1) (2 * n_c + 1) ↦
          prolongateLayer.eval3x3s2 (fun _ i j ↦
            (vcmrStateStepLevel n₀ L k k₀ ω ℓ (Nat.lt_of_succ_lt hℓ)
              (vcmrRestrictStateOp s₁)) 0 i j)) :=
        (TransConv2DLayer.continuous_eval3x3s2 prolongateLayer).comp
          (hch0.comp (hih.comp continuous_vcmrRestrictStateOp))
      have hcat : Continuous (fun s₁ : GridTensor 9 (2 * n_c + 1) (2 * n_c + 1) ↦
          s₁.concat (prolongateLayer.eval3x3s2 (fun _ i j ↦
            (vcmrStateStepLevel n₀ L k k₀ ω ℓ (Nat.lt_of_succ_lt hℓ)
              (vcmrRestrictStateOp s₁)) 0 i j))) := by
        refine continuous_pi fun c ↦ continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
        refine Fin.addCases (m := 9) (n := 1) (fun c9 ↦ ?_) (fun c1 ↦ ?_) c
        · simp only [GridTensor.concat_inl]
          exact (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply c9))
        · simp only [GridTensor.concat_inr]
          exact (continuous_apply j).comp
            ((continuous_apply i).comp ((continuous_apply c1).comp hpf))
      exact hpre.comp ((Conv2DLayer.continuous_eval prolongateAddOutLayer).comp (hcat.comp hpre))
    exact haux _ hDim

/-- Resolution-independent hypercube growth bound `vcmrStateBoxBound k k₀ ω M ℓVal` for
`vcmrStateStepLevel`. -/
def vcmrStateBoxBound (k k₀ : ℕ) (ω M : ℝ) : ℕ → ℝ
  | 0 => richStateBoxBound ω M (k + k₀ + k)
  | ℓ + 1 =>
      let B₁ := richStateBoxBound ω M k
      let B_c := 4 * B₁ + 32 * B₁ ^ 2
      let B_c' := vcmrStateBoxBound k k₀ ω B_c ℓ
      richStateBoxBound ω (B₁ + B_c') k

theorem vcmrStateBoxBound_pos {k k₀ : ℕ} {ω M : ℝ} (hω : 0 < ω) (hM : 0 < M) (ℓVal : ℕ) :
    0 < vcmrStateBoxBound k k₀ ω M ℓVal := by
  induction ℓVal generalizing M with
  | zero => exact richStateBoxBound_pos hω hM (k + k₀ + k)
  | succ ℓ ih =>
    have hB₁ : 0 < richStateBoxBound ω M k := richStateBoxBound_pos hω hM k
    have hBc : 0 < 4 * richStateBoxBound ω M k + 32 * (richStateBoxBound ω M k) ^ 2 := by
      positivity
    have hBc' := ih hBc
    exact richStateBoxBound_pos hω (by positivity) k

theorem inBox_vcmrStateStepLevel {n₀ L k k₀ : ℕ} {ω M : ℝ} (hω : 0 < ω) (hM : 0 < M) :
    ∀ (ℓVal : ℕ) (hℓ : ℓVal < L + 1)
      {s : GridTensor 9 (kuhnLevelDim n₀ ℓVal) (kuhnLevelDim n₀ ℓVal)},
      s.inBox M →
      (vcmrStateStepLevel n₀ L k k₀ ω ℓVal hℓ s).inBox (vcmrStateBoxBound k k₀ ω M ℓVal)
  | 0, _, _, hs => inBox_richStateStep_iter hω hM hs (k + k₀ + k)
  | ℓ + 1, hℓ, s, hs => by
    let n_c := kuhnLevelDim n₀ ℓ
    let hDim : kuhnLevelDim n₀ (ℓ + 1) = 2 * n_c + 1 := kuhnLevelDim_succ n₀ ℓ
    have haux : ∀ (m : ℕ) (hm : m = 2 * n_c + 1) (s' : GridTensor 9 m m),
        s'.inBox M →
        ((richStateStep ω)^[k] (hm.symm ▸
          prolongateAddOutLayer.eval (hOut := 2 * n_c + 1) (wOut := 2 * n_c + 1)
            ((hm ▸ ((richStateStep ω)^[k] s')).concat
              (prolongateLayer.eval3x3s2 (fun _ i j ↦
                (vcmrStateStepLevel n₀ L k k₀ ω ℓ (Nat.lt_of_succ_lt hℓ)
                  (vcmrRestrictStateOp (hm ▸ ((richStateStep ω)^[k] s')))) 0 i j))))).inBox
          (vcmrStateBoxBound k k₀ ω M (ℓ + 1)) := by
      rintro _ rfl s' hs'
      let B₁ := richStateBoxBound ω M k
      have hB₁ : 0 < B₁ := richStateBoxBound_pos hω hM k
      have hs₁ : ((richStateStep ω)^[k] s').inBox B₁ := inBox_richStateStep_iter hω hM hs' k
      let B_c := 4 * B₁ + 32 * B₁ ^ 2
      have hB_c : 0 < B_c := by positivity
      have hsc : (vcmrRestrictStateOp ((richStateStep ω)^[k] s')).inBox B_c :=
        inBox_vcmrRestrictStateOp hB₁.le hs₁
      let B_c' := vcmrStateBoxBound k k₀ ω B_c ℓ
      have hB_c' : 0 < B_c' := vcmrStateBoxBound_pos hω hB_c ℓ
      let p_f : GridTensor 1 (2 * n_c + 1) (2 * n_c + 1) :=
        prolongateLayer.eval3x3s2 (fun (_ : Fin 1) i j ↦
          (vcmrStateStepLevel n₀ L k k₀ ω ℓ (Nat.lt_of_succ_lt hℓ)
            (vcmrRestrictStateOp ((richStateStep ω)^[k] s'))) 0 i j)
      have hsc' : (vcmrStateStepLevel n₀ L k k₀ ω ℓ (Nat.lt_of_succ_lt hℓ)
          (vcmrRestrictStateOp ((richStateStep ω)^[k] s'))).inBox B_c' :=
        inBox_vcmrStateStepLevel hω hB_c ℓ (Nat.lt_of_succ_lt hℓ) hsc
      have hpf : p_f.inBox B_c' :=
        inBox_eval3x3s2_prolongateLayer hB_c'.le (fun _ i j ↦ hsc' 0 i j)
      have hs₂ : (prolongateAddOutLayer.eval (hOut := 2 * n_c + 1) (wOut := 2 * n_c + 1)
          (((richStateStep ω)^[k] s').concat p_f)).inBox (B₁ + B_c') := by
        rw [eval_prolongateAddOutLayer]
        intro co i j
        dsimp only
        split_ifs
        · calc
            |((richStateStep ω)^[k] s') 0 i j + p_f 0 i j|
              ≤ |((richStateStep ω)^[k] s') 0 i j| + |p_f 0 i j| := abs_add_le _ _
            _ ≤ B₁ + B_c' := add_le_add (hs₁ 0 i j) (hpf 0 i j)
        · exact (hs₁ ⟨co.1, by omega⟩ i j).trans (by linarith)
      exact inBox_richStateStep_iter hω (by positivity) hs₂ k
    exact haux _ hDim s hs

/-- Inductive `MultilevelUNet 9 9 n n n n` approximation of a single 9-channel V-cycle state step
`vcmrStateStepLevel n₀ L k k₀ ω ℓVal hℓ` with parameter count `≤ C_vc * (k + k₀ + 1) * (ℓVal + 1)`
independent of grid resolution `n = kuhnLevelDim n₀ ℓVal`, `M`, and `δ`. -/
theorem exists_unet_approx_vcmrStateStepLevel {τ : ℝ → ℝ} (hτ : SatisfiesActivationAssump τ) :
    ∃ C_vc : ℕ, ∀ (n₀ L k k₀ : ℕ) {ω : ℝ}, 0 < ω →
      ∀ (ℓVal : ℕ) (hℓ : ℓVal < L + 1) (M δ : ℝ), 0 < M → 0 < δ →
      let n := kuhnLevelDim n₀ ℓVal
      ∃ Ψ : MultilevelUNet 9 9 n n n n,
        Ψ.paramCount ≤ C_vc * (k + k₀ + 1) * (ℓVal + 1) ∧
        ∀ s : GridTensor 9 n n, s.inBox M →
          (Ψ.realize τ s - vcmrStateStepLevel n₀ L k k₀ ω ℓVal hℓ s).supNorm ≤ δ := by
  obtain ⟨C_ri, hri⟩ := exists_unet_approx_richStateStep_iter hτ
  obtain ⟨C_rest, hrest⟩ := exists_unet_approx_vcmrRestrictStateOp hτ
  let C_vc : ℕ := 2 * C_ri + C_rest + 300
  refine ⟨C_vc, fun n₀ L k k₀ {ω} hω ℓVal ↦ ?_⟩
  induction ℓVal with
  | zero =>
    intro hℓ M δ hM hδ
    obtain ⟨Ψ, hparam, happrox⟩ := hri hω M δ hM hδ (k + k₀ + k) (kuhnLevelDim n₀ 0)
    refine ⟨Ψ, hparam.trans ?_, happrox⟩
    have h1 : k + k₀ + k + 1 ≤ 2 * (k + k₀ + 1) := by omega
    have hstep_le : C_ri * (k + k₀ + k + 1) ≤ 2 * C_ri * (k + k₀ + 1) := by
      have h2 := Nat.mul_le_mul_left C_ri h1
      have h3 : C_ri * (2 * (k + k₀ + 1)) = 2 * C_ri * (k + k₀ + 1) := by ring
      omega
    have hmul : C_vc * (k + k₀ + 1) * (0 + 1) =
        2 * C_ri * (k + k₀ + 1) + (C_rest + 300) * (k + k₀ + 1) := by
      dsimp [C_vc]
      ring
    omega
  | succ ℓ ih =>
    intro hℓ M δ hM hδ
    let n_c := kuhnLevelDim n₀ ℓ
    let hDim : kuhnLevelDim n₀ (ℓ + 1) = 2 * n_c + 1 := kuhnLevelDim_succ n₀ ℓ
    have haux : ∀ (m : ℕ) (hm : m = 2 * n_c + 1),
        ∃ Ψ : MultilevelUNet 9 9 m m m m,
          Ψ.paramCount ≤ C_vc * (k + k₀ + 1) * (ℓ + 1 + 1) ∧
          ∀ s : GridTensor 9 m m, s.inBox M →
            (Ψ.realize τ s - (richStateStep ω)^[k] (hm.symm ▸
              prolongateAddOutLayer.eval (hOut := 2 * n_c + 1) (wOut := 2 * n_c + 1)
                ((hm ▸ ((richStateStep ω)^[k] s)).concat
                  (prolongateLayer.eval3x3s2 (fun _ i j ↦
                    (vcmrStateStepLevel n₀ L k k₀ ω ℓ (Nat.lt_of_succ_lt hℓ)
                      (vcmrRestrictStateOp (hm ▸ ((richStateStep ω)^[k] s)))) 0 i j))))).supNorm
              ≤ δ := by
      rintro _ rfl
      let B₁ := richStateBoxBound ω M k
      have hB₁ : 0 < B₁ := richStateBoxBound_pos hω hM k
      let B_c1 := 4 * (B₁ + 1) + 32 * (B₁ + 1) ^ 2
      have hB_c1 : 0 < B_c1 := by positivity
      let B_c1_plus := vcmrStateBoxBound k k₀ ω (B_c1 + 1) ℓ
      have hB_c1_plus : 0 < B_c1_plus := vcmrStateBoxBound_pos hω (by positivity) ℓ
      let B_c1' := vcmrStateBoxBound k k₀ ω B_c1 ℓ
      have hB_c1' : 0 < B_c1' := vcmrStateBoxBound_pos hω hB_c1 ℓ
      let B₂ := (B₁ + 1) + B_c1'
      have hB₂ : 0 < B₂ := by positivity
      let g_up : GridTensor 9 n_c n_c → GridTensor 1 (2 * n_c + 1) (2 * n_c + 1) :=
        fun s_c' ↦ prolongateLayer.eval3x3s2 (fun _ i j ↦ s_c' 0 i j)
      let f_branch : GridTensor 9 (2 * n_c + 1) (2 * n_c + 1) →
          GridTensor 1 (2 * n_c + 1) (2 * n_c + 1) :=
        fun s₁ ↦ g_up (vcmrStateStepLevel n₀ L k k₀ ω ℓ (Nat.lt_of_succ_lt hℓ)
          (vcmrRestrictStateOp s₁))
      have hf_branch_approx : ∀ η > 0, ∃ Ψ_b : MultilevelUNet 9 1
          (2 * n_c + 1) (2 * n_c + 1) (2 * n_c + 1) (2 * n_c + 1),
          Ψ_b.paramCount ≤ C_vc * (k + k₀ + 1) * (ℓ + 1) + C_rest + 20 ∧
          ∀ s₁ : GridTensor 9 (2 * n_c + 1) (2 * n_c + 1), s₁.inBox (B₁ + 1) →
            (Ψ_b.realize τ s₁ - f_branch s₁).supNorm ≤ η := by
        intro η hη
        have hch0_cont : Continuous (fun s_c' : GridTensor 9 n_c n_c ↦
            (fun (_ : Fin 1) i j ↦ s_c' 0 i j)) :=
          continuous_pi fun _ ↦ continuous_pi fun i ↦ continuous_pi fun j ↦
            (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply (0 : Fin 9)))
        have g_up_cont : Continuous g_up :=
          (TransConv2DLayer.continuous_eval3x3s2 prolongateLayer).comp hch0_cont
        have hg_tail : ∀ δ' > 0, ∃ Ψ_g : MultilevelUNet 9 1 n_c n_c (2 * n_c + 1) (2 * n_c + 1),
            Ψ_g.paramCount ≤ 20 + C_vc * (k + k₀ + 1) * (ℓ + 1) ∧
            ∀ s_c : GridTensor 9 n_c n_c, s_c.inBox (B_c1 + 1) →
              (Ψ_g.realize τ s_c - g_up (vcmrStateStepLevel n₀ L k k₀ ω ℓ
                (Nat.lt_of_succ_lt hℓ) s_c)).supNorm ≤ δ' := by
          intro δ' hδ'
          exact exists_unet_approx_comp_le (by positivity : 0 < B_c1 + 1) hB_c1_plus
            (f := vcmrStateStepLevel n₀ L k k₀ ω ℓ (Nat.lt_of_succ_lt hℓ)) (g := g_up)
            (C_f := C_vc * (k + k₀ + 1) * (ℓ + 1)) (C_g := 20)
            (fun _ hy ↦ inBox_vcmrStateStepLevel hω (by positivity) ℓ (Nat.lt_of_succ_lt hℓ) hy)
            g_up_cont.continuousOn
            (fun δ'' hδ'' ↦ ih (Nat.lt_of_succ_lt hℓ) (B_c1 + 1) δ'' (by positivity) hδ'')
            (fun _ hδ'' ↦ ⟨.comp (.up3x3s2 prolongateLayer)
                (.conv1 (.linear selectCoarseCh0Layer)),
              by
                simp [MultilevelUNet.paramCount_comp, MultilevelUNet.paramCount_up3x3s2,
                  MultilevelUNet.paramCount_conv1, Conv2DNet.paramCount_linear,
                  Conv2DLayer.paramCount_eq, TransConv2DLayer.paramCount_eq],
              fun s_c' _ ↦ by
                rw [MultilevelUNet.realize_comp, MultilevelUNet.realize_up3x3s2,
                  MultilevelUNet.realize_conv1, Conv2DNet.realize_linear,
                  eval_selectCoarseCh0Layer]
                change (g_up s_c' - g_up s_c').supNorm ≤ _
                rw [sub_self, GridTensor.supNorm_zero]
                exact hδ''.le⟩)
            δ' hδ'
        obtain ⟨Ψ_b, hb_param, hb_approx⟩ := exists_unet_approx_comp_le
          (M := B₁ + 1) (M_f := B_c1) (by positivity) hB_c1
          (f := vcmrRestrictStateOp)
          (g := fun s_c ↦ g_up (vcmrStateStepLevel n₀ L k k₀ ω ℓ (Nat.lt_of_succ_lt hℓ) s_c))
          (C_f := C_rest) (C_g := 20 + C_vc * (k + k₀ + 1) * (ℓ + 1))
          (fun _ hs₁ ↦ inBox_vcmrRestrictStateOp (by positivity) hs₁)
          (g_up_cont.comp (continuous_vcmrStateStepLevel n₀ L k k₀ ω ℓ
            (Nat.lt_of_succ_lt hℓ))).continuousOn
          (fun δ' hδ' ↦ hrest (B₁ + 1) δ' (by positivity) hδ' n_c)
          hg_tail
          η hη
        refine ⟨Ψ_b, hb_param.trans ?_, fun s₁ hs₁ ↦ hb_approx s₁ hs₁⟩
        exact le_of_eq (by ring)
      let f_mid : GridTensor 9 (2 * n_c + 1) (2 * n_c + 1) →
          GridTensor 9 (2 * n_c + 1) (2 * n_c + 1) :=
        fun s₁ ↦ prolongateAddOutLayer.eval (hOut := 2 * n_c + 1) (wOut := 2 * n_c + 1)
          (s₁.concat (f_branch s₁))
      have hf_mid_box : ∀ s₁ : GridTensor 9 (2 * n_c + 1) (2 * n_c + 1),
          s₁.inBox (B₁ + 1) → (f_mid s₁).inBox B₂ := by
        intro s₁ hs₁
        dsimp only [f_mid, f_branch]
        rw [eval_prolongateAddOutLayer]
        have hsc : (vcmrRestrictStateOp s₁).inBox B_c1 :=
          inBox_vcmrRestrictStateOp (by positivity) hs₁
        have hsc' := inBox_vcmrStateStepLevel (k := k) (k₀ := k₀)
          hω hB_c1 ℓ (Nat.lt_of_succ_lt hℓ) hsc
        have hpf := inBox_eval3x3s2_prolongateLayer hB_c1'.le (fun (_ : Fin 1) i j ↦ hsc' 0 i j)
        intro co i j
        dsimp only [g_up]
        split_ifs
        · calc
            |s₁ 0 i j + _| ≤ |s₁ 0 i j| + |_| := abs_add_le _ _
            _ ≤ (B₁ + 1) + B_c1' := add_le_add (hs₁ 0 i j) (hpf 0 i j)
        · exact (hs₁ ⟨co.1, by omega⟩ i j).trans (by dsimp [B₂]; linarith)
      have hf_mid_approx : ∀ η > 0, ∃ Ψ_mid : MultilevelUNet 9 9
          (2 * n_c + 1) (2 * n_c + 1) (2 * n_c + 1) (2 * n_c + 1),
          Ψ_mid.paramCount ≤ C_vc * (k + k₀ + 1) * (ℓ + 1) + C_rest + 120 ∧
          ∀ s₁ : GridTensor 9 (2 * n_c + 1) (2 * n_c + 1), s₁.inBox (B₁ + 1) →
            (Ψ_mid.realize τ s₁ - f_mid s₁).supNorm ≤ η := by
        intro η hη
        obtain ⟨Ψ_b, hbp, hbapp⟩ := hf_branch_approx η hη
        let Ψ_mid : MultilevelUNet 9 9 (2 * n_c + 1) (2 * n_c + 1) (2 * n_c + 1) (2 * n_c + 1) :=
          .comp (.conv1 (.linear prolongateAddOutLayer)) (.skipConcat Ψ_b)
        refine ⟨Ψ_mid, ?_, fun s₁ hs₁ ↦ ?_⟩
        · simp only [Ψ_mid, MultilevelUNet.paramCount_comp, MultilevelUNet.paramCount_conv1,
            MultilevelUNet.paramCount_skipConcat, Conv2DNet.paramCount_linear,
            Conv2DLayer.paramCount_eq]
          omega
        · simp only [Ψ_mid, MultilevelUNet.realize_comp, MultilevelUNet.realize_conv1,
            MultilevelUNet.realize_skipConcat, Conv2DNet.realize_linear, f_mid,
            eval_prolongateAddOutLayer, GridTensor.supNorm_sub_le_iff hη.le]
          intro co i j
          have hberr := (GridTensor.supNorm_sub_le_iff hη.le _ _).mp (hbapp s₁ hs₁) 0 i j
          split_ifs
          · ring_nf at hberr ⊢
            simpa using hberr
          · rw [sub_self, abs_zero]
            exact hη.le
      have hpost_comp : Continuous (fun s₂ : GridTensor 9 (2 * n_c + 1) (2 * n_c + 1) ↦
          (richStateStep ω)^[k] s₂) :=
        (continuous_richStateStep ω).iterate k
      have hmid_cont : Continuous f_mid := by
        have hch0 : Continuous (fun s_c' : GridTensor 9 n_c n_c ↦
            (fun (_ : Fin 1) i j ↦ s_c' 0 i j)) :=
          continuous_pi fun _ ↦ continuous_pi fun i ↦ continuous_pi fun j ↦
            (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply (0 : Fin 9)))
        have hfb : Continuous f_branch :=
          (TransConv2DLayer.continuous_eval3x3s2 prolongateLayer).comp
            (hch0.comp ((continuous_vcmrStateStepLevel n₀ L k k₀ ω ℓ
              (Nat.lt_of_succ_lt hℓ)).comp continuous_vcmrRestrictStateOp))
        have hcat : Continuous (fun s₁ : GridTensor 9 (2 * n_c + 1) (2 * n_c + 1) ↦
            s₁.concat (f_branch s₁)) := by
          refine continuous_pi fun c ↦ continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
          refine Fin.addCases (m := 9) (n := 1) (fun c9 ↦ ?_) (fun c1 ↦ ?_) c
          · simp only [GridTensor.concat_inl]
            exact (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply c9))
          · simp only [GridTensor.concat_inr]
            exact (continuous_apply j).comp
              ((continuous_apply i).comp ((continuous_apply c1).comp hfb))
        exact (Conv2DLayer.continuous_eval prolongateAddOutLayer).comp hcat
      obtain ⟨Ψ, hparam, happrox⟩ := exists_unet_approx_comp_le hM hB₁
        (C_f := C_ri * (k + 1))
        (C_g := C_ri * (k + 1) + (C_vc * (k + k₀ + 1) * (ℓ + 1) + C_rest + 120))
        (fun s hs ↦ inBox_richStateStep_iter hω hM hs k)
        (hpost_comp.comp hmid_cont).continuousOn
        (fun δ' hδ' ↦ hri hω M δ' hM hδ' k (2 * n_c + 1))
        (fun δ' hδ' ↦ exists_unet_approx_comp_le (by positivity) hB₂
          (C_f := C_vc * (k + k₀ + 1) * (ℓ + 1) + C_rest + 120)
          (C_g := C_ri * (k + 1))
          hf_mid_box hpost_comp.continuousOn
          hf_mid_approx
          (fun δ'' hδ'' ↦ hri hω (B₂ + 1) δ'' (by positivity) hδ'' k (2 * n_c + 1))
          δ' hδ')
        δ hδ
      refine ⟨Ψ, hparam.trans ?_, happrox⟩
      have h1 : C_ri * (k + 1) ≤ C_ri * (k + k₀ + 1) :=
        Nat.mul_le_mul_left C_ri (Nat.add_le_add_right (Nat.le_add_right k k₀) 1)
      have hrest_le : C_rest + 120 ≤ (C_rest + 300) * (k + k₀ + 1) :=
        calc
          C_rest + 120 ≤ C_rest + 300 := Nat.add_le_add_left (by decide) _
          _ = (C_rest + 300) * 1 := (Nat.mul_one _).symm
          _ ≤ (C_rest + 300) * (k + k₀ + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos _)
      calc
        C_ri * (k + 1) + (C_vc * (k + k₀ + 1) * (ℓ + 1) + C_rest + 120) + C_ri * (k + 1)
          = C_ri * (k + 1) + (C_vc * (k + k₀ + 1) * (ℓ + 1) + (C_rest + 120)) +
              C_ri * (k + 1) := by ring
        _ ≤ C_ri * (k + k₀ + 1) +
              (C_vc * (k + k₀ + 1) * (ℓ + 1) + (C_rest + 300) * (k + k₀ + 1)) +
              C_ri * (k + k₀ + 1) :=
            Nat.add_le_add (Nat.add_le_add h1 (Nat.add_le_add_left hrest_le _)) h1
        _ = C_vc * (k + k₀ + 1) * (ℓ + 1 + 1) := by
            dsimp [C_vc]
            ring
    exact haux _ hDim

private def richOutCh0Layer : Conv2DLayer 9 1 1 1 1 0 where
  weight _ ci _ _ := if ci.1 = 0 then 1 else 0
  bias _ := 0

private lemma eval_richOutCh0Layer {n : ℕ} (s : GridTensor 9 n n) :
    richOutCh0Layer.eval (hOut := n) (wOut := n) s = fun _ i j ↦ s 0 i j := by
  ext c i j
  have hc : c = 0 := Subsingleton.elim c 0
  subst hc
  have hbias : richOutCh0Layer.bias 0 = 0 := rfl
  rw [Conv2DLayer.eval_1x1, hbias, zero_add, Finset.sum_eq_single (0 : Fin 9)]
  · simp [richOutCh0Layer]
  · intro ci _ hne
    simp [richOutCh0Layer, hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- **Remark 1 (`\label{theorem: CNN for V-Cycle}`, `main.tex` lines 361–368, `L^\infty` form)**:
There exists a universal constant `C : ℕ` (independent of `n₀, L, m, k, k₀, ω, ℓ, M, ε`) such that
for every `m`-fold multigrid V-cycle `vcmrIter (kuhnGridHierarchy n₀ L) m k k₀ ω ℓ` with `ω > 0`,
`M > 0`, and `ε > 0`, there exists a multi-resolution U-Net `Ψ : MultilevelUNet 4 1 n n n n`
(`n = kuhnLevelDim n₀ ℓ.1`) satisfying:
1. `‖Ψ.realize τ (stack4 u₀ κ f obs) -`
   `vecToGrid (vcmrIter (kuhnGridHierarchy n₀ L) m k k₀ ω ℓ (gridToVec u₀) (gridToVec f)`
   `(uniformP1StiffnessMatrix κ) (gridToVec obs))‖_∞ ≤ ε`
   for all `u₀, κ, f, obs ∈ [-M, M]^{1 × n × n}`, and
2. `Ψ.paramCount ≤ C * m * (k + k₀ + 1) * (ℓ.1 + 1)` whenever `1 ≤ m` (and
   `Ψ.paramCount ≤ C * max m 1 * (k + k₀ + 1) * (ℓ.1 + 1)` for all `m ∈ ℕ`, accounting for the
   unavoidable `1 ≤ Ψ.paramCount` when `m = 0`), independent of grid resolution `n`, `M`, `ε`. -/
theorem exists_unet_approx_vcmrIter_supNorm {τ : ℝ → ℝ} (hτ : SatisfiesActivationAssump τ) :
    ∃ C : ℕ, ∀ (n₀ L m k k₀ : ℕ) {ω : ℝ}, 0 < ω →
      ∀ (ℓ : Fin (L + 1)) (M ε : ℝ), 0 < M → 0 < ε →
      let n := kuhnLevelDim n₀ ℓ.1
      ∃ Ψ : MultilevelUNet 4 1 n n n n,
        (1 ≤ m → Ψ.paramCount ≤ C * m * (k + k₀ + 1) * (ℓ.1 + 1)) ∧
        Ψ.paramCount ≤ C * max m 1 * (k + k₀ + 1) * (ℓ.1 + 1) ∧
        ∀ (u₀ κ f obs : GridTensor 1 n n),
          u₀.inBox M → κ.inBox M → f.inBox M → obs.inBox M →
          (Ψ.realize τ (stack4 u₀ κ f obs) -
            vecToGrid (vcmrIter (kuhnGridHierarchy n₀ L) m k k₀ ω ℓ
              (gridToVec u₀) (gridToVec f) (uniformP1StiffnessMatrix κ)
              (gridToVec obs))).supNorm ≤ ε := by
  obtain ⟨C_vc, hvc⟩ := exists_unet_approx_vcmrStateStepLevel hτ
  refine ⟨C_vc + 500, fun n₀ L m k k₀ {ω} hω ℓ M ε hM hε ↦ ?_⟩
  let n := kuhnLevelDim n₀ ℓ.1
  let M_seq : ℕ → ℝ := fun j ↦ (vcmrStateBoxBound k k₀ ω · ℓ.1)^[j] M
  have hM_seq_pos : ∀ j, 0 < M_seq j := by
    intro j
    induction j with
    | zero => exact hM
    | succ j ih =>
      dsimp only [M_seq]
      rw [Function.iterate_succ_apply']
      exact vcmrStateBoxBound_pos hω ih ℓ.1
  obtain ⟨Ψ_iter, hiter_param, hiter_approx⟩ := exists_unet_approx_iter
    (continuous_vcmrStateStepLevel n₀ L k k₀ ω ℓ.1 ℓ.2)
    (fun R δ hR hδ ↦ hvc n₀ L k k₀ hω ℓ.1 ℓ.2 R δ hR hδ)
    M_seq hM_seq_pos
    (fun j s hs ↦ by
      induction j with
      | zero => exact hs
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        have hM_eq : M_seq (j + 1) = vcmrStateBoxBound k k₀ ω (M_seq j) ℓ.1 := by
          dsimp only [M_seq]
          rw [Function.iterate_succ_apply']
        rw [hM_eq]
        exact inBox_vcmrStateStepLevel hω (hM_seq_pos j) ℓ.1 ℓ.2 ih)
    m ε hε
  let Ψ : MultilevelUNet 4 1 n n n n :=
    .comp (.conv1 (.linear richOutCh0Layer))
      (.comp Ψ_iter (.conv1 (.linear initTriangleLiftLayer)))
  have hΨ_max : Ψ.paramCount ≤ (C_vc + 500) * max m 1 * (k + k₀ + 1) * (ℓ.1 + 1) := by
    simp only [Ψ, MultilevelUNet.paramCount_comp, MultilevelUNet.paramCount_conv1,
      Conv2DNet.paramCount_linear, Conv2DLayer.paramCount_eq]
    have hmul : C_vc * (k + k₀ + 1) * (ℓ.1 + 1) * m =
        C_vc * m * (k + k₀ + 1) * (ℓ.1 + 1) := by ring
    have h1 : C_vc * (k + k₀ + 1) * (ℓ.1 + 1) * m ≤
        C_vc * max m 1 * (k + k₀ + 1) * (ℓ.1 + 1) := by
      rw [hmul]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (le_max_left m 1)))
    have h2 : 500 ≤ 500 * max m 1 * (k + k₀ + 1) * (ℓ.1 + 1) := by
      calc
        500 = 500 * 1 * 1 * 1 := by norm_num
        _ ≤ 500 * max m 1 * (k + k₀ + 1) * (ℓ.1 + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 500 (le_max_right m 1))
            (Nat.succ_pos _)) (Nat.succ_pos _)
    calc
      1 * 9 * 1 * 1 + 1 + (Ψ_iter.paramCount + (9 * 4 * 3 * 3 + 9))
        = Ψ_iter.paramCount + 343 := by ring
      _ ≤ (C_vc * (k + k₀ + 1) * (ℓ.1 + 1) * m + (9 * 9 + 9)) + 343 :=
          Nat.add_le_add_right hiter_param 343
      _ = C_vc * (k + k₀ + 1) * (ℓ.1 + 1) * m + 433 := by ring
      _ ≤ C_vc * (k + k₀ + 1) * (ℓ.1 + 1) * m + 500 :=
          Nat.add_le_add_left (by decide) _
      _ ≤ C_vc * max m 1 * (k + k₀ + 1) * (ℓ.1 + 1) +
            500 * max m 1 * (k + k₀ + 1) * (ℓ.1 + 1) := Nat.add_le_add h1 h2
      _ = (C_vc + 500) * max m 1 * (k + k₀ + 1) * (ℓ.1 + 1) := by ring
  have hΨ_pos : 1 ≤ m → Ψ.paramCount ≤ (C_vc + 500) * m * (k + k₀ + 1) * (ℓ.1 + 1) :=
    fun hm ↦ by simpa [Nat.max_eq_left hm] using hΨ_max
  refine ⟨Ψ, hΨ_pos, hΨ_max, fun u₀ κ f obs hu₀ hκ hf hobs ↦ ?_⟩
  have hstack_box : (stack4 u₀ κ f obs).inBox M := by
    intro c i j
    fin_cases c
    · exact hu₀ 0 i j
    · exact hκ 0 i j
    · exact hf 0 i j
    · exact hobs 0 i j
  have hinit_box :
      (initTriangleLiftLayer.eval (hOut := n) (wOut := n) (stack4 u₀ κ f obs)).inBox
        (M_seq 0) :=
    inBox_eval_initTriangleLiftLayer hM.le hstack_box
  have hiter_m : ∀ (m' : ℕ),
      let r := (vcmrStateStepLevel n₀ L k k₀ ω ℓ.1 ℓ.2)^[m']
        (u₀.concat ((triangleIntegrals κ).concat (f.concat obs)))
      (∀ i j : Fin n, r 0 i j =
        vcmrIter (kuhnGridHierarchy n₀ L) m' k k₀ ω ℓ
          (gridToVec u₀) (gridToVec f) (uniformP1StiffnessMatrix κ) (gridToVec obs)
          (finProdFinEquiv (i, j))) ∧
      (∀ c : Fin 6, ∀ i j : Fin n, r ⟨c.1 + 1, by omega⟩ i j = triangleIntegrals κ c i j) ∧
      (∀ i j : Fin n, r 7 i j = f 0 i j) ∧
      (∀ i j : Fin n, r 8 i j = obs 0 i j) := by
    intro m'
    induction m' with
    | zero =>
      have h0 : ∀ i j : Fin n,
          (u₀.concat ((triangleIntegrals κ).concat (f.concat obs))) 0 i j = u₀ 0 i j :=
        fun i j ↦ GridTensor.concat_inl _ _ 0 i j
      have hmid : ∀ (c : Fin 6) (i j : Fin n),
          (u₀.concat ((triangleIntegrals κ).concat (f.concat obs))) ⟨c.1 + 1, by omega⟩ i j =
            triangleIntegrals κ c i j := by
        intro c i j
        have hidx : (⟨c.1 + 1, by omega⟩ : Fin 9) = Fin.natAdd 1 (Fin.castAdd 2 c) := by
          ext; simp; omega
        rw [hidx, GridTensor.concat_inr, GridTensor.concat_inl]
      have h7 : ∀ i j : Fin n,
          (u₀.concat ((triangleIntegrals κ).concat (f.concat obs))) 7 i j = f 0 i j := by
        intro i j
        have hidx : (7 : Fin 9) = Fin.natAdd 1 (Fin.natAdd 6 (Fin.castAdd 1 (0 : Fin 1))) := by
          decide
        rw [hidx, GridTensor.concat_inr, GridTensor.concat_inr, GridTensor.concat_inl]
      have h8 : ∀ i j : Fin n,
          (u₀.concat ((triangleIntegrals κ).concat (f.concat obs))) 8 i j = obs 0 i j := by
        intro i j
        have hidx : (8 : Fin 9) = Fin.natAdd 1 (Fin.natAdd 6 (Fin.natAdd 1 (0 : Fin 1))) := by
          decide
        rw [hidx, GridTensor.concat_inr, GridTensor.concat_inr, GridTensor.concat_inr]
      refine ⟨fun i j ↦ ?_, hmid, h7, h8⟩
      refine (h0 i j).trans ?_
      change u₀ 0 i j = gridToVec u₀ (finProdFinEquiv (i, j))
      simp
    | succ k' ih =>
      obtain ⟨ih0, ihmid, ih7, ih8⟩ := ih
      set r := (vcmrStateStepLevel n₀ L k k₀ ω ℓ.1 ℓ.2)^[k']
        (u₀.concat ((triangleIntegrals κ).concat (f.concat obs)))
      let u_prev : GridTensor 1 n n := fun _ i j ↦ r 0 i j
      have hr_eq : r = u_prev.concat ((triangleIntegrals κ).concat (f.concat obs)) := by
        ext c i j
        refine Fin.addCases (m := 1) (n := 8) (fun c1 ↦ ?_) (fun c8 ↦ ?_) c
        · have hc1 : c1 = 0 := Subsingleton.elim c1 0
          subst hc1; rw [GridTensor.concat_inl]; rfl
        · rw [GridTensor.concat_inr]
          refine Fin.addCases (m := 6) (n := 2) (fun c6 ↦ ?_) (fun c2 ↦ ?_) c8
          · rw [GridTensor.concat_inl]
            have hidx : (Fin.natAdd 1 (Fin.castAdd 2 c6) : Fin 9) = ⟨c6.1 + 1, by omega⟩ :=
              Fin.ext (by simp [Fin.val_natAdd, Fin.val_castAdd]; omega)
            rw [hidx]; exact ihmid c6 i j
          · rw [GridTensor.concat_inr]
            refine Fin.addCases (m := 1) (n := 1) (fun c1' ↦ ?_) (fun c1'' ↦ ?_) c2
            · have hc1' : c1' = 0 := Subsingleton.elim c1' 0
              subst hc1'; rw [GridTensor.concat_inl]; exact ih7 i j
            · have hc1'' : c1'' = 0 := Subsingleton.elim c1'' 0
              subst hc1''; rw [GridTensor.concat_inr]; exact ih8 i j
      have hstep := vcmrStateStepLevel_eq_vcmrStepLevel n₀ L k k₀ ω ℓ.1 ℓ.2
        u_prev f obs (triangleIntegrals κ) (uniformP1StiffnessMatrix κ)
        (isSymmetricTriangleField_triangleIntegrals κ)
        (isGalerkinTriangleField_triangleIntegrals κ)
      rw [← hr_eq] at hstep
      have hu_vec : gridToVec u_prev =
          vcmrIter (kuhnGridHierarchy n₀ L) k' k k₀ ω ℓ
            (gridToVec u₀) (gridToVec f) (uniformP1StiffnessMatrix κ) (gridToVec obs) := by
        ext idx
        change r 0 (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 = _
        have heq : finProdFinEquiv ((finProdFinEquiv.symm idx).1,
            (finProdFinEquiv.symm idx).2) = idx := by
          rw [Prod.mk.eta, Equiv.apply_symm_apply]
        exact (ih0 _ _).trans (congrArg _ heq)
      refine ⟨fun i j ↦ ?_, fun c i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
      · have hL : (vcmrStateStepLevel n₀ L k k₀ ω ℓ.1 ℓ.2)^[k' + 1]
            (u₀.concat ((triangleIntegrals κ).concat (f.concat obs))) 0 i j =
            vcmrStateStepLevel n₀ L k k₀ ω ℓ.1 ℓ.2 r 0 i j := by
          rw [Function.iterate_succ_apply']
        have hR1 : vcmrStepLevel (kuhnGridHierarchy n₀ L) k k₀ ω ℓ.1 ℓ.2
              (gridToVec u_prev) (gridToVec f) (uniformP1StiffnessMatrix κ) (gridToVec obs)
              (finProdFinEquiv (i, j)) =
            vcmrStepLevel (kuhnGridHierarchy n₀ L) k k₀ ω ℓ.1 ℓ.2
              (vcmrIter (kuhnGridHierarchy n₀ L) k' k k₀ ω ℓ
                (gridToVec u₀) (gridToVec f) (uniformP1StiffnessMatrix κ) (gridToVec obs))
              (gridToVec f) (uniformP1StiffnessMatrix κ) (gridToVec obs)
              (finProdFinEquiv (i, j)) :=
          congrArg (fun v ↦ vcmrStepLevel (kuhnGridHierarchy n₀ L) k k₀ ω ℓ.1 ℓ.2
            v (gridToVec f) (uniformP1StiffnessMatrix κ) (gridToVec obs) (finProdFinEquiv (i, j)))
            hu_vec
        have hR2 : vcmrStepLevel (kuhnGridHierarchy n₀ L) k k₀ ω ℓ.1 ℓ.2
              (vcmrIter (kuhnGridHierarchy n₀ L) k' k k₀ ω ℓ
                (gridToVec u₀) (gridToVec f) (uniformP1StiffnessMatrix κ) (gridToVec obs))
              (gridToVec f) (uniformP1StiffnessMatrix κ) (gridToVec obs)
              (finProdFinEquiv (i, j)) =
            vcmrIter (kuhnGridHierarchy n₀ L) (k' + 1) k k₀ ω ℓ
              (gridToVec u₀) (gridToVec f) (uniformP1StiffnessMatrix κ) (gridToVec obs)
              (finProdFinEquiv (i, j)) := by
          exact (congrFun (Function.iterate_succ_apply'
            (fun v ↦ vcmrStep (kuhnGridHierarchy n₀ L) k k₀ ω ℓ v
              (gridToVec f) (uniformP1StiffnessMatrix κ) (gridToVec obs))
            k' (gridToVec u₀)) (finProdFinEquiv (i, j))).symm
        exact hL.trans ((hstep.1 i j).trans (hR1.trans hR2))
      · rw [Function.iterate_succ_apply']; exact hstep.2.1 c i j
      · rw [Function.iterate_succ_apply']; exact hstep.2.2.1 i j
      · rw [Function.iterate_succ_apply']; exact hstep.2.2.2 i j
  simp only [Ψ, MultilevelUNet.realize_comp, MultilevelUNet.realize_conv1,
    Conv2DNet.realize_linear, eval_richOutCh0Layer, eval_initTriangleLiftLayer,
    GridTensor.supNorm_sub_le_iff hε.le]
  intro c i j
  have hc : c = 0 := Subsingleton.elim c 0
  subst hc
  have herr := (GridTensor.supNorm_sub_le_iff hε.le _ _).mp
    (hiter_approx _ hinit_box) 0 i j
  rw [eval_initTriangleLiftLayer] at herr
  have hvec : vecToGrid (n := n)
      (vcmrIter (kuhnGridHierarchy n₀ L) m k k₀ ω ℓ
        (gridToVec u₀) (gridToVec f) (uniformP1StiffnessMatrix κ) (gridToVec obs)) 0 i j =
      (vcmrStateStepLevel n₀ L k k₀ ω ℓ.1 ℓ.2)^[m]
        (u₀.concat ((triangleIntegrals κ).concat (f.concat obs))) 0 i j :=
    ((hiter_m m).1 i j).symm
  exact (congrArg (fun x ↦
    |MultilevelUNet.realize τ Ψ_iter
      (u₀.concat ((triangleIntegrals κ).concat (f.concat obs))) 0 i j - x| ≤ ε)
    hvec).mpr herr

/-- **Remark 1 (`\label{theorem: CNN for V-Cycle}`, `main.tex` lines 361–368, `H^1(D)` norm form)**:
For any P1 finite element basis `basis : Module.Basis (Fin (n * n)) ℝ V_h` on level `ℓ`
(`n = kuhnLevelDim n₀ ℓ.1`), `Ψ.realize τ (stack4 u₀ κ f obs)` approximates
`vcmrIter (kuhnGridHierarchy n₀ L) m k k₀ ω ℓ` within `ε` in `‖·‖_{V_h}` with parameter count
`≤ C * m * (k + k₀ + 1) * (ℓ.1 + 1)` whenever `1 ≤ m` (`≤ C * max m 1 * (k + k₀ + 1) *
(ℓ.1 + 1)` for all `m ∈ ℕ`), independent of grid resolution `n`, `M`, and `ε`. -/
theorem exists_unet_approx_vcmrIter {τ : ℝ → ℝ} (hτ : SatisfiesActivationAssump τ) :
    ∃ C : ℕ, ∀ (n₀ L m k k₀ : ℕ) {ω : ℝ}, 0 < ω →
      ∀ (ℓ : Fin (L + 1)) {V_h : Type*} [NormedAddCommGroup V_h] [NormedSpace ℝ V_h]
        (basis : Module.Basis (Fin (kuhnLevelDim n₀ ℓ.1 * kuhnLevelDim n₀ ℓ.1)) ℝ V_h)
        (M ε : ℝ), 0 < M → 0 < ε →
      let n := kuhnLevelDim n₀ ℓ.1
      ∃ Ψ : MultilevelUNet 4 1 n n n n,
        (1 ≤ m → Ψ.paramCount ≤ C * m * (k + k₀ + 1) * (ℓ.1 + 1)) ∧
        Ψ.paramCount ≤ C * max m 1 * (k + k₀ + 1) * (ℓ.1 + 1) ∧
        ∀ (u₀ κ f obs : GridTensor 1 n n),
          u₀.inBox M → κ.inBox M → f.inBox M → obs.inBox M →
          ‖feExpand basis (gridToVec (Ψ.realize τ (stack4 u₀ κ f obs))) -
            feExpand basis (vcmrIter (kuhnGridHierarchy n₀ L) m k k₀ ω ℓ
              (gridToVec u₀) (gridToVec f) (uniformP1StiffnessMatrix κ) (gridToVec obs))‖ ≤
            ε := by
  obtain ⟨C, hsup⟩ := exists_unet_approx_vcmrIter_supNorm hτ
  refine ⟨C, fun n₀ L m k k₀ {ω} hω ℓ {V_h} _ _ basis M ε hM hε ↦ ?_⟩
  let n := kuhnLevelDim n₀ ℓ.1
  let B_basis : ℝ := ∑ i : Fin (n * n), ‖basis i‖
  have hB_pos : 0 < B_basis + 1 := by
    have : 0 ≤ B_basis := Finset.sum_nonneg fun i _ ↦ norm_nonneg (basis i)
    linarith
  let δ : ℝ := ε / (B_basis + 1)
  have hδ : 0 < δ := div_pos hε hB_pos
  obtain ⟨Ψ, hparam1, hparam2, happ⟩ := hsup n₀ L m k k₀ hω ℓ M δ hM hδ
  refine ⟨Ψ, hparam1, hparam2, fun u₀ κ f obs hu₀ hκ hf hobs ↦ ?_⟩
  have h1 := norm_feExpand_sub_le_of_supNorm basis
    (Ψ.realize τ (stack4 u₀ κ f obs))
    (vecToGrid (n := n) (vcmrIter (kuhnGridHierarchy n₀ L) m k k₀ ω ℓ
      (gridToVec u₀) (gridToVec f) (uniformP1StiffnessMatrix κ) (gridToVec obs)))
  have h2 : B_basis * δ ≤ ε := by
    dsimp only [δ]
    rw [mul_div_assoc', div_le_iff₀ hB_pos]
    nlinarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ norm_nonneg (basis i))]
  have hB_nonneg : 0 ≤ B_basis := Finset.sum_nonneg fun i _ ↦ norm_nonneg (basis i)
  have h3 := (h1.trans (mul_le_mul_of_nonneg_left
    (happ u₀ κ f obs hu₀ hκ hf hobs) hB_nonneg)).trans h2
  exact (congrArg (fun v ↦
    ‖feExpand basis (gridToVec (Ψ.realize τ (stack4 u₀ κ f obs))) - feExpand basis v‖ ≤ ε)
    (gridToVec_vecToGrid (n := n) (vcmrIter (kuhnGridHierarchy n₀ L) m k k₀ ω ℓ
      (gridToVec u₀) (gridToVec f) (uniformP1StiffnessMatrix κ) (gridToVec obs)))).mp h3

/-- **Remark 1 (fixed smoothing steps `k, k₀`, `L^\infty` form)**: for fixed `(k, k₀)`, the
smoothing factor `(k + k₀ + 1)` is absorbed into `C`, giving `Ψ.paramCount ≤ C * m * (ℓ.1 + 1)`
when `1 ≤ m` (`≤ C * max m 1 * (ℓ.1 + 1)` for all `m ∈ ℕ`). -/
theorem exists_unet_approx_vcmrIter_supNorm_fixed_smoothings {τ : ℝ → ℝ}
    (hτ : SatisfiesActivationAssump τ) :
    ∀ k k₀ : ℕ, ∃ C : ℕ, ∀ (n₀ L m : ℕ) {ω : ℝ}, 0 < ω →
      ∀ (ℓ : Fin (L + 1)) (M ε : ℝ), 0 < M → 0 < ε →
      let n := kuhnLevelDim n₀ ℓ.1
      ∃ Ψ : MultilevelUNet 4 1 n n n n,
        (1 ≤ m → Ψ.paramCount ≤ C * m * (ℓ.1 + 1)) ∧
        Ψ.paramCount ≤ C * max m 1 * (ℓ.1 + 1) ∧
        ∀ (u₀ κ f obs : GridTensor 1 n n),
          u₀.inBox M → κ.inBox M → f.inBox M → obs.inBox M →
          (Ψ.realize τ (stack4 u₀ κ f obs) -
            vecToGrid (vcmrIter (kuhnGridHierarchy n₀ L) m k k₀ ω ℓ
              (gridToVec u₀) (gridToVec f) (uniformP1StiffnessMatrix κ)
              (gridToVec obs))).supNorm ≤ ε := by
  intro k k₀
  obtain ⟨C₀, h₀⟩ := exists_unet_approx_vcmrIter_supNorm hτ
  refine ⟨C₀ * (k + k₀ + 1), fun n₀ L m {ω} hω ℓ M ε hM hε ↦ ?_⟩
  obtain ⟨Ψ, hp1, hp2, happ⟩ := h₀ n₀ L m k k₀ hω ℓ M ε hM hε
  refine ⟨Ψ, fun hm ↦ ?_, ?_, happ⟩
  · have heq : C₀ * (k + k₀ + 1) * m * (ℓ.1 + 1) =
        C₀ * m * (k + k₀ + 1) * (ℓ.1 + 1) := by ring
    simpa [heq] using hp1 hm
  · have heq : C₀ * (k + k₀ + 1) * max m 1 * (ℓ.1 + 1) =
        C₀ * max m 1 * (k + k₀ + 1) * (ℓ.1 + 1) := by ring
    simpa [heq] using hp2

/-- **Remark 1 (fixed smoothing steps `k, k₀`, `H^1(D)` norm form)**: for fixed `(k, k₀)`, the
smoothing factor `(k + k₀ + 1)` is absorbed into `C`, giving `Ψ.paramCount ≤ C * m * (ℓ.1 + 1)`
when `1 ≤ m` (`≤ C * max m 1 * (ℓ.1 + 1)` for all `m ∈ ℕ`). -/
theorem exists_unet_approx_vcmrIter_fixed_smoothings {τ : ℝ → ℝ}
    (hτ : SatisfiesActivationAssump τ) :
    ∀ k k₀ : ℕ, ∃ C : ℕ, ∀ (n₀ L m : ℕ) {ω : ℝ}, 0 < ω →
      ∀ (ℓ : Fin (L + 1)) {V_h : Type*} [NormedAddCommGroup V_h] [NormedSpace ℝ V_h]
        (basis : Module.Basis (Fin (kuhnLevelDim n₀ ℓ.1 * kuhnLevelDim n₀ ℓ.1)) ℝ V_h)
        (M ε : ℝ), 0 < M → 0 < ε →
      let n := kuhnLevelDim n₀ ℓ.1
      ∃ Ψ : MultilevelUNet 4 1 n n n n,
        (1 ≤ m → Ψ.paramCount ≤ C * m * (ℓ.1 + 1)) ∧
        Ψ.paramCount ≤ C * max m 1 * (ℓ.1 + 1) ∧
        ∀ (u₀ κ f obs : GridTensor 1 n n),
          u₀.inBox M → κ.inBox M → f.inBox M → obs.inBox M →
          ‖feExpand basis (gridToVec (Ψ.realize τ (stack4 u₀ κ f obs))) -
            feExpand basis (vcmrIter (kuhnGridHierarchy n₀ L) m k k₀ ω ℓ
              (gridToVec u₀) (gridToVec f) (uniformP1StiffnessMatrix κ) (gridToVec obs))‖ ≤
            ε := by
  intro k k₀
  obtain ⟨C₀, h₀⟩ := exists_unet_approx_vcmrIter hτ
  refine ⟨C₀ * (k + k₀ + 1), fun n₀ L m {ω} hω ℓ {V_h} _ _ basis M ε hM hε ↦ ?_⟩
  obtain ⟨Ψ, hp1, hp2, happ⟩ := h₀ n₀ L m k k₀ hω ℓ basis M ε hM hε
  refine ⟨Ψ, fun hm ↦ ?_, ?_, happ⟩
  · have heq : C₀ * (k + k₀ + 1) * m * (ℓ.1 + 1) =
        C₀ * m * (k + k₀ + 1) * (ℓ.1 + 1) := by ring
    simpa [heq] using hp1 hm
  · have heq : C₀ * (k + k₀ + 1) * max m 1 * (ℓ.1 + 1) =
        C₀ * max m 1 * (k + k₀ + 1) * (ℓ.1 + 1) := by ring
    simpa [heq] using hp2

end VCycleExpressivity

/-! ### 2. Multi-Level Telescoping Decomposition and Tolerance Relaxation (Section 5.2) -/

section MultilevelAdvantage

/-- **Telescoping multi-level decomposition (`main.tex` lines 381–384)**: if `u 0 = 0` and
`v ℓ = u ℓ - u (ℓ - 1)`, then `u L = ∑_{ℓ=1}^L v ℓ`. -/
theorem multilevel_telescoping_decomp {V : Type*} [AddCommGroup V]
    (u : ℕ → V) (hu0 : u 0 = 0) (L : ℕ) :
    u L = ∑ ℓ ∈ Finset.Icc 1 L, (u ℓ - u (ℓ - 1)) := by
  induction L with
  | zero => simp [hu0]
  | succ L ih =>
    have hIcc : Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : L + 1 ∉ Finset.Icc 1 L := by simp
    rw [hIcc, Finset.sum_insert hnot, ← ih]
    simp

/-- Equivalence between normalized approximation `‖Ψ_ℓ - b_ℓ⁻¹ • v_ℓ‖ ≤ ε_ℓ` (`b_ℓ > 0`) and
scaled approximation `‖b_ℓ • Ψ_ℓ - v_ℓ‖ ≤ b_ℓ * ε_ℓ` (`main.tex` lines 388–392). -/
theorem norm_smul_sub_le_of_norm_sub_inv_smul_le {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {b ε : ℝ} (hb : 0 < b) {Ψ v : V}
    (h : ‖Ψ - b⁻¹ • v‖ ≤ ε) :
    ‖b • Ψ - v‖ ≤ b * ε := by
  have heq : b • Ψ - v = b • (Ψ - b⁻¹ • v) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
  rw [heq, norm_smul, Real.norm_of_nonneg hb.le]
  exact mul_le_mul_of_nonneg_left h hb.le

/-- Weighted multi-level approximation error bound (`main.tex` lines 390–393): if `u 0 = 0`,
`v ℓ = u ℓ - u (ℓ - 1)`, and `‖b ℓ • Ψ ℓ - v ℓ‖ ≤ b ℓ * ε_level ℓ` for each `ℓ ∈ {1, …, L}`,
then `‖(∑_{ℓ=1}^L b ℓ • Ψ ℓ) - u L‖ ≤ ∑_{ℓ=1}^L b ℓ * ε_level ℓ`. -/
theorem norm_multilevel_approx_sub_le {V : Type*} [NormedAddCommGroup V] [Module ℝ V]
    (u : ℕ → V) (hu0 : u 0 = 0) (b ε_level : ℕ → ℝ) (Ψ : ℕ → V) (L : ℕ)
    (hlevel : ∀ ℓ ∈ Finset.Icc 1 L, ‖b ℓ • Ψ ℓ - (u ℓ - u (ℓ - 1))‖ ≤ b ℓ * ε_level ℓ) :
    ‖(∑ ℓ ∈ Finset.Icc 1 L, b ℓ • Ψ ℓ) - u L‖ ≤
      ∑ ℓ ∈ Finset.Icc 1 L, b ℓ * ε_level ℓ := by
  rw [multilevel_telescoping_decomp u hu0 L, ← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum hlevel)

/-- **Exponential tolerance relaxation (`Eq. \eqref{equation:multilevel-error}`, `main.tex` lines
396–401)**: if the normalization constants decay dyadically (`0 ≤ b ℓ ≤ C_{f,φ} * 2^{-ℓ}`, e.g.
from `b_ℓ = ‖v_ℓ‖ ≤ C' h_ℓ` with `h_ℓ ≤ C'' 2^{-ℓ}` via `[Bierig2015ConvergenceAO, Eqs. 6.10,
7.6]`), then requiring each level model `Ψ_ℓ` (`ℓ = 1, …, L`) to achieve only the exponentially
relaxed accuracy
`ε_ℓ ≤ ε * 2^ℓ / (L * C_{f,φ})`
guarantees total multi-level approximation error `‖(∑_{ℓ=1}^L b_ℓ • Ψ_ℓ) - u_L‖ ≤ ε`. -/
theorem norm_multilevel_approx_le_of_dyadic_decay {V : Type*} [NormedAddCommGroup V] [Module ℝ V]
    (u : ℕ → V) (hu0 : u 0 = 0) (b ε_level : ℕ → ℝ) (Ψ : ℕ → V)
    {L : ℕ} (hL : 1 ≤ L) {C_fφ ε : ℝ} (hC : 0 < C_fφ) (_hε : 0 < ε)
    (_hb_nonneg : ∀ ℓ ∈ Finset.Icc 1 L, 0 ≤ b ℓ)
    (hb_decay : ∀ ℓ ∈ Finset.Icc 1 L, b ℓ ≤ C_fφ * (2 : ℝ)⁻¹ ^ ℓ)
    (hε_nonneg : ∀ ℓ ∈ Finset.Icc 1 L, 0 ≤ ε_level ℓ)
    (hε_tol : ∀ ℓ ∈ Finset.Icc 1 L, ε_level ℓ ≤ ε * (2 : ℝ) ^ ℓ / ((L : ℝ) * C_fφ))
    (hlevel : ∀ ℓ ∈ Finset.Icc 1 L, ‖b ℓ • Ψ ℓ - (u ℓ - u (ℓ - 1))‖ ≤ b ℓ * ε_level ℓ) :
    ‖(∑ ℓ ∈ Finset.Icc 1 L, b ℓ • Ψ ℓ) - u L‖ ≤ ε := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm : ∀ ℓ ∈ Finset.Icc 1 L, b ℓ * ε_level ℓ ≤ ε / (L : ℝ) := by
    intro ℓ hℓ
    calc
      b ℓ * ε_level ℓ
        ≤ (C_fφ * (2 : ℝ)⁻¹ ^ ℓ) * (ε * (2 : ℝ) ^ ℓ / ((L : ℝ) * C_fφ)) :=
          mul_le_mul (hb_decay ℓ hℓ) (hε_tol ℓ hℓ) (hε_nonneg ℓ hℓ) (by positivity)
      _ = (C_fφ / C_fφ) * ((2 : ℝ)⁻¹ ^ ℓ * (2 : ℝ) ^ ℓ) * (ε / (L : ℝ)) := by ring
      _ = 1 * 1 * (ε / (L : ℝ)) := by
          rw [div_self hC.ne', ← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
      _ = ε / (L : ℝ) := by ring
  calc
    ‖(∑ ℓ ∈ Finset.Icc 1 L, b ℓ • Ψ ℓ) - u L‖
      ≤ ∑ ℓ ∈ Finset.Icc 1 L, b ℓ * ε_level ℓ :=
        norm_multilevel_approx_sub_le u hu0 b ε_level Ψ L hlevel
    _ ≤ ∑ _ ∈ Finset.Icc 1 L, ε / (L : ℝ) := Finset.sum_le_sum hterm
    _ = ((Finset.Icc 1 L).card : ℝ) * (ε / (L : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = (L : ℝ) * (ε / (L : ℝ)) := by
        have hcard : (Finset.Icc 1 L).card = L := by simp
        rw [hcard]
    _ = ε := mul_div_cancel₀ ε hL_pos.ne'

end MultilevelAdvantage

/-! ### 3. Joint Intended-Domain Instantiation on the 2D Kuhn Hierarchy -/

section JointDomainWitness

/-- **Joint non-degenerate domain instantiation**: on the 2-level 2D uniform Kuhn dyadic hierarchy
`kuhnGridHierarchy 1 1` (coarse `1 × 1` grid and fine `3 × 3` grid) with `Real.softplus`
activation, positive conductivity `κ = 1`, non-zero source `f = 1`, and non-zero obstacle `obs`,
monotone compatibility, V-cycle obstacle admissibility, U-Net V-cycle expressivity (`Remark 1`),
and multi-level dyadic tolerance relaxation (`Eq. \eqref{equation:multilevel-error}`) all hold
jointly. -/
theorem exists_multilevel_kuhn_joint_witness :
    let H := kuhnGridHierarchy 1 1
    let ℓ : Fin 2 := ⟨1, by decide⟩
    let κ : GridTensor 1 3 3 := fun _ _ _ ↦ 1
    let f : GridTensor 1 3 3 := fun _ _ _ ↦ 1
    let obs : GridTensor 1 3 3 := fun _ i j ↦ if i.1 = 1 ∧ j.1 = 1 then 1 else 0
    H.IsSubMonotoneCompatible ∧
    (∀ j : Fin (H.N ℓ),
      gridToVec obs j ≤
        vcmrIter H 1 1 1 (1 / 16) ℓ
          (gridToVec obs) (gridToVec f) (uniformP1StiffnessMatrix κ) (gridToVec obs) j) ∧
    (∃ Ψ : MultilevelUNet 4 1 3 3 3 3,
      (Ψ.realize Real.softplus (stack4 obs κ f obs) -
        vecToGrid (n := 3) (vcmrIter H 1 1 1 (1 / 16) ℓ
          (gridToVec obs) (gridToVec f) (uniformP1StiffnessMatrix κ) (gridToVec obs))).supNorm ≤
        1 / 100) := by
  dsimp only
  have hcompat := isSubMonotoneCompatible_kuhnGridHierarchy 1 1
  have hfeas : ∀ j : Fin ((kuhnGridHierarchy 1 1).N ⟨1, by decide⟩),
      gridToVec (fun (_ : Fin 1) (i j : Fin 3) ↦ if i.1 = 1 ∧ j.1 = 1 then 1 else 0) j ≤
        vcmrIter (kuhnGridHierarchy 1 1) 1 1 1 (1 / 16) ⟨1, by decide⟩
          (gridToVec (fun (_ : Fin 1) (i j : Fin 3) ↦ if i.1 = 1 ∧ j.1 = 1 then 1 else 0))
          (gridToVec (fun (_ : Fin 1) (_ _ : Fin 3) ↦ 1))
          (uniformP1StiffnessMatrix (fun (_ : Fin 1) (_ _ : Fin 3) ↦ 1))
          (gridToVec (fun (_ : Fin 1) (i j : Fin 3) ↦ if i.1 = 1 ∧ j.1 = 1 then 1 else 0)) j :=
    vcmrIter_kuhn_feasible 1 1 1 1 1 (1 / 16) ⟨1, by decide⟩ _ _ _ _ (fun _ ↦ le_rfl)
  obtain ⟨_, hunet⟩ := exists_unet_approx_vcmrIter_supNorm satisfiesActivationAssump_softplus
  obtain ⟨Ψ, _, _, happ⟩ := hunet 1 1 1 1 1 (by norm_num : (0 : ℝ) < 1 / 16) ⟨1, by decide⟩
    1 (1 / 100) zero_lt_one (by norm_num)
  have hbox1 : GridTensor.inBox 1 (fun (_ : Fin 1) (_ _ : Fin 3) ↦ (1 : ℝ)) := by
    intro _ _ _; norm_num
  have hbox_obs : GridTensor.inBox 1
      (fun (_ : Fin 1) (i j : Fin 3) ↦ if i.1 = 1 ∧ j.1 = 1 then (1 : ℝ) else 0) := by
    intro _ i j; dsimp only; split_ifs <;> norm_num
  refine ⟨hcompat, hfeas, ⟨Ψ, ?_⟩⟩
  exact happ _ _ _ _ hbox_obs hbox1 hbox1 hbox_obs

end JointDomainWitness

end Papers.arxiv_2504_05026
