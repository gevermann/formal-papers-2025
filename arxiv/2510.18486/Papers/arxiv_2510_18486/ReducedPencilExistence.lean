module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Eslahchi, E. Kokabifar, "Prescribed
   Eigenvalues via Optimal Perturbation of main-diagonal submatrix", arXiv:2510.18486,
   https://arxiv.org/abs/2510.18486v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18486.ReducedPencil

import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Existence of a Global Maximizer for the Reduced Schur Pencil

Formalization of the existence of a finite global maximizer `γ_*` in Definition 2.5 and Section
3.2 of `arXiv:2510.18486v1`:

1. **Continuity and upper-triangular reduction**: `γ ↦ s_{k(m - 1)}(S_k(D, γ))` is continuous on
   `ℂ^{k × k}` and depends only on the strictly upper-triangular entries `γ_{ij}` (`i < j`).
2. **Asymptotic coercivity**: when `IsUnit (A - lam i • 1)` for all `i` and
   `k ≤ (schurBlockCoupling A B C lam i j).rank` (`i < j`),
   `tendsto_singularValues_reducedPencil_zero` implies that `s_{k(m - 1)}(S_k(D, γ)) → 0` as
   strictly upper-triangular `γ` leaves bounded sets.
3. **Compactness attainment (`exists_isMax_singularValues_reducedPencil`)**: reduction to a closed
   ball yields a finite strictly upper-triangular global maximizer `γ_*`.

## Main declarations

- `Papers.arxiv_2510_18486.exists_isMax_singularValues_reducedPencil`

## Source correspondence

- `K_eigenvalue_SBMD.tex`, Definition 2.5 (lines 285–292) and
  Section 3.2 (lines 483–530).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_18486

section MaximizerExistence

open Matrix Filter Topology Module WithLp
open scoped Kronecker InnerProductSpace

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

private lemma continuous_finset_sum_pi {α X : Type*} [TopologicalSpace X]
    (s : Finset α) (g : α → X → ℂ) (hg : ∀ x ∈ s, Continuous (g x)) :
    Continuous fun γ : X ↦ ∑ x ∈ s, g x γ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
      have heq : (fun γ : X ↦ ∑ x ∈ insert a s, g x γ) = fun γ ↦ g a γ + ∑ x ∈ s, g x γ := by
        ext γ; exact Finset.sum_insert ha
      rw [heq]
      exact (hg a (Finset.mem_insert_self a s)).add
        (ih fun x hx ↦ hg x (Finset.mem_insert_of_mem hx))

/-- **Global maximizer existence (Definition 2.5 `\label{sstar3}` / Section 3.2):**
For `1 ≤ k ≤ Fintype.card ι₂`, if `IsUnit (A - lam i • 1)` for all `i` and
`k ≤ (schurBlockCoupling A B C lam i j).rank` for all `i < j`, then the singular-value objective
`γ ↦ (toEuclideanLin (reducedPencil A B C D lam γ)).singularValues (k * (Fintype.card ι₂ - 1))`
attains its global maximum over `Fin k → Fin k → ℂ` at a finite strictly upper-triangular point
`γ_star`. -/
theorem exists_isMax_singularValues_reducedPencil {k : ℕ} (hk : 1 ≤ k)
    (hkm : k ≤ Fintype.card ι₂) (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₁ ι₂ ℂ)
    (C : Matrix ι₂ ι₁ ℂ) (D : Matrix ι₂ ι₂ ℂ) (lam : Fin k → ℂ)
    (hA : ∀ i : Fin k, IsUnit (A - lam i • (1 : Matrix ι₁ ι₁ ℂ)))
    (hN : ∀ i j : Fin k, i < j → k ≤ (schurBlockCoupling A B C lam i j).rank) :
    ∃ γ_star : Fin k → Fin k → ℂ,
      (∀ i j : Fin k, ¬ i < j → γ_star i j = 0) ∧
      ∀ γ : Fin k → Fin k → ℂ,
        (toEuclideanLin (reducedPencil A B C D lam γ)).singularValues
          (k * (Fintype.card ι₂ - 1)) ≤
        (toEuclideanLin (reducedPencil A B C D lam γ_star)).singularValues
          (k * (Fintype.card ι₂ - 1)) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let idx := k * (Fintype.card ι₂ - 1)
  let f : (Fin k → Fin k → ℂ) → ℝ := fun γ ↦
    (toEuclideanLin (reducedPencil A B C D lam γ)).singularValues idx
  have hcont_entry (p q : Fin k × ι₂) :
      Continuous fun γ : Fin k → Fin k → ℂ ↦ reducedPencil A B C D lam γ p q := by
    have hind : ∀ (n : ℕ) (i j : Fin k) (r s : ι₁), k - i.val = n →
        Continuous fun γ : Fin k → Fin k → ℂ ↦ shiftedPencilInvBlock A lam γ i j r s := by
      intro n; induction n using Nat.strong_induction_on with
      | ind n ih =>
          intro i j r s hn
          rcases lt_trichotomy i j with hlt | rfl | hgt
          · have heq : (fun γ : Fin k → Fin k → ℂ ↦ shiftedPencilInvBlock A lam γ i j r s) =
                fun γ ↦ -∑ t : ι₁, (A - lam i • (1 : Matrix ι₁ ι₁ ℂ))⁻¹ r t *
                  ∑ u ∈ Finset.Ioc i j, γ i u * shiftedPencilInvBlock A lam γ u j t s := by
              ext γ; rw [shiftedPencilInvBlock_of_lt A lam γ hlt, Matrix.neg_apply,
                Matrix.mul_apply]
              congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
              simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
            rw [heq]
            refine Continuous.neg (continuous_finset_sum_pi Finset.univ _ fun t _ ↦
              continuous_const.mul (continuous_finset_sum_pi (Finset.Ioc i j) _ fun u hu ↦ ?_))
            have hiu : i.val < u.val := (Finset.mem_Ioc.mp hu).1
            have huk : u.val < k := u.isLt
            have hγ_cont : Continuous fun γ : Fin k → Fin k → ℂ ↦ γ i u :=
              (continuous_apply u).comp (continuous_apply i)
            exact hγ_cont.mul (ih (k - u.val) (by omega) u j t s rfl)
          · simp only [shiftedPencilInvBlock_self]; exact continuous_const
          · have heq : (fun γ : Fin k → Fin k → ℂ ↦ shiftedPencilInvBlock A lam γ i j r s) =
                fun _ ↦ 0 := by
              ext γ; rw [shiftedPencilInvBlock_of_gt A lam γ hgt]; rfl
            rw [heq]; exact continuous_const
    have hS_eq : (fun γ : Fin k → Fin k → ℂ ↦ reducedPencil A B C D lam γ p q) =
        fun γ ↦ shiftedPencil D lam γ p q -
          ∑ b : Fin k × ι₁, ∑ c : Fin k × ι₁,
            ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ C) p b *
              shiftedPencilInvBlock A lam γ b.1 c.1 b.2 c.2 *
              ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ B) c q := by
      ext γ; rw [reducedPencil_eq_sub_of_isUnit A B C D lam γ hA]
      simp only [Matrix.sub_apply, Matrix.mul_apply, shiftedPencilInv_apply, Finset.sum_mul,
        mul_assoc]
      congr 1; exact Finset.sum_comm
    have hQD : Continuous fun γ : Fin k → Fin k → ℂ ↦ shiftedPencil D lam γ p q := by
      rcases p with ⟨i, r⟩; rcases q with ⟨j, s⟩
      by_cases hij : i = j
      · subst hij; simp only [shiftedPencil_apply, ↓reduceIte]; exact continuous_const
      · by_cases hlt : i < j
        · simp only [shiftedPencil_apply, hij, ↓reduceIte, hlt, Matrix.smul_apply, smul_eq_mul]
          have hγ_cont : Continuous fun γ : Fin k → Fin k → ℂ ↦ γ i j :=
            (continuous_apply j).comp (continuous_apply i)
          exact hγ_cont.mul continuous_const
        · simp only [shiftedPencil_apply, hij, ↓reduceIte, hlt]; exact continuous_const
    rw [hS_eq]
    refine hQD.sub (continuous_finset_sum_pi Finset.univ _ fun b _ ↦
      continuous_finset_sum_pi Finset.univ _ fun c _ ↦ ?_)
    exact (continuous_const.mul (hind (k - b.1.val) b.1 c.1 b.2 c.2 rfl)).mul continuous_const
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]; intro γ₀
    rw [Metric.continuousAt_iff]; intro ε hε
    have hk_pos : 0 < k := hk
    have hι_pos : 0 < Fintype.card ι₂ := lt_of_lt_of_le hk hkm
    let N := Fintype.card (Fin k × ι₂)
    have hN_pos : 0 < N := by
      simp [N, Fintype.card_prod, Fintype.card_fin, hk_pos, hι_pos]
    let C_ent : ℝ := (N : ℝ)
    have hC_pos : 0 < C_ent := Nat.cast_pos.mpr hN_pos
    let ε_ent : ℝ := ε / (2 * C_ent * C_ent)
    have hε_ent_pos : 0 < ε_ent := div_pos hε (by positivity)
    have hnear : ∀ p q : Fin k × ι₂,
        ∃ δ > 0, ∀ γ : Fin k → Fin k → ℂ, dist γ γ₀ < δ →
          ‖reducedPencil A B C D lam γ p q - reducedPencil A B C D lam γ₀ p q‖ <
            ε_ent := fun p q ↦ by
      simpa [Complex.dist_eq] using
        Metric.continuousAt_iff.mp (hcont_entry p q).continuousAt ε_ent hε_ent_pos
    choose δ hδ_pos hδ_bound using hnear
    have : Nonempty ((Fin k × ι₂) × (Fin k × ι₂)) := by
      obtain ⟨y₀⟩ := Fintype.card_pos_iff.mp hι_pos
      exact ⟨((⟨0, hk⟩, y₀), (⟨0, hk⟩, y₀))⟩
    let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty
      (fun pq : (Fin k × ι₂) × (Fin k × ι₂) ↦ δ pq.1 pq.2)
    have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff _).mpr fun pq _ ↦ hδ_pos pq.1 pq.2
    refine ⟨δ₀, hδ₀_pos, fun {γ} hγ ↦ ?_⟩
    have hweyl := LinearMap.abs_singularValues_sub_singularValues_le
      (toEuclideanLin (reducedPencil A B C D lam γ))
      (toEuclideanLin (reducedPencil A B C D lam γ₀)) idx
    let M_diff := reducedPencil A B C D lam γ - reducedPencil A B C D lam γ₀
    have hop_le :
        ‖LinearMap.toContinuousLinearMap
          (toEuclideanLin (reducedPencil A B C D lam γ) -
            toEuclideanLin (reducedPencil A B C D lam γ₀))‖ ≤ ε / 2 := by
      rw [← map_sub]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
      have hcoord (p : Fin k × ι₂) :
          ‖((toEuclideanLin M_diff) x).ofLp p‖ ≤ (N : ℝ) * ε_ent * ‖x‖ := by
        simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, WithLp.ofLp_toLp]
        refine (norm_sum_le _ _).trans ?_
        have hterm (q : Fin k × ι₂) : ‖M_diff p q * x.ofLp q‖ ≤ ε_ent * ‖x‖ := by
          rw [norm_mul]
          have hlt_pq : dist γ γ₀ < δ p q :=
            lt_of_lt_of_le hγ (Finset.inf'_le _ (Finset.mem_univ (p, q)))
          exact mul_le_mul (hδ_bound p q γ hlt_pq).le (PiLp.norm_apply_le x q)
            (norm_nonneg _) hε_ent_pos.le
        refine (Finset.sum_le_sum fun q _ ↦ hterm q).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
        rfl
      have hnorm_sum :
          ‖(toEuclideanLin M_diff) x‖ ≤ ∑ p : Fin k × ι₂, ‖((toEuclideanLin M_diff) x).ofLp p‖ := by
        refine (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mp ?_
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
      calc ‖LinearMap.toContinuousLinearMap (toEuclideanLin M_diff) x‖
          = ‖(toEuclideanLin M_diff) x‖ := rfl
        _ ≤ ∑ p : Fin k × ι₂, ‖((toEuclideanLin M_diff) x).ofLp p‖ := hnorm_sum
        _ ≤ ∑ _ : Fin k × ι₂, (N : ℝ) * ε_ent * ‖x‖ :=
              Finset.sum_le_sum fun p _ ↦ hcoord p
        _ = (N : ℝ) * ((N : ℝ) * ε_ent * ‖x‖) := by
              rw [Finset.sum_const, nsmul_eq_mul]; rfl
        _ = (ε / 2) * ‖x‖ := by
              have hC_ne : C_ent ≠ 0 := hC_pos.ne'
              dsimp only [ε_ent, C_ent]
              field_simp [hC_ne]
    rw [Real.dist_eq]
    linarith
  let U_tri : Set (Fin k → Fin k → ℂ) := { γ | ∀ i j : Fin k, ¬ i < j → γ i j = 0 }
  have hU_closed : IsClosed U_tri := by
    have heq : U_tri = ⋂ (p : { p : Fin k × Fin k // ¬ p.1 < p.2 }),
        { γ : Fin k → Fin k → ℂ | γ p.1.1 p.1.2 = 0 } := by
      ext γ; simp [U_tri]
    rw [heq]
    refine isClosed_iInter fun p ↦ isClosed_eq
      ((continuous_apply p.1.2).comp (continuous_apply p.1.1)) continuous_const
  let proj : (Fin k → Fin k → ℂ) → (Fin k → Fin k → ℂ) :=
    fun γ i j ↦ if i < j then γ i j else 0
  have hproj_mem (γ : Fin k → Fin k → ℂ) : proj γ ∈ U_tri := by
    intro i j hnot; simp [proj, hnot]
  have hf_proj (γ : Fin k → Fin k → ℂ) : f (proj γ) = f γ := by
    dsimp only [f]
    rw [reducedPencil_congr_upper A B C D lam hA (γ₁ := proj γ) (γ₂ := γ)
      fun i j hij ↦ by simp [proj, hij]]
  have h0_mem : (0 : Fin k → Fin k → ℂ) ∈ U_tri := fun _ _ _ ↦ rfl
  have hcoercive (c : ℝ) (hc : 0 < c) :
      ∃ R : ℝ, ∀ γ ∈ U_tri, R ≤ ‖γ‖ → f γ < c := by
    have htend := tendsto_singularValues_reducedPencil_zero hk hkm A B C D lam hA hN
    have hev : ∀ᶠ b in Bornology.cobounded (Fin k → Fin k → ℂ),
        ∀ γ : Fin k → Fin k → ℂ, proj γ = b → dist (f γ) 0 < c :=
      Filter.eventually_comap.mp (Metric.tendsto_nhds.mp htend c hc)
    obtain ⟨R₀, -, hR₀⟩ :=
      (Metric.hasBasis_cobounded_compl_closedBall (0 : Fin k → Fin k → ℂ)).eventually_iff.mp hev
    refine ⟨R₀ + 1, fun γ hγ_tri hRγ ↦ ?_⟩
    have hproj_eq : proj γ = γ := by
      ext i j
      by_cases hij : i < j
      · simp [proj, hij]
      · simp [proj, hij, hγ_tri i j hij]
    have hcomp : γ ∈ (Metric.closedBall (0 : Fin k → Fin k → ℂ) R₀)ᶜ := by
      simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right]
      linarith
    have hdist := hR₀ hcomp γ hproj_eq
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (LinearMap.singularValues_nonneg _ _)] at hdist
    exact hdist
  by_cases hex_pos : ∃ γ₁ ∈ U_tri, 0 < f γ₁
  · obtain ⟨γ₁, hγ₁_mem, hγ₁_pos⟩ := hex_pos
    obtain ⟨R, hR⟩ := hcoercive (f γ₁) hγ₁_pos
    let R' : ℝ := max R ‖γ₁‖
    let K_ball : Set (Fin k → Fin k → ℂ) := U_tri ∩ Metric.closedBall 0 R'
    have hK_compact : IsCompact K_ball :=
      (isCompact_closedBall (0 : Fin k → Fin k → ℂ) R').inter_left hU_closed
    have hγ₁_K : γ₁ ∈ K_ball := ⟨hγ₁_mem, by simp [Metric.mem_closedBall, R']⟩
    obtain ⟨γ_star, hγs_K, hγs_max⟩ :=
      hK_compact.exists_isMaxOn ⟨γ₁, hγ₁_K⟩ hf_cont.continuousOn
    refine ⟨γ_star, hγs_K.1, fun γ ↦ ?_⟩
    change f γ ≤ f γ_star
    rw [← hf_proj γ]
    by_cases hle : ‖proj γ‖ ≤ R'
    · exact hγs_max ⟨hproj_mem γ, by simpa [Metric.mem_closedBall] using hle⟩
    · push Not at hle
      have hR_le : R ≤ ‖proj γ‖ := (le_max_left R ‖γ₁‖).trans hle.le
      exact (hR (proj γ) (hproj_mem γ) hR_le).le.trans (hγs_max hγ₁_K)
  · push Not at hex_pos
    refine ⟨0, h0_mem, fun γ ↦ ?_⟩
    change f γ ≤ f 0
    rw [← hf_proj γ]
    have hle0 : f (proj γ) ≤ 0 := hex_pos (proj γ) (hproj_mem γ)
    have h0_eq : f 0 = 0 :=
      le_antisymm (hex_pos 0 h0_mem) (LinearMap.singularValues_nonneg _ _)
    linarith

end MaximizerExistence

end Papers.arxiv_2510_18486
