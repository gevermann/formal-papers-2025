/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Michael Shavlovsky, Holakou
   Rahmanian, Tesi Xiao, Lexing Ying, "An efficient algorithm for entropic optimal transport
   under martingale-type constraints", arXiv:2508.17641, https://arxiv.org/abs/2508.17641, DOI:
   https://doi.org/10.1007/s40687-026-00637-8. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17641.ApproxHessianSparsity
public import Papers.arxiv_2508_17641.SMOT

/-!
# Basic-Solution Sparsity and Weed Exponential Convergence for Entropic SMOT

Formalizes the polyhedral geometry, basic-solution sparsity ($2n - 1 + nd$ nonzeros), slack
polytope $\ell_1$-radius bound, unique entropic SMOT minimizer $P^\star_\eta$, Weed exponential
convergence, and approximate sparsity of $P^\star_\eta$ from Section 5 (line 551) of
Tang–Shavlovsky–Rahmanian–Xiao–Ying, *An efficient algorithm for entropic optimal transport under
martingale-type constraints* (`arXiv:2508.17641`, `main.tex`),
under standard Lean axioms in `namespace Papers.arxiv_2508_17641`.

## Main declarations
- **Exact SMOT polyhedron, compactness & basic-solution sparsity**:
  `SmotPolyIdx`, `smotPolyFun`, `smotPolyRhs`, `polyhedron_smotPolyFun_eq`, `convex_smotFeasible`,
  `isClosed_smotFeasible`, `isCompact_smotFeasible`, `exists_finset_extremePoints_smotFeasible`,
  `smot_extremePoint_nnz_le_of_gt`, `smot_extremePoint_nnz_le`, `smot_unique_opt_nnz_le`.
- **Slack polytope, $\ell_1$-radius bound & unique entropic SMOT minimizer**:
  `mem_smotSlackFeasible_iff_fst_mem_and_snd_eq`, `image_packSmotVar_smotFeasible`,
  `isCompact_entropicLpFeasible_smotConstraintMatrix`, `SmotSlackPolyIdx`, `smotSlackPolyFun`,
  `smotSlackPolyRhs`, `polyhedron_smotSlackPolyFun_eq`,
  `exists_finset_extremePoints_smotSlackFeasible`, `smotSlackL1Bound`, `one_le_smotSlackL1Bound`,
  `smotSlackFeasible_l1_bound`, `existsUnique_smotEntropicObj`, `smotEntropicOpt`,
  `smotEntropicOpt_spec`, `smotEntropicOpt_unique`, `smotEntropicOptPlan`,
  `smotEntropicOptPlan_mem_smotFeasible`, `packSmotVar_gibbs_eq_smotEntropicOpt_of_isMaxOn`,
  `smotGibbsPlan_eq_smotEntropicOptPlan_of_isMaxOn`.
- **Weed exponential convergence & approximate sparsity of $P^\star_\eta$**:
  `smot_exp_convergence_rect`, `smot_exp_convergence`, `smot_entropic_opt_approx_sparse`.
- **Non-vacuity witness**: `smotConvergence_fin_two_witness`.

## Source correspondence (`arXiv:2508.17641`, `main.tex`)
- `\label{eqn: LP super-martingale}` & Section 5 (line 551): `polyhedron_smotPolyFun_eq`,
  `smot_extremePoint_nnz_le`, `smot_unique_opt_nnz_le`, `smotSlackFeasible_l1_bound`,
  `smotEntropicOptPlan`, `smot_exp_convergence_rect`, `smot_exp_convergence`,
  `smot_entropic_opt_approx_sparse`.

## Formalization Notes
None.
-/

public section
open Filter LinearProgramming Set Topology
open scoped Matrix
namespace Papers.arxiv_2508_17641

/-! ### 1. Polyhedrality, Compactness, and Basic-Solution Sparsity of Exact SMOT -/
section ExactSmotPolyhedron

/-- Index type for the half-space representation of `smotFeasible r c V W`. -/
abbrev SmotPolyIdx (ι κ δ : Type*) := (ι × κ) ⊕ ι ⊕ ι ⊕ κ ⊕ κ ⊕ (ι × δ)

section PolyFunDefs
variable {ι κ δ : Type*} [Fintype ι] [Fintype κ] (V : Matrix κ δ ℝ)

/-- Dual linear functionals cutting out `smotFeasible` as a `TauCeti.polyhedron`. -/
def smotPolyFun : SmotPolyIdx ι κ δ → Module.Dual ℝ (Matrix ι κ ℝ)
  | Sum.inl (i, j) => matEntryDual i j
  | Sum.inr (Sum.inl i) => matRowSumDual i
  | Sum.inr (Sum.inr (Sum.inl i)) => -matRowSumDual i
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => matColSumDual j
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) => -matColSumDual j
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, k))))) => matMulEntryDual V i k

theorem smotPolyFun_def : smotPolyFun (ι := ι) V = fun
    | Sum.inl (i, j) => matEntryDual i j
    | Sum.inr (Sum.inl i) => matRowSumDual i
    | Sum.inr (Sum.inr (Sum.inl i)) => -matRowSumDual i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => matColSumDual j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) => -matColSumDual j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, k))))) => matMulEntryDual V i k := by
  ext idx P; rcases idx with ⟨_, _⟩ | _ | _ | _ | _ | ⟨_, _⟩ <;> rfl

@[simp, grind =] theorem smotPolyFun_inl (i : ι) (j : κ) (P : Matrix ι κ ℝ) :
    smotPolyFun V (Sum.inl (i, j)) P = P i j := by rfl
@[simp, grind =] theorem smotPolyFun_rowPos (i : ι) (P : Matrix ι κ ℝ) :
    smotPolyFun V (Sum.inr (Sum.inl i)) P = ∑ j, P i j := by rfl
@[simp, grind =] theorem smotPolyFun_rowNeg (i : ι) (P : Matrix ι κ ℝ) :
    smotPolyFun V (Sum.inr (Sum.inr (Sum.inl i))) P = -(∑ j, P i j) := by rfl
@[simp, grind =] theorem smotPolyFun_colPos (j : κ) (P : Matrix ι κ ℝ) :
    smotPolyFun V (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) P = ∑ i, P i j := by rfl
@[simp, grind =] theorem smotPolyFun_colNeg (j : κ) (P : Matrix ι κ ℝ) :
    smotPolyFun V (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) P = -(∑ i, P i j) := by rfl
@[simp, grind =] theorem smotPolyFun_mul (i : ι) (k : δ) (P : Matrix ι κ ℝ) :
    smotPolyFun V (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, k)))))) P = (P * V) i k := by
  rfl
end PolyFunDefs

section PolyRhsDefs
variable {ι κ δ : Type*} (r : ι → ℝ) (c : κ → ℝ) (W : Matrix ι δ ℝ)

/-- Right-hand side lower bounds for the `TauCeti.polyhedron` representation of `smotFeasible`. -/
def smotPolyRhs : SmotPolyIdx ι κ δ → ℝ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl i) => r i
  | Sum.inr (Sum.inr (Sum.inl i)) => -r i
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => c j
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) => -c j
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, k))))) => W i k

theorem smotPolyRhs_def : smotPolyRhs r c W = fun
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl i) => r i
    | Sum.inr (Sum.inr (Sum.inl i)) => -r i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => c j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) => -c j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, k))))) => W i k := by
  ext idx; rcases idx with ⟨_, _⟩ | _ | _ | _ | _ | ⟨_, _⟩ <;> rfl

@[simp, grind =] theorem smotPolyRhs_inl (p : ι × κ) : smotPolyRhs r c W (Sum.inl p) = 0 := by rfl
@[simp, grind =] theorem smotPolyRhs_rowPos (i : ι) :
    smotPolyRhs r c W (Sum.inr (Sum.inl i)) = r i := by rfl
@[simp, grind =] theorem smotPolyRhs_rowNeg (i : ι) :
    smotPolyRhs r c W (Sum.inr (Sum.inr (Sum.inl i))) = -r i := by rfl
@[simp, grind =] theorem smotPolyRhs_colPos (j : κ) :
    smotPolyRhs r c W (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) = c j := by rfl
@[simp, grind =] theorem smotPolyRhs_colNeg (j : κ) :
    smotPolyRhs r c W (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) = -c j := by rfl
@[simp, grind =] theorem smotPolyRhs_mul (i : ι) (k : δ) :
    smotPolyRhs r c W (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, k)))))) = W i k := by rfl
end PolyRhsDefs

section PolyTopologyAndSparsity
variable {ι κ δ : Type*} [Fintype ι] [Fintype κ]

/-- Exact polyhedral representation of `smotFeasible r c V W` as a `TauCeti.polyhedron`. -/
theorem polyhedron_smotPolyFun_eq (r : ι → ℝ) (c : κ → ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) :
    TauCeti.polyhedron (smotPolyFun V) (smotPolyRhs r c W) = smotFeasible r c V W := by
  ext P; rw [TauCeti.mem_polyhedron, mem_smotFeasible_iff, Matrix.hasMarginals_def]
  refine ⟨fun h ↦ ⟨fun i j ↦ by simpa using h (Sum.inl (i, j)),
    ⟨fun i ↦ le_antisymm (by simpa using h (Sum.inr (Sum.inr (Sum.inl i))))
      (by simpa using h (Sum.inr (Sum.inl i))),
     fun j ↦ le_antisymm (by simpa using h (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))))
      (by simpa using h (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))⟩,
    fun i k ↦ by simpa using h (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, k))))))⟩,
    fun ⟨hnn, ⟨hrow, hcol⟩, hPV⟩ idx ↦ ?_⟩
  rcases idx with ⟨i, j⟩ | i | i | j | j | ⟨i, k⟩ <;> simp [hnn, hrow, hcol, hPV]

/-- Convexity of the exact SMOT feasible polytope `smotFeasible r c V W`. -/
theorem convex_smotFeasible (r : ι → ℝ) (c : κ → ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) :
    Convex ℝ (smotFeasible r c V W) := by
  intro P hP Q hQ a b ha hb hab
  obtain ⟨hP0, hPm, hPV⟩ := mem_smotFeasible_iff.mp hP
  obtain ⟨hQ0, hQm, hQV⟩ := mem_smotFeasible_iff.mp hQ
  refine mem_smotFeasible_iff.mpr ⟨fun i j ↦ add_nonneg (mul_nonneg ha (hP0 i j))
    (mul_nonneg hb (hQ0 i j)),
    by simpa only [Convex.combo_self hab] using (hPm.smul a).add (hQm.smul b), fun i k ↦ ?_⟩
  have hw : W i k = a * W i k + b * W i k := by rw [← add_mul, hab, one_mul]
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (hPV i k) ha, mul_le_mul_of_nonneg_left (hQV i k) hb]

/-- Closedness of the exact SMOT feasible polytope `smotFeasible r c V W`. -/
theorem isClosed_smotFeasible (r : ι → ℝ) (c : κ → ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) :
    IsClosed (smotFeasible r c V W) := by
  have heq : smotFeasible r c V W =
      {P : Matrix ι κ ℝ | (∀ i j, 0 ≤ P i j) ∧ Matrix.HasMarginals P r c} ∩
        ⋂ (i : ι) (k : δ), {P : Matrix ι κ ℝ | W i k ≤ (P * V) i k} := by
    ext P; simp [mem_smotFeasible_iff, and_assoc]
  rw [heq]; refine (Matrix.isCompact_setOf_nonneg_hasMarginals r c).isClosed.inter
    (isClosed_iInter fun i ↦ isClosed_iInter fun k ↦ isClosed_le continuous_const ?_)
  change Continuous fun P : Matrix ι κ ℝ ↦ ∑ j, P i j * V j k; fun_prop

/-- Compactness of the exact SMOT feasible polytope `smotFeasible r c V W`. -/
theorem isCompact_smotFeasible (r : ι → ℝ) (c : κ → ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) :
    IsCompact (smotFeasible r c V W) :=
  (Matrix.isCompact_setOf_nonneg_hasMarginals r c).of_isClosed_subset
    (isClosed_smotFeasible r c V W) fun _ hP ↦
      ⟨(mem_smotFeasible_iff.mp hP).1, (mem_smotFeasible_iff.mp hP).2.1⟩

/-- Minkowski–Carathéodory finite extreme-point representation of `smotFeasible r c V W`. -/
theorem exists_finset_extremePoints_smotFeasible [Finite δ] (r : ι → ℝ) (c : κ → ℝ)
    (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) :
    ∃ V_P : Finset (Matrix ι κ ℝ),
      (V_P : Set (Matrix ι κ ℝ)) = (smotFeasible r c V W).extremePoints ℝ ∧
      convexHull ℝ (V_P : Set (Matrix ι κ ℝ)) = smotFeasible r c V W := by
  classical
  let e : Matrix ι κ ℝ ≃L[ℝ] (ι × κ → ℝ) :=
    { toFun := matToProd, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := prodToMat, left_inv := prodToMat_matToProd, right_inv := matToProd_prodToMat
      continuous_toFun := continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1)
      continuous_invFun := continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply (i, j) }
  let f' : SmotPolyIdx ι κ δ → Module.Dual ℝ (ι × κ → ℝ) :=
    fun idx ↦ (smotPolyFun V idx).comp e.symm.toLinearMap
  have heq : e '' smotFeasible r c V W = TauCeti.polyhedron f' (smotPolyRhs r c W) := by
    ext v; rw [TauCeti.mem_polyhedron]
    refine ⟨fun ⟨P, hP, hPv⟩ ↦ hPv ▸ fun idx ↦ ?_, fun hv ↦ ⟨e.symm v, ?_, e.apply_symm_apply v⟩⟩
    · rw [← polyhedron_smotPolyFun_eq] at hP; simpa [f'] using TauCeti.mem_polyhedron.mp hP idx
    · rw [← polyhedron_smotPolyFun_eq, TauCeti.mem_polyhedron]; exact hv
  have hbdd : Bornology.IsBounded (TauCeti.polyhedron f' (smotPolyRhs r c W)) := by
    rw [← heq]; exact ((isCompact_smotFeasible r c V W).image e.continuous).isBounded
  obtain ⟨V_v, hVv_ext, hVv_conv⟩ := LinearProgramming.exists_finset_extremePoints_polyhedron hbdd
  refine ⟨V_v.image prodToMat, ?_, le_antisymm ?_ ?_⟩
  · ext P
    have hext_iff : P ∈ (smotFeasible r c V W).extremePoints ℝ ↔
        e P ∈ (TauCeti.polyhedron f' (smotPolyRhs r c W)).extremePoints ℝ := by
      rw [← heq]
      refine ⟨fun ⟨hP, hseg⟩ ↦ mem_extremePoints_iff_left.mpr ⟨⟨P, hP, rfl⟩, ?_⟩,
        fun ⟨⟨Q, hQ, hQP⟩, hseg⟩ ↦ ?_⟩
      · rintro y₁ ⟨P₁, hP₁, rfl⟩ y₂ ⟨P₂, hP₂, rfl⟩ ⟨a, b, ha, hb, hab, hcomb⟩
        exact congrArg e (hseg hP₁ hP₂ ⟨a, b, ha, hb, hab, e.injective (by simpa [e] using hcomb)⟩)
      · obtain rfl := e.injective hQP
        refine mem_extremePoints_iff_left.mpr ⟨hQ, fun P₁ hP₁ P₂ hP₂ ⟨a, b, ha, hb, hab, hc⟩ ↦ ?_⟩
        exact e.injective (hseg ⟨P₁, hP₁, rfl⟩ ⟨P₂, hP₂, rfl⟩
          ⟨a, b, ha, hb, hab, by rw [← hc, map_add, map_smul, map_smul]⟩)
    rw [Finset.mem_coe, Finset.mem_image, hext_iff, ← hVv_ext, Finset.mem_coe]
    exact ⟨fun ⟨v, hv, hvp⟩ ↦ by
        subst hvp; rwa [show e (prodToMat v) = v from matToProd_prodToMat v],
      fun h ↦ ⟨e P, h, prodToMat_matToProd P⟩⟩
  · refine (convex_smotFeasible r c V W).convexHull_subset_iff.mpr fun P hP ↦ ?_
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hP
    have hv_conv : v ∈ convexHull ℝ (V_v : Set (ι × κ → ℝ)) := subset_convexHull _ _ hv
    rw [hVv_conv, ← heq] at hv_conv; obtain ⟨Q, hQ, hQv⟩ := hv_conv
    rwa [show prodToMat v = Q by rw [← hQv]; exact prodToMat_matToProd Q]
  · intro P hP
    have heP : e P ∈ convexHull ℝ (V_v : Set (ι × κ → ℝ)) := by
      rw [hVv_conv, ← heq]; exact ⟨P, hP, rfl⟩
    let prodToMatLin : (ι × κ → ℝ) →ₗ[ℝ] Matrix ι κ ℝ :=
      { toFun := prodToMat, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have h := convexHull_min (s := (V_v : Set (ι × κ → ℝ)))
      (t := prodToMatLin ⁻¹' convexHull ℝ ((V_v.image prodToMat : Finset _) : Set (Matrix ι κ ℝ)))
      (fun v hv ↦ subset_convexHull ℝ _
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem prodToMat hv)))
      ((convex_convexHull ℝ _).linear_preimage prodToMatLin) heP
    have h' : prodToMat (e P) ∈
        convexHull ℝ ((V_v.image prodToMat : Finset _) : Set (Matrix ι κ ℝ)) := h
    rwa [show prodToMat (e P) = P from prodToMat_matToProd P] at h'

private def smotSetRC (i₀ : ι) : Set (Module.Dual ℝ (Matrix ι κ ℝ)) :=
  (matRowSumDual (κ := κ) '' {i : ι | i ≠ i₀}) ∪ Set.range (matColSumDual (ι := ι))

private noncomputable def smotSpanRC (i₀ : ι) : Submodule ℝ (Module.Dual ℝ (Matrix ι κ ℝ)) :=
  Submodule.span ℝ (smotSetRC (κ := κ) i₀)

private lemma matRowSumDual_mem_smotSpanRC (i₀ i : ι) :
    matRowSumDual (κ := κ) i ∈ smotSpanRC i₀ := by
  classical
  by_cases hi : i = i₀
  · subst hi
    have hrel : matRowSumDual (κ := κ) i =
        (∑ j : κ, matColSumDual j) - ∑ i' ∈ Finset.univ.erase i, matRowSumDual i' := by
      ext A; simp only [LinearMap.sub_apply, LinearMap.coe_sum, Finset.sum_apply,
        matRowSumDual_apply, matColSumDual_apply]
      rw [Finset.sum_comm]
      linarith [Finset.add_sum_erase Finset.univ (fun i' ↦ ∑ j : κ, A i' j) (Finset.mem_univ i)]
    rw [hrel]; exact Submodule.sub_mem _
      (Submodule.sum_mem _ fun j _ ↦ Submodule.subset_span (Or.inr ⟨j, rfl⟩))
      (Submodule.sum_mem _ fun i' hi' ↦ Submodule.subset_span
        (Or.inl ⟨i', (Finset.mem_erase.mp hi').1, rfl⟩))
  · exact Submodule.subset_span (Or.inl ⟨i, hi, rfl⟩)

private lemma matColSumDual_mem_smotSpanRC (i₀ : ι) (j : κ) :
    matColSumDual (ι := ι) j ∈ smotSpanRC i₀ :=
  Submodule.subset_span (Or.inr ⟨j, rfl⟩)

private lemma smotSetRC_eq_coe [DecidableEq ι] [DecidableEq (Module.Dual ℝ (Matrix ι κ ℝ))]
    (i₀ : ι) : smotSetRC (κ := κ) i₀ = (((Finset.univ.erase i₀).image (matRowSumDual (κ := κ)) ∪
      Finset.univ.image (matColSumDual (ι := ι)) : Finset _) : Set _) := by ext f; simp [smotSetRC]

private lemma card_smotFinsetRC_le [DecidableEq ι] [DecidableEq (Module.Dual ℝ (Matrix ι κ ℝ))]
    [Nonempty ι] (i₀ : ι) :
    ((Finset.univ.erase i₀).image (matRowSumDual (κ := κ)) ∪
      Finset.univ.image (matColSumDual (ι := ι))).card ≤ Fintype.card ι + Fintype.card κ - 1 := by
  have h1 : ((Finset.univ.erase i₀).image (matRowSumDual (κ := κ))).card ≤ Fintype.card ι - 1 :=
    Finset.card_image_le.trans (by rw [Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_univ])
  have h2 : (Finset.univ.image (matColSumDual (ι := ι) (κ := κ))).card ≤ Fintype.card κ :=
    Finset.card_image_le.trans (by rw [Finset.card_univ])
  have hcard_pos : 1 ≤ Fintype.card ι := Fintype.card_pos
  exact (Finset.card_union_le _ _).trans ((add_le_add h1 h2).trans_eq (by omega))

/-- **Basic-Solution Sparsity when Super-Martingale Constraints are Slack**: any extreme point `P`
of `smotFeasible r c V W` with `W < P * V` entrywise has `P.nnz ≤ |ι| + |κ| - 1`. -/
theorem smot_extremePoint_nnz_le_of_gt [Finite δ] [Nonempty ι] {r : ι → ℝ} {c : κ → ℝ}
    {V : Matrix κ δ ℝ} {W : Matrix ι δ ℝ} {P : Matrix ι κ ℝ}
    (hP : P ∈ (smotFeasible r c V W).extremePoints ℝ) (hgt : ∀ i k, W i k < (P * V) i k) :
    P.nnz ≤ Fintype.card ι + Fintype.card κ - 1 := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  have hP_poly : P ∈ (TauCeti.polyhedron (smotPolyFun V) (smotPolyRhs r c W)).extremePoints ℝ := by
    rwa [polyhedron_smotPolyFun_eq]
  have hnnz : P.nnz ≤ Module.finrank ℝ (smotSpanRC (κ := κ) i₀) := by
    refine LinearProgramming.nnz_le_finrank_of_extremePoint_polyhedron
      (smotSpanRC (κ := κ) i₀) hP_poly fun idx hidx ↦ ?_
    rw [TauCeti.mem_activeSet] at hidx
    rcases idx with ⟨i, j⟩ | i | i | j | j | ⟨i, k⟩
    · left; intro w hw; simpa using hw i j (by simpa using hidx)
    · exact Or.inr (matRowSumDual_mem_smotSpanRC i₀ i)
    · exact Or.inr (neg_mem (matRowSumDual_mem_smotSpanRC i₀ i))
    · exact Or.inr (matColSumDual_mem_smotSpanRC i₀ j)
    · exact Or.inr (neg_mem (matColSumDual_mem_smotSpanRC i₀ j))
    · exact absurd (by simpa using hidx) (hgt i k).ne'
  rw [smotSpanRC, smotSetRC_eq_coe] at hnnz
  exact hnnz.trans ((finrank_span_finset_le_card _).trans (card_smotFinsetRC_le i₀))

/-- **Basic-Solution Sparsity of Exact SMOT** (Section 5 line 551): any extreme point `P` of
`smotFeasible r c V W` has `P.nnz ≤ |ι| + |κ| - 1 + |ι| * |δ|` (`2n - 1 + nd` when `κ = ι`). -/
theorem smot_extremePoint_nnz_le [Fintype δ] [Nonempty ι] {r : ι → ℝ} {c : κ → ℝ}
    {V : Matrix κ δ ℝ} {W : Matrix ι δ ℝ} {P : Matrix ι κ ℝ}
    (hP : P ∈ (smotFeasible r c V W).extremePoints ℝ) :
    P.nnz ≤ Fintype.card ι + Fintype.card κ - 1 + Fintype.card ι * Fintype.card δ := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  let S_rc : Finset (Module.Dual ℝ (Matrix ι κ ℝ)) :=
    (Finset.univ.erase i₀).image matRowSumDual ∪ Finset.univ.image matColSumDual
  let S_mul : Finset (Module.Dual ℝ (Matrix ι κ ℝ)) :=
    Finset.univ.image fun p : ι × δ ↦ matMulEntryDual V p.1 p.2
  let S_all : Finset (Module.Dual ℝ (Matrix ι κ ℝ)) := S_rc ∪ S_mul
  let S₀ : Submodule ℝ (Module.Dual ℝ (Matrix ι κ ℝ)) := Submodule.span ℝ (S_all : Set _)
  have hrc_sub : smotSpanRC (κ := κ) i₀ ≤ S₀ := by
    rw [smotSpanRC, smotSetRC_eq_coe]
    exact Submodule.span_mono (Finset.coe_subset.mpr Finset.subset_union_left)
  have hP_poly : P ∈ (TauCeti.polyhedron (smotPolyFun V) (smotPolyRhs r c W)).extremePoints ℝ := by
    rwa [polyhedron_smotPolyFun_eq]
  have hnnz : P.nnz ≤ Module.finrank ℝ S₀ := by
    refine LinearProgramming.nnz_le_finrank_of_extremePoint_polyhedron S₀ hP_poly fun idx hidx ↦ ?_
    rw [TauCeti.mem_activeSet] at hidx
    rcases idx with ⟨i, j⟩ | i | i | j | j | ⟨i, k⟩
    · left; intro w hw; simpa using hw i j (by simpa using hidx)
    · exact Or.inr (hrc_sub (matRowSumDual_mem_smotSpanRC i₀ i))
    · exact Or.inr (neg_mem (hrc_sub (matRowSumDual_mem_smotSpanRC i₀ i)))
    · exact Or.inr (hrc_sub (matColSumDual_mem_smotSpanRC i₀ j))
    · exact Or.inr (neg_mem (hrc_sub (matColSumDual_mem_smotSpanRC i₀ j)))
    · right
      rw [show smotPolyFun V (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, k)))))) =
        matMulEntryDual V i k from rfl]
      exact Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, k), Finset.mem_univ _, rfl⟩)))
  have hmul : S_mul.card ≤ Fintype.card ι * Fintype.card δ :=
    Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_prod])
  exact hnnz.trans ((finrank_span_finset_le_card S_all).trans
    ((Finset.card_union_le _ _).trans (add_le_add (card_smotFinsetRC_le i₀) hmul)))

/-- **Basic-Solution Sparsity of the Unique Optimal SMOT Plan** (Section 5 line 551). -/
theorem smot_unique_opt_nnz_le [Fintype δ] [Nonempty ι] {C : Matrix ι κ ℝ} {r : ι → ℝ}
    {c : κ → ℝ} {V : Matrix κ δ ℝ} {W : Matrix ι δ ℝ} {PStar : Matrix ι κ ℝ}
    (hPStar_mem : PStar ∈ smotFeasible r c V W)
    (hPStar_min : IsMinOn (matrixDot C) (smotFeasible r c V W) PStar)
    (hPStar_uniq : ∀ Q ∈ smotFeasible r c V W,
      IsMinOn (matrixDot C) (smotFeasible r c V W) Q → Q = PStar) :
    PStar.nnz ≤ Fintype.card ι + Fintype.card κ - 1 + Fintype.card ι * Fintype.card δ := by
  let ℓ : Module.Dual ℝ (Matrix ι κ ℝ) :=
    { toFun := matrixDot C, map_add' := matrixDot_add_right C
      map_smul' := fun a A ↦ matrixDot_smul_right a C A }
  exact smot_extremePoint_nnz_le (LinearProgramming.mem_extremePoints_of_unique_isMinOn
    (ℓ := ℓ) hPStar_mem hPStar_min hPStar_uniq)
end PolyTopologyAndSparsity
end ExactSmotPolyhedron

/-! ### 2. Slack Polytope Compactness, $\ell_1$-Radius, and Unique Entropic SMOT Minimizer -/
section SlackPolytopeAndEntropicOpt

/-- Index type for the half-space description of `smotConstraintMatrix V *ᵥ z = smotRhs r c W`. -/
abbrev SmotSlackPolyIdx (ι κ δ : Type*) := SmotVar ι κ δ ⊕ SmotCons ι κ δ ⊕ SmotCons ι κ δ

/-- Exact functional graph characterization of `smotSlackFeasible`: `(P, S)` is slack-feasible iff
`P ∈ smotFeasible r c V W` and `S = P * V - W`. -/
theorem mem_smotSlackFeasible_iff_fst_mem_and_snd_eq {ι κ δ : Type*} [Fintype ι] [Fintype κ]
    {r : ι → ℝ} {c : κ → ℝ} {V : Matrix κ δ ℝ} {W : Matrix ι δ ℝ} {p : SmotSlack ι κ δ} :
    p ∈ smotSlackFeasible r c V W ↔ p.1 ∈ smotFeasible r c V W ∧ p.2 = p.1 * V - W := by
  rw [mem_smotSlackFeasible_iff, mem_smotFeasible_iff]
  refine ⟨fun ⟨hP, hS, hm, heq⟩ ↦ ⟨⟨hP, hm, fun i k ↦ ?_⟩, ?_⟩,
    fun ⟨⟨hP, hm, hPV⟩, hS⟩ ↦ ⟨hP, fun i k ↦ ?_, hm, ?_⟩⟩
  · have h := congrFun (congrFun heq i) k; simp only [Matrix.sub_apply] at h; linarith [hS i k]
  · ext i k; have h := congrFun (congrFun heq i) k; simp only [Matrix.sub_apply] at h ⊢; linarith
  · rw [hS]; exact sub_nonneg.mpr (hPV i k)
  · rw [hS, sub_sub_cancel]

section SlackPolyRhs
variable {ι κ δ : Type*} (r : ι → ℝ) (c : κ → ℝ) (W : Matrix ι δ ℝ)

/-- Right-hand side lower bounds for the `TauCeti.polyhedron` of SMOT slack feasibility. -/
def smotSlackPolyRhs : SmotSlackPolyIdx ι κ δ → ℝ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl row) => smotRhs r c W row
  | Sum.inr (Sum.inr row) => -smotRhs r c W row

theorem smotSlackPolyRhs_def : smotSlackPolyRhs r c W = fun
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl row) => smotRhs r c W row
    | Sum.inr (Sum.inr row) => -smotRhs r c W row := by
  ext idx; rcases idx with _ | _ | _ <;> rfl

@[simp, grind =] theorem smotSlackPolyRhs_inl (v : SmotVar ι κ δ) :
    smotSlackPolyRhs r c W (Sum.inl v) = 0 := by rfl
@[simp, grind =] theorem smotSlackPolyRhs_eqPos (row : SmotCons ι κ δ) :
    smotSlackPolyRhs r c W (Sum.inr (Sum.inl row)) = smotRhs r c W row := by rfl
@[simp, grind =] theorem smotSlackPolyRhs_eqNeg (row : SmotCons ι κ δ) :
    smotSlackPolyRhs r c W (Sum.inr (Sum.inr row)) = -smotRhs r c W row := by rfl
end SlackPolyRhs

section SlackPolytope
variable {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]

/-- Continuous affine embedding of `smotFeasible r c V W` onto the standard-form slack polytope. -/
theorem image_packSmotVar_smotFeasible (r : ι → ℝ) (c : κ → ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) :
    (fun P : Matrix ι κ ℝ ↦ packSmotVar (P, P * V - W)) '' smotFeasible r c V W =
      LinearProgramming.entropicLpFeasible (smotConstraintMatrix V) (smotRhs r c W) := by
  ext z; rw [mem_entropicLpFeasible_smotConstraintMatrix_iff,
    mem_smotSlackFeasible_iff_fst_mem_and_snd_eq]
  refine ⟨fun ⟨P, hP, hPz⟩ ↦ ?_, fun ⟨hP, hS⟩ ↦ ⟨(unpackSmotVar z).1, hP, ?_⟩⟩
  · subst hPz; rw [unpackSmotVar_packSmotVar]; exact ⟨hP, rfl⟩
  · dsimp only; rw [← hS, packSmotVar_unpackSmotVar]

/-- Compactness of `entropicLpFeasible (smotConstraintMatrix V) (smotRhs r c W)`. -/
theorem isCompact_entropicLpFeasible_smotConstraintMatrix (r : ι → ℝ) (c : κ → ℝ)
    (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) :
    IsCompact (LinearProgramming.entropicLpFeasible (smotConstraintMatrix V) (smotRhs r c W)) := by
  rw [← image_packSmotVar_smotFeasible]
  refine (isCompact_smotFeasible r c V W).image (continuous_pi fun v ↦ ?_)
  rcases v with ⟨i, j⟩ | ⟨i, k⟩
  · simp only [packSmotVar_inl]; fun_prop
  · simp only [packSmotVar_inr, Matrix.sub_apply, Matrix.mul_apply]; fun_prop

/-- Dual linear functionals cutting out `entropicLpFeasible (smotConstraintMatrix V) (smotRhs ...)`.
-/
noncomputable def smotSlackPolyFun (V : Matrix κ δ ℝ) :
    SmotSlackPolyIdx ι κ δ → Module.Dual ℝ (SmotVar ι κ δ → ℝ)
  | Sum.inl v => LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) v
  | Sum.inr (Sum.inl row) =>
      (LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) row).comp
        (Matrix.mulVecLin (smotConstraintMatrix V))
  | Sum.inr (Sum.inr row) =>
      -((LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) row).comp
        (Matrix.mulVecLin (smotConstraintMatrix V)))

theorem smotSlackPolyFun_def (V : Matrix κ δ ℝ) : smotSlackPolyFun (ι := ι) V = fun
    | Sum.inl v => LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) v
    | Sum.inr (Sum.inl row) =>
        (LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) row).comp
          (Matrix.mulVecLin (smotConstraintMatrix V))
    | Sum.inr (Sum.inr row) =>
        -((LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) row).comp
          (Matrix.mulVecLin (smotConstraintMatrix V))) := by
  ext idx z; rcases idx with _ | _ | _ <;> rfl

@[simp, grind =] theorem smotSlackPolyFun_inl (V : Matrix κ δ ℝ) (v : SmotVar ι κ δ)
    (z : SmotVar ι κ δ → ℝ) : smotSlackPolyFun V (Sum.inl v) z = z v := by rfl
@[simp, grind =] theorem smotSlackPolyFun_eqPos (V : Matrix κ δ ℝ) (row : SmotCons ι κ δ)
    (z : SmotVar ι κ δ → ℝ) :
    smotSlackPolyFun V (Sum.inr (Sum.inl row)) z = (smotConstraintMatrix V *ᵥ z) row := by rfl
@[simp, grind =] theorem smotSlackPolyFun_eqNeg (V : Matrix κ δ ℝ) (row : SmotCons ι κ δ)
    (z : SmotVar ι κ δ → ℝ) :
    smotSlackPolyFun V (Sum.inr (Sum.inr row)) z = -(smotConstraintMatrix V *ᵥ z) row := by rfl

/-- Polyhedral representation of `entropicLpFeasible (smotConstraintMatrix V) (smotRhs r c W)`. -/
theorem polyhedron_smotSlackPolyFun_eq (r : ι → ℝ) (c : κ → ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) :
    TauCeti.polyhedron (smotSlackPolyFun V) (smotSlackPolyRhs r c W) =
      LinearProgramming.entropicLpFeasible (smotConstraintMatrix V) (smotRhs r c W) := by
  ext z; rw [TauCeti.mem_polyhedron, LinearProgramming.mem_entropicLpFeasible_iff]
  refine ⟨fun h ↦ ⟨fun v ↦ by simpa using h (Sum.inl v), funext fun row ↦ le_antisymm ?_ ?_⟩,
    fun ⟨hnn, heq⟩ idx ↦ by rcases idx with v | row | row <;> simp [hnn, heq]⟩
  · have hn := h (Sum.inr (Sum.inr row))
    simp only [smotSlackPolyRhs_eqNeg, smotSlackPolyFun_eqNeg, neg_le_neg_iff] at hn; exact hn
  · exact h (Sum.inr (Sum.inl row))

/-- Finite extreme-point Minkowski–Carathéodory representation of the SMOT slack polytope. -/
theorem exists_finset_extremePoints_smotSlackFeasible (r : ι → ℝ) (c : κ → ℝ)
    (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) :
    ∃ V_Q : Finset (SmotVar ι κ δ → ℝ),
      (V_Q : Set (SmotVar ι κ δ → ℝ)) =
        (LinearProgramming.entropicLpFeasible (smotConstraintMatrix V)
          (smotRhs r c W)).extremePoints ℝ ∧
      convexHull ℝ (V_Q : Set (SmotVar ι κ δ → ℝ)) =
        LinearProgramming.entropicLpFeasible (smotConstraintMatrix V) (smotRhs r c W) := by
  have hbdd : Bornology.IsBounded
      (TauCeti.polyhedron (smotSlackPolyFun (ι := ι) V) (smotSlackPolyRhs r c W)) := by
    rw [polyhedron_smotSlackPolyFun_eq]
    exact (isCompact_entropicLpFeasible_smotConstraintMatrix r c V W).isBounded
  simpa only [polyhedron_smotSlackPolyFun_eq] using
    LinearProgramming.exists_finset_extremePoints_polyhedron hbdd
end SlackPolytope

/-- Explicit $\ell_1$-radius upper bound $1 + d \lVert V \rVert_\infty + n d \lVert W \rVert_\infty$
for the SMOT slack polytope under unit row-marginal mass $\sum_i r_i = 1$. -/
noncomputable def smotSlackL1Bound (ι δ : Type*) {κ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]
    (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) : ℝ :=
  1 + (Fintype.card δ : ℝ) * matrixLInfNorm V +
    (Fintype.card ι : ℝ) * (Fintype.card δ : ℝ) * matrixLInfNorm W

theorem smotSlackL1Bound_def (ι δ : Type*) {κ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]
    (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) :
    smotSlackL1Bound ι δ V W = 1 + (Fintype.card δ : ℝ) * matrixLInfNorm V +
      (Fintype.card ι : ℝ) * (Fintype.card δ : ℝ) * matrixLInfNorm W := by rfl

section SlackPolytopeRest
variable {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]

/-- Lower bound `1 ≤ smotSlackL1Bound ι δ V W`. -/
theorem one_le_smotSlackL1Bound (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) :
    1 ≤ smotSlackL1Bound ι δ V W := by
  rw [smotSlackL1Bound_def]
  have hVnn := matrixLInfNorm_nonneg V; have hWnn := matrixLInfNorm_nonneg W
  linarith [show (0 : ℝ) ≤ (Fintype.card δ : ℝ) * matrixLInfNorm V +
    (Fintype.card ι : ℝ) * (Fintype.card δ : ℝ) * matrixLInfNorm W by positivity]

private lemma sum_smotVar_unpack (z : SmotVar ι κ δ → ℝ) :
    ∑ v : SmotVar ι κ δ, z v =
      (∑ i, ∑ j, (unpackSmotVar z).1 i j) + (∑ i, ∑ k, (unpackSmotVar z).2 i k) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]; simp

/-- **Explicit $\ell_1$-Radius Bound on the SMOT Slack Polytope**: whenever $\sum_i r_i = 1$,
every feasible slack vector `z` satisfies `∑ v, z v ≤ smotSlackL1Bound ι δ V W`. -/
theorem smotSlackFeasible_l1_bound {r : ι → ℝ} {c : κ → ℝ} {V : Matrix κ δ ℝ}
    {W : Matrix ι δ ℝ} (hr_sum : ∑ i, r i = 1) {z : SmotVar ι κ δ → ℝ}
    (hz : z ∈ LinearProgramming.entropicLpFeasible (smotConstraintMatrix V) (smotRhs r c W)) :
    ∑ v : SmotVar ι κ δ, z v ≤ smotSlackL1Bound ι δ V W := by
  obtain ⟨hP_feas, hS_eq⟩ := mem_smotSlackFeasible_iff_fst_mem_and_snd_eq.mp
    (mem_entropicLpFeasible_smotConstraintMatrix_iff.mp hz)
  obtain ⟨hP_nn, hmarg, _⟩ := mem_smotFeasible_iff.mp hP_feas
  have hrow := ((Matrix.hasMarginals_def _ _ _).mp hmarg).1
  have hP_sum : ∑ i, ∑ j, (unpackSmotVar z).1 i j = 1 := by simp_rw [hrow, hr_sum]
  have hS_entry (i : ι) (k : δ) :
      (unpackSmotVar z).2 i k ≤ r i * matrixLInfNorm V + matrixLInfNorm W := by
    rw [hS_eq, Matrix.sub_apply, Matrix.mul_apply]
    have hPV : ∑ j, (unpackSmotVar z).1 i j * V j k ≤ r i * matrixLInfNorm V := by
      rw [← hrow i, Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (abs_apply_le_matrixLInfNorm V j k)) (hP_nn i j)
    linarith [(neg_le_abs (W i k)).trans (abs_apply_le_matrixLInfNorm W i k)]
  have hS_sum : ∑ i, ∑ k, (unpackSmotVar z).2 i k ≤
      (Fintype.card δ : ℝ) * matrixLInfNorm V +
        (Fintype.card ι : ℝ) * (Fintype.card δ : ℝ) * matrixLInfNorm W := by
    calc ∑ i : ι, ∑ k : δ, (unpackSmotVar z).2 i k
        ≤ ∑ i : ι, ∑ _k : δ, (r i * matrixLInfNorm V + matrixLInfNorm W) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ hS_entry i k
      _ = (Fintype.card δ : ℝ) * ((∑ i : ι, r i) * matrixLInfNorm V) +
            (Fintype.card ι : ℝ) * (Fintype.card δ : ℝ) * matrixLInfNorm W := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add,
            Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]; ring
      _ = (Fintype.card δ : ℝ) * matrixLInfNorm V +
            (Fintype.card ι : ℝ) * (Fintype.card δ : ℝ) * matrixLInfNorm W := by
          rw [hr_sum, one_mul]
  rw [sum_smotVar_unpack, hP_sum, smotSlackL1Bound_def]; linarith

/-- Existence and uniqueness of the entropic SMOT minimizer on `entropicLpFeasible`. -/
theorem existsUnique_smotEntropicObj (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (η : ℝ)
    (hne : (smotFeasible r c V W).Nonempty) (hη : 0 < η) :
    ∃! z : SmotVar ι κ δ → ℝ,
      z ∈ LinearProgramming.entropicLpFeasible (smotConstraintMatrix V) (smotRhs r c W) ∧
      IsMinOn (smotEntropicObj C η)
        (LinearProgramming.entropicLpFeasible (smotConstraintMatrix V) (smotRhs r c W)) z := by
  obtain ⟨P₀, hP₀⟩ := hne
  have hQ_ne : (LinearProgramming.entropicLpFeasible (smotConstraintMatrix V)
      (smotRhs r c W)).Nonempty :=
    ⟨packSmotVar (P₀, P₀ * V - W), by rw [← image_packSmotVar_smotFeasible]; exact ⟨P₀, hP₀, rfl⟩⟩
  rw [← funext fun z ↦ (smotEntropicObj_eq_lpEntropicObj (δ := δ) C η z).symm]
  exact LinearProgramming.existsUnique_isMinOn_lpEntropicObj (smotCost C) hη hQ_ne
    (isCompact_entropicLpFeasible_smotConstraintMatrix r c V W)
    (LinearProgramming.convex_entropicLpFeasible (smotConstraintMatrix V) (smotRhs r c W))
    (fun _ hz ↦ (LinearProgramming.mem_entropicLpFeasible_iff.mp hz).1)

/-- Unique optimal slack vector solving entropic SMOT (returning `0` off-domain). -/
noncomputable def smotEntropicOpt (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (η : ℝ) : SmotVar ι κ δ → ℝ := by
  classical exact if h : (smotFeasible r c V W).Nonempty ∧ 0 < η then
    Classical.choose (existsUnique_smotEntropicObj C r c V W η h.1 h.2) else 0

theorem smotEntropicOpt_def (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (η : ℝ) :
    smotEntropicOpt C r c V W η = (by
      classical exact if h : (smotFeasible r c V W).Nonempty ∧ 0 < η then
        Classical.choose (existsUnique_smotEntropicObj C r c V W η h.1 h.2) else 0) := by rfl

/-- Feasibility and global optimality specification for `smotEntropicOpt`. -/
theorem smotEntropicOpt_spec {C : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    {V : Matrix κ δ ℝ} {W : Matrix ι δ ℝ} {η : ℝ}
    (hne : (smotFeasible r c V W).Nonempty) (hη : 0 < η) :
    smotEntropicOpt C r c V W η ∈
        LinearProgramming.entropicLpFeasible (smotConstraintMatrix V) (smotRhs r c W) ∧
      IsMinOn (smotEntropicObj C η)
        (LinearProgramming.entropicLpFeasible (smotConstraintMatrix V) (smotRhs r c W))
        (smotEntropicOpt C r c V W η) := by
  classical rw [smotEntropicOpt_def]; split_ifs with h
  exacts [(Classical.choose_spec (existsUnique_smotEntropicObj C r c V W η hne hη)).1,
    absurd ⟨hne, hη⟩ h]

/-- Uniqueness characterization of `smotEntropicOpt`. -/
theorem smotEntropicOpt_unique {C : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    {V : Matrix κ δ ℝ} {W : Matrix ι δ ℝ} {η : ℝ}
    (hne : (smotFeasible r c V W).Nonempty) (hη : 0 < η) {z : SmotVar ι κ δ → ℝ}
    (hz_mem : z ∈ LinearProgramming.entropicLpFeasible (smotConstraintMatrix V) (smotRhs r c W))
    (hz_min : IsMinOn (smotEntropicObj C η)
      (LinearProgramming.entropicLpFeasible (smotConstraintMatrix V) (smotRhs r c W)) z) :
    z = smotEntropicOpt C r c V W η := by
  classical rw [smotEntropicOpt_def]; split_ifs with h
  exacts [(Classical.choose_spec (existsUnique_smotEntropicObj C r c V W η hne hη)).2 z
    ⟨hz_mem, hz_min⟩, absurd ⟨hne, hη⟩ h]

/-- Entropically optimal SMOT transport plan $P^\star_\eta$ (Section 5 line 551). -/
noncomputable def smotEntropicOptPlan (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (η : ℝ) : Matrix ι κ ℝ :=
  (unpackSmotVar (smotEntropicOpt C r c V W η)).1

theorem smotEntropicOptPlan_def (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (η : ℝ) :
    smotEntropicOptPlan C r c V W η = (unpackSmotVar (smotEntropicOpt C r c V W η)).1 := by rfl

private lemma unpackSmotVar_fst_mem_smotFeasible {r : ι → ℝ} {c : κ → ℝ}
    {V : Matrix κ δ ℝ} {W : Matrix ι δ ℝ} {z : SmotVar ι κ δ → ℝ}
    (hz : z ∈ LinearProgramming.entropicLpFeasible (smotConstraintMatrix V) (smotRhs r c W)) :
    (unpackSmotVar z).1 ∈ smotFeasible r c V W :=
  (mem_smotSlackFeasible_iff_fst_mem_and_snd_eq.mp
    (mem_entropicLpFeasible_smotConstraintMatrix_iff.mp hz)).1

/-- Whenever `smotFeasible r c V W` is nonempty and `0 < η`, `smotEntropicOptPlan` belongs to
`smotFeasible r c V W`. -/
theorem smotEntropicOptPlan_mem_smotFeasible {C : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    {V : Matrix κ δ ℝ} {W : Matrix ι δ ℝ} {η : ℝ}
    (hne : (smotFeasible r c V W).Nonempty) (hη : 0 < η) :
    smotEntropicOptPlan C r c V W η ∈ smotFeasible r c V W :=
  unpackSmotVar_fst_mem_smotFeasible (smotEntropicOpt_spec hne hη).1

/-- **Dual–Primal Gibbs Identification**: any maximizer `(x, y, A)` of `smotDual` (`0 < η`)
recovers `smotEntropicOpt` via `(smotGibbsPlan C V η x y A, smotGibbsS η A)`. -/
theorem packSmotVar_gibbs_eq_smotEntropicOpt_of_isMaxOn {C : Matrix ι κ ℝ} {r : ι → ℝ}
    {c : κ → ℝ} {V : Matrix κ δ ℝ} {W : Matrix ι δ ℝ} {η : ℝ} (hη : 0 < η)
    {x : ι → ℝ} {y : κ → ℝ} {A : Matrix ι δ ℝ}
    (hmax : IsMaxOn (fun d : SmotDualTuple ι κ δ ↦ smotDual C V W r c η d.1 d.2.1 d.2.2)
      Set.univ (x, y, A)) :
    packSmotVar (smotGibbsPlan C V η x y A, smotGibbsS η A) =
      smotEntropicOpt C r c V W η := by
  have hgrad := (isMaxOn_smotDual_iff_grad_eq_zero C V W r c hη x y A).mp hmax
  have hx : smotDualGradX C V r η x y A = 0 := by
    simpa only [smotDualGrad_fst, Prod.fst_zero] using congrArg Prod.fst hgrad
  have hy : smotDualGradY C V c η x y A = 0 := by
    simpa only [smotDualGrad_snd_fst, Prod.snd_zero, Prod.fst_zero] using
      congrArg (fun d ↦ d.2.1) hgrad
  have hA : smotDualGradA C V W η x y A = 0 := by
    simpa only [smotDualGrad_snd_snd, Prod.snd_zero] using congrArg (fun d ↦ d.2.2) hgrad
  have hfeas : (smotGibbsPlan C V η x y A, smotGibbsS η A) ∈ smotSlackFeasible r c V W := by
    refine mem_smotSlackFeasible_iff.mpr ⟨fun i j ↦ (smotGibbsPlan_pos C V η x y A i j).le,
      fun i k ↦ (smotGibbsS_pos η A i k).le,
      (Matrix.hasMarginals_def _ _ _).mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩, ?_⟩
    · have hi := congrFun hx i; rw [smotDualGradX_apply, Pi.zero_apply] at hi; linarith
    · have hj := congrFun hy j; rw [smotDualGradY_apply, Pi.zero_apply] at hj; linarith
    · ext i k; have hik := congrFun (congrFun hA i) k
      rw [smotDualGradA_apply, Matrix.zero_apply] at hik; linarith
  have hne : (smotFeasible r c V W).Nonempty :=
    ⟨_, (mem_smotSlackFeasible_iff_fst_mem_and_snd_eq.mp hfeas).1⟩
  have hz_mem : packSmotVar (smotGibbsPlan C V η x y A, smotGibbsS η A) ∈
      LinearProgramming.entropicLpFeasible (smotConstraintMatrix V) (smotRhs r c W) := by
    rwa [mem_entropicLpFeasible_smotConstraintMatrix_iff, unpackSmotVar_packSmotVar]
  have hgap := (smotDual_eq_smotEntropicObj_iff C V W r c hη hfeas x y A).mpr ⟨rfl, rfl⟩
  refine smotEntropicOpt_unique hne hη hz_mem fun z hz ↦ ?_
  change smotEntropicObj C η (packSmotVar (smotGibbsPlan C V η x y A, smotGibbsS η A)) ≤
    smotEntropicObj C η z
  rw [← hgap, ← packSmotVar_unpackSmotVar z]
  exact smotDual_le_smotEntropicObj C V W r c hη
    (mem_entropicLpFeasible_smotConstraintMatrix_iff.mp hz) x y A

/-- **Dual–Gibbs Plan Bridge**: if `(x, y, A)` globally maximizes `smotDual` (`0 < η`), then
`smotGibbsPlan C V η x y A = smotEntropicOptPlan C r c V W η`. -/
theorem smotGibbsPlan_eq_smotEntropicOptPlan_of_isMaxOn {C : Matrix ι κ ℝ} {r : ι → ℝ}
    {c : κ → ℝ} {V : Matrix κ δ ℝ} {W : Matrix ι δ ℝ} {η : ℝ} (hη : 0 < η)
    {x : ι → ℝ} {y : κ → ℝ} {A : Matrix ι δ ℝ}
    (hmax : IsMaxOn (fun d : SmotDualTuple ι κ δ ↦ smotDual C V W r c η d.1 d.2.1 d.2.2)
      Set.univ (x, y, A)) :
    smotGibbsPlan C V η x y A = smotEntropicOptPlan C r c V W η := by
  rw [smotEntropicOptPlan_def, ← packSmotVar_gibbs_eq_smotEntropicOpt_of_isMaxOn hη hmax,
    unpackSmotVar_packSmotVar]
end SlackPolytopeRest
end SlackPolytopeAndEntropicOpt

/-! ### 3. Weed Exponential Convergence and Approximate Sparsity of $P^\star_\eta$ -/
section ExponentialConvergence

private lemma nonempty_of_sum_eq_one_smot {α : Type*} [Fintype α] {f : α → ℝ}
    (hf : ∑ a, f a = 1) : Nonempty α := by
  by_contra hne; have hEmpty : IsEmpty α := not_nonempty_iff.mp hne; simp at hf

private lemma sum_smotCost_mul {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]
    (C : Matrix ι κ ℝ) (z : SmotVar ι κ δ → ℝ) :
    ∑ v : SmotVar ι κ δ, smotCost C v * z v = matrixDot C (unpackSmotVar z).1 := by
  have h1 := smotEntropicObj_eq_lpEntropicObj (δ := δ) C 1 z
  rw [smotEntropicObj_def, LinearProgramming.lpEntropicObj_def] at h1; linarith

private lemma matrixL1Norm_plan_sub_le_sum_smotVar {ι κ δ : Type*} [Fintype ι] [Fintype κ]
    [Fintype δ] (z₁ z₂ : SmotVar ι κ δ → ℝ) :
    matrixL1Norm ((unpackSmotVar z₁).1 - (unpackSmotVar z₂).1) ≤
      ∑ v : SmotVar ι κ δ, |z₁ v - z₂ v| := by
  rw [matrixL1Norm_def, show (∑ i : ι, ∑ j : κ,
      |((unpackSmotVar z₁).1 - (unpackSmotVar z₂).1) i j|) =
      ∑ i : ι, ∑ j : κ, |z₁ (Sum.inl (i, j)) - z₂ (Sum.inl (i, j))| from Finset.sum_congr rfl
      fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.sub_apply],
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

private lemma exp_one_le_three_smot : Real.exp 1 ≤ 3 := by
  have h0 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
  have h1 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
    rw [Real.exp_neg] at h0
    rw [show (6 / 5 : ℝ) = (5 / 6 : ℝ)⁻¹ by norm_num, le_inv_comm₀ (Real.exp_pos _) (by positivity)]
    exact h0
  rw [show (1 : ℝ) = ((6 : ℕ) : ℝ) * (1 / 6 : ℝ) by norm_num, Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le h1 6).trans (by norm_num)

/-- **Weed Exponential Convergence of Entropic SMOT** (general rectangular dimensions `ι × κ`,
Section 5 line 551): under $\sum_i r_i = 1$ and uniqueness of the exact SMOT LP solution $P^\star$,
$P^\star_\eta$ converges exponentially to $P^\star$ at rate $6 R_1 \exp(-\eta \Delta)$. -/
theorem smot_exp_convergence_rect {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]
    (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (hr_sum : ∑ i, r i = 1)
    (huniq : ∃! PStar, PStar ∈ smotFeasible r c V W ∧
      IsMinOn (matrixDot C) (smotFeasible r c V W) PStar) :
    let PStar := Classical.choose huniq
    let R₁ := smotSlackL1Bound ι δ V W
    ∃ Δ > 0, ∀ η : ℝ, 1 / Δ ≤ η →
      matrixL1Norm (smotEntropicOptPlan C r c V W η - PStar) ≤
        6 * R₁ * Real.exp (-η * Δ) := by
  intro PStar R₁
  have hspec := Classical.choose_spec huniq
  have hPStar_mem : PStar ∈ smotFeasible r c V W := hspec.1.1
  have hFeas_ne : (smotFeasible r c V W).Nonempty := ⟨PStar, hPStar_mem⟩
  have hR₁_one : 1 ≤ R₁ := one_le_smotSlackL1Bound V W
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one hR₁_one
  let Q_feas := LinearProgramming.entropicLpFeasible (smotConstraintMatrix V) (smotRhs r c W)
  let zStar := packSmotVar (PStar, PStar * V - W)
  have hzStar_mem : zStar ∈ Q_feas := by
    dsimp only [Q_feas, zStar]
    rw [← image_packSmotVar_smotFeasible]; exact ⟨PStar, hPStar_mem, rfl⟩
  have hQ_ne : Q_feas.Nonempty := ⟨zStar, hzStar_mem⟩
  obtain ⟨V_Q, hV_Q_ext, hV_Q_conv⟩ := exists_finset_extremePoints_smotSlackFeasible r c V W
  have hV_Q_ne : V_Q.Nonempty := by
    by_contra hne; rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.coe_empty,
      convexHull_empty] at hV_Q_conv
    dsimp only [Q_feas] at hzStar_mem; rw [← hV_Q_conv] at hzStar_mem; exact hzStar_mem
  have hV_Q_sub (v : SmotVar ι κ δ → ℝ) (hv : v ∈ V_Q) : v ∈ Q_feas :=
    extremePoints_subset (by rw [← hV_Q_ext]; exact hv)
  have hzStar_min : IsMinOn (fun z ↦ ∑ a, smotCost C a * z a)
      (convexHull ℝ (V_Q : Set (SmotVar ι κ δ → ℝ))) zStar := by
    rw [hV_Q_conv]; intro z hz; change ∑ a, smotCost C a * zStar a ≤ ∑ a, smotCost C a * z a
    rw [sum_smotCost_mul, sum_smotCost_mul]
    rw [show (unpackSmotVar zStar).1 = PStar by simp [zStar]]
    dsimp only [PStar]
    exact hspec.1.2 (unpackSmotVar_fst_mem_smotFeasible hz)
  have hzStar_uniq (y : SmotVar ι κ δ → ℝ) (hy : y ∈ convexHull ℝ (V_Q : Set _))
      (hy_min : IsMinOn (fun z ↦ ∑ a, smotCost C a * z a) (convexHull ℝ (V_Q : Set _)) y) :
      y = zStar := by
    have hy_feas : y ∈ Q_feas := by rwa [hV_Q_conv] at hy
    obtain ⟨hyP, hyS⟩ := mem_smotSlackFeasible_iff_fst_mem_and_snd_eq.mp
      (mem_entropicLpFeasible_smotConstraintMatrix_iff.mp hy_feas)
    have hP_eq : (unpackSmotVar y).1 = PStar := hspec.2 _ ⟨hyP, fun Q hQ ↦ by
      have hQ_mem : packSmotVar (Q, Q * V - W) ∈ convexHull ℝ (V_Q : Set _) := by
        rw [hV_Q_conv, ← image_packSmotVar_smotFeasible]; exact ⟨Q, hQ, rfl⟩
      have hle := hy_min hQ_mem
      change ∑ a, smotCost C a * y a ≤ ∑ a, smotCost C a * packSmotVar (Q, Q * V - W) a at hle
      rwa [sum_smotCost_mul, sum_smotCost_mul, unpackSmotVar_packSmotVar] at hle⟩
    rw [← packSmotVar_unpackSmotVar y]; exact congrArg packSmotVar (Prod.ext hP_eq (hP_eq ▸ hyS))
  by_cases hno : (LinearProgramming.lpNonOptVertices V_Q hV_Q_ne (smotCost C)).Nonempty
  · have hQ_comp := isCompact_entropicLpFeasible_smotConstraintMatrix r c V W
    obtain ⟨xMax, _, hxMax⟩ :=
      hQ_comp.exists_isMaxOn hQ_ne LinearProgramming.continuous_lpNegEntropy.continuousOn
    obtain ⟨xMin, hxMin_mem, hxMin⟩ :=
      hQ_comp.exists_isMinOn hQ_ne LinearProgramming.continuous_lpNegEntropy.continuousOn
    let R_H : ℝ := LinearProgramming.lpNegEntropy xMax - LinearProgramming.lpNegEntropy xMin
    have hR_H_nn : 0 ≤ R_H := sub_nonneg.mpr (hxMax hxMin_mem)
    let Δ_Q : ℝ := LinearProgramming.lpVertexGap V_Q hV_Q_ne (smotCost C) hno
    have hΔ_Q_pos : 0 < Δ_Q := LinearProgramming.lpVertexGap_pos V_Q hV_Q_ne (smotCost C) hno
    let D : ℝ := 2 * R₁ * (1 + R_H); have hD_pos : 0 < D := by positivity
    let Δ : ℝ := Δ_Q / D; have hΔ_pos : 0 < Δ := div_pos hΔ_Q_pos hD_pos
    refine ⟨Δ, hΔ_pos, fun η hη_lb ↦ ?_⟩
    have hηΔ : 1 ≤ η * Δ := (div_le_iff₀ hΔ_pos).mp hη_lb
    have hη_pos : 0 < η := lt_of_lt_of_le (div_pos zero_lt_one hΔ_pos) hη_lb
    let z_η := smotEntropicOpt C r c V W η
    obtain ⟨hz_feas, hz_min⟩ := smotEntropicOpt_spec (C := C) hFeas_ne hη_pos
    have hdist_z := LinearProgramming.entropicLP_l1_dist_to_unique_opt_le_gap hV_Q_ne
      (fun v hv a ↦ (LinearProgramming.mem_entropicLpFeasible_iff.mp (hV_Q_sub v hv)).1 a)
      (smotCost C) hno hR₁_pos (fun v hv ↦ smotSlackFeasible_l1_bound hr_sum (hV_Q_sub v hv))
      (fun x hx y hy ↦ by rw [hV_Q_conv] at hx hy; exact sub_le_sub (hxMax hx) (hxMin hy))
      hη_pos (by rw [hV_Q_conv]; exact hz_feas)
      (by rw [hV_Q_conv]; intro y hy; simpa [← smotEntropicObj_eq_lpEntropicObj] using hz_min hy)
      (by rw [hV_Q_conv]; exact hzStar_mem) hzStar_min hzStar_uniq
    have hdist : matrixL1Norm (smotEntropicOptPlan C r c V W η - PStar) ≤
        2 * R₁ * Real.exp (1 + (-η * Δ_Q + R_H) / R₁) := by
      rw [smotEntropicOptPlan_def, show PStar = (unpackSmotVar zStar).1 by
        simp [zStar]]
      exact (matrixL1Norm_plan_sub_le_sum_smotVar z_η zStar).trans
        (hdist_z.trans_eq (by congr 2; dsimp [Δ_Q]; ring))
    have hexp_le : (-η * Δ_Q + R_H) / R₁ ≤ -η * Δ := by
      rw [div_le_iff₀ hR₁_pos]
      have hΔQ_eq : Δ_Q = 2 * R₁ * (1 + R_H) * Δ := by
        dsimp only [Δ, D]; rw [mul_comm]; exact (div_mul_cancel₀ Δ_Q hD_pos.ne').symm
      have h1R : 1 ≤ η * Δ * R₁ := one_le_mul_of_one_le_of_one_le hηΔ hR₁_one
      have hRH_le : R_H ≤ η * Δ * R₁ * R_H := le_mul_of_one_le_left hR_H_nn h1R
      rw [hΔQ_eq]; nlinarith
    calc matrixL1Norm (smotEntropicOptPlan C r c V W η - PStar)
        ≤ 2 * R₁ * Real.exp (1 + (-η * Δ_Q + R_H) / R₁) := hdist
      _ = 2 * Real.exp 1 * R₁ * Real.exp ((-η * Δ_Q + R_H) / R₁) := by rw [Real.exp_add]; ring
      _ ≤ 6 * R₁ * Real.exp (-η * Δ) := mul_le_mul (by nlinarith [exp_one_le_three_smot])
          (Real.exp_le_exp.mpr hexp_le) (by positivity) (by positivity)
  · refine ⟨1, zero_lt_one, fun η hη_lb ↦ ?_⟩
    have hη_pos : 0 < η := lt_of_lt_of_le zero_lt_one (by simpa using hη_lb)
    let z_η := smotEntropicOpt C r c V W η
    have hz_conv : z_η ∈ convexHull ℝ (V_Q : Set (SmotVar ι κ δ → ℝ)) := by
      rw [hV_Q_conv]; exact (smotEntropicOpt_spec (C := C) hFeas_ne hη_pos).1
    have hv_eq : (V_Q : Set (SmotVar ι κ δ → ℝ)) ⊆ {zStar} := fun v hv ↦ by
      have hv_opt : v ∈ LinearProgramming.lpOptVertices V_Q hV_Q_ne (smotCost C) := by
        by_contra hnv
        exact hno ⟨v, LinearProgramming.mem_lpNonOptVertices.mpr
          ⟨hv, fun heq ↦ hnv (LinearProgramming.mem_lpOptVertices.mpr ⟨hv, heq⟩)⟩⟩
      exact hzStar_uniq v (subset_convexHull _ _ hv) fun z hz ↦
        (LinearProgramming.lpOptVal_le_of_mem_convexHull hz).trans_eq'
          (LinearProgramming.mem_lpOptVertices.mp hv_opt).2.symm
    have hz_eq : z_η = zStar := convexHull_min hv_eq (convex_singleton zStar) hz_conv
    rw [smotEntropicOptPlan_def, show smotEntropicOpt C r c V W η = z_η from rfl, hz_eq,
      show (unpackSmotVar zStar).1 = PStar by simp [zStar], sub_self, matrixL1Norm_zero]
    positivity

/-- **Weed Exponential Convergence of Entropic SMOT** (`κ = ι`, Section 5 line 551). -/
theorem smot_exp_convergence {ι δ : Type*} [Fintype ι] [Fintype δ]
    (C : Matrix ι ι ℝ) (r c : ι → ℝ) (V W : Matrix ι δ ℝ)
    (hr_sum : ∑ i, r i = 1)
    (huniq : ∃! PStar, PStar ∈ smotFeasible r c V W ∧
      IsMinOn (matrixDot C) (smotFeasible r c V W) PStar) :
    let PStar := Classical.choose huniq
    let R₁ := smotSlackL1Bound ι δ V W
    ∃ Δ > 0, ∀ η : ℝ, 1 / Δ ≤ η →
      matrixL1Norm (smotEntropicOptPlan C r c V W η - PStar) ≤
        6 * R₁ * Real.exp (-η * Δ) :=
  smot_exp_convergence_rect C r c V W hr_sum huniq

/-- **Approximate Sparsity of $P^\star_\eta$ for Entropic SMOT** (Section 5 line 551): under
$\sum_i r_i = 1$ and uniqueness of the exact SMOT LP solution $P^\star$, $P^\star_\eta$ is
$((2n - 1 + nd) / n^2, 6 R_1 \exp(-\eta \Delta))$-sparse for all $\eta \ge 1 / \Delta$. -/
theorem smot_entropic_opt_approx_sparse {ι δ : Type*} [Fintype ι] [Fintype δ]
    (C : Matrix ι ι ℝ) (r c : ι → ℝ) (V W : Matrix ι δ ℝ)
    (hr_sum : ∑ i, r i = 1)
    (huniq : ∃! PStar, PStar ∈ smotFeasible r c V W ∧
      IsMinOn (matrixDot C) (smotFeasible r c V W) PStar) :
    let n : ℕ := Fintype.card ι; let d : ℕ := Fintype.card δ
    let R₁ := smotSlackL1Bound ι δ V W
    ∃ Δ > 0, ∀ η : ℝ, 1 / Δ ≤ η →
      IsApproxSparse (smotEntropicOptPlan C r c V W η)
        ((2 * (n : ℝ) - 1 + (n : ℝ) * (d : ℝ)) / ((n : ℝ) ^ 2))
        (6 * R₁ * Real.exp (-η * Δ)) := by
  intro n d R₁
  have hι : Nonempty ι := nonempty_of_sum_eq_one_smot hr_sum
  have hspec := Classical.choose_spec huniq; let PStar := Classical.choose huniq
  have hnnz : PStar.nnz ≤ 2 * n - 1 + n * d := by
    have h1 := smot_unique_opt_nnz_le hspec.1.1 hspec.1.2 (fun Q hQ hQmin ↦ hspec.2 Q ⟨hQ, hQmin⟩)
    dsimp only [PStar, n, d]; omega
  have h2n : 1 ≤ 2 * n := by have := Fintype.card_pos (α := ι); omega
  have hsp : matrixSparsity PStar ≤ (2 * (n : ℝ) - 1 + (n : ℝ) * (d : ℝ)) / ((n : ℝ) ^ 2) := by
    rw [matrixSparsity_def, ← sq]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hcast : (PStar.nnz : ℝ) ≤ ((2 * n - 1 + n * d : ℕ) : ℝ) := by exact_mod_cast hnnz
    have heq : ((2 * n - 1 + n * d : ℕ) : ℝ) = 2 * (n : ℝ) - 1 + (n : ℝ) * (d : ℝ) := by
      push_cast [h2n]; ring
    linarith
  obtain ⟨Δ, hΔ, hconv⟩ := smot_exp_convergence C r c V W hr_sum huniq
  exact ⟨Δ, hΔ, fun η hη ↦ isApproxSparse_iff.mpr ⟨PStar, hsp, hconv η hη⟩⟩
end ExponentialConvergence

/-! ### 4. Joint Non-Vacuity Witness on `Fin 2` -/
section Witness

/-- **Joint Non-Vacuity Witness on `Fin 2`**: verifies exact MOT infeasibility, strict SMOT slack
feasibility, dual–Gibbs identification with `smotEntropicOptPlan`, unique LP optimality on
`smotFeasible` with `PStar.nnz = 2 ≤ 5`, explicit slack radius `smotSlackL1Bound = 5 / 2`,
`smot_exp_convergence`, and `smot_entropic_opt_approx_sparse`. -/
theorem smotConvergence_fin_two_witness :
    let r : Fin 2 → ℝ := ![1 / 2, 1 / 2]; let c : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun j _ ↦ if j = 0 then 0 else 1
    let W : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then -1 / 8 else 1 / 4
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    let PStar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 0], ![0, 1 / 2]]
    motExactFeasible r c V W = ∅ ∧
      (smotSlackStrictFeasible r c V W).Nonempty ∧
      PStar ∈ smotFeasible r c V W ∧
      (∃! P, P ∈ smotFeasible r c V W ∧ IsMinOn (matrixDot C) (smotFeasible r c V W) P) ∧
      PStar.nnz = 2 ∧
      PStar.nnz ≤ 2 * Fintype.card (Fin 2) - 1 + Fintype.card (Fin 2) * Fintype.card (Fin 1) ∧
      smotSlackL1Bound (Fin 2) (Fin 1) V W = 5 / 2 ∧
      (∀ {η : ℝ}, 0 < η → ∃ xStar yStar AStar,
        IsMaxOn (fun d : SmotDualTuple (Fin 2) (Fin 2) (Fin 1) ↦
          smotDual C V W r c η d.1 d.2.1 d.2.2) Set.univ (xStar, yStar, AStar) ∧
        smotGibbsPlan C V η xStar yStar AStar = smotEntropicOptPlan C r c V W η) ∧
      (∃ Δ > 0, ∀ η : ℝ, 1 / Δ ≤ η →
        matrixL1Norm (smotEntropicOptPlan C r c V W η - PStar) ≤
          15 * Real.exp (-η * Δ) ∧
        IsApproxSparse (smotEntropicOptPlan C r c V W η) (5 / 4)
          (15 * Real.exp (-η * Δ))) := by
  intro r c V W C PStar
  have hr_sum : ∑ i, r i = 1 := by simp [r, Fin.sum_univ_two]; norm_num
  have hexact : motExactFeasible r c V W = ∅ :=
    motExactFeasible_eq_empty_of_barycenter_ne (v := fun j k ↦ V j k)
      (w := fun i k ↦ (r i)⁻¹ * W i k) (fun _ _ ↦ rfl)
      (fun i k ↦ by fin_cases i <;> fin_cases k <;> simp [r, W])
      ⟨0, by simp [r, c, V, W, Fin.sum_univ_two]; norm_num⟩
  let Q₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 8, 1 / 8], ![1 / 8, 3 / 8]]
  have hsf : (smotSlackStrictFeasible r c V W).Nonempty := by
    refine ⟨(Q₀, Q₀ * V - W), mem_smotSlackStrictFeasible_iff.mpr
      ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [Q₀],
       fun i k ↦ by
         dsimp only; rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
         fin_cases i <;> fin_cases k <;> norm_num [Q₀, V, W],
       (Matrix.hasMarginals_def _ _ _).mpr
         ⟨fun i ↦ by fin_cases i <;> simp [Q₀, r, Fin.sum_univ_two] <;> norm_num,
          fun j ↦ by fin_cases j <;> simp [Q₀, c, Fin.sum_univ_two] <;> norm_num⟩,
       by ext i k; simp⟩⟩
  have hPStar_mem : PStar ∈ smotFeasible r c V W := mem_smotFeasible_iff.mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [PStar],
     (Matrix.hasMarginals_def _ _ _).mpr
       ⟨fun i ↦ by fin_cases i <;> simp [PStar, r, Fin.sum_univ_two],
        fun j ↦ by fin_cases j <;> simp [PStar, c, Fin.sum_univ_two]⟩,
     fun i k ↦ by
       rw [Matrix.mul_apply, Fin.sum_univ_two]
       fin_cases i <;> fin_cases k <;> norm_num [PStar, V, W]⟩
  have hdot_PStar : matrixDot C PStar = 0 := by simp [matrixDot_def, Fin.sum_univ_two, C, PStar]
  have hPStar_min : IsMinOn (matrixDot C) (smotFeasible r c V W) PStar := fun P hP ↦ by
    have hnn := (mem_smotFeasible_iff.mp hP).1
    change matrixDot C PStar ≤ matrixDot C P
    simp only [hdot_PStar, matrixDot_def, Fin.sum_univ_two, C, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, zero_add, add_zero]
    exact add_nonneg (hnn 0 1) (hnn 1 0)
  have hPStar_uniq : ∀ Q ∈ smotFeasible r c V W,
      IsMinOn (matrixDot C) (smotFeasible r c V W) Q → Q = PStar := by
    intro Q hQ hQmin
    have hle : matrixDot C Q ≤ 0 := by simpa [hdot_PStar] using hQmin hPStar_mem
    obtain ⟨hQ0, hQmarg, _⟩ := mem_smotFeasible_iff.mp hQ
    have hdotQ : matrixDot C Q = Q 0 1 + Q 1 0 := by simp [matrixDot_def, Fin.sum_univ_two, C]
    have h01 : Q 0 1 = 0 := by linarith [hQ0 0 1, hQ0 1 0]
    have h10 : Q 1 0 = 0 := by linarith [hQ0 0 1, hQ0 1 0]
    have hr0 := ((Matrix.hasMarginals_def _ _ _).mp hQmarg).1 0
    have hr1 := ((Matrix.hasMarginals_def _ _ _).mp hQmarg).1 1
    simp only [Fin.sum_univ_two, r, Matrix.cons_val_zero, Matrix.cons_val_one] at hr0 hr1
    ext i j; fin_cases i <;> fin_cases j <;> simp [PStar, h01, h10] <;> linarith
  have huniq : ∃! P, P ∈ smotFeasible r c V W ∧ IsMinOn (matrixDot C) (smotFeasible r c V W) P :=
    ⟨PStar, ⟨hPStar_mem, hPStar_min⟩, fun Q ⟨hQ, hQmin⟩ ↦ hPStar_uniq Q hQ hQmin⟩
  have hPStar_nnz : PStar.nnz = 2 := by
    have hsupp : PStar.supportPattern = {(0, 0), (1, 1)} := by
      ext ⟨i, j⟩; rw [Matrix.mem_supportPattern_iff]; fin_cases i <;> fin_cases j <;> simp [PStar]
    rw [Matrix.nnz_def, hsupp, Set.ncard_pair (by decide)]
  have hVinf : matrixLInfNorm V = 1 := by
    refine le_antisymm ?_ (by simpa [V] using abs_apply_le_matrixLInfNorm V 1 0)
    rw [matrixLInfNorm_def]; split_ifs with h
    · refine Finset.sup'_le _ _ fun p _ ↦ ?_
      rcases p with ⟨j, k⟩; fin_cases j <;> fin_cases k <;> simp [V]
    · exact absurd Finset.univ_nonempty h
  have hWinf : matrixLInfNorm W = 1 / 4 := by
    refine le_antisymm ?_ (by simpa [W] using abs_apply_le_matrixLInfNorm W 1 0)
    rw [matrixLInfNorm_def]; split_ifs with h
    · refine Finset.sup'_le _ _ fun p _ ↦ ?_
      rcases p with ⟨i, k⟩; (fin_cases i <;> fin_cases k <;> simp [W]); norm_num
    · exact absurd Finset.univ_nonempty h
  have hR1 : smotSlackL1Bound (Fin 2) (Fin 1) V W = 5 / 2 := by
    rw [smotSlackL1Bound_def, hVinf, hWinf]; simp; norm_num
  have hdual : ∀ {η : ℝ}, 0 < η → ∃ xStar yStar AStar,
      IsMaxOn (fun d : SmotDualTuple (Fin 2) (Fin 2) (Fin 1) ↦
        smotDual C V W r c η d.1 d.2.1 d.2.2) Set.univ (xStar, yStar, AStar) ∧
      smotGibbsPlan C V η xStar yStar AStar = smotEntropicOptPlan C r c V W η := by
    intro η hη
    obtain ⟨xStar, yStar, AStar, hmax, _, _, _, _⟩ :=
      exists_isMaxOn_smotDual_and_gibbs_isMinOn C hsf hη
    exact ⟨xStar, yStar, AStar, hmax, smotGibbsPlan_eq_smotEntropicOptPlan_of_isMaxOn hη hmax⟩
  have hP_eq : Classical.choose huniq = PStar :=
    ((Classical.choose_spec huniq).2 PStar ⟨hPStar_mem, hPStar_min⟩).symm
  obtain ⟨Δ, hΔ, hconv⟩ := smot_exp_convergence C r c V W hr_sum huniq
  rw [hP_eq] at hconv
  refine ⟨hexact, hsf, hPStar_mem, huniq, hPStar_nnz,
    smot_unique_opt_nnz_le hPStar_mem hPStar_min hPStar_uniq, hR1, hdual, Δ, hΔ, fun η hη ↦ ?_⟩
  have hc' : matrixL1Norm (smotEntropicOptPlan C r c V W η - PStar) ≤ 15 * Real.exp (-η * Δ) :=
    (hconv η hη).trans_eq (by rw [hR1]; ring)
  exact ⟨hc', isApproxSparse_iff.mpr
    ⟨PStar, by rw [matrixSparsity_def, hPStar_nnz]; norm_num, hc'⟩⟩
end Witness

end Papers.arxiv_2508_17641
end
