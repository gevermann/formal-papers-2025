module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa Ennaceur, Amel Jadlaoui, "Hodge
   Laplacians on Weighted Simplicial Complexes: Forms, Closures, and Bounded Realizations",
   arXiv:2510.15546, https://arxiv.org/abs/2510.15546. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marwa Ennaceur and Amel Jadlaoui, "Hodge Laplacians on Weighted Simplicial Complexes: Forms,
Closures, and Bounded Realizations", arXiv:2510.15546, https://arxiv.org/abs/2510.15546.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2510_15546/README.md.
-/

public import Papers.arxiv_2510_15546.FormBounds
public import Papers.arxiv_2510_15546.GraphCheeger
public import Papers.arxiv_2510_15546.RegularTree

/-!
# Edge/Vertex Isospectrality, Regular Graph Intertwiner, and Tree Sharpness Counterexample

Formalizes Section 7 `lem:iso-01`, the unitary identification with `graphVertexLaplacian` on
regular unweighted graphs, `rem:tree-counterexample`, and `rem:form-bounds-sharpness` of Ennaceur
and Jadlaoui (`arXiv:2510.15546`) under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2510_15546`:

* `zeroCochainEquivLp`: canonical unitary `skewL2Subspace G 0 ≃ₗᵢ[ℂ] lp (fun _ : V ↦ ℂ) 2`.
* `coboundary0BoundedOp`: bounded extension `T = d^1 : WeightedL2Cochain S 0 →L[ℂ]
  WeightedL2Cochain S 1` on a `1`-complex with bounded normalized vertex degrees.
* `weightedHodgeBoundedOp_one_eq_comp_adjoint`, `weightedHodgeBoundedOp_zero_eq_adjoint_comp`:
  `Δ_1 = T T^*` and `Δ_0 = T^* T` (`lem:iso-01`).
* `spectrum_comp_adjoint_sdiff_zero`, `opNorm_comp_adjoint_eq_sq`, `opNorm_adjoint_comp_eq_sq`:
  operator-theoretic isospectrality `spec(T T^*) \ {0} = spec(T^* T) \ {0}` and norm equality
  `‖T T^*‖ = ‖T‖^2 = ‖T^* T‖`.
* `spectrum_weightedHodgeBoundedOp_one_sdiff_zero`, `opNorm_weightedHodgeBoundedOp_one_eq_zero`,
  `opNorm_normHodgeBoundedOp_one_eq_zero`, `spectrum_normHodgeBoundedOp_one_sdiff_zero`:
  edge/vertex isospectrality and norm transfer (`lem:iso-01`).
* `unitZeroCochainEquivLp_intertwines_normHodgeBoundedOp_zero`,
  `opNorm_normHodgeBoundedOp_one_unit_eq_vertexLaplacian`,
  `spectrum_normHodgeBoundedOp_one_unit_sdiff_zero`: unitary equivalence and spectral transfer
  between `normHodgeBoundedOp (WeightedFlagComplex.unit G 1 le_rfl)` and
  `graphVertexLaplacian G d hG`.
* `opNorm_normHodgeBoundedOp_one_regularTreeGraph`,
  `opNorm_normHodgeBoundedOp_one_regularTreeGraph_lt`: `rem:tree-counterexample` and
  `rem:form-bounds-sharpness` on `regularTreeGraph d` (`3 ≤ d`), giving
  `‖\widetilde{Δ}_1‖ = d + 2√(d - 1) < 2d`.

## Source correspondence

Corresponds to `0712_v26.tex`:
* `lem:iso-01` (lines 1400–1412): `coboundary0BoundedOp`,
  `weightedHodgeBoundedOp_one_eq_comp_adjoint`, `weightedHodgeBoundedOp_zero_eq_adjoint_comp`,
  `spectrum_weightedHodgeBoundedOp_one_sdiff_zero`, `opNorm_weightedHodgeBoundedOp_one_eq_zero`,
  `opNorm_normHodgeBoundedOp_one_eq_zero`, `spectrum_normHodgeBoundedOp_one_sdiff_zero`.
* `rem:tree-counterexample` (lines 1495–1501) and `rem:form-bounds-sharpness` (lines 765–769):
  `opNorm_normHodgeBoundedOp_one_regularTreeGraph`,
  `opNorm_normHodgeBoundedOp_one_regularTreeGraph_lt`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap

namespace Papers.arxiv_2510_15546

/-! ### 1. Canonical identification at degree `0` -/

section ZeroCochainLp

variable {V : Type*}

private def zeroOrderedCliqueEquiv (G : SimpleGraph V) : OrderedClique G 0 ≃ V where
  toFun x := x.1 0
  invFun v := ⟨fun _ ↦ v, fun i j hij ↦ (hij (by rw [Fin.eq_zero i, Fin.eq_zero j])).elim⟩
  left_inv x := OrderedClique.ext fun i ↦ by rw [Fin.eq_zero i]
  right_inv _ := rfl

private lemma isSkewCochain_zero_iff (G : SimpleGraph V) (f : OrderedClique G 0 → ℂ) :
    IsSkewCochain G 0 f := by
  intro x π
  have hπ : π = 1 := Equiv.ext fun i ↦ Fin.eq_zero (π i) |>.trans (Fin.eq_zero i).symm
  subst hπ
  simp



private lemma lpCongrZero_mem_symm {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (f : lp (fun _ : ι₁ ↦ ℂ) 2) :
    Memℓp (f ∘ e.symm) 2 :=
  (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr <|
    (e.symm.summable_iff (f := fun i ↦ ‖f i‖ ^ 2)).mpr <| by
      simpa using (f.2.summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal))

private def lpCongrZero {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) :
    lp (fun _ : ι₁ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ι₂ ↦ ℂ) 2 where
  toFun f := ⟨f ∘ e.symm, lpCongrZero_mem_symm e f⟩
  invFun g := ⟨g ∘ e, lpCongrZero_mem_symm e.symm g⟩
  left_inv f := by ext i; simp
  right_inv g := by ext j; simp
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  norm_map' f := by
    let out : lp (fun _ : ι₂ ↦ ℂ) 2 := ⟨f ∘ e.symm, lpCongrZero_mem_symm e f⟩
    change ‖out‖ = ‖f‖
    have h1 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) out
    have h2 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
    have hsq : ‖out‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [h1, h2]
      exact e.symm.tsum_eq (fun i ↦ ‖f i‖ ^ 2)
    nlinarith [norm_nonneg out, norm_nonneg f]

/-- Canonical unitary identification `skewL2Subspace G 0 ≃ₗᵢ[ℂ] lp (fun _ : V ↦ ℂ) 2`
sending `[v] ↦ v`. -/
def zeroCochainEquivLp (G : SimpleGraph V) :
    skewL2Subspace G 0 ≃ₗᵢ[ℂ] lp (fun _ : V ↦ ℂ) 2 :=
  ({ toFun := fun u ↦ u.1
     invFun := fun f ↦ ⟨f, isSkewCochain_zero_iff G f⟩
     left_inv := fun _ ↦ rfl
     right_inv := fun _ ↦ rfl
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl
     norm_map' := fun _ ↦ rfl } :
    skewL2Subspace G 0 ≃ₗᵢ[ℂ] lp (fun _ : OrderedClique G 0 ↦ ℂ) 2).trans
    (lpCongrZero (zeroOrderedCliqueEquiv G))

@[simp] theorem zeroCochainEquivLp_apply (G : SimpleGraph V) (u : skewL2Subspace G 0) (v : V) :
    zeroCochainEquivLp G u v =
      u.1 ⟨fun _ ↦ v, fun i j hij ↦ (hij (by rw [Fin.eq_zero i, Fin.eq_zero j])).elim⟩ := by
  rfl

@[simp] theorem zeroCochainEquivLp_symm_apply (G : SimpleGraph V)
    (f : lp (fun _ : V ↦ ℂ) 2) (x : OrderedClique G 0) :
    ((zeroCochainEquivLp G).symm f).1 x = f (x.1 0) := by
  rfl

/-- Unitary transport between `skewL2Subspace G₁ 0` and `skewL2Subspace G₂ 0`. -/
def skewL2SubspaceZeroTransport (G₁ G₂ : SimpleGraph V) :
    skewL2Subspace G₁ 0 ≃ₗᵢ[ℂ] skewL2Subspace G₂ 0 :=
  (zeroCochainEquivLp G₁).trans (zeroCochainEquivLp G₂).symm

@[simp] theorem skewL2SubspaceZeroTransport_apply (G₁ G₂ : SimpleGraph V)
    (u : skewL2Subspace G₁ 0) (x : OrderedClique G₂ 0) :
    (skewL2SubspaceZeroTransport G₁ G₂ u).1 x =
      u.1 ⟨fun _ ↦ x.1 0, fun i j hij ↦ (hij (by rw [Fin.eq_zero i, Fin.eq_zero j])).elim⟩ := by
  rfl

end ZeroCochainLp

/-! ### 2. Bounded `T = d¹`, adjoint `T* = δ¹`, and abstract `T T*` / `T* T` isospectrality -/

section AbstractOperatorIsospectrality

private lemma continuousLinearMap_norm_sq_eq_opNorm_adjoint_comp {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (T : H₁ →L[ℂ] H₂) :
    ‖T.adjoint.comp T‖ = ‖T‖ ^ 2 := by
  have hadj_norm : ‖T.adjoint‖ ≤ ‖T‖ := by
    refine T.adjoint.opNorm_le_bound (norm_nonneg T) fun y ↦ ?_
    by_cases hy : T.adjoint y = 0
    · rw [hy, norm_zero]; exact mul_nonneg (norm_nonneg T) (norm_nonneg y)
    · have hpos : 0 < ‖T.adjoint y‖ := norm_pos_iff.mpr hy
      have hsq : ‖T.adjoint y‖ ^ 2 ≤ (‖T‖ * ‖y‖) * ‖T.adjoint y‖ := by
        calc ‖T.adjoint y‖ ^ 2
            = (⟪T.adjoint y, T.adjoint y⟫_ℂ).re := by
                rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
                  ← Complex.ofReal_pow, Complex.ofReal_re]
          _ = (⟪y, T (T.adjoint y)⟫_ℂ).re := by
                rw [ContinuousLinearMap.adjoint_inner_left]
          _ ≤ ‖⟪y, T (T.adjoint y)⟫_ℂ‖ := Complex.re_le_norm _
          _ ≤ ‖y‖ * ‖T (T.adjoint y)‖ := norm_inner_le_norm _ _
          _ ≤ ‖y‖ * (‖T‖ * ‖T.adjoint y‖) :=
                mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
          _ = (‖T‖ * ‖y‖) * ‖T.adjoint y‖ := by ring
      exact le_of_mul_le_mul_right (by simpa [sq] using hsq) hpos
  have hle : ‖T.adjoint.comp T‖ ≤ ‖T‖ ^ 2 := by
    calc ‖T.adjoint.comp T‖ ≤ ‖T.adjoint‖ * ‖T‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖T‖ * ‖T‖ := mul_le_mul_of_nonneg_right hadj_norm (norm_nonneg T)
      _ = ‖T‖ ^ 2 := (sq ‖T‖).symm
  have hge : ‖T‖ ^ 2 ≤ ‖T.adjoint.comp T‖ := by
    have hbound : ∀ x : H₁, ‖T x‖ ≤ Real.sqrt ‖T.adjoint.comp T‖ * ‖x‖ := fun x ↦ by
      have hsq : ‖T x‖ ^ 2 ≤ (Real.sqrt ‖T.adjoint.comp T‖ * ‖x‖) ^ 2 := by
        calc ‖T x‖ ^ 2
            = (⟪T x, T x⟫_ℂ).re := by
                rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
                  ← Complex.ofReal_pow, Complex.ofReal_re]
          _ = (⟪x, (T.adjoint.comp T) x⟫_ℂ).re := by
                rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
          _ ≤ ‖⟪x, (T.adjoint.comp T) x⟫_ℂ‖ := Complex.re_le_norm _
          _ ≤ ‖x‖ * ‖(T.adjoint.comp T) x‖ := norm_inner_le_norm _ _
          _ ≤ ‖x‖ * (‖T.adjoint.comp T‖ * ‖x‖) :=
                mul_le_mul_of_nonneg_left ((T.adjoint.comp T).le_opNorm x) (norm_nonneg x)
          _ = (Real.sqrt ‖T.adjoint.comp T‖ * ‖x‖) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]; ring
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq
    have hn : ‖T‖ ≤ Real.sqrt ‖T.adjoint.comp T‖ := T.opNorm_le_bound (Real.sqrt_nonneg _) hbound
    calc ‖T‖ ^ 2 ≤ (Real.sqrt ‖T.adjoint.comp T‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg T) hn 2
      _ = ‖T.adjoint.comp T‖ := Real.sq_sqrt (norm_nonneg _)
  exact le_antisymm hle hge

private lemma continuousLinearMap_norm_adjoint_eq {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (T : H₁ →L[ℂ] H₂) :
    ‖T.adjoint‖ = ‖T‖ := by
  have h1 := continuousLinearMap_norm_sq_eq_opNorm_adjoint_comp T
  have h2 := continuousLinearMap_norm_sq_eq_opNorm_adjoint_comp T.adjoint
  rw [ContinuousLinearMap.adjoint_adjoint] at h2
  have hcomm : ‖T.comp T.adjoint‖ = ‖T.adjoint.comp T‖ := by
    have hle1 : ‖T.adjoint.comp T‖ ≤ ‖T.adjoint‖ * ‖T‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    have hle2 : ‖T.comp T.adjoint‖ ≤ ‖T‖ * ‖T.adjoint‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    have hsq1 : ‖T‖ ^ 2 ≤ ‖T.adjoint‖ * ‖T‖ := h1 ▸ hle1
    have hsq2 : ‖T.adjoint‖ ^ 2 ≤ ‖T‖ * ‖T.adjoint‖ := h2 ▸ hle2
    have hne : ‖T‖ = ‖T.adjoint‖ := by nlinarith [norm_nonneg T, norm_nonneg T.adjoint]
    rw [h1, h2, hne]
  have hsq_eq : ‖T.adjoint‖ ^ 2 = ‖T‖ ^ 2 := by rw [← h2, hcomm, h1]
  nlinarith [norm_nonneg T, norm_nonneg T.adjoint]

/-- Norm identity `‖T.adjoint.comp T‖ = ‖T‖ ^ 2`. -/
theorem opNorm_adjoint_comp_eq_sq {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (T : H₁ →L[ℂ] H₂) :
    ‖T.adjoint.comp T‖ = ‖T‖ ^ 2 :=
  continuousLinearMap_norm_sq_eq_opNorm_adjoint_comp T

/-- Norm identity `‖T.comp T.adjoint‖ = ‖T‖ ^ 2`. -/
theorem opNorm_comp_adjoint_eq_sq {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (T : H₁ →L[ℂ] H₂) :
    ‖T.comp T.adjoint‖ = ‖T‖ ^ 2 := by
  have h := continuousLinearMap_norm_sq_eq_opNorm_adjoint_comp T.adjoint
  rw [ContinuousLinearMap.adjoint_adjoint, continuousLinearMap_norm_adjoint_eq] at h
  exact h

private lemma isUnit_sub_comp_of_isUnit_sub_comp {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    (A : H₁ →L[ℂ] H₂) (B : H₂ →L[ℂ] H₁) {z : ℂ} (hz : z ≠ 0)
    (hu : IsUnit (z • (1 : H₁ →L[ℂ] H₁) - B.comp A)) :
    IsUnit (z • (1 : H₂ →L[ℂ] H₂) - A.comp B) := by
  rcases hu with ⟨u, hu_eq⟩
  let R₁ : H₁ →L[ℂ] H₁ := u⁻¹.val
  have hleft : R₁.comp (z • (1 : H₁ →L[ℂ] H₁) - B.comp A) = 1 := by
    rw [← hu_eq]; exact u.inv_mul
  have hright : (z • (1 : H₁ →L[ℂ] H₁) - B.comp A).comp R₁ = 1 := by
    rw [← hu_eq]; exact u.mul_inv
  let R₂ : H₂ →L[ℂ] H₂ := z⁻¹ • ((1 : H₂ →L[ℂ] H₂) + A.comp (R₁.comp B))
  have hcomp_l : R₂.comp (z • (1 : H₂ →L[ℂ] H₂) - A.comp B) = 1 := by
    ext y
    have hR₁_l : R₁ (z • (B y) - B (A (B y))) = B y := by
      have h := congrFun (congrArg DFunLike.coe hleft) (B y)
      simpa using h
    have h_eq : R₁ (B (A (B y))) = z • R₁ (B y) - B y := by
      rw [map_sub, map_smul] at hR₁_l
      exact sub_eq_iff_eq_add.mpr (sub_eq_iff_eq_add'.mp hR₁_l) |>.symm
    have hstep1 : (z • (1 : H₂ →L[ℂ] H₂) - A.comp B) y = z • y - A (B y) := rfl
    have hstep2 : R₂ (z • y - A (B y)) =
        z⁻¹ • ((z • y - A (B y)) + A (R₁ (B (z • y - A (B y))))) := rfl
    rw [ContinuousLinearMap.comp_apply, hstep1, hstep2]
    have hlin : B (z • y - A (B y)) = z • B y - B (A (B y)) := by
      rw [map_sub, map_smul]
    rw [hlin, map_sub, map_smul, h_eq, map_sub, map_smul, map_sub, map_smul]
    calc z⁻¹ • (z • y - A (B y) + (z • A (R₁ (B y)) - (z • A (R₁ (B y)) - A (B y))))
        = z⁻¹ • (z • y) := by congr 1; abel
      _ = y := by rw [smul_smul, inv_mul_cancel₀ hz, one_smul]
  have hcomp_r : (z • (1 : H₂ →L[ℂ] H₂) - A.comp B).comp R₂ = 1 := by
    ext y
    have hR₁_r : z • R₁ (B y) - B (A (R₁ (B y))) = B y := by
      have h := congrFun (congrArg DFunLike.coe hright) (B y)
      simpa using h
    have h_eq : B (A (R₁ (B y))) = z • R₁ (B y) - B y :=
      sub_eq_iff_eq_add.mpr (sub_eq_iff_eq_add'.mp hR₁_r) |>.symm
    have hstep1 : R₂ y = z⁻¹ • (y + A (R₁ (B y))) := rfl
    have hstep2 : (z • (1 : H₂ →L[ℂ] H₂) - A.comp B) (R₂ y) =
        z • R₂ y - A (B (R₂ y)) := rfl
    rw [ContinuousLinearMap.comp_apply, hstep2, hstep1]
    have h1 : z • (z⁻¹ • (y + A (R₁ (B y)))) = y + A (R₁ (B y)) := by
      rw [smul_smul, mul_inv_cancel₀ hz, one_smul]
    have h2 : A (B (z⁻¹ • (y + A (R₁ (B y))))) =
        z⁻¹ • (A (B y) + A (B (A (R₁ (B y))))) := by
      rw [map_smul, map_smul, map_add, map_add]
    rw [h1, h2, h_eq, map_sub, map_smul, smul_add, smul_sub, smul_smul,
      inv_mul_cancel₀ hz, one_smul]
    abel
  exact isUnit_iff_exists.mpr ⟨R₂, hcomp_r, hcomp_l⟩

/-- Nonzero spectral equivalence `z ∈ spectrum ℂ (A ∘ B) ↔ z ∈ spectrum ℂ (B ∘ A)`. -/
theorem mem_spectrum_comp_iff_of_ne_zero {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    (A : H₁ →L[ℂ] H₂) (B : H₂ →L[ℂ] H₁) {z : ℂ} (hz : z ≠ 0) :
    z ∈ spectrum ℂ (A.comp B) ↔ z ∈ spectrum ℂ (B.comp A) := by
  rw [spectrum.mem_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one]
  exact not_congr
    ⟨fun hu ↦ isUnit_sub_comp_of_isUnit_sub_comp B A hz hu,
     fun hu ↦ isUnit_sub_comp_of_isUnit_sub_comp A B hz hu⟩

/-- Nonzero isospectrality `spectrum ℂ (T.comp T.adjoint) \ {0} = spectrum ℂ (T.adjoint.comp T)
\ {0}`. -/
theorem spectrum_comp_adjoint_sdiff_zero {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (T : H₁ →L[ℂ] H₂) :
    spectrum ℂ (T.comp T.adjoint) \ {0} = spectrum ℂ (T.adjoint.comp T) \ {0} := by
  ext z
  simp only [Set.mem_sdiff, Set.mem_singleton_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(mem_spectrum_comp_iff_of_ne_zero T T.adjoint h2).mp h1, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨(mem_spectrum_comp_iff_of_ne_zero T T.adjoint h2).mpr h1, h2⟩⟩

end AbstractOperatorIsospectrality


/-! ### 3. Bounded `d¹`, factorization of `Δ₀` and `Δ₁`, and Lemma `lem:iso-01` -/

section EdgeVertexIso


variable {V : Type*}

private lemma coboundaryWeighted_congr_arg {S : WeightedFlagComplex V 1} {k : ℕ} (hk : k < 1)
    (hdeg : S.HasFiniteUpDegrees) {u v : WeightedL2Cochain S k (Nat.le_of_lt hk)}
    (hu : u ∈ compactSkewCore S k (Nat.le_of_lt hk))
    (hv : v ∈ compactSkewCore S k (Nat.le_of_lt hk)) (heq : u = v) :
    coboundaryWeighted S k hk hdeg u hu = coboundaryWeighted S k hk hdeg v hv := by
  subst heq; rfl

private lemma norm_coboundaryWeighted_zero_le (S : WeightedFlagComplex V 1)
    (hdeg : S.HasFiniteUpDegrees) (hbd : BddAbove (Set.range S.graph.normalizedDegree))
    (u : compactSkewCore S 0 (Nat.zero_le 1)) :
    ‖coboundaryWeighted S 0 zero_lt_one hdeg u.1 u.2‖ ≤ Real.sqrt (upDeg S 0) * ‖u.1‖ := by
  let w : compactUnweightedSkewCore S 0 (Nat.zero_le 1) :=
    ⟨(unweightedToWeightedEquiv S 0 (Nat.zero_le 1)).symm u.1, by
      rw [mem_compactUnweightedSkewCore_iff_weighted, LinearIsometryEquiv.apply_symm_apply]
      exact u.2⟩
  have hw_norm : ‖(w : skewL2Subspace S.graph.toSimpleGraph 0)‖ = ‖u.1‖ :=
    (unweightedToWeightedEquiv S 0 (Nat.zero_le 1)).symm.norm_map u.1
  have hup := normUpBlockForm_le S 0 (Nat.zero_le 1) hdeg
    ((hasBoundedRawUpDeg_zero_iff S).mpr hbd) w
  have hself := normUpBlockForm_lt_self S 0 zero_lt_one hdeg w
  have heq_w : unweightedToWeightedEquiv S 0 (Nat.zero_le 1) w.1 = u.1 :=
    (unweightedToWeightedEquiv S 0 (Nat.zero_le 1)).apply_symm_apply u.1
  have hw2 : unweightedToWeightedEquiv S 0 (Nat.zero_le 1) w.1 ∈
      compactSkewCore S 0 (Nat.zero_le 1) :=
    mem_compactUnweightedSkewCore_iff_weighted.mp w.2
  have hcob_norm : ‖coboundaryWeighted S 0 zero_lt_one hdeg u.1 u.2‖ ^ 2 ≤
      upDeg S 0 * ‖u.1‖ ^ 2 := by
    have hcongr := coboundaryWeighted_congr_arg zero_lt_one hdeg hw2 u.2 heq_w
    have h1 : ‖coboundaryWeighted S 0 zero_lt_one hdeg u.1 u.2‖ ^ 2 =
        (normUpBlockForm S 0 (Nat.zero_le 1) hdeg w w).re := by
      rw [hself, hcongr]
    rw [h1]
    exact hup.trans_eq (by rw [hw_norm])
  have hnn : 0 ≤ upDeg S 0 := upDeg_nonneg S ((hasBoundedRawUpDeg_zero_iff S).mpr hbd)
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt hnn]
  exact hcob_norm

/-- Bounded exterior derivative `T = d¹ : WeightedL2Cochain S 0 →L[ℂ] WeightedL2Cochain S 1`
on a `1`-complex with bounded normalized vertex degrees (`lem:iso-01`). -/
def coboundary0BoundedOp (S : WeightedFlagComplex V 1)
    (hdeg : S.HasFiniteUpDegrees) (hbd : BddAbove (Set.range S.graph.normalizedDegree)) :
    WeightedL2Cochain S 0 (Nat.zero_le 1) →L[ℂ] WeightedL2Cochain S 1 le_rfl :=
  ((coboundaryCoreLM S 0 zero_lt_one hdeg).mkContinuous (Real.sqrt (upDeg S 0))
    (fun u ↦ norm_coboundaryWeighted_zero_le S hdeg hbd u)).extend
    (Submodule.subtypeL (compactSkewCore S 0 (Nat.zero_le 1)))

@[simp] theorem coboundary0BoundedOp_apply_core (S : WeightedFlagComplex V 1)
    (hdeg : S.HasFiniteUpDegrees) (hbd : BddAbove (Set.range S.graph.normalizedDegree))
    (u : compactSkewCore S 0 (Nat.zero_le 1)) :
    coboundary0BoundedOp S hdeg hbd u.1 = coboundaryWeighted S 0 zero_lt_one hdeg u.1 u.2 :=
  ContinuousLinearMap.extend_eq _ (dense_compactSkewCore S 0 (Nat.zero_le 1)).denseRange_val
    isUniformEmbedding_subtype_val.isUniformInducing u

/-- The adjoint `T*` of `coboundary0BoundedOp` coincides with `δ¹` on `compactSkewCore S 1`
(`lem:iso-01`). -/
@[simp] theorem coboundary0BoundedOp_adjoint_apply_core (S : WeightedFlagComplex V 1)
    (hdeg : S.HasFiniteUpDegrees) (hbd : BddAbove (Set.range S.graph.normalizedDegree))
    (v : compactSkewCore S 1 le_rfl) :
    (coboundary0BoundedOp S hdeg hbd).adjoint v.1 =
      codifferentialWeighted S 0 (Nat.zero_le 1) v.1 v.2 := by
  refine (dense_compactSkewCore S 0 (Nat.zero_le 1)).eq_of_inner_right ℂ fun u hu ↦ ?_
  let u₀ : compactSkewCore S 0 (Nat.zero_le 1) := ⟨u, hu⟩
  change ⟪u₀.1, (coboundary0BoundedOp S hdeg hbd).adjoint v.1⟫_ℂ =
    ⟪u₀.1, codifferentialWeighted S 0 (Nat.zero_le 1) v.1 v.2⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right, coboundary0BoundedOp_apply_core S hdeg hbd u₀,
    inner_coboundaryWeighted_eq_codiffWeighted zero_lt_one hdeg u₀.2 v.2]

/-- Norm bound `‖coboundary0BoundedOp S hdeg hbd‖ ≤ √(D₀^↑)`. -/
theorem opNorm_coboundary0BoundedOp_le (S : WeightedFlagComplex V 1)
    (hdeg : S.HasFiniteUpDegrees) (hbd : BddAbove (Set.range S.graph.normalizedDegree)) :
    ‖coboundary0BoundedOp S hdeg hbd‖ ≤ Real.sqrt (upDeg S 0) := by
  refine (coboundary0BoundedOp S hdeg hbd).opNorm_le_bound (Real.sqrt_nonneg _) fun x ↦
    closure_minimal (fun u hu ↦ ?_)
      (isClosed_le (coboundary0BoundedOp S hdeg hbd).continuous.norm
        (continuous_const.mul continuous_norm))
      (dense_compactSkewCore S 0 (Nat.zero_le 1) x)
  change ‖coboundary0BoundedOp S hdeg hbd (⟨u, hu⟩ : compactSkewCore S 0 (Nat.zero_le 1)).1‖ ≤ _
  rw [coboundary0BoundedOp_apply_core]
  exact norm_coboundaryWeighted_zero_le S hdeg hbd ⟨u, hu⟩

private lemma continuousLinearMap_eq_of_dense_inner {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H} (hD : Dense (D : Set H))
    {A B : H →L[ℂ] H} (h : ∀ u v : D, ⟪(v : H), A (u : H)⟫_ℂ = ⟪(v : H), B (u : H)⟫_ℂ) :
    A = B :=
  DFunLike.coe_injective <|
    A.continuous.ext_on hD B.continuous fun x hx ↦
      hD.eq_of_inner_right ℂ fun v hv ↦ h ⟨x, hx⟩ ⟨v, hv⟩

private lemma inner_weightedHodgeBoundedOp (S : WeightedFlagComplex V 1) (k : ℕ) (hk : k ≤ 1)
    (hdeg : S.HasFiniteUpDegrees) (hdn : HasBoundedRawDownDeg S k) (hup : HasBoundedRawUpDeg S k)
    (u v : compactSkewCore S k hk) :
    ⟪v.1, weightedHodgeBoundedOp S k hk hdeg hdn hup u.1⟫_ℂ =
      hodgeBlockForm S k hk hdeg v u := by
  set U := unweightedToWeightedEquiv S k hk
  let u' : compactUnweightedSkewCore S k hk :=
    ⟨U.symm u.1, by
      rw [mem_compactUnweightedSkewCore_iff_weighted]
      change U (U.symm u.1) ∈ compactSkewCore S k hk
      rw [U.apply_symm_apply]
      exact u.2⟩
  let v' : compactUnweightedSkewCore S k hk :=
    ⟨U.symm v.1, by
      rw [mem_compactUnweightedSkewCore_iff_weighted]
      change U (U.symm v.1) ∈ compactSkewCore S k hk
      rw [U.apply_symm_apply]
      exact v.2⟩
  have hinner : ⟪v.1, weightedHodgeBoundedOp S k hk hdeg hdn hup u.1⟫_ℂ =
      ⟪v'.1, normHodgeBoundedOp S k hk hdeg hdn hup u'.1⟫_ℂ := by
    rw [weightedHodgeBoundedOp_apply]
    have hv_eq' : v.1 = U v'.1 := (U.apply_symm_apply v.1).symm
    conv_lhs => rw [hv_eq']
    exact U.inner_map_map v'.1 _
  have hu_eq : coreUnweightedToWeightedLM S k hk u' = u :=
    Subtype.ext ((coreUnweightedToWeightedLM_coe S k hk u').trans (U.apply_symm_apply u.1))
  have hv_eq : coreUnweightedToWeightedLM S k hk v' = v :=
    Subtype.ext ((coreUnweightedToWeightedLM_coe S k hk v').trans (U.apply_symm_apply v.1))
  rw [hinner, inner_normHodgeBoundedOp S k hk hdeg hdn hup u' v',
    normHodgeBlockForm_apply, hu_eq, hv_eq]

/-- **Lemma `lem:iso-01` (vertex factorization)**: on a `1`-complex,
`Δ₀ = T* T` where `T = coboundary0BoundedOp S hdeg hbd`. -/
theorem weightedHodgeBoundedOp_zero_eq_adjoint_comp (S : WeightedFlagComplex V 1)
    (hdeg : S.HasFiniteUpDegrees) (hbd : BddAbove (Set.range S.graph.normalizedDegree)) :
    weightedHodgeBoundedOp S 0 (Nat.zero_le 1) hdeg (hasBoundedRawDownDeg_zero S)
        ((hasBoundedRawUpDeg_zero_iff S).mpr hbd) =
      (coboundary0BoundedOp S hdeg hbd).adjoint.comp (coboundary0BoundedOp S hdeg hbd) := by
  refine continuousLinearMap_eq_of_dense_inner (dense_compactSkewCore S 0 (Nat.zero_le 1))
    fun u v ↦ ?_
  rw [inner_weightedHodgeBoundedOp, hodgeBlockForm_apply, downBlockForm_zero, LinearMap.zero_apply,
    LinearMap.zero_apply, add_zero, upBlockForm_apply]
  rw [show (if hlt : 0 < 1 then
        ⟪coboundaryWeighted S 0 hlt hdeg v.1 v.2, coboundaryWeighted S 0 hlt hdeg u.1 u.2⟫_ℂ
      else 0) =
      ⟪coboundaryWeighted S 0 zero_lt_one hdeg v.1 v.2,
        coboundaryWeighted S 0 zero_lt_one hdeg u.1 u.2⟫_ℂ by
    split_ifs with hlt
    · rfl
    · exact absurd zero_lt_one hlt]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    coboundary0BoundedOp_apply_core, coboundary0BoundedOp_apply_core]

/-- On a `1`-complex, `HasBoundedRawDownDeg S 1` holds iff `normalizedDegree` is bounded above. -/
theorem hasBoundedRawDownDeg_one_iff (S : WeightedFlagComplex V 1) :
    HasBoundedRawDownDeg S 1 ↔ BddAbove (Set.range S.graph.normalizedDegree) := by
  rw [hasBoundedRawDownDeg_succ_iff (S := S) le_rfl, hasBoundedRawUpDeg_zero_iff]

/-- **Lemma `lem:iso-01` (edge factorization)**: on a `1`-complex,
`Δ₁ = T T*` where `T = coboundary0BoundedOp S hdeg hbd`. -/
theorem weightedHodgeBoundedOp_one_eq_comp_adjoint (S : WeightedFlagComplex V 1)
    (hdeg : S.HasFiniteUpDegrees) (hbd : BddAbove (Set.range S.graph.normalizedDegree)) :
    weightedHodgeBoundedOp S 1 le_rfl hdeg ((hasBoundedRawDownDeg_one_iff S).mpr hbd)
        (hasBoundedRawUpDeg_of_ge S le_rfl) =
      (coboundary0BoundedOp S hdeg hbd).comp (coboundary0BoundedOp S hdeg hbd).adjoint := by
  refine continuousLinearMap_eq_of_dense_inner (dense_compactSkewCore S 1 le_rfl) fun u v ↦ ?_
  rw [inner_weightedHodgeBoundedOp, hodgeBlockForm_apply, upBlockForm_apply]
  rw [show (if hlt : 1 < 1 then _ else (0 : ℂ)) = 0 from by
    split_ifs with hlt
    · exact absurd hlt (lt_irrefl 1)
    · rfl]
  rw [zero_add, downBlockForm_succ_apply, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_left, coboundary0BoundedOp_adjoint_apply_core,
    coboundary0BoundedOp_adjoint_apply_core]

/-- **Lemma `lem:iso-01`**: nonzero spectrum equality `spec(Δ₁) \ {0} = spec(Δ₀) \ {0}` on any
`1`-complex with bounded normalized vertex degrees. -/
theorem spectrum_weightedHodgeBoundedOp_one_sdiff_zero (S : WeightedFlagComplex V 1)
    (hdeg : S.HasFiniteUpDegrees) (hbd : BddAbove (Set.range S.graph.normalizedDegree)) :
    spectrum ℂ (weightedHodgeBoundedOp S 1 le_rfl hdeg ((hasBoundedRawDownDeg_one_iff S).mpr hbd)
        (hasBoundedRawUpDeg_of_ge S le_rfl)) \ {0} =
      spectrum ℂ (weightedHodgeBoundedOp S 0 (Nat.zero_le 1) hdeg (hasBoundedRawDownDeg_zero S)
        ((hasBoundedRawUpDeg_zero_iff S).mpr hbd)) \ {0} := by
  rw [weightedHodgeBoundedOp_one_eq_comp_adjoint S hdeg hbd,
    weightedHodgeBoundedOp_zero_eq_adjoint_comp S hdeg hbd]
  exact spectrum_comp_adjoint_sdiff_zero (coboundary0BoundedOp S hdeg hbd)

/-- **Lemma `lem:iso-01`**: nonzero spectrum equality `spec(\widetilde{Δ}_1) \ {0} =
spec(\widetilde{Δ}_0) \ {0}` via unitary transport `M_k^{-1/2}`. -/
theorem spectrum_normHodgeBoundedOp_one_sdiff_zero (S : WeightedFlagComplex V 1)
    (hdeg : S.HasFiniteUpDegrees) (hbd : BddAbove (Set.range S.graph.normalizedDegree)) :
    spectrum ℂ (normHodgeBoundedOp S 1 le_rfl hdeg ((hasBoundedRawDownDeg_one_iff S).mpr hbd)
        (hasBoundedRawUpDeg_of_ge S le_rfl)) \ {0} =
      spectrum ℂ (normHodgeBoundedOp S 0 (Nat.zero_le 1) hdeg (hasBoundedRawDownDeg_zero S)
        ((hasBoundedRawUpDeg_zero_iff S).mpr hbd)) \ {0} := by
  rw [← spectrum_weightedHodgeBoundedOp_eq S 1 le_rfl hdeg
      ((hasBoundedRawDownDeg_one_iff S).mpr hbd) (hasBoundedRawUpDeg_of_ge S le_rfl),
    ← spectrum_weightedHodgeBoundedOp_eq S 0 (Nat.zero_le 1) hdeg
      (hasBoundedRawDownDeg_zero S) ((hasBoundedRawUpDeg_zero_iff S).mpr hbd)]
  exact spectrum_weightedHodgeBoundedOp_one_sdiff_zero S hdeg hbd

/-- **Lemma `lem:iso-01`**: operator norm equality `‖Δ₁‖ = ‖d¹‖² = ‖Δ₀‖`. -/
theorem opNorm_weightedHodgeBoundedOp_one_eq_zero (S : WeightedFlagComplex V 1)
    (hdeg : S.HasFiniteUpDegrees) (hbd : BddAbove (Set.range S.graph.normalizedDegree)) :
    ‖weightedHodgeBoundedOp S 1 le_rfl hdeg ((hasBoundedRawDownDeg_one_iff S).mpr hbd)
        (hasBoundedRawUpDeg_of_ge S le_rfl)‖ =
      ‖coboundary0BoundedOp S hdeg hbd‖ ^ 2 ∧
    ‖coboundary0BoundedOp S hdeg hbd‖ ^ 2 =
      ‖weightedHodgeBoundedOp S 0 (Nat.zero_le 1) hdeg (hasBoundedRawDownDeg_zero S)
        ((hasBoundedRawUpDeg_zero_iff S).mpr hbd)‖ := by
  rw [weightedHodgeBoundedOp_one_eq_comp_adjoint S hdeg hbd,
    weightedHodgeBoundedOp_zero_eq_adjoint_comp S hdeg hbd]
  exact ⟨opNorm_comp_adjoint_eq_sq (coboundary0BoundedOp S hdeg hbd),
    (opNorm_adjoint_comp_eq_sq (coboundary0BoundedOp S hdeg hbd)).symm⟩

/-- **Lemma `lem:iso-01`**: normalized norm equality `‖\widetilde{Δ}_1‖ = ‖\widetilde{Δ}_0‖`. -/
theorem opNorm_normHodgeBoundedOp_one_eq_zero (S : WeightedFlagComplex V 1)
    (hdeg : S.HasFiniteUpDegrees) (hbd : BddAbove (Set.range S.graph.normalizedDegree)) :
    ‖normHodgeBoundedOp S 1 le_rfl hdeg ((hasBoundedRawDownDeg_one_iff S).mpr hbd)
        (hasBoundedRawUpDeg_of_ge S le_rfl)‖ =
      ‖normHodgeBoundedOp S 0 (Nat.zero_le 1) hdeg (hasBoundedRawDownDeg_zero S)
        ((hasBoundedRawUpDeg_zero_iff S).mpr hbd)‖ := by
  rw [← opNorm_weightedHodgeBoundedOp_eq S 1 le_rfl hdeg
      ((hasBoundedRawDownDeg_one_iff S).mpr hbd) (hasBoundedRawUpDeg_of_ge S le_rfl),
    ← opNorm_weightedHodgeBoundedOp_eq S 0 (Nat.zero_le 1) hdeg
      (hasBoundedRawDownDeg_zero S) ((hasBoundedRawUpDeg_zero_iff S).mpr hbd)]
  have h := opNorm_weightedHodgeBoundedOp_one_eq_zero S hdeg hbd
  exact h.1.trans h.2

end EdgeVertexIso


/-! ### 4. Regular unweighted graphs & tree counterexample (`rem:tree-counterexample`) -/

section RegularGraphIntertwiner

variable {V : Type*}

/-- An unweighted `d`-regular graph has finite up-degrees. -/
theorem hasFiniteUpDegrees_unit_of_regular {G : SimpleGraph V} {d : ℕ}
    (hG : IsRegularOfDeg G d) :
    (WeightedFlagComplex.unit G 1 le_rfl).HasFiniteUpDegrees := by
  refine WeightedGraph.IsLocallyFinite.hasFiniteUpDegrees ?_
  intro x
  rw [WeightedFlagComplex.unit_graph, WeightedGraph.unit_toSimpleGraph]
  let _ := hG.locallyFinite x
  exact Set.toFinite _

/-- On an unweighted `d`-regular graph (`WeightedFlagComplex.unit G 1 le_rfl`), the normalized
degree at every vertex equals `d`. -/
theorem normalizedDegree_unit_eq_of_isRegularOfDeg {G : SimpleGraph V} {d : ℕ}
    (hG : IsRegularOfDeg G d) (x : V) :
    (WeightedFlagComplex.unit G 1 le_rfl).graph.normalizedDegree x = d := by
  rw [WeightedFlagComplex.unit_graph, WeightedGraph.normalizedDegree_def,
    WeightedGraph.unit_m₀, inv_one, one_mul]
  obtain ⟨s, hs, hcard⟩ := hG x
  rw [tsum_eq_sum (s := s) fun y hy ↦
    WeightedGraph.unit_m₁_of_not_adj (fun hadj ↦ hy ((hs y).mpr hadj))]
  have h1 : ∀ y ∈ s, (WeightedGraph.unit G).m₁ x y = 1 := fun y hy ↦
    WeightedGraph.unit_m₁_of_adj ((hs y).mp hy)
  rw [Finset.sum_congr rfl h1, Finset.sum_const, hcard, nsmul_eq_mul, mul_one]

/-- On an unweighted `d`-regular graph, `normalizedDegree` is bounded above. -/
theorem bddAbove_normalizedDegree_unit_of_isRegularOfDeg {G : SimpleGraph V} {d : ℕ}
    (hG : IsRegularOfDeg G d) :
    BddAbove (Set.range (WeightedFlagComplex.unit G 1 le_rfl).graph.normalizedDegree) :=
  ⟨(d : ℝ), by rintro _ ⟨x, rfl⟩; exact (normalizedDegree_unit_eq_of_isRegularOfDeg hG x).le⟩

/-- Conjugation isomorphism
`skewL2Subspace (WeightedFlagComplex.unit G 1 le_rfl).graph.toSimpleGraph 0 ≃ₗᵢ[ℂ] lp _ 2`. -/
def unitZeroCochainEquivLp (G : SimpleGraph V) :
    skewL2Subspace (WeightedFlagComplex.unit G 1 le_rfl).graph.toSimpleGraph 0 ≃ₗᵢ[ℂ]
      lp (fun _ : V ↦ ℂ) 2 :=
  (skewL2SubspaceZeroTransport
    (WeightedFlagComplex.unit G 1 le_rfl).graph.toSimpleGraph G).trans (zeroCochainEquivLp G)

private lemma unweightedToCochain_unit_zero_apply {G : SimpleGraph V}
    (u : skewL2Subspace (WeightedFlagComplex.unit G 1 le_rfl).graph.toSimpleGraph 0)
    (v : V) :
    unweightedToCochain u ⟨fun _ ↦ v, fun i j hij ↦
        (hij (by rw [Fin.eq_zero i, Fin.eq_zero j])).elim⟩ =
      unitZeroCochainEquivLp G u v := by
  change u.1 _ * (Real.sqrt ((0 + 1).factorial) : ℂ) = _
  simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one,
    mul_one]
  rfl

private lemma unitZeroCochainEquivLp_normUpBlockForm_diag {G : SimpleGraph V} {d : ℕ}
    (hG : IsRegularOfDeg G d)
    (u : compactUnweightedSkewCore (WeightedFlagComplex.unit G 1 le_rfl) 0 (Nat.zero_le 1)) :
    normUpBlockForm (WeightedFlagComplex.unit G 1 le_rfl) 0 (Nat.zero_le 1)
        (hasFiniteUpDegrees_unit_of_regular hG) u u =
      ⟪unitZeroCochainEquivLp G u.1,
        graphVertexLaplacian G d hG (unitZeroCochainEquivLp G u.1)⟫_ℂ := by
  let S := WeightedFlagComplex.unit G 1 le_rfl
  let hdeg := hasFiniteUpDegrees_unit_of_regular hG
  let U₀ := unitZeroCochainEquivLp G
  have hw_eq : ∀ {k : ℕ} (hk : k ≤ 1) (x : OrderedClique S.graph.toSimpleGraph k),
      S.weightOnClique x = 1 :=
    fun hk x ↦ WeightedFlagComplex.unit_weightOnClique le_rfl hk x
  have hcob : ∀ (x : OrderedClique S.graph.toSimpleGraph 1),
      (coboundaryWeighted S 0 zero_lt_one hdeg
        (unweightedToWeightedEquiv S 0 (Nat.zero_le 1) u.1)
        (mem_compactUnweightedSkewCore_iff_weighted.mp u.2)).toCochain x =
        U₀ u.1 (x.1 1) - U₀ u.1 (x.1 0) := fun x ↦ by
    rw [toCochain_coboundaryWeighted, coboundary_def, Fin.sum_univ_two,
      unweightedToWeightedEquiv_toCochain, unweightedToWeightedEquiv_toCochain]
    have hx0 : x.face 0 = ⟨fun _ ↦ x.1 1, fun i j hij ↦
        (hij (by rw [Fin.eq_zero i, Fin.eq_zero j])).elim⟩ := by
      ext a; rw [OrderedClique.face_apply, Fin.eq_zero a]; rfl
    have hx1 : x.face 1 = ⟨fun _ ↦ x.1 0, fun i j hij ↦
        (hij (by rw [Fin.eq_zero i, Fin.eq_zero j])).elim⟩ := by
      ext a; rw [OrderedClique.face_apply, Fin.eq_zero a]; rfl
    rw [hx0, hx1]
    have hw0 : S.weightOnClique (⟨fun _ ↦ x.1 1, fun i j hij ↦
        (hij (by rw [Fin.eq_zero i, Fin.eq_zero j])).elim⟩ :
        OrderedClique S.graph.toSimpleGraph 0) = 1 := hw_eq (Nat.zero_le 1) _
    have hw1 : S.weightOnClique (⟨fun _ ↦ x.1 0, fun i j hij ↦
        (hij (by rw [Fin.eq_zero i, Fin.eq_zero j])).elim⟩ :
        OrderedClique S.graph.toSimpleGraph 0) = 1 := hw_eq (Nat.zero_le 1) _
    rw [hw0, hw1, Real.sqrt_one, Complex.ofReal_one, div_one, div_one,
      unweightedToCochain_unit_zero_apply, unweightedToCochain_unit_zero_apply]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul]
    ring
  rw [normUpBlockForm_apply_lt S (Nat.zero_le 1) zero_lt_one hdeg u u, weightedL2_inner_eq_tsum]
  have hterm0 : ∀ x : OrderedClique S.graph.toSimpleGraph 1,
      (S.weightOnClique x : ℂ) *
        star ((coboundaryWeighted S 0 zero_lt_one hdeg
          (unweightedToWeightedEquiv S 0 (Nat.zero_le 1) u.1)
          (mem_compactUnweightedSkewCore_iff_weighted.mp u.2)).toCochain x) *
        (coboundaryWeighted S 0 zero_lt_one hdeg
          (unweightedToWeightedEquiv S 0 (Nat.zero_le 1) u.1)
          (mem_compactUnweightedSkewCore_iff_weighted.mp u.2)).toCochain x =
      star (U₀ u.1 (x.1 1) - U₀ u.1 (x.1 0)) * (U₀ u.1 (x.1 1) - U₀ u.1 (x.1 0)) := fun x ↦ by
    rw [hcob x, hw_eq le_rfl x, Complex.ofReal_one, one_mul]
  change (↑↑(0 + 1 + 1).factorial)⁻¹ *
      ∑' x : OrderedClique S.graph.toSimpleGraph 1,
        (S.weightOnClique x : ℂ) *
          star ((coboundaryWeighted S 0 zero_lt_one hdeg
            (unweightedToWeightedEquiv S 0 (Nat.zero_le 1) u.1)
            (mem_compactUnweightedSkewCore_iff_weighted.mp u.2)).toCochain x) *
          (coboundaryWeighted S 0 zero_lt_one hdeg
            (unweightedToWeightedEquiv S 0 (Nat.zero_le 1) u.1)
            (mem_compactUnweightedSkewCore_iff_weighted.mp u.2)).toCochain x = _
  simp_rw [hterm0]
  let pairEquiv : OrderedClique S.graph.toSimpleGraph 1 ≃ Σ x : V, G.neighborSet x :=
    { toFun := fun e ↦ ⟨e.1 0, ⟨e.1 1, by
        have h : S.graph.toSimpleGraph.Adj (e.1 0) (e.1 1) := e.adj (by decide)
        exact (WeightedGraph.unit_toSimpleGraph G) ▸ h⟩⟩
      invFun := fun p ↦ ⟨![p.1, p.2.1], fun i j hij ↦ by
        have hadj : G.Adj p.1 p.2.1 := p.2.2
        have hunit : S.graph.toSimpleGraph.Adj p.1 p.2.1 := by
          change (WeightedGraph.unit G).toSimpleGraph.Adj p.1 p.2.1
          rwa [WeightedGraph.unit_toSimpleGraph]
        fin_cases i <;> fin_cases j <;>
          first | exact absurd rfl hij | exact hunit | exact hunit.symm⟩
      left_inv := fun e ↦ OrderedClique.ext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl }
  have hpair := (pairEquiv.symm.tsum_eq fun e : OrderedClique S.graph.toSimpleGraph 1 ↦
      star (U₀ u.1 (e.1 1) - U₀ u.1 (e.1 0)) * (U₀ u.1 (e.1 1) - U₀ u.1 (e.1 0))).symm
  rw [hpair]
  have hterm_p : ∀ p : Σ x : V, G.neighborSet x,
      star (U₀ u.1 ((pairEquiv.symm p).1 1) - U₀ u.1 ((pairEquiv.symm p).1 0)) *
        (U₀ u.1 ((pairEquiv.symm p).1 1) - U₀ u.1 ((pairEquiv.symm p).1 0)) =
      ((‖U₀ u.1 p.1 - U₀ u.1 p.2.1‖ ^ 2 : ℝ) : ℂ) := fun p ↦ by
    change star (U₀ u.1 p.2.1 - U₀ u.1 p.1) * (U₀ u.1 p.2.1 - U₀ u.1 p.1) = _
    rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow, norm_sub_rev]
  simp_rw [hterm_p]
  have hs_real : Summable fun p : Σ x : V, G.neighborSet x ↦ ‖U₀ u.1 p.1 - U₀ u.1 p.2.1‖ ^ 2 := by
    refine (summable_sigma_of_nonneg fun _ ↦ sq_nonneg _).mpr ⟨fun x ↦ ?_, ?_⟩
    · have _ := hG.locallyFinite x
      exact (hasSum_fintype _).summable
    · have hdir := (hG.summable_dirichletEnergy (U₀ u.1)).mul_left 2
      exact hdir.congr fun x ↦ by dsimp; ring
  have htsum_sig : (∑' p : Σ x : V, G.neighborSet x,
      ((‖U₀ u.1 p.1 - U₀ u.1 p.2.1‖ ^ 2 : ℝ) : ℂ)) =
      ((2 : ℝ) : ℂ) * (graphDirichletEnergy G (U₀ u.1) : ℂ) := by
    rw [← Complex.ofReal_tsum, hs_real.tsum_sigma, graphDirichletEnergy_def, ← Complex.ofReal_mul,
      ← tsum_mul_left]
    refine congrArg Complex.ofReal (tsum_congr fun x ↦ ?_)
    dsimp only
    ring
  rw [htsum_sig, inner_graphVertexLaplacian_eq_graphDirichletEnergy G d hG (U₀ u.1)]
  norm_num [← mul_assoc]

private lemma continuousLinearMap_eq_of_dense_diag_inner {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} (hD : Dense (D : Set H))
    {A B : H →L[ℂ] H} (h : ∀ u : D, ⟪(u : H), A (u : H)⟫_ℂ = ⟪(u : H), B (u : H)⟫_ℂ) :
    A = B := by
  suffices h0 : (A - B : H →L[ℂ] H) = 0 from sub_eq_zero.mp h0
  rw [← ContinuousLinearMap.coe_inj]
  change ((A - B : H →L[ℂ] H) : H →ₗ[ℂ] H) = 0
  rw [← inner_map_self_eq_zero]
  intro x
  have hcl : IsClosed {y : H | ⟪(A - B) y, y⟫_ℂ = 0} :=
    isClosed_eq ((A - B).continuous.inner continuous_id) continuous_const
  refine closure_minimal (fun u hu ↦ ?_) hcl (hD x)
  have hdu := h ⟨u, hu⟩
  change ⟪(A - B) u, u⟫_ℂ = 0
  rw [sub_apply, inner_sub_left]
  have hconj : ⟪A u, u⟫_ℂ - ⟪B u, u⟫_ℂ =
      starRingEnd ℂ (⟪u, A u⟫_ℂ - ⟪u, B u⟫_ℂ) := by
    rw [map_sub, inner_conj_symm, inner_conj_symm]
  rw [hconj, hdu, sub_self, map_zero]

/-- **Vertex intertwining on regular unweighted graphs**: `unitZeroCochainEquivLp G` intertwines
`normHodgeBoundedOp (WeightedFlagComplex.unit G 1 le_rfl) 0` with `graphVertexLaplacian G d hG`. -/
theorem unitZeroCochainEquivLp_intertwines_normHodgeBoundedOp_zero {G : SimpleGraph V} {d : ℕ}
    (hG : IsRegularOfDeg G d) :
    (unitZeroCochainEquivLp G).conjStarAlgEquiv
        (normHodgeBoundedOp (WeightedFlagComplex.unit G 1 le_rfl) 0 (Nat.zero_le 1)
          (hasFiniteUpDegrees_unit_of_regular hG)
          (hasBoundedRawDownDeg_zero (WeightedFlagComplex.unit G 1 le_rfl))
          ((hasBoundedRawUpDeg_zero_iff (WeightedFlagComplex.unit G 1 le_rfl)).mpr
            (bddAbove_normalizedDegree_unit_of_isRegularOfDeg hG))) =
      graphVertexLaplacian G d hG := by
  let S := WeightedFlagComplex.unit G 1 le_rfl
  let hdeg := hasFiniteUpDegrees_unit_of_regular hG
  let hbd := bddAbove_normalizedDegree_unit_of_isRegularOfDeg hG
  let U₀ := unitZeroCochainEquivLp G
  let D : Submodule ℂ (lp (fun _ : V ↦ ℂ) 2) :=
    (compactUnweightedSkewCore S 0 (Nat.zero_le 1)).map U₀.toLinearMap
  have hD : Dense (D : Set (lp (fun _ : V ↦ ℂ) 2)) := by
    have hset : (D : Set (lp (fun _ : V ↦ ℂ) 2)) =
        U₀ '' (compactUnweightedSkewCore S 0 (Nat.zero_le 1) : Set _) := by
      ext y
      change y ∈ Submodule.map U₀.toLinearMap (compactUnweightedSkewCore S 0 (Nat.zero_le 1)) ↔ _
      rw [Submodule.mem_map]
      rfl
    rw [hset]
    exact U₀.surjective.denseRange.dense_image U₀.continuous
      (dense_compactUnweightedSkewCore S 0 (Nat.zero_le 1))
  refine continuousLinearMap_eq_of_dense_diag_inner hD fun y ↦ ?_
  obtain ⟨u, hu, hy⟩ := Submodule.mem_map.mp y.2
  let u₀ : compactUnweightedSkewCore S 0 (Nat.zero_le 1) := ⟨u, hu⟩
  have hy_eq : (y : lp (fun _ : V ↦ ℂ) 2) = U₀ u₀.1 := hy.symm
  rw [hy_eq]
  change ⟪U₀ u₀.1, (U₀.conjStarAlgEquiv _) (U₀ u₀.1)⟫_ℂ =
    ⟪U₀ u₀.1, graphVertexLaplacian G d hG (U₀ u₀.1)⟫_ℂ
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, U₀.symm_apply_apply, U₀.inner_map_map,
    inner_normHodgeBoundedOp, normHodgeBlockForm_eq_add, normDownBlockForm_zero, add_zero]
  exact unitZeroCochainEquivLp_normUpBlockForm_diag hG u₀

/-- Operator norm identity on `d`-regular unweighted graphs:
`‖\widetilde{\Delta}_1‖ = ‖\widetilde{\Delta}_0‖ = ‖Δ_0‖`. -/
theorem opNorm_normHodgeBoundedOp_one_unit_eq_vertexLaplacian {G : SimpleGraph V} {d : ℕ}
    (hG : IsRegularOfDeg G d) :
    ‖normHodgeBoundedOp (WeightedFlagComplex.unit G 1 le_rfl) 1 le_rfl
        (hasFiniteUpDegrees_unit_of_regular hG)
        ((hasBoundedRawDownDeg_one_iff (WeightedFlagComplex.unit G 1 le_rfl)).mpr
          (bddAbove_normalizedDegree_unit_of_isRegularOfDeg hG))
        (hasBoundedRawUpDeg_of_ge (WeightedFlagComplex.unit G 1 le_rfl) le_rfl)‖ =
      ‖graphVertexLaplacian G d hG‖ := by
  let S := WeightedFlagComplex.unit G 1 le_rfl
  let hdeg := hasFiniteUpDegrees_unit_of_regular hG
  let hbd := bddAbove_normalizedDegree_unit_of_isRegularOfDeg hG
  rw [opNorm_normHodgeBoundedOp_one_eq_zero S hdeg hbd,
    ← unitZeroCochainEquivLp_intertwines_normHodgeBoundedOp_zero hG,
    LinearIsometryEquiv.conjStarAlgEquiv_apply,
    ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

/-- Nonzero edge/vertex spectral identity on `d`-regular unweighted graphs:
`spec(\widetilde{\Delta}_1) \ {0} = spec(Δ_0) \ {0}`. -/
theorem spectrum_normHodgeBoundedOp_one_unit_sdiff_zero {G : SimpleGraph V} {d : ℕ}
    (hG : IsRegularOfDeg G d) :
    spectrum ℂ (normHodgeBoundedOp (WeightedFlagComplex.unit G 1 le_rfl) 1 le_rfl
        (hasFiniteUpDegrees_unit_of_regular hG)
        ((hasBoundedRawDownDeg_one_iff (WeightedFlagComplex.unit G 1 le_rfl)).mpr
          (bddAbove_normalizedDegree_unit_of_isRegularOfDeg hG))
        (hasBoundedRawUpDeg_of_ge (WeightedFlagComplex.unit G 1 le_rfl) le_rfl)) \ {0} =
      spectrum ℂ (graphVertexLaplacian G d hG) \ {0} := by
  let S := WeightedFlagComplex.unit G 1 le_rfl
  let hdeg := hasFiniteUpDegrees_unit_of_regular hG
  let hbd := bddAbove_normalizedDegree_unit_of_isRegularOfDeg hG
  rw [spectrum_normHodgeBoundedOp_one_sdiff_zero S hdeg hbd,
    ← unitZeroCochainEquivLp_intertwines_normHodgeBoundedOp_zero hG]
  exact congrArg (· \ {0})
    (AlgEquiv.spectrum_eq (unitZeroCochainEquivLp G).conjStarAlgEquiv.toAlgEquiv _).symm

end RegularGraphIntertwiner


/-! ### 5. Regular tree sharpness counterexample (`rem:tree-counterexample`,
`rem:form-bounds-sharpness`) -/

section RegularTreeCounterexample

private lemma graphVertexLaplacian_regularTreeGraph_eq {d : ℕ} (hd : 1 ≤ d) :
    graphVertexLaplacian (regularTreeGraph d) d (isRegularOfDeg_regularTreeGraph hd) =
      treeLaplacian0Op d hd := by
  ext f x
  rw [graphVertexLaplacian_apply_choose, treeLaplacian0Op_apply]
  congr 1
  refine Finset.sum_congr (Finset.ext fun y ↦ ?_) fun _ _ ↦ rfl
  rw [(isRegularOfDeg_regularTreeGraph hd x).choose_spec.1 y, mem_regularTreeNeighbors]

/-- On `regularTreeGraph d` (`2 ≤ d`), `downDeg S 1 = 2 * d`. -/
theorem downDeg_one_unit_regularTreeGraph {d : ℕ} (hd : 2 ≤ d) :
    downDeg (WeightedFlagComplex.unit (regularTreeGraph d) 1 le_rfl) 1 = 2 * d := by
  let S := WeightedFlagComplex.unit (regularTreeGraph d) 1 le_rfl
  rw [downDeg_succ_eq_upDeg S le_rfl, upDeg_zero_eq_two_mul_sup_normalizedDegree S]
  have hdeg_eq : ∀ x : regularTreeVertex d, S.graph.normalizedDegree x = d :=
    normalizedDegree_unit_eq_of_isRegularOfDeg (isRegularOfDeg_regularTreeGraph (by omega))
  have hrng : Set.range S.graph.normalizedDegree = {(d : ℝ)} := by
    ext r; simp only [Set.mem_range, hdeg_eq, exists_const, Set.mem_singleton_iff, eq_comm]
  rw [hrng, csSup_singleton]

/-- **Remark `rem:tree-counterexample`**: on the `d`-regular tree `T_d` (`2 ≤ d`), the bounded
normalized edge Laplacian has exact operator norm `‖\widetilde{\Delta}_1‖ = d + 2√(d - 1)`. -/
theorem opNorm_normHodgeBoundedOp_one_regularTreeGraph {d : ℕ} (hd : 2 ≤ d) :
    ‖normHodgeBoundedOp (WeightedFlagComplex.unit (regularTreeGraph d) 1 le_rfl) 1 le_rfl
        (hasFiniteUpDegrees_unit_of_regular (isRegularOfDeg_regularTreeGraph (by omega)))
        ((hasBoundedRawDownDeg_one_iff _).mpr (bddAbove_normalizedDegree_unit_of_isRegularOfDeg
          (isRegularOfDeg_regularTreeGraph (by omega))))
        (hasBoundedRawUpDeg_of_ge _ le_rfl)‖ =
      (d : ℝ) + 2 * Real.sqrt (d - 1) := by
  rw [opNorm_normHodgeBoundedOp_one_unit_eq_vertexLaplacian
      (isRegularOfDeg_regularTreeGraph (by omega)),
    graphVertexLaplacian_regularTreeGraph_eq (by omega : 1 ≤ d),
    opNorm_treeLaplacian0Op_eq hd]

/-- **Remarks `rem:tree-counterexample` & `rem:form-bounds-sharpness`**: on `T_d` (`3 ≤ d`),
`‖\widetilde{\Delta}_1‖ < 2d = D_1^\downarrow`, showing that the form-bound `D_1^\downarrow`
is strict for non-amenable bipartite regular graphs. -/
theorem opNorm_normHodgeBoundedOp_one_regularTreeGraph_lt {d : ℕ} (hd : 3 ≤ d) :
    ‖normHodgeBoundedOp (WeightedFlagComplex.unit (regularTreeGraph d) 1 le_rfl) 1 le_rfl
        (hasFiniteUpDegrees_unit_of_regular (isRegularOfDeg_regularTreeGraph (by omega)))
        ((hasBoundedRawDownDeg_one_iff _).mpr (bddAbove_normalizedDegree_unit_of_isRegularOfDeg
          (isRegularOfDeg_regularTreeGraph (by omega))))
        (hasBoundedRawUpDeg_of_ge _ le_rfl)‖ <
      downDeg (WeightedFlagComplex.unit (regularTreeGraph d) 1 le_rfl) 1 := by
  rw [opNorm_normHodgeBoundedOp_one_unit_eq_vertexLaplacian
      (isRegularOfDeg_regularTreeGraph (by omega)),
    graphVertexLaplacian_regularTreeGraph_eq (by omega : 1 ≤ d),
    downDeg_one_unit_regularTreeGraph (by omega : 2 ≤ d)]
  exact opNorm_treeLaplacian0Op_lt_two_mul hd

end RegularTreeCounterexample

end Papers.arxiv_2510_15546

