module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihan Zhu, Yanhao Zhang, Yong Xia, "From
   Generality to Specificity: Prior-Driven Optimal Sparse Transformation in Compressed Sensing",
   arXiv:2511.00611, https://arxiv.org/abs/2511.00611. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00611.SingleSpecificity
public import Papers.arxiv_2511_00611.MultiHOT

/-!
# Multi-Reference Specificity of HOT (Theorem 7 and Remarks 13–16)

Formalizes the multi-reference specificity results (Theorem 7,
`scifile.tex:751-867`) and Remarks 13–16 (`scifile.tex:869-895`) from `arXiv:2511.00611` under
standard Lean axioms.

## Formalization Notes and remarks

- Remark 14 (`scifile.tex:873-875`) asserts that Theorem 3(a) and 3(c) hold for every individual
  reference `rs i`. `counterexample_remark14_individual_ref` refutes this for `i = 1`, while
  `remark14_first_ref_valid` proves the sharp repair for `i = 0` (`rs ⟨0, hK⟩ ≠ 0`).
- Remark 15 (`scifile.tex:877-882`) asserts that indices `{j₁, ..., j_K}` selected via Remark 11
  (Theorem 4) satisfy `rᵢᴴ D_{prior, jᵢ} ≠ 0` and hence yield `‖w_post‖₀ ≤ ‖w_prior‖₀`.
  `remark15_greedy_injective_counterexample` shows that sequential greedy selection without
  replacement violates both properties, while `remark15_selection_l0_le` proves both hold under
  independent per-reference Theorem 4 selection.
-/

namespace Papers.arxiv_2511_00611

open scoped Matrix ComplexOrder
open Matrix

public section

variable {𝕜 : Type*} [RCLike 𝕜] {N K : ℕ}

/-! ### Private projection, Euclidean, and sparsity helpers -/

private lemma toEuclideanLin_mul {m n p : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜)
    (B : Matrix (Fin n) (Fin p) 𝕜) (x : EuclideanSpace 𝕜 (Fin p)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; simp [Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one (x : EuclideanSpace 𝕜 (Fin N)) :
    (1 : Matrix (Fin N) (Fin N) 𝕜).toEuclideanLin x = x := by
  ext i; simp

private lemma inner_stdBasis_left (j : Fin N) (x : EuclideanSpace 𝕜 (Fin N)) :
    @inner 𝕜 _ _ (stdBasis j) x = x.ofLp j := by
  rw [PiLp.inner_apply, Finset.sum_eq_single j]
  · simp [RCLike.inner_apply]
  · intro i _ hij; simp [RCLike.inner_apply, hij]
  · simp

private lemma inner_stdBasis_right (x : EuclideanSpace 𝕜 (Fin N)) (j : Fin N) :
    @inner 𝕜 _ _ x (stdBasis j) = star (x.ofLp j) := by
  rw [← inner_conj_symm, inner_stdBasis_left, RCLike.star_def]

private lemma toEuclideanLin_conjTranspose_inner_left {m n : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜)
    (y : EuclideanSpace 𝕜 (Fin m)) (x : EuclideanSpace 𝕜 (Fin n)) :
    @inner 𝕜 _ _ (Aᴴ.toEuclideanLin y) x = @inner 𝕜 _ _ y (A.toEuclideanLin x) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.toEuclideanLin, toLpLin_apply,
    Matrix.mulVec, dotProduct, conjTranspose_apply, map_sum, map_mul, RCLike.star_def,
    starRingEnd_self_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma vecSupp_sub_subset (a b : EuclideanSpace 𝕜 (Fin N)) :
    vecSupp (a - b) ⊆ vecSupp a ∪ vecSupp b := fun i hi ↦ by
  rw [mem_vecSupp] at hi; rw [Finset.mem_union, mem_vecSupp, mem_vecSupp]
  by_contra h; push Not at h; exact hi (by simp [h.1, h.2])

private lemma vecSupp_smul_subset (c : 𝕜) (a : EuclideanSpace 𝕜 (Fin N)) :
    vecSupp (c • a) ⊆ vecSupp a := fun i hi ↦ by
  rw [mem_vecSupp] at hi ⊢; exact fun h0 ↦ hi (by simp [h0])

private lemma vecSupp_restrictVec_self (S : Finset (Fin N)) (a : EuclideanSpace 𝕜 (Fin N)) :
    vecSupp (restrictVec S a) ⊆ vecSupp a := fun i hi ↦ by
  rw [mem_vecSupp] at hi ⊢; exact fun h0 ↦ hi (by simp [h0])

private lemma vecSupp_stdBasis_subset (j : Fin N) : vecSupp (stdBasis (𝕜 := 𝕜) j) ⊆ {j} :=
  fun i hi ↦ by
    rw [mem_vecSupp, stdBasis_apply] at hi; rw [Finset.mem_singleton]
    by_contra hij; simp [hij] at hi

private lemma householder_vecSupp_subset (u y : EuclideanSpace 𝕜 (Fin N)) {S : Finset (Fin N)}
    (hu : vecSupp u ⊆ S) (hy : vecSupp y ⊆ S) :
    vecSupp ((Matrix.householder u).toEuclideanLin y) ⊆ S := by
  by_cases hu0 : u = 0
  · simpa [hu0, toEuclideanLin_one] using hy
  · have hmul : (Matrix.householder u).toEuclideanLin y =
        y - (((2 / ‖u‖ ^ 2 : ℝ) • @inner 𝕜 _ _ u y)) • u := by
      ext j; rw [Matrix.householder_of_ne_zero hu0]
      simp [smul_mulVec, vecMulVec_mulVec, PiLp.inner_apply, RCLike.inner_apply, dotProduct,
        mul_comm]
    rw [hmul]
    exact (vecSupp_sub_subset y _).trans
      (Finset.union_subset hy ((vecSupp_smul_subset _ u).trans hu))

private lemma norm_sq_restrictVec (S : Finset (Fin N)) (a : EuclideanSpace 𝕜 (Fin N)) :
    ‖restrictVec S a‖ ^ 2 = ∑ i ∈ S, ‖a.ofLp i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, show (∑ i : Fin N, ‖(restrictVec S a).ofLp i‖ ^ 2) =
      ∑ i : Fin N, if i ∈ S then ‖a.ofLp i‖ ^ 2 else 0 from
    Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ S <;> simp [hi],
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma l1Norm_subset_le_sqrt_card_mul_norm (S : Finset (Fin N))
    (a : EuclideanSpace 𝕜 (Fin N)) :
    ∑ i ∈ S, ‖a.ofLp i‖ ≤ Real.sqrt S.card * Real.sqrt (∑ i ∈ S, ‖a.ofLp i‖ ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖a.ofLp i‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
    ← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.sqrt_le_sqrt hcs

private lemma priorSparsityOdd_sq_le_card (a : EuclideanSpace 𝕜 (Fin N)) (ha : a ≠ 0) :
    priorSparsityOdd a ^ 2 ≤ (N : ℝ) := by
  have hodd := (priorSparsityOdd_bounds ha).2
  have hnn : 0 ≤ priorSparsityOdd a := by
    rw [priorSparsityOdd_def]; exact div_nonneg (l1Norm_nonneg a) (norm_nonneg a)
  exact (pow_le_pow_left₀ hnn hodd 2).trans_eq (Real.sq_sqrt (Nat.cast_nonneg N))

/-! ### 1. Projection and Subspace Equality for Multi-HOT -/

private lemma refMatrix_mulVec_toLp (rs : Fin K → EuclideanSpace 𝕜 (Fin N)) (c : Fin K → 𝕜) :
    WithLp.toLp 2 (refMatrix rs *ᵥ c) = ∑ k : Fin K, c k • rs k := by
  ext i; rw [WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]; simp [refMatrix_apply, mul_comm]

/-- When `rs` is linearly independent, `(refMatrix rs)ᴴ * refMatrix rs` has unit determinant. -/
theorem isUnit_det_conjTranspose_mul_refMatrix {rs : Fin K → EuclideanSpace 𝕜 (Fin N)}
    (hrs : LinearIndependent 𝕜 rs) : IsUnit ((refMatrix rs)ᴴ * refMatrix rs).det := by
  have hR_inj : Function.Injective (refMatrix rs).mulVec := fun c₁ c₂ hc ↦ by
    have hsub : refMatrix rs *ᵥ (c₁ - c₂) = 0 := by rw [Matrix.mulVec_sub, hc, sub_self]
    have hsum : ∑ k : Fin K, (c₁ k - c₂ k) • rs k = 0 := by
      rw [← refMatrix_mulVec_toLp]; change WithLp.toLp 2 (refMatrix rs *ᵥ (c₁ - c₂)) = 0
      rw [hsub]; rfl
    ext k; exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp hrs) _ hsum k)
  exact (Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.PosDef.conjTranspose_mul_self (refMatrix rs) hR_inj).isUnit

private lemma refProjMatrix_mul_refMatrix {rs : Fin K → EuclideanSpace 𝕜 (Fin N)}
    (hrs : LinearIndependent 𝕜 rs) : refProjMatrix rs * refMatrix rs = refMatrix rs := by
  rw [refProjMatrix_def]
  calc refMatrix rs * ((refMatrix rs)ᴴ * refMatrix rs)⁻¹ * (refMatrix rs)ᴴ * refMatrix rs
      = refMatrix rs * (((refMatrix rs)ᴴ * refMatrix rs)⁻¹ *
          ((refMatrix rs)ᴴ * refMatrix rs)) := by simp only [Matrix.mul_assoc]
    _ = refMatrix rs := by
        rw [Matrix.nonsing_inv_mul _ (isUnit_det_conjTranspose_mul_refMatrix hrs), Matrix.mul_one]

private lemma conjTranspose_refMatrix_mul_refProjMatrix {rs : Fin K → EuclideanSpace 𝕜 (Fin N)}
    (hrs : LinearIndependent 𝕜 rs) : (refMatrix rs)ᴴ * refProjMatrix rs = (refMatrix rs)ᴴ := by
  rw [refProjMatrix_def]
  calc (refMatrix rs)ᴴ * (refMatrix rs * ((refMatrix rs)ᴴ * refMatrix rs)⁻¹ * (refMatrix rs)ᴴ)
      = (((refMatrix rs)ᴴ * refMatrix rs) * ((refMatrix rs)ᴴ * refMatrix rs)⁻¹) *
          (refMatrix rs)ᴴ := by simp only [Matrix.mul_assoc]
    _ = (refMatrix rs)ᴴ := by
        rw [Matrix.mul_nonsing_inv _ (isUnit_det_conjTranspose_mul_refMatrix hrs), Matrix.one_mul]

private lemma refProjMatrix_apply_of_mem_span {rs : Fin K → EuclideanSpace 𝕜 (Fin N)}
    (hrs : LinearIndependent 𝕜 rs) {y : EuclideanSpace 𝕜 (Fin N)}
    (hy : y ∈ Submodule.span 𝕜 (Set.range rs)) : (refProjMatrix rs).toEuclideanLin y = y := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hy; rcases hy with ⟨c, rfl⟩
  rw [← refMatrix_mulVec_toLp]; ext i; simp [Matrix.mulVec_mulVec, refProjMatrix_mul_refMatrix hrs]

private lemma refProjMatrix_eq_zero_of_forall_inner_eq_zero
    {rs : Fin K → EuclideanSpace 𝕜 (Fin N)} {z : EuclideanSpace 𝕜 (Fin N)}
    (hz : ∀ i : Fin K, @inner 𝕜 _ _ (rs i) z = 0) : (refProjMatrix rs).toEuclideanLin z = 0 := by
  have hRz : (refMatrix rs)ᴴ *ᵥ z.ofLp = 0 := by
    ext i; have hi := hz i; rw [PiLp.inner_apply] at hi
    simpa [Matrix.mulVec, dotProduct, RCLike.inner_apply, refMatrix_apply, mul_comm] using hi
  rw [refProjMatrix_def]; ext j; simp [hRz]

private lemma eq_sum_stdBasis_of_vecSupp_subset_image {js : Fin K → Fin N}
    (hjs : Function.Injective js) {v : EuclideanSpace 𝕜 (Fin N)}
    (hv : vecSupp v ⊆ Finset.univ.image js) :
    v = ∑ m : Fin K, v.ofLp (js m) • stdBasis (js m) := by
  ext j; rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, stdBasis_apply]
  by_cases hj : ∃ m : Fin K, js m = j
  · rcases hj with ⟨m, rfl⟩; rw [Finset.sum_eq_single m]
    · simp
    · intro m' _ hm'; simp [show js m ≠ js m' from fun h ↦ hm' (hjs h).symm]
    · simp
  · have hj0 : j ∉ vecSupp v := fun h ↦ by
      rcases Finset.mem_image.mp (hv h) with ⟨m, _, hm⟩; exact hj ⟨m, hm⟩
    rw [mem_vecSupp, not_not] at hj0; rw [hj0]; symm
    exact Finset.sum_eq_zero fun m _ ↦ by simp [show j ≠ js m from fun h ↦ hj ⟨m, h.symm⟩]

/-- Under linear independence of `rs`, injectivity of `js`, and `ValidMultiHotAlphas`,
the span of `rs` equals the span of the selected columns `colVec (multiHotMatrix ...) (js k)`. -/
theorem span_rs_eq_span_colVec_multiHotMatrix {Dprior : Matrix (Fin N) (Fin N) 𝕜}
    (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜)
    {rs : Fin K → EuclideanSpace 𝕜 (Fin N)} (hrs : LinearIndependent 𝕜 rs)
    {js : Fin K → Fin N} (hjs : Function.Injective js)
    {alphas : Fin K → 𝕜} (hα : ValidMultiHotAlphas Dprior rs js alphas) :
    Submodule.span 𝕜 (Set.range rs) =
      Submodule.span 𝕜 (Set.range fun k : Fin K ↦
        colVec (multiHotMatrix Dprior rs js alphas) (js k)) := by
  let Dpost := multiHotMatrix Dprior rs js alphas
  have hDpost := multiHotMatrix_mem_unitaryGroup hD rs js alphas
  have hle : Submodule.span 𝕜 (Set.range rs) ≤
      Submodule.span 𝕜 (Set.range fun k : Fin K ↦ colVec Dpost (js k)) := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    let w := Dpostᴴ.toEuclideanLin (rs i)
    have hsupp : vecSupp w ⊆ Finset.univ.image js :=
      (multiHotMatrix_vecSupp_subset hjs hα i).trans fun x hx ↦ by
        rcases mem_prevIndexSet.mp hx with ⟨m, -, rfl⟩
        exact Finset.mem_image_of_mem js (Finset.mem_univ m)
    have hrs_eq : rs i = ∑ m : Fin K, w.ofLp (js m) • colVec Dpost (js m) := by
      calc rs i = Dpost.toEuclideanLin w :=
            (toEuclideanLin_conjTranspose_toEuclideanLin_of_mem_unitaryGroup hDpost (rs i)).symm
        _ = Dpost.toEuclideanLin (∑ m : Fin K, w.ofLp (js m) • stdBasis (js m)) := by
            rw [← eq_sum_stdBasis_of_vecSupp_subset_image hjs hsupp]
        _ = ∑ m : Fin K, w.ofLp (js m) • colVec Dpost (js m) := by
            simp [map_sum, map_smul, colVec_eq_toEuclideanLin_stdBasis]
    rw [hrs_eq]
    exact Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  refine Submodule.eq_of_le_of_finrank_le hle ?_
  have hfin1 : Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range rs)) = K := by
    rw [finrank_span_eq_card hrs, Fintype.card_fin]
  have hfin2 : (Set.range fun k : Fin K ↦ colVec Dpost (js k)).finrank 𝕜 ≤ K := by
    simpa [Fintype.card_fin] using
      finrank_range_le_card (R := 𝕜) (fun k : Fin K ↦ colVec Dpost (js k))
  exact hfin2.trans_eq hfin1.symm

/-- Key orthogonal projection identity: projecting `x` onto `span(rs)` equals transforming the
coordinate restriction of `wPost` to `image js`. -/
theorem refProjMatrix_toEuclideanLin_eq_restrictVec {Dprior : Matrix (Fin N) (Fin N) 𝕜}
    (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜)
    {rs : Fin K → EuclideanSpace 𝕜 (Fin N)} (hrs : LinearIndependent 𝕜 rs)
    {js : Fin K → Fin N} (hjs : Function.Injective js)
    {alphas : Fin K → 𝕜} (hα : ValidMultiHotAlphas Dprior rs js alphas)
    {x wPost : EuclideanSpace 𝕜 (Fin N)}
    (hPost : x = (multiHotMatrix Dprior rs js alphas).toEuclideanLin wPost) :
    (refProjMatrix rs).toEuclideanLin x =
      (multiHotMatrix Dprior rs js alphas).toEuclideanLin
        (restrictVec (Finset.univ.image js) wPost) := by
  let Dpost := multiHotMatrix Dprior rs js alphas
  let T : Finset (Fin N) := Finset.univ.image js
  let y := Dpost.toEuclideanLin (restrictVec T wPost)
  have hDpost := multiHotMatrix_mem_unitaryGroup hD rs js alphas
  have hy_span : y ∈ Submodule.span 𝕜 (Set.range rs) := by
    rw [span_rs_eq_span_colVec_multiHotMatrix hD hrs hjs hα]
    have hy_sum : y = ∑ m : Fin K, (restrictVec T wPost).ofLp (js m) • colVec Dpost (js m) := by
      dsimp [y]
      conv_lhs =>
        rw [eq_sum_stdBasis_of_vecSupp_subset_image hjs (vecSupp_restrictVec_subset T wPost)]
      rw [map_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [map_smul, colVec_eq_toEuclideanLin_stdBasis]
    rw [hy_sum]
    exact Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  have hPy : (refProjMatrix rs).toEuclideanLin y = y := refProjMatrix_apply_of_mem_span hrs hy_span
  have hPxy : (refProjMatrix rs).toEuclideanLin (x - y) = 0 := by
    refine refProjMatrix_eq_zero_of_forall_inner_eq_zero fun i ↦ ?_
    have hi_span : rs i ∈ Submodule.span 𝕜 (Set.range fun k : Fin K ↦ colVec Dpost (js k)) := by
      rw [← span_rs_eq_span_colVec_multiHotMatrix hD hrs hjs hα]
      exact Submodule.subset_span ⟨i, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hi_span; rcases hi_span with ⟨c, hc⟩
    rw [← hc, sum_inner]; refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hinner0 : @inner 𝕜 _ _ (colVec Dpost (js m)) (x - y) = 0 := by
      have hxy : x - y = Dpost.toEuclideanLin (wPost - restrictVec T wPost) := by
        dsimp [y, Dpost]; rw [hPost, map_sub]
      rw [hxy, colVec_eq_toEuclideanLin_stdBasis, inner_toEuclideanLin_of_mem_unitaryGroup hDpost,
        inner_stdBasis_left]
      simp [T, Finset.mem_image_of_mem js (Finset.mem_univ m)]
    rw [inner_smul_left, hinner0, mul_zero]
  conv_lhs => rw [show x = y + (x - y) by abel, map_add, hPy, hPxy, add_zero]

/-- Identity `‖w_{post, T}‖ = multiSignalFidelity rs x * ‖x‖`. -/
theorem norm_restrictVec_T_wPost {Dprior : Matrix (Fin N) (Fin N) 𝕜}
    (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜)
    {rs : Fin K → EuclideanSpace 𝕜 (Fin N)} (hrs : LinearIndependent 𝕜 rs)
    {js : Fin K → Fin N} (hjs : Function.Injective js)
    {alphas : Fin K → 𝕜} (hα : ValidMultiHotAlphas Dprior rs js alphas)
    {x wPost : EuclideanSpace 𝕜 (Fin N)}
    (hPost : x = (multiHotMatrix Dprior rs js alphas).toEuclideanLin wPost) :
    ‖restrictVec (Finset.univ.image js) wPost‖ = multiSignalFidelity rs x * ‖x‖ := by
  calc ‖restrictVec (Finset.univ.image js) wPost‖
      = ‖(multiHotMatrix Dprior rs js alphas).toEuclideanLin
          (restrictVec (Finset.univ.image js) wPost)‖ :=
        (norm_toEuclideanLin_of_mem_unitaryGroup
          (multiHotMatrix_mem_unitaryGroup hD rs js alphas) _).symm
    _ = ‖(refProjMatrix rs).toEuclideanLin x‖ := by
        rw [refProjMatrix_toEuclideanLin_eq_restrictVec hD hrs hjs hα hPost]
    _ = multiSignalFidelity rs x * ‖x‖ := by
        rw [multiSignalFidelity_def]
        by_cases hx : x = 0
        · subst hx; simp
        · rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)]

/-- `multiSignalFidelity rs x` is always nonnegative. -/
theorem multiSignalFidelity_nonneg (rs : Fin K → EuclideanSpace 𝕜 (Fin N))
    (x : EuclideanSpace 𝕜 (Fin N)) : 0 ≤ multiSignalFidelity rs x := by
  rw [multiSignalFidelity_def]; exact div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- When `rs` is linearly independent, `multiSignalFidelity rs x ≤ 1`. -/
theorem multiSignalFidelity_le_one {rs : Fin K → EuclideanSpace 𝕜 (Fin N)}
    (hrs : LinearIndependent 𝕜 rs) (x : EuclideanSpace 𝕜 (Fin N)) :
    multiSignalFidelity rs x ≤ 1 := by
  rw [multiSignalFidelity_def]
  by_cases hx : x = 0
  · subst hx; simp
  · let p := (refProjMatrix rs).toEuclideanLin x
    have hp_span : p ∈ Submodule.span 𝕜 (Set.range rs) := by
      have hp_eq : p = ∑ k : Fin K,
          ((((refMatrix rs)ᴴ * refMatrix rs)⁻¹ *ᵥ ((refMatrix rs)ᴴ *ᵥ x.ofLp)) k) • rs k := by
        rw [← refMatrix_mulVec_toLp]; dsimp [p]; rw [refProjMatrix_def]; ext i
        simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hp_eq]
      exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    have horth_i : ∀ i : Fin K, @inner 𝕜 _ _ (rs i) (x - p) = 0 := fun i ↦ by
      have hRx : (refMatrix rs)ᴴ *ᵥ p.ofLp = (refMatrix rs)ᴴ *ᵥ x.ofLp := by
        rw [show p.ofLp = refProjMatrix rs *ᵥ x.ofLp by simp [p], Matrix.mulVec_mulVec,
          conjTranspose_refMatrix_mul_refProjMatrix hrs]
      have hdiff : (refMatrix rs)ᴴ *ᵥ (x - p).ofLp = 0 := by
        rw [WithLp.ofLp_sub, Matrix.mulVec_sub, hRx, sub_self]
      rw [PiLp.inner_apply]
      simpa [Matrix.mulVec, dotProduct, RCLike.inner_apply, refMatrix_apply, mul_comm] using
        congrFun hdiff i
    have horth : @inner 𝕜 _ _ p (x - p) = 0 := by
      rw [Submodule.mem_span_range_iff_exists_fun] at hp_span; rcases hp_span with ⟨c, hc⟩
      have h0 : @inner 𝕜 _ _ (∑ i, c i • rs i) (x - p) = 0 := by
        rw [sum_inner]
        exact Finset.sum_eq_zero fun i _ ↦ by rw [inner_smul_left, horth_i i, mul_zero]
      rwa [hc] at h0
    have hpyth : ‖x‖ ^ 2 = ‖p‖ ^ 2 + ‖x - p‖ ^ 2 := by
      have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero p (x - p) horth
      simp only [← sq, add_sub_cancel] at h; exact h
    exact div_le_one_of_le₀ (by nlinarith [sq_nonneg ‖x - p‖, norm_nonneg p, norm_nonneg x])
      (norm_nonneg x)

/-! ### 2. Theorem 7: Energy Concentration, $\ell_0$, and $\ell_1$ -/

private lemma multiHot_prior_post_energy {Dprior : Matrix (Fin N) (Fin N) 𝕜}
    (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜) {rs : Fin K → EuclideanSpace 𝕜 (Fin N)}
    (hrs : LinearIndependent 𝕜 rs) {js : Fin K → Fin N} (hjs : Function.Injective js)
    {alphas : Fin K → 𝕜} (hα : ValidMultiHotAlphas Dprior rs js alphas)
    {x wPrior wPost : EuclideanSpace 𝕜 (Fin N)} (hPrior : x = Dprior.toEuclideanLin wPrior)
    (hPost : x = (multiHotMatrix Dprior rs js alphas).toEuclideanLin wPost) (hx : x ≠ 0) :
    wPrior ≠ 0 ∧ ‖wPost‖ = ‖wPrior‖ ∧
      ∑ i ∈ Finset.univ.image js, ‖wPost.ofLp i‖ ^ 2 =
        (multiSignalFidelity rs x * ‖wPrior‖) ^ 2 := by
  have hwNe : wPrior ≠ 0 := fun h0 ↦ hx (by rw [hPrior, h0, map_zero])
  have hxNorm : ‖x‖ = ‖wPrior‖ := by
    rw [hPrior]; exact norm_toEuclideanLin_of_mem_unitaryGroup hD wPrior
  have hwNorm : ‖wPost‖ = ‖wPrior‖ := by
    rw [← hxNorm, hPost]
    exact (norm_toEuclideanLin_of_mem_unitaryGroup
      (multiHotMatrix_mem_unitaryGroup hD rs js alphas) wPost).symm
  have hSumS : ∑ i ∈ Finset.univ.image js, ‖wPost.ofLp i‖ ^ 2 =
      (multiSignalFidelity rs x * ‖wPrior‖) ^ 2 := by
    rw [← norm_sq_restrictVec, norm_restrictVec_T_wPost hD hrs hjs hα hPost, hxNorm]
  exact ⟨hwNe, hwNorm, hSumS⟩

private lemma kEnergyConc_le_of_subset_energy {k0 : ℕ} {S : Finset (Fin N)} (hS : S.card = k0)
    {wPrior wPost : EuclideanSpace 𝕜 (Fin N)} (hwNorm : ‖wPost‖ = ‖wPrior‖) (hwNe : wPrior ≠ 0)
    {ρ : ℝ} (hSumS : ∑ i ∈ S, ‖wPost.ofLp i‖ ^ 2 = (ρ * ‖wPrior‖) ^ 2)
    (hFid : Real.sqrt (kEnergyConc k0 wPrior) ≤ ρ) :
    kEnergyConc k0 wPrior ≤ kEnergyConc k0 wPost := by
  have hwPos : 0 < ‖wPrior‖ := norm_pos_iff.mpr hwNe
  have hle : (∑ i ∈ S, ‖wPost.ofLp i‖ ^ 2) / ‖wPost‖ ^ 2 ≤ kEnergyConc k0 wPost :=
    div_sum_sq_le_kEnergyConc hS
  rw [hSumS, hwNorm, mul_pow, mul_div_cancel_right₀ _ (pow_ne_zero 2 hwPos.ne')] at hle
  have hprior : kEnergyConc k0 wPrior ≤ (Real.sqrt (kEnergyConc k0 wPrior)) ^ 2 := by
    rcases le_or_gt 0 (kEnergyConc k0 wPrior) with h0 | h0
    · rw [Real.sq_sqrt h0]
    · linarith [sq_nonneg (Real.sqrt (kEnergyConc k0 wPrior))]
  exact hprior.trans
    ((sq_le_sq' (by linarith [Real.sqrt_nonneg (kEnergyConc k0 wPrior)]) hFid).trans hle)

/-- $K$-energy concentration specificity bound for multi-reference HOT: if
`√(γ_K(wPrior)) ≤ multiSignalFidelity rs x`, then `γ_K(wPrior) ≤ γ_K(wPost)`. -/
theorem theorem_specificity1_a {Dprior : Matrix (Fin N) (Fin N) 𝕜}
    (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜)
    {rs : Fin K → EuclideanSpace 𝕜 (Fin N)} (hrs : LinearIndependent 𝕜 rs)
    {js : Fin K → Fin N} (hjs : Function.Injective js)
    {alphas : Fin K → 𝕜} (hα : ValidMultiHotAlphas Dprior rs js alphas)
    {x wPrior wPost : EuclideanSpace 𝕜 (Fin N)} (hPrior : x = Dprior.toEuclideanLin wPrior)
    (hPost : x = (multiHotMatrix Dprior rs js alphas).toEuclideanLin wPost) (hx : x ≠ 0)
    (hFid : Real.sqrt (kEnergyConc K wPrior) ≤ multiSignalFidelity rs x) :
    kEnergyConc K wPrior ≤ kEnergyConc K wPost := by
  obtain ⟨hwNe, hwNorm, hSumS⟩ := multiHot_prior_post_energy hD hrs hjs hα hPrior hPost hx
  exact kEnergyConc_le_of_subset_energy
    (by simpa using Finset.card_image_of_injective Finset.univ hjs)
    hwNorm hwNe hSumS hFid

private lemma multiHotState_supp_in_wPrior {Dprior : Matrix (Fin N) (Fin N) 𝕜}
    (rs : Fin K → EuclideanSpace 𝕜 (Fin N)) (js : Fin K → Fin N) (alphas : Fin K → 𝕜)
    {wPrior : EuclideanSpace 𝕜 (Fin N)}
    (hSupp : ∀ i : Fin K, vecSupp (Dpriorᴴ.toEuclideanLin (rs i)) ⊆ vecSupp wPrior)
    (hInner : ∀ i : Fin K, @inner 𝕜 _ _ (rs i) (colVec Dprior (js i)) ≠ 0) :
    ∀ n : ℕ,
      (∀ i : Fin K, vecSupp ((multiHotState Dprior rs js alphas n).toEuclideanLin
        (Dpriorᴴ.toEuclideanLin (rs i))) ⊆ vecSupp wPrior) ∧
      vecSupp ((multiHotState Dprior rs js alphas n).toEuclideanLin wPrior) ⊆ vecSupp wPrior
  | 0 => by
    rw [multiHotState_zero]
    exact ⟨fun i ↦ by rw [toEuclideanLin_one]; exact hSupp i, by rw [toEuclideanLin_one]⟩
  | n + 1 => by
    have ih := multiHotState_supp_in_wPrior rs js alphas hSupp hInner n
    by_cases hn : n < K
    · have hk_js : js ⟨n, hn⟩ ∈ vecSupp wPrior := by
        refine hSupp ⟨n, hn⟩ ?_; rw [mem_vecSupp]
        have hinn := hInner ⟨n, hn⟩
        rwa [colVec_eq_toEuclideanLin_stdBasis, ← toEuclideanLin_conjTranspose_inner_left,
          inner_stdBasis_right, star_ne_zero] at hinn
      have hu_supp : vecSupp (multiHotVec Dprior rs js alphas ⟨n, hn⟩) ⊆ vecSupp wPrior := by
        rw [multiHotVec_def]
        refine (vecSupp_restrictVec_self _ _).trans
          ((vecSupp_sub_subset _ _).trans (Finset.union_subset (ih.1 ⟨n, hn⟩) ?_))
        refine (vecSupp_smul_subset _ _).trans ((vecSupp_stdBasis_subset (𝕜 := 𝕜) _).trans ?_)
        intro x hx; rw [Finset.mem_singleton] at hx; subst hx; exact hk_js
      rw [multiHotState_succ Dprior rs js alphas ⟨n, hn⟩, multiHotFactor_def]
      exact ⟨fun i ↦ by
          rw [toEuclideanLin_mul]; exact householder_vecSupp_subset _ _ hu_supp (ih.1 i),
        by rw [toEuclideanLin_mul]; exact householder_vecSupp_subset _ _ hu_supp ih.2⟩
    · rw [multiHotState_succ_of_ge Dprior rs js alphas (Nat.le_of_not_lt hn)]; exact ih

/-- Support / $\ell_0$-norm specificity bound for multi-reference HOT: if
`supp(Dpriorᴴ r_i) ⊆ supp(wPrior)` and `⟪r_i, Dprior_{j_i}⟫ ≠ 0` for all `i`, then
`‖wPost‖₀ ≤ ‖wPrior‖₀`. -/
theorem theorem_specificity1_b {Dprior : Matrix (Fin N) (Fin N) 𝕜}
    (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜)
    {rs : Fin K → EuclideanSpace 𝕜 (Fin N)} {js : Fin K → Fin N} {alphas : Fin K → 𝕜}
    {x wPrior wPost : EuclideanSpace 𝕜 (Fin N)}
    (hPrior : x = Dprior.toEuclideanLin wPrior)
    (hPost : x = (multiHotMatrix Dprior rs js alphas).toEuclideanLin wPost)
    (hSupp : ∀ i : Fin K, vecSupp (Dpriorᴴ.toEuclideanLin (rs i)) ⊆ vecSupp wPrior)
    (hInner : ∀ i : Fin K, @inner 𝕜 _ _ (rs i) (colVec Dprior (js i)) ≠ 0) :
    l0Norm wPost ≤ l0Norm wPrior := by
  have hDpost := multiHotMatrix_mem_unitaryGroup hD rs js alphas
  have hD_gram : Dpriorᴴ * Dprior = 1 := unitary_conjTranspose_mul_self hD
  have hQ :
      (multiHotMatrix Dprior rs js alphas)ᴴ * Dprior = multiHotState Dprior rs js alphas K := by
    rw [multiHotMatrix_def, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      hD_gram, Matrix.mul_one]
  have hwPost_eq : wPost = (multiHotState Dprior rs js alphas K).toEuclideanLin wPrior := by
    calc wPost = (multiHotMatrix Dprior rs js alphas)ᴴ.toEuclideanLin x :=
          (conjTranspose_toEuclideanLin_toEuclideanLin_of_mem_unitaryGroup
            hDpost wPost).symm.trans (by rw [← hPost])
      _ = ((multiHotMatrix Dprior rs js alphas)ᴴ * Dprior).toEuclideanLin wPrior := by
          rw [hPrior, toEuclideanLin_mul]
      _ = (multiHotState Dprior rs js alphas K).toEuclideanLin wPrior := by rw [hQ]
  refine l0Norm_le_of_vecSupp_subset ?_
  rw [hwPost_eq]; exact (multiHotState_supp_in_wPrior rs js alphas hSupp hInner K).2

private lemma quad_root_factor_eq {k0 : ℕ} (hkN : k0 ≤ N) (d ρ : ℝ) (hd_le : d ^ 2 ≤ N) :
    let M : ℝ := ((N - k0 : ℕ) : ℝ)
    let Δ := Real.sqrt (M * (N - d ^ 2))
    (N : ℝ) * ((N : ℝ) * ρ ^ 2 - 2 * d * Real.sqrt k0 * ρ + (d ^ 2 - N + k0)) =
      ((N : ℝ) * ρ - (Real.sqrt k0 * d + Δ)) * ((N : ℝ) * ρ - (Real.sqrt k0 * d - Δ)) := by
  intro M Δ
  have hM : M = (N : ℝ) - k0 := by dsimp [M]; rw [Nat.cast_sub hkN]
  have hK : (Real.sqrt k0) ^ 2 = k0 := Real.sq_sqrt (Nat.cast_nonneg k0)
  have hΔ : Δ ^ 2 = M * ((N : ℝ) - d ^ 2) :=
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  calc (N : ℝ) * ((N : ℝ) * ρ ^ 2 - 2 * d * Real.sqrt k0 * ρ + (d ^ 2 - N + k0))
      = ((N : ℝ) * ρ - Real.sqrt k0 * d) ^ 2 -
          ((Real.sqrt k0 * d) ^ 2 - (N : ℝ) * (d ^ 2 - N + k0)) := by ring
    _ = ((N : ℝ) * ρ - Real.sqrt k0 * d) ^ 2 - Δ ^ 2 := by rw [mul_pow, hK, hΔ, hM]; ring
    _ = ((N : ℝ) * ρ - (Real.sqrt k0 * d + Δ)) * ((N : ℝ) * ρ - (Real.sqrt k0 * d - Δ)) := by ring

private lemma l1Norm_le_of_subset_energy {k0 : ℕ} (hkN : k0 ≤ N)
    {S : Finset (Fin N)} (hS : S.card = k0) {wPrior wPost : EuclideanSpace 𝕜 (Fin N)}
    (hwNorm : ‖wPost‖ = ‖wPrior‖) (hwNe : wPrior ≠ 0) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hSumS : ∑ i ∈ S, ‖wPost.ofLp i‖ ^ 2 = (ρ * ‖wPrior‖) ^ 2)
    (hOddK : Real.sqrt k0 ≤ priorSparsityOdd wPrior)
    (hQuad : 0 ≤ (N : ℝ) * ρ ^ 2 - 2 * priorSparsityOdd wPrior * Real.sqrt k0 * ρ +
      (priorSparsityOdd wPrior ^ 2 - N + k0)) :
    l1Norm wPost ≤ l1Norm wPrior := by
  set d := priorSparsityOdd wPrior; set M : ℝ := ((N - k0 : ℕ) : ℝ)
  have hSc : Sᶜ.card = N - k0 := by rw [Finset.card_compl, Fintype.card_fin, hS]
  have hSumSc : ∑ i ∈ Sᶜ, ‖wPost.ofLp i‖ ^ 2 = (1 - ρ ^ 2) * ‖wPrior‖ ^ 2 := by
    have hsplit : (∑ i ∈ S, ‖wPost.ofLp i‖ ^ 2) + (∑ i ∈ Sᶜ, ‖wPost.ofLp i‖ ^ 2) = ‖wPost‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_add_sum_compl]
    rw [hSumS, hwNorm] at hsplit; linarith
  have h1_sub : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  have hl1_S : ∑ i ∈ S, ‖wPost.ofLp i‖ ≤ Real.sqrt k0 * ρ * ‖wPrior‖ := by
    have h := l1Norm_subset_le_sqrt_card_mul_norm S wPost
    rw [hS, hSumS, Real.sqrt_sq (mul_nonneg hρ0 (norm_nonneg wPrior))] at h; linarith
  have hl1_Sc : ∑ i ∈ Sᶜ, ‖wPost.ofLp i‖ ≤ Real.sqrt (M * (1 - ρ ^ 2)) * ‖wPrior‖ := by
    have h := l1Norm_subset_le_sqrt_card_mul_norm Sᶜ wPost
    rwa [hSc, hSumSc, Real.sqrt_mul h1_sub, Real.sqrt_sq (norm_nonneg wPrior), ← mul_assoc,
      ← Real.sqrt_mul (Nat.cast_nonneg (N - k0))] at h
  have hl1_bound : l1Norm wPost ≤ (Real.sqrt k0 * ρ + Real.sqrt (M * (1 - ρ ^ 2))) * ‖wPrior‖ := by
    rw [l1Norm_def, ← Finset.sum_add_sum_compl S (fun i ↦ ‖wPost.ofLp i‖)]; linarith
  have hrhs_nn : 0 ≤ d - Real.sqrt k0 * ρ := by
    have h1 := mul_le_mul_of_nonneg_left hρ1 (Real.sqrt_nonneg (k0 : ℝ)); linarith
  have hsqrt_le : Real.sqrt (M * (1 - ρ ^ 2)) ≤ d - Real.sqrt k0 * ρ := by
    rw [Real.sqrt_le_left hrhs_nn, show M = (N : ℝ) - k0 by dsimp [M]; rw [Nat.cast_sub hkN]]
    have hKsq : (Real.sqrt k0) ^ 2 = k0 := Real.sq_sqrt (Nat.cast_nonneg k0)
    have h1 : (d - Real.sqrt k0 * ρ) ^ 2 - ((N : ℝ) - k0) * (1 - ρ ^ 2) =
        (N : ℝ) * ρ ^ 2 - 2 * d * Real.sqrt k0 * ρ + (d ^ 2 - N + k0) := by
      calc (d - Real.sqrt k0 * ρ) ^ 2 - ((N : ℝ) - k0) * (1 - ρ ^ 2)
          = d ^ 2 - 2 * d * Real.sqrt k0 * ρ + (Real.sqrt k0) ^ 2 * ρ ^ 2 -
              ((N : ℝ) - k0) * (1 - ρ ^ 2) := by ring
        _ = (N : ℝ) * ρ ^ 2 - 2 * d * Real.sqrt k0 * ρ + (d ^ 2 - N + k0) := by rw [hKsq]; ring
    linarith
  have hwPos : 0 < ‖wPrior‖ := norm_pos_iff.mpr hwNe
  calc l1Norm wPost ≤ (Real.sqrt k0 * ρ + Real.sqrt (M * (1 - ρ ^ 2))) * ‖wPrior‖ := hl1_bound
    _ ≤ d * ‖wPrior‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg wPrior)
    _ = l1Norm wPrior := by
        rw [show d = l1Norm wPrior / ‖wPrior‖ from priorSparsityOdd_def wPrior,
          div_mul_cancel₀ _ hwPos.ne']

private lemma l1Norm_le_case_c {k0 : ℕ} (hN : 0 < N) (hkN : k0 ≤ N)
    {S : Finset (Fin N)} (hS : S.card = k0) {wPrior wPost : EuclideanSpace 𝕜 (Fin N)}
    (hwNorm : ‖wPost‖ = ‖wPrior‖) (hwNe : wPrior ≠ 0) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hSumS : ∑ i ∈ S, ‖wPost.ofLp i‖ ^ 2 = (ρ * ‖wPrior‖) ^ 2)
    (hOddK : Real.sqrt k0 ≤ priorSparsityOdd wPrior)
    (hCond :
      (priorSparsityOdd wPrior ≤ Real.sqrt ((N - k0 : ℕ) : ℝ) ∧
        (Real.sqrt k0 * priorSparsityOdd wPrior +
          Real.sqrt (((N - k0 : ℕ) : ℝ) * (N - priorSparsityOdd wPrior ^ 2))) / N ≤ ρ) ∨
      (Real.sqrt ((N - k0 : ℕ) : ℝ) ≤ priorSparsityOdd wPrior ∧
        ((Real.sqrt k0 * priorSparsityOdd wPrior +
            Real.sqrt (((N - k0 : ℕ) : ℝ) * (N - priorSparsityOdd wPrior ^ 2))) / N ≤ ρ ∨
          ρ ≤ (Real.sqrt k0 * priorSparsityOdd wPrior -
            Real.sqrt (((N - k0 : ℕ) : ℝ) * (N - priorSparsityOdd wPrior ^ 2))) / N))) :
    l1Norm wPost ≤ l1Norm wPrior := by
  set d := priorSparsityOdd wPrior; set M : ℝ := ((N - k0 : ℕ) : ℝ)
  have hd_nn : 0 ≤ d := by
    dsimp [d]; rw [priorSparsityOdd_def]
    exact div_nonneg (l1Norm_nonneg wPrior) (norm_nonneg wPrior)
  have hd_le : d ^ 2 ≤ N := priorSparsityOdd_sq_le_card wPrior hwNe
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hM_eq : M = (N : ℝ) - k0 := by dsimp [M]; rw [Nat.cast_sub hkN]
  have hΔ_nn : 0 ≤ Real.sqrt (M * (N - d ^ 2)) := Real.sqrt_nonneg _
  have hquad : 0 ≤ (N : ℝ) * ρ ^ 2 - 2 * d * Real.sqrt k0 * ρ + (d ^ 2 - N + k0) := by
    refine nonneg_of_mul_nonneg_right ?_ hN_pos
    rw [quad_root_factor_eq hkN d ρ hd_le]
    rcases hCond with ⟨hUpper, hFid⟩ | ⟨hLower, hFid⟩
    · have hd_sq : d ^ 2 ≤ M :=
        (pow_le_pow_left₀ hd_nn hUpper 2).trans_eq (Real.sq_sqrt (Nat.cast_nonneg _))
      have hprod : (Real.sqrt k0 * d) ^ 2 ≤ M * (N - d ^ 2) := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k0), hM_eq]; rw [hM_eq] at hd_sq; nlinarith
      have hΔ_ge : Real.sqrt k0 * d ≤ Real.sqrt (M * (N - d ^ 2)) :=
        (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg k0) hd_nn)).symm.trans_le
          (Real.sqrt_le_sqrt hprod)
      have h1 : 0 ≤ (N : ℝ) * ρ - (Real.sqrt k0 * d + Real.sqrt (M * (N - d ^ 2))) := by
        have h' := (div_le_iff₀ hN_pos).mp hFid; linarith
      exact mul_nonneg h1 (by linarith)
    · have hM_le : M ≤ d ^ 2 :=
        (Real.sq_sqrt (Nat.cast_nonneg _)).symm.trans_le
          (pow_le_pow_left₀ (Real.sqrt_nonneg _) hLower 2)
      have hprod : M * (N - d ^ 2) ≤ (Real.sqrt k0 * d) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k0), hM_eq]; rw [hM_eq] at hM_le; nlinarith
      have hΔ_le : Real.sqrt (M * (N - d ^ 2)) ≤ Real.sqrt k0 * d :=
        (Real.sqrt_le_sqrt hprod).trans_eq (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg k0) hd_nn))
      rcases hFid with hU | hL
      · have h1 : 0 ≤ (N : ℝ) * ρ - (Real.sqrt k0 * d + Real.sqrt (M * (N - d ^ 2))) := by
          have h' := (div_le_iff₀ hN_pos).mp hU; linarith
        exact mul_nonneg h1 (by linarith)
      · have h2 : (N : ℝ) * ρ - (Real.sqrt k0 * d - Real.sqrt (M * (N - d ^ 2))) ≤ 0 := by
          have h' := (le_div_iff₀ hN_pos).mp hL; linarith
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) h2
  exact l1Norm_le_of_subset_energy hkN hS hwNorm hwNe hρ0 hρ1 hSumS hOddK hquad

/-- $\ell_1$-norm specificity bound for multi-reference HOT in regime (i): when
`√K ≤ odd ≤ √(N - K)` and `ρ ≥ ρ_+`, `‖wPost‖₁ ≤ ‖wPrior‖₁`. -/
theorem theorem_specificity1_c_i (hN : 0 < N) (hKN : K ≤ N)
    {Dprior : Matrix (Fin N) (Fin N) 𝕜} (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜)
    {rs : Fin K → EuclideanSpace 𝕜 (Fin N)} (hrs : LinearIndependent 𝕜 rs)
    {js : Fin K → Fin N} (hjs : Function.Injective js)
    {alphas : Fin K → 𝕜} (hα : ValidMultiHotAlphas Dprior rs js alphas)
    {x wPrior wPost : EuclideanSpace 𝕜 (Fin N)} (hPrior : x = Dprior.toEuclideanLin wPrior)
    (hPost : x = (multiHotMatrix Dprior rs js alphas).toEuclideanLin wPost) (hx : x ≠ 0)
    (hOddK : Real.sqrt K ≤ priorSparsityOdd wPrior)
    (hOddUpper : priorSparsityOdd wPrior ≤ Real.sqrt ((N - K : ℕ) : ℝ))
    (hFid : (Real.sqrt K * priorSparsityOdd wPrior +
        Real.sqrt (((N - K : ℕ) : ℝ) * (N - priorSparsityOdd wPrior ^ 2))) / N ≤
      multiSignalFidelity rs x) : l1Norm wPost ≤ l1Norm wPrior := by
  obtain ⟨hwNe, hwNorm, hSumS⟩ := multiHot_prior_post_energy hD hrs hjs hα hPrior hPost hx
  exact l1Norm_le_case_c hN hKN (by simpa using Finset.card_image_of_injective Finset.univ hjs)
    hwNorm hwNe (multiSignalFidelity_nonneg rs x) (multiSignalFidelity_le_one hrs x)
    hSumS hOddK (Or.inl ⟨hOddUpper, hFid⟩)

/-- $\ell_1$-norm specificity bound for multi-reference HOT in regime (ii): when
`√(N - K) ≤ odd ≤ √N` and `ρ ≥ ρ_+` or `ρ ≤ ρ_-`, `‖wPost‖₁ ≤ ‖wPrior‖₁`. -/
theorem theorem_specificity1_c_ii (hN : 0 < N) (hKN : K ≤ N)
    {Dprior : Matrix (Fin N) (Fin N) 𝕜} (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜)
    {rs : Fin K → EuclideanSpace 𝕜 (Fin N)} (hrs : LinearIndependent 𝕜 rs)
    {js : Fin K → Fin N} (hjs : Function.Injective js)
    {alphas : Fin K → 𝕜} (hα : ValidMultiHotAlphas Dprior rs js alphas)
    {x wPrior wPost : EuclideanSpace 𝕜 (Fin N)} (hPrior : x = Dprior.toEuclideanLin wPrior)
    (hPost : x = (multiHotMatrix Dprior rs js alphas).toEuclideanLin wPost) (hx : x ≠ 0)
    (hOddK : Real.sqrt K ≤ priorSparsityOdd wPrior)
    (hOddLower : Real.sqrt ((N - K : ℕ) : ℝ) ≤ priorSparsityOdd wPrior)
    (hFid : (Real.sqrt K * priorSparsityOdd wPrior +
          Real.sqrt (((N - K : ℕ) : ℝ) * (N - priorSparsityOdd wPrior ^ 2))) / N ≤
        multiSignalFidelity rs x ∨
      multiSignalFidelity rs x ≤ (Real.sqrt K * priorSparsityOdd wPrior -
          Real.sqrt (((N - K : ℕ) : ℝ) * (N - priorSparsityOdd wPrior ^ 2))) / N) :
    l1Norm wPost ≤ l1Norm wPrior := by
  obtain ⟨hwNe, hwNorm, hSumS⟩ := multiHot_prior_post_energy hD hrs hjs hα hPrior hPost hx
  exact l1Norm_le_case_c hN hKN (by simpa using Finset.card_image_of_injective Finset.univ hjs)
    hwNorm hwNe (multiSignalFidelity_nonneg rs x) (multiSignalFidelity_le_one hrs x)
    hSumS hOddK (Or.inr ⟨hOddLower, hFid⟩)

/-! ### 3. Remarks 14, 15, and 16 -/

/-- Counterexample refuting the individual-reference claim for multi-HOT: for `N = 3, K = 2`,
`rs 1` satisfies the single-reference specificity conditions (both energy-concentration and
$\ell_1$ regime (i)), yet both `energyConc` and `l1Norm` strictly worsen in the posterior
domain. -/
theorem counterexample_remark14_individual_ref :
    let Dprior : Matrix (Fin 3) (Fin 3) ℂ := 1
    let rs : Fin 2 → EuclideanSpace ℂ (Fin 3) :=
      ![((1 / Real.sqrt 2 : ℝ) : ℂ) • (stdBasis 0 + stdBasis 1), stdBasis 0]
    let js : Fin 2 → Fin 3 := ![0, 1]
    let alphas := canonicalMultiHotAlphas Dprior rs js
    let Dpost := multiHotMatrix Dprior rs js alphas
    let x : EuclideanSpace ℂ (Fin 3) := stdBasis 0
    let wPrior : EuclideanSpace ℂ (Fin 3) := stdBasis 0
    let wPost : EuclideanSpace ℂ (Fin 3) := Dpostᴴ.toEuclideanLin x
    LinearIndependent ℂ rs ∧ Function.Injective js ∧ ValidMultiHotAlphas Dprior rs js alphas ∧
      x = Dprior.toEuclideanLin wPrior ∧ x = Dpost.toEuclideanLin wPost ∧
      Real.sqrt (energyConc wPrior) ≤ signalCorrelation (rs 1) x ∧
      (1 ≤ priorSparsityOdd wPrior ∧ priorSparsityOdd wPrior ≤ Real.sqrt 2 ∧
        (priorSparsityOdd wPrior + Real.sqrt (2 * (3 - priorSparsityOdd wPrior ^ 2))) / 3 ≤
          signalCorrelation (rs 1) x) ∧
      energyConc wPost < energyConc wPrior ∧ l1Norm wPrior < l1Norm wPost := by
  classical
  let Dprior : Matrix (Fin 3) (Fin 3) ℂ := 1
  let s : ℝ := 1 / Real.sqrt 2
  let rs : Fin 2 → EuclideanSpace ℂ (Fin 3) := ![(s : ℂ) • (stdBasis 0 + stdBasis 1), stdBasis 0]
  let js : Fin 2 → Fin 3 := ![0, 1]
  let alphas := canonicalMultiHotAlphas Dprior rs js
  let Dpost := multiHotMatrix Dprior rs js alphas
  let x : EuclideanSpace ℂ (Fin 3) := stdBasis 0
  let wPrior : EuclideanSpace ℂ (Fin 3) := stdBasis 0
  let wPost : EuclideanSpace ℂ (Fin 3) := Dpostᴴ.toEuclideanLin x
  have hs_pos : 0 < s := by positivity
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hs_sq : s ^ 2 = 1 / 2 := by dsimp [s]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hrs_indep : LinearIndependent ℂ rs := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have h0 : (∑ j : Fin 2, c j • rs j).ofLp 0 = 0 := by rw [hc]; rfl
    have h1 : (∑ j : Fin 2, c j • rs j).ofLp 1 = 0 := by rw [hc]; rfl
    simp only [Fin.sum_univ_two, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, rs, Matrix.cons_val_zero, Matrix.cons_val_one, stdBasis_apply] at h0 h1
    have hc0 : c 0 = 0 := (mul_eq_zero.mp (by simpa using h1)).resolve_right hs_ne
    have hc1 : c 1 = 0 := by simpa [hc0] using h0
    fin_cases i <;> assumption
  have hjs_inj : Function.Injective js := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [js]
  have hα := validMultiHotAlphas_canonical Dprior rs js
  have hDpost_unit := multiHotMatrix_mem_unitaryGroup (Submonoid.one_mem _) rs js alphas
  have hrs0_norm : ‖rs 0‖ = 1 := by
    have hsq : ‖rs 0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, rs, Matrix.cons_val_zero, WithLp.ofLp_smul, WithLp.ofLp_add,
        Pi.smul_apply, Pi.add_apply, stdBasis_apply, smul_eq_mul]
      norm_num [Complex.norm_of_nonneg hs_pos.le]; nlinarith [hs_sq]
    nlinarith [norm_nonneg (rs 0)]
  have hphase_s : Matrix.householderPhase (s : ℂ) = 1 := by
    simp [Matrix.householderPhase_def, hs_ne, abs_of_pos hs_pos]
  have hα0 : alphas 0 = 1 := by
    have hrem : remIndexSet js 0 = Finset.univ := by ext j; simp [mem_remIndexSet]
    have hz0 : (multiHotState Dprior rs js alphas 0).toEuclideanLin
        (Dpriorᴴ.toEuclideanLin (rs 0)) = rs 0 := by
      rw [multiHotState_zero, toEuclideanLin_one, conjTranspose_one, toEuclideanLin_one]
    have hres0 : restrictVec (remIndexSet js 0) (rs 0) = rs 0 := by ext j; simp [hrem]
    have hv : (rs 0).ofLp (js 0) = (s : ℂ) := by simp [rs, js, stdBasis_apply]
    dsimp only [alphas]
    rw [canonicalMultiHotAlphas_apply, show (0 : Fin 2).1 = 0 from rfl, hz0, hv, hphase_s,
      one_mul, hres0, hrs0_norm]; norm_num
  have hH1_e0 : (multiHotFactor Dprior rs js alphas 0).toEuclideanLin (stdBasis 0) = rs 0 := by
    have hstep := multiHotState_step_target hjs_inj hα (0 : Fin 2)
    have hprev0 : prevIndexSet js 0 = ∅ := by ext j; simp [mem_prevIndexSet]
    have hres0 : restrictVec (prevIndexSet js 0)
        ((multiHotState Dprior rs js alphas 0).toEuclideanLin (Dpriorᴴ.toEuclideanLin (rs 0))) =
        0 := by ext j; simp [hprev0]
    rw [multiHotState_succ Dprior rs js alphas (0 : Fin 2), show (0 : Fin 2).1 = 0 from rfl,
      hres0, zero_add, show canonicalMultiHotAlphas Dprior rs js 0 = 1 from hα0, one_smul,
      multiHotState_zero, toEuclideanLin_mul, toEuclideanLin_one, conjTranspose_one,
      toEuclideanLin_one] at hstep
    have hH1_rs0 : (multiHotFactor Dprior rs js alphas 0).toEuclideanLin (rs 0) = stdBasis 0 := by
      simpa [Dprior, js] using hstep
    calc (multiHotFactor Dprior rs js alphas 0).toEuclideanLin (stdBasis 0)
        = (multiHotFactor Dprior rs js alphas 0)ᴴ.toEuclideanLin
            ((multiHotFactor Dprior rs js alphas 0).toEuclideanLin (rs 0)) := by
            rw [hH1_rs0, (isHermitian_multiHotFactor Dprior rs js alphas 0).eq]
      _ = rs 0 := conjTranspose_toEuclideanLin_toEuclideanLin_of_mem_unitaryGroup
            (multiHotFactor_mem_unitaryGroup Dprior rs js alphas 0) (rs 0)
  have hQ1 : multiHotState Dprior rs js alphas 1 = multiHotFactor Dprior rs js alphas 0 := by
    simpa [show (0 : Fin 2).1 = 0 from rfl, multiHotState_zero, Matrix.mul_one] using
      multiHotState_succ Dprior rs js alphas (0 : Fin 2)
  have hz1 : (multiHotState Dprior rs js alphas 1).toEuclideanLin
      (Dpriorᴴ.toEuclideanLin (rs 1)) = rs 0 := by
    rw [hQ1, conjTranspose_one, toEuclideanLin_one]; simpa [Dprior, rs] using hH1_e0
  have hrem1 : remIndexSet js 1 = ({0} : Finset (Fin 3))ᶜ := by
    ext j; simp only [mem_remIndexSet, Finset.mem_compl, Finset.mem_singleton]
    refine ⟨fun h hj ↦ h 0 (by decide) (by simpa [js] using hj.symm), fun h m hm hEq ↦ ?_⟩
    have hm0 : m = 0 := Fin.ext (Nat.lt_one_iff.mp hm)
    subst hm0; exact h (by simpa [js] using hEq.symm)
  have hres1 : restrictVec (remIndexSet js 1) (rs 0) = (s : ℂ) • stdBasis 1 := by
    ext j; fin_cases j <;> simp [hrem1, rs]
  have hα1 : alphas 1 = (s : ℂ) := by
    have hv : (rs 0).ofLp (js 1) = (s : ℂ) := by simp [rs, js, stdBasis_apply]
    dsimp only [alphas]
    rw [canonicalMultiHotAlphas_apply, show (1 : Fin 2).1 = 1 from rfl, hz1, hv, hphase_s,
      one_mul, hres1, norm_smul, norm_stdBasis, mul_one, Complex.norm_of_nonneg hs_pos.le]; rfl
  have hwPost_eq : wPost = rs 0 := by
    have hu1 : multiHotVec Dprior rs js alphas 1 = 0 := by
      rw [multiHotVec_def, show (1 : Fin 2).1 = 1 from rfl, hz1, hα1]
      ext j; fin_cases j <;> simp [hrem1, rs, js]
    have hF1 : multiHotFactor Dprior rs js alphas 1 = 1 := by
      rw [multiHotFactor_def, hu1, Matrix.householder_zero]
    have hQ2 : multiHotState Dprior rs js alphas 2 = multiHotFactor Dprior rs js alphas 0 := by
      have hs2 := multiHotState_succ Dprior rs js alphas (1 : Fin 2)
      rw [show (1 : Fin 2).1 = 1 from rfl] at hs2; rw [hs2, hF1, Matrix.one_mul, hQ1]
    have hDpost_adj : Dpostᴴ = multiHotFactor Dprior rs js alphas 0 := by
      dsimp [Dpost]; rw [multiHotMatrix_def, conjTranspose_mul, conjTranspose_conjTranspose, hQ2]
      simp [Dprior]
    dsimp [wPost, x]; rw [hDpost_adj, hH1_e0]
  have hec_prior : energyConc wPrior = 1 := by
    rw [energyConc_eq (by decide)]
    have hsup : Finset.univ.sup' ⟨(0 : Fin 3), Finset.mem_univ _⟩
        (fun i : Fin 3 ↦ ‖wPrior.ofLp i‖ ^ 2) = 1 :=
      le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> simp [wPrior])
        ((by simp [wPrior] : (1 : ℝ) ≤ ‖wPrior.ofLp 0‖ ^ 2).trans
          (Finset.le_sup' (fun i : Fin 3 ↦ ‖wPrior.ofLp i‖ ^ 2) (Finset.mem_univ 0)))
    rw [hsup]; simp [wPrior]
  have hec_post : energyConc wPost = 1 / 2 := by
    rw [energyConc_eq (by decide), hwPost_eq, hrs0_norm]
    have hsup : Finset.univ.sup' ⟨(0 : Fin 3), Finset.mem_univ _⟩
        (fun i : Fin 3 ↦ ‖(rs 0).ofLp i‖ ^ 2) = 1 / 2 :=
      le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> simp [rs, hs_sq])
        ((by simp [rs, hs_sq] : (1 / 2 : ℝ) ≤ ‖(rs 0).ofLp 0‖ ^ 2).trans
          (Finset.le_sup' (fun i : Fin 3 ↦ ‖(rs 0).ofLp i‖ ^ 2) (Finset.mem_univ 0)))
    rw [hsup]; norm_num
  have hl1_prior : l1Norm wPrior = 1 := by
    rw [l1Norm_def, Fin.sum_univ_three]; simp [wPrior]
  have hodd_prior : priorSparsityOdd wPrior = 1 := by
    rw [priorSparsityOdd_def, hl1_prior]; simp [wPrior]
  have hsig_corr : signalCorrelation (rs 1) x = 1 := by
    rw [signalCorrelation_def]
    have hinn : @inner ℂ _ _ (rs 1) x = 1 := by simp [rs, x]
    rw [hinn]; simp [rs, x]
  have hl1_post : l1Norm wPost = Real.sqrt 2 := by
    rw [l1Norm_def, hwPost_eq, Fin.sum_univ_three]
    have h0 : ‖(rs 0).ofLp 0‖ = s := by simp [rs, hs_pos.le]
    have h1 : ‖(rs 0).ofLp 1‖ = s := by simp [rs, hs_pos.le]
    have h2 : ‖(rs 0).ofLp 2‖ = 0 := by simp [rs]
    rw [h0, h1, h2, add_zero]; dsimp [s]
    rw [show 1 / Real.sqrt 2 + 1 / Real.sqrt 2 = 2 / Real.sqrt 2 by ring,
      div_eq_iff (Real.sqrt_pos.mpr (by norm_num)).ne', Real.mul_self_sqrt (by norm_num)]
  refine ⟨hrs_indep, hjs_inj, hα, by simp,
    (toEuclideanLin_conjTranspose_toEuclideanLin_of_mem_unitaryGroup hDpost_unit x).symm,
    ?_, ?_, ?_, ?_⟩
  · rw [hec_prior, Real.sqrt_one, hsig_corr]
  · rw [hodd_prior, hsig_corr]
    refine ⟨le_rfl, (Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (by norm_num))), ?_⟩
    have hsq : Real.sqrt (2 * (3 - (1 : ℝ) ^ 2)) = 2 := by
      rw [show (2 : ℝ) * (3 - 1 ^ 2) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq]; norm_num
  · rw [hec_post, hec_prior]; norm_num
  · rw [hl1_prior, hl1_post]; exact Real.lt_sqrt_of_sq_lt (by norm_num)

private lemma multiHotState_first_ref_target {Dprior : Matrix (Fin N) (Fin N) 𝕜}
    {rs : Fin K → EuclideanSpace 𝕜 (Fin N)} {js : Fin K → Fin N} {alphas : Fin K → 𝕜}
    (hK : 0 < K) (hα : ValidMultiHotAlphas Dprior rs js alphas) :
    ∀ m : ℕ, 1 ≤ m →
      (multiHotState Dprior rs js alphas m).toEuclideanLin (Dpriorᴴ.toEuclideanLin (rs ⟨0, hK⟩)) =
        alphas ⟨0, hK⟩ • stdBasis (js ⟨0, hK⟩)
  | 0, hm => by omega
  | 1, _ => by
    rw [validMultiHotAlphas_iff] at hα
    let k0 : Fin K := ⟨0, hK⟩
    set z := (multiHotState Dprior rs js alphas 0).toEuclideanLin (Dpriorᴴ.toEuclideanLin (rs k0))
    have hz_eq : z = Dpriorᴴ.toEuclideanLin (rs k0) := by
      dsimp only [z]; rw [multiHotState_zero, toEuclideanLin_one]
    have hrem : remIndexSet js 0 = Finset.univ := by ext j; simp [mem_remIndexSet]
    have hres_z : restrictVec (remIndexSet js 0) z = z := by ext j; simp [hrem]
    have hnorm : ‖alphas k0‖ = ‖z‖ := by
      have h1 := (hα k0).1
      rwa [show k0.1 = 0 from rfl, hres_z] at h1
    have hu : multiHotVec Dprior rs js alphas k0 = z - alphas k0 • stdBasis (js k0) := by
      rw [multiHotVec_def, show k0.1 = 0 from rfl, hrem]; ext j; simp [z]
    rw [show (1 : ℕ) = k0.1 + 1 from rfl, multiHotState_succ Dprior rs js alphas k0,
      multiHotFactor_def, toEuclideanLin_mul, hu]
    exact householder_toEuclideanLin_hot z (js k0) (alphas k0) hnorm (hα k0).2
  | m + 2, _ => by
    have ih := multiHotState_first_ref_target hK hα (m + 1) (by omega)
    by_cases hmK : m + 1 < K
    · rw [multiHotState_succ Dprior rs js alphas ⟨m + 1, hmK⟩, toEuclideanLin_mul, ih]
      refine multiHotFactor_preserves_of_vecSupp_subset Dprior rs js alphas ⟨m + 1, hmK⟩ ?_
      refine (vecSupp_smul_subset _ _).trans ((vecSupp_stdBasis_subset (𝕜 := 𝕜) _).trans ?_)
      intro x hx; rw [Finset.mem_singleton] at hx; subst hx
      exact mem_prevIndexSet.mpr ⟨⟨0, hK⟩, Nat.succ_pos m, rfl⟩
    · rw [multiHotState_succ_of_ge Dprior rs js alphas (Nat.le_of_not_lt hmK)]; exact ih

/-- Sharp individual-reference repair: single-reference specificity parts (a) and (c) hold for the
first reference vector `rs ⟨0, hK⟩` whenever `0 < K` and `rs ⟨0, hK⟩ ≠ 0`. -/
theorem remark14_first_ref_valid (hK : 0 < K)
    {Dprior : Matrix (Fin N) (Fin N) 𝕜} (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜)
    {rs : Fin K → EuclideanSpace 𝕜 (Fin N)} (hrs0 : rs ⟨0, hK⟩ ≠ 0)
    {js : Fin K → Fin N} {alphas : Fin K → 𝕜} (hα : ValidMultiHotAlphas Dprior rs js alphas)
    {x wPrior wPost : EuclideanSpace 𝕜 (Fin N)} (hPrior : x = Dprior.toEuclideanLin wPrior)
    (hPost : x = (multiHotMatrix Dprior rs js alphas).toEuclideanLin wPost) (hx : x ≠ 0) :
    (Real.sqrt (energyConc wPrior) ≤ signalCorrelation (rs ⟨0, hK⟩) x →
      energyConc wPrior ≤ energyConc wPost) ∧
    (priorSparsityOdd wPrior ≤ Real.sqrt ((N - 1 : ℕ) : ℝ) →
      (priorSparsityOdd wPrior +
          Real.sqrt (((N - 1 : ℕ) : ℝ) * (N - priorSparsityOdd wPrior ^ 2))) / N ≤
        signalCorrelation (rs ⟨0, hK⟩) x → l1Norm wPost ≤ l1Norm wPrior) ∧
    (Real.sqrt ((N - 1 : ℕ) : ℝ) ≤ priorSparsityOdd wPrior →
      ((priorSparsityOdd wPrior +
          Real.sqrt (((N - 1 : ℕ) : ℝ) * (N - priorSparsityOdd wPrior ^ 2))) / N ≤
        signalCorrelation (rs ⟨0, hK⟩) x ∨
       signalCorrelation (rs ⟨0, hK⟩) x ≤
        (priorSparsityOdd wPrior -
          Real.sqrt (((N - 1 : ℕ) : ℝ) * (N - priorSparsityOdd wPrior ^ 2))) / N) →
      l1Norm wPost ≤ l1Norm wPrior) := by
  let r0 := rs ⟨0, hK⟩; let j0 := js ⟨0, hK⟩; let α0 := alphas ⟨0, hK⟩
  let Dpost := multiHotMatrix Dprior rs js alphas
  have hDpost := multiHotMatrix_mem_unitaryGroup hD rs js alphas
  have hN : 0 < N := by
    by_contra hN0; have hN' : N = 0 := Nat.eq_zero_of_not_pos hN0; subst hN'
    exact hrs0 (by ext i; exact Fin.elim0 i)
  have hDpost_r0 : Dpostᴴ.toEuclideanLin r0 = α0 • stdBasis j0 := by
    dsimp [Dpost, r0, α0, j0]
    rw [multiHotMatrix_def, conjTranspose_mul, conjTranspose_conjTranspose, toEuclideanLin_mul]
    exact multiHotState_first_ref_target hK hα K hK
  have hα0_norm : ‖α0‖ = ‖r0‖ := by
    calc ‖α0‖ = ‖α0 • stdBasis (𝕜 := 𝕜) j0‖ := by rw [norm_smul, norm_stdBasis, mul_one]
      _ = ‖Dpostᴴ.toEuclideanLin r0‖ := by rw [← hDpost_r0]
      _ = ‖r0‖ := norm_conjTranspose_toEuclideanLin_of_mem_unitaryGroup hDpost r0
  have hr0_pos : 0 < ‖r0‖ := norm_pos_iff.mpr hrs0
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hwPost_j0 : ‖wPost.ofLp j0‖ = signalCorrelation r0 x * ‖x‖ := by
    have hinn : @inner 𝕜 _ _ (α0 • stdBasis j0) wPost = @inner 𝕜 _ _ r0 x := by
      rw [← hDpost_r0, toEuclideanLin_conjTranspose_inner_left, ← hPost]
    have hnorm_inner : ‖r0‖ * ‖wPost.ofLp j0‖ = ‖@inner 𝕜 _ _ r0 x‖ := by
      rw [← hα0_norm, ← norm_star α0, ← norm_mul, RCLike.star_def, ← inner_stdBasis_left j0 wPost,
        ← inner_smul_left, hinn]
    rw [signalCorrelation_def, ← hnorm_inner]; field_simp [hr0_pos.ne', hx_pos.ne']
  have hwNe : wPrior ≠ 0 := fun h0 ↦ hx (by rw [hPrior, h0, map_zero])
  have hxNorm : ‖x‖ = ‖wPrior‖ := by
    rw [hPrior]; exact norm_toEuclideanLin_of_mem_unitaryGroup hD wPrior
  have hwNorm : ‖wPost‖ = ‖wPrior‖ := by
    rw [← hxNorm, hPost]; exact (norm_toEuclideanLin_of_mem_unitaryGroup hDpost wPost).symm
  have hSumS : ∑ i ∈ ({j0} : Finset (Fin N)), ‖wPost.ofLp i‖ ^ 2 =
      (signalCorrelation r0 x * ‖wPrior‖) ^ 2 := by
    rw [Finset.sum_singleton, hwPost_j0, hxNorm]
  have h1_le_d : Real.sqrt ((1 : ℕ) : ℝ) ≤ priorSparsityOdd wPrior := by
    rw [Nat.cast_one, Real.sqrt_one]; exact (priorSparsityOdd_bounds hwNe).1
  refine ⟨fun hFid ↦ ?_, fun hUpper hFid ↦ ?_, fun hLower hFid ↦ ?_⟩
  · simp_rw [← kEnergyConc_one_eq_energyConc hN] at hFid ⊢
    exact kEnergyConc_le_of_subset_energy (Finset.card_singleton j0) hwNorm hwNe hSumS hFid
  · exact l1Norm_le_case_c hN hN (Finset.card_singleton j0) hwNorm hwNe
      (signalCorrelation_nonneg r0 x) (signalCorrelation_le_one r0 x) hSumS h1_le_d
      (Or.inl ⟨hUpper, by simpa [Real.sqrt_one] using hFid⟩)
  · exact l1Norm_le_case_c hN hN (Finset.card_singleton j0) hwNorm hwNe
      (signalCorrelation_nonneg r0 x) (signalCorrelation_le_one r0 x) hSumS h1_le_d
      (Or.inr ⟨hLower, by simpa [Real.sqrt_one] using hFid⟩)

/-- Independent per-reference maximal-correlation selection satisfies `⟪rᵢ, D_{prior, jᵢ}⟫ ≠ 0`
for every nonzero reference `rᵢ` and yields `‖w_post‖₀ ≤ ‖w_prior‖₀` when
`supp(Dpriorᴴ rᵢ) ⊆ supp(w_prior)`. -/
theorem remark15_selection_l0_le {Dprior : Matrix (Fin N) (Fin N) 𝕜}
    (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜)
    {rs : Fin K → EuclideanSpace 𝕜 (Fin N)} (hrs : ∀ i : Fin K, rs i ≠ 0)
    {js : Fin K → Fin N}
    (hjsMax : ∀ (i : Fin K) (j : Fin N),
      ‖@inner 𝕜 _ _ (rs i) (colVec Dprior j)‖ ≤ ‖@inner 𝕜 _ _ (rs i) (colVec Dprior (js i))‖)
    {alphas : Fin K → 𝕜} {x wPrior wPost : EuclideanSpace 𝕜 (Fin N)}
    (hPrior : x = Dprior.toEuclideanLin wPrior)
    (hPost : x = (multiHotMatrix Dprior rs js alphas).toEuclideanLin wPost)
    (hSupp : ∀ i : Fin K, vecSupp (Dpriorᴴ.toEuclideanLin (rs i)) ⊆ vecSupp wPrior) :
    (∀ i : Fin K, @inner 𝕜 _ _ (rs i) (colVec Dprior (js i)) ≠ 0) ∧
      l0Norm wPost ≤ l0Norm wPrior := by
  have hInner : ∀ i : Fin K, @inner 𝕜 _ _ (rs i) (colVec Dprior (js i)) ≠ 0 := fun i ↦
    remark_selection_inner_ne_zero hD (hrs i) (js i) (hjsMax i)
  exact ⟨hInner, theorem_specificity1_b hD hPrior hPost hSupp hInner⟩

private lemma rem15_alphas_eq :
    let Dprior : Matrix (Fin 4) (Fin 4) ℝ := 1
    let rs : Fin 2 → EuclideanSpace ℝ (Fin 4) :=
      ![(2 : ℝ) • stdBasis 0 + stdBasis 1 + stdBasis 2, stdBasis 0]
    let js : Fin 2 → Fin 4 := ![0, 3]
    let alphas := canonicalMultiHotAlphas Dprior rs js
    alphas 0 = Real.sqrt 6 ∧ alphas 1 = Real.sqrt (1 / 3) := by
  classical
  let Dprior : Matrix (Fin 4) (Fin 4) ℝ := 1
  let rs : Fin 2 → EuclideanSpace ℝ (Fin 4) :=
    ![(2 : ℝ) • stdBasis 0 + stdBasis 1 + stdBasis 2, stdBasis 0]
  let js : Fin 2 → Fin 4 := ![0, 3]
  let alphas := canonicalMultiHotAlphas Dprior rs js
  have hjs_inj : Function.Injective js := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [js]
  have hα := validMultiHotAlphas_canonical Dprior rs js
  have hrs0_norm : ‖rs 0‖ = Real.sqrt 6 := by
    have hsq : ‖rs 0‖ ^ 2 = 6 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [rs, stdBasis_apply]; norm_num
    rw [← Real.sqrt_sq (norm_nonneg (rs 0)), hsq]
  have hα0_pos : alphas 0 = Real.sqrt 6 := by
    have hrem0 : remIndexSet js 0 = Finset.univ := by ext k; simp [mem_remIndexSet]
    have hz0 : (multiHotState Dprior rs js alphas 0).toEuclideanLin
        (Dpriorᴴ.toEuclideanLin (rs 0)) = rs 0 := by
      rw [multiHotState_zero, toEuclideanLin_one, conjTranspose_one, toEuclideanLin_one]
    have hres0 : restrictVec (remIndexSet js 0) (rs 0) = rs 0 := by ext k; simp [hrem0]
    have hv : (rs 0).ofLp (js 0) = 2 := by simp [rs, js, stdBasis_apply]
    have hphase2 : Matrix.householderPhase (2 : ℝ) = 1 := by
      simp [Matrix.householderPhase_def]
    dsimp only [alphas]
    rw [canonicalMultiHotAlphas_apply, show (0 : Fin 2).1 = 0 from rfl, hz0, hv, hphase2, one_mul,
      hres0, hrs0_norm]
    norm_cast
  have hStep0 :
      (multiHotFactor Dprior rs js alphas 0).toEuclideanLin (rs 0) = alphas 0 • stdBasis 0 := by
    have hs0 := multiHotState_step_target hjs_inj hα (0 : Fin 2)
    have hprev0 : prevIndexSet js 0 = ∅ := by ext k; simp [mem_prevIndexSet]
    have hz0 : restrictVec (prevIndexSet js 0)
        ((multiHotState Dprior rs js alphas 0).toEuclideanLin (Dpriorᴴ.toEuclideanLin (rs 0))) =
        0 := by ext k; simp [hprev0]
    rw [multiHotState_succ, show (0 : Fin 2).1 = 0 from rfl, hz0, zero_add, multiHotState_zero,
      toEuclideanLin_mul, toEuclideanLin_one, conjTranspose_one, toEuclideanLin_one] at hs0
    exact hs0
  have hsq6_pos : 0 < Real.sqrt 6 := by positivity
  have hF0_e0 : (multiHotFactor Dprior rs js alphas 0).toEuclideanLin (stdBasis 0) =
      (1 / Real.sqrt 6) • rs 0 := by
    have hF0 := multiHotFactor_mem_unitaryGroup Dprior rs js alphas 0
    have hF0_herm := isHermitian_multiHotFactor Dprior rs js alphas 0
    have h_inv : (multiHotFactor Dprior rs js alphas 0).toEuclideanLin
        (Real.sqrt 6 • stdBasis 0) = rs 0 := by
      rw [← hα0_pos, ← hStep0, ← toEuclideanLin_mul]
      have hhm : multiHotFactor Dprior rs js alphas 0 * multiHotFactor Dprior rs js alphas 0 =
          1 := by
        have h := unitary_conjTranspose_mul_self hF0
        rwa [hF0_herm.eq] at h
      rw [hhm, toEuclideanLin_one]
    have h_smul : Real.sqrt 6 • (multiHotFactor Dprior rs js alphas 0).toEuclideanLin
        (stdBasis 0) = rs 0 := by rwa [← map_smul]
    calc (multiHotFactor Dprior rs js alphas 0).toEuclideanLin (stdBasis 0)
        = (1 / Real.sqrt 6) • (Real.sqrt 6 •
            (multiHotFactor Dprior rs js alphas 0).toEuclideanLin (stdBasis 0)) := by
            rw [smul_smul, one_div, inv_mul_cancel₀ hsq6_pos.ne', one_smul]
      _ = (1 / Real.sqrt 6) • rs 0 := by rw [h_smul]
  have hQ1 : multiHotState Dprior rs js alphas 1 = multiHotFactor Dprior rs js alphas 0 := by
    simpa [show (0 : Fin 2).1 = 0 from rfl, multiHotState_zero, Matrix.mul_one] using
      multiHotState_succ Dprior rs js alphas (0 : Fin 2)
  have hz1 : (multiHotState Dprior rs js alphas 1).toEuclideanLin
      (Dpriorᴴ.toEuclideanLin (rs 1)) = (1 / Real.sqrt 6) • rs 0 := by
    rw [hQ1, conjTranspose_one, toEuclideanLin_one]; exact hF0_e0
  have hrem1 : remIndexSet js 1 = ({0} : Finset (Fin 4))ᶜ := by
    ext k; simp only [mem_remIndexSet, Finset.mem_compl, Finset.mem_singleton]
    refine ⟨fun h hk ↦ h 0 (by decide) (by simpa [js] using hk.symm), fun h m hm hEq ↦ ?_⟩
    have hm0 : m = 0 := Fin.ext (Nat.lt_one_iff.mp hm)
    subst hm0; exact h (by simpa [js] using hEq.symm)
  have hres1 : restrictVec (remIndexSet js 1) ((1 / Real.sqrt 6) • rs 0) =
      (1 / Real.sqrt 6) • (stdBasis 1 + stdBasis 2) := by
    ext k; fin_cases k <;> simp [hrem1, rs]
  have hres1_norm : ‖(1 / Real.sqrt 6 : ℝ) • (stdBasis 1 + stdBasis 2 : EuclideanSpace ℝ (Fin 4))‖ =
      Real.sqrt (1 / 3) := by
    have hsq : ‖(1 / Real.sqrt 6 : ℝ) • (stdBasis 1 + stdBasis 2 : EuclideanSpace ℝ (Fin 4))‖ ^ 2 =
        1 / 3 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [stdBasis_apply]; norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hα1 : alphas 1 = Real.sqrt (1 / 3) := by
    have hv : (((1 / Real.sqrt 6 : ℝ) • rs 0).ofLp (js 1)) = 0 := by
      simp [js, rs, stdBasis_apply]
    have hphase0 : Matrix.householderPhase (0 : ℝ) = 1 := by
      simp [Matrix.householderPhase_def]
    dsimp only [alphas]
    rw [canonicalMultiHotAlphas_apply, show (1 : Fin 2).1 = 1 from rfl, hz1, hv, hphase0, one_mul,
      hres1, hres1_norm]
    rfl
  exact ⟨hα0_pos, hα1⟩

private lemma rem15_l0_post (alphas : Fin 2 → ℝ) (hα0 : alphas 0 = Real.sqrt 6)
    (hα1 : alphas 1 = Real.sqrt (1 / 3)) :
    let Dprior : Matrix (Fin 4) (Fin 4) ℝ := 1
    let rs : Fin 2 → EuclideanSpace ℝ (Fin 4) :=
      ![(2 : ℝ) • stdBasis 0 + stdBasis 1 + stdBasis 2, stdBasis 0]
    let js : Fin 2 → Fin 4 := ![0, 3]
    let Dpost := multiHotMatrix Dprior rs js alphas
    let wPrior : EuclideanSpace ℝ (Fin 4) := stdBasis 0 + (2 : ℝ) • stdBasis 1 + stdBasis 2
    let x : EuclideanSpace ℝ (Fin 4) := Dprior.toEuclideanLin wPrior
    let wPost : EuclideanSpace ℝ (Fin 4) := Dpostᴴ.toEuclideanLin x
    l0Norm wPost = 4 := by
  classical
  let Dprior : Matrix (Fin 4) (Fin 4) ℝ := 1
  let rs : Fin 2 → EuclideanSpace ℝ (Fin 4) :=
    ![(2 : ℝ) • stdBasis 0 + stdBasis 1 + stdBasis 2, stdBasis 0]
  let js : Fin 2 → Fin 4 := ![0, 3]
  let Dpost := multiHotMatrix Dprior rs js alphas
  let wPrior : EuclideanSpace ℝ (Fin 4) := stdBasis 0 + (2 : ℝ) • stdBasis 1 + stdBasis 2
  let x : EuclideanSpace ℝ (Fin 4) := Dprior.toEuclideanLin wPrior
  let wPost : EuclideanSpace ℝ (Fin 4) := Dpostᴴ.toEuclideanLin x
  have hsq6_pos : 0 < Real.sqrt 6 := by positivity
  have hrem0 : remIndexSet js 0 = Finset.univ := by ext k; simp [mem_remIndexSet]
  have hu0 : multiHotVec Dprior rs js alphas 0 = rs 0 - Real.sqrt 6 • stdBasis 0 := by
    rw [multiHotVec_def, show (0 : Fin 2).1 = 0 from rfl, hrem0, multiHotState_zero,
      toEuclideanLin_one, conjTranspose_one, toEuclideanLin_one, hα0]
    ext k; simp [js]
  have hu0_ne : multiHotVec Dprior rs js alphas 0 ≠ 0 := by
    intro h0; have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v.ofLp 1) h0
    rw [hu0] at h1; simp [rs, stdBasis_apply] at h1
  have hw_prior_u0 : ‖multiHotVec Dprior rs js alphas 0‖ ^ 2 = 2 * (6 - 2 * Real.sqrt 6) := by
    rw [hu0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [rs, stdBasis_apply]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  have hu0_sq_pos : 0 < 6 - 2 * Real.sqrt 6 := by
    have hlt : 2 * Real.sqrt 6 < 6 := by
      have hsq : (2 * Real.sqrt 6) ^ 2 < 6 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 6]
    linarith
  have hdot_w0 : star (rs 0 - Real.sqrt 6 • stdBasis 0).ofLp ⬝ᵥ wPrior.ofLp = 5 - Real.sqrt 6 := by
    simp [dotProduct, Fin.sum_univ_four, rs, wPrior, stdBasis_apply]; ring
  have hw1_step : (multiHotFactor Dprior rs js alphas 0).toEuclideanLin wPrior =
      wPrior - ((5 - Real.sqrt 6) / (6 - 2 * Real.sqrt 6)) • (rs 0 - Real.sqrt 6 • stdBasis 0) := by
    have hu_norm : ‖rs 0 - Real.sqrt 6 • stdBasis 0‖ ^ 2 = 2 * (6 - 2 * Real.sqrt 6) := by
      rw [← hu0]; exact hw_prior_u0
    rw [multiHotFactor_def, hu0]
    ext k
    rw [Matrix.householder_of_ne_zero (hu0 ▸ hu0_ne), Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
      hu_norm, hdot_w0]
    simp only [Pi.sub_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      WithLp.ofLp_sub, WithLp.ofLp_smul, smul_eq_mul]
    field_simp [hu0_sq_pos.ne']
  have hQ1 : multiHotState Dprior rs js alphas 1 = multiHotFactor Dprior rs js alphas 0 := by
    simpa [show (0 : Fin 2).1 = 0 from rfl, multiHotState_zero, Matrix.mul_one] using
      multiHotState_succ Dprior rs js alphas (0 : Fin 2)
  have hrem1 : remIndexSet js 1 = ({0} : Finset (Fin 4))ᶜ := by
    ext k; simp only [mem_remIndexSet, Finset.mem_compl, Finset.mem_singleton]
    refine ⟨fun h hk ↦ h 0 (by decide) (by simpa [js] using hk.symm), fun h m hm hEq ↦ ?_⟩
    have hm0 : m = 0 := Fin.ext (Nat.lt_one_iff.mp hm)
    subst hm0; exact h (by simpa [js] using hEq.symm)
  have hF0_e0 : (multiHotFactor Dprior rs js alphas 0).toEuclideanLin (stdBasis 0) =
      (1 / Real.sqrt 6) • rs 0 := by
    have hdot_e0 : star (rs 0 - Real.sqrt 6 • stdBasis 0).ofLp ⬝ᵥ (stdBasis (𝕜 := ℝ) 0).ofLp =
        2 - Real.sqrt 6 := by
      simp [dotProduct, rs, stdBasis_apply]
    have hu_norm : ‖rs 0 - Real.sqrt 6 • stdBasis 0‖ ^ 2 = 2 * (6 - 2 * Real.sqrt 6) := by
      rw [← hu0]; exact hw_prior_u0
    rw [multiHotFactor_def, hu0]
    ext k
    rw [Matrix.householder_of_ne_zero (hu0 ▸ hu0_ne), Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
      hu_norm, hdot_e0]
    simp only [Pi.sub_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      WithLp.ofLp_sub, WithLp.ofLp_smul, smul_eq_mul]
    have hfrac : 2 / (2 * (6 - 2 * Real.sqrt 6)) * (2 - Real.sqrt 6) = -(1 / Real.sqrt 6) := by
      field_simp [hu0_sq_pos.ne', hsq6_pos.ne']
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    rw [mul_comm ((rs 0).ofLp k - Real.sqrt 6 * (stdBasis 0).ofLp k) (2 - Real.sqrt 6),
      ← mul_assoc, hfrac]
    fin_cases k <;> simp [rs, stdBasis_apply]
    field_simp [hsq6_pos.ne']; ring
  have hz1 : (multiHotState Dprior rs js alphas 1).toEuclideanLin
      (Dpriorᴴ.toEuclideanLin (rs 1)) = (1 / Real.sqrt 6) • rs 0 := by
    rw [hQ1, conjTranspose_one, toEuclideanLin_one]; exact hF0_e0
  have hu1_eq : multiHotVec Dprior rs js alphas 1 =
      (1 / Real.sqrt 6) • (stdBasis 1 + stdBasis 2) - Real.sqrt (1 / 3) • stdBasis 3 := by
    rw [multiHotVec_def, show (1 : Fin 2).1 = 1 from rfl, hz1, hα1]
    ext k; fin_cases k <;> simp [hrem1, rs, js, stdBasis_apply]
  have hu1_ne : multiHotVec Dprior rs js alphas 1 ≠ 0 := by
    intro h0; have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v.ofLp 3) h0
    rw [hu1_eq] at h3; simp [stdBasis_apply] at h3
  have hu1_norm_sq : ‖multiHotVec Dprior rs js alphas 1‖ ^ 2 = 2 / 3 := by
    rw [hu1_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [stdBasis_apply]; norm_num
  have hQ2 : multiHotState Dprior rs js alphas 2 =
      multiHotFactor Dprior rs js alphas 1 * multiHotFactor Dprior rs js alphas 0 := by
    have hs2 := multiHotState_succ Dprior rs js alphas (1 : Fin 2)
    rw [show (1 : Fin 2).1 = 1 from rfl] at hs2; rw [hs2, hQ1]
  have hwPost_eq :
      wPost = (multiHotFactor Dprior rs js alphas 1).toEuclideanLin
        ((multiHotFactor Dprior rs js alphas 0).toEuclideanLin wPrior) := by
    have hDpost_adj : Dpostᴴ =
        multiHotFactor Dprior rs js alphas 1 * multiHotFactor Dprior rs js alphas 0 := by
      dsimp [Dpost]; rw [multiHotMatrix_def, conjTranspose_mul, conjTranspose_conjTranspose, hQ2]
      simp [Dprior]
    dsimp [wPost, x]; rw [hDpost_adj, toEuclideanLin_mul]; simp [Dprior]
  let c0 : ℝ := (5 - Real.sqrt 6) / (6 - 2 * Real.sqrt 6)
  let w1 : EuclideanSpace ℝ (Fin 4) := (multiHotFactor Dprior rs js alphas 0).toEuclideanLin wPrior
  have hw1_coord (k : Fin 4) :
      w1.ofLp k = (wPrior - c0 • (rs 0 - Real.sqrt 6 • stdBasis 0)).ofLp k :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v.ofLp k) hw1_step
  have hw1_1_add_2 : w1.ofLp 1 + w1.ofLp 2 = 3 - 2 * c0 := by
    rw [hw1_coord 1, hw1_coord 2]; simp [wPrior, rs, stdBasis_apply]; ring
  have hw1_12_ne : w1.ofLp 1 + w1.ofLp 2 ≠ 0 := by
    have hlt : 8 < 4 * Real.sqrt 6 := by
      have hsq : (8 : ℝ) ^ 2 < (4 * Real.sqrt 6) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 6]
    intro h0
    have h0' : 3 - 2 * c0 = 0 := hw1_1_add_2.symm.trans h0
    have hmul : (3 - 2 * c0) * (6 - 2 * Real.sqrt 6) = 0 := by rw [h0', zero_mul]
    dsimp [c0] at hmul
    rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hu0_sq_pos.ne'] at hmul; linarith
  have hdot1 : star (multiHotVec Dprior rs js alphas 1).ofLp ⬝ᵥ w1.ofLp =
      (w1.ofLp 1 + w1.ofLp 2) / Real.sqrt 6 := by
    have hw1_3 : w1.ofLp 3 = 0 := by
      rw [hw1_coord 3]; simp [wPrior, rs, stdBasis_apply]
    rw [hu1_eq, dotProduct, Fin.sum_univ_four]
    simp [stdBasis_apply, hw1_3]; ring
  have hwPost_formula (k : Fin 4) :
      wPost.ofLp k = w1.ofLp k - (3 * (w1.ofLp 1 + w1.ofLp 2) / Real.sqrt 6) *
        (multiHotVec Dprior rs js alphas 1).ofLp k := by
    rw [hwPost_eq]
    change ((multiHotFactor Dprior rs js alphas 1).toEuclideanLin w1).ofLp k = _
    rw [multiHotFactor_def, Matrix.householder_of_ne_zero hu1_ne, Matrix.toLpLin_apply,
      WithLp.ofLp_toLp, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.vecMulVec_mulVec, hu1_norm_sq, hdot1]
    simp only [Pi.sub_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    rw [smul_eq_mul]; ring
  have hwPost_0 : wPost.ofLp 0 ≠ 0 := by
    have hrs0_0 : (rs 0).ofLp 0 = 2 := by simp [rs, stdBasis_apply]
    have hwP_0 : wPrior.ofLp 0 = 1 := by simp [wPrior, stdBasis_apply]
    rw [hwPost_formula 0, hu1_eq, hw1_coord 0]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_add,
      Pi.sub_apply, Pi.smul_apply, Pi.add_apply, stdBasis_apply, smul_eq_mul,
      Fin.reduceEq, ↓reduceIte, add_zero, mul_zero, sub_zero, mul_one, hrs0_0, hwP_0]
    have hc0_eq : 1 - c0 * (2 - Real.sqrt 6) = (5 * Real.sqrt 6 - 10) / (6 - 2 * Real.sqrt 6) := by
      dsimp [c0]
      rw [eq_div_iff hu0_sq_pos.ne', sub_mul, one_mul, mul_right_comm,
        div_mul_cancel₀ _ hu0_sq_pos.ne']
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    rw [hc0_eq]
    have hpos_num : 0 < 5 * Real.sqrt 6 - 10 := by
      have hsq : (10 : ℝ) ^ 2 < (5 * Real.sqrt 6) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 6]
    exact div_ne_zero hpos_num.ne' hu0_sq_pos.ne'
  have hwPost_1 : wPost.ofLp 1 ≠ 0 := by
    rw [hwPost_formula 1, hu1_eq]; simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_add,
      Pi.sub_apply, Pi.smul_apply, Pi.add_apply, stdBasis_apply, smul_eq_mul]
    simp only [Fin.reduceEq, ↓reduceIte, add_zero, mul_one, mul_zero, sub_zero]
    have hcalc : w1.ofLp 1 - 3 * (w1.ofLp 1 + w1.ofLp 2) / Real.sqrt 6 * (1 / Real.sqrt 6) =
        (w1.ofLp 1 - w1.ofLp 2) / 2 := by
      have hsq6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
      field_simp [hsq6_pos.ne']; rw [show Real.sqrt 6 ^ 2 = 6 by rw [sq, hsq6]]; ring
    rw [hcalc]
    have hw1_diff : w1.ofLp 1 - w1.ofLp 2 = 1 := by
      rw [hw1_coord 1, hw1_coord 2]; simp [wPrior, rs, stdBasis_apply]; ring
    rw [hw1_diff]; norm_num
  have hwPost_2 : wPost.ofLp 2 ≠ 0 := by
    rw [hwPost_formula 2, hu1_eq]; simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_add,
      Pi.sub_apply, Pi.smul_apply, Pi.add_apply, stdBasis_apply, smul_eq_mul]
    simp only [Fin.reduceEq, ↓reduceIte, zero_add, mul_one, mul_zero, sub_zero]
    have hcalc : w1.ofLp 2 - 3 * (w1.ofLp 1 + w1.ofLp 2) / Real.sqrt 6 * (1 / Real.sqrt 6) =
        (w1.ofLp 2 - w1.ofLp 1) / 2 := by
      have hsq6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
      field_simp [hsq6_pos.ne']; rw [show Real.sqrt 6 ^ 2 = 6 by rw [sq, hsq6]]; ring
    rw [hcalc]
    have hw1_diff : w1.ofLp 2 - w1.ofLp 1 = -1 := by
      rw [hw1_coord 2, hw1_coord 1]; simp [wPrior, rs, stdBasis_apply]; ring
    rw [hw1_diff]; norm_num
  have hwPost_3 : wPost.ofLp 3 ≠ 0 := by
    have hw1_3 : w1.ofLp 3 = 0 := by
      rw [hw1_coord 3]; simp [wPrior, rs, stdBasis_apply]
    rw [hwPost_formula 3, hu1_eq, hw1_3]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.sub_apply, Pi.smul_apply,
      Pi.add_apply, stdBasis_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte, add_zero, mul_zero,
      mul_one, zero_sub]
    have hsqrt_pos : 0 < Real.sqrt (1 / 3) := by positivity
    rw [show 3 * (w1.ofLp 1 + w1.ofLp 2) / Real.sqrt 6 * -Real.sqrt (1 / 3) =
        -(3 * (w1.ofLp 1 + w1.ofLp 2) / Real.sqrt 6 * Real.sqrt (1 / 3)) by ring, neg_neg]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) hw1_12_ne) hsq6_pos.ne')
      hsqrt_pos.ne'
  have hsupp_eq : vecSupp wPost = Finset.univ := by
    ext k; rw [mem_vecSupp, iff_true_intro (Finset.mem_univ k), iff_true]
    fin_cases k
    · exact hwPost_0
    · exact hwPost_1
    · exact hwPost_2
    · exact hwPost_3
  dsimp only
  rw [l0Norm_eq_card_vecSupp, hsupp_eq, Finset.card_univ, Fintype.card_fin]

private lemma rem15_l0_prior :
    l0Norm (stdBasis 0 + (2 : ℝ) • stdBasis 1 + stdBasis 2 : EuclideanSpace ℝ (Fin 4)) = 3 := by
  let wPrior : EuclideanSpace ℝ (Fin 4) := stdBasis 0 + (2 : ℝ) • stdBasis 1 + stdBasis 2
  have hsupp_eq : vecSupp wPrior = ({0, 1, 2} : Finset (Fin 4)) := by
    ext k
    rw [mem_vecSupp, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    fin_cases k <;> simp [wPrior, stdBasis_apply]
  rw [l0Norm_eq_card_vecSupp, hsupp_eq,
    Finset.card_insert_of_notMem (by norm_num), Finset.card_insert_of_notMem (by norm_num),
    Finset.card_singleton]

/-- Counterexample showing that greedy injective selection without replacement via maximal
correlation can yield `⟪r₁, D_{prior, j₁}⟫ = 0` and increase `‖w_post‖₀` above `‖w_prior‖₀`. -/
theorem remark15_greedy_injective_counterexample :
    let Dprior : Matrix (Fin 4) (Fin 4) ℝ := 1
    let rs : Fin 2 → EuclideanSpace ℝ (Fin 4) :=
      ![(2 : ℝ) • stdBasis 0 + stdBasis 1 + stdBasis 2, stdBasis 0]
    let js : Fin 2 → Fin 4 := ![0, 3]
    let alphas := canonicalMultiHotAlphas Dprior rs js
    let Dpost := multiHotMatrix Dprior rs js alphas
    let wPrior : EuclideanSpace ℝ (Fin 4) := stdBasis 0 + (2 : ℝ) • stdBasis 1 + stdBasis 2
    let x : EuclideanSpace ℝ (Fin 4) := Dprior.toEuclideanLin wPrior
    let wPost : EuclideanSpace ℝ (Fin 4) := Dpostᴴ.toEuclideanLin x
    LinearIndependent ℝ rs ∧ Function.Injective js ∧
      (∀ j : Fin 4,
        ‖@inner ℝ _ _ (rs 0) (colVec Dprior j)‖ ≤ ‖@inner ℝ _ _ (rs 0) (colVec Dprior (js 0))‖) ∧
      (∀ j : Fin 4, j ≠ js 0 →
        ‖@inner ℝ _ _ (rs 1) (colVec Dprior j)‖ ≤ ‖@inner ℝ _ _ (rs 1) (colVec Dprior (js 1))‖) ∧
      (∀ i : Fin 2, vecSupp (Dpriorᴴ.toEuclideanLin (rs i)) ⊆ vecSupp wPrior) ∧
      x = Dprior.toEuclideanLin wPrior ∧ x = Dpost.toEuclideanLin wPost ∧
      @inner ℝ _ _ (rs 1) (colVec Dprior (js 1)) = 0 ∧
      l0Norm wPrior < l0Norm wPost := by
  classical
  let Dprior : Matrix (Fin 4) (Fin 4) ℝ := 1
  let rs : Fin 2 → EuclideanSpace ℝ (Fin 4) :=
    ![(2 : ℝ) • stdBasis 0 + stdBasis 1 + stdBasis 2, stdBasis 0]
  let js : Fin 2 → Fin 4 := ![0, 3]
  let alphas := canonicalMultiHotAlphas Dprior rs js
  let Dpost := multiHotMatrix Dprior rs js alphas
  let wPrior : EuclideanSpace ℝ (Fin 4) := stdBasis 0 + (2 : ℝ) • stdBasis 1 + stdBasis 2
  let x : EuclideanSpace ℝ (Fin 4) := Dprior.toEuclideanLin wPrior
  let wPost : EuclideanSpace ℝ (Fin 4) := Dpostᴴ.toEuclideanLin x
  have hDpost_unit := multiHotMatrix_mem_unitaryGroup (Submonoid.one_mem _) rs js alphas
  have hrs_indep : LinearIndependent ℝ rs := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have h0 : (∑ j : Fin 2, c j • rs j).ofLp 0 = 0 := by rw [hc]; rfl
    have h1 : (∑ j : Fin 2, c j • rs j).ofLp 1 = 0 := by rw [hc]; rfl
    simp only [Fin.sum_univ_two, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, rs, Matrix.cons_val_zero, Matrix.cons_val_one, stdBasis_apply] at h0 h1
    norm_num at h0 h1
    have hc0 : c 0 = 0 := by linarith
    have hc1 : c 1 = 0 := by linarith
    fin_cases i <;> assumption
  have hjs_inj : Function.Injective js := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [js]
  have hmax0 : ∀ j : Fin 4,
      ‖@inner ℝ _ _ (rs 0) (colVec Dprior j)‖ ≤ ‖@inner ℝ _ _ (rs 0) (colVec Dprior (js 0))‖ := by
    intro j
    have hinn (k : Fin 4) : @inner ℝ _ _ (rs 0) (colVec Dprior k) = (rs 0).ofLp k := by
      rw [inner_vec_colVec_eq, conjTranspose_one, toEuclideanLin_one, star_trivial]
    rw [hinn, hinn]; fin_cases j <;> norm_num [rs, js, stdBasis_apply]
  have hmax1 : ∀ j : Fin 4, j ≠ js 0 →
      ‖@inner ℝ _ _ (rs 1) (colVec Dprior j)‖ ≤ ‖@inner ℝ _ _ (rs 1) (colVec Dprior (js 1))‖ := by
    intro j hj
    have hinn (k : Fin 4) : @inner ℝ _ _ (rs 1) (colVec Dprior k) = (rs 1).ofLp k := by
      rw [inner_vec_colVec_eq, conjTranspose_one, toEuclideanLin_one, star_trivial]
    rw [hinn, hinn]; fin_cases j <;> simp_all [rs, js, stdBasis_apply]
  have hSupp : ∀ i : Fin 2, vecSupp (Dpriorᴴ.toEuclideanLin (rs i)) ⊆ vecSupp wPrior := by
    intro i j hj
    rw [conjTranspose_one, toEuclideanLin_one, mem_vecSupp] at hj
    rw [mem_vecSupp]
    fin_cases i <;> fin_cases j <;> simp_all [rs, wPrior, stdBasis_apply]
  obtain ⟨hα0, hα1⟩ := rem15_alphas_eq
  have hl0_prior : l0Norm wPrior = 3 := rem15_l0_prior
  have hl0_post : l0Norm wPost = 4 := rem15_l0_post alphas hα0 hα1
  refine ⟨hrs_indep, hjs_inj, hmax0, hmax1, hSupp, rfl,
    (toEuclideanLin_conjTranspose_toEuclideanLin_of_mem_unitaryGroup hDpost_unit x).symm, ?_, ?_⟩
  · rw [inner_vec_colVec_eq, conjTranspose_one, toEuclideanLin_one, star_trivial]
    simp [stdBasis_apply]
  · rw [hl0_prior, hl0_post]; norm_num

/-- Boundary condition `√K ≤ odd` implies `K ≤ l0Norm wPrior` whenever `x ≠ 0`. -/
theorem remark16_odd_ge_sqrt_K_implies_l0_ge_K {Dprior : Matrix (Fin N) (Fin N) 𝕜}
    {x wPrior : EuclideanSpace 𝕜 (Fin N)} (hPrior : x = Dprior.toEuclideanLin wPrior)
    (hx : x ≠ 0) (hOdd : Real.sqrt K ≤ priorSparsityOdd wPrior) : K ≤ l0Norm wPrior := by
  have hw_ne : wPrior ≠ 0 := fun h0 ↦ hx (by rw [hPrior, h0, map_zero])
  have hw_pos : 0 < ‖wPrior‖ := norm_pos_iff.mpr hw_ne
  have hcs := l1Norm_le_sqrt_card_mul_norm (fun _ h ↦ h : vecSupp wPrior ⊆ vecSupp wPrior)
  rw [← l0Norm_eq_card_vecSupp] at hcs
  have hodd_le : priorSparsityOdd wPrior ≤ Real.sqrt (l0Norm wPrior) := by
    rw [priorSparsityOdd_def, div_le_iff₀ hw_pos]; exact hcs
  have hK_le : (K : ℝ) ≤ (l0Norm wPrior : ℝ) :=
    (Real.sq_sqrt (Nat.cast_nonneg K)).symm.trans_le
      ((pow_le_pow_left₀ (Real.sqrt_nonneg K) (hOdd.trans hodd_le) 2).trans_eq
        (Real.sq_sqrt (Nat.cast_nonneg _)))
  exact_mod_cast hK_le

/-- Boundary `odd = √K`: for `K < N` and `odd = √K`, the multi-reference correlation threshold
in regime (i) forces `ρ = 1`. -/
theorem remark16_odd_eq_sqrt_K {N K : ℕ} {odd ρ : ℝ} (hKN : K < N) (hodd : odd = Real.sqrt K)
    (hρ1 : ρ ≤ 1)
    (hcond : (Real.sqrt K * odd +
        Real.sqrt (((N - K : ℕ) : ℝ) * (N - odd ^ 2))) / N ≤ ρ) :
    ρ = 1 := by
  subst hodd
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hKN)
  have hKN_le : K ≤ N := le_of_lt hKN
  have hcast : ((N - K : ℕ) : ℝ) = (N : ℝ) - (K : ℝ) := Nat.cast_sub hKN_le
  have hKsq : Real.sqrt K ^ 2 = (K : ℝ) := Real.sq_sqrt (Nat.cast_nonneg K)
  have hsqrt : Real.sqrt (((N - K : ℕ) : ℝ) * (N - Real.sqrt K ^ 2)) = (N : ℝ) - K := by
    rw [hcast, hKsq, ← sq, Real.sqrt_sq (by linarith [show (K : ℝ) ≤ N by exact_mod_cast hKN_le])]
  rw [hsqrt, ← sq, hKsq] at hcond
  have hbound : ((K : ℝ) + ((N : ℝ) - K)) / N = 1 := by field_simp [hNpos.ne']; ring
  rw [hbound] at hcond
  exact le_antisymm hρ1 hcond

/-- Boundary `odd = √N`: when `priorSparsityOdd wPrior = √N`, `‖wPost‖₁ ≤ ‖wPrior‖₁` holds
unconditionally for any multi-reference HOT matrix. -/
theorem remark16_odd_eq_sqrt_N {Dprior : Matrix (Fin N) (Fin N) 𝕜}
    (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜)
    (rs : Fin K → EuclideanSpace 𝕜 (Fin N)) (js : Fin K → Fin N) (alphas : Fin K → 𝕜)
    {x wPrior wPost : EuclideanSpace 𝕜 (Fin N)} (hPrior : x = Dprior.toEuclideanLin wPrior)
    (hPost : x = (multiHotMatrix Dprior rs js alphas).toEuclideanLin wPost)
    (hOdd : priorSparsityOdd wPrior = Real.sqrt N) : l1Norm wPost ≤ l1Norm wPrior := by
  let Dpost := multiHotMatrix Dprior rs js alphas
  have hDpost := multiHotMatrix_mem_unitaryGroup hD rs js alphas
  have hnorm_eq : ‖wPost‖ = ‖wPrior‖ := by
    calc ‖wPost‖ = ‖Dpost.toEuclideanLin wPost‖ :=
          (norm_toEuclideanLin_of_mem_unitaryGroup hDpost wPost).symm
      _ = ‖x‖ := by rw [hPost]
      _ = ‖Dprior.toEuclideanLin wPrior‖ := by rw [hPrior]
      _ = ‖wPrior‖ := norm_toEuclideanLin_of_mem_unitaryGroup hD wPrior
  by_cases hw0 : wPrior = 0
  · have hwPost0 : wPost = 0 := norm_eq_zero.mp (by rw [hnorm_eq, hw0, norm_zero])
    simp [l1Norm_def, hw0, hwPost0]
  · have hw_pos : 0 < ‖wPrior‖ := norm_pos_iff.mpr hw0
    have hcs := l1Norm_le_sqrt_card_mul_norm (Finset.subset_univ (vecSupp wPost))
    simpa [Fintype.card_fin, hnorm_eq, ← hOdd, priorSparsityOdd_def,
      div_mul_cancel₀ _ hw_pos.ne'] using hcs

end

end Papers.arxiv_2511_00611
