module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Vu Anh, Mehmet Dik, Nguyen Viet Anh,
   "Lipschitz Bounds for Persistent Laplacian Eigenvalues under One-Simplex Insertions",
   arXiv:2506.21352 (v1), https://arxiv.org/abs/2506.21352. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2506_21352.SimplexInsertion

/-!
# Gram–Schmidt Rank-One Block Decomposition of Up-Persistent Laplacians

Ambient rank-one update identity and Gram–Schmidt orthonormal basis matrix decompositions for
up-persistent Laplacians under inserting a single `(k + 1)`-simplex `σ ∉ K` into a finite
simplicial complex `K`:

1. **Ambient rank-one update (`insertSimplex_ambientUpLaplacian_apply`)**:
   under the isometric chain equivalence `e : C_k(K) ≃ₗᵢ C_k(K')`,
   `e⁻¹ (L_k^{\mathrm{up}}(K') (e x)) = L_k^{\mathrm{up}}(K) x + ⟪x, u⟫ u` where
   `u = ∂_{k + 1} σ`.
2. **Redundant-boundary decomposition (`insertSimplex_upPersistentLaplacian_matrix_of_mem`)**:
   when `u = ∂_{k + 1} σ ∈ U_k(K)`, `dim U_k(K') = dim U_k(K)` and in any orthonormal basis `b`
   of `U_k(K)`, the matrix of `Δ_k^{K'}` is `M_K + uCoord ⊗ uCoord` with
   `uCoord ⬝ᵥ uCoord = k + 2 = ‖∂_{k + 1} σ‖₂²`.
3. **Gram–Schmidt block decomposition (`insertSimplex_upPersistentLaplacian_matrix_of_notMem`)**:
   when `u = ∂_{k + 1} σ ∉ U_k(K)`, `dim U_k(K') = dim U_k(K) + 1` and appending the normalized
   Gram–Schmidt orthogonal residual `(u - P_{U_k(K)} u) / ‖u - P_{U_k(K)} u‖₂` extends `b` to
   an orthonormal basis `b'` of `U_k(K')` in which `Δ_k^{K'}` has matrix
   `zeroPadMatrix M_K + uCoord ⊗ uCoord` with `uCoord ⬝ᵥ uCoord = k + 2`.

## Main declarations

- `Papers.arxiv_2506_21352.insertSimplex_ambientUpLaplacian_apply`,
- `Papers.arxiv_2506_21352.insertSimplex_upPersistentLaplacian_matrix_of_mem`,
- `Papers.arxiv_2506_21352.insertSimplex_upPersistentLaplacian_matrix_of_notMem`.

## Source correspondence

- `main.tex` (`arXiv:2506.21352v1`):
  - Section 2.3 (Equation `(1)`, lines 176–198) and Lemma 3.2 (`\label{lem:block}`, lines 300–396,
    repaired for both `∂_{k + 1} σ ∈ U_k(K)` and non-orthogonal `∂_{k + 1} σ ∉ U_k(K)`).

## Formalization Notes

- In Lemma 3.2, the source assumes `U_k'(r) = U_k(r) ⊕ ⟨∂σ⟩` and defines
  `e_{m+1} := u / ‖u‖₂` as an orthonormal basis vector orthogonal to `U_k(r)`. In fact, when
  `∂_{k+1} σ ∈ U_k(r)`, `U_k'(r) = U_k(r)` has dimension `m`; when `∂_{k+1} σ ∉ U_k(r)`, `u` need
  not be orthogonal to `U_k(r)`, and `e_{m+1}` must be formed by Gram–Schmidt projection
  `(u - P_{U_k(r)} u) / ‖u - P_{U_k(r)} u‖₂`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2506_21352

open scoped BigOperators InnerProductSpace Matrix
open AbstractSimplicialComplex Matrix

section RankOneDecomposition

variable {V : Type*} [LinearOrder V] (K : AbstractSimplicialComplex V)
  [Finite (TauCeti.SetLike.Face K)]

private def insertSimplexSuccCellEquiv {k : ℕ} (σ : Finset V) (hcard : σ.card = k + 2)
    (hσ : σ.Nonempty) (hnotMem : σ ∉ K)
    (hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ K) :
    Option (K.RealizationCell (k + 1)) ≃
      (insertSimplex K σ hσ hfaces).RealizationCell (k + 1) where
  toFun o := match o with
    | none => ⟨⟨σ, (mem_insertSimplex_iff).mpr (Or.inl rfl)⟩, hcard⟩
    | some c => ⟨⟨c.1.1, (mem_insertSimplex_iff).mpr (Or.inr c.1.2)⟩, c.2⟩
  invFun c' :=
    if h : c'.1.1 = σ then none
    else some ⟨⟨c'.1.1, ((mem_insertSimplex_iff).mp c'.1.2).resolve_left h⟩, c'.2⟩
  left_inv o := by
    cases o with
    | none => simp
    | some c =>
      have hne : c.1.1 ≠ σ := fun h ↦ hnotMem (h ▸ c.1.2)
      simp [hne]
  right_inv c' := by
    by_cases h : c'.1.1 = σ
    · simp only [h, ↓reduceDIte]
      exact RealizationCell.ext h.symm
    · simp [h]

private theorem vertexEmbedding_eq_of_mem_of_strictMono {ι : Type*} [LinearOrder ι]
    {L : AbstractSimplicialComplex ι} {n : ℕ} (c : RealizationCell L n)
    (g : Fin (n + 1) → ι) (hmem : ∀ i, g i ∈ c.1.1) (hmono : StrictMono g) :
    ⇑c.vertexEmbedding = g := by
  have himg : Finset.univ.image c.vertexEmbedding = Finset.univ.image g := by
    rw [c.image_vertexEmbedding]
    exact (Finset.eq_of_subset_of_card_le
      (fun x hx ↦ by obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; exact hmem i)
      (by rw [c.2, Finset.card_image_of_injective _ hmono.injective, Finset.card_fin])).symm
  have hfg : ∀ i, ∃ j, c.vertexEmbedding i = g j := fun i ↦ by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp
      (himg ▸ Finset.mem_image_of_mem c.vertexEmbedding (Finset.mem_univ i))
    exact ⟨j, hj.symm⟩
  let eFun : Fin (n + 1) → Fin (n + 1) := fun i ↦ (hfg i).choose
  have he : ∀ i, g (eFun i) = c.vertexEmbedding i := fun i ↦ (hfg i).choose_spec.symm
  have hem : StrictMono eFun := fun i j hij ↦ by
    by_contra hnot
    have hgle : g (eFun j) ≤ g (eFun i) := hmono.monotone (le_of_not_gt hnot)
    rw [he, he] at hgle
    exact not_lt_of_ge hgle (c.strictMono_vertexEmbedding hij)
  have hid : eFun = id := hem.eq_id
  funext i
  rw [← he i, hid, id]

private lemma chainBoundary_insertSimplex_none {k : ℕ} (σ : Finset V) (hcard : σ.card = k + 2)
    (hσ : σ.Nonempty) (hnotMem : σ ∉ K)
    (hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ K) :
    let K' := insertSimplex K σ hσ hfaces
    let e := insertSimplexHilbertChainEquiv K σ hcard hσ hfaces
    let eSucc := insertSimplexSuccCellEquiv K σ hcard hσ hnotMem hfaces
    chainBoundary K' k (K'.hilbertBasis (k + 1) (eSucc none)) =
      e (boundaryChain K σ hcard hfaces) := by
  intro K' e eSucc
  rw [chainBoundary_hilbertBasis K' k (eSucc none),
    boundaryChain_def K σ hcard hfaces, map_sum]
  have hve : ⇑(eSucc none).vertexEmbedding = σ.orderEmbOfFin hcard :=
    vertexEmbedding_eq_of_mem_of_strictMono (eSucc none) (σ.orderEmbOfFin hcard)
      (fun j ↦ Finset.orderEmbOfFin_mem σ hcard j) (σ.orderEmbOfFin hcard).strictMono
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, insertSimplexHilbertChainEquiv_hilbertBasis]
  congr 1
  refine congrArg (K'.hilbertBasis k) (RealizationCell.ext ?_)
  have hval : (eSucc none).1.1 = σ := rfl
  simp [RealizationCell.face_val, hval, congrFun hve j]

private lemma chainBoundary_insertSimplex_some {k : ℕ} (σ : Finset V) (hcard : σ.card = k + 2)
    (hσ : σ.Nonempty) (hnotMem : σ ∉ K)
    (hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ K) (c : K.RealizationCell (k + 1)) :
    let K' := insertSimplex K σ hσ hfaces
    let e := insertSimplexHilbertChainEquiv K σ hcard hσ hfaces
    let eSucc := insertSimplexSuccCellEquiv K σ hcard hσ hnotMem hfaces
    chainBoundary K' k (K'.hilbertBasis (k + 1) (eSucc (some c))) =
      e (chainBoundary K k (K.hilbertBasis (k + 1) c)) := by
  intro K' e eSucc
  rw [chainBoundary_hilbertBasis K' k (eSucc (some c)),
    chainBoundary_hilbertBasis K k c, map_sum]
  have hve : ⇑(eSucc (some c)).vertexEmbedding = c.vertexEmbedding :=
    vertexEmbedding_eq_of_mem_of_strictMono (eSucc (some c)) c.vertexEmbedding
      (fun j ↦ c.vertexEmbedding_mem j) c.strictMono_vertexEmbedding
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, insertSimplexHilbertChainEquiv_hilbertBasis]
  congr 1
  refine congrArg (K'.hilbertBasis k) (RealizationCell.ext ?_)
  have hval : (eSucc (some c)).1.1 = c.1.1 := rfl
  simp [RealizationCell.face_val, hval, congrFun hve j]

/-- **Ambient rank-one update identity**: under inserting a `(k + 1)`-simplex `σ ∉ K`, the
ambient up-Laplacian `L_k^{\mathrm{up}}(K')` (transported to `C_k(K)`) equals
`L_k^{\mathrm{up}}(K) + u ⊗ u` where `u = ∂_{k + 1} σ`. -/
theorem insertSimplex_ambientUpLaplacian_apply {k : ℕ} (σ : Finset V) (hcard : σ.card = k + 2)
    (hnotMem : σ ∉ K) (hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ K)
    (x : K.HilbertChain k) :
    let hσ : σ.Nonempty := Finset.card_pos.mp (by omega)
    let K' := insertSimplex K σ hσ hfaces
    let e := insertSimplexHilbertChainEquiv K σ hcard hσ hfaces
    let u := boundaryChain K σ hcard hfaces
    e.symm (ambientUpLaplacian K' k (e x)) =
      ambientUpLaplacian K k x + ⟪x, u⟫_ℝ • u := by
  intro hσ K' e u
  let eSucc := insertSimplexSuccCellEquiv K σ hcard hσ hnotMem hfaces
  have hcσ_bd := chainBoundary_insertSimplex_none K σ hcard hσ hnotMem hfaces
  have hsome_bd := chainBoundary_insertSimplex_some K σ hcard hσ hnotMem hfaces
  let := Fintype.ofFinite (K'.RealizationCell (k + 1))
  let := Fintype.ofFinite (K.RealizationCell (k + 1))
  have hadj_K : ContinuousLinearMap.adjoint (chainBoundary K k) x =
      ∑ c : K.RealizationCell (k + 1),
        ⟪chainBoundary K k (K.hilbertBasis (k + 1) c), x⟫_ℝ • K.hilbertBasis (k + 1) c := by
    ext c
    rw [lp.coeFn_sum, Finset.sum_apply]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single c]
    · rw [K.hilbertBasis_apply_self, mul_one, ← K.inner_hilbertBasis_left (k + 1) c,
        ContinuousLinearMap.adjoint_inner_right]
    · intro d _ hdc
      rw [K.hilbertBasis_apply_of_ne (k + 1) hdc.symm, mul_zero]
    · simp
  have hadj_K' : ContinuousLinearMap.adjoint (chainBoundary K' k) (e x) =
      ⟪e u, e x⟫_ℝ • K'.hilbertBasis (k + 1) (eSucc none) +
        ∑ c : K.RealizationCell (k + 1),
          ⟪e (chainBoundary K k (K.hilbertBasis (k + 1) c)), e x⟫_ℝ •
            K'.hilbertBasis (k + 1) (eSucc (some c)) := by
    have hsum_all : ContinuousLinearMap.adjoint (chainBoundary K' k) (e x) =
        ∑ c' : K'.RealizationCell (k + 1),
          ⟪chainBoundary K' k (K'.hilbertBasis (k + 1) c'), e x⟫_ℝ •
            K'.hilbertBasis (k + 1) c' := by
      ext c'
      rw [lp.coeFn_sum, Finset.sum_apply]
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single c']
      · rw [K'.hilbertBasis_apply_self, mul_one, ← K'.inner_hilbertBasis_left (k + 1) c',
          ContinuousLinearMap.adjoint_inner_right]
      · intro d' _ hd'c'
        rw [K'.hilbertBasis_apply_of_ne (k + 1) hd'c'.symm, mul_zero]
      · simp
    have hsum_opt : (∑ c' : K'.RealizationCell (k + 1),
        ⟪chainBoundary K' k (K'.hilbertBasis (k + 1) c'), e x⟫_ℝ •
          K'.hilbertBasis (k + 1) c') =
        ∑ o : Option (K.RealizationCell (k + 1)),
          ⟪chainBoundary K' k (K'.hilbertBasis (k + 1) (eSucc o)), e x⟫_ℝ •
            K'.hilbertBasis (k + 1) (eSucc o) :=
      (Fintype.sum_equiv eSucc _ (fun c' ↦
        ⟪chainBoundary K' k (K'.hilbertBasis (k + 1) c'), e x⟫_ℝ •
          K'.hilbertBasis (k + 1) c') fun _ ↦ rfl).symm
    rw [hsum_all, hsum_opt, Fintype.sum_option, hcσ_bd]
    congr 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hsome_bd c]
  rw [ambientUpLaplacian_apply, hadj_K', map_add, map_smul, hcσ_bd, map_sum]
  have hsum_map : (∑ c : K.RealizationCell (k + 1),
      chainBoundary K' k (⟪e (chainBoundary K k (K.hilbertBasis (k + 1) c)), e x⟫_ℝ •
        K'.hilbertBasis (k + 1) (eSucc (some c)))) =
      e (ambientUpLaplacian K k x) := by
    rw [ambientUpLaplacian_apply, hadj_K, map_sum, map_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [map_smul, map_smul, map_smul, hsome_bd c, e.inner_map_map]
  rw [hsum_map, e.inner_map_map, map_add, map_smul, e.symm_apply_apply, e.symm_apply_apply,
    real_inner_comm u x, add_comm]

private lemma image_upImageSubmodule_insertSimplex {k : ℕ} (σ : Finset V)
    (hcard : σ.card = k + 2) (hσ : σ.Nonempty) (hnotMem : σ ∉ K)
    (hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ K) :
    let K' := insertSimplex K σ hσ hfaces
    let e := insertSimplexHilbertChainEquiv K σ hcard hσ hfaces
    let u := boundaryChain K σ hcard hfaces
    (upImageSubmodule K' k).map e.symm.toLinearMap =
      upImageSubmodule K k ⊔ Submodule.span ℝ {u} := by
  intro K' e u
  let eSucc := insertSimplexSuccCellEquiv K σ hcard hσ hnotMem hfaces
  have hcσ_bd := chainBoundary_insertSimplex_none K σ hcard hσ hnotMem hfaces
  have hsome_bd := chainBoundary_insertSimplex_some K σ hcard hσ hnotMem hfaces
  let := Fintype.ofFinite (K'.RealizationCell (k + 1))
  let := Fintype.ofFinite (K.RealizationCell (k + 1))
  apply le_antisymm
  · rintro z ⟨y', ⟨x', rfl⟩, rfl⟩
    have hx' : x' = x' (eSucc none) • K'.hilbertBasis (k + 1) (eSucc none) +
        ∑ c : K.RealizationCell (k + 1),
          x' (eSucc (some c)) • K'.hilbertBasis (k + 1) (eSucc (some c)) := by
      ext c'
      rw [← eSucc.apply_symm_apply c']
      cases eSucc.symm c' with
      | none =>
        simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          hilbertBasis_apply_self, mul_one, lp.coeFn_sum, Finset.sum_apply]
        have hzero : (∑ c : K.RealizationCell (k + 1),
            x' (eSucc (some c)) * K'.hilbertBasis (k + 1) (eSucc (some c)) (eSucc none)) = 0 :=
          Finset.sum_eq_zero fun c _ ↦ by
            rw [K'.hilbertBasis_apply_of_ne (k + 1) (by simp [eSucc.injective.ne_iff]), mul_zero]
        rw [hzero, add_zero]
      | some c =>
        simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          lp.coeFn_sum, Finset.sum_apply]
        have h1 : x' (eSucc none) * K'.hilbertBasis (k + 1) (eSucc none) (eSucc (some c)) = 0 := by
          rw [K'.hilbertBasis_apply_of_ne (k + 1) (by simp [eSucc.injective.ne_iff]), mul_zero]
        rw [h1, zero_add, Finset.sum_eq_single c]
        · rw [K'.hilbertBasis_apply_self, mul_one]
        · intro d _ hdc
          rw [K'.hilbertBasis_apply_of_ne (k + 1) (by simp [eSucc.injective.ne_iff, hdc.symm]),
            mul_zero]
        · simp
    have hbd_x' : e.symm (chainBoundary K' k x') =
        x' (eSucc none) • u +
          ∑ c : K.RealizationCell (k + 1),
            x' (eSucc (some c)) • chainBoundary K k (K.hilbertBasis (k + 1) c) := by
      have hcb_x' : chainBoundary K' k x' =
          x' (eSucc none) • e u +
            ∑ c : K.RealizationCell (k + 1),
              x' (eSucc (some c)) • e (chainBoundary K k (K.hilbertBasis (k + 1) c)) := by
        conv_lhs => rw [hx']
        rw [map_add, map_smul, hcσ_bd, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [map_smul, hsome_bd c]
      rw [hcb_x']
      simp only [map_add, map_smul, e.symm_apply_apply, map_sum]
    change e.symm (chainBoundary K' k x') ∈ upImageSubmodule K k ⊔ Submodule.span ℝ {u}
    rw [hbd_x']
    refine Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)))
      (Submodule.mem_sup_left ?_)
    refine ⟨∑ c : K.RealizationCell (k + 1),
      x' (eSucc (some c)) • K.hilbertBasis (k + 1) c, ?_⟩
    rw [ContinuousLinearMap.coe_coe, map_sum]
    refine Finset.sum_congr rfl fun c _ ↦ map_smul _ _ _
  · refine sup_le ?_ ?_
    · rintro z ⟨y, rfl⟩
      have hy : y = ∑ c : K.RealizationCell (k + 1), y c • K.hilbertBasis (k + 1) c := by
        ext c
        rw [lp.coeFn_sum, Finset.sum_apply]
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single c]
        · rw [K.hilbertBasis_apply_self, mul_one]
        · intro d _ hdc
          rw [K.hilbertBasis_apply_of_ne (k + 1) hdc.symm, mul_zero]
        · simp
      let y' : K'.HilbertChain (k + 1) :=
        ∑ c : K.RealizationCell (k + 1), y c • K'.hilbertBasis (k + 1) (eSucc (some c))
      refine ⟨e (chainBoundary K k y), ⟨y', ?_⟩, e.symm_apply_apply _⟩
      rw [ContinuousLinearMap.coe_coe, hy, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [map_smul, map_smul, map_smul, hsome_bd c]
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact ⟨e u, ⟨K'.hilbertBasis (k + 1) (eSucc none), hcσ_bd⟩, e.symm_apply_apply u⟩

private def upImageInsertEquiv {k : ℕ} (σ : Finset V) (hcard : σ.card = k + 2)
    (hσ : σ.Nonempty) (hnotMem : σ ∉ K)
    (hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ K) :
    (upImageSubmodule K k ⊔ Submodule.span ℝ {boundaryChain K σ hcard hfaces} :
      Submodule ℝ (K.HilbertChain k)) ≃ₗᵢ[ℝ]
      upImageSubmodule (insertSimplex K σ hσ hfaces) k := by
  let K' := insertSimplex K σ hσ hfaces
  let e := insertSimplexHilbertChainEquiv K σ hcard hσ hfaces
  have himg := image_upImageSubmodule_insertSimplex K σ hcard hσ hnotMem hfaces
  refine
    { toFun := fun x ↦ ⟨e x.1, by
        have hx : x.1 ∈ (upImageSubmodule K' k).map e.symm.toLinearMap := by
          rw [himg]
          exact x.2
        obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hx
        have hy' : y = e x.1 := by
          rw [← hyx]
          exact (e.apply_symm_apply y).symm
        exact hy' ▸ hy⟩
      invFun := fun y ↦ ⟨e.symm y.1, by
        rw [← himg]
        exact Submodule.mem_map_of_mem y.2⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul e _ _)
      norm_map' := fun x ↦ e.norm_map x.1 }

/-- **Rank-one update matrix (case `∂_{k + 1} σ ∈ U_k(K)`)**: when the boundary of the newly
inserted `(k + 1)`-simplex `σ` already lies in `U_k(K)`, `U_k(K')` has the same dimension
`m = \dim U_k(K)`, and in any orthonormal basis `b` of `U_k(K)` the matrix of `Δ_k^{K'}` is
`M + uCoord ⊗ uCoord` with `uCoord ⬝ᵥ uCoord = k + 2 = ‖∂_{k + 1} σ‖₂²`. -/
theorem insertSimplex_upPersistentLaplacian_matrix_of_mem {k : ℕ} (σ : Finset V)
    (hcard : σ.card = k + 2) (hnotMem : σ ∉ K)
    (hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ K)
    (hu : boundaryChain K σ hcard hfaces ∈ upImageSubmodule K k)
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ (upImageSubmodule K k)) :
    let hσ : σ.Nonempty := Finset.card_pos.mp (by omega)
    let K' := insertSimplex K σ hσ hfaces
    upDim K' k = upDim K k ∧
      ∃ (b' : OrthonormalBasis (Fin m) ℝ (upImageSubmodule K' k)) (uCoord : Fin m → ℝ),
        uCoord ⬝ᵥ uCoord = (k + 2 : ℝ) ∧
        upLaplacianMatrix K' k b' =
          upLaplacianMatrix K k b + Matrix.vecMulVec uCoord uCoord := by
  intro hσ K'
  let e := insertSimplexHilbertChainEquiv K σ hcard hσ hfaces
  let u := boundaryChain K σ hcard hfaces
  let eU0 : upImageSubmodule K k ≃ₗᵢ[ℝ]
      (upImageSubmodule K k ⊔ Submodule.span ℝ {u} : Submodule ℝ (K.HilbertChain k)) :=
    { toFun := fun x ↦ ⟨x.1, Submodule.mem_sup_left x.2⟩
      invFun := fun y ↦ ⟨y.1, by
        obtain ⟨a, ha, w, hw, hab⟩ := Submodule.mem_sup.mp y.2
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw
        exact hab ▸ Submodule.add_mem _ ha (Submodule.smul_mem _ r hu)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun _ ↦ rfl }
  let eU : upImageSubmodule K k ≃ₗᵢ[ℝ] upImageSubmodule K' k :=
    eU0.trans (upImageInsertEquiv K σ hcard hσ hnotMem hfaces)
  have hdim : upDim K' k = upDim K k := by
    rw [upDim_def, upDim_def]
    exact eU.toLinearEquiv.finrank_eq.symm
  let b' : OrthonormalBasis (Fin m) ℝ (upImageSubmodule K' k) := b.map eU
  let uCoord : Fin m → ℝ := fun p ↦ ⟪u, (b p).1⟫_ℝ
  have hu_dot : uCoord ⬝ᵥ uCoord = (k + 2 : ℝ) := by
    have hparseval := b.sum_sq_norm_inner_right ⟨u, hu⟩
    have hsum_eq : uCoord ⬝ᵥ uCoord =
        ∑ p : Fin m, ‖⟪b p, (⟨u, hu⟩ : upImageSubmodule K k)⟫_ℝ‖ ^ 2 := by
      simp only [dotProduct, uCoord, Real.norm_eq_abs, sq_abs]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [sq]
      change ⟪u, (b p).1⟫_ℝ * ⟪u, (b p).1⟫_ℝ = ⟪(b p).1, u⟫_ℝ * ⟪(b p).1, u⟫_ℝ
      rw [real_inner_comm u (b p).1]
    rw [hsum_eq, hparseval]
    exact norm_sq_boundaryChain K σ hcard hfaces
  have hmat : upLaplacianMatrix K' k b' =
      upLaplacianMatrix K k b + Matrix.vecMulVec uCoord uCoord := by
    ext p q
    simp only [upLaplacianMatrix_apply, Matrix.add_apply, Matrix.vecMulVec_apply, b',
      OrthonormalBasis.map_apply, eU, LinearIsometryEquiv.trans_apply, eU0, upImageInsertEquiv]
    change ⟪ambientUpLaplacian K' k (e (b q).1), e (b p).1⟫_ℝ =
      ⟪ambientUpLaplacian K k (b q).1, (b p).1⟫_ℝ + uCoord p * uCoord q
    have hrew : ambientUpLaplacian K' k (e (b q).1) =
        e (e.symm (ambientUpLaplacian K' k (e (b q).1))) :=
      (e.apply_symm_apply _).symm
    rw [hrew, e.inner_map_map,
      insertSimplex_ambientUpLaplacian_apply K σ hcard hnotMem hfaces (b q).1,
      inner_add_left, real_inner_smul_left]
    congr 1
    rw [mul_comm]
    congr 1
    exact real_inner_comm _ _
  exact ⟨hdim, b', uCoord, hu_dot, hmat⟩

/-- **Gram–Schmidt block decomposition (case `∂_{k + 1} σ ∉ U_k(K)`)**: when
`u = ∂_{k + 1} σ ∉ U_k(K)`, `U_k(K')` has dimension `m + 1`, and Gram–Schmidt orthogonalization
of `u` against any orthonormal basis `b` of `U_k(K)` produces an orthonormal basis `b'` of
`U_k(K')` in which the matrix of `Δ_k^{K'}` is `zeroPadMatrix M_K + uCoord ⊗ uCoord` with
`uCoord ⬝ᵥ uCoord = k + 2 = ‖∂_{k + 1} σ‖₂²`. -/
theorem insertSimplex_upPersistentLaplacian_matrix_of_notMem {k : ℕ} (σ : Finset V)
    (hcard : σ.card = k + 2) (hnotMem : σ ∉ K)
    (hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ K)
    (hu : boundaryChain K σ hcard hfaces ∉ upImageSubmodule K k)
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ (upImageSubmodule K k)) :
    let hσ : σ.Nonempty := Finset.card_pos.mp (by omega)
    let K' := insertSimplex K σ hσ hfaces
    upDim K' k = upDim K k + 1 ∧
      ∃ (b' : OrthonormalBasis (Fin (m + 1)) ℝ (upImageSubmodule K' k))
        (uCoord : Fin (m + 1) → ℝ),
        uCoord ⬝ᵥ uCoord = (k + 2 : ℝ) ∧
        upLaplacianMatrix K' k b' =
          zeroPadMatrix (upLaplacianMatrix K k b) + Matrix.vecMulVec uCoord uCoord := by
  intro hσ K'
  let e := insertSimplexHilbertChainEquiv K σ hcard hσ hfaces
  let u := boundaryChain K σ hcard hfaces
  let U := upImageSubmodule K k
  let uPar : K.HilbertChain k := U.starProjection u
  have huPar_mem : uPar ∈ U := U.starProjection_apply_mem u
  let uPerp : K.HilbertChain k := u - uPar
  have huPerp_ne : uPerp ≠ 0 := fun h ↦ by
    have heq : u = uPar := sub_eq_zero.mp h
    exact hu (by change u ∈ U; rw [heq]; exact huPar_mem)
  have huPerp_orth : uPerp ∈ Uᗮ := U.sub_starProjection_mem_orthogonal u
  let eLast : K.HilbertChain k := ‖uPerp‖⁻¹ • uPerp
  have heLast_norm : ‖eLast‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr huPerp_ne)]
  have heLast_orth : eLast ∈ Uᗮ := Submodule.smul_mem Uᗮ _ huPerp_orth
  let U' : Submodule ℝ (K.HilbertChain k) := U ⊔ Submodule.span ℝ {u}
  have hU'_eq : U' = U ⊔ Submodule.span ℝ {eLast} := by
    apply le_antisymm
    · refine sup_le le_sup_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
      have hu_eq : u = uPar + ‖uPerp‖ • eLast := by
        simp only [eLast, uPerp, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr huPerp_ne),
          one_smul, add_sub_cancel]
      rw [hu_eq]
      exact Submodule.add_mem _ (Submodule.mem_sup_left huPar_mem)
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
    · refine sup_le le_sup_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
      refine Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self u))
        (Submodule.mem_sup_left huPar_mem))
  let v' : Fin (m + 1) → U' := Fin.lastCases
    ⟨eLast, hU'_eq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self eLast)⟩
    (fun i ↦ ⟨(b i).1, Submodule.mem_sup_left (b i).2⟩)
  have hv'_ortho : Orthonormal ℝ v' := by
    rw [orthonormal_iff_ite]
    intro p q
    induction p using Fin.lastCases with
    | last =>
      induction q using Fin.lastCases with
      | last =>
        simp [v', heLast_norm]
      | cast j =>
        have hne : Fin.last m ≠ j.castSucc := Fin.ne_of_gt (Fin.castSucc_lt_last j)
        simp only [hne, ↓reduceIte, v', Fin.lastCases_last, Fin.lastCases_castSucc]
        change ⟪eLast, (b j).1⟫_ℝ = 0
        exact Submodule.inner_left_of_mem_orthogonal (b j).2 heLast_orth
    | cast i =>
      induction q using Fin.lastCases with
      | last =>
        have hne : i.castSucc ≠ Fin.last m := Fin.ne_of_lt (Fin.castSucc_lt_last i)
        simp only [hne, ↓reduceIte, v', Fin.lastCases_last, Fin.lastCases_castSucc]
        change ⟪(b i).1, eLast⟫_ℝ = 0
        exact Submodule.inner_right_of_mem_orthogonal (b i).2 heLast_orth
      | cast j =>
        have hij : (i.castSucc = j.castSucc) ↔ (i = j) := Fin.castSucc_inj
        simp_rw [hij]
        simp only [v', Fin.lastCases_castSucc]
        change ⟪(b i).1, (b j).1⟫_ℝ = if i = j then 1 else 0
        exact (orthonormal_iff_ite.mp b.orthonormal) i j
  have hv'_span : Submodule.span ℝ (Set.range v') = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨z, hz⟩ _
    have hz' : z ∈ U ⊔ Submodule.span ℝ {eLast} := hU'_eq ▸ hz
    obtain ⟨x, hxU, y, hyS, rfl⟩ := Submodule.mem_sup.mp hz'
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hyS
    have hx_sum : (⟨x, Submodule.mem_sup_left hxU⟩ : U') =
        ∑ i : Fin m, b.repr ⟨x, hxU⟩ i • v' i.castSucc := by
      ext1
      simp only [Submodule.coe_sum, SetLike.val_smul, v', Fin.lastCases_castSucc]
      have hrep : (∑ i : Fin m, b.repr ⟨x, hxU⟩ i • (b i : K.HilbertChain k)) = x := by
        simpa [Submodule.coe_sum, SetLike.val_smul] using
          congrArg Subtype.val (b.sum_repr ⟨x, hxU⟩)
      exact hrep.symm
    have he_eq : (⟨x + c • eLast, hz⟩ : U') =
        (⟨x, Submodule.mem_sup_left hxU⟩ : U') + c • v' (Fin.last m) := by
      ext1
      simp [v']
    rw [he_eq, hx_sum]
    refine Submodule.add_mem _
      (Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.castSucc, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.last m, rfl⟩))
  let bU' : OrthonormalBasis (Fin (m + 1)) ℝ U' :=
    OrthonormalBasis.mk hv'_ortho (top_le_iff.mpr hv'_span)
  let eU := upImageInsertEquiv K σ hcard hσ hnotMem hfaces
  let b' : OrthonormalBasis (Fin (m + 1)) ℝ (upImageSubmodule K' k) := bU'.map eU
  have hm : upDim K k = m := by
    rw [upDim_def, Module.finrank_eq_card_basis b.toBasis, Fintype.card_fin]
  have hdim : upDim K' k = upDim K k + 1 := by
    rw [upDim_def, ← eU.toLinearEquiv.finrank_eq, Module.finrank_eq_card_basis bU'.toBasis,
      Fintype.card_fin, hm]
  let uCoord : Fin (m + 1) → ℝ := fun p ↦ ⟪u, (v' p).1⟫_ℝ
  have hu_dot : uCoord ⬝ᵥ uCoord = (k + 2 : ℝ) := by
    have hparseval := bU'.sum_sq_norm_inner_right
      ⟨u, Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)⟩
    have hsum_eq : uCoord ⬝ᵥ uCoord =
        ∑ p : Fin (m + 1), ‖⟪bU' p, (⟨u, Submodule.mem_sup_right
          (Submodule.mem_span_singleton_self u)⟩ : U')⟫_ℝ‖ ^ 2 := by
      simp only [dotProduct, uCoord, Real.norm_eq_abs, sq_abs]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hbU'p : bU' p = v' p := congrFun (OrthonormalBasis.coe_mk hv'_ortho _) p
      rw [hbU'p, sq]
      change ⟪u, (v' p).1⟫_ℝ * ⟪u, (v' p).1⟫_ℝ = ⟪(v' p).1, u⟫_ℝ * ⟪(v' p).1, u⟫_ℝ
      rw [real_inner_comm (v' p).1 u]
    rw [hsum_eq, hparseval]
    exact norm_sq_boundaryChain K σ hcard hfaces
  have hmat : upLaplacianMatrix K' k b' =
      zeroPadMatrix (upLaplacianMatrix K k b) + Matrix.vecMulVec uCoord uCoord := by
    ext p q
    have hbU'p : bU' p = v' p := congrFun (OrthonormalBasis.coe_mk hv'_ortho _) p
    have hbU'q : bU' q = v' q := congrFun (OrthonormalBasis.coe_mk hv'_ortho _) q
    have hlhs : upLaplacianMatrix K' k b' p q =
        ⟪ambientUpLaplacian K k (v' q).1, (v' p).1⟫_ℝ + uCoord p * uCoord q := by
      simp only [upLaplacianMatrix_apply, b', OrthonormalBasis.map_apply, hbU'p, hbU'q,
        eU, upImageInsertEquiv]
      change ⟪ambientUpLaplacian K' k (e (v' q).1), e (v' p).1⟫_ℝ =
        ⟪ambientUpLaplacian K k (v' q).1, (v' p).1⟫_ℝ + uCoord p * uCoord q
      have hrew : ambientUpLaplacian K' k (e (v' q).1) =
          e (e.symm (ambientUpLaplacian K' k (e (v' q).1))) :=
        (e.apply_symm_apply _).symm
      rw [hrew, e.inner_map_map,
        insertSimplex_ambientUpLaplacian_apply K σ hcard hnotMem hfaces (v' q).1,
        inner_add_left, real_inner_smul_left]
      congr 1
      rw [mul_comm]
      congr 1
      exact real_inner_comm _ _
    rw [hlhs, Matrix.add_apply, Matrix.vecMulVec_apply]
    congr 1
    rw [zeroPadMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply]
    have hcast : ∀ i : Fin m, finSumFinEquiv.symm i.castSucc = Sum.inl i :=
      fun i ↦ finSumFinEquiv_symm_apply_castSucc i
    induction p using Fin.lastCases with
    | last =>
      induction q using Fin.lastCases with
      | last =>
        have h0 : ambientUpLaplacian K k eLast = 0 :=
          ambientUpLaplacian_eq_zero_of_mem_orthogonal K k heLast_orth
        simp only [v', Fin.lastCases_last, finSumFinEquiv_symm_last, Matrix.fromBlocks_apply₂₂,
          Matrix.zero_apply]
        rw [h0, inner_zero_left]
      | cast j =>
        have h0 : ⟪ambientUpLaplacian K k (b j).1, eLast⟫_ℝ = 0 :=
          Submodule.inner_right_of_mem_orthogonal
            (ambientUpLaplacian_mem_upImageSubmodule K k (b j).1) heLast_orth
        simp only [v', Fin.lastCases_last, Fin.lastCases_castSucc, finSumFinEquiv_symm_last, hcast,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        exact h0
    | cast i =>
      induction q using Fin.lastCases with
      | last =>
        have h0 : ambientUpLaplacian K k eLast = 0 :=
          ambientUpLaplacian_eq_zero_of_mem_orthogonal K k heLast_orth
        simp only [v', Fin.lastCases_last, Fin.lastCases_castSucc, finSumFinEquiv_symm_last, hcast,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        rw [h0, inner_zero_left]
      | cast j =>
        simp [v', hcast, upLaplacianMatrix_apply, coe_upPersistentLaplacian_apply]
  exact ⟨hdim, b', uCoord, hu_dot, hmat⟩

end RankOneDecomposition

end Papers.arxiv_2506_21352
