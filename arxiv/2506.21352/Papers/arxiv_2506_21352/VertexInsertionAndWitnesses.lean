module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Vu Anh, Mehmet Dik, Nguyen Viet Anh,
   "Lipschitz Bounds for Persistent Laplacian Eigenvalues under One-Simplex Insertions",
   arXiv:2506.21352 (v1), https://arxiv.org/abs/2506.21352. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2506_21352.PerturbationBounds

import Papers.arxiv_2506_21352.RankOneDecomposition
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Isolated Vertex (`0`-Simplex) Insertion, Vietoris–Rips Witness, and Sharpness Witnesses

Isolated vertex (`0`-simplex) spectral invariance, intended-domain Vietoris–Rips witness,
and all-dimension sharpness witnesses:

1. **Isolated `0`-simplex (vertex) insertion (`insertIsolatedVertex`)**: adding a new isolated
   vertex `⊥` on `WithBot V` preserves `upDim K m` and all eigenvalues of `Δ_m^K` for every
   `m : ℕ` (zero spectral shift).
2. **Intended-domain non-vacuity and sharpness witnesses**:
   - `vietorisRips_threePoint_insertion_witness`: concrete 3-point metric space `{0, 1, 2} ⊂ ℝ`
     with `ComplexFiltration.vietorisRips` at radius `r = 1`.
   - `simplexBoundary_sharpness_witness`: exact attainment on
     `standardSuccSimplexBoundary k ↪ Δ^{k + 1}` for every `k : ℕ`, including `k = 2` (`3`-simplex
     tetrahedron) attaining the linear `2 ‖∂_3 σ‖₂ = 4` ceiling.

## Main declarations

- `Papers.arxiv_2506_21352.insertIsolatedVertex`,
  `Papers.arxiv_2506_21352.mem_insertIsolatedVertex_iff`,
  `Papers.arxiv_2506_21352.instFiniteFaceInsertIsolatedVertex`,
  `Papers.arxiv_2506_21352.insertIsolatedVertex_upEigenvalues_eq`.
- `Papers.arxiv_2506_21352.threeLinePoints`,
  `Papers.arxiv_2506_21352.vietorisRips_threePoint_insertion_witness`,
  `Papers.arxiv_2506_21352.simplexBoundary_sharpness_witness`.

## Source correspondence

- `main.tex` (`arXiv:2506.21352v1`):
  - Theorem 3.1 (`\label{thm:lipschitz}`, lines 257–270 & 618–654, repaired) for isolated
    `0`-simplex (vertex) insertions (`insertIsolatedVertex_upEigenvalues_eq`).
  - Section 3.1 / Figure 4 (`\label{fig:sharpness}`, lines 276–290) and Section 3.2
    (lines 651–654): `vietorisRips_threePoint_insertion_witness` and
    `simplexBoundary_sharpness_witness`.

## Formalization Notes

- See `README.md#formalization-notes` for why the two-vertex graph edge in Figure 4 and
  Section 3.2 satisfies `‖∂₁ σ‖₂ = √2 ≠ 1` and shifts by `2 < 2 √2`, whereas inserting a
  `3`-simplex tetrahedron (`k = 2`) into `∂Δ³` attains `4 = 2 ‖∂₃ σ‖₂`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2506_21352

open scoped BigOperators InnerProductSpace Matrix
open AbstractSimplicialComplex Matrix

/-! ### 1. Isolated `0`-Simplex (Vertex) Insertion -/

section IsolatedVertexInsertion

/-- Inserting a new isolated `0`-simplex (vertex `⊥`) into `K : AbstractSimplicialComplex V`
forms a complex on `WithBot V` with one additional vertex and unchanged positive-dimensional
simplices. -/
def insertIsolatedVertex {V : Type*} [DecidableEq V] (K : AbstractSimplicialComplex V) :
    AbstractSimplicialComplex (WithBot V) where
  faces := insert {⊥} (Finset.image WithBot.some '' K.faces)
  isRelLowerSet_faces := by
    rintro ρ (rfl | ⟨τ, hτ, rfl⟩)
    · refine ⟨Finset.singleton_nonempty ⊥, fun η hη hη_ne ↦ ?_⟩
      have hsub := Finset.subset_singleton_iff.mp hη
      exact Or.inl (hsub.resolve_left hη_ne.ne_empty)
    · have hτK : τ ∈ K := hτ
      refine ⟨(K.isRelLowerSet_faces hτK).1.image WithBot.some, fun η hη hη_ne ↦ Or.inr ?_⟩
      obtain ⟨η₀, hη₀_sub, rfl⟩ := Finset.subset_image_iff.mp hη
      have hη₀_ne : η₀.Nonempty := by simpa using hη₀_sub |> fun _ ↦ hη_ne
      exact ⟨η₀, (K.isRelLowerSet_faces hτK).2 hη₀_sub hη₀_ne, rfl⟩
  singleton_mem v := by
    cases v with
    | bot => exact Or.inl rfl
    | coe x => exact Or.inr ⟨{x}, K.singleton_mem x, Finset.image_singleton WithBot.some x⟩

/-- Membership characterization for `insertIsolatedVertex K`. -/
@[simp, grind =]
theorem mem_insertIsolatedVertex_iff {V : Type*} [DecidableEq V]
    {K : AbstractSimplicialComplex V} {σ : Finset (WithBot V)} :
    σ ∈ insertIsolatedVertex K ↔ σ = {⊥} ∨ ∃ τ ∈ K, Finset.image WithBot.some τ = σ :=
  Iff.rfl

/-- Finiteness of faces is preserved by `insertIsolatedVertex`. -/
instance instFiniteFaceInsertIsolatedVertex {V : Type*} [DecidableEq V]
    (K : AbstractSimplicialComplex V) [Finite (TauCeti.SetLike.Face K)] :
    Finite (TauCeti.SetLike.Face (insertIsolatedVertex K)) := by
  have hfin : (insertIsolatedVertex K).faces.Finite :=
    ((Set.toFinite K.faces).image (Finset.image WithBot.some)).insert {⊥}
  exact hfin

private def unbotImage {V : Type*} [DecidableEq V] (s : Finset (WithBot V)) : Finset V :=
  (s.subtype (fun x : WithBot V ↦ x ≠ ⊥)).image (fun x ↦ x.1.unbot x.2)

private lemma unbotImage_image_some {V : Type*} [DecidableEq V] (τ : Finset V) :
    unbotImage (Finset.image WithBot.some τ) = τ := by
  ext y
  rw [unbotImage, Finset.mem_image]
  constructor
  · rintro ⟨⟨x, hx⟩, hxsub, rfl⟩
    rw [Finset.mem_subtype, Finset.mem_image] at hxsub
    rcases hxsub with ⟨a, ha, hax⟩
    exact WithBot.coe_injective (hax.trans (WithBot.coe_unbot x hx).symm) ▸ ha
  · intro hy
    refine ⟨⟨WithBot.some y, WithBot.coe_ne_bot⟩, ?_, rfl⟩
    rw [Finset.mem_subtype, Finset.mem_image]
    exact ⟨y, hy, rfl⟩

private def mapCellIsolatedVertex {V : Type*} [DecidableEq V]
    (K : AbstractSimplicialComplex V) (q : ℕ) (c : K.RealizationCell q) :
    (insertIsolatedVertex K).RealizationCell q :=
  ⟨⟨Finset.image WithBot.some c.1.1, Or.inr ⟨c.1.1, c.1.2, rfl⟩⟩,
    by rw [Finset.card_image_of_injective _ WithBot.coe_injective, c.2]⟩

private lemma mapCellIsolatedVertex_injective {V : Type*} [DecidableEq V]
    (K : AbstractSimplicialComplex V) (q : ℕ) :
    Function.Injective (mapCellIsolatedVertex K q) := by
  intro c₁ c₂ h
  have himg : Finset.image WithBot.some c₁.1.1 = Finset.image WithBot.some c₂.1.1 :=
    congrArg (fun d : (insertIsolatedVertex K).RealizationCell q ↦ d.1.1) h
  exact RealizationCell.ext (Finset.image_injective WithBot.coe_injective himg)

private def succCellEquivIsolatedVertex {V : Type*} [DecidableEq V]
    (K : AbstractSimplicialComplex V) (k : ℕ) :
    K.RealizationCell (k + 1) ≃ (insertIsolatedVertex K).RealizationCell (k + 1) where
  toFun := mapCellIsolatedVertex K (k + 1)
  invFun c' := ⟨⟨unbotImage c'.1.1, by
    rcases c'.1.2 with hnone | ⟨τ, hτ, hτ_eq⟩
    · have hc := c'.2
      rw [hnone, Finset.card_singleton] at hc
      omega
    · rw [← hτ_eq, unbotImage_image_some]
      exact hτ⟩, by
    rcases c'.1.2 with hnone | ⟨τ, _, hτ_eq⟩
    · have hc := c'.2
      rw [hnone, Finset.card_singleton] at hc
      omega
    · have hunbot : unbotImage c'.1.1 = τ := by rw [← hτ_eq, unbotImage_image_some]
      have hc := c'.2
      rw [← hτ_eq, Finset.card_image_of_injective _ WithBot.coe_injective] at hc
      simpa only [hunbot] using hc⟩
  left_inv c := RealizationCell.ext (unbotImage_image_some c.1.1)
  right_inv c' := by
    refine RealizationCell.ext ?_
    rcases c'.1.2 with hnone | ⟨τ, _, hτ_eq⟩
    · have hc := c'.2
      rw [hnone, Finset.card_singleton] at hc
      omega
    · simp [mapCellIsolatedVertex, ← hτ_eq, unbotImage_image_some]

private lemma mapCellIsolatedVertex_face {V : Type*} [LinearOrder V]
    (K : AbstractSimplicialComplex V) (k : ℕ) (c : K.RealizationCell (k + 1)) (j : Fin (k + 2)) :
    (mapCellIsolatedVertex K (k + 1) c).face j = mapCellIsolatedVertex K k (c.face j) := by
  refine RealizationCell.ext ?_
  let emb' : Fin (k + 2) ↪o WithBot V :=
    ⟨⟨fun i ↦ WithBot.some (c.vertexEmbedding i),
      WithBot.coe_injective.comp c.vertexEmbedding.injective⟩,
      fun {_ _} ↦ WithBot.coe_le_coe.trans c.strictMono_vertexEmbedding.le_iff_le⟩
  have hemb' : ⇑(mapCellIsolatedVertex K (k + 1) c).vertexEmbedding = emb' := by
    have himg : Finset.univ.image (mapCellIsolatedVertex K (k + 1) c).vertexEmbedding =
        Finset.univ.image emb' := by
      rw [(mapCellIsolatedVertex K (k + 1) c).image_vertexEmbedding]
      change Finset.image WithBot.some c.1.1 = _
      rw [← c.image_vertexEmbedding, Finset.image_image]
      rfl
    have hfg : ∀ i, ∃ r, (mapCellIsolatedVertex K (k + 1) c).vertexEmbedding i = emb' r :=
      fun i ↦ by
        obtain ⟨r, -, hr⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_image_of_mem _
          (Finset.mem_univ i))
        exact ⟨r, hr.symm⟩
    let f : Fin (k + 2) → Fin (k + 2) := fun i ↦ (hfg i).choose
    have hf : ∀ i, emb' (f i) = (mapCellIsolatedVertex K (k + 1) c).vertexEmbedding i :=
      fun i ↦ (hfg i).choose_spec.symm
    have hmono : StrictMono f := fun i₁ i₂ hi ↦ by
      by_contra hnot
      have hle : emb' (f i₂) ≤ emb' (f i₁) := emb'.monotone (le_of_not_gt hnot)
      rw [hf, hf] at hle
      exact not_lt_of_ge hle ((mapCellIsolatedVertex K (k + 1) c).strictMono_vertexEmbedding hi)
    funext i
    rw [← hf i, hmono.eq_id, id]
  rw [RealizationCell.face_val, congrFun hemb' j]
  change (Finset.image WithBot.some c.1.1).erase (WithBot.some (c.vertexEmbedding j)) =
    Finset.image WithBot.some (c.face j).1.1
  rw [RealizationCell.face_val]
  exact (Finset.image_erase WithBot.coe_injective c.1.1 (c.vertexEmbedding j)).symm

/-- **Isolated `0`-simplex (vertex) spectral invariance**: inserting a new isolated vertex `⊥`
into `K` leaves `upDim K m` and every ascending eigenvalue of `Δ_m^K` unchanged for all `m : ℕ`
(zero spectral shift). -/
theorem insertIsolatedVertex_upEigenvalues_eq {V : Type*} [LinearOrder V]
    (K : AbstractSimplicialComplex V) [Finite (TauCeti.SetLike.Face K)] (m : ℕ) :
    let K' := insertIsolatedVertex K
    ∃ hdim : upDim K' m = upDim K m,
      ∀ j : Fin (upDim K m),
        upEigenvalues K' m (Fin.cast hdim.symm j) = upEigenvalues K m j := by
  intro K'
  let := Fintype.ofFinite (K.RealizationCell m)
  let := Fintype.ofFinite (K'.RealizationCell m)
  let ιLin : K.HilbertChain m →ₗ[ℝ] K'.HilbertChain m :=
    { toFun := fun x ↦ ∑ c : K.RealizationCell m,
        x c • K'.hilbertBasis m (mapCellIsolatedVertex K m c)
      map_add' := fun x y ↦ by
        simp only [lp.coeFn_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.smul_sum, smul_smul] }
  have hι_basis : ∀ c : K.RealizationCell m,
      ιLin (K.hilbertBasis m c) = K'.hilbertBasis m (mapCellIsolatedVertex K m c) := by
    intro c
    change (∑ d : K.RealizationCell m,
      K.hilbertBasis m c d • K'.hilbertBasis m (mapCellIsolatedVertex K m d)) = _
    rw [Finset.sum_eq_single c]
    · rw [K.hilbertBasis_apply_self, one_smul]
    · intro d _ hdc
      rw [K.hilbertBasis_apply_of_ne m hdc, zero_smul]
    · simp
  have hι_norm : ∀ x : K.HilbertChain m, ‖ιLin x‖ = ‖x‖ := by
    intro x
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    have hx_sum : x = ∑ c : K.RealizationCell m, x c • K.hilbertBasis m c := by
      ext c
      rw [lp.coeFn_sum, Finset.sum_apply]
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single c]
      · rw [K.hilbertBasis_apply_self, mul_one]
      · intro d _ hdc
        rw [K.hilbertBasis_apply_of_ne m hdc.symm, mul_zero]
      · simp
    have hLHS : ⟪ιLin x, ιLin x⟫_ℝ = ∑ c : K.RealizationCell m, x c ^ 2 := by
      change ⟪∑ c : K.RealizationCell m, x c • K'.hilbertBasis m (mapCellIsolatedVertex K m c),
        ∑ d : K.RealizationCell m, x d • K'.hilbertBasis m (mapCellIsolatedVertex K m d)⟫_ℝ = _
      rw [sum_inner]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single c]
      · rw [real_inner_smul_left, real_inner_smul_right, K'.inner_hilbertBasis_left,
          K'.hilbertBasis_apply_self, mul_one, sq]
      · intro d _ hdc
        have hne : mapCellIsolatedVertex K m d ≠ mapCellIsolatedVertex K m c :=
          fun h ↦ hdc (mapCellIsolatedVertex_injective K m h)
        rw [real_inner_smul_left, real_inner_smul_right, K'.inner_hilbertBasis_left,
          K'.hilbertBasis_apply_of_ne m hne.symm, mul_zero, mul_zero]
      · simp
    have hRHS : ⟪x, x⟫_ℝ = ∑ c : K.RealizationCell m, x c ^ 2 := by
      conv_lhs => rw [hx_sum]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single c]
      · rw [real_inner_smul_left, real_inner_smul_right, K.inner_hilbertBasis_left,
          K.hilbertBasis_apply_self, mul_one, sq]
      · intro d _ hdc
        rw [real_inner_smul_left, real_inner_smul_right, K.inner_hilbertBasis_left,
          K.hilbertBasis_apply_of_ne m hdc.symm, mul_zero, mul_zero]
      · simp
    rw [hLHS, hRHS]
  let ι : K.HilbertChain m →ₗᵢ[ℝ] K'.HilbertChain m :=
    { toLinearMap := ιLin, norm_map' := hι_norm }
  let eSucc := succCellEquivIsolatedVertex K m
  have hbd_basis : ∀ c : K.RealizationCell (m + 1),
      chainBoundary K' m (K'.hilbertBasis (m + 1) (eSucc c)) =
        ι (chainBoundary K m (K.hilbertBasis (m + 1) c)) := by
    intro c
    rw [chainBoundary_hilbertBasis K' m (eSucc c), chainBoundary_hilbertBasis K m c,
      map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul]
    change _ = (-1 : ℝ) ^ (j : ℕ) • ιLin (K.hilbertBasis m (c.face j))
    rw [hι_basis (c.face j)]
    congr 2
    exact mapCellIsolatedVertex_face K m c j
  let := Fintype.ofFinite (K.RealizationCell (m + 1))
  let := Fintype.ofFinite (K'.RealizationCell (m + 1))
  have himg_eq : upImageSubmodule K' m = (upImageSubmodule K m).map ι.toLinearMap := by
    apply le_antisymm
    · rintro y' ⟨x', rfl⟩
      have hx' : x' = ∑ c : K.RealizationCell (m + 1),
          x' (eSucc c) • K'.hilbertBasis (m + 1) (eSucc c) := by
        ext c'
        rw [← eSucc.apply_symm_apply c', lp.coeFn_sum, Finset.sum_apply]
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single (eSucc.symm c')]
        · rw [K'.hilbertBasis_apply_self, mul_one]
        · intro d _ hdc
          rw [K'.hilbertBasis_apply_of_ne (m + 1) (fun h ↦ hdc (eSucc.injective h.symm)),
            mul_zero]
        · simp
      have hcb : (chainBoundary K' m).toLinearMap x' =
          ι ((chainBoundary K m).toLinearMap
            (∑ c : K.RealizationCell (m + 1), x' (eSucc c) • K.hilbertBasis (m + 1) c)) := by
        rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe]
        conv_lhs => rw [hx']
        rw [map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [map_smul, map_smul, map_smul, hbd_basis c]
      rw [hcb]
      exact Submodule.mem_map_of_mem ⟨_, rfl⟩
    · rintro _ ⟨y, ⟨x, rfl⟩, rfl⟩
      have hx : x = ∑ c : K.RealizationCell (m + 1), x c • K.hilbertBasis (m + 1) c := by
        ext c
        rw [lp.coeFn_sum, Finset.sum_apply]
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single c]
        · rw [K.hilbertBasis_apply_self, mul_one]
        · intro d _ hdc
          rw [K.hilbertBasis_apply_of_ne (m + 1) hdc.symm, mul_zero]
        · simp
      refine ⟨∑ c : K.RealizationCell (m + 1), x c • K'.hilbertBasis (m + 1) (eSucc c), ?_⟩
      rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe]
      conv_rhs => rw [hx]
      rw [map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [map_smul, map_smul, map_smul, hbd_basis c]
      rfl
  let eU : upImageSubmodule K m ≃ₗᵢ[ℝ] upImageSubmodule K' m :=
    { toFun := fun x ↦ ⟨ι x.1, himg_eq ▸ Submodule.mem_map_of_mem x.2⟩
      invFun := fun y ↦
        let hy : y.1 ∈ (upImageSubmodule K m).map ι.toLinearMap := himg_eq ▸ y.2
        ⟨(Submodule.mem_map.mp hy).choose, (Submodule.mem_map.mp hy).choose_spec.1⟩
      left_inv := fun x ↦ by
        ext1
        have hy : ι x.1 ∈ (upImageSubmodule K m).map ι.toLinearMap :=
          Submodule.mem_map_of_mem x.2
        exact ι.injective (Submodule.mem_map.mp hy).choose_spec.2
      right_inv := fun y ↦ by
        ext1
        have hy : y.1 ∈ (upImageSubmodule K m).map ι.toLinearMap := himg_eq ▸ y.2
        exact (Submodule.mem_map.mp hy).choose_spec.2
      map_add' := fun _ _ ↦ Subtype.ext (map_add ι _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul ι _ _)
      norm_map' := fun x ↦ ι.norm_map x.1 }
  have hdim : upDim K' m = upDim K m := by
    rw [upDim_def, upDim_def]
    exact eU.toLinearEquiv.finrank_eq.symm
  refine ⟨hdim, fun j ↦ ?_⟩
  let d := upDim K m
  let b : OrthonormalBasis (Fin d) ℝ (upImageSubmodule K m) :=
    (stdOrthonormalBasis ℝ (upImageSubmodule K m)).reindex (finCongr rfl)
  let b' : OrthonormalBasis (Fin d) ℝ (upImageSubmodule K' m) := b.map eU
  have hadj : ∀ x : K.HilbertChain m,
      ContinuousLinearMap.adjoint (chainBoundary K' m) (ι x) =
        ∑ c : K.RealizationCell (m + 1),
          ⟪chainBoundary K m (K.hilbertBasis (m + 1) c), x⟫_ℝ •
            K'.hilbertBasis (m + 1) (eSucc c) := by
    intro x
    ext c'
    rw [← eSucc.apply_symm_apply c', lp.coeFn_sum, Finset.sum_apply]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (eSucc.symm c')]
    · rw [K'.hilbertBasis_apply_self, mul_one, ← K'.inner_hilbertBasis_left (m + 1) _,
        ContinuousLinearMap.adjoint_inner_right, hbd_basis, ι.inner_map_map]
    · intro d' _ hd'
      rw [K'.hilbertBasis_apply_of_ne (m + 1) (fun h ↦ hd' (eSucc.injective h.symm)),
        mul_zero]
    · simp
  have hlap : ∀ x : K.HilbertChain m,
      ambientUpLaplacian K' m (ι x) = ι (ambientUpLaplacian K m x) := by
    intro x
    have hadj_K : ContinuousLinearMap.adjoint (chainBoundary K m) x =
        ∑ c : K.RealizationCell (m + 1),
          ⟪chainBoundary K m (K.hilbertBasis (m + 1) c), x⟫_ℝ • K.hilbertBasis (m + 1) c := by
      ext c
      rw [lp.coeFn_sum, Finset.sum_apply]
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single c]
      · rw [K.hilbertBasis_apply_self, mul_one, ← K.inner_hilbertBasis_left (m + 1) c,
          ContinuousLinearMap.adjoint_inner_right]
      · intro d' _ hd'
        rw [K.hilbertBasis_apply_of_ne (m + 1) hd'.symm, mul_zero]
      · simp
    rw [ambientUpLaplacian_apply, ambientUpLaplacian_apply, hadj, hadj_K, map_sum, map_sum,
      map_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [map_smul, map_smul, map_smul, hbd_basis c]
  have hmat : upLaplacianMatrix K' m b' = upLaplacianMatrix K m b := by
    ext p q
    simp only [upLaplacianMatrix_apply, b', OrthonormalBasis.map_apply, eU]
    change ⟪ambientUpLaplacian K' m (ι (b q).1), ι (b p).1⟫_ℝ =
      ⟪ambientUpLaplacian K m (b q).1, (b p).1⟫_ℝ
    rw [hlap (b q).1, ι.inner_map_map]
  have heig' := eigenvaluesInc_upLaplacianMatrix K' m b' j
  have heig := eigenvaluesInc_upLaplacianMatrix K m b j
  have hcongr := Matrix.IsHermitian.eigenvaluesInc_congr hmat
    (isHermitian_upLaplacianMatrix K' m b') (isHermitian_upLaplacianMatrix K m b)
  have hcast1 : ∀ h : d = upDim K' m, Fin.cast h j = Fin.cast hdim.symm j := fun _ ↦ Fin.ext rfl
  have hcast2 : ∀ h : d = upDim K m, Fin.cast h j = j := fun _ ↦ Fin.ext rfl
  rw [hcast1 _] at heig'
  rw [hcast2 _] at heig
  rw [← heig', hcongr, heig]

end IsolatedVertexInsertion

/-! ### 2. Intended-Domain Non-Vacuity and Exact Sharpness Witnesses -/

section Witnesses

/-- Three collinear points `0, 1, 2 ∈ ℝ` used for the concrete Vietoris–Rips witness. -/
def threeLinePoints : Fin 3 → ℝ := ![0, 1, 2]

/-- **Intended-domain Vietoris–Rips filtration witness**: on a 3-point metric space (`0, 1, 2` on
`ℝ`), at radius `r = 1` the Vietoris–Rips complex `F.complex 1` is the 2-edge path `0 - 1 - 2`
(`{0, 2} ∉ F.complex 1`). Inserting the `1`-simplex `σ = {0, 2}` satisfies all hypotheses of
`ComplexFiltration` and shifts every eigenvalue of `Δ_0` by at most `‖∂_1 σ‖₂² = 2 < 2√2`. -/
theorem vietorisRips_threePoint_insertion_witness :
    ∃ (F : ComplexFiltration ↥(Set.range threeLinePoints))
      (σ : Finset ↥(Set.range threeLinePoints))
      (hcard : σ.card = 0 + 2)
      (hfaces : ∀ τ : Finset ↥(Set.range threeLinePoints),
        τ.Nonempty → τ ⊂ σ → τ ∈ F.complex 1),
      let := F.finite_face (zero_le_one' ℝ)
      let K' := insertSimplex (F.complex 1) σ
        (Finset.card_pos.mp (hcard ▸ Nat.zero_lt_succ 1)) hfaces
      σ ∉ F.complex 1 ∧
      ∃ hdim : upDim K' 0 = F.upDim 0 1 zero_le_one,
        ∀ j : Fin (F.upDim 0 1 zero_le_one),
          0 ≤ upEigenvalues K' 0 (Fin.cast hdim.symm j) -
              F.upEigenvalues 0 1 zero_le_one j ∧
          upEigenvalues K' 0 (Fin.cast hdim.symm j) -
              F.upEigenvalues 0 1 zero_le_one j ≤ 2 := by
  let V := ↥(Set.range threeLinePoints)
  let v0 : V := ⟨0, ⟨0, rfl⟩⟩
  let v2 : V := ⟨2, ⟨2, rfl⟩⟩
  have hv02 : v0 ≠ v2 := by
    intro h
    have := congrArg Subtype.val h
    norm_num at this
  let F := ComplexFiltration.vietorisRips V
  let σ : Finset V := {v0, v2}
  have hcard : σ.card = 0 + 2 := Finset.card_pair hv02
  have hnotMem : σ ∉ F.complex 1 := by
    intro hmem
    rw [ComplexFiltration.vietorisRips_complex] at hmem
    simp only [max_eq_left (zero_le_one' ℝ), mem_closedVietorisRips_iff] at hmem
    have hdist := hmem.2 v0 (Finset.mem_insert_self v0 {v2})
      v2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self v2))
    rw [Subtype.dist_eq, Real.dist_eq] at hdist
    norm_num [v0, v2] at hdist
  have hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ F.complex 1 := by
    intro τ hτne hτss
    have hτcard : τ.card < 0 + 2 := hcard ▸ Finset.card_lt_card hτss
    have hτ1 : τ.card = 1 := by
      have := Finset.card_pos.mpr hτne
      omega
    obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hτ1
    exact (F.complex 1).singleton_mem w
  have := F.finite_face (zero_le_one' ℝ)
  have hu : boundaryChain (F.complex 1) σ hcard hfaces ∈
      upImageSubmodule (F.complex 1) 0 := by
    let v1 : V := ⟨1, ⟨1, rfl⟩⟩
    have hv01 : v0 ≠ v1 := by
      intro h
      have := congrArg Subtype.val h
      norm_num at this
    have hv12 : v1 ≠ v2 := by
      intro h
      have := congrArg Subtype.val h
      norm_num at this
    let e01 : Finset V := {v0, v1}
    let e12 : Finset V := {v1, v2}
    have he01_mem : e01 ∈ F.complex 1 := by
      rw [ComplexFiltration.vietorisRips_complex]
      simp only [max_eq_left (zero_le_one' ℝ), mem_closedVietorisRips_iff]
      refine ⟨Finset.insert_nonempty v0 {v1}, fun x hx y hy ↦ ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq]
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rcases Finset.mem_insert.mp hy with rfl | hy
        · norm_num
        · rw [Finset.mem_singleton.mp hy]; norm_num [v0, v1]
      · rw [Finset.mem_singleton.mp hx]
        rcases Finset.mem_insert.mp hy with rfl | hy
        · norm_num [v0, v1]
        · rw [Finset.mem_singleton.mp hy]; norm_num
    have he12_mem : e12 ∈ F.complex 1 := by
      rw [ComplexFiltration.vietorisRips_complex]
      simp only [max_eq_left (zero_le_one' ℝ), mem_closedVietorisRips_iff]
      refine ⟨Finset.insert_nonempty v1 {v2}, fun x hx y hy ↦ ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq]
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rcases Finset.mem_insert.mp hy with rfl | hy
        · norm_num
        · rw [Finset.mem_singleton.mp hy]; norm_num [v1, v2]
      · rw [Finset.mem_singleton.mp hx]
        rcases Finset.mem_insert.mp hy with rfl | hy
        · norm_num [v1, v2]
        · rw [Finset.mem_singleton.mp hy]; norm_num
    let c01 : (F.complex 1).RealizationCell 1 := ⟨⟨e01, he01_mem⟩, Finset.card_pair hv01⟩
    let c12 : (F.complex 1).RealizationCell 1 := ⟨⟨e12, he12_mem⟩, Finset.card_pair hv12⟩
    refine ⟨(F.complex 1).hilbertBasis 1 c01 + (F.complex 1).hilbertBasis 1 c12, ?_⟩
    rw [ContinuousLinearMap.coe_coe, map_add, chainBoundary_hilbertBasis (F.complex 1) 0 c01,
      chainBoundary_hilbertBasis (F.complex 1) 0 c12,
      boundaryChain_def (F.complex 1) σ hcard hfaces, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    have hemb01 : (c01.vertexEmbedding 0 = v0) ∧ (c01.vertexEmbedding 1 = v1) := by
      have hlt : v0 < v1 := Subtype.mk_lt_mk.mpr (by norm_num [v0, v1])
      have h0 : c01.vertexEmbedding 0 < c01.vertexEmbedding 1 :=
        c01.strictMono_vertexEmbedding (by decide)
      have m0 := c01.vertexEmbedding_mem 0
      have m1 := c01.vertexEmbedding_mem 1
      simp only [c01, e01, Finset.mem_insert, Finset.mem_singleton] at m0 m1
      rcases m0 with h0a | h0b <;> rcases m1 with h1a | h1b
      · rw [h0a, h1a] at h0; exact absurd h0 (lt_irrefl _)
      · exact ⟨h0a, h1b⟩
      · rw [h0b, h1a] at h0; exact absurd (hlt.trans h0) (lt_irrefl _)
      · rw [h0b, h1b] at h0; exact absurd h0 (lt_irrefl _)
    have hemb12 : (c12.vertexEmbedding 0 = v1) ∧ (c12.vertexEmbedding 1 = v2) := by
      have hlt : v1 < v2 := Subtype.mk_lt_mk.mpr (by norm_num [v1, v2])
      have h0 : c12.vertexEmbedding 0 < c12.vertexEmbedding 1 :=
        c12.strictMono_vertexEmbedding (by decide)
      have m0 := c12.vertexEmbedding_mem 0
      have m1 := c12.vertexEmbedding_mem 1
      simp only [c12, e12, Finset.mem_insert, Finset.mem_singleton] at m0 m1
      rcases m0 with h0a | h0b <;> rcases m1 with h1a | h1b
      · rw [h0a, h1a] at h0; exact absurd h0 (lt_irrefl _)
      · exact ⟨h0a, h1b⟩
      · rw [h0b, h1a] at h0; exact absurd (hlt.trans h0) (lt_irrefl _)
      · rw [h0b, h1b] at h0; exact absurd h0 (lt_irrefl _)
    have hface_c01_0 : c01.face 0 = RealizationCell.vertex (F.complex 1) v1 :=
      RealizationCell.ext (Finset.ext fun w ↦ by
        rw [RealizationCell.face_val, RealizationCell.vertex_val]
        simp only [c01, e01, hemb01.1, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2.resolve_left h.1, fun h ↦ ⟨h ▸ hv01.symm, Or.inr h⟩⟩)
    have hface_c01_1 : c01.face 1 = RealizationCell.vertex (F.complex 1) v0 :=
      RealizationCell.ext (Finset.ext fun w ↦ by
        rw [RealizationCell.face_val, RealizationCell.vertex_val]
        simp only [c01, e01, hemb01.2, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2.resolve_right h.1, fun h ↦ ⟨h ▸ hv01, Or.inl h⟩⟩)
    have hface_c12_0 : c12.face 0 = RealizationCell.vertex (F.complex 1) v2 :=
      RealizationCell.ext (Finset.ext fun w ↦ by
        rw [RealizationCell.face_val, RealizationCell.vertex_val]
        simp only [c12, e12, hemb12.1, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2.resolve_left h.1, fun h ↦ ⟨h ▸ hv12.symm, Or.inr h⟩⟩)
    have hface_c12_1 : c12.face 1 = RealizationCell.vertex (F.complex 1) v1 :=
      RealizationCell.ext (Finset.ext fun w ↦ by
        rw [RealizationCell.face_val, RealizationCell.vertex_val]
        simp only [c12, e12, hemb12.2, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2.resolve_right h.1, fun h ↦ ⟨h ▸ hv12, Or.inl h⟩⟩)
    have hface_s0 : insertFaceCell (F.complex 1) σ hcard hfaces 0 =
        RealizationCell.vertex (F.complex 1) v2 := by
      refine RealizationCell.ext (Finset.ext fun w ↦ ?_)
      have hlt : v0 < v2 := Subtype.mk_lt_mk.mpr (by norm_num [v0, v2])
      have h0 : σ.orderEmbOfFin hcard 0 < σ.orderEmbOfFin hcard 1 :=
        (σ.orderEmbOfFin hcard).strictMono (by decide)
      have m0 := Finset.orderEmbOfFin_mem σ hcard 0
      have m1 := Finset.orderEmbOfFin_mem σ hcard 1
      simp only [σ, Finset.mem_insert, Finset.mem_singleton] at m0 m1
      have h0v : σ.orderEmbOfFin hcard 0 = v0 := by
        rcases m0 with h0a | h0b
        · exact h0a
        · rcases m1 with h1a | h1b
          · rw [h0b, h1a] at h0; exact absurd (hlt.trans h0) (lt_irrefl _)
          · rw [h0b, h1b] at h0; exact absurd h0 (lt_irrefl _)
      rw [insertFaceCell_val, RealizationCell.vertex_val]
      simp only [σ, h0v, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2.resolve_left h.1, fun h ↦ ⟨h ▸ hv02.symm, Or.inr h⟩⟩
    have hface_s1 : insertFaceCell (F.complex 1) σ hcard hfaces 1 =
        RealizationCell.vertex (F.complex 1) v0 := by
      refine RealizationCell.ext (Finset.ext fun w ↦ ?_)
      have hlt : v0 < v2 := Subtype.mk_lt_mk.mpr (by norm_num [v0, v2])
      have h0 : σ.orderEmbOfFin hcard 0 < σ.orderEmbOfFin hcard 1 :=
        (σ.orderEmbOfFin hcard).strictMono (by decide)
      have m0 := Finset.orderEmbOfFin_mem σ hcard 0
      have m1 := Finset.orderEmbOfFin_mem σ hcard 1
      simp only [σ, Finset.mem_insert, Finset.mem_singleton] at m0 m1
      have h1v : σ.orderEmbOfFin hcard 1 = v2 := by
        rcases m1 with h1a | h1b
        · rcases m0 with h0a | h0b
          · rw [h0a, h1a] at h0; exact absurd h0 (lt_irrefl _)
          · rw [h0b, h1a] at h0; exact absurd (hlt.trans h0) (lt_irrefl _)
        · exact h1b
      rw [insertFaceCell_val, RealizationCell.vertex_val]
      simp only [σ, h1v, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2.resolve_right h.1, fun h ↦ ⟨h ▸ hv02, Or.inl h⟩⟩
    rw [hface_c01_0, hface_c01_1, hface_c12_0, hface_c12_1, hface_s0, hface_s1]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
    abel
  obtain ⟨hdim, hbounds⟩ :=
    upEigenvalues_insertSimplex_sub_le_of_mem (F.complex 1) σ hcard hnotMem hfaces hu
  refine ⟨F, σ, hcard, hfaces, hnotMem, hdim, fun j ↦ ?_⟩
  have hnorm := norm_sq_boundaryChain (F.complex 1) σ hcard hfaces
  have h2 : ‖boundaryChain (F.complex 1) σ hcard hfaces‖ ^ 2 = (2 : ℝ) := by
    rw [hnorm]
    norm_num
  exact ⟨(hbounds j).1, (hbounds j).2.trans_eq h2⟩

/-- **Exact sharpness witness for all `k : ℕ`**: inserting the full `(k + 1)`-simplex
`σ = Finset.univ` into `K = standardSuccSimplexBoundary k` on `Fin (k + 2)` yields
`dim U_k(K) = 0`, `dim U_k(K') = 1`, and exact equality
`λ₀(Δ_k^{K'}) - 0 = k + 2 = ‖∂_{k + 1} σ‖₂²` and `√(λ₀(Δ_k^{K'})) - √0 = ‖∂_{k + 1} σ‖₂`.
For `k = 2` (`3`-simplex), this also attains `λ₀(Δ_2^{K'}) - 0 = 4 = 2 ‖∂_3 σ‖₂`. -/
theorem simplexBoundary_sharpness_witness (k : ℕ) :
    let K := standardSuccSimplexBoundary k
    let σ : Finset (Fin (k + 2)) := Finset.univ
    have hcard : σ.card = k + 2 := Finset.card_fin (k + 2)
    have hfaces : ∀ τ : Finset (Fin (k + 2)), τ.Nonempty → τ ⊂ σ → τ ∈ K := by
      intro τ hτne hτss
      rw [mem_standardSuccSimplexBoundary_iff]
      exact ⟨hτne, hτss⟩
    let K' := insertSimplex K σ (Finset.card_pos.mp (by omega)) hfaces
    ∃ hdim : upDim K' k = 1,
      σ ∉ K ∧
      upEigenvalues K' k (Fin.cast hdim.symm ⟨0, by simp⟩) = (k + 2 : ℝ) ∧
      Real.sqrt (upEigenvalues K' k (Fin.cast hdim.symm ⟨0, by simp⟩)) =
        ‖boundaryChain K σ hcard hfaces‖ := by
  intro K σ hcard hfaces K'
  have hnotMem : σ ∉ K := by
    rw [mem_standardSuccSimplexBoundary_iff]
    simp [σ]
  have hK_empty : IsEmpty (K.RealizationCell (k + 1)) := ⟨fun c ↦ by
    have hc_mem := c.1.2
    rw [mem_standardSuccSimplexBoundary_iff] at hc_mem
    have hlt := Finset.card_lt_card hc_mem.2
    rw [Finset.card_fin, c.2] at hlt
    omega⟩
  have hU_bot : upImageSubmodule K k = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨y, rfl⟩
    have hy0 : y = 0 := Subsingleton.elim y 0
    simp [hy0]
  have hK_dim : upDim K k = 0 := by
    rw [upDim_def, hU_bot, finrank_bot]
  have hu_notMem : boundaryChain K σ hcard hfaces ∉ upImageSubmodule K k := by
    rw [hU_bot, Submodule.mem_bot]
    intro h0
    have hnorm := norm_sq_boundaryChain K σ hcard hfaces
    rw [h0, norm_zero, zero_pow two_ne_zero] at hnorm
    linarith [show (0 : ℝ) < k + 2 by positivity]
  let b : OrthonormalBasis (Fin 0) ℝ (upImageSubmodule K k) :=
    (stdOrthonormalBasis ℝ (upImageSubmodule K k)).reindex (finCongr hK_dim)
  obtain ⟨hdim, b', uCoord, hu_dot, hmat⟩ :=
    insertSimplex_upPersistentLaplacian_matrix_of_notMem K σ hcard hnotMem hfaces hu_notMem b
  have hdim1 : upDim K' k = 1 := by rw [hdim, hK_dim]
  have hval : upEigenvalues K' k (Fin.cast hdim1.symm ⟨0, by simp⟩) = (k + 2 : ℝ) := by
    have hzero_pad : zeroPadMatrix (upLaplacianMatrix K k b) = 0 := by
      have hsymm0 : finSumFinEquiv.symm (0 : Fin (0 + 1)) = Sum.inr 0 :=
        finSumFinEquiv.symm_apply_eq.mpr rfl
      ext p q
      fin_cases p
      fin_cases q
      simp [zeroPadMatrix_def, hsymm0]
    have hmat' : upLaplacianMatrix K' k b' =
        Matrix.diagonal (fun _ : Fin 1 ↦ (k + 2 : ℝ)) := by
      ext p q
      fin_cases p
      fin_cases q
      rw [hmat, hzero_pad, zero_add, Matrix.vecMulVec_apply, Matrix.diagonal_apply_eq]
      simpa [dotProduct, Fin.sum_univ_one] using hu_dot
    have heig' := eigenvaluesInc_upLaplacianMatrix K' k b' ⟨0, by simp⟩
    have hD : (Matrix.diagonal (fun _ : Fin 1 ↦ (k + 2 : ℝ))).IsHermitian :=
      Matrix.isHermitian_diagonal _
    have hcongr := Matrix.IsHermitian.eigenvaluesInc_congr hmat'
      (isHermitian_upLaplacianMatrix K' k b') hD
    have hdiag := hD.eigenvaluesInc_diagonal (𝕜 := ℝ) (fun _ _ _ ↦ le_rfl) ⟨0, by simp⟩
    have hcast1 : ∀ h : 1 = upDim K' k,
        Fin.cast h (⟨0, by simp⟩ : Fin 1) = Fin.cast hdim1.symm ⟨0, by simp⟩ :=
      fun _ ↦ Fin.ext rfl
    have hcast2 : (Fin.cast (Fintype.card_fin (0 + 1)).symm (⟨0, by simp⟩ : Fin 1)) =
        ⟨0, by simp⟩ := Fin.ext rfl
    rw [hcast1 _] at heig'
    rw [← heig', hcongr, hcast2]
    exact hdiag
  refine ⟨hdim1, hnotMem, hval, ?_⟩
  rw [hval, norm_boundaryChain K σ hcard hfaces]

end Witnesses

end Papers.arxiv_2506_21352
