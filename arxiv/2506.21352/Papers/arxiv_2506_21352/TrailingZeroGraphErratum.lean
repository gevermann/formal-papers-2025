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

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Trailing-Zero Graph Counterexample for `arXiv:2506.21352v1`

Compiling counterexample on genuine `AbstractSimplicialComplex` carriers for literal Theorem 3.1
under trailing-zero eigenvalue alignment even for `1`-simplices (`k = 0`):

- **`erratum_thm_lipschitz_trailing_zero_graph_counterexample`**: on `V = Fin 6`, let
  `G = K_5 ⊔ \{5\}` (the complete graph on `\{0, 1, 2, 3, 4\}` together with an isolated vertex
  `\{5\}`) and insert the single edge `σ = \{4, 5\} ∉ G` (`k = 0`). Then `dim U_0(G) = 4` with
  `λ₀(Δ_0^G) = 5`, `dim U_0(G') = 5` with `λ₀(Δ_0^{G'}) ≤ 6 / 5`, and `‖∂_1 σ‖₂ = √2`, giving
  `|λ₀(Δ_0^{G'}) - λ₀(Δ_0^G)| ≥ 19 / 5 > 2 √2 = 2 ‖∂_1 σ‖₂`.

## Main declarations

- `Papers.arxiv_2506_21352.erratum_thm_lipschitz_trailing_zero_graph_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2506.21352v1`):
  - Theorem 3.1 (`\label{thm:lipschitz}`, lines 257–270):
    `erratum_thm_lipschitz_trailing_zero_graph_counterexample`.

## Formalization Notes

- Documents and refutes literal trailing-zero index comparison (`1 ≤ j ≤ dim U_k(r)`) for
  Theorem 3.1 on genuine `AbstractSimplicialComplex` carriers; see
  `README.md#formalization-notes` for full details.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2506_21352

open scoped BigOperators InnerProductSpace Matrix
open AbstractSimplicialComplex Matrix

section TrailingZeroGraphCounterexample

private lemma vertexEmbedding_edge {V : Type*} [LinearOrder V]
    {K : AbstractSimplicialComplex V} (c : K.RealizationCell 1)
    {u v : V} (huv : u < v) (hset : c.1.1 = {u, v}) :
    c.vertexEmbedding 0 = u ∧ c.vertexEmbedding 1 = v := by
  have h0 : c.vertexEmbedding 0 < c.vertexEmbedding 1 := c.strictMono_vertexEmbedding (by decide)
  have m0 : c.vertexEmbedding 0 ∈ ({u, v} : Finset V) := hset ▸ c.vertexEmbedding_mem 0
  have m1 : c.vertexEmbedding 1 ∈ ({u, v} : Finset V) := hset ▸ c.vertexEmbedding_mem 1
  simp only [Finset.mem_insert, Finset.mem_singleton] at m0 m1
  rcases m0 with h0u | h0v <;> rcases m1 with h1u | h1v
  · rw [h0u, h1u] at h0; exact absurd h0 (lt_irrefl _)
  · exact ⟨h0u, h1v⟩
  · rw [h0v, h1u] at h0; exact absurd (huv.trans h0) (lt_irrefl _)
  · rw [h0v, h1v] at h0; exact absurd h0 (lt_irrefl _)

private lemma edge_pair_eq {V : Type*} [LinearOrder V]
    {K : AbstractSimplicialComplex V} (c : K.RealizationCell 1) :
    ({c.vertexEmbedding 0, c.vertexEmbedding 1} : Finset V) = c.1.1 :=
  Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨c.vertexEmbedding_mem 0,
      Finset.singleton_subset_iff.mpr (c.vertexEmbedding_mem 1)⟩)
    (by rw [c.2, Finset.card_pair (c.strictMono_vertexEmbedding (by decide)).ne])

private lemma hilbertBasis_vertex_apply {V : Type*} [LinearOrder V]
    (K : AbstractSimplicialComplex V) (a b : V) :
    K.hilbertBasis 0 (RealizationCell.vertex K a) (RealizationCell.vertex K b) =
      if a = b then 1 else 0 := by
  by_cases hab : a = b
  · subst hab
    simp
  · have hne : RealizationCell.vertex K a ≠ RealizationCell.vertex K b := fun h ↦ by
      have hset := congrArg (fun c : K.RealizationCell 0 ↦ c.1.1) h
      rw [RealizationCell.vertex_val, RealizationCell.vertex_val] at hset
      exact hab (Finset.singleton_injective hset)
    rw [ite_eq_right hab, K.hilbertBasis_apply_of_ne 0 hne.symm]

private lemma chainBoundary_zero_edge {V : Type*} [LinearOrder V]
    (K : AbstractSimplicialComplex V) [Finite (TauCeti.SetLike.Face K)]
    {u v : V} (huv : u < v) (hmem : ({u, v} : Finset V) ∈ K) :
    let c : K.RealizationCell 1 := ⟨⟨{u, v}, hmem⟩, Finset.card_pair huv.ne⟩
    chainBoundary K 0 (K.hilbertBasis 1 c) =
      K.hilbertBasis 0 (RealizationCell.vertex K v) -
        K.hilbertBasis 0 (RealizationCell.vertex K u) := by
  intro c
  rw [chainBoundary_hilbertBasis K 0 c, Fin.sum_univ_two]
  obtain ⟨hu_eq, hv_eq⟩ := vertexEmbedding_edge c huv rfl
  have hf0 : c.face 0 = RealizationCell.vertex K v :=
    RealizationCell.ext (Finset.ext fun w ↦ by
      rw [RealizationCell.face_val, RealizationCell.vertex_val]
      simp only [c, hu_eq, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2.resolve_left h.1, fun h ↦ ⟨h ▸ huv.ne', Or.inr h⟩⟩)
  have hf1 : c.face 1 = RealizationCell.vertex K u :=
    RealizationCell.ext (Finset.ext fun w ↦ by
      rw [RealizationCell.face_val, RealizationCell.vertex_val]
      simp only [c, hv_eq, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2.resolve_right h.1, fun h ↦ ⟨h ▸ huv.ne, Or.inl h⟩⟩)
  rw [hf0, hf1]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, sub_eq_add_neg]

private abbrev k5Verts : Finset (Fin 6) := Finset.Iio 5

/-- Complete graph `K_5` on `\{0, 1, 2, 3, 4\}` disjoint union isolated vertex `\{5\}` on
`Fin 6`. -/
private def k5PlusIsolated : AbstractSimplicialComplex (Fin 6) where
  faces := {τ : Finset (Fin 6) | τ.Nonempty ∧ (τ ⊆ k5Verts ∨ τ = {5})}
  isRelLowerSet_faces := by
    rintro ρ ⟨hρ, hsub⟩
    refine ⟨hρ, fun τ hτσ hτ ↦ ?_⟩
    rcases hsub with hk5 | h5
    · exact ⟨hτ, Or.inl (hτσ.trans hk5)⟩
    · subst h5
      exact ⟨hτ, Or.inr (hτ.subset_singleton_iff.mp hτσ)⟩
  singleton_mem v := by
    refine ⟨Finset.singleton_nonempty v, ?_⟩
    by_cases hv : v < 5
    · exact Or.inl (Finset.singleton_subset_iff.mpr (Finset.mem_Iio.mpr hv))
    · exact Or.inr (congrArg singleton (Fin.ext (by omega)))

private lemma mem_k5PlusIsolated_iff {τ : Finset (Fin 6)} :
    τ ∈ k5PlusIsolated ↔ τ.Nonempty ∧ (τ ⊆ k5Verts ∨ τ = {5}) := Iff.rfl

private lemma finite_face_k5PlusIsolated :
    Finite (TauCeti.SetLike.Face k5PlusIsolated) := by
  have hfin : k5PlusIsolated.faces.Finite := Set.toFinite _
  exact hfin

private lemma inner_ambientUpLaplacian_zero_eq_sum_edges {V : Type*} [LinearOrder V]
    (K : AbstractSimplicialComplex V) [Finite (TauCeti.SetLike.Face K)]
    (x : K.HilbertChain 0) :
    let := Fintype.ofFinite (K.RealizationCell 1)
    ⟪ambientUpLaplacian K 0 x, x⟫_ℝ =
      ∑ c : K.RealizationCell 1,
        (x (RealizationCell.vertex K (c.vertexEmbedding 1)) -
          x (RealizationCell.vertex K (c.vertexEmbedding 0))) ^ 2 := by
  intro _
  rw [inner_ambientUpLaplacian_self K 0 x, ← real_inner_self_eq_norm_sq, lp.inner_eq_tsum,
    tsum_fintype]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hadj : ContinuousLinearMap.adjoint (chainBoundary K 0) x c =
      x (RealizationCell.vertex K (c.vertexEmbedding 1)) -
        x (RealizationCell.vertex K (c.vertexEmbedding 0)) := by
    rw [← K.inner_hilbertBasis_left 1 c, ContinuousLinearMap.adjoint_inner_right]
    have hlt : c.vertexEmbedding 0 < c.vertexEmbedding 1 := c.strictMono_vertexEmbedding (by decide)
    have hpair := edge_pair_eq c
    have hbd : chainBoundary K 0 (K.hilbertBasis 1 c) =
        K.hilbertBasis 0 (RealizationCell.vertex K (c.vertexEmbedding 1)) -
          K.hilbertBasis 0 (RealizationCell.vertex K (c.vertexEmbedding 0)) := by
      have hcb := chainBoundary_zero_edge K hlt (hpair ▸ c.1.2)
      have hc_eq : (⟨⟨{c.vertexEmbedding 0, c.vertexEmbedding 1}, hpair ▸ c.1.2⟩,
          Finset.card_pair hlt.ne⟩ : K.RealizationCell 1) = c :=
        RealizationCell.ext hpair
      simpa [hc_eq] using hcb
    rw [hbd, inner_sub_left, K.inner_hilbertBasis_left, K.inner_hilbertBasis_left]
  rw [real_inner_self_eq_norm_sq, hadj, Real.norm_eq_abs, sq_abs]

private lemma norm_sq_hilbertChain_zero {V : Type*} [LinearOrder V] [Fintype V]
    (K : AbstractSimplicialComplex V) [Finite (TauCeti.SetLike.Face K)]
    (x : K.HilbertChain 0) :
    ‖x‖ ^ 2 = ∑ v : V, (x (RealizationCell.vertex K v)) ^ 2 := by
  let := Fintype.ofFinite (K.RealizationCell 0)
  rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum, tsum_fintype]
  let e : V ≃ K.RealizationCell 0 :=
    { toFun := RealizationCell.vertex K
      invFun := fun c ↦ c.vertexEmbedding 0
      left_inv := fun v ↦ by
        have hmem := (RealizationCell.vertex K v).vertexEmbedding_mem 0
        rw [RealizationCell.vertex_val] at hmem
        exact Finset.mem_singleton.mp hmem
      right_inv := fun c ↦ (RealizationCell.eq_vertex c).symm }
  refine (Fintype.sum_equiv e _ _ fun v ↦ ?_).symm
  simp [e]

private lemma upEigenvalues_zero_mul_norm_sq_le {V : Type*} [LinearOrder V]
    (K : AbstractSimplicialComplex V) [Finite (TauCeti.SetLike.Face K)]
    (k : ℕ) (hdim : 0 < upDim K k) (v : upImageSubmodule K k) :
    upEigenvalues K k ⟨0, hdim⟩ * ‖v‖ ^ 2 ≤ ⟪upPersistentLaplacian K k v, v⟫_ℝ := by
  let hT := isSymmetric_upPersistentLaplacian K k
  let w : OrthonormalBasis (Fin (upDim K k)) ℝ (upImageSubmodule K k) :=
    hT.eigenvectorBasis rfl
  have hwi : ∀ j : Fin (upDim K k),
      upPersistentLaplacian K k (w j) = hT.eigenvalues rfl j • w j :=
    hT.apply_eigenvectorBasis rfl
  have hv_sum : v = ∑ i : Fin (upDim K k), ⟪w i, v⟫_ℝ • w i := by
    simpa only [OrthonormalBasis.repr_apply_apply] using (w.sum_repr v).symm
  have hnorm_sq : ‖v‖ ^ 2 = ∑ i : Fin (upDim K k), ⟪w i, v⟫_ℝ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using (w.sum_sq_norm_inner_right v).symm
  have hquad : ⟪upPersistentLaplacian K k v, v⟫_ℝ =
      ∑ i : Fin (upDim K k), hT.eigenvalues rfl i * ⟪w i, v⟫_ℝ ^ 2 := by
    conv_lhs => rw [hv_sum]
    simp only [map_sum, map_smul, inner_sum, sum_inner, real_inner_smul_left,
      real_inner_smul_right]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · rw [hwi i, real_inner_smul_left,
        real_inner_self_eq_norm_sq, w.orthonormal.1 i, one_pow, mul_one]
      ring
    · intro j _ hji
      rw [hwi j, real_inner_smul_left,
        (orthonormal_iff_ite.mp w.orthonormal) j i, ite_eq_right hji]
      ring
    · simp
  rw [hnorm_sq, hquad, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hmono := upEigenvalues_mono K k (show (⟨0, hdim⟩ : Fin (upDim K k)) ≤ i.rev from
    Nat.zero_le _)
  rw [upEigenvalues_def K k i.rev, Fin.rev_rev] at hmono
  exact hmono

/-- **Trailing-zero alignment counterexample for edge insertions (`k = 0`, `1 ≤ j ≤ m`)**: on
`V = Fin 6`, let `G = K_5 ⊔ \{5\}` and insert the edge `σ = \{4, 5\} ∉ G`. Then `dim U_0(G) ≥ 1`
with `λ₀(Δ_0^G) = 5`, `dim U_0(G') ≥ 1` with `λ₀(Δ_0^{G'}) ≤ 6 / 5`, and `‖∂_1 σ‖₂ = √2`, so
`2 ‖∂_1 σ‖₂ < |λ₀(Δ_0^{G'}) - λ₀(Δ_0^G)|`. -/
theorem erratum_thm_lipschitz_trailing_zero_graph_counterexample :
    ∃ (G : AbstractSimplicialComplex (Fin 6))
      (_ : Finite (TauCeti.SetLike.Face G))
      (σ : Finset (Fin 6)) (hcard : σ.card = 0 + 2)
      (hfaces : ∀ τ, τ.Nonempty → τ ⊂ σ → τ ∈ G),
      let G' := insertSimplex G σ (Finset.card_pos.mp (by omega)) hfaces
      σ ∉ G ∧
      ∃ (hdimG : 0 < upDim G 0) (hdimG' : 0 < upDim G' 0),
        2 * ‖boundaryChain G σ hcard hfaces‖ <
          |upEigenvalues G' 0 ⟨0, hdimG'⟩ - upEigenvalues G 0 ⟨0, hdimG⟩| := by
  let := finite_face_k5PlusIsolated
  let σ : Finset (Fin 6) := {4, 5}
  have h45 : (4 : Fin 6) ≠ 5 := by decide
  have hcard : σ.card = 0 + 2 := Finset.card_pair h45
  have hnotMem : σ ∉ k5PlusIsolated := by
    rw [mem_k5PlusIsolated_iff]
    rintro ⟨_, hk5 | h5⟩
    · have h5mem : (5 : Fin 6) ∈ k5Verts := hk5 (by decide)
      revert h5mem; decide
    · have hc := congrArg Finset.card h5
      rw [hcard, Finset.card_singleton] at hc
      omega
  have hfaces : ∀ τ : Finset (Fin 6), τ.Nonempty → τ ⊂ σ → τ ∈ k5PlusIsolated := by
    intro τ hτne hτss
    have hlt : τ.card < 0 + 2 := hcard ▸ Finset.card_lt_card hτss
    have h1 : τ.card = 1 := by have := Finset.card_pos.mpr hτne; omega
    obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp h1
    exact k5PlusIsolated.singleton_mem w
  let G' := insertSimplex k5PlusIsolated σ (Finset.card_pos.mp (by omega)) hfaces
  have he01_mem : ({0, 1} : Finset (Fin 6)) ∈ k5PlusIsolated :=
    ⟨by decide, Or.inl (by decide)⟩
  let c01 : k5PlusIsolated.RealizationCell 1 :=
    ⟨⟨{0, 1}, he01_mem⟩, Finset.card_pair (by decide : (0 : Fin 6) ≠ 1)⟩
  let u01 := chainBoundary k5PlusIsolated 0 (k5PlusIsolated.hilbertBasis 1 c01)
  have hu01_ne : u01 ≠ 0 := by
    intro h0
    have hval := congrArg (fun x : k5PlusIsolated.HilbertChain 0 ↦
      x (RealizationCell.vertex k5PlusIsolated 1)) h0
    have hcb := chainBoundary_zero_edge k5PlusIsolated (by decide : (0 : Fin 6) < 1) he01_mem
    dsimp at hcb
    rw [show u01 = chainBoundary k5PlusIsolated 0 (k5PlusIsolated.hilbertBasis 1 c01) from rfl,
      hcb, lp.coeFn_sub, Pi.sub_apply, hilbertBasis_vertex_apply, hilbertBasis_vertex_apply] at hval
    norm_num at hval
  have hdimG : 0 < upDim k5PlusIsolated 0 := by
    have : Nontrivial (upImageSubmodule k5PlusIsolated 0) :=
      ⟨⟨⟨u01, ⟨k5PlusIsolated.hilbertBasis 1 c01, rfl⟩⟩, 0,
        fun h ↦ hu01_ne (congrArg Subtype.val h)⟩⟩
    rw [upDim_def]
    exact Module.finrank_pos
  have hG_quad : ∀ x : upImageSubmodule k5PlusIsolated 0,
      ⟪upPersistentLaplacian k5PlusIsolated 0 x, x⟫_ℝ = 5 * ‖x‖ ^ 2 := by
    intro x
    let xv : Fin 6 → ℝ := fun v ↦ x.1 (RealizationCell.vertex k5PlusIsolated v)
    obtain ⟨y, hy⟩ := x.2
    let := Fintype.ofFinite (k5PlusIsolated.RealizationCell 1)
    have hy_sum : y = ∑ c : k5PlusIsolated.RealizationCell 1,
        y c • k5PlusIsolated.hilbertBasis 1 c := by
      ext c
      rw [lp.coeFn_sum, Finset.sum_apply]
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single c]
      · rw [k5PlusIsolated.hilbertBasis_apply_self, mul_one]
      · intro d _ hdc
        rw [k5PlusIsolated.hilbertBasis_apply_of_ne 1 hdc.symm, mul_zero]
      · simp
    have hx_eq : x.1 = ∑ c : k5PlusIsolated.RealizationCell 1,
        y c • chainBoundary k5PlusIsolated 0 (k5PlusIsolated.hilbertBasis 1 c) := by
      rw [← hy, ContinuousLinearMap.coe_coe]
      conv_lhs => rw [hy_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun c _ ↦ map_smul _ _ _
    have hc_edge : ∀ c : k5PlusIsolated.RealizationCell 1,
        ∃ (i0 i1 : Fin 5), i0 < i1 ∧
          chainBoundary k5PlusIsolated 0 (k5PlusIsolated.hilbertBasis 1 c) =
            k5PlusIsolated.hilbertBasis 0
                (RealizationCell.vertex k5PlusIsolated i1.castSucc) -
              k5PlusIsolated.hilbertBasis 0
                (RealizationCell.vertex k5PlusIsolated i0.castSucc) := by
      intro c
      have hlt : c.vertexEmbedding 0 < c.vertexEmbedding 1 :=
        c.strictMono_vertexEmbedding (by decide)
      have hpair := edge_pair_eq c
      have hcb := chainBoundary_zero_edge k5PlusIsolated hlt (hpair ▸ c.1.2)
      have hc_eq : (⟨⟨{c.vertexEmbedding 0, c.vertexEmbedding 1}, hpair ▸ c.1.2⟩,
          Finset.card_pair hlt.ne⟩ : k5PlusIsolated.RealizationCell 1) = c :=
        RealizationCell.ext hpair
      rw [hc_eq] at hcb
      have hk5_sub : c.1.1 ⊆ k5Verts := by
        rcases (mem_k5PlusIsolated_iff.mp c.1.2).2 with hk5 | h5
        · exact hk5
        · have hc2 := c.2
          rw [h5, Finset.card_singleton] at hc2
          omega
      have h0_lt : c.vertexEmbedding 0 < 5 :=
        Finset.mem_Iio.mp (hk5_sub (c.vertexEmbedding_mem 0))
      have h1_lt : c.vertexEmbedding 1 < 5 :=
        Finset.mem_Iio.mp (hk5_sub (c.vertexEmbedding_mem 1))
      refine ⟨⟨(c.vertexEmbedding 0).1, h0_lt⟩, ⟨(c.vertexEmbedding 1).1, h1_lt⟩, hlt, ?_⟩
      have he0 : (⟨(c.vertexEmbedding 0).1, h0_lt⟩ : Fin 5).castSucc = c.vertexEmbedding 0 :=
        Fin.ext rfl
      have he1 : (⟨(c.vertexEmbedding 1).1, h1_lt⟩ : Fin 5).castSucc = c.vertexEmbedding 1 :=
        Fin.ext rfl
      rw [he0, he1]
      exact hcb
    have hx_sum : ∑ v : Fin 5, xv v.castSucc = 0 := by
      simp_rw [xv, hx_eq, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      obtain ⟨i0, i1, _, hcb⟩ := hc_edge c
      rw [hcb, ← Finset.mul_sum]
      simp only [lp.coeFn_sub, Pi.sub_apply, hilbertBasis_vertex_apply, Fin.castSucc_inj]
      simp
    have hx5 : xv 5 = 0 := by
      simp_rw [xv, hx_eq, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      obtain ⟨i0, i1, _, hcb⟩ := hc_edge c
      rw [hcb]
      have h05 : i0.castSucc ≠ (5 : Fin 6) := Fin.ne_of_lt (Fin.castSucc_lt_last i0)
      have h15 : i1.castSucc ≠ (5 : Fin 6) := Fin.ne_of_lt (Fin.castSucc_lt_last i1)
      simp [hilbertBasis_vertex_apply, h05, h15]
    have hnorm_x : ‖x‖ ^ 2 = ∑ v : Fin 5, (xv v.castSucc) ^ 2 := by
      change ‖x.1‖ ^ 2 = _
      rw [norm_sq_hilbertChain_zero k5PlusIsolated x.1, Fin.sum_univ_castSucc]
      change (∑ v : Fin 5, (xv v.castSucc) ^ 2) + (xv 5) ^ 2 = _
      rw [hx5]
      ring
    have hquad_x : ⟪upPersistentLaplacian k5PlusIsolated 0 x, x⟫_ℝ =
        ∑ c : k5PlusIsolated.RealizationCell 1,
          (xv (c.vertexEmbedding 1) - xv (c.vertexEmbedding 0)) ^ 2 := by
      change ⟪ambientUpLaplacian k5PlusIsolated 0 x.1, x.1⟫_ℝ = _
      exact inner_ambientUpLaplacian_zero_eq_sum_edges k5PlusIsolated x.1
    let P := {p : Fin 5 × Fin 5 // p.1 < p.2}
    let toCell : P → k5PlusIsolated.RealizationCell 1 := fun p ↦
      ⟨⟨{p.1.1.castSucc, p.1.2.castSucc}, ⟨by simp, Or.inl (fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact Finset.mem_Iio.mpr p.1.1.2
        · rw [Finset.mem_singleton.mp hz]
          exact Finset.mem_Iio.mpr p.1.2.2)⟩⟩,
        Finset.card_pair (Fin.ne_of_lt (Fin.castSucc_lt_castSucc_iff.mpr p.2))⟩
    let eP : P ≃ k5PlusIsolated.RealizationCell 1 :=
      { toFun := toCell
        invFun := fun c ↦ by
          have hk5_sub : c.1.1 ⊆ k5Verts := by
            rcases (mem_k5PlusIsolated_iff.mp c.1.2).2 with hk5 | h5
            · exact hk5
            · have hc2 := c.2
              rw [h5, Finset.card_singleton] at hc2
              omega
          have h0_lt : c.vertexEmbedding 0 < 5 :=
            Finset.mem_Iio.mp (hk5_sub (c.vertexEmbedding_mem 0))
          have h1_lt : c.vertexEmbedding 1 < 5 :=
            Finset.mem_Iio.mp (hk5_sub (c.vertexEmbedding_mem 1))
          exact ⟨⟨⟨(c.vertexEmbedding 0).1, h0_lt⟩, ⟨(c.vertexEmbedding 1).1, h1_lt⟩⟩,
            c.strictMono_vertexEmbedding (by decide)⟩
        left_inv := fun p ↦ by
          have hlt : (p.1.1.castSucc : Fin 6) < p.1.2.castSucc :=
            Fin.castSucc_lt_castSucc_iff.mpr p.2
          obtain ⟨hv0, hv1⟩ := vertexEmbedding_edge (toCell p) hlt rfl
          refine Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
          · change ((toCell p).vertexEmbedding 0).1 = p.1.1.1
            rw [hv0]
            rfl
          · change ((toCell p).vertexEmbedding 1).1 = p.1.2.1
            rw [hv1]
            rfl
        right_inv := fun c ↦ by
          refine RealizationCell.ext ?_
          have hk5_sub : c.1.1 ⊆ k5Verts := by
            rcases (mem_k5PlusIsolated_iff.mp c.1.2).2 with hk5 | h5
            · exact hk5
            · have hc2 := c.2
              rw [h5, Finset.card_singleton] at hc2
              omega
          have h0_lt : c.vertexEmbedding 0 < 5 :=
            Finset.mem_Iio.mp (hk5_sub (c.vertexEmbedding_mem 0))
          have h1_lt : c.vertexEmbedding 1 < 5 :=
            Finset.mem_Iio.mp (hk5_sub (c.vertexEmbedding_mem 1))
          have he0 : (⟨(c.vertexEmbedding 0).1, h0_lt⟩ : Fin 5).castSucc = c.vertexEmbedding 0 :=
            Fin.ext rfl
          have he1 : (⟨(c.vertexEmbedding 1).1, h1_lt⟩ : Fin 5).castSucc = c.vertexEmbedding 1 :=
            Fin.ext rfl
          change ({(⟨(c.vertexEmbedding 0).1, h0_lt⟩ : Fin 5).castSucc,
            (⟨(c.vertexEmbedding 1).1, h1_lt⟩ : Fin 5).castSucc} : Finset (Fin 6)) = c.1.1
          rw [he0, he1]
          exact edge_pair_eq c }
    have hsum_P : (∑ c : k5PlusIsolated.RealizationCell 1,
        (xv (c.vertexEmbedding 1) - xv (c.vertexEmbedding 0)) ^ 2) =
        ∑ p : P, (xv p.1.2.castSucc - xv p.1.1.castSucc) ^ 2 := by
      refine (Fintype.sum_equiv eP _ _ fun p ↦ ?_).symm
      have hlt : (p.1.1.castSucc : Fin 6) < p.1.2.castSucc :=
        Fin.castSucc_lt_castSucc_iff.mpr p.2
      obtain ⟨hv0, hv1⟩ := vertexEmbedding_edge (toCell p) hlt rfl
      change _ = (xv ((toCell p).vertexEmbedding 1) - xv ((toCell p).vertexEmbedding 0)) ^ 2
      rw [hv0, hv1]
    have hK5_alg : (∑ p : P, (xv p.1.2.castSucc - xv p.1.1.castSucc) ^ 2) =
        5 * (∑ v : Fin 5, (xv v.castSucc) ^ 2) - (∑ v : Fin 5, xv v.castSucc) ^ 2 := by
      have hsub_eq : (∑ p : P, (xv p.1.2.castSucc - xv p.1.1.castSucc) ^ 2) =
          ∑ p : Fin 5 × Fin 5,
            if p.1 < p.2 then (xv p.2.castSucc - xv p.1.castSucc) ^ 2 else 0 := by
        rw [← Finset.sum_filter]
        refine (Finset.sum_subtype (Finset.univ.filter (fun p : Fin 5 × Fin 5 ↦ p.1 < p.2))
          (fun p ↦ by simp)
          (fun p : Fin 5 × Fin 5 ↦ (xv p.2.castSucc - xv p.1.castSucc) ^ 2)).symm
      rw [hsub_eq, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_five, Fin.isValue, Fin.reduceLT, ↓reduceIte, lt_self_iff_false,
        add_zero, zero_add]
      ring
    rw [hquad_x, hsum_P, hK5_alg, hx_sum, hnorm_x]
    ring
  have heigG0 : upEigenvalues k5PlusIsolated 0 ⟨0, hdimG⟩ = 5 := by
    let hT := isSymmetric_upPersistentLaplacian k5PlusIsolated 0
    let r : Fin (upDim k5PlusIsolated 0) := (⟨0, hdimG⟩ : Fin (upDim k5PlusIsolated 0)).rev
    let v := hT.eigenvectorBasis rfl r
    have hv : upPersistentLaplacian k5PlusIsolated 0 v =
        upEigenvalues k5PlusIsolated 0 ⟨0, hdimG⟩ • v := hT.apply_eigenvectorBasis rfl r
    have hnorm : ‖v‖ = 1 := (hT.eigenvectorBasis rfl).orthonormal.1 r
    have hinn : ⟪upPersistentLaplacian k5PlusIsolated 0 v, v⟫_ℝ =
        upEigenvalues k5PlusIsolated 0 ⟨0, hdimG⟩ := by
      rw [hv, real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one]
    have hq := hG_quad v
    rw [hinn, hnorm, one_pow, mul_one] at hq
    exact hq
  have he04 : ({0, 4} : Finset (Fin 6)) ∈ G' := Or.inr ⟨by decide, Or.inl (by decide)⟩
  have he14 : ({1, 4} : Finset (Fin 6)) ∈ G' := Or.inr ⟨by decide, Or.inl (by decide)⟩
  have he24 : ({2, 4} : Finset (Fin 6)) ∈ G' := Or.inr ⟨by decide, Or.inl (by decide)⟩
  have he34 : ({3, 4} : Finset (Fin 6)) ∈ G' := Or.inr ⟨by decide, Or.inl (by decide)⟩
  have he45 : ({4, 5} : Finset (Fin 6)) ∈ G' := Or.inl rfl
  let c04 : G'.RealizationCell 1 :=
    ⟨⟨{0, 4}, he04⟩, Finset.card_pair (by decide : (0 : Fin 6) ≠ 4)⟩
  let c14 : G'.RealizationCell 1 :=
    ⟨⟨{1, 4}, he14⟩, Finset.card_pair (by decide : (1 : Fin 6) ≠ 4)⟩
  let c24 : G'.RealizationCell 1 :=
    ⟨⟨{2, 4}, he24⟩, Finset.card_pair (by decide : (2 : Fin 6) ≠ 4)⟩
  let c34 : G'.RealizationCell 1 :=
    ⟨⟨{3, 4}, he34⟩, Finset.card_pair (by decide : (3 : Fin 6) ≠ 4)⟩
  let c45 : G'.RealizationCell 1 := ⟨⟨{4, 5}, he45⟩, hcard⟩
  let z : G'.HilbertChain 0 :=
    chainBoundary G' 0 (G'.hilbertBasis 1 c04) +
    chainBoundary G' 0 (G'.hilbertBasis 1 c14) +
    chainBoundary G' 0 (G'.hilbertBasis 1 c24) +
    chainBoundary G' 0 (G'.hilbertBasis 1 c34) +
    (5 : ℝ) • chainBoundary G' 0 (G'.hilbertBasis 1 c45)
  have hz_mem : z ∈ upImageSubmodule G' 0 :=
    ⟨G'.hilbertBasis 1 c04 + G'.hilbertBasis 1 c14 + G'.hilbertBasis 1 c24 +
      G'.hilbertBasis 1 c34 + (5 : ℝ) • G'.hilbertBasis 1 c45, by
      simp only [z, ContinuousLinearMap.coe_coe, map_add, map_smul]⟩
  have hz_coord : ∀ v : Fin 6,
      z (RealizationCell.vertex G' v) = if v = 5 then 5 else -1 := by
    have he0 : chainBoundary G' 0 (G'.hilbertBasis 1 c04) =
        G'.hilbertBasis 0 (RealizationCell.vertex G' 4) -
          G'.hilbertBasis 0 (RealizationCell.vertex G' 0) :=
      chainBoundary_zero_edge G' (by decide : (0 : Fin 6) < 4) he04
    have he1 : chainBoundary G' 0 (G'.hilbertBasis 1 c14) =
        G'.hilbertBasis 0 (RealizationCell.vertex G' 4) -
          G'.hilbertBasis 0 (RealizationCell.vertex G' 1) :=
      chainBoundary_zero_edge G' (by decide : (1 : Fin 6) < 4) he14
    have he2 : chainBoundary G' 0 (G'.hilbertBasis 1 c24) =
        G'.hilbertBasis 0 (RealizationCell.vertex G' 4) -
          G'.hilbertBasis 0 (RealizationCell.vertex G' 2) :=
      chainBoundary_zero_edge G' (by decide : (2 : Fin 6) < 4) he24
    have he3 : chainBoundary G' 0 (G'.hilbertBasis 1 c34) =
        G'.hilbertBasis 0 (RealizationCell.vertex G' 4) -
          G'.hilbertBasis 0 (RealizationCell.vertex G' 3) :=
      chainBoundary_zero_edge G' (by decide : (3 : Fin 6) < 4) he34
    have he4 : chainBoundary G' 0 (G'.hilbertBasis 1 c45) =
        G'.hilbertBasis 0 (RealizationCell.vertex G' 5) -
          G'.hilbertBasis 0 (RealizationCell.vertex G' 4) :=
      chainBoundary_zero_edge G' (by decide : (4 : Fin 6) < 5) he45
    intro v
    have hz_eq : z =
        chainBoundary G' 0 (G'.hilbertBasis 1 c04) +
        chainBoundary G' 0 (G'.hilbertBasis 1 c14) +
        chainBoundary G' 0 (G'.hilbertBasis 1 c24) +
        chainBoundary G' 0 (G'.hilbertBasis 1 c34) +
        (5 : ℝ) • chainBoundary G' 0 (G'.hilbertBasis 1 c45) := rfl
    rw [hz_eq, he0, he1, he2, he3, he4,
      lp.coeFn_add, lp.coeFn_add, lp.coeFn_add, lp.coeFn_add, lp.coeFn_smul,
      lp.coeFn_sub, lp.coeFn_sub, lp.coeFn_sub, lp.coeFn_sub, lp.coeFn_sub,
      Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply,
      hilbertBasis_vertex_apply, hilbertBasis_vertex_apply, hilbertBasis_vertex_apply,
      hilbertBasis_vertex_apply, hilbertBasis_vertex_apply, hilbertBasis_vertex_apply]
    fin_cases v <;> norm_num
  have hz_norm_sq : ‖z‖ ^ 2 = 30 := by
    rw [norm_sq_hilbertChain_zero G' z]
    simp_rw [hz_coord]
    simp [Fin.sum_univ_succ]
    norm_num
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_pow two_ne_zero] at hz_norm_sq
    norm_num at hz_norm_sq
  have hdimG' : 0 < upDim G' 0 := by
    have : Nontrivial (upImageSubmodule G' 0) :=
      ⟨⟨⟨z, hz_mem⟩, 0, fun h ↦ hz_ne (congrArg Subtype.val h)⟩⟩
    rw [upDim_def]
    exact Module.finrank_pos
  have hz_ray : ⟪upPersistentLaplacian G' 0 ⟨z, hz_mem⟩, ⟨z, hz_mem⟩⟫_ℝ = 36 := by
    let := Fintype.ofFinite (G'.RealizationCell 1)
    change ⟪ambientUpLaplacian G' 0 z, z⟫_ℝ = 36
    rw [inner_ambientUpLaplacian_zero_eq_sum_edges G' z, Finset.sum_eq_single c45]
    · obtain ⟨hv0, hv1⟩ := vertexEmbedding_edge c45 (by decide : (4 : Fin 6) < 5) rfl
      rw [hv0, hv1, hz_coord 5, hz_coord 4]
      norm_num
    · intro c _ hcc45
      have hmem_c := c.1.2
      rw [mem_insertSimplex_iff, mem_k5PlusIsolated_iff] at hmem_c
      rcases hmem_c with hcσ | ⟨_, hk5 | h5⟩
      · exact absurd (RealizationCell.ext hcσ) hcc45
      · have h0_ne5 : c.vertexEmbedding 0 ≠ 5 := fun h ↦ by
          have h5m : (5 : Fin 6) ∈ k5Verts := hk5 (h ▸ c.vertexEmbedding_mem 0)
          revert h5m; decide
        have h1_ne5 : c.vertexEmbedding 1 ≠ 5 := fun h ↦ by
          have h5m : (5 : Fin 6) ∈ k5Verts := hk5 (h ▸ c.vertexEmbedding_mem 1)
          revert h5m; decide
        simp [hz_coord _, h1_ne5, h0_ne5]
      · have hc2 := c.2
        rw [h5, Finset.card_singleton] at hc2
        omega
    · simp
  have hG'_le : upEigenvalues G' 0 ⟨0, hdimG'⟩ ≤ 6 / 5 := by
    have hray := upEigenvalues_zero_mul_norm_sq_le G' 0 hdimG' ⟨z, hz_mem⟩
    change upEigenvalues G' 0 ⟨0, hdimG'⟩ * ‖z‖ ^ 2 ≤ _ at hray
    rw [hz_norm_sq, hz_ray] at hray
    linarith
  have hnorm_bd : ‖boundaryChain k5PlusIsolated σ hcard hfaces‖ = Real.sqrt 2 := by
    rw [norm_boundaryChain k5PlusIsolated σ hcard hfaces]
    norm_num
  have hlt : 2 * Real.sqrt 2 < 5 - 6 / 5 := by
    refine (sq_lt_sq₀ (by positivity) (by norm_num)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨k5PlusIsolated, finite_face_k5PlusIsolated, σ, hcard, hfaces, hnotMem,
    hdimG, hdimG', ?_⟩
  change 2 * ‖boundaryChain k5PlusIsolated σ hcard hfaces‖ <
    |upEigenvalues G' 0 ⟨0, hdimG'⟩ - upEigenvalues k5PlusIsolated 0 ⟨0, hdimG⟩|
  rw [hnorm_bd, heigG0]
  have habs : 5 - 6 / 5 ≤ |upEigenvalues G' 0 ⟨0, hdimG'⟩ - 5| := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  exact lt_of_lt_of_le hlt habs

end TrailingZeroGraphCounterexample

end Papers.arxiv_2506_21352
