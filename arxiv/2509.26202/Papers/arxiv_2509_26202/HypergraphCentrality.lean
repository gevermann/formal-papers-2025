module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changjiang Bu, Yue Chu, Qingying Zhang,
   Jiang Zhou, "Perron-Frobenius theorem for dual tensors and its applications",
   arXiv:2509.26202, https://arxiv.org/abs/2509.26202. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.SpectralTensor
public import PaperLib.Combinatorics.Hypergraph.TreeLike
public import PaperLib.LinearAlgebra.NonnegativeTensor.WeaklyIrreducible
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Papers.arxiv_2509_26202.DualTensorSpectrum

import PaperLib.Combinatorics.Hypergraph.SpectralDigraph
import Mathlib.Data.Nat.Factorial.Cast

/-!
# Dual Eigenvalues, Dual Eigenvectors, and Centrality Vectors of Uniform Hypergraphs

This module formalizes Section 4 of Changjiang Bu, Yue Chu, Qingying Zhang, and Jiang Zhou,
"Perron-Frobenius theorem for dual tensors and its applications" (`arXiv:2509.26202`):

1. **Hypergraph dual linearization matrix (`hypergraphDualMatrix`,
   `hypergraphDualMatrix_eq_dualLinearization`)**: the symmetric matrix `M(H, x_s)` associated to
   an `m`-uniform hypergraph `H` (`2 ≤ m`), with repaired negative off-diagonal sign
   `- ∑_{{u,v} ⊆ e ∈ E(H)} x_s^{e \ {u, v}}` (alongside the literal unsigned expression
   `hypergraphDualMatrixLiteral` tested in `Errata.lean`), proved identical to
   `dualLinearization hm (H.adjTensor m) λ_s x_s`.
2. **Spectral properties of dual hypergraph tensors (`thm4_1_of_isDualEigenvector`, `thm4_1`)**:
   for an `m`-uniform connected hypergraph `H` on `[Nontrivial V]` (`2 ≤ m`, `V(H) = Set.univ`)
   and any dual tensor `𝒜 = 𝒜_H + 𝒜_d ε`, existence and structure of a positive dual
   eigenpair `(λ, x)` including `λ_d = x_sᵀ (𝒜_d x_s^{m-1}) / ‖x_s‖_m^m`, irreducible singular
   M-matrix and kernel structure of `M(H, x_s)`, `{1}`-inverse parameterization of `x_d`, and the
   group-inverse formula `x_d = M(H, x_s)^\# (𝒜_d - λ_d ℐ) x_s^{m-1}` under `x_sᵀ x_d = 0`.
3. **Uniqueness, four-step algorithm, and invariant coordinate differences**:
   uniqueness of the normalized eigenpair `(λ, x)` (`‖x_s‖_m = 1`, `x_sᵀ x_d = 0`), the canonical
   `centralityEigenvalue` and `centralityVector`, equivalence with the four-step procedure
   `stepsCentralityVector` (`stepsCentralityVector_eq`), invariant difference formula `thm4_2`, and
   bridges for `SimpleGraph.toHypergraph`, `TauCeti.UniformHypergraph.toHypergraph`, and regular
   hypergraphs (`stdPartVec_centralityVector_eq_uniformVec_of_regular`,
   `centralityVector_eq_of_solve`).

## Main declarations

* `Papers.arxiv_2509_26202.hypergraphDualMatrix`,
  `Papers.arxiv_2509_26202.hypergraphDualMatrixLiteral`,
  `Papers.arxiv_2509_26202.hypergraphDualMatrix_eq_dualLinearization`
* `Papers.arxiv_2509_26202.thm4_1_of_isDualEigenvector`, `Papers.arxiv_2509_26202.thm4_1`
* `Papers.arxiv_2509_26202.existsUnique_centralityPair`,
  `Papers.arxiv_2509_26202.existsUnique_centralityVector`,
  `Papers.arxiv_2509_26202.centralityEigenvalue`, `Papers.arxiv_2509_26202.centralityVector`,
  `Papers.arxiv_2509_26202.stepsCentralityVector`,
  `Papers.arxiv_2509_26202.stepsCentralityVector_eq`
* `Papers.arxiv_2509_26202.thm4_2`
* `Papers.arxiv_2509_26202.hypergraphDualMatrix_toHypergraph`,
  `Papers.arxiv_2509_26202.contract_adjTensor_toHypergraph`,
  `Papers.arxiv_2509_26202.isConnected_toHypergraph_iff`,
  `Papers.arxiv_2509_26202.stdPartVec_centralityVector_eq_uniformVec_of_regular`,
  `Papers.arxiv_2509_26202.centralityVector_eq_of_solve`

## Source correspondence

* `0928.tex:248-262`: `H.adjTensor m`, `hypergraphDualMatrix` (repaired off-diagonal `-`),
  `hypergraphDualMatrixLiteral` (literal unsigned expression),
  `hypergraphDualMatrix_eq_dualLinearization`.
* `0928.tex:264-277` (Theorem 4.1): `thm4_1_of_isDualEigenvector`, `thm4_1`.
* `0928.tex:278`: `existsUnique_centralityPair`, `existsUnique_centralityVector`,
  `centralityEigenvalue`, `centralityVector`.
* `0928.tex:279-286` (Theorem 4.2): `thm4_2`.
* `0928.tex:287-295` (Steps 1–4): `stepsCentralityVector`, `stepsCentralityVector_eq`.

## Formalization Notes

See `README.md#formalization-notes` and `Errata.lean` for the omitted negative sign in the
off-diagonal formula for
`M(H, x_s)` (`0928.tex:258`), formalized literally as `hypergraphDualMatrixLiteral` and repaired in
`hypergraphDualMatrix`.
-/

public section

namespace Papers.arxiv_2509_26202

open DualNumber TrivSqZeroExt Matrix
open scoped Finset Hypergraph

/-! ### 1. Hypergraph dual matrix `M(H, x_s)` and bridge to `dualLinearization` -/

section HypergraphMatrix

variable {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- The dual linearization matrix `M(H, x_s)` of a hypergraph `H` at `(λ_s, x_s)` with the
repaired negative off-diagonal sign `- ∑_{{u,v} ⊆ e ∈ E(H)} x_s^{e \ {u, v}}`. -/
@[expose] noncomputable def hypergraphDualMatrix (m : ℕ) (H : Hypergraph V) (lam_s : ℝ)
    (xs : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun u v ↦
    if u = v then
      ((m - 1 : ℕ) : ℝ) * lam_s * xs u ^ (m - 2)
    else
      -∑ e ∈ H.edgeFinset.filter (fun e ↦ u ∈ e ∧ v ∈ e), ∏ w ∈ e \ {u, v}, xs w

theorem hypergraphDualMatrix_def (m : ℕ) (H : Hypergraph V) (lam_s : ℝ) (xs : V → ℝ) :
    hypergraphDualMatrix m H lam_s xs =
      Matrix.of fun u v ↦
        if u = v then
          ((m - 1 : ℕ) : ℝ) * lam_s * xs u ^ (m - 2)
        else
          -∑ e ∈ H.edgeFinset.filter (fun e ↦ u ∈ e ∧ v ∈ e), ∏ w ∈ e \ {u, v}, xs w :=
  rfl

@[simp]
theorem hypergraphDualMatrix_apply (m : ℕ) (H : Hypergraph V) (lam_s : ℝ) (xs : V → ℝ)
    (u v : V) :
    hypergraphDualMatrix m H lam_s xs u v =
      if u = v then
        ((m - 1 : ℕ) : ℝ) * lam_s * xs u ^ (m - 2)
      else
        -∑ e ∈ H.edgeFinset.filter (fun e ↦ u ∈ e ∧ v ∈ e), ∏ w ∈ e \ {u, v}, xs w := by
  rw [hypergraphDualMatrix_def, Matrix.of_apply]

/-- The literal unsigned matrix expression written in the source paper for `M(H, x_s)`, omitting
the minus sign on off-diagonal entries (refuted in `Errata.lean`). -/
@[expose] noncomputable def hypergraphDualMatrixLiteral (m : ℕ) (H : Hypergraph V) (lam_s : ℝ)
    (xs : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun u v ↦
    if u = v then
      ((m - 1 : ℕ) : ℝ) * lam_s * xs u ^ (m - 2)
    else
      ∑ e ∈ H.edgeFinset.filter (fun e ↦ u ∈ e ∧ v ∈ e), ∏ w ∈ e \ {u, v}, xs w

theorem hypergraphDualMatrixLiteral_def (m : ℕ) (H : Hypergraph V) (lam_s : ℝ) (xs : V → ℝ) :
    hypergraphDualMatrixLiteral m H lam_s xs =
      Matrix.of fun u v ↦
        if u = v then
          ((m - 1 : ℕ) : ℝ) * lam_s * xs u ^ (m - 2)
        else
          ∑ e ∈ H.edgeFinset.filter (fun e ↦ u ∈ e ∧ v ∈ e), ∏ w ∈ e \ {u, v}, xs w :=
  rfl

@[simp]
theorem hypergraphDualMatrixLiteral_apply (m : ℕ) (H : Hypergraph V) (lam_s : ℝ) (xs : V → ℝ)
    (u v : V) :
    hypergraphDualMatrixLiteral m H lam_s xs u v =
      if u = v then
        ((m - 1 : ℕ) : ℝ) * lam_s * xs u ^ (m - 2)
      else
        ∑ e ∈ H.edgeFinset.filter (fun e ↦ u ∈ e ∧ v ∈ e), ∏ w ∈ e \ {u, v}, xs w := by
  rw [hypergraphDualMatrixLiteral_def, Matrix.of_apply]

/-- Diagonal entry formula for `hypergraphDualMatrix`. -/
theorem hypergraphDualMatrix_apply_self (m : ℕ) (H : Hypergraph V) (lam_s : ℝ) (xs : V → ℝ)
    (u : V) :
    hypergraphDualMatrix m H lam_s xs u u = ((m - 1 : ℕ) : ℝ) * lam_s * xs u ^ (m - 2) := by
  simp

/-- Off-diagonal entry formula for `hypergraphDualMatrix`. -/
theorem hypergraphDualMatrix_apply_ne (m : ℕ) (H : Hypergraph V) (lam_s : ℝ) (xs : V → ℝ)
    {u v : V} (huv : u ≠ v) :
    hypergraphDualMatrix m H lam_s xs u v =
      -∑ e ∈ H.edgeFinset.filter (fun e ↦ u ∈ e ∧ v ∈ e), ∏ w ∈ e \ {u, v}, xs w := by
  simp [huv]

omit [Fintype V] [DecidableEq V] in
private lemma injective_of_mem_edgeSet {H : Hypergraph V} (hU : H.IsUniform m)
    {idx : Fin m → V} (hE : Set.range idx ∈ E(H)) : Function.Injective idx := by
  classical
  have hfin : (Set.range idx).Finite := Set.toFinite _
  have hcard_coe : #hfin.toFinset = m := by
    rw [← Set.ncard_coe_finset, hfin.coe_toFinset]
    exact hU.ncard_eq hE
  have himg : Finset.univ.image idx = hfin.toFinset := by
    ext v
    simp
  have hinjOn : Set.InjOn idx (Finset.univ : Finset (Fin m)) :=
    Finset.card_image_iff.mp (by rw [himg, hcard_coe, Finset.card_univ, Fintype.card_fin])
  intro a b hab
  exact hinjOn (Finset.mem_univ a) (Finset.mem_univ b) hab

private lemma card_pair_tuples_range_eq (hm : 2 ≤ m) {u v : V} (huv : u ≠ v)
    {e : Finset V} (he_card : #e = m) (hu : u ∈ e) (hv : v ∈ e) :
    (Finset.univ.filter fun idx : Fin m → V ↦
        Set.range idx = (e : Set V) ∧ idx ⟨0, by omega⟩ = u ∧ idx ⟨1, by omega⟩ = v).card =
      (m - 2).factorial := by
  classical
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let S : Finset (Fin m) := (Finset.univ.erase i0).erase i1
  have hi01 : i0 ≠ i1 := fun h ↦ by have hv' := congrArg Fin.val h; simp [i0, i1] at hv'
  have hS_card : #S = m - 2 := by
    have h1 : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    omega
  let T : Finset V := e \ {u, v}
  have hT_card : #T = m - 2 := by
    have hsub : {u, v} ⊆ e := fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    rw [Finset.card_sdiff_of_subset hsub, he_card, Finset.card_pair huv]
  have hcard_eq : (Finset.univ.filter fun idx : Fin m → V ↦
      Set.range idx = (e : Set V) ∧ idx i0 = u ∧ idx i1 = v).card =
      Fintype.card (↥S ≃ ↥T) := by
    refine Finset.card_bij
      (fun idx hidx ↦ Equiv.ofBijective
        (fun q : S ↦ ⟨idx q.1, by
          have hr : Set.range idx = (e : Set V) := (Finset.mem_filter.mp hidx).2.1
          have h0 : idx i0 = u := (Finset.mem_filter.mp hidx).2.2.1
          have h1 : idx i1 = v := (Finset.mem_filter.mp hidx).2.2.2
          have hinj : Function.Injective idx := by
            have hinjOn : Set.InjOn idx (Finset.univ : Finset (Fin m)) :=
              Finset.card_image_iff.mp (by
                have himg : Finset.univ.image idx = e := by
                  ext w
                  simp only [Finset.mem_image, Finset.mem_univ, true_and]
                  have := congrArg (w ∈ ·) hr
                  simpa [Set.mem_range] using this
                rw [himg, he_card, Finset.card_univ, Fintype.card_fin])
            exact fun a b hab ↦ hinjOn (Finset.mem_univ a) (Finset.mem_univ b) hab
          have hq1 : q.1 ≠ i1 := (Finset.mem_erase.mp q.2).1
          have hq0 : q.1 ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp q.2).2).1
          refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
          · exact Finset.mem_coe.mp (hr ▸ Set.mem_range_self q.1)
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h ↦ hq0 (hinj (h.trans h0.symm)), fun h ↦ hq1 (hinj (h.trans h1.symm))⟩⟩)
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun q1 q2 hq ↦ by
          have hr : Set.range idx = (e : Set V) := (Finset.mem_filter.mp hidx).2.1
          have hinj : Function.Injective idx := by
            have hinjOn : Set.InjOn idx (Finset.univ : Finset (Fin m)) :=
              Finset.card_image_iff.mp (by
                have himg : Finset.univ.image idx = e := by
                  ext w
                  simp only [Finset.mem_image, Finset.mem_univ, true_and]
                  have := congrArg (w ∈ ·) hr
                  simpa [Set.mem_range] using this
                rw [himg, he_card, Finset.card_univ, Fintype.card_fin])
            exact fun a b hab ↦ hinjOn (Finset.mem_univ a) (Finset.mem_univ b) hab
          exact Subtype.ext (hinj (congrArg Subtype.val hq)), by
          simp [Fintype.card_coe, hS_card, hT_card]⟩))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun idx1 hidx1 idx2 hidx2 heq ↦ by
        funext q
        by_cases hq0 : q = i0
        · subst hq0
          exact (Finset.mem_filter.mp hidx1).2.2.1.trans
            (Finset.mem_filter.mp hidx2).2.2.1.symm
        · by_cases hq1 : q = i1
          · subst hq1
            exact (Finset.mem_filter.mp hidx1).2.2.2.trans
              (Finset.mem_filter.mp hidx2).2.2.2.symm
          · have hqS : q ∈ S := Finset.mem_erase.mpr ⟨hq1, Finset.mem_erase.mpr ⟨hq0,
              Finset.mem_univ _⟩⟩
            exact congrArg Subtype.val (Equiv.congr_fun heq ⟨q, hqS⟩))
      (fun σ _ ↦ by
        let idx : Fin m → V := fun q ↦
          if hq0 : q = i0 then u else if hq1 : q = i1 then v else (σ ⟨q,
            Finset.mem_erase.mpr ⟨hq1, Finset.mem_erase.mpr ⟨hq0, Finset.mem_univ _⟩⟩⟩ : V)
        refine ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩
        · ext w
          simp only [Set.mem_range, Finset.mem_coe]
          constructor
          · rintro ⟨q, rfl⟩
            dsimp only [idx]
            split_ifs
            · exact hu
            · exact hv
            · exact (Finset.mem_sdiff.mp (σ _).2).1
          · intro hw
            by_cases hwu : w = u
            · subst hwu; exact ⟨i0, by dsimp only [idx]; simp⟩
            · by_cases hwv : w = v
              · subst hwv; exact ⟨i1, by dsimp only [idx]; simp [hi01.symm]⟩
              · have hwT : w ∈ T := Finset.mem_sdiff.mpr ⟨hw, by simp [hwu, hwv]⟩
                obtain ⟨⟨q, hqS⟩, hqeq⟩ := σ.surjective ⟨w, hwT⟩
                have hq1 : q ≠ i1 := (Finset.mem_erase.mp hqS).1
                have hq0 : q ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hqS).2).1
                refine ⟨q, ?_⟩
                simp [idx, hq0, hq1, congrArg Subtype.val hqeq]
        · dsimp only [idx]; simp
        · dsimp only [idx]; simp [hi01.symm]
        · ext ⟨q, hqS⟩
          have hq1 : q ≠ i1 := (Finset.mem_erase.mp hqS).1
          have hq0 : q ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hqS).2).1
          simp [idx, hq0, hq1])
  rw [hcard_eq, Fintype.card_equiv (Fintype.equivOfCardEq (by simp [Fintype.card_coe, hS_card,
    hT_card]))]
  simp [Fintype.card_coe, hS_card]

omit [Fintype V] in
private lemma prod_pair_comp_of_range_eq (hm : 2 ≤ m) {u v : V}
    {e : Finset V} (he_card : #e = m)
    {idx : Fin m → V} (hr : Set.range idx = (e : Set V))
    (h0 : idx ⟨0, by omega⟩ = u) (h1 : idx ⟨1, by omega⟩ = v) (xs : V → ℝ) :
    ∏ q ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, xs (idx q) =
      ∏ w ∈ e \ {u, v}, xs w := by
  classical
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have hinj : Function.Injective idx := by
    have hinjOn : Set.InjOn idx (Finset.univ : Finset (Fin m)) :=
      Finset.card_image_iff.mp (by
        have himg : Finset.univ.image idx = e := by
          ext w
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          have := congrArg (w ∈ ·) hr
          simpa [Set.mem_range] using this
        rw [himg, he_card, Finset.card_univ, Fintype.card_fin])
    exact fun a b hab ↦ hinjOn (Finset.mem_univ a) (Finset.mem_univ b) hab
  refine Finset.prod_bij (fun q _ ↦ idx q)
    (fun q hq ↦ by
      have hq1 : q ≠ i1 := (Finset.mem_erase.mp hq).1
      have hq0 : q ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp (hr ▸ Set.mem_range_self q), ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ hq0 (hinj (h.trans h0.symm)), fun h ↦ hq1 (hinj (h.trans h1.symm))⟩)
    (fun _ _ _ _ h ↦ hinj h)
    (fun w hw ↦ by
      have hw' := Finset.mem_sdiff.mp hw
      have hwe : w ∈ (e : Set V) := hw'.1
      have hnot : w ≠ u ∧ w ≠ v := by simpa using hw'.2
      obtain ⟨q, hq⟩ := hr.symm ▸ hwe
      refine ⟨q, Finset.mem_erase.mpr ⟨fun hq1 ↦ hnot.2 (hq ▸ hq1 ▸ h1),
        Finset.mem_erase.mpr ⟨fun hq0 ↦ hnot.1 (hq ▸ hq0 ▸ h0), Finset.mem_univ _⟩⟩, hq⟩)
    (fun _ _ ↦ rfl)

/-- For an `m`-uniform hypergraph `H` (`2 ≤ m`), `hypergraphDualMatrix m H λ_s x_s` equals
`dualLinearization hm (H.adjTensor m) λ_s x_s`. -/
theorem hypergraphDualMatrix_eq_dualLinearization (hm : 2 ≤ m) {H : Hypergraph V}
    (hU : H.IsUniform m) (lam_s : ℝ) (xs : V → ℝ) :
    hypergraphDualMatrix m H lam_s xs = dualLinearization hm (H.adjTensor m) lam_s xs := by
  classical
  rw [dualLinearization_of_isSymmetric hm (H.isSymmetric_adjTensor m)]
  ext u v
  rw [hypergraphDualMatrix_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply]
  by_cases huv : u = v
  · subst huv
    have hdiag0 : symmetricTensorMatrix hm (H.adjTensor m) xs u u = 0 := by
      rw [symmetricTensorMatrix_apply, modeSliceMatrix_apply]
      refine Finset.sum_eq_zero fun idx _ ↦ ?_
      split_ifs with hidx
      · by_cases hE : Set.range idx ∈ E(H)
        · have hinj := injective_of_mem_edgeSet hU hE
          have h01 : (⟨0, by omega⟩ : Fin m) = ⟨1, by omega⟩ := hinj (hidx.1.trans hidx.2.symm)
          have hval := congrArg Fin.val h01
          simp at hval
        · simp [Hypergraph.adjTensor_apply, hE]
      · rfl
    simp only [↓reduceIte, Matrix.diagonal_apply_eq, hdiag0, sub_zero]
    ring
  · simp only [huv, ↓reduceIte, Matrix.diagonal_apply_ne _ huv, zero_sub, mul_neg]
    congr 1
    rw [symmetricTensorMatrix_apply, modeSliceMatrix_apply]
    let Edges : Finset (Finset V) := H.edgeFinset.filter (fun e ↦ u ∈ e ∧ v ∈ e)
    let c : ℝ := 1 / ((m - 1).factorial : ℝ)
    symm
    trans ((m - 1 : ℕ) : ℝ) * ∑ idx : Fin m → V, ∑ e ∈ Edges,
        if Set.range idx = (e : Set V) ∧ idx ⟨0, by omega⟩ = u ∧ idx ⟨1, by omega⟩ = v then
          c * ∏ q ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, xs (idx q)
        else 0
    · congr 1
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      by_cases hidx : idx ⟨0, by omega⟩ = u ∧ idx ⟨1, by omega⟩ = v
      · split_ifs with h'
        · rw [Hypergraph.adjTensor_apply]
          by_cases hE : Set.range idx ∈ E(H)
          · let e₀ : Finset V := (Set.toFinite (Set.range idx)).toFinset
            have he₀_coe : (e₀ : Set V) = Set.range idx := Set.Finite.coe_toFinset _
            have he₀_mem : e₀ ∈ Edges := Finset.mem_filter.mpr
              ⟨Hypergraph.mem_edgeFinset.mpr (he₀_coe.symm ▸ hE),
                Finset.mem_coe.mp (he₀_coe ▸ hidx.1 ▸ Set.mem_range_self _),
                Finset.mem_coe.mp (he₀_coe ▸ hidx.2 ▸ Set.mem_range_self _)⟩
            split_ifs
            rw [Finset.sum_eq_single e₀]
            · simp [he₀_coe, hidx, c]
            · exact fun e _ hne ↦ ite_eq_right_of_eq_false _ _ (eq_false fun h ↦
                hne (Finset.coe_injective (h.1.symm.trans he₀_coe.symm)))
            · exact fun hnot ↦ (hnot he₀_mem).elim
          · split_ifs
            rw [zero_mul]
            refine (Finset.sum_eq_zero fun e he ↦ ?_).symm
            split_ifs with h
            · have heE := Hypergraph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1
              exact (hE (h.1.symm ▸ heE)).elim
            · rfl
        · exact (h' hidx).elim
      · split_ifs with h'
        · exact (hidx h').elim
        · refine (Finset.sum_eq_zero fun e _ ↦ ?_).symm
          split_ifs with h
          · exact (hidx h.2).elim
          · rfl
    rw [Finset.sum_comm, Finset.mul_sum]
    symm
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have he_mem := Finset.mem_filter.mp he
    have he_card : #e = m := hU.card_eq_of_mem_edgeFinset he_mem.1
    rw [← Finset.sum_filter]
    have hcongr : ∑ idx ∈ Finset.univ.filter (fun idx : Fin m → V ↦
          Set.range idx = (e : Set V) ∧ idx ⟨0, by omega⟩ = u ∧ idx ⟨1, by omega⟩ = v),
          c * ∏ q ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, xs (idx q) =
        ∑ _idx ∈ Finset.univ.filter (fun idx : Fin m → V ↦
          Set.range idx = (e : Set V) ∧ idx ⟨0, by omega⟩ = u ∧ idx ⟨1, by omega⟩ = v),
          c * ∏ w ∈ e \ {u, v}, xs w := by
      refine Finset.sum_congr rfl fun idx hidx ↦ ?_
      have hidx' := (Finset.mem_filter.mp hidx).2
      rw [prod_pair_comp_of_range_eq hm he_card hidx'.1 hidx'.2.1 hidx'.2.2 xs]
    rw [hcongr, Finset.sum_const,
      card_pair_tuples_range_eq hm huv he_card he_mem.2.1 he_mem.2.2, nsmul_eq_mul]
    have hfact_ne : (((m - 1).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - 1))
    have hfac : ((m - 1 : ℕ) : ℝ) * ((m - 2).factorial : ℝ) = ((m - 1).factorial : ℝ) := by
      exact_mod_cast Nat.mul_factorial_pred (by omega : m - 1 ≠ 0)
    rw [← mul_assoc, ← mul_assoc, hfac]
    simp [c, mul_inv_cancel₀ hfact_ne]

end HypergraphMatrix

/-! ### 2. Theorems 4.1 & 4.2, centrality vector uniqueness, and four-step algorithm -/

section HypergraphCentralityTheory

variable {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

omit [DecidableEq V] [Nontrivial V] in
private lemma dotProduct_powVec_sub_one {m : ℕ} (hm : 1 ≤ m) (xs : V → ℝ) :
    xs ⬝ᵥ Hypermatrix.powVec (m - 1) xs = ∑ i : V, xs i ^ m := by
  simp only [dotProduct, Hypermatrix.powVec_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp [pow_succ']

/-- Arbitrary positive eigenpair version of the dual Perron–Frobenius theorem for a connected
`m`-uniform hypergraph `H` (`2 ≤ m`, `[Nontrivial V]`, `V(H) = Set.univ`). -/
theorem thm4_1_of_isDualEigenvector (hm : 2 ≤ m) {H : Hypergraph V} (hV : V(H) = Set.univ)
    (hU : H.IsUniform m) (hConn : H.IsConnected) {A : Hypermatrix m V ℝ[ε]}
    (hStd : stdPartTensor A = H.adjTensor m) {lam : ℝ[ε]} {x : V → ℝ[ε]}
    (hx_pos : IsPosDualVec x) (heig : IsDualEigenvector A lam x) :
    let Ad := dualPartTensor A
    let xs := stdPartVec x
    let xd := dualPartVec x
    let M := hypergraphDualMatrix m H lam.fst xs
    let b := Hypermatrix.contract Ad xs - lam.snd • Hypermatrix.powVec (m - 1) xs
    (lam.fst = H.spectralRadius m ∧ (H.adjTensor m).IsEigenvector lam.fst xs ∧
      lam.snd = (xs ⬝ᵥ Hypermatrix.contract Ad xs) / ∑ i : V, xs i ^ m) ∧
    (M.IsBlockIrreducible ∧ M.IsSingularMMatrix ∧
      ∀ z : V → ℝ, M *ᵥ z = 0 ↔ ∃ c : ℝ, z = c • xs) ∧
    (∀ M1 : Matrix V V ℝ, M.IsInnerInverse M1 →
      (∃ c : ℝ, xd = M1 *ᵥ b + c • xs) ∧
      ∀ z ∈ { w : V → ℝ | ∃ c : ℝ, w = M1 *ᵥ b + c • xs },
        IsPosDualVec (mkDualVec xs z) ∧ IsDualEigenvector A lam (mkDualVec xs z)) ∧
    (xs ⬝ᵥ xd = 0 → xd = drazinInverse M *ᵥ b) := by
  have hNonneg : (stdPartTensor A).IsNonneg := by
    rw [hStd]; exact H.isNonneg_adjTensor m
  have hIrr : (stdPartTensor A).IsWeaklyIrreducible := by
    rw [hStd]; exact (H.isWeaklyIrreducible_adjTensor_iff hm hV hU).mpr hConn
  have hSym : (stdPartTensor A).IsSymmetric := by
    rw [hStd]; exact H.isSymmetric_adjTensor m
  have h32 := thm3_2_of_isDualEigenvector hm hNonneg hIrr hx_pos heig
  intro Ad xs xd M b
  have hMeq : M = dualLinearization hm (stdPartTensor A) lam.fst xs := by
    dsimp only [M]
    rw [hStd, hypergraphDualMatrix_eq_dualLinearization hm hU]
  have hlam_s : lam.fst = H.spectralRadius m := by
    simpa only [hStd, Hypergraph.spectralRadius_def] using h32.1.1
  have heig_s : (H.adjTensor m).IsEigenvector lam.fst xs := by
    simpa only [hStd] using h32.1.2
  have hlam_d : lam.snd = (xs ⬝ᵥ Hypermatrix.contract Ad xs) / ∑ i : V, xs i ^ m := by
    have hs := (h32.2.1.2.2.2.exists.choose_spec.2.2.2.2 hSym).2
    rwa [dotProduct_powVec_sub_one (by omega : 1 ≤ m)] at hs
  refine ⟨⟨hlam_s, heig_s, hlam_d⟩, ?_, ?_, ?_⟩
  · refine ⟨hMeq ▸ h32.2.1.1, hMeq ▸ h32.2.1.2.1, fun z ↦ ?_⟩
    rw [hMeq]
    exact h32.2.1.2.2.1 z
  · intro M1 hM1
    rw [hMeq] at hM1
    exact h32.2.2.1 M1 hM1
  · intro hxsxd
    rw [hMeq]
    exact h32.2.2.2.2.1 hSym hxsxd

/-- Spectral properties of a dual tensor `A = 𝒜_H + 𝒜_d ε` associated with an `m`-uniform
connected hypergraph `H` (`2 ≤ m`, `[Nontrivial V]`, `V(H) = Set.univ`), proving existence of a
positive dual eigenpair `(λ, x)` with `‖x_s‖_m = 1` and `x_s ⬝ᵥ x_d = 0` satisfying parts (1)–(4)
in terms of `hypergraphDualMatrix`. -/
theorem thm4_1 (hm : 2 ≤ m) {H : Hypergraph V} (hV : V(H) = Set.univ) (hU : H.IsUniform m)
    (hConn : H.IsConnected) {A : Hypermatrix m V ℝ[ε]}
    (hStd : stdPartTensor A = H.adjTensor m) :
    ∃ (lam : ℝ[ε]) (x : V → ℝ[ε]),
      IsPosDualNumber lam ∧ IsPosDualVec x ∧ IsDualEigenvector A lam x ∧
      (stdPartVec x) ⬝ᵥ (dualPartVec x) = 0 ∧ (∑ i : V, stdPartVec x i ^ m = 1) ∧
      let Ad := dualPartTensor A
      let xs := stdPartVec x
      let xd := dualPartVec x
      let M := hypergraphDualMatrix m H lam.fst xs
      let b := Hypermatrix.contract Ad xs - lam.snd • Hypermatrix.powVec (m - 1) xs
      (lam.fst = H.spectralRadius m ∧ (H.adjTensor m).IsEigenvector lam.fst xs ∧
        lam.snd = (xs ⬝ᵥ Hypermatrix.contract Ad xs) / ∑ i : V, xs i ^ m) ∧
      (M.IsBlockIrreducible ∧ M.IsSingularMMatrix ∧
        ∀ z : V → ℝ, M *ᵥ z = 0 ↔ ∃ c : ℝ, z = c • xs) ∧
      (∀ M1 : Matrix V V ℝ, M.IsInnerInverse M1 →
        (∃ c : ℝ, xd = M1 *ᵥ b + c • xs) ∧
        ∀ z ∈ { w : V → ℝ | ∃ c : ℝ, w = M1 *ᵥ b + c • xs },
          IsPosDualVec (mkDualVec xs z) ∧ IsDualEigenvector A lam (mkDualVec xs z)) ∧
      (xd = drazinInverse M *ᵥ b) := by
  have hNonneg : (stdPartTensor A).IsNonneg := by
    rw [hStd]; exact H.isNonneg_adjTensor m
  have hIrr : (stdPartTensor A).IsWeaklyIrreducible := by
    rw [hStd]; exact (H.isWeaklyIrreducible_adjTensor_iff hm hV hU).mpr hConn
  obtain ⟨lam, x, hlam_pos, hx_pos, hx_eig, hxsxd, _, _, _, _, _⟩ :=
    thm3_2 hm hNonneg hIrr
  have hxs_pos : ∀ i : V, 0 < stdPartVec x i := isPosDualVec_iff.mp hx_pos
  have hsum_pos : 0 < ∑ i : V, stdPartVec x i ^ m := by
    obtain ⟨i₀⟩ := ‹Nontrivial V›.to_nonempty
    exact Finset.sum_pos' (fun i _ ↦ pow_nonneg (hxs_pos i).le m)
      ⟨i₀, Finset.mem_univ i₀, pow_pos (hxs_pos i₀) m⟩
  let c : ℝ := (∑ i : V, stdPartVec x i ^ m) ^ (-(1 : ℝ) / (m : ℝ))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hsum_pos _
  let x' : V → ℝ[ε] := mkDualVec (c • stdPartVec x) (c • dualPartVec x)
  have hx'_pos : IsPosDualVec x' := by
    rw [isPosDualVec_mkDualVec]
    exact fun i ↦ mul_pos hc_pos (hxs_pos i)
  have hx'_eig : IsDualEigenvector A lam x' := by
    have hx'eq : x' = (inl c : ℝ[ε]) • x := by
      ext i
      · simp [x', Pi.smul_apply, smul_eq_mul]
      · simp [x', Pi.smul_apply, smul_eq_mul]
    rw [isDualEigenvector_iff]
    refine ⟨stdPartVec_ne_zero_of_isPosDualVec hx'_pos, ?_⟩
    have hcongr_eig := hx_eig.2
    rw [hx'eq]
    have hsmul_con : Hypermatrix.contract A ((inl c : ℝ[ε]) • x) = ((inl c : ℝ[ε]) ^ (m - 1)) •
        Hypermatrix.contract A x :=
      Hypermatrix.contract_smul_right (by omega : 1 ≤ m) A (inl c : ℝ[ε]) x
    have hsmul_pow : Hypermatrix.powVec (m - 1) ((inl c : ℝ[ε]) • x) =
        ((inl c : ℝ[ε]) ^ (m - 1)) • Hypermatrix.powVec (m - 1) x :=
      Hypermatrix.powVec_smul (m - 1) (inl c : ℝ[ε]) x
    rw [hsmul_con, hsmul_pow, hcongr_eig, smul_comm]
  have hx'_orth : stdPartVec x' ⬝ᵥ dualPartVec x' = 0 := by
    simp only [x', stdPartVec_mkDualVec, dualPartVec_mkDualVec, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, hxsxd, mul_zero]
  have hx'_norm : ∑ i : V, stdPartVec x' i ^ m = 1 := by
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [x', stdPartVec_mkDualVec, Pi.smul_apply, smul_eq_mul]
    calc
      ∑ i : V, (c * stdPartVec x i) ^ m = c ^ m * ∑ i : V, stdPartVec x i ^ m := by
        simp only [mul_pow, Finset.mul_sum]
      _ = (∑ i : V, stdPartVec x i ^ m) ^ (-(1 : ℝ)) * ∑ i : V, stdPartVec x i ^ m := by
        congr 1
        rw [show c ^ m = c ^ (m : ℝ) from (Real.rpow_natCast c m).symm,
          ← Real.rpow_mul hsum_pos.le]
        congr 1
        field_simp [hm_ne]
      _ = 1 := by
        rw [Real.rpow_neg_one]
        exact inv_mul_cancel₀ hsum_pos.ne'
  have h41 := thm4_1_of_isDualEigenvector hm hV hU hConn hStd hx'_pos hx'_eig
  exact ⟨lam, x', hlam_pos, hx'_pos, hx'_eig, hx'_orth, hx'_norm, h41.1, h41.2.1, h41.2.2.1,
    h41.2.2.2 hx'_orth⟩

omit [DecidableEq V] in
/-- Uniqueness of the normalized positive dual eigenpair `(λ, x)` (`‖x_s‖_m = 1`, `x_sᵀ x_d = 0`)
for a dual tensor `A = 𝒜_H + 𝒜_d ε` on an `m`-uniform connected hypergraph `H`. -/
theorem existsUnique_centralityPair (hm : 2 ≤ m) {H : Hypergraph V} (hV : V(H) = Set.univ)
    (hU : H.IsUniform m) (hConn : H.IsConnected) {A : Hypermatrix m V ℝ[ε]}
    (hStd : stdPartTensor A = H.adjTensor m) :
    ∃! p : ℝ[ε] × (V → ℝ[ε]),
      IsPosDualNumber p.1 ∧ IsPosDualVec p.2 ∧ IsDualEigenvector A p.1 p.2 ∧
      stdPartVec p.2 ⬝ᵥ dualPartVec p.2 = 0 ∧ ∑ i : V, stdPartVec p.2 i ^ m = 1 := by
  classical
  obtain ⟨lam, x, hlam_pos, hx_pos, hx_eig, hxsxd, hnorm, -⟩ := thm4_1 hm hV hU hConn hStd
  refine ⟨(lam, x), ⟨hlam_pos, hx_pos, hx_eig, hxsxd, hnorm⟩, ?_⟩
  rintro ⟨lam', x'⟩ ⟨hlam'_pos, hx'_pos, hx'_eig, hx'orth, hx'norm⟩
  have h41 := thm4_1_of_isDualEigenvector hm hV hU hConn hStd hx_pos hx_eig
  have h41' := thm4_1_of_isDualEigenvector hm hV hU hConn hStd hx'_pos hx'_eig
  have hIrr : (H.adjTensor m).IsWeaklyIrreducible :=
    (H.isWeaklyIrreducible_adjTensor_iff hm hV hU).mpr hConn
  have hxs_eq : stdPartVec x' = stdPartVec x := by
    have hsph' : stdPartVec x' ∈ Hypermatrix.unitSphereNonneg m V :=
      Hypermatrix.mem_unitSphereNonneg.mpr ⟨fun i ↦ (isPosDualVec_iff.mp hx'_pos i).le, hx'norm⟩
    have hsph : stdPartVec x ∈ Hypermatrix.unitSphereNonneg m V :=
      Hypermatrix.mem_unitSphereNonneg.mpr ⟨fun i ↦ (isPosDualVec_iff.mp hx_pos i).le, hnorm⟩
    have heig' : (H.adjTensor m).IsEigenvector (H.adjTensor m).spectralRadius (stdPartVec x') := by
      simpa only [← Hypergraph.spectralRadius_def, ← h41'.1.1] using h41'.1.2.1
    have heig : (H.adjTensor m).IsEigenvector (H.adjTensor m).spectralRadius (stdPartVec x) := by
      simpa only [← Hypergraph.spectralRadius_def, ← h41.1.1] using h41.1.2.1
    rw [Hypermatrix.eq_perronEigenvector_of_isEigenvector_of_mem_unitSphereNonneg hm
        (H.isNonneg_adjTensor m) hIrr hsph' heig',
      Hypermatrix.eq_perronEigenvector_of_isEigenvector_of_mem_unitSphereNonneg hm
        (H.isNonneg_adjTensor m) hIrr hsph heig]
  have hlam_eq : lam' = lam := by
    ext
    · exact h41'.1.1.trans h41.1.1.symm
    · rw [h41'.1.2.2, h41.1.2.2, hxs_eq]
  have hxd_eq : dualPartVec x' = dualPartVec x := by
    rw [h41'.2.2.2 hx'orth, h41.2.2.2 hxsxd, hlam_eq, hxs_eq]
  refine Prod.ext hlam_eq ?_
  calc
    x' = mkDualVec (stdPartVec x') (dualPartVec x') := (mkDualVec_stdPart_dualPart x').symm
    _ = mkDualVec (stdPartVec x) (dualPartVec x) := by rw [hxs_eq, hxd_eq]
    _ = x := mkDualVec_stdPart_dualPart x

omit [DecidableEq V] in
/-- Uniqueness of the hypergraph centrality vector `x = x_s + x_d ε` (`‖x_s‖_m = 1`,
`x_sᵀ x_d = 0`). -/
theorem existsUnique_centralityVector (hm : 2 ≤ m) {H : Hypergraph V} (hV : V(H) = Set.univ)
    (hU : H.IsUniform m) (hConn : H.IsConnected) {A : Hypermatrix m V ℝ[ε]}
    (hStd : stdPartTensor A = H.adjTensor m) :
    ∃! x : V → ℝ[ε],
      IsPosDualVec x ∧ (∃ lam : ℝ[ε], IsDualEigenvector A lam x) ∧
      stdPartVec x ⬝ᵥ dualPartVec x = 0 ∧ ∑ i : V, stdPartVec x i ^ m = 1 := by
  classical
  obtain ⟨⟨lam, x⟩, ⟨hlam_pos, hx_pos, hx_eig, hxsxd, hnorm⟩, huniq⟩ :=
    existsUnique_centralityPair hm hV hU hConn hStd
  refine ⟨x, ⟨hx_pos, ⟨lam, hx_eig⟩, hxsxd, hnorm⟩, ?_⟩
  rintro x' ⟨hx'_pos, ⟨lam', hx'_eig⟩, hx'orth, hx'norm⟩
  have hNonneg : (stdPartTensor A).IsNonneg := by rw [hStd]; exact H.isNonneg_adjTensor m
  have hIrrH : (H.adjTensor m).IsWeaklyIrreducible :=
    (H.isWeaklyIrreducible_adjTensor_iff hm hV hU).mpr hConn
  have hIrr : (stdPartTensor A).IsWeaklyIrreducible := by
    rw [hStd]; exact hIrrH
  have hlam'_eq : lam'.fst = (H.adjTensor m).spectralRadius := by
    have h32 := thm3_2_of_isDualEigenvector hm hNonneg hIrr hx'_pos hx'_eig
    simpa only [hStd] using h32.1.1
  have hlam'_pos : IsPosDualNumber lam' := by
    rw [isPosDualNumber_iff, hlam'_eq]
    exact hIrrH.spectralRadius_pos hm (H.isNonneg_adjTensor m)
  exact congrArg Prod.snd (huniq (lam', x') ⟨hlam'_pos, hx'_pos, hx'_eig, hx'orth, hx'norm⟩)

/-- The canonical positive dual eigenvalue `λ = λ_s + λ_d ε` associated with the centrality vector
of an `m`-uniform connected hypergraph `H` and perturbation tensor `A`. -/
noncomputable def centralityEigenvalue (hm : 2 ≤ m) {H : Hypergraph V} (hV : V(H) = Set.univ)
    (hU : H.IsUniform m) (hConn : H.IsConnected) {A : Hypermatrix m V ℝ[ε]}
    (hStd : stdPartTensor A = H.adjTensor m) : ℝ[ε] :=
  (existsUnique_centralityPair hm hV hU hConn hStd).exists.choose.1

/-- The canonical centrality vector `x = x_s + x_d ε` (`‖x_s‖_m = 1`, `x_sᵀ x_d = 0`) of an
`m`-uniform connected hypergraph `H` and perturbation tensor `A`. -/
noncomputable def centralityVector (hm : 2 ≤ m) {H : Hypergraph V} (hV : V(H) = Set.univ)
    (hU : H.IsUniform m) (hConn : H.IsConnected) {A : Hypermatrix m V ℝ[ε]}
    (hStd : stdPartTensor A = H.adjTensor m) : V → ℝ[ε] :=
  (existsUnique_centralityPair hm hV hU hConn hStd).exists.choose.2

omit [DecidableEq V] in
theorem centralityPair_spec (hm : 2 ≤ m) {H : Hypergraph V} (hV : V(H) = Set.univ)
    (hU : H.IsUniform m) (hConn : H.IsConnected) {A : Hypermatrix m V ℝ[ε]}
    (hStd : stdPartTensor A = H.adjTensor m) :
    let lam := centralityEigenvalue hm hV hU hConn hStd
    let x := centralityVector hm hV hU hConn hStd
    IsPosDualNumber lam ∧ IsPosDualVec x ∧ IsDualEigenvector A lam x ∧
      stdPartVec x ⬝ᵥ dualPartVec x = 0 ∧ ∑ i : V, stdPartVec x i ^ m = 1 :=
  (existsUnique_centralityPair hm hV hU hConn hStd).exists.choose_spec

omit [DecidableEq V] in
theorem centralityVector_eq_of_spec (hm : 2 ≤ m) {H : Hypergraph V} (hV : V(H) = Set.univ)
    (hU : H.IsUniform m) (hConn : H.IsConnected) {A : Hypermatrix m V ℝ[ε]}
    (hStd : stdPartTensor A = H.adjTensor m) {lam' : ℝ[ε]} {x' : V → ℝ[ε]}
    (hlam' : IsPosDualNumber lam') (hx' : IsPosDualVec x') (heig' : IsDualEigenvector A lam' x')
    (horth' : stdPartVec x' ⬝ᵥ dualPartVec x' = 0) (hnorm' : ∑ i : V, stdPartVec x' i ^ m = 1) :
    lam' = centralityEigenvalue hm hV hU hConn hStd ∧
      x' = centralityVector hm hV hU hConn hStd := by
  have heq := (existsUnique_centralityPair hm hV hU hConn hStd).unique
    (y₁ := (lam', x'))
    (y₂ := (centralityEigenvalue hm hV hU hConn hStd, centralityVector hm hV hU hConn hStd))
    ⟨hlam', hx', heig', horth', hnorm'⟩ (centralityPair_spec hm hV hU hConn hStd)
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

/-- Explicit four-step procedure computing the centrality vector `x = x_s + x_d ε` from the
Perron eigenvector `x_s = perronEigenvector hm (H.adjTensor m)`, `λ_d = x_sᵀ (𝒜_d x_s^{m-1})`,
and `x_d = M(H, x_s)^\# (𝒜_d - λ_d ℐ) x_s^{m-1}`. -/
@[expose] noncomputable def stepsCentralityVector (hm : 2 ≤ m) (H : Hypergraph V)
    (A : Hypermatrix m V ℝ[ε]) : V → ℝ[ε] :=
  let lam_s : ℝ := H.spectralRadius m
  let xs : V → ℝ := Hypermatrix.perronEigenvector hm (H.adjTensor m)
  let lam_d : ℝ := xs ⬝ᵥ Hypermatrix.contract (dualPartTensor A) xs
  let M : Matrix V V ℝ := hypergraphDualMatrix m H lam_s xs
  let b : V → ℝ := Hypermatrix.contract (dualPartTensor A) xs -
    lam_d • Hypermatrix.powVec (m - 1) xs
  mkDualVec xs (drazinInverse M *ᵥ b)

theorem stepsCentralityVector_def (hm : 2 ≤ m) (H : Hypergraph V) (A : Hypermatrix m V ℝ[ε]) :
    stepsCentralityVector hm H A =
      let lam_s : ℝ := H.spectralRadius m
      let xs : V → ℝ := Hypermatrix.perronEigenvector hm (H.adjTensor m)
      let lam_d : ℝ := xs ⬝ᵥ Hypermatrix.contract (dualPartTensor A) xs
      let M : Matrix V V ℝ := hypergraphDualMatrix m H lam_s xs
      let b : V → ℝ := Hypermatrix.contract (dualPartTensor A) xs -
        lam_d • Hypermatrix.powVec (m - 1) xs
      mkDualVec xs (drazinInverse M *ᵥ b) :=
  rfl

/-- The four-step construction `stepsCentralityVector` produces the unique `centralityVector`. -/
theorem stepsCentralityVector_eq (hm : 2 ≤ m) {H : Hypergraph V} (hV : V(H) = Set.univ)
    (hU : H.IsUniform m) (hConn : H.IsConnected) {A : Hypermatrix m V ℝ[ε]}
    (hStd : stdPartTensor A = H.adjTensor m) :
    stepsCentralityVector hm H A = centralityVector hm hV hU hConn hStd := by
  let lam := centralityEigenvalue hm hV hU hConn hStd
  let x := centralityVector hm hV hU hConn hStd
  obtain ⟨-, hx_pos, hx_eig, hxsxd, hnorm⟩ := centralityPair_spec hm hV hU hConn hStd
  have h41 := thm4_1_of_isDualEigenvector hm hV hU hConn hStd hx_pos hx_eig
  have hIrr : (H.adjTensor m).IsWeaklyIrreducible :=
    (H.isWeaklyIrreducible_adjTensor_iff hm hV hU).mpr hConn
  have hsph : stdPartVec x ∈ Hypermatrix.unitSphereNonneg m V :=
    Hypermatrix.mem_unitSphereNonneg.mpr ⟨fun i ↦ (isPosDualVec_iff.mp hx_pos i).le, hnorm⟩
  have heig_std : (H.adjTensor m).IsEigenvector (H.adjTensor m).spectralRadius (stdPartVec x) := by
    simpa only [← Hypergraph.spectralRadius_def, ← h41.1.1] using h41.1.2.1
  have hxs_eq : stdPartVec x = Hypermatrix.perronEigenvector hm (H.adjTensor m) :=
    Hypermatrix.eq_perronEigenvector_of_isEigenvector_of_mem_unitSphereNonneg hm
      (H.isNonneg_adjTensor m) hIrr hsph heig_std
  have hlam_s : lam.fst = H.spectralRadius m := h41.1.1
  have hlam_d : lam.snd = Hypermatrix.perronEigenvector hm (H.adjTensor m) ⬝ᵥ
      Hypermatrix.contract (dualPartTensor A)
        (Hypermatrix.perronEigenvector hm (H.adjTensor m)) := by
    rw [h41.1.2.2, hnorm, div_one, hxs_eq]
  have hxd_eq : dualPartVec x =
      drazinInverse (hypergraphDualMatrix m H (H.spectralRadius m)
        (Hypermatrix.perronEigenvector hm (H.adjTensor m))) *ᵥ
        (Hypermatrix.contract (dualPartTensor A)
          (Hypermatrix.perronEigenvector hm (H.adjTensor m)) -
          (Hypermatrix.perronEigenvector hm (H.adjTensor m) ⬝ᵥ
            Hypermatrix.contract (dualPartTensor A)
              (Hypermatrix.perronEigenvector hm (H.adjTensor m))) •
            Hypermatrix.powVec (m - 1) (Hypermatrix.perronEigenvector hm (H.adjTensor m))) := by
    rw [h41.2.2.2 hxsxd, hlam_s, hxs_eq, hlam_d]
  rw [stepsCentralityVector_def]
  dsimp only
  rw [← hxd_eq, ← hxs_eq, mkDualVec_stdPart_dualPart]

/-- Invariant dual-part coordinate differences for equal standard-part entries of the centrality
vector `x` of an `m`-uniform connected hypergraph `H`, coinciding for every `{1}`-inverse `M^{(1)}`
of `M(H, x_s)` with `(e_iᵀ - e_jᵀ) M(H, x_s)^\# (𝒜_d - λ_d ℐ) x_s^{m-1}`. -/
theorem thm4_2 (hm : 2 ≤ m) {H : Hypergraph V} (hV : V(H) = Set.univ) (hU : H.IsUniform m)
    (hConn : H.IsConnected) {A : Hypermatrix m V ℝ[ε]}
    (hStd : stdPartTensor A = H.adjTensor m) {i j : V}
    (hij : stdPartVec (centralityVector hm hV hU hConn hStd) i =
      stdPartVec (centralityVector hm hV hU hConn hStd) j) (M1 : Matrix V V ℝ)
    (hM1 : (hypergraphDualMatrix m H (centralityEigenvalue hm hV hU hConn hStd).fst
      (stdPartVec (centralityVector hm hV hU hConn hStd))).IsInnerInverse M1) :
    let lam := centralityEigenvalue hm hV hU hConn hStd
    let x := centralityVector hm hV hU hConn hStd
    let M := hypergraphDualMatrix m H lam.fst (stdPartVec x)
    let b := Hypermatrix.contract (dualPartTensor A) (stdPartVec x) -
      lam.snd • Hypermatrix.powVec (m - 1) (stdPartVec x)
    dualPartVec x i - dualPartVec x j =
        (Pi.single i (1 : ℝ) - Pi.single j 1) ⬝ᵥ (drazinInverse M *ᵥ b) ∧
      (Pi.single i (1 : ℝ) - Pi.single j 1) ⬝ᵥ (drazinInverse M *ᵥ b) =
        (Pi.single i (1 : ℝ) - Pi.single j 1) ⬝ᵥ (M1 *ᵥ b) := by
  have hNonneg : (stdPartTensor A).IsNonneg := by rw [hStd]; exact H.isNonneg_adjTensor m
  have hIrr : (stdPartTensor A).IsWeaklyIrreducible := by
    rw [hStd]; exact (H.isWeaklyIrreducible_adjTensor_iff hm hV hU).mpr hConn
  obtain ⟨-, hx_pos, hx_eig, -, -⟩ := centralityPair_spec hm hV hU hConn hStd
  have hMeq : hypergraphDualMatrix m H (centralityEigenvalue hm hV hU hConn hStd).fst
      (stdPartVec (centralityVector hm hV hU hConn hStd)) =
      dualLinearization hm (stdPartTensor A) (centralityEigenvalue hm hV hU hConn hStd).fst
        (stdPartVec (centralityVector hm hV hU hConn hStd)) := by
    rw [hStd, hypergraphDualMatrix_eq_dualLinearization hm hU]
  have h33 := thm3_3 hm hNonneg hIrr hx_pos hx_eig hij M1 (hMeq ▸ hM1)
  simpa only [← hMeq] using h33

end HypergraphCentralityTheory

/-! ### 3. Bridges for `SimpleGraph` and regular uniform hypergraphs -/

section Bridges

variable {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- For a simple graph `G`, `hypergraphDualMatrix 2 G.toHypergraph λ_s x_s` reduces to the graph
matrix `λ_s I - A(G)`. -/
theorem hypergraphDualMatrix_toHypergraph (G : SimpleGraph V) [DecidableRel G.Adj]
    (lam_s : ℝ) (xs : V → ℝ) :
    hypergraphDualMatrix 2 G.toHypergraph lam_s xs =
      lam_s • (1 : Matrix V V ℝ) - G.adjMatrix ℝ := by
  classical
  ext u v
  rw [hypergraphDualMatrix_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases huv : u = v
  · subst huv
    simp
  · simp only [huv, ↓reduceIte, Matrix.one_apply_ne huv, mul_zero, zero_sub,
      SimpleGraph.adjMatrix_apply]
    by_cases hadj : G.Adj u v
    · have hfilter : G.toHypergraph.edgeFinset.filter (fun e ↦ u ∈ e ∧ v ∈ e) = {{u, v}} := by
        ext e
        simp only [Finset.mem_filter, Hypergraph.mem_edgeFinset, Finset.mem_singleton]
        constructor
        · rintro ⟨he, hu, hv⟩
          rw [SimpleGraph.toHypergraph_edgeSet] at he
          obtain ⟨a, b, hab, heq⟩ := he
          have hu' : u ∈ ({a, b} : Set V) := heq ▸ Finset.mem_coe.mpr hu
          have hv' : v ∈ ({a, b} : Set V) := heq ▸ Finset.mem_coe.mpr hv
          have hsub : ({u, v} : Set V) ⊆ {a, b} := by
            intro w hw
            rcases hw with rfl | rfl <;> assumption
          have hset : (e : Set V) = {u, v} := by
            ext w
            have h1 : w ∈ (e : Set V) ↔ w = a ∨ w = b := by rw [heq]; rfl
            have h2 : (u = a ∨ u = b) ∧ (v = a ∨ v = b) := ⟨hu', hv'⟩
            constructor
            · intro hw
              rw [h1] at hw
              rcases h2 with ⟨rfl | rfl, rfl | rfl⟩
              · exact absurd rfl huv
              · exact hw
              · exact hw.symm
              · exact absurd rfl huv
            · intro hw
              rw [heq]
              exact hsub hw
          exact Finset.coe_injective (by simpa using hset)
        · rintro rfl
          exact ⟨⟨u, v, hadj, by simp⟩, by simp, by simp⟩
      simp [hadj, hfilter]
    · have hfilter : G.toHypergraph.edgeFinset.filter (fun e ↦ u ∈ e ∧ v ∈ e) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e he hmem
        have heE := Hypergraph.mem_edgeFinset.mp he
        rw [SimpleGraph.toHypergraph_edgeSet] at heE
        obtain ⟨a, b, hab, heq⟩ := heE
        have hu : u = a ∨ u = b := by simpa [heq] using Finset.mem_coe.mpr hmem.1
        have hv : v = a ∨ v = b := by simpa [heq] using Finset.mem_coe.mpr hmem.2
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact huv rfl
        · exact hadj hab
        · exact hadj hab.symm
        · exact huv rfl
      simp [hadj, hfilter]

omit [DecidableEq V] in
/-- Contracting the `2`-tensor `G.toHypergraph.adjTensor 2` with `x` equals `G.adjMatrix ℝ *ᵥ x`. -/
theorem contract_adjTensor_toHypergraph (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    Hypermatrix.contract (G.toHypergraph.adjTensor 2) x = G.adjMatrix ℝ *ᵥ x := by
  classical
  ext i
  rw [Hypergraph.contract_adjTensor_apply (by omega : 1 ≤ 2) G.toHypergraph_isUniform,
    SimpleGraph.adjMatrix_mulVec_apply]
  refine (Finset.sum_bij (fun (u : V) _ ↦ ({i, u} : Finset V))
    (fun u hu ↦ by
      have hadj : G.Adj i u := (SimpleGraph.mem_neighborFinset G i u).mp hu
      exact Hypergraph.mem_incEdgeFinset.mpr
        ⟨by rw [SimpleGraph.toHypergraph_edgeSet]; exact ⟨i, u, hadj, by simp⟩, by simp⟩)
    (fun u₁ hu₁ u₂ hu₂ heq ↦ by
      have h1 : u₁ ≠ i := ((SimpleGraph.mem_neighborFinset G i u₁).mp hu₁).ne.symm
      have hmem : u₁ ∈ ({i, u₂} : Finset V) := heq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.resolve_left h1)
    (fun e he ↦ by
      have hmem := Hypergraph.mem_incEdgeFinset.mp he
      have heE := hmem.1
      rw [SimpleGraph.toHypergraph_edgeSet] at heE
      obtain ⟨a, b, hab, heq⟩ := heE
      have hi : i = a ∨ i = b := by simpa [heq] using Finset.mem_coe.mpr hmem.2
      rcases hi with rfl | rfl
      · refine ⟨b, (SimpleGraph.mem_neighborFinset G i b).mpr hab, Finset.coe_injective ?_⟩
        simpa using heq.symm
      · refine ⟨a, (SimpleGraph.mem_neighborFinset G i a).mpr hab.symm, Finset.coe_injective ?_⟩
        simpa [Set.pair_comm] using heq.symm)
    (fun u hu ↦ by
      have hne : u ≠ i := ((SimpleGraph.mem_neighborFinset G i u).mp hu).ne.symm
      have herase : ({i, u} : Finset V).erase i = {u} := by
        ext w
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hwi, rfl | rfl⟩
          · exact (hwi rfl).elim
          · rfl
        · rintro rfl
          exact ⟨hne, Or.inr rfl⟩
      rw [herase, Finset.prod_singleton])).symm

omit [Fintype V] [DecidableEq V] in
/-- Connectedness of `G.toHypergraph` is equivalent to `G.Connected`. -/
theorem isConnected_toHypergraph_iff [Nonempty V] (G : SimpleGraph V) :
    G.toHypergraph.IsConnected ↔ G.Connected := by
  have hprimal : G.toHypergraph.primalGraph = G := by
    ext u v
    simp only [Hypergraph.primalGraph_adj, Hypergraph.Adj, SimpleGraph.toHypergraph_edgeSet,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨huv, e, ⟨a, b, hab, rfl⟩, hu, hv⟩
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (huv rfl).elim
      · exact hab
      · exact hab.symm
      · exact (huv rfl).elim
    · intro huv
      exact ⟨huv.ne, {u, v}, ⟨u, v, huv, rfl⟩, by simp, by simp⟩
  simp only [Hypergraph.isConnected_def, SimpleGraph.toHypergraph_vertexSet, Set.univ_nonempty,
    Set.mem_univ, forall_true_left, true_and]
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  constructor
  · intro h
    obtain ⟨u₀⟩ := ‹Nonempty V›
    refine ⟨u₀, fun v ↦ ?_⟩
    have hreach := (Hypergraph.primalGraph_induce_reachable_iff (H := G.toHypergraph)
      (u := ⟨u₀, by simp⟩) (v := ⟨v, by simp⟩)).mpr (@h u₀ v)
    rw [hprimal] at hreach
    obtain ⟨w⟩ := hreach
    exact ⟨w.map ⟨Subtype.val, fun hadj ↦ hadj⟩⟩
  · rintro ⟨u₀, h⟩ u v
    have huv : G.Reachable u v := (h u).symm.trans (h v)
    rw [← Hypergraph.primalGraph_induce_reachable_iff (H := G.toHypergraph)
      (u := ⟨u, by simp⟩) (v := ⟨v, by simp⟩), hprimal]
    obtain ⟨w⟩ := huv
    let f : G →g G.induce V(G.toHypergraph) := ⟨fun z ↦ ⟨z, by simp⟩, fun hadj ↦ hadj⟩
    exact ⟨w.map f⟩

omit [DecidableEq V] in
/-- For a `d`-regular `m`-uniform connected hypergraph `H` (`2 ≤ m`, `[Nontrivial V]`), the
standard part of `centralityVector` is the uniform unit vector `Hypermatrix.uniformVec m V`,
and the standard part of `centralityEigenvalue` equals `(d : ℝ)`. -/
theorem stdPartVec_centralityVector_eq_uniformVec_of_regular [Nontrivial V] (hm : 2 ≤ m)
    {d : ℕ} {H : Hypergraph V} (hV : V(H) = Set.univ) (hU : H.IsUniform m)
    (hConn : H.IsConnected) (hd : H.IsRegularOfDegree d) {A : Hypermatrix m V ℝ[ε]}
    (hStd : stdPartTensor A = H.adjTensor m) :
    (centralityEigenvalue hm hV hU hConn hStd).fst = (d : ℝ) ∧
      stdPartVec (centralityVector hm hV hU hConn hStd) = Hypermatrix.uniformVec m V := by
  classical
  obtain ⟨-, hx_pos, hx_eig, -, hnorm⟩ := centralityPair_spec hm hV hU hConn hStd
  have h41 := thm4_1_of_isDualEigenvector hm hV hU hConn hStd hx_pos hx_eig
  have hspec : H.spectralRadius m = (d : ℝ) := hd.spectralRadius_eq (by omega) hV hU
  have hlam_fst : (centralityEigenvalue hm hV hU hConn hStd).fst = (d : ℝ) :=
    h41.1.1.trans hspec
  have hIrr : (H.adjTensor m).IsWeaklyIrreducible :=
    (H.isWeaklyIrreducible_adjTensor_iff hm hV hU).mpr hConn
  have hsph : stdPartVec (centralityVector hm hV hU hConn hStd) ∈
      Hypermatrix.unitSphereNonneg m V :=
    Hypermatrix.mem_unitSphereNonneg.mpr ⟨fun i ↦ (isPosDualVec_iff.mp hx_pos i).le, hnorm⟩
  have heig_x : (H.adjTensor m).IsEigenvector (H.adjTensor m).spectralRadius
      (stdPartVec (centralityVector hm hV hU hConn hStd)) := by
    simpa only [← Hypergraph.spectralRadius_def, ← h41.1.1] using h41.1.2.1
  have hu_sph : Hypermatrix.uniformVec m V ∈ Hypermatrix.unitSphereNonneg m V :=
    Hypermatrix.uniformVec_mem_unitSphereNonneg (by omega)
  have hu_eig : (H.adjTensor m).IsEigenvector (H.adjTensor m).spectralRadius
      (Hypermatrix.uniformVec m V) := by
    have h1_eig : (H.adjTensor m).IsEigenvector (d : ℝ) (1 : V → ℝ) := by
      refine ⟨fun h0 ↦ by obtain ⟨i₀⟩ := ‹Nontrivial V›.to_nonempty; simpa using congrFun h0 i₀,
        funext fun i ↦ ?_⟩
      rw [H.contract_adjTensor_one (by omega) hU i,
        (H.isRegularOfDegree_iff_of_vertexSet_eq_univ hV d).mp hd i]
      simp [Hypermatrix.powVec_apply]
    have hsmul : Hypermatrix.uniformVec m V =
        ((Fintype.card V : ℝ) ^ (-(1 : ℝ) / (m : ℝ))) • (1 : V → ℝ) := by
      ext i; simp [Hypermatrix.uniformVec_apply]
    have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos (α := V))
    have hcon := h1_eig.smul (by omega : 1 ≤ m)
      (Real.rpow_pos_of_pos hcard_pos (-(1 : ℝ) / (m : ℝ))).ne'
    rw [← hsmul] at hcon
    rw [← Hypergraph.spectralRadius_def, hspec]
    exact hcon
  have hx_perr := Hypermatrix.eq_perronEigenvector_of_isEigenvector_of_mem_unitSphereNonneg hm
    (H.isNonneg_adjTensor m) hIrr hsph heig_x
  have hu_perr := Hypermatrix.eq_perronEigenvector_of_isEigenvector_of_mem_unitSphereNonneg hm
    (H.isNonneg_adjTensor m) hIrr hu_sph hu_eig
  exact ⟨hlam_fst, hx_perr.trans hu_perr.symm⟩

/-- Recognition lemma for concrete computations: if `xs` is the standard part of `centralityVector`,
`lam_s = H.spectralRadius m`, and a candidate `(lam_d, xd)` satisfies the linearization equation
`M(H, xs) *ᵥ xd = 𝒜_d xs^{m-1} - lam_d xs^{[m-1]}` and `xs ⬝ᵥ xd = 0`, then
`centralityEigenvalue = lam_s + lam_d ε` and `centralityVector = mkDualVec xs xd`. -/
theorem centralityVector_eq_of_solve [Nontrivial V] (hm : 2 ≤ m) {H : Hypergraph V}
    (hV : V(H) = Set.univ) (hU : H.IsUniform m) (hConn : H.IsConnected)
    {A : Hypermatrix m V ℝ[ε]} (hStd : stdPartTensor A = H.adjTensor m)
    {lam_s lam_d : ℝ} {xs xd : V → ℝ}
    (hlam_s_pos : 0 < lam_s) (hxs_pos : ∀ i : V, 0 < xs i)
    (heig_s : (H.adjTensor m).IsEigenvector lam_s xs) (hnorm : ∑ i : V, xs i ^ m = 1)
    (hlin : hypergraphDualMatrix m H lam_s xs *ᵥ xd =
      Hypermatrix.contract (dualPartTensor A) xs - lam_d • Hypermatrix.powVec (m - 1) xs)
    (horth : xs ⬝ᵥ xd = 0) :
    centralityEigenvalue hm hV hU hConn hStd = inl lam_s + inr lam_d ∧
      centralityVector hm hV hU hConn hStd = mkDualVec xs xd := by
  let lam' : ℝ[ε] := inl lam_s + inr lam_d
  let x' : V → ℝ[ε] := mkDualVec xs xd
  have hlam' : IsPosDualNumber lam' := by simpa [isPosDualNumber_iff, lam'] using hlam_s_pos
  have hx' : IsPosDualVec x' := isPosDualVec_mkDualVec.mpr hxs_pos
  have heig' : IsDualEigenvector A lam' x' := by
    refine ⟨stdPartVec_ne_zero_of_isPosDualVec hx', ?_⟩
    rw [thm3_1 hm A lam' x']
    simp only [x', lam', stdPartVec_mkDualVec, dualPartVec_mkDualVec, fst_add, fst_inl, fst_inr,
      add_zero, snd_add, snd_inl, snd_inr, zero_add, hStd]
    refine ⟨heig_s.2, ?_⟩
    rwa [← hypergraphDualMatrix_eq_dualLinearization hm hU]
  have horth' : stdPartVec x' ⬝ᵥ dualPartVec x' = 0 := by
    simpa [x'] using horth
  have hnorm' : ∑ i : V, stdPartVec x' i ^ m = 1 := by
    simpa [x'] using hnorm
  have heq := centralityVector_eq_of_spec hm hV hU hConn hStd hlam' hx' heig' horth' hnorm'
  exact ⟨heq.1.symm, heq.2.symm⟩

end Bridges

end Papers.arxiv_2509_26202
