module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priti Prasanna Mondal, M. Rajesh Kannan,
   Fouzul Atik, "When Are Standard Graph Products Isomorphic?", arXiv:2508.04137v1,
   https://arxiv.org/abs/2508.04137. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian
public import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
public import Papers.arxiv_2508_04137.Prelims

import PaperLib.LinearAlgebra.Matrix.Kronecker
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Distance Spectra of Cartesian Products and Odd Cycles

This module formalizes the distance-spectral infrastructure, Indulal's Cartesian product distance
spectrum theorem, and the distance spectrum of odd cycles via a real Fourier eigenbasis from
*When Are Standard Graph Products Isomorphic?* (`arXiv:2508.04137v1`) under standard Lean axioms.

## Main declarations

- **Transmission-regular graphs and real distance spectra**: `IsTransmissionRegular`,
  `isTransmissionRegular_def`, `isTransmissionRegular_iff`, `Iso.isTransmissionRegular_iff`,
  `distEigenvalues`, `distEigenvalues_def`, `distEigenvalues_antitone`,
  `roots_charpoly_distanceMatrix_real`, `charpoly_distanceMatrix_real_eq_prod`,
  `Iso.charpoly_distanceMatrix_eq`, `Iso.distEigenvalues_eq`,
  `distEigenvalues_zero_eq_of_isTransmissionRegular`.
- **Distance spectrum of Cartesian products (Indulal's theorem)**:
  `dist_boxProd_of_connected`, `roots_charpoly_distanceMatrix_boxProd_of_isTransmissionRegular`.
- **Odd-cycle distance structure and Fourier distance spectrum**:
  `connected_cycleGraph_of_one_le`, `cycleGraph_adj_iff_sub_eq_pm_one`, `dist_cycleGraph_of_odd`,
  `isTransmissionRegular_cycleGraph_odd`, `cycleDistEigval`, `cycleDistEigval_def`,
  `cycleDistEigval_zero`, `cycleDistEigval_eq_of_pos_le`,
  `distanceMatrix_mulVec_cycleFourierVec_odd`, `roots_charpoly_distanceMatrix_cycleGraph_odd`.

## Source correspondence

Corresponds to the distance-spectral infrastructure and Cartesian product theorem of
`main.tex`:
- Section 2, Theorem 2.6 (`main.tex:158–164`): `IsTransmissionRegular`, `distEigenvalues`,
  `distEigenvalues_zero_eq_of_isTransmissionRegular`, and
  `roots_charpoly_distanceMatrix_boxProd_of_isTransmissionRegular`.
- Section 3, Theorem 3.3 (`main.tex:287–293`, cycle distance eigenvalues):
  `isTransmissionRegular_cycleGraph_odd`, `cycleDistEigval`, `cycleDistEigval_zero`,
  `cycleDistEigval_eq_of_pos_le`, `distanceMatrix_mulVec_cycleFourierVec_odd`, and
  `roots_charpoly_distanceMatrix_cycleGraph_odd`.

## Formalization Notes

In Theorem 2.6 (`main.tex:160–163`), the source statement writes `k` for the transmission
regularity of `G` (then `s` in `spec_D(G)`) and `pt` in `ns + pt`; both are normalized to the
intended symbols `s` and `m` (`|W| * s + |V| * t`) in
`roots_charpoly_distanceMatrix_boxProd_of_isTransmissionRegular` (verified on `K₂ □ K₃` in
`Errata.lean` and documented in `README.md` §2 under Formalization Notes).
-/

public section

namespace Papers.arxiv_2508_04137

open SimpleGraph
open scoped Matrix Polynomial Kronecker InnerProductSpace

/-! ### 1. Transmission-Regular Graphs and Real Distance Spectra -/

section TransmissionAndSpectrum

/-- A finite simple graph `G` is `s`-transmission-regular if it is connected and every vertex
has transmission `s`. -/
@[expose, nolint defsWithUnderscore]
def IsTransmissionRegular {V : Type*} [Fintype V] (G : SimpleGraph V) (s : ℕ) : Prop :=
  G.Connected ∧ ∀ v : V, G.transmission v = s

/-- Definitional expansion of `IsTransmissionRegular`. -/
theorem isTransmissionRegular_def {V : Type*} [Fintype V] (G : SimpleGraph V) (s : ℕ) :
    IsTransmissionRegular G s = (G.Connected ∧ ∀ v : V, G.transmission v = s) :=
  rfl

/-- Characterization of `IsTransmissionRegular`. -/
@[simp, grind =]
theorem isTransmissionRegular_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (s : ℕ) :
    IsTransmissionRegular G s ↔ G.Connected ∧ ∀ v : V, G.transmission v = s :=
  Iff.rfl

/-- Graph isomorphisms preserve `IsTransmissionRegular`. -/
theorem Iso.isTransmissionRegular_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (s : ℕ) :
    IsTransmissionRegular G s ↔ IsTransmissionRegular H s := by
  refine ⟨fun ⟨hc, htr⟩ ↦ ⟨e.connected_iff.mp hc, fun w ↦ ?_⟩,
    fun ⟨hc, htr⟩ ↦ ⟨e.connected_iff.mpr hc, fun v ↦ ?_⟩⟩
  · have h := e.transmission_eq (e.symm w)
    rw [e.apply_symm_apply] at h
    exact h.trans (htr (e.symm w))
  · rw [← e.transmission_eq v]
    exact htr (e v)

/-- Real eigenvalues of the all-pairs distance matrix `G.distanceMatrix ℝ`, indexed in
nonincreasing order by `Fin (Fintype.card V)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def distEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Fin (Fintype.card V) → ℝ :=
  (G.isHermitian_distanceMatrix ℝ).eigenvalues₀

/-- Definitional expansion of `distEigenvalues`. -/
theorem distEigenvalues_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    distEigenvalues G = (G.isHermitian_distanceMatrix ℝ).eigenvalues₀ :=
  rfl

/-- The real distance eigenvalue tuple `distEigenvalues G` is antitone (nonincreasing). -/
theorem distEigenvalues_antitone {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Antitone (distEigenvalues G) :=
  (G.isHermitian_distanceMatrix ℝ).eigenvalues₀_antitone

/-- The multiset of real roots of `(G.distanceMatrix ℝ).charpoly` coincides with the multiset of
entries of `distEigenvalues G`. -/
theorem roots_charpoly_distanceMatrix_real {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    (G.distanceMatrix ℝ).charpoly.roots = Finset.univ.val.map (distEigenvalues G) := by
  simpa [distEigenvalues_def] using (G.isHermitian_distanceMatrix ℝ).roots_charpoly_eq_eigenvalues₀

/-- Linear factorization of `(G.distanceMatrix ℝ).charpoly` over `ℝ` into `distEigenvalues G`. -/
theorem charpoly_distanceMatrix_real_eq_prod {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    (G.distanceMatrix ℝ).charpoly =
      ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (distEigenvalues G i)) := by
  rw [(G.isHermitian_distanceMatrix ℝ).charpoly_eq]
  exact Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
    _ _ fun _ ↦ rfl

/-- Isomorphic finite simple graphs have equal real distance characteristic polynomials. -/
theorem Iso.charpoly_distanceMatrix_eq {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (G.distanceMatrix ℝ).charpoly = (H.distanceMatrix ℝ).charpoly := by
  rw [← e.reindex_distanceMatrix ℝ, Matrix.charpoly_reindex]

/-- Isomorphic finite simple graphs have equal ordered distance eigenvalue tuples up to
`finCongr`. -/
theorem Iso.distEigenvalues_eq {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    distEigenvalues G =
      distEigenvalues H ∘ finCongr (Fintype.card_congr e.toEquiv) := by
  have hlist : List.ofFn (distEigenvalues G) = List.ofFn (distEigenvalues H) := by
    rw [distEigenvalues_def, distEigenvalues_def,
      ← (G.isHermitian_distanceMatrix ℝ).sort_roots_charpoly_eq_eigenvalues₀,
      ← (H.isHermitian_distanceMatrix ℝ).sort_roots_charpoly_eq_eigenvalues₀,
      Iso.charpoly_distanceMatrix_eq e]
  funext i
  have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
  have hiW : i.val < Fintype.card W := Fintype.card_congr e.toEquiv ▸ i.isLt
  simp only [List.getElem?_ofFn, i.isLt, hiW, ↓reduceDIte, Option.some.injEq] at hget
  exact hget.trans (congrArg (distEigenvalues H) (Fin.ext rfl))

private lemma distanceMatrix_mulVec_const_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    {s : ℕ} (hG : IsTransmissionRegular G s) :
    G.distanceMatrix ℝ *ᵥ (fun _ : V ↦ (1 : ℝ)) = (s : ℝ) • (fun _ : V ↦ (1 : ℝ)) := by
  ext v
  simp only [Matrix.mulVec, dotProduct, distanceMatrix_apply, mul_one, Pi.smul_apply, smul_eq_mul]
  rw [← Nat.cast_sum, ← SimpleGraph.transmission_def, hG.2 v]

private lemma abs_le_of_distanceMatrix_mulVec_eq_smul {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {s : ℕ} (hG : IsTransmissionRegular G s) {μ : ℝ} {x : V → ℝ}
    (hx : x ≠ 0) (heig : G.distanceMatrix ℝ *ᵥ x = μ • x) :
    |μ| ≤ (s : ℝ) := by
  obtain ⟨v₀, _, hv₀⟩ :=
    Finset.exists_max_image Finset.univ (fun v : V ↦ |x v|) Finset.univ_nonempty
  have hv₀_pos : 0 < |x v₀| := by
    obtain ⟨u, hu⟩ := Function.ne_iff.mp hx
    exact (abs_pos.mpr hu).trans_le (hv₀ u (Finset.mem_univ u))
  have hrow : μ * x v₀ = ∑ u : V, (G.dist v₀ u : ℝ) * x u := by
    simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using (congrFun heig v₀).symm
  have hle : |μ| * |x v₀| ≤ (s : ℝ) * |x v₀| := by
    calc |μ| * |x v₀| = |μ * x v₀| := (abs_mul μ (x v₀)).symm
      _ = |∑ u : V, (G.dist v₀ u : ℝ) * x u| := by rw [hrow]
      _ ≤ ∑ u : V, |(G.dist v₀ u : ℝ) * x u| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ u : V, (G.dist v₀ u : ℝ) * |x u| :=
          Finset.sum_congr rfl fun u _ ↦ by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      _ ≤ ∑ u : V, (G.dist v₀ u : ℝ) * |x v₀| :=
          Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_left (hv₀ u hu) (Nat.cast_nonneg _)
      _ = (∑ u : V, (G.dist v₀ u : ℝ)) * |x v₀| := (Finset.sum_mul _ _ _).symm
      _ = (s : ℝ) * |x v₀| := by
          rw [← Nat.cast_sum, ← SimpleGraph.transmission_def, hG.2 v₀]
  exact le_of_mul_le_mul_right hle hv₀_pos

/-- For a nonempty `s`-transmission-regular graph `G`, the largest distance eigenvalue
`distEigenvalues G 0` equals `(s : ℝ)`. -/
theorem distEigenvalues_zero_eq_of_isTransmissionRegular {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} {s : ℕ} (hG : IsTransmissionRegular G s) :
    distEigenvalues G ⟨0, Fintype.card_pos⟩ = (s : ℝ) := by
  let b := (G.isHermitian_distanceMatrix ℝ).eigenvectorBasis
  let T := Matrix.toEuclideanLin (G.distanceMatrix ℝ)
  have hT : T.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (G.isHermitian_distanceMatrix ℝ)
  let u₀ : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
    obtain ⟨v⟩ := ‹Nonempty V›
    have hv := congrArg (fun x : EuclideanSpace ℝ V ↦ x v) h0
    simp [u₀] at hv
  have hTu₀ : T u₀ = (s : ℝ) • u₀ := by
    apply PiLp.ext fun v ↦ ?_
    simpa [T, Matrix.toLpLin_apply, u₀] using congrFun (distanceMatrix_mulVec_const_one hG) v
  have hex : ∃ i : V, b.repr u₀ i ≠ 0 := by
    by_contra hno; push Not at hno; apply hu₀_ne
    rw [← b.sum_repr' u₀]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [← b.repr_apply_apply, hno i, zero_smul]
  obtain ⟨i₀, hi₀⟩ := hex
  have h_eig_eq : (G.isHermitian_distanceMatrix ℝ).eigenvalues i₀ = (s : ℝ) := by
    have h1 : inner ℝ (b i₀) (T u₀) = (s : ℝ) * b.repr u₀ i₀ := by
      rw [hTu₀, inner_smul_right, b.repr_apply_apply]
    have h2 : inner ℝ (b i₀) (T u₀) =
        (G.isHermitian_distanceMatrix ℝ).eigenvalues i₀ * b.repr u₀ i₀ := by
      rw [← hT (b i₀) u₀, b.repr_apply_apply]
      have hTb : T (b i₀) = (G.isHermitian_distanceMatrix ℝ).eigenvalues i₀ • b i₀ := by
        apply PiLp.ext fun v ↦ ?_
        simpa [T, Matrix.toLpLin_apply] using
          congrFun ((G.isHermitian_distanceMatrix ℝ).mulVec_eigenvectorBasis i₀) v
      rw [hTb, inner_smul_left, starRingEnd_apply, star_trivial]
    exact mul_right_cancel₀ hi₀ (h2.symm.trans h1)
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  let k₀ : Fin (Fintype.card V) := e.symm i₀
  have hk₀ : distEigenvalues G k₀ = (s : ℝ) := by
    have hev : (G.isHermitian_distanceMatrix ℝ).eigenvalues i₀ = distEigenvalues G k₀ := by
      simp [Matrix.IsHermitian.eigenvalues, distEigenvalues_def, k₀, e]
    exact hev.symm.trans h_eig_eq
  have hle_s : distEigenvalues G ⟨0, Fintype.card_pos⟩ ≤ (s : ℝ) := by
    let j₀ := e ⟨0, Fintype.card_pos⟩
    have hj₀ : (G.isHermitian_distanceMatrix ℝ).eigenvalues j₀ =
        distEigenvalues G ⟨0, Fintype.card_pos⟩ := by
      simp [Matrix.IsHermitian.eigenvalues, distEigenvalues_def, j₀, e]
    have hvec_ne : (⇑(b j₀) : V → ℝ) ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.2 (b.orthonormal.ne_zero j₀)
    have hmul := (G.isHermitian_distanceMatrix ℝ).mulVec_eigenvectorBasis j₀
    rw [hj₀] at hmul
    exact (le_abs_self _).trans (abs_le_of_distanceMatrix_mulVec_eq_smul hG hvec_ne hmul)
  exact le_antisymm hle_s (hk₀ ▸ (distEigenvalues_antitone G) (Fin.zero_le k₀))

end TransmissionAndSpectrum

/-! ### 2. Distance Spectrum of the Cartesian Product of Transmission-Regular Graphs -/

section BoxProdDistanceSpectrum

/-- In the Cartesian product `G □ H` of two connected graphs `G` and `H`, the graph distance
between `(u₁, w₁)` and `(u₂, w₂)` equals `G.dist u₁ u₂ + H.dist w₁ w₂`. -/
theorem dist_boxProd_of_connected {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) (x y : V × W) :
    (G □ H).dist x y = G.dist x.1 y.1 + H.dist x.2 y.2 := by
  have hreach : (G □ H).Reachable x y := (hG.boxProd hH) x y
  have hed : ((G □ H).dist x y : ℕ∞) = ((G.dist x.1 y.1 + H.dist x.2 y.2 : ℕ) : ℕ∞) := by
    rw [hreach.coe_dist_eq_edist, edist_boxProd, ← (hG x.1 y.1).coe_dist_eq_edist,
      ← (hH x.2 y.2).coe_dist_eq_edist, Nat.cast_add]
  exact Nat.cast_injective hed

private lemma distanceMatrix_boxProd_eq_kronecker {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected) :
    (G □ H).distanceMatrix ℝ =
      (G.distanceMatrix ℝ) ⊗ₖ (Matrix.of fun _ _ : W ↦ (1 : ℝ)) +
        (Matrix.of fun _ _ : V ↦ (1 : ℝ)) ⊗ₖ (H.distanceMatrix ℝ) := by
  ext ⟨u₁, w₁⟩ ⟨u₂, w₂⟩
  simp only [distanceMatrix_apply, Matrix.add_apply, Matrix.kronecker_apply, Matrix.of_apply,
    mul_one, one_mul, dist_boxProd_of_connected hG hH, Nat.cast_add]

private structure OrthDistEigenbasis {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (s : ℕ) where
  basis : OrthonormalBasis (Option (Fin (Fintype.card V - 1))) ℝ (EuclideanSpace ℝ V)
  eig : Option (Fin (Fintype.card V - 1)) → ℝ
  eig_none : eig none = (s : ℝ)
  mulVec_dist : ∀ a, G.distanceMatrix ℝ *ᵥ ⇑(basis a) = eig a • ⇑(basis a)
  mulVec_ones_none : (Matrix.of fun _ _ : V ↦ (1 : ℝ)) *ᵥ ⇑(basis none) =
    (Fintype.card V : ℝ) • ⇑(basis none)
  mulVec_ones_some : ∀ i, (Matrix.of fun _ _ : V ↦ (1 : ℝ)) *ᵥ ⇑(basis (some i)) = 0
  map_eig_some :
    Finset.univ.val.map (fun i ↦ eig (some i)) =
      (Finset.univ.erase ⟨0, Fintype.card_pos⟩).val.map (distEigenvalues G)

private noncomputable def buildOrthDistEigenbasis {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) (s : ℕ) (hG : IsTransmissionRegular G s) :
    OrthDistEigenbasis G s := by
  classical
  let m : ℕ := Fintype.card V
  have hm_pos : 0 < m := Fintype.card_pos
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  let c : ℝ := (Real.sqrt (m : ℝ))⁻¹
  have hc_ne : c ≠ 0 := by positivity
  let u₁ : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let u₀ : EuclideanSpace ℝ V := c • u₁
  have hu₀_inner : inner ℝ u₀ u₀ = 1 := by
    simp only [u₀, u₁, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      EuclideanSpace.inner_toLp_toLp, dotProduct, mul_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    rw [← mul_assoc, show c * c = (m : ℝ)⁻¹ by
      simp only [c, ← mul_inv, Real.mul_self_sqrt hm_real.le], inv_mul_cancel₀ hm_real.ne']
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by simp [h0] at hu₀_inner
  let T : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V :=
    Matrix.toEuclideanLin (G.distanceMatrix ℝ)
  have hT : T.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (G.isHermitian_distanceMatrix ℝ)
  have hTu₁ : T u₁ = (s : ℝ) • u₁ := by
    apply PiLp.ext fun v ↦ ?_
    simpa [T, Matrix.toLpLin_apply, u₁] using congrFun (distanceMatrix_mulVec_const_one hG) v
  have hTu₀ : T u₀ = (s : ℝ) • u₀ := by dsimp [u₀]; rw [map_smul, hTu₁, smul_comm]
  let U : Submodule ℝ (EuclideanSpace ℝ V) := Submodule.span ℝ {u₀}
  let K : Submodule ℝ (EuclideanSpace ℝ V) := Uᗮ
  have hinv : ∀ x ∈ K, T x ∈ K := fun x hx y hy ↦ by
    rw [← hT y x]
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact hx (T (r • u₀)) (by
      rw [map_smul, hTu₀, smul_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  have hdim : Module.finrank ℝ K = m - 1 := by
    have hadd := U.finrank_add_finrank_orthogonal
    have hU : Module.finrank ℝ U = 1 := finrank_span_singleton hu₀_ne
    have hE : Module.finrank ℝ (EuclideanSpace ℝ V) = m := finrank_euclideanSpace
    dsimp [K] at *; omega
  let TK := T.restrict hinv
  have hTK : TK.IsSymmetric := hT.restrict_invariant hinv
  let bK := hTK.eigenvectorBasis hdim
  let μK := hTK.eigenvalues hdim
  let v : Option (Fin (m - 1)) → EuclideanSpace ℝ V
    | none => u₀
    | some j => (bK j : EuclideanSpace ℝ V)
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    rintro (a | i) (b | j)
    · simpa [v] using hu₀_inner
    · simp only [v, reduceCtorEq, ↓reduceIte]; exact (bK j).2 u₀ (Submodule.subset_span rfl)
    · simp only [v, reduceCtorEq, ↓reduceIte]; rw [real_inner_comm]
      exact (bK i).2 u₀ (Submodule.subset_span rfl)
    · simpa [v, Submodule.coe_inner] using orthonormal_iff_ite.mp bK.orthonormal i j
  let B : OrthonormalBasis (Option (Fin (m - 1))) ℝ (EuclideanSpace ℝ V) :=
    OrthonormalBasis.mk hv_ortho (hv_ortho.linearIndependent.span_eq_top_of_card_eq_finrank'
      (by simp [m, finrank_euclideanSpace]; omega)).ge
  let eig : Option (Fin (m - 1)) → ℝ
    | none => (s : ℝ)
    | some j => μK j
  have hB_none : ⇑(B none) = ⇑u₀ := funext fun _ ↦ by simp [B, v]
  have hB_some : ∀ j, ⇑(B (some j)) = ⇑(bK j : EuclideanSpace ℝ V) :=
    fun j ↦ funext fun _ ↦ by simp [B, v]
  have hmulVec_dist : ∀ a, G.distanceMatrix ℝ *ᵥ ⇑(B a) = eig a • ⇑(B a) := by
    rintro (a | j)
    · rw [hB_none]; ext w
      simpa [eig, T, Matrix.toLpLin_apply] using
        congrArg (fun x : EuclideanSpace ℝ V ↦ x w) hTu₀
    · rw [hB_some j]; ext w
      have hTKj : T (bK j : EuclideanSpace ℝ V) = μK j • (bK j : EuclideanSpace ℝ V) :=
        congrArg Subtype.val (hTK.apply_eigenvectorBasis hdim j)
      have hrow := congrArg (fun x : EuclideanSpace ℝ V ↦ x w) hTKj
      dsimp only [T] at hrow
      rw [Matrix.toLpLin_apply] at hrow
      exact hrow
  have hroots_B := roots_charpoly_of_orthonormalEigenbasis (G.distanceMatrix ℝ) B eig hmulVec_dist
  have hsum_univ_opt :
      Finset.univ.val.map eig = (s : ℝ) ::ₘ Finset.univ.val.map (fun i ↦ eig (some i)) := by
    have huniv : (Finset.univ : Finset (Option (Fin (m - 1)))) =
        insert none (Finset.univ.map ⟨some, Option.some_injective _⟩) := by
      ext (a | i) <;> simp
    rw [huniv, Finset.insert_val_of_notMem (by simp), Multiset.map_cons, Finset.map_val,
      Multiset.map_map]; rfl
  have hsum_univ_dist :
      Finset.univ.val.map (distEigenvalues G) =
        (s : ℝ) ::ₘ (Finset.univ.erase ⟨0, hm_pos⟩).val.map (distEigenvalues G) := by
    have huniv : (Finset.univ : Finset (Fin m)) =
        insert ⟨0, hm_pos⟩ (Finset.univ.erase ⟨0, hm_pos⟩) := by
      ext i; by_cases hi : i = ⟨0, hm_pos⟩ <;> simp [hi]
    conv_lhs => rw [huniv]
    rw [Finset.insert_val_of_notMem (Finset.notMem_erase _ _), Multiset.map_cons,
      distEigenvalues_zero_eq_of_isTransmissionRegular hG]
  have hmap_some :
      Finset.univ.val.map (fun i ↦ eig (some i)) =
        (Finset.univ.erase ⟨0, hm_pos⟩).val.map (distEigenvalues G) := by
    have hboth := hroots_B.symm.trans (roots_charpoly_distanceMatrix_real G)
    rw [hsum_univ_opt, hsum_univ_dist] at hboth
    exact (Multiset.cons_inj_right (s : ℝ)).mp hboth
  refine ⟨B, eig, rfl, hmulVec_dist, ?_, ?_, hmap_some⟩
  · rw [hB_none]; ext w; simp [u₀, u₁, Matrix.mulVec, dotProduct, mul_comm, m]
  · intro j; rw [hB_some j]; ext w
    have horth : inner ℝ u₀ (bK j : EuclideanSpace ℝ V) = 0 :=
      (bK j).2 u₀ (Submodule.subset_span rfl)
    rw [show u₀ = c • u₁ from rfl, inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct] at horth
    have hsum0 : ∑ x : V, (bK j : EuclideanSpace ℝ V) x = 0 :=
      mul_left_cancel₀ hc_ne (by simpa [u₁, mul_zero] using horth)
    simpa [Matrix.mulVec, dotProduct] using hsum0

private def optionProdEquiv (α β : Type*) :
    Unit ⊕ (α ⊕ (β ⊕ (α × β))) ≃ Option α × Option β where
  toFun
    | .inl () => (none, none)
    | .inr (.inl a) => (some a, none)
    | .inr (.inr (.inl b)) => (none, some b)
    | .inr (.inr (.inr p)) => (some p.1, some p.2)
  invFun
    | (none, none) => .inl ()
    | (some a, none) => .inr (.inl a)
    | (none, some b) => .inr (.inr (.inl b))
    | (some a, some b) => .inr (.inr (.inr (a, b)))
  left_inv
    | .inl () => rfl
    | .inr (.inl _) => rfl
    | .inr (.inr (.inl _)) => rfl
    | .inr (.inr (.inr _)) => rfl
  right_inv
    | (none, none) => rfl
    | (some _, none) => rfl
    | (none, some _) => rfl
    | (some _, some _) => rfl

private lemma multiset_map_univ_equiv {ι₁ ι₂ γ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) (f : ι₂ → γ) :
    (Finset.univ : Finset ι₂).val.map f = (Finset.univ : Finset ι₁).val.map (f ∘ e) := by
  have h : (Finset.univ : Finset ι₂) = Finset.univ.map e.toEmbedding := by ext y; simp
  rw [h, Finset.map_val, Multiset.map_map]; rfl

private lemma multiset_map_univ_sum {A B γ : Type*} [Fintype A] [Fintype B] (g : A ⊕ B → γ) :
    (Finset.univ : Finset (A ⊕ B)).val.map g =
      Finset.univ.val.map (g ∘ Sum.inl) + Finset.univ.val.map (g ∘ Sum.inr) := by
  have hdisj : Disjoint ((Finset.univ : Finset A).map ⟨Sum.inl, Sum.inl_injective⟩)
      ((Finset.univ : Finset B).map ⟨Sum.inr, Sum.inr_injective⟩) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      simp only [Finset.mem_map, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with ⟨a, rfl⟩; rcases h2 with ⟨b, hab⟩
      dsimp at hab; cases hab
  have huniv : (Finset.univ : Finset (A ⊕ B)) =
      ((Finset.univ : Finset A).map ⟨Sum.inl, Sum.inl_injective⟩).disjUnion
        ((Finset.univ : Finset B).map ⟨Sum.inr, Sum.inr_injective⟩) hdisj := by
    ext (a | b) <;> simp
  rw [huniv, Finset.disjUnion_val, Multiset.map_add, Finset.map_val, Finset.map_val,
    Multiset.map_map, Multiset.map_map]; rfl

private lemma multiset_map_prod_option {α β γ : Type*} [Fintype α] [Fintype β]
    (f : Option α → Option β → γ) :
    (Finset.univ : Finset (Option α × Option β)).val.map (fun p ↦ f p.1 p.2) =
      {f none none} + Finset.univ.val.map (fun a ↦ f (some a) none) +
        Finset.univ.val.map (fun b ↦ f none (some b)) +
        (Finset.univ : Finset (α × β)).val.map (fun p ↦ f (some p.1) (some p.2)) := by
  rw [multiset_map_univ_equiv (optionProdEquiv α β) (fun p ↦ f p.1 p.2),
    multiset_map_univ_sum, multiset_map_univ_sum, multiset_map_univ_sum]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.singleton_val,
    Multiset.map_singleton, Function.comp_def, optionProdEquiv, Equiv.coe_fn_mk]
  rw [add_assoc ({f none none} : Multiset γ), add_assoc ({f none none} : Multiset γ)]
  simp only [add_assoc]

/-- **Indulal's theorem (2009)**: for nonempty finite `s`-transmission-regular `G` on `m` vertices
and `t`-transmission-regular `H` on `n` vertices, the multiset of real distance eigenvalues
(with algebraic multiplicities) of the Cartesian product `G □ H` consists of `n * s + m * t`,
`n * μ_i` for `i ≠ 0`, `m * η_j` for `j ≠ 0`, and `0` with multiplicity `(m - 1) * (n - 1)`. -/
theorem roots_charpoly_distanceMatrix_boxProd_of_isTransmissionRegular
    {V W : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype W] [DecidableEq W] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} {s t : ℕ}
    (hG : IsTransmissionRegular G s) (hH : IsTransmissionRegular H t) :
    ((G □ H).distanceMatrix ℝ).charpoly.roots =
      {(Fintype.card W : ℝ) * (s : ℝ) + (Fintype.card V : ℝ) * (t : ℝ)} +
        ((Finset.univ.erase ⟨0, Fintype.card_pos⟩).val.map
          fun i ↦ (Fintype.card W : ℝ) * distEigenvalues G i) +
        ((Finset.univ.erase ⟨0, Fintype.card_pos⟩).val.map
          fun j ↦ (Fintype.card V : ℝ) * distEigenvalues H j) +
        Multiset.replicate ((Fintype.card V - 1) * (Fintype.card W - 1)) (0 : ℝ) := by
  classical
  let dG := buildOrthDistEigenbasis G s hG
  let dH := buildOrthDistEigenbasis H t hH
  let ιG := Option (Fin (Fintype.card V - 1))
  let ιH := Option (Fin (Fintype.card W - 1))
  let v : ιG × ιH → EuclideanSpace ℝ (V × W) :=
    fun p ↦ WithLp.toLp 2 fun uw : V × W ↦ (dG.basis p.1) uw.1 * (dH.basis p.2) uw.2
  have hon : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro p q
    have hG_dot : ∑ x : V, dG.basis p.1 x * dG.basis q.1 x = if p.1 = q.1 then 1 else 0 := by
      simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using
        orthonormal_iff_ite.mp dG.basis.orthonormal p.1 q.1
    have hH_dot : ∑ y : W, dH.basis p.2 y * dH.basis q.2 y = if p.2 = q.2 then 1 else 0 := by
      simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using
        orthonormal_iff_ite.mp dH.basis.orthonormal p.2 q.2
    calc inner ℝ (v p) (v q)
        = ∑ uw : V × W,
            (dG.basis q.1 uw.1 * dH.basis q.2 uw.2) * (dG.basis p.1 uw.1 * dH.basis p.2 uw.2) := by
          simp [v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      _ = ∑ x : V, ∑ y : W,
            (dG.basis p.1 x * dG.basis q.1 x) * (dH.basis p.2 y * dH.basis q.2 y) := by
          rw [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
      _ = (∑ x : V, dG.basis p.1 x * dG.basis q.1 x) *
            (∑ y : W, dH.basis p.2 y * dH.basis q.2 y) := by rw [Finset.sum_mul_sum]
      _ = (if p.1 = q.1 then 1 else 0) * (if p.2 = q.2 then 1 else 0) := by rw [hG_dot, hH_dot]
      _ = if p = q then 1 else 0 := by
          by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;>
            simp [h1, h2, Prod.ext_iff]
  have hcard : Fintype.card (ιG × ιH) = Module.finrank ℝ (EuclideanSpace ℝ (V × W)) := by
    simp only [ιG, ιH, Fintype.card_prod, Fintype.card_option, Fintype.card_fin,
      finrank_euclideanSpace]
    rw [Nat.sub_add_cancel Fintype.card_pos, Nat.sub_add_cancel Fintype.card_pos]
  let B := OrthonormalBasis.mk hon (hon.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge
  let eigGH : ιG → ιH → ℝ
    | none, none => (Fintype.card W : ℝ) * (s : ℝ) + (Fintype.card V : ℝ) * (t : ℝ)
    | some i, none => (Fintype.card W : ℝ) * dG.eig (some i)
    | none, some j => (Fintype.card V : ℝ) * dH.eig (some j)
    | some _, some _ => 0
  have heig : ∀ p : ιG × ιH, (G □ H).distanceMatrix ℝ *ᵥ ⇑(B p) = eigGH p.1 p.2 • ⇑(B p) := by
    have hBp : ∀ a b, ⇑(B (a, b)) = fun uw : V × W ↦ (dG.basis a) uw.1 * (dH.basis b) uw.2 :=
      fun a b ↦ funext fun _ ↦ by simp [B, v]
    have hG0 : ∀ i, (Matrix.of fun _ _ : V ↦ (1 : ℝ)) *ᵥ ⇑(dG.basis (some i)) =
        (0 : ℝ) • ⇑(dG.basis (some i)) := fun i ↦ by rw [zero_smul]; exact dG.mulVec_ones_some i
    have hH0 : ∀ j, (Matrix.of fun _ _ : W ↦ (1 : ℝ)) *ᵥ ⇑(dH.basis (some j)) =
        (0 : ℝ) • ⇑(dH.basis (some j)) := fun j ↦ by rw [zero_smul]; exact dH.mulVec_ones_some j
    rintro ⟨a | i, b | j⟩
    · rw [hBp, distanceMatrix_boxProd_eq_kronecker hG.1 hH.1, Matrix.add_mulVec,
        Matrix.kronecker_mulVec_mul_of_mulVec_eq_smul (dG.mulVec_dist none) dH.mulVec_ones_none,
        Matrix.kronecker_mulVec_mul_of_mulVec_eq_smul dG.mulVec_ones_none (dH.mulVec_dist none),
        dG.eig_none, dH.eig_none, ← add_smul, mul_comm (s : ℝ)]
    · rw [hBp, distanceMatrix_boxProd_eq_kronecker hG.1 hH.1, Matrix.add_mulVec,
        Matrix.kronecker_mulVec_mul_of_mulVec_eq_smul (dG.mulVec_dist none) (hH0 j),
        Matrix.kronecker_mulVec_mul_of_mulVec_eq_smul dG.mulVec_ones_none (dH.mulVec_dist (some j)),
        mul_zero, zero_smul, zero_add]
    · rw [hBp, distanceMatrix_boxProd_eq_kronecker hG.1 hH.1, Matrix.add_mulVec,
        Matrix.kronecker_mulVec_mul_of_mulVec_eq_smul (dG.mulVec_dist (some i)) dH.mulVec_ones_none,
        Matrix.kronecker_mulVec_mul_of_mulVec_eq_smul (hG0 i) (dH.mulVec_dist none),
        zero_mul, zero_smul, add_zero, mul_comm (dG.eig (some i))]
    · rw [hBp, distanceMatrix_boxProd_eq_kronecker hG.1 hH.1, Matrix.add_mulVec,
        Matrix.kronecker_mulVec_mul_of_mulVec_eq_smul (dG.mulVec_dist (some i)) (hH0 j),
        Matrix.kronecker_mulVec_mul_of_mulVec_eq_smul (hG0 i) (dH.mulVec_dist (some j)),
        mul_zero, zero_mul, zero_smul, add_zero]
  rw [roots_charpoly_of_orthonormalEigenbasis ((G □ H).distanceMatrix ℝ) B
    (fun p ↦ eigGH p.1 p.2) heig, multiset_map_prod_option]
  have h1 : Finset.univ.val.map (fun i ↦ eigGH (some i) none) =
      (Finset.univ.erase ⟨0, Fintype.card_pos⟩).val.map
        (fun i ↦ (Fintype.card W : ℝ) * distEigenvalues G i) := by
    rw [show Finset.univ.val.map (fun i ↦ eigGH (some i) none) =
        (Finset.univ.val.map fun i ↦ dG.eig (some i)).map ((Fintype.card W : ℝ) * ·) from
      (Multiset.map_map _ _ _).symm, dG.map_eig_some, Multiset.map_map]; rfl
  have h2 : Finset.univ.val.map (fun j ↦ eigGH none (some j)) =
      (Finset.univ.erase ⟨0, Fintype.card_pos⟩).val.map
        (fun j ↦ (Fintype.card V : ℝ) * distEigenvalues H j) := by
    rw [show Finset.univ.val.map (fun j ↦ eigGH none (some j)) =
        (Finset.univ.val.map fun j ↦ dH.eig (some j)).map ((Fintype.card V : ℝ) * ·) from
      (Multiset.map_map _ _ _).symm, dH.map_eig_some, Multiset.map_map]; rfl
  have h3 : (Finset.univ : Finset (Fin (Fintype.card V - 1) × Fin (Fintype.card W - 1))).val.map
      (fun p ↦ eigGH (some p.1) (some p.2)) =
      Multiset.replicate ((Fintype.card V - 1) * (Fintype.card W - 1)) (0 : ℝ) := by
    rw [show (fun p : Fin (Fintype.card V - 1) × Fin (Fintype.card W - 1) ↦
        eigGH (some p.1) (some p.2)) = fun _ ↦ (0 : ℝ) from rfl, Multiset.map_const',
      Finset.card_val, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [h1, h2, h3]

end BoxProdDistanceSpectrum

/-! ### 3. Odd-Cycle Distance Structure and Fourier Distance Spectrum -/

section OddCycleDistanceSpectrum

/-- Every cycle graph `cycleGraph n` with `1 ≤ n` is connected. -/
theorem connected_cycleGraph_of_one_le {n : ℕ} (hn : 1 ≤ n) : (cycleGraph n).Connected := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact connected_cycleGraph_add_one

/-- Adjacency characterization for `cycleGraph n` (`3 ≤ n`): `x` and `y` are adjacent iff
`y = x + 1` or `x = y + 1` modulo `n`. -/
theorem cycleGraph_adj_iff_sub_eq_pm_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (x y : Fin n) :
    (cycleGraph n).Adj x y ↔ y = x + 1 ∨ x = y + 1 := by
  refine ⟨TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj, fun h ↦ ?_⟩
  rcases h with rfl | rfl
  · exact TauCeti.cycleGraph_adj_add_one hn x
  · exact (TauCeti.cycleGraph_adj_add_one hn y).symm

/-- For every odd cycle `cycleGraph n` (`3 ≤ n`, `Odd n`), graph distance equals `cycleDist n`. -/
theorem dist_cycleGraph_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (i j : Fin n) :
    (cycleGraph n).dist i j = cycleDist n i j := by
  have hconn := connected_cycleGraph_of_one_le (by omega : 1 ≤ n)
  have hd : cycleDist n i j ≤ n / 2 := by
    rcases eq_or_ne i j with rfl | hne
    · simp
    · rw [cycleDist_def]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := Fin.coe_sub_iff_le.mpr hlt.le
        have h2 := Fin.coe_sub_iff_lt.mpr hlt
        omega
      · have h1 := Fin.coe_sub_iff_le.mpr hgt.le
        have h2 := Fin.coe_sub_iff_lt.mpr hgt
        omega
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp⟩ := (exists_walk_cycleGraph_length_iff hn hodd i j (cycleDist n i j)).mpr
      (Or.inl ⟨le_rfl, rfl⟩)
    exact hp ▸ dist_le p
  · obtain ⟨p, hp⟩ := (hconn i j).exists_walk_length_eq_dist
    have hlen := (exists_walk_cycleGraph_length_iff hn hodd i j p.length).mp ⟨p, rfl⟩
    rw [← hp]
    rcases hlen with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega

private def oddCyclePermEquiv (m : ℕ) : Unit ⊕ (Fin m ⊕ Fin m) ≃ Fin (2 * m + 1) where
  toFun
    | .inl () => 0
    | .inr (.inl k) => ⟨k.val + 1, by omega⟩
    | .inr (.inr k) => ⟨2 * m - k.val, by omega⟩
  invFun x :=
    if h0 : x.val = 0 then .inl ()
    else if hle : x.val ≤ m then .inr (.inl ⟨x.val - 1, by omega⟩)
    else .inr (.inr ⟨2 * m - x.val, by omega⟩)
  left_inv
    | .inl () => by simp
    | .inr (.inl k) => by have hk := k.isLt; simp [show k.val + 1 ≤ m by omega]
    | .inr (.inr k) => by
      have hk := k.isLt
      simp only [show 2 * m - k.val ≠ 0 by omega, ↓reduceDIte,
        show ¬ (2 * m - k.val ≤ m) by omega]
      congr 2; ext; dsimp; omega
  right_inv x := by
    have hx := x.isLt
    by_cases h0 : x.val = 0
    · ext; simp [h0]
    · by_cases hle : x.val ≤ m
      · ext; simp [h0, hle]; omega
      · ext; simp [h0, hle]; omega

private lemma fin_neg_succ_val {m : ℕ} (k : Fin m) :
    (-⟨k.val + 1, by omega⟩ : Fin (2 * m + 1)).val = 2 * m - k.val := by
  have hk := k.isLt; rw [Fin.val_neg]; split_ifs with h0
  · exact absurd (congrArg Fin.val h0) (by simp)
  · simp

private lemma sum_fin_odd_split {m : ℕ} {M : Type*} [AddCommMonoid M]
    (g : Fin (2 * m + 1) → M) :
    ∑ r : Fin (2 * m + 1), g r =
      g 0 + ∑ k : Fin m, (g ⟨k.val + 1, by omega⟩ + g (-⟨k.val + 1, by omega⟩)) := by
  have heq : ∀ k : Fin m,
      (⟨2 * m - k.val, by omega⟩ : Fin (2 * m + 1)) = -⟨k.val + 1, by omega⟩ := fun k ↦
    Fin.ext (fin_neg_succ_val k).symm
  rw [← Fintype.sum_equiv (oddCyclePermEquiv m) _ g fun _ ↦ rfl]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, oddCyclePermEquiv, Equiv.coe_fn_mk,
    heq, Finset.sum_add_distrib]

private lemma sum_Icc_one_eq_sum_fin (m : ℕ) {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ k ∈ Finset.Icc 1 m, f k = ∑ k : Fin m, f (k.val + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), Fin.sum_univ_castSucc, ih]; rfl

private lemma cycleDist_add_left {n : ℕ} (v r : Fin n) :
    cycleDist n v (v + r) = min r.val (-r).val := by
  have : NeZero n := v.neZero
  rw [cycleDist_def, show v + r - v = r by abel, show v - (v + r) = -r by abel]

private lemma sum_Icc_nat_double (m : ℕ) : 2 * ∑ k ∈ Finset.Icc 1 m, k = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), mul_add, ih]; ring

/-- Every odd cycle graph `cycleGraph n` (`3 ≤ n`, `Odd n`) is `((n ^ 2 - 1) / 4)`-transmission-
regular. -/
theorem isTransmissionRegular_cycleGraph_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    IsTransmissionRegular (cycleGraph n) ((n ^ 2 - 1) / 4) := by
  obtain ⟨m, rfl⟩ := hodd; have hm : 1 ≤ m := by omega
  refine ⟨connected_cycleGraph_of_one_le (by omega : 1 ≤ 2 * m + 1), fun v ↦ ?_⟩
  rw [SimpleGraph.transmission_def]
  have hsum : ∑ u : Fin (2 * m + 1), (cycleGraph (2 * m + 1)).dist v u =
      ∑ r : Fin (2 * m + 1), min r.val (-r).val := by
    refine Fintype.sum_equiv (Equiv.addLeft v).symm _ _ fun r ↦ ?_
    change (cycleGraph (2 * m + 1)).dist v r = min (-v + r).val (-(-v + r)).val
    have hrv : v + (-v + r) = r := by abel
    conv_lhs => rw [← hrv, dist_cycleGraph_of_odd hn ⟨m, rfl⟩, cycleDist_add_left]
  rw [hsum, sum_fin_odd_split]
  have h0 : min (0 : Fin (2 * m + 1)).val (-(0 : Fin (2 * m + 1))).val = 0 := by simp
  have hterm : ∀ k : Fin m,
      min (⟨k.val + 1, by omega⟩ : Fin (2 * m + 1)).val
        (-⟨k.val + 1, by omega⟩ : Fin (2 * m + 1)).val +
      min (-⟨k.val + 1, by omega⟩ : Fin (2 * m + 1)).val
        (-(-⟨k.val + 1, by omega⟩) : Fin (2 * m + 1)).val = 2 * (k.val + 1) := fun k ↦ by
    have hk := k.isLt; have hval : (⟨k.val + 1, by omega⟩ : Fin (2 * m + 1)).val = k.val + 1 := rfl
    rw [neg_neg, fin_neg_succ_val k, hval]; omega
  simp_rw [h0, hterm, zero_add, ← Finset.mul_sum]
  rw [← sum_Icc_one_eq_sum_fin m (fun r ↦ r), sum_Icc_nat_double]
  have hsq : (2 * m + 1) ^ 2 - 1 = 4 * (m * (m + 1)) := by
    have : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
    omega
  rw [hsq, Nat.mul_div_right _ (by omega)]

/-- Closed-form distance eigenvalue sum for `cycleGraph n` at frequency `j`:
`2 * ∑ k ∈ Finset.Icc 1 (n / 2), k * cos (2π j k / n)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def cycleDistEigval (n j : ℕ) : ℝ :=
  2 * ∑ k ∈ Finset.Icc 1 (n / 2),
    (k : ℝ) * Real.cos (2 * Real.pi * (j : ℝ) * (k : ℝ) / (n : ℝ))

/-- Definitional expansion of `cycleDistEigval`. -/
theorem cycleDistEigval_def (n j : ℕ) :
    cycleDistEigval n j =
      2 * ∑ k ∈ Finset.Icc 1 (n / 2),
        (k : ℝ) * Real.cos (2 * Real.pi * (j : ℝ) * (k : ℝ) / (n : ℝ)) :=
  rfl

/-- At frequency `j = 0`, `cycleDistEigval n 0` equals `(n ^ 2 - 1) / 4` when `Odd n`. -/
theorem cycleDistEigval_zero {n : ℕ} (hodd : Odd n) :
    cycleDistEigval n 0 = (((n ^ 2 - 1) / 4 : ℕ) : ℝ) := by
  obtain ⟨m, rfl⟩ := hodd
  have hhalf : (2 * m + 1) / 2 = m := by omega
  have hdiv : ((2 * m + 1) ^ 2 - 1) / 4 = m * (m + 1) := by
    have hsq : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
    omega
  rw [cycleDistEigval_def, hhalf, hdiv]
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero, mul_one]
  rw [← Nat.cast_sum, ← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, sum_Icc_nat_double m]

private lemma trig_linear_cos_sum (K : ℕ) (θ : ℝ) :
    4 * (Real.sin θ) ^ 2 * ∑ r ∈ Finset.Icc 1 K, (r : ℝ) * Real.cos (2 * (r : ℝ) * θ) =
      2 * (K : ℝ) * Real.sin θ * Real.sin ((2 * (K : ℝ) + 1) * θ) -
        (1 - Real.cos (2 * (K : ℝ) * θ)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ K + 1), mul_add, ih]
    set a : ℝ := (2 * (K : ℝ) + 2) * θ
    set b : ℝ := (2 * (K : ℝ) + 1) * θ
    have h1 : (2 * ((K + 1 : ℕ) : ℝ) + 1) * θ = a + θ := by push_cast; ring
    have ha : 2 * ((K + 1 : ℕ) : ℝ) * θ = a := by push_cast; ring
    have hab : a = b + θ := by dsimp [a, b]; ring
    have h4 : 2 * (K : ℝ) * θ = b - θ := by ring
    rw [h1, ha, Real.sin_add, h4, Real.cos_sub, hab, Real.sin_add, Real.cos_add]
    have hcsq : (Real.cos θ) ^ 2 = 1 - (Real.sin θ) ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    push_cast
    linear_combination -2 * ((K : ℝ) + 1) * Real.sin θ * Real.sin b * hcsq

/-- Closed-form evaluation of `cycleDistEigval n j` for odd `n ≥ 3` and `1 ≤ j ≤ n / 2`. -/
theorem cycleDistEigval_eq_of_pos_le {n j : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (hj1 : 1 ≤ j) (hj2 : j ≤ n / 2) :
    cycleDistEigval n j =
      ((-1 : ℝ) ^ j * Real.cos (Real.pi * (j : ℝ) / (n : ℝ)) - 1) /
        (2 * (Real.sin (Real.pi * (j : ℝ) / (n : ℝ))) ^ 2) := by
  obtain ⟨m, rfl⟩ := hodd
  have hhalf : (2 * m + 1) / 2 = m := by omega
  rw [hhalf] at hj2
  set θ : ℝ := Real.pi * (j : ℝ) / ((2 * m + 1 : ℕ) : ℝ)
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt : θ < Real.pi := by
    dsimp [θ]; rw [div_lt_iff₀ (by positivity)]
    have hjm : (j : ℝ) < (2 * m + 1 : ℕ) := by exact_mod_cast (by omega : j < 2 * m + 1)
    nlinarith [Real.pi_pos]
  have h2sin_ne : 2 * (Real.sin θ) ^ 2 ≠ 0 := by
    have := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt; positivity
  have hmul_id : (2 * m + 1 : ℝ) * θ = (j : ℝ) * Real.pi := by
    dsimp [θ]; have hne : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at hne ⊢; field_simp [hne]
  have hcos_arg : ∀ k : ℕ,
      2 * Real.pi * (j : ℝ) * (k : ℝ) / ((2 * m + 1 : ℕ) : ℝ) = 2 * (k : ℝ) * θ := fun k ↦ by
    dsimp [θ]; ring
  have htrig := trig_linear_cos_sum m θ
  have hsin0 : Real.sin ((2 * (m : ℝ) + 1) * θ) = 0 := by
    rw [hmul_id, Real.sin_nat_mul_pi]
  have hcos_end : Real.cos (2 * (m : ℝ) * θ) = (-1 : ℝ) ^ j * Real.cos θ := by
    rw [show 2 * (m : ℝ) * θ = (j : ℝ) * Real.pi - θ by linarith [hmul_id],
      Real.cos_nat_mul_pi_sub]
  rw [hsin0, hcos_end, mul_zero, zero_sub] at htrig
  rw [cycleDistEigval_def, hhalf]
  simp_rw [hcos_arg]
  exact (eq_div_iff h2sin_ne).mpr (by linear_combination htrig)

private lemma cos_sin_fin_shift_nat {n : ℕ} [NeZero n] (hn : 0 < n) (j k : ℕ) (v : Fin n) :
    let α : ℝ := 2 * Real.pi * (j : ℝ) / (n : ℝ)
    let kf : Fin n := Fin.ofNat n k
    Real.cos (α * ((v + kf).val : ℝ)) = Real.cos (α * (v.val : ℝ) + α * (k : ℝ)) ∧
    Real.cos (α * ((v - kf).val : ℝ)) = Real.cos (α * (v.val : ℝ) - α * (k : ℝ)) ∧
    Real.sin (α * ((v + kf).val : ℝ)) = Real.sin (α * (v.val : ℝ) + α * (k : ℝ)) ∧
    Real.sin (α * ((v - kf).val : ℝ)) = Real.sin (α * (v.val : ℝ) - α * (k : ℝ)) := by
  intro α kf
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hαn : α * (n : ℝ) = (j : ℝ) * (2 * Real.pi) := by dsimp [α]; field_simp [hn_ne]
  let q₁ : ℕ := (v.val + k) / n
  let q₂ : ℕ := ((v - kf).val + k) / n
  have hplus_eq : ((v + kf).val : ℤ) = (v.val : ℤ) + (k : ℤ) - (n : ℤ) * (q₁ : ℤ) := by
    have hval : (v + kf).val = (v.val + k) % n := by
      rw [Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod]
    have hdiv : ((v.val + k : ℕ) : ℤ) = (n : ℤ) * (q₁ : ℤ) + (((v.val + k) % n : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod (v.val + k) n).symm
    have hvz : ((v + kf).val : ℤ) = (((v.val + k) % n : ℕ) : ℤ) := by exact_mod_cast hval
    have hnat : ((v.val + k : ℕ) : ℤ) = (v.val : ℤ) + (k : ℤ) := Nat.cast_add _ _
    linarith
  have hminus_eq : ((v - kf).val : ℤ) = (v.val : ℤ) - (k : ℤ) + (n : ℤ) * (q₂ : ℤ) := by
    have hadd : (v - kf) + kf = v := sub_add_cancel v kf
    have hval : ((v - kf).val + k) % n = v.val := by
      have hv := congrArg Fin.val hadd
      rwa [Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod] at hv
    have hdiv : (((v - kf).val + k : ℕ) : ℤ) =
        (n : ℤ) * (q₂ : ℤ) + ((((v - kf).val + k) % n : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod ((v - kf).val + k) n).symm
    have hvz : ((((v - kf).val + k) % n : ℕ) : ℤ) = (v.val : ℤ) := by exact_mod_cast hval
    have hnat : (((v - kf).val + k : ℕ) : ℤ) = ((v - kf).val : ℤ) + (k : ℤ) := Nat.cast_add _ _
    linarith
  have hplus_arg : α * ((v + kf).val : ℝ) =
      (α * (v.val : ℝ) + α * (k : ℝ)) + (((-(j * q₁ : ℕ) : ℤ)) : ℝ) * (2 * Real.pi) := by
    have h1 : ((v + kf).val : ℝ) = (v.val : ℝ) + (k : ℝ) - (n : ℝ) * (q₁ : ℝ) := by
      exact_mod_cast hplus_eq
    rw [h1, mul_sub, mul_add, ← mul_assoc α (n : ℝ), hαn, Int.cast_neg, Int.cast_natCast,
      Nat.cast_mul]; ring
  have hminus_arg : α * ((v - kf).val : ℝ) =
      (α * (v.val : ℝ) - α * (k : ℝ)) + ((((j * q₂ : ℕ) : ℤ)) : ℝ) * (2 * Real.pi) := by
    have h2 : ((v - kf).val : ℝ) = (v.val : ℝ) - (k : ℝ) + (n : ℝ) * (q₂ : ℝ) := by
      exact_mod_cast hminus_eq
    rw [h2, mul_add, mul_sub, ← mul_assoc α (n : ℝ), hαn, Int.cast_natCast, Nat.cast_mul]; ring
  simp only [hplus_arg, hminus_arg, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
    and_self]

private lemma distanceMatrix_mulVec_odd_cycle {m : ℕ} (hm : 1 ≤ m) (f : Fin (2 * m + 1) → ℝ)
    (v : Fin (2 * m + 1)) :
    ((cycleGraph (2 * m + 1)).distanceMatrix ℝ *ᵥ f) v =
      ∑ k : Fin m, ((k.val + 1 : ℕ) : ℝ) *
        (f (v + ⟨k.val + 1, by omega⟩) + f (v - ⟨k.val + 1, by omega⟩)) := by
  simp only [Matrix.mulVec, dotProduct, distanceMatrix_apply]
  have hsum : (∑ u : Fin (2 * m + 1), ((cycleGraph (2 * m + 1)).dist v u : ℝ) * f u) =
      ∑ r : Fin (2 * m + 1), ((min r.val (-r).val : ℕ) : ℝ) * f (v + r) := by
    refine Fintype.sum_equiv (Equiv.addLeft v).symm _ _ fun r ↦ ?_
    change ((cycleGraph (2 * m + 1)).dist v r : ℝ) * f r =
      ((min (-v + r).val (-(-v + r)).val : ℕ) : ℝ) * f (v + (-v + r))
    have hrv : v + (-v + r) = r := by abel
    conv_lhs => rw [← hrv, dist_cycleGraph_of_odd (by omega) ⟨m, rfl⟩, cycleDist_add_left]
  rw [hsum, sum_fin_odd_split]
  have h0 : ((min (0 : Fin (2 * m + 1)).val (-(0 : Fin (2 * m + 1))).val : ℕ) : ℝ) *
      f (v + 0) = 0 := by simp
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk := k.isLt
  have hval : (⟨k.val + 1, by omega⟩ : Fin (2 * m + 1)).val = k.val + 1 := rfl
  have hmin1 : min (⟨k.val + 1, by omega⟩ : Fin (2 * m + 1)).val
      (-⟨k.val + 1, by omega⟩ : Fin (2 * m + 1)).val = k.val + 1 := by
    rw [fin_neg_succ_val k, hval]; omega
  have hmin2 : min (-⟨k.val + 1, by omega⟩ : Fin (2 * m + 1)).val
      (-(-⟨k.val + 1, by omega⟩) : Fin (2 * m + 1)).val = k.val + 1 := by
    rw [neg_neg, fin_neg_succ_val k, hval]; omega
  rw [hmin1, hmin2, show v + -⟨k.val + 1, by omega⟩ = v - ⟨k.val + 1, by omega⟩ from
    (sub_eq_add_neg v _).symm, mul_add]

private lemma distanceMatrix_mulVec_cycleCosVec_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (j : ℕ) :
    (cycleGraph n).distanceMatrix ℝ *ᵥ cycleCosVec n j =
      cycleDistEigval n j • cycleCosVec n j := by
  obtain ⟨m, rfl⟩ := hodd
  ext v
  rw [distanceMatrix_mulVec_odd_cycle (by omega) _ v, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ k : Fin m, ((k.val + 1 : ℕ) : ℝ) *
      (cycleCosVec (2 * m + 1) j (v + ⟨k.val + 1, by omega⟩) +
        cycleCosVec (2 * m + 1) j (v - ⟨k.val + 1, by omega⟩)) =
      2 * (((k.val + 1 : ℕ) : ℝ) *
        Real.cos (2 * Real.pi * (j : ℝ) * ((k.val + 1 : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ))) *
        cycleCosVec (2 * m + 1) j v := fun k ↦ by
    have hk := k.isLt
    have hkf : Fin.ofNat (2 * m + 1) (k.val + 1) = ⟨k.val + 1, by omega⟩ := by
      ext; rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : k.val + 1 < 2 * m + 1)]
    obtain ⟨hc_plus, hc_minus, -, -⟩ :=
      cos_sin_fin_shift_nat (by omega : 0 < 2 * m + 1) j (k.val + 1) v
    rw [hkf] at hc_plus hc_minus
    simp only [cycleCosVec_apply]
    simp_rw [mul_div_right_comm (2 * Real.pi * (j : ℝ)) _ ((2 * m + 1 : ℕ) : ℝ)]
    rw [hc_plus, hc_minus, Real.cos_add, Real.cos_sub,
      show 2 * Real.pi * (j : ℝ) / ((2 * m + 1 : ℕ) : ℝ) * ((k.val + 1 : ℕ) : ℝ) =
        2 * Real.pi * (j : ℝ) * ((k.val + 1 : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ) from
          div_mul_eq_mul_div _ _ _]; ring
  simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [← sum_Icc_one_eq_sum_fin m (fun r ↦ (r : ℝ) *
      Real.cos (2 * Real.pi * (j : ℝ) * (r : ℝ) / ((2 * m + 1 : ℕ) : ℝ))),
    cycleDistEigval_def, show (2 * m + 1) / 2 = m by omega]

private lemma distanceMatrix_mulVec_cycleSinVec_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (j : ℕ) :
    (cycleGraph n).distanceMatrix ℝ *ᵥ cycleSinVec n j =
      cycleDistEigval n j • cycleSinVec n j := by
  obtain ⟨m, rfl⟩ := hodd
  ext v
  rw [distanceMatrix_mulVec_odd_cycle (by omega) _ v, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ k : Fin m, ((k.val + 1 : ℕ) : ℝ) *
      (cycleSinVec (2 * m + 1) j (v + ⟨k.val + 1, by omega⟩) +
        cycleSinVec (2 * m + 1) j (v - ⟨k.val + 1, by omega⟩)) =
      2 * (((k.val + 1 : ℕ) : ℝ) *
        Real.cos (2 * Real.pi * (j : ℝ) * ((k.val + 1 : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ))) *
        cycleSinVec (2 * m + 1) j v := fun k ↦ by
    have hk := k.isLt
    have hkf : Fin.ofNat (2 * m + 1) (k.val + 1) = ⟨k.val + 1, by omega⟩ := by
      ext; rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : k.val + 1 < 2 * m + 1)]
    obtain ⟨-, -, hs_plus, hs_minus⟩ :=
      cos_sin_fin_shift_nat (by omega : 0 < 2 * m + 1) j (k.val + 1) v
    rw [hkf] at hs_plus hs_minus
    simp only [cycleSinVec_apply]
    simp_rw [mul_div_right_comm (2 * Real.pi * (j : ℝ)) _ ((2 * m + 1 : ℕ) : ℝ)]
    rw [hs_plus, hs_minus, Real.sin_add, Real.sin_sub,
      show 2 * Real.pi * (j : ℝ) / ((2 * m + 1 : ℕ) : ℝ) * ((k.val + 1 : ℕ) : ℝ) =
        2 * Real.pi * (j : ℝ) * ((k.val + 1 : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ) from
          div_mul_eq_mul_div _ _ _]; ring
  simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [← sum_Icc_one_eq_sum_fin m (fun r ↦ (r : ℝ) *
      Real.cos (2 * Real.pi * (j : ℝ) * (r : ℝ) / ((2 * m + 1 : ℕ) : ℝ))),
    cycleDistEigval_def, show (2 * m + 1) / 2 = m by omega]

/-- Distance eigenvector equation for `cycleFourierVec n k` on an odd cycle `cycleGraph n`
(`3 ≤ n`, `Odd n`). -/
theorem distanceMatrix_mulVec_cycleFourierVec_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (k : Fin n) :
    (cycleGraph n).distanceMatrix ℝ *ᵥ ⇑(cycleFourierVec n k) =
      cycleDistEigval n (cycleFourierFreq n k) • ⇑(cycleFourierVec n k) := by
  by_cases hk : 2 * k.val ≤ n
  · rw [show ⇑(cycleFourierVec n k) = cycleCosVec n k.val from funext fun _ ↦ by simp [hk],
      distanceMatrix_mulVec_cycleCosVec_odd hn hodd, cycleFourierFreq_apply]
    simp [hk]
  · rw [show ⇑(cycleFourierVec n k) = cycleSinVec n (n - k.val) from
        funext fun _ ↦ by simp [hk],
      distanceMatrix_mulVec_cycleSinVec_odd hn hodd, cycleFourierFreq_apply]
    simp [hk]

/-- Multiset of real distance eigenvalues of an odd cycle `cycleGraph n` (`3 ≤ n`, `Odd n`). -/
theorem roots_charpoly_distanceMatrix_cycleGraph_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    ((cycleGraph n).distanceMatrix ℝ).charpoly.roots =
      Finset.univ.val.map fun k : Fin n ↦ cycleDistEigval n (cycleFourierFreq n k) := by
  refine roots_charpoly_of_orthonormalEigenbasis ((cycleGraph n).distanceMatrix ℝ)
    (cycleFourierBasis n) (fun k ↦ cycleDistEigval n (cycleFourierFreq n k)) fun k ↦ ?_
  rw [cycleFourierBasis_apply]
  change (cycleGraph n).distanceMatrix ℝ *ᵥ (_ • ⇑(cycleFourierVec n k)) =
    cycleDistEigval n (cycleFourierFreq n k) • (_ • ⇑(cycleFourierVec n k))
  rw [Matrix.mulVec_smul, distanceMatrix_mulVec_cycleFourierVec_odd hn hodd, smul_comm]

end OddCycleDistanceSpectrum

end Papers.arxiv_2508_04137
