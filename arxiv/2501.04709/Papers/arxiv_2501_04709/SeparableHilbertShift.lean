/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Pietrzycki, Marcel Scherer, Jan
   Stochel, "Hyperrigidity III", arXiv:2501.04709, https://arxiv.org/abs/2501.04709. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.PureState
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.HilbertSum

import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Separable Infinite-Dimensional Hilbert Spaces and Countable Unilateral Shifts

Hilbert-space infrastructure for `arXiv:2501.04709` (`\section{Hyperrigidity via representations}`):
- countable orthonormal bases and unitary equivalence of separable infinite-dimensional complex
  Hilbert spaces (`nonempty_hilbertBasis_nat_of_separable_infiniteDim`,
  `exists_linearIsometryEquiv_of_separable_infiniteDim`);
- existence of a faithful unital $\star$-representation of any nontrivial separable unital
  $C^*$-algebra on a separable infinite-dimensional complex Hilbert space
  (`exists_faithful_rep_separable_infiniteDim`);
- the unilateral shift $S$ of multiplicity $\dim \mathcal{L}$ on $\ell^2(\mathbb{N}, \mathcal{L})$,
  its adjoint $S^\dagger$, strong convergence $(S^\dagger)^m \to 0$, and commutation of
  $I - S^m (S^\dagger)^m$ with $\ell^2$-ampliations `lp.ampliation ℕ 2 T`.

## Main declarations

- `Papers.arxiv_2501_04709.countable_of_orthonormal_of_separableSpace`
- `Papers.arxiv_2501_04709.nonempty_hilbertBasis_nat_of_separable_infiniteDim`
- `Papers.arxiv_2501_04709.exists_linearIsometryEquiv_of_separable_infiniteDim`
- `Papers.arxiv_2501_04709.separableSpace_lp_countable`
- `Papers.arxiv_2501_04709.not_finiteDimensional_lp_nat`
- `Papers.arxiv_2501_04709.exists_faithful_rep_separable_infiniteDim`
- `Papers.arxiv_2501_04709.unilateralShift`
- `Papers.arxiv_2501_04709.isometry_unilateralShift`
- `Papers.arxiv_2501_04709.tendsto_unilateralShift_adjoint_pow`
- `Papers.arxiv_2501_04709.commute_one_sub_unilateralShift_proj_ampliation`

## Source correspondence

- `main.tex` (`\section{Hyperrigidity via representations}`):
  - Existence of a faithful representation $\sigma : \mathscr{A} \to \boldsymbol{B}(\mathcal{L})$
    with $\dim \mathcal{L} = \aleph_0$: `exists_faithful_rep_separable_infiniteDim`.
  - Unitary equivalence of separable infinite-dimensional Hilbert spaces:
    `exists_linearIsometryEquiv_of_separable_infiniteDim`.
  - Isometric shift $S$ on $\bigoplus_{j=0}^\infty \mathcal{L}$, strong limit
    $\mathrm{(sot)}\lim_{m \to \infty} (S^\dagger)^m = 0$, and commutation of
    $I - S^m (S^\dagger)^m$ with $\sigma_\infty(a)$: `unilateralShift`,
    `isometry_unilateralShift`, `tendsto_unilateralShift_adjoint_pow`,
    `commute_one_sub_unilateralShift_proj_ampliation`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped ComplexOrder CStarAlgebra ENNReal InnerProductSpace lp

namespace Papers.arxiv_2501_04709

section SeparableHilbert

private lemma orthonormal_norm_sub_eq {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v : ι → E} (hv : Orthonormal ℂ v) {i j : ι} (hij : i ≠ j) :
    ‖v i - v j‖ = √2 := by
  have hsq : ‖v i - v j‖ ^ 2 = 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), hv.1 i, hv.1 j, hv.2 hij]
    simp
    norm_num
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- Any orthonormal family in a separable complex inner product space has a countable index type. -/
theorem countable_of_orthonormal_of_separableSpace {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [TopologicalSpace.SeparableSpace E]
    {v : ι → E} (hv : Orthonormal ℂ v) : Countable ι := by
  classical
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense E
  have hD_sub : Countable D := hD_cnt.to_subtype
  have hpick (i : ι) : ∃ d : D, (d : E) ∈ Metric.ball (v i) (1 / 2 : ℝ) := by
    obtain ⟨x, hx⟩ := hD_dense.inter_open_nonempty (Metric.ball (v i) (1 / 2 : ℝ))
      Metric.isOpen_ball ⟨v i, Metric.mem_ball_self (by norm_num)⟩
    exact ⟨⟨x, hx.2⟩, hx.1⟩
  choose f hf using hpick
  refine Function.Injective.countable (f := f) fun i j hij ↦ ?_
  by_contra hne
  have hdist : dist (v i) (v j) < 1 := by
    have h1 : dist (v i) (f i : E) < 1 / 2 := by simpa [dist_comm] using hf i
    have h2 : dist (f j : E) (v j) < 1 / 2 := hf j
    rw [hij] at h1
    exact (dist_triangle (v i) (f j : E) (v j)).trans_lt (by linarith)
  have hnorm : ‖v i - v j‖ = √2 := orthonormal_norm_sub_eq hv hne
  rw [dist_eq_norm, hnorm] at hdist
  have hgt : (1 : ℝ) < √2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  linarith

/-- Every separable infinite-dimensional complex Hilbert space admits a `ℕ`-indexed
`HilbertBasis`. -/
theorem nonempty_hilbertBasis_nat_of_separable_infiniteDim (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] (hinf : ¬ FiniteDimensional ℂ E) :
    Nonempty (HilbertBasis ℕ ℂ E) := by
  classical
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ E
  have hcnt : Countable w := countable_of_orthonormal_of_separableSpace b.orthonormal
  have _ : Encodable w := Encodable.ofCountable w
  have hinfw : Infinite w := by
    refine not_finite_iff_infinite.mp fun hfin ↦ hinf ?_
    have := Fintype.ofFinite w
    exact b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite
  let emb1 : ℕ ↪ w := Infinite.natEmbedding w
  let emb2 : w ↪ ℕ := ⟨Encodable.encode, Encodable.encode_injective⟩
  obtain ⟨e⟩ := Function.Embedding.antisymm emb1 emb2
  have hortho : Orthonormal ℂ (b ∘ e) :=
    ⟨fun i ↦ b.orthonormal.1 (e i), fun i j hij ↦ b.orthonormal.2 (e.injective.ne hij)⟩
  refine ⟨HilbertBasis.mk hortho ?_⟩
  have hrange : Set.range (b ∘ e) = Set.range b := by
    ext x
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨e i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨e.symm j, by simpa using hj⟩⟩
  rw [hrange]
  exact b.dense_span.ge

/-- Any two separable infinite-dimensional complex Hilbert spaces are linearly isometrically
equivalent. -/
theorem exists_linearIsometryEquiv_of_separable_infiniteDim (E₁ E₂ : Type*)
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [TopologicalSpace.SeparableSpace E₁] (hinf₁ : ¬ FiniteDimensional ℂ E₁)
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    [TopologicalSpace.SeparableSpace E₂] (hinf₂ : ¬ FiniteDimensional ℂ E₂) :
    Nonempty (E₁ ≃ₗᵢ[ℂ] E₂) := by
  obtain ⟨b₁⟩ := nonempty_hilbertBasis_nat_of_separable_infiniteDim E₁ hinf₁
  obtain ⟨b₂⟩ := nonempty_hilbertBasis_nat_of_separable_infiniteDim E₂ hinf₂
  exact ⟨b₁.repr.trans b₂.repr.symm⟩

/-- A countable Hilbert direct sum of separable complex Hilbert spaces is separable. -/
theorem separableSpace_lp_countable {ι : Type*} [Countable ι] (E : ι → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, TopologicalSpace.SeparableSpace (E i)] :
    TopologicalSpace.SeparableSpace (lp E 2) := by
  classical
  have hd : ∀ i : ι, ∃ s : Set (E i), s.Countable ∧ Dense s :=
    fun i ↦ TopologicalSpace.exists_countable_dense (E i)
  choose D hD_cnt hD_dense using hd
  have hcnt_i : ∀ i : ι, Countable (D i) := fun i ↦ (hD_cnt i).to_subtype
  let emb (k : ℕ) (p : Fin k → Σ i : ι, D i) : lp E 2 :=
    ∑ j : Fin k, lp.single 2 (p j).1 ((p j).2 : E (p j).1)
  refine ⟨Set.range (fun q : Σ k : ℕ, (Fin k → Σ i : ι, D i) ↦ emb q.1 q.2),
    Set.countable_range _, ?_⟩
  rw [dense_iff_closure_eq]
  refine Set.eq_univ_of_univ_subset fun y _ ↦ ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hsum : HasSum (fun i : ι ↦ lp.single 2 i (y i)) y :=
    lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) y
  obtain ⟨F, hF⟩ := Metric.tendsto_atTop.mp hsum (ε / 2) (half_pos hε)
  let k := F.card
  let e : Fin k ≃ F := F.equivFin.symm
  have happrox : ∀ j : Fin k,
      ∃ d : D (e j).1, ‖(d : E (e j).1) - y (e j).1‖ < ε / (2 * (k + 1)) := by
    intro j
    have hmem := Metric.mem_closure_iff.mp
      ((hD_dense (e j).1).closure_eq ▸ Set.mem_univ (y (e j).1))
      (ε / (2 * (k + 1))) (by positivity)
    obtain ⟨w, hwD, hwdist⟩ := hmem
    exact ⟨⟨w, hwD⟩, by simpa [dist_eq_norm, norm_sub_rev] using hwdist⟩
  choose d hd_norm using happrox
  let p : Fin k → Σ i : ι, D i := fun j ↦ ⟨(e j).1, d j⟩
  refine ⟨emb k p, ⟨⟨k, p⟩, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  have hsumF : (∑ i ∈ F, lp.single 2 i (y i)) =
      ∑ j : Fin k, lp.single 2 (e j).1 (y (e j).1) :=
    (Finset.sum_coe_sort F _).symm.trans (Equiv.sum_comp e _).symm
  have hdiff : y - emb k p =
      (y - ∑ i ∈ F, lp.single 2 i (y i)) +
        ∑ j : Fin k, lp.single 2 (e j).1 (y (e j).1 - (d j : E (e j).1)) := by
    have hsum_single : ∑ j : Fin k, lp.single 2 (e j).1 (y (e j).1 - (d j : E (e j).1)) =
        (∑ j : Fin k, lp.single 2 (e j).1 (y (e j).1)) - emb k p := by
      simp only [emb, p, lp.single_sub, Finset.sum_sub_distrib]
    rw [hsum_single, ← hsumF]
    abel
  rw [hdiff]
  have hdistF : ‖y - ∑ i ∈ F, lp.single 2 i (y i)‖ < ε / 2 := by
    rw [norm_sub_rev]
    simpa [dist_eq_norm] using hF F le_rfl
  calc ‖(y - ∑ i ∈ F, lp.single 2 i (y i)) +
        ∑ j : Fin k, lp.single 2 (e j).1 (y (e j).1 - (d j : E (e j).1))‖
      ≤ ‖y - ∑ i ∈ F, lp.single 2 i (y i)‖ +
          ‖∑ j : Fin k, lp.single 2 (e j).1 (y (e j).1 - (d j : E (e j).1))‖ := norm_add_le _ _
    _ < ε / 2 + ∑ j : Fin k, ‖lp.single 2 (e j).1 (y (e j).1 - (d j : E (e j).1))‖ :=
        add_lt_add_of_lt_of_le hdistF (norm_sum_le _ _)
    _ = ε / 2 + ∑ j : Fin k, ‖y (e j).1 - (d j : E (e j).1)‖ := by
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2) (e j).1 _
    _ ≤ ε / 2 + ∑ _j : Fin k, (ε / (2 * (k + 1))) := by
        gcongr with j _
        rw [norm_sub_rev]
        exact (hd_norm j).le
    _ < ε := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hk : (k : ℝ) < (k : ℝ) + 1 := lt_add_one _
        have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        calc ε / 2 + (k : ℝ) * (ε / (2 * ((k : ℝ) + 1)))
            < ε / 2 + ((k : ℝ) + 1) * (ε / (2 * ((k : ℝ) + 1))) := by gcongr
          _ = ε := by field_simp; ring

/-- For any nontrivial complex Hilbert space `M`, the countable Hilbert direct sum
`lp (fun _ : ℕ ↦ M) 2` is infinite-dimensional. -/
theorem not_finiteDimensional_lp_nat (M : Type*)
    [NormedAddCommGroup M] [InnerProductSpace ℂ M] [Nontrivial M] :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ M) 2) := by
  classical
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : M)
  have hnorm0 : ‖v₀‖ ≠ 0 := norm_ne_zero_iff.mpr hv₀
  let singleM (n : ℕ) : lp (fun _ : ℕ ↦ M) 2 := lp.single (E := fun _ : ℕ ↦ M) 2 n v₀
  let u : ℕ → lp (fun _ : ℕ ↦ M) 2 := fun n ↦ (‖v₀‖⁻¹ : ℂ) • singleM n
  have hortho : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hij : i = j
    · subst hij
      have hself : ⟪singleM i, singleM i⟫_ℂ = ((‖v₀‖ ^ 2 : ℝ) : ℂ) := by
        rw [lp.inner_eq_tsum, tsum_eq_single i]
        · simp [singleM, lp.single_apply, inner_self_eq_norm_sq_to_K]
        · intro k hk; simp [singleM, lp.single_apply, hk]
      simp only [u, ↓reduceIte, inner_smul_left, inner_smul_right, hself,
        map_inv₀, Complex.conj_ofReal]
      have hne : ((‖v₀‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm0
      calc ((‖v₀‖ : ℝ) : ℂ)⁻¹ * (((‖v₀‖ : ℝ) : ℂ)⁻¹ * ((‖v₀‖ ^ 2 : ℝ) : ℂ))
          = ((‖v₀‖ : ℝ) : ℂ)⁻¹ * (((‖v₀‖ : ℝ) : ℂ)⁻¹ * (((‖v₀‖ : ℝ) : ℂ) * ((‖v₀‖ : ℝ) : ℂ))) := by
            push_cast; ring
        _ = 1 := by field_simp [hne]
    · simp only [u, hij, ↓reduceIte, inner_smul_left, inner_smul_right]
      have h0 : ⟪singleM i, singleM j⟫_ℂ = 0 := by
        rw [lp.inner_eq_tsum]
        have hzero : ∀ k : ℕ, ⟪singleM i k, singleM j k⟫_ℂ = 0 := by
          intro k
          by_cases hki : k = i
          · subst hki; simp [singleM, lp.single_apply, Ne.symm hij]
          · simp [singleM, lp.single_apply, hki]
        simp_rw [hzero]
        simp
      rw [h0, mul_zero, mul_zero]
  intro hfin
  have hli := hortho.linearIndependent
  let n := Module.finrank ℂ (lp (fun _ : ℕ ↦ M) 2) + 1
  have hlin : LinearIndependent ℂ (fun k : Fin n ↦ u k.1) :=
    hli.comp (fun k : Fin n ↦ k.1) Fin.val_injective
  have hle := hlin.fintype_card_le_finrank
  simp only [Fintype.card_fin, n] at hle
  omega

universe u in
private theorem exists_faithful_rep_separable {A : Type u}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [Nontrivial A] [TopologicalSpace.SeparableSpace A] :
    ∃ (M : Type u) (_ : NormedAddCommGroup M) (_ : InnerProductSpace ℂ M)
      (_ : CompleteSpace M) (_ : TopologicalSpace.SeparableSpace M) (_ : Nontrivial M),
      ∃ σ₀ : A →⋆ₐ[ℂ] (M →L[ℂ] M), Function.Injective σ₀ := by
  classical
  obtain ⟨s, hs_cnt, hs_dense⟩ := TopologicalSpace.exists_countable_dense A
  have hs_sub_cnt : Countable s := hs_cnt.to_subtype
  have hstate (x : s) : ∃ φ ∈ extremePoints ℝ (TauCeti.stateSpace A),
      φ (star (x : A) * (x : A)) = ‖(x : A)‖ ^ 2 :=
    TauCeti.exists_mem_extremePoints_stateSpace_star_mul_self (x : A)
  choose φ hφ_ext hφ_norm using hstate
  let ω (x : s) : A →ₚ[ℂ] ℂ := TauCeti.stateToPositiveLinearMap (φ x) (hφ_ext x).1
  have hGNS_sep (x : s) : TopologicalSpace.SeparableSpace (ω x).GNS :=
    (ω x).denseRange_toGNS.separableSpace (ω x).toGNS.continuous
  let M := lp (fun x : s ↦ (ω x).GNS) 2
  have hM_sep : TopologicalSpace.SeparableSpace M :=
    separableSpace_lp_countable (fun x : s ↦ (ω x).GNS)
  have hrep_bound (a : A) (x : s) : ‖(ω x).gnsStarAlgHom a‖ ≤ ‖a‖ :=
    NonUnitalStarAlgHom.norm_apply_le ((ω x).gnsStarAlgHom.toNonUnitalStarAlgHom) a
  let σ₀Fun (a : A) : M →L[ℂ] M :=
    lp.mapCLM 2 (fun x : s ↦ (ω x).gnsStarAlgHom a) (norm_nonneg a) (hrep_bound a)
  let σ₀ : A →⋆ₐ[ℂ] (M →L[ℂ] M) :=
    { toFun := σ₀Fun
      map_one' := by
        apply ContinuousLinearMap.ext; intro v
        apply lp.ext; ext x
        exact DFunLike.congr_fun (map_one ((ω x).gnsStarAlgHom)) (v x)
      map_mul' := fun a b ↦ by
        apply ContinuousLinearMap.ext; intro v
        apply lp.ext; ext x
        exact DFunLike.congr_fun (map_mul ((ω x).gnsStarAlgHom) a b) (v x)
      map_zero' := by
        apply ContinuousLinearMap.ext; intro v
        apply lp.ext; ext x
        exact DFunLike.congr_fun (map_zero ((ω x).gnsStarAlgHom)) (v x)
      map_add' := fun a b ↦ by
        apply ContinuousLinearMap.ext; intro v
        apply lp.ext; ext x
        exact DFunLike.congr_fun (map_add ((ω x).gnsStarAlgHom) a b) (v x)
      commutes' := fun c ↦ by
        apply ContinuousLinearMap.ext; intro v
        apply lp.ext; ext x
        exact DFunLike.congr_fun (((ω x).gnsStarAlgHom).commutes c) (v x)
      map_star' := fun a ↦ by
        have h2 : ∀ x : s, ‖star ((ω x).gnsStarAlgHom a)‖ ≤ ‖a‖ := fun x ↦ by
          rw [norm_star]; exact hrep_bound a x
        calc σ₀Fun (star a)
            = lp.mapCLM 2 (fun x : s ↦ star ((ω x).gnsStarAlgHom a)) (norm_nonneg a) h2 := by
              apply ContinuousLinearMap.ext; intro v
              apply lp.ext; ext x
              exact DFunLike.congr_fun (map_star ((ω x).gnsStarAlgHom) a) (v x)
          _ = star (σ₀Fun a) :=
              (lp.star_mapCLM (fun x : s ↦ (ω x).gnsStarAlgHom a)
                (norm_nonneg a) (hrep_bound a) (norm_nonneg a) h2).symm }
  have hσ₀_inj : Function.Injective σ₀ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra ha0
    have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
    obtain ⟨x₀, hx₀s, hx₀dist⟩ := Metric.mem_closure_iff.mp (hs_dense.closure_eq ▸ Set.mem_univ a)
      (‖a‖ / 2) (half_pos hpos)
    let x : s := ⟨x₀, hx₀s⟩
    have hxa : ‖(x : A) - a‖ < ‖a‖ / 2 := by
      rw [norm_sub_rev]
      simpa [x, dist_eq_norm] using hx₀dist
    have hvec0 : (ω x).gnsStarAlgHom a (ω x).gnsVector = 0 := by
      let singleVec : M := lp.single (E := fun y : s ↦ (ω y).GNS) 2 x (ω x).gnsVector
      have h0 : (σ₀ a singleVec) x = 0 := by rw [ha]; rfl
      have hsingle : singleVec x = (ω x).gnsVector := by
        simp [singleVec, lp.single_apply]
      change (ω x).gnsStarAlgHom a (singleVec x) = 0 at h0
      rwa [hsingle] at h0
    have hωaa : ω x (star a * a) = 0 := by
      have h1 := (ω x).inner_gnsStarAlgHom_gnsVector a a
      rw [hvec0, inner_zero_left] at h1
      exact h1.symm
    have hωxa : ω x (star (x : A) * a) = 0 := by
      rw [← norm_eq_zero]
      have hcs := PositiveLinearMap.norm_map_star_mul_le (ω x) (x : A) a
      rw [hωaa, norm_zero, Real.sqrt_zero, mul_zero] at hcs
      exact le_antisymm hcs (norm_nonneg _)
    have hωax : ω x (star a * (x : A)) = 0 := by
      have hstar : ω x (star (star (x : A) * a)) = star (ω x (star (x : A) * a)) :=
        map_star (ω x) _
      simpa [hωxa] using hstar
    have hdiff_id : ω x (star ((x : A) - a) * ((x : A) - a)) = ω x (star (x : A) * (x : A)) := by
      have hexp : star ((x : A) - a) * ((x : A) - a) =
          star (x : A) * (x : A) - star (x : A) * a - star a * (x : A) + star a * a := by
        rw [star_sub, sub_mul, mul_sub, mul_sub]; abel
      rw [hexp, map_add, map_sub, map_sub, hωxa, hωax, hωaa]
      ring
    have hx_le_diff : ‖(x : A)‖ ^ 2 ≤ ‖(x : A) - a‖ ^ 2 := by
      have h1 : ((‖(x : A)‖ ^ 2 : ℝ) : ℂ) = ω x (star ((x : A) - a) * ((x : A) - a)) := by
        rw [hdiff_id]
        dsimp only [ω]
        rw [TauCeti.stateToPositiveLinearMap_apply, hφ_norm x, Complex.ofReal_pow]
      have h2 := congrArg Complex.re h1
      simp only [Complex.ofReal_re] at h2
      rw [h2]
      have hbound := TauCeti.norm_apply_le_of_mem_stateSpace (hφ_ext x).1
        (star ((x : A) - a) * ((x : A) - a))
      dsimp only [ω]
      rw [TauCeti.stateToPositiveLinearMap_apply]
      calc (φ x (star ((x : A) - a) * ((x : A) - a))).re
          ≤ ‖φ x (star ((x : A) - a) * ((x : A) - a))‖ := Complex.re_le_norm _
        _ ≤ ‖star ((x : A) - a) * ((x : A) - a)‖ := hbound
        _ = ‖(x : A) - a‖ ^ 2 := by rw [CStarRing.norm_star_mul_self, sq]
    have hx_le : ‖(x : A)‖ ≤ ‖(x : A) - a‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hx_le_diff
    have ha_le : ‖a‖ ≤ ‖(x : A) - a‖ + ‖(x : A)‖ := by
      calc ‖a‖ = ‖(x : A) - ((x : A) - a)‖ := by congr 1; abel
        _ ≤ ‖(x : A)‖ + ‖(x : A) - a‖ := norm_sub_le _ _
        _ = ‖(x : A) - a‖ + ‖(x : A)‖ := add_comm _ _
    linarith
  have hM_nt : Nontrivial M := by
    by_contra hnot
    have hsub : Subsingleton M := not_nontrivial_iff_subsingleton.mp hnot
    have h10 : σ₀ 1 = σ₀ 0 := by
      apply ContinuousLinearMap.ext; intro v
      exact hsub.elim _ _
    exact one_ne_zero (hσ₀_inj h10)
  exact ⟨M, inferInstance, inferInstance, inferInstance, hM_sep, hM_nt, σ₀, hσ₀_inj⟩

universe u in
/-- Any nontrivial separable unital $C^*$-algebra `A : Type u` admits a faithful unital
$\star$-representation on a separable infinite-dimensional complex Hilbert space `L : Type u`. -/
theorem exists_faithful_rep_separable_infiniteDim {A : Type u}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [Nontrivial A] [TopologicalSpace.SeparableSpace A] :
    ∃ (L : Type u) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℂ L)
      (_ : CompleteSpace L) (_ : TopologicalSpace.SeparableSpace L),
      ¬ FiniteDimensional ℂ L ∧
        ∃ σ : A →⋆ₐ[ℂ] (L →L[ℂ] L), Function.Injective σ := by
  obtain ⟨M, _, _, _, hM_sep, hM_nt, σ₀, hσ₀_inj⟩ := exists_faithful_rep_separable (A := A)
  let L := lp (fun _ : ℕ ↦ M) 2
  have hL_sep : TopologicalSpace.SeparableSpace L :=
    separableSpace_lp_countable (fun _ : ℕ ↦ M)
  have hL_inf : ¬ FiniteDimensional ℂ L := not_finiteDimensional_lp_nat M
  let σ : A →⋆ₐ[ℂ] (L →L[ℂ] L) :=
    { toFun := fun a ↦ lp.ampliation ℕ 2 (σ₀ a)
      map_one' := by simp
      map_mul' := fun a b ↦ by simp
      map_zero' := by simp
      map_add' := fun a b ↦ by simp
      commutes' := fun c ↦ by simp [Algebra.algebraMap_eq_smul_one]
      map_star' := fun a ↦ by rw [map_star σ₀, lp.star_ampliation] }
  have hσ_inj : Function.Injective σ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    apply hσ₀_inj
    apply ContinuousLinearMap.ext; intro v
    let singleV : L := lp.single (E := fun _ : ℕ ↦ M) 2 0 v
    have h0 : σ₀ a (singleV 0) = 0 := by
      have h1 := congrArg (fun T : L →L[ℂ] L ↦ T singleV 0) ha
      change ((lp.ampliation ℕ 2 (σ₀ a)) singleV) 0 = 0 at h1
      rwa [lp.ampliation_apply_apply] at h1
    have hsingle : singleV 0 = v := by simp [singleV, lp.single_apply]
    rw [hsingle] at h0
    simpa using h0
  exact ⟨L, inferInstance, inferInstance, inferInstance, hL_sep, hL_inf, σ, hσ_inj⟩

end SeparableHilbert

section UnilateralShift

variable {L : Type*} [NormedAddCommGroup L]

/-- Coordinate sequence `(0, y 0, y 1, ...)` for the unilateral shift. -/
def shiftSeq (y : ℕ → L) : ℕ → L
  | 0 => 0
  | n + 1 => y n

/-- Square-summability of `shiftSeq y` for `y ∈ ℓ²(ℕ, L)`. -/
lemma memℓp_shiftSeq (y : lp (fun _ : ℕ ↦ L) 2) : Memℓp (shiftSeq (y : ℕ → L)) 2 := by
  refine memℓp_gen ?_
  have hsum : Summable (fun i : ℕ ↦ ‖(y : ℕ → L) i‖ ^ (2 : ℝ)) := by
    simpa using (lp.memℓp y).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hshift : Summable (fun i : ℕ ↦ ‖shiftSeq (y : ℕ → L) (i + 1)‖ ^ (2 : ℝ)) := hsum
  have h1 := (summable_nat_add_iff
    (f := fun n : ℕ ↦ ‖shiftSeq (y : ℕ → L) n‖ ^ (2 : ℝ)) 1).mp hshift
  simpa using h1

/-- Square-summability of the backward-shifted sequence `n ↦ y (n + 1)`. -/
lemma memℓp_backShiftSeq (y : lp (fun _ : ℕ ↦ L) 2) :
    Memℓp (fun n : ℕ ↦ (y : ℕ → L) (n + 1)) 2 := by
  refine memℓp_gen ?_
  have hsum : Summable (fun i : ℕ ↦ ‖(y : ℕ → L) i‖ ^ (2 : ℝ)) := by
    simpa using (lp.memℓp y).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  simpa using (summable_nat_add_iff (f := fun n : ℕ ↦ ‖(y : ℕ → L) n‖ ^ (2 : ℝ)) 1).mpr hsum

variable [InnerProductSpace ℂ L] [CompleteSpace L]

/-- Underlying linear map of the unilateral backward shift on $\ell^2(\mathbb{N}, L)$. -/
def backShiftLM :
    lp (fun _ : ℕ ↦ L) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ L) 2 where
  toFun y := ⟨fun n ↦ (y : ℕ → L) (n + 1), memℓp_backShiftSeq y⟩
  map_add' _ _ := by ext n; rfl
  map_smul' _ _ := by ext n; rfl

/-- Unilateral backward shift on $\ell^2(\mathbb{N}, L)$, sending $(y_0, y_1, \dots)$ to
$(y_1, y_2, \dots)$. -/
noncomputable def backShift :
    lp (fun _ : ℕ ↦ L) 2 →L[ℂ] lp (fun _ : ℕ ↦ L) 2 :=
  LinearMap.mkContinuous backShiftLM 1 fun y ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have h1 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (backShiftLM y)
    have h2 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) y
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
    rw [h1, h2]
    have hsum : Summable (fun n : ℕ ↦ ‖(y : ℕ → L) n‖ ^ 2) := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
        (lp.memℓp y).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    have h0 : ∑' n : ℕ, ‖(y : ℕ → L) n‖ ^ 2 =
        ‖(y : ℕ → L) 0‖ ^ 2 + ∑' n : ℕ, ‖(y : ℕ → L) (n + 1)‖ ^ 2 :=
      hsum.tsum_eq_zero_add
    have hback_coord (n : ℕ) : (backShiftLM y : ℕ → L) n = (y : ℕ → L) (n + 1) := rfl
    simp_rw [hback_coord]
    linarith [sq_nonneg ‖(y : ℕ → L) 0‖]

/-- Underlying linear map of the unilateral forward shift on $\ell^2(\mathbb{N}, L)$. -/
def unilateralShiftLM :
    lp (fun _ : ℕ ↦ L) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ L) 2 where
  toFun y := ⟨shiftSeq (y : ℕ → L), memℓp_shiftSeq y⟩
  map_add' _ _ := by
    apply lp.ext; ext n
    cases n with
    | zero => exact (add_zero 0).symm
    | succ k => rfl
  map_smul' _ _ := by
    apply lp.ext; ext n; cases n <;> simp [shiftSeq]

/-- Unilateral forward shift $S$ on $\ell^2(\mathbb{N}, L)$, sending $(y_0, y_1, \dots)$ to
$(0, y_0, y_1, \dots)$. -/
noncomputable def unilateralShift :
    lp (fun _ : ℕ ↦ L) 2 →L[ℂ] lp (fun _ : ℕ ↦ L) 2 :=
  LinearMap.mkContinuous unilateralShiftLM 1 fun y ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have h1 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (unilateralShiftLM y)
    have h2 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) y
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
    rw [h1, h2]
    have hsum : Summable (fun n : ℕ ↦ ‖shiftSeq (y : ℕ → L) n‖ ^ 2) := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
        (memℓp_shiftSeq y).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    have hshift_coord (n : ℕ) : (unilateralShiftLM y : ℕ → L) n = shiftSeq (y : ℕ → L) n := rfl
    simp_rw [hshift_coord]
    rw [hsum.tsum_eq_zero_add]
    simp [shiftSeq]

omit [CompleteSpace L] in
/-- Zero-th coordinate of `unilateralShift y`. -/
@[simp]
theorem unilateralShift_apply_zero (y : lp (fun _ : ℕ ↦ L) 2) :
    (unilateralShift y) 0 = 0 := by
  change (unilateralShiftLM y : ℕ → L) 0 = 0
  rfl

omit [CompleteSpace L] in
/-- Successor coordinate of `unilateralShift y`. -/
@[simp]
theorem unilateralShift_apply_succ (y : lp (fun _ : ℕ ↦ L) 2) (n : ℕ) :
    (unilateralShift y) (n + 1) = y n := by
  change (unilateralShiftLM y : ℕ → L) (n + 1) = (y : ℕ → L) n
  rfl

/-- The Hilbert adjoint of `unilateralShift` is `backShift`. -/
theorem adjoint_unilateralShift_eq_backShift :
    (unilateralShift (L := L)).adjoint = backShift := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ ?_).symm
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hsum : Summable (fun n : ℕ ↦ ⟪x n, (unilateralShift y) n⟫_ℂ) :=
    lp.summable_inner x (unilateralShift y)
  rw [hsum.tsum_eq_zero_add]
  have hback (i : ℕ) : (backShift x) i = x (i + 1) := by
    change (backShiftLM x : ℕ → L) i = (x : ℕ → L) (i + 1)
    rfl
  simp_rw [hback, unilateralShift_apply_zero, unilateralShift_apply_succ, inner_zero_right,
    zero_add]

/-- Coordinate action of `unilateralShift.adjoint`. -/
@[simp]
theorem adjoint_unilateralShift_apply (y : lp (fun _ : ℕ ↦ L) 2) (n : ℕ) :
    ((unilateralShift (L := L)).adjoint y) n = y (n + 1) := by
  rw [adjoint_unilateralShift_eq_backShift]
  change (backShiftLM y : ℕ → L) n = (y : ℕ → L) (n + 1)
  rfl

/-- Coordinate action of `unilateralShift.adjoint ^ m`. -/
theorem adjoint_unilateralShift_pow_apply (m : ℕ) (y : lp (fun _ : ℕ ↦ L) 2) (n : ℕ) :
    (((unilateralShift (L := L)).adjoint ^ m) y) n = y (n + m) := by
  induction m generalizing y n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ih ((unilateralShift (L := L)).adjoint y) n, adjoint_unilateralShift_apply, Nat.add_assoc]

omit [CompleteSpace L] in
/-- Coordinate action of `unilateralShift ^ m`. -/
theorem unilateralShift_pow_apply (m : ℕ) (y : lp (fun _ : ℕ ↦ L) 2) (n : ℕ) :
    ((unilateralShift (L := L) ^ m) y) n = if m ≤ n then y (n - m) else 0 := by
  induction m generalizing y n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ih (unilateralShift (L := L) y) n]
    cases n with
    | zero => simp
    | succ k =>
      by_cases hmk : m ≤ k
      · have h1 : m + 1 ≤ k + 1 := Nat.succ_le_succ hmk
        have h2 : m ≤ k + 1 := Nat.le_succ_of_le hmk
        have hsub : k + 1 - m = (k - m) + 1 := Nat.succ_sub hmk
        simp [h1, h2, hsub, Nat.succ_sub_succ]
      · have h1 : ¬ (m + 1 ≤ k + 1) := by omega
        by_cases h2 : m ≤ k + 1
        · have hsub : k + 1 - m = 0 := by omega
          simp [h1, h2, hsub]
        · simp [h1, h2]

omit [CompleteSpace L] in
/-- The unilateral shift on $\ell^2(\mathbb{N}, L)$ is an isometry. -/
theorem isometry_unilateralShift : Isometry (unilateralShift (L := L)) := by
  refine AddMonoidHomClass.isometry_of_norm _ fun y ↦ ?_
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have h1 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (unilateralShift y)
  have h2 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) y
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
  rw [h1, h2]
  have hsum : Summable (fun n : ℕ ↦ ‖(unilateralShift y) n‖ ^ 2) := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (unilateralShift y)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  rw [hsum.tsum_eq_zero_add]
  simp [unilateralShift_apply_zero, unilateralShift_apply_succ]

/-- Finite-prefix coordinate projection `1 - S^m (S†)^m` on $\ell^2(\mathbb{N}, L)$. -/
theorem one_sub_unilateralShift_proj_apply (m : ℕ) (y : lp (fun _ : ℕ ↦ L) 2) (n : ℕ) :
    ((1 - (unilateralShift (L := L) ^ m).comp ((unilateralShift (L := L)).adjoint ^ m)) y) n =
      if n < m then y n else 0 := by
  rw [sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply, lp.coeFn_sub, Pi.sub_apply,
    unilateralShift_pow_apply m (((unilateralShift (L := L)).adjoint ^ m) y) n,
    adjoint_unilateralShift_pow_apply]
  by_cases hnm : n < m
  · have hnot : ¬ (m ≤ n) := not_le.mpr hnm
    simp [hnm, hnot]
  · have hle : m ≤ n := not_lt.mp hnm
    have heq : n - m + m = n := Nat.sub_add_cancel hle
    simp [hnm, hle, heq]

/-- `1 - S^m (S†)^m` commutes with every diagonal ampliation `lp.ampliation ℕ 2 T`. -/
theorem commute_one_sub_unilateralShift_proj_ampliation (m : ℕ) (T : L →L[ℂ] L) :
    Commute (1 - (unilateralShift (L := L) ^ m).comp ((unilateralShift (L := L)).adjoint ^ m))
      (lp.ampliation ℕ 2 T) := by
  rw [Commute, SemiconjBy]
  ext y n
  simp only [mul_apply_eq_comp, one_sub_unilateralShift_proj_apply,
    lp.ampliation_apply_apply]
  split_ifs <;> simp

/-- Strong convergence $\mathrm{(sot)}\lim_{m \to \infty} (S^\dagger)^m = 0$ on
$\ell^2(\mathbb{N}, L)$. -/
theorem tendsto_unilateralShift_adjoint_pow (y : lp (fun _ : ℕ ↦ L) 2) :
    Tendsto (fun m : ℕ ↦ ((unilateralShift (L := L)).adjoint ^ m) y) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  have hsum : Summable (fun n : ℕ ↦ ‖(y : ℕ → L) n‖ ^ 2) := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp y).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have htail : Tendsto (fun m : ℕ ↦ ∑' n : ℕ, ‖(y : ℕ → L) (n + m)‖ ^ 2) atTop (𝓝 0) := by
    have hlim := hsum.hasSum.tendsto_sum_nat
    have heq (m : ℕ) : ∑' n : ℕ, ‖(y : ℕ → L) (n + m)‖ ^ 2 =
        (∑' n : ℕ, ‖(y : ℕ → L) n‖ ^ 2) - ∑ n ∈ Finset.range m, ‖(y : ℕ → L) n‖ ^ 2 := by
      have hsplit := hsum.sum_add_tsum_nat_add m
      linarith
    simp_rw [heq]
    have hsub : Tendsto
        (fun m : ℕ ↦
          (∑' n : ℕ, ‖(y : ℕ → L) n‖ ^ 2) - ∑ n ∈ Finset.range m, ‖(y : ℕ → L) n‖ ^ 2)
        atTop (𝓝 ((∑' n : ℕ, ‖(y : ℕ → L) n‖ ^ 2) - ∑' n : ℕ, ‖(y : ℕ → L) n‖ ^ 2)) :=
      tendsto_const_nhds.sub hlim
    simpa only [sub_self] using hsub
  have hsq : Tendsto (fun m : ℕ ↦ ‖((unilateralShift (L := L)).adjoint ^ m) y‖ ^ 2)
      atTop (𝓝 0) := by
    refine htail.congr fun m ↦ ?_
    have h1 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      (((unilateralShift (L := L)).adjoint ^ m) y)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, adjoint_unilateralShift_pow_apply] at h1
    exact h1.symm
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  simp only [Real.sqrt_zero, Function.comp_def] at hsqrt
  exact hsqrt.congr fun m ↦ Real.sqrt_sq (norm_nonneg _)

end UnilateralShift

end Papers.arxiv_2501_04709
