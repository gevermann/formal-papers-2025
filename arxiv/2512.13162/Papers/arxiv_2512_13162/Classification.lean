module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Castello, Paolo Santonastaso, Martin
   Scotti, "The maximum number of nonzero weights of linear rank-metric codes",
   arXiv:2512.13162 (v1), https://arxiv.org/abs/2512.13162. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2512_13162.SmallLength
public import Papers.arxiv_2512_13162.Systems
public import Papers.arxiv_2512_13162.SubspaceSpectrumClassif

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classification of Optimal Two-Dimensional Even-Length Rank-Metric Codes

This module formalizes under standard Lean axioms the classification of $L_{\mathrm{rk}}$-optimal
nondegenerate $[2\ell, 2]_{q^m/q}$ linear rank-metric codes ($2 \le 2\ell \le m$) admitting three
pairwise $\mathbb{F}_{q^m}$-linearly independent codewords of rank weight $\ell$, from Castello,
Santonastaso, and Scotti, *The maximum number of nonzero weights of linear rank-metric codes*
(`arXiv:2512.13162v1`).

## Main declarations

* `Papers.arxiv_2512_13162.maxCodeWeightSpectrumSize_two_mul_two`,
  `Papers.arxiv_2512_13162.maxNumRankWeights_two_mul_two`:
  exact evaluation $L_{\mathrm{rk}}(2\ell, m, 2, q) = \ell + 1$ for $1 \le \ell$ and
  $2\ell \le m$.
* `Papers.arxiv_2512_13162.forall_ne_smul_iff_linearIndependent_pair`,
  `Papers.arxiv_2512_13162.pairwise_forall_ne_smul_iff_pairwise_linearIndependent`:
  equivalence between pairwise non-proportionality over $E$ and pairwise $E$-linear independence.
* `Papers.arxiv_2512_13162.prodSubspace`,
  `Papers.arxiv_2512_13162.areEquivalentRankSystems_prodSubspace_self`,
  `Papers.arxiv_2512_13162.areEquivalentRankSystems_prodSubspace_smulSubspace`,
  `Papers.arxiv_2512_13162.ncard_rankWeightSpectrum_eq_iff_cyclicInterSpectrum_eq_Icc`:
  product subspaces $S \times T \le E^2$, $\mathrm{GL}_2(E)$-reduction of $2\ell$-dimensional
  systems with three weight-$\ell$ directions to $S \times S$, diagonal scaling equivalence, and
  reduction of optimal code spectrum cardinality to `cyclicInterSpectrum S = Set.Icc 0 ℓ`.
* `Papers.arxiv_2512_13162.typeOneTwoRowMatrix`, `Papers.arxiv_2512_13162.typeTwoRowVec`,
  `Papers.arxiv_2512_13162.typeTwoTwoRowMatrix`,
  `Papers.arxiv_2512_13162.entrySpan_typeTwoRowVec`,
  `Papers.arxiv_2512_13162.colSpanSubmodule_typeOneTwoRowMatrix`,
  `Papers.arxiv_2512_13162.colSpanSubmodule_typeTwoTwoRowMatrix`:
  canonical Type 1 and Type 2 two-row generator matrices and their entry-span and column-span
  identifications.
* `Papers.arxiv_2512_13162.isLRkOptimal_two_dim_even_iff`,
  `Papers.arxiv_2512_13162.typeOne_degree_cond_iff_rat`,
  `Papers.arxiv_2512_13162.isLRkOptimal_typeOneTwoRowMatrix`,
  `Papers.arxiv_2512_13162.exists_three_codewords_typeOneTwoRowMatrix`,
  `Papers.arxiv_2512_13162.isLRkOptimal_typeTwoTwoRowMatrix`,
  `Papers.arxiv_2512_13162.exists_three_codewords_typeTwoTwoRowMatrix`,
  `Papers.arxiv_2512_13162.typeOne_benchmark_two_four`,
  `Papers.arxiv_2512_13162.typeTwo_benchmark_two_six`:
  necessary and sufficient classification of $L_{\mathrm{rk}}$-optimal $[2\ell, 2]_{q^m/q}$ codes
  with three pairwise independent codewords of weight $\ell$, equivalence of the rational degree
  bound, automatic nondegeneracy, optimality, and 3-codeword witnesses for Type 1 and Type 2
  codes, and concrete $[4, 2]_{2^4/2}$ and $[6, 2]_{2^6/2}$ benchmarks.

## Source correspondence

* `main.tex`, Section 5.1 (`lines 1875–1878`):
  `smallLengthParam_two_mul_two`, `maxCodeWeightSpectrumSize_two_mul_two`,
  `maxNumRankWeights_two_mul_two`.
* `main.tex`, Section 5.1, Proposition 5.2
  (`\label{cor:U=SxS}`, `lines 1884–1897`): `prodSubspace`,
  `areEquivalentRankSystems_prodSubspace_self`,
  `areEquivalentRankSystems_prodSubspace_smulSubspace`.
* `main.tex`, Section 5.1, Theorem 5.3
  (`\label{thm:classrankmetricFWS}`, `lines 1901–1963`): `typeOneTwoRowMatrix`, `typeTwoRowVec`,
  `typeTwoTwoRowMatrix`, `entrySpan_typeTwoRowVec`, `colSpanSubmodule_typeTwoTwoRowMatrix`,
  `typeOne_degree_cond_iff_rat`, `isLRkOptimal_two_dim_even_iff`,
  `isLRkOptimal_typeOneTwoRowMatrix`, `isLRkOptimal_typeTwoTwoRowMatrix`,
  `typeOne_benchmark_two_four`, `typeTwo_benchmark_two_six`.

## Formalization notes

None.
-/

public section

noncomputable section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2512_13162

/-! ### 1. Maximum Spectrum Size at $k = 2$ and Even Length $n = 2\ell \le m$ -/

/-- For `1 ≤ ℓ`, `smallLengthParam (2 * ℓ) 2 = ℓ`. -/
@[grind =]
theorem smallLengthParam_two_mul_two {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    smallLengthParam (2 * ℓ) 2 = ℓ := by
  rw [smallLengthParam_of_two_pow_le (by omega)]; simp

/-- Over a finite field extension `E / F` with `1 ≤ ℓ` and `2 * ℓ ≤ Module.finrank F E`, the
maximum rank-weight spectrum size of a nondegenerate `[2 * ℓ, 2]` code equals `ℓ + 1`. -/
theorem maxCodeWeightSpectrumSize_two_mul_two (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Finite E] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (h2ℓ : 2 * ℓ ≤ Module.finrank F E) :
    maxCodeWeightSpectrumSize F E (2 * ℓ) 2 = ℓ + 1 := by
  rw [maxCodeWeightSpectrumSize_eq_of_le_finrank F E (by decide) (by omega) h2ℓ,
    smallLengthParam_two_mul_two hℓ]
  omega

/-- When `IsPrimePow q`, `1 ≤ ℓ`, and `2 * ℓ ≤ m`,
$L_{\mathrm{rk}}(2\ell, m, 2, q) = \ell + 1$. -/
theorem maxNumRankWeights_two_mul_two {ℓ m q : ℕ} (hq : IsPrimePow q) (hℓ : 1 ≤ ℓ)
    (h2ℓ : 2 * ℓ ≤ m) :
    maxNumRankWeights (2 * ℓ) m 2 q = ℓ + 1 := by
  rw [maxNumRankWeights_eq_of_le hq (by decide) (by omega) h2ℓ, smallLengthParam_two_mul_two hℓ]
  omega

/-! ### 2. Non-Proportionality, Product Subspaces, and Reduction to $S \times S$ -/

section NonProportional

variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V]

private lemma ne_zero_of_forall_ne_smul {u v : V} (h : ∀ c : E, u ≠ c • v) : u ≠ 0 := by
  simpa using h 0

/-- For `v ≠ 0`, `∀ c : E, u ≠ c • v` holds if and only if `![u, v]` is `E`-linearly
independent. -/
theorem forall_ne_smul_iff_linearIndependent_pair {u v : V} (hv : v ≠ 0) :
    (∀ c : E, u ≠ c • v) ↔ LinearIndependent E ![u, v] := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h g hg i
    have hsum : g 0 • u + g 1 • v = 0 := by simpa [Fin.sum_univ_two] using hg
    have hg0 : g 0 = 0 := by
      by_contra h0
      apply h (-(g 0)⁻¹ * g 1)
      have hsmul := congrArg ((g 0)⁻¹ • ·) hsum
      rw [smul_add, inv_smul_smul₀ h0, smul_zero, add_eq_zero_iff_eq_neg, smul_smul,
        ← neg_smul, ← neg_mul] at hsmul
      exact hsmul
    have hg1 : g 1 = 0 := by
      rw [hg0, zero_smul, zero_add] at hsum
      exact (smul_eq_zero.mp hsum).resolve_right hv
    fin_cases i <;> assumption
  · intro hli c hc
    have h0 : ∑ i : Fin 2, (![(1 : E), -c] i) • (![u, v] i) = 0 := by
      simp [Fin.sum_univ_two, hc, neg_smul, add_neg_cancel]
    exact one_ne_zero (hli ![(1 : E), -c] h0 0)

/-- Pairwise non-proportionality over `E` of an indexed family `y : ι → V` is equivalent to
pairwise `E`-linear independence. -/
theorem pairwise_forall_ne_smul_iff_pairwise_linearIndependent {ι : Type*} (y : ι → V) :
    (∀ i j, i ≠ j → ∀ c : E, y i ≠ c • y j) ↔
      ∀ i j, i ≠ j → LinearIndependent E ![y i, y j] := by
  constructor
  · intro h i j hij
    have hyj : y j ≠ 0 := ne_zero_of_forall_ne_smul (h j i hij.symm)
    exact (forall_ne_smul_iff_linearIndependent_pair hyj).mp (h i j hij)
  · intro hli i j hij
    have hyj : y j ≠ 0 := (hli i j hij).ne_zero 1
    exact (forall_ne_smul_iff_linearIndependent_pair hyj).mpr (hli i j hij)

end NonProportional

section ProdSubspace

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Product `F`-subspace $S \times T = \{ (y_0, y_1) \in E^2 \mid y_0 \in S \wedge y_1 \in T \}$
of two `F`-subspaces `S, T : Submodule F E`. -/
def prodSubspace (S T : Submodule F E) : Submodule F (Fin 2 → E) where
  carrier := { y : Fin 2 → E | y 0 ∈ S ∧ y 1 ∈ T }
  add_mem' ha hb := ⟨S.add_mem ha.1 hb.1, T.add_mem ha.2 hb.2⟩
  zero_mem' := ⟨S.zero_mem, T.zero_mem⟩
  smul_mem' r _ hy := ⟨S.smul_mem r hy.1, T.smul_mem r hy.2⟩

/-- Unfolding characterization of `prodSubspace`. -/
theorem prodSubspace_def (S T : Submodule F E) :
    (prodSubspace S T : Set (Fin 2 → E)) = { y : Fin 2 → E | y 0 ∈ S ∧ y 1 ∈ T } := by rfl

/-- Membership characterization for `prodSubspace`. -/
@[simp, grind =]
theorem mem_prodSubspace_iff {S T : Submodule F E} {y : Fin 2 → E} :
    y ∈ prodSubspace S T ↔ y 0 ∈ S ∧ y 1 ∈ T := by rfl

/-- Canonical `F`-linear equivalence `prodSubspace S T ≃ₗ[F] S × T`. -/
def prodSubspaceEquivProd (S T : Submodule F E) : prodSubspace S T ≃ₗ[F] S × T where
  toFun y := (⟨y.1 0, y.2.1⟩, ⟨y.1 1, y.2.2⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := ⟨![p.1.1, p.2.1], p.1.2, p.2.2⟩
  left_inv y := Subtype.ext (by ext i; fin_cases i <;> rfl)
  right_inv p := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

/-- Dimension of `prodSubspace S T` over `F`. -/
@[simp]
theorem finrank_prodSubspace [FiniteDimensional F E] (S T : Submodule F E) :
    Module.finrank F (prodSubspace S T) = Module.finrank F S + Module.finrank F T :=
  (prodSubspaceEquivProd S T).finrank_eq.trans Module.finrank_prod

private lemma vecMul_of_single_two (φ : (Fin 2 → E) →ₗ[E] (Fin 2 → E)) (u : Fin 2 → E) :
    u ᵥ* Matrix.of (fun i j ↦ φ (Pi.single i 1) j) = φ u := by
  ext j
  have hu : u 0 • Pi.single 0 (1 : E) + u 1 • Pi.single 1 (1 : E) = u := by
    ext r; fin_cases r <;> simp
  conv_rhs => rw [← hu]; rw [map_add, map_smul, map_smul]
  simp [vecMul, dotProduct, Fin.sum_univ_two]

private def glOfLinearEquivTwo (φ : (Fin 2 → E) ≃ₗ[E] (Fin 2 → E)) :
    Matrix.GeneralLinearGroup (Fin 2) E := by
  let M : Matrix (Fin 2) (Fin 2) E := Matrix.of fun i j ↦ φ (Pi.single i 1) j
  let M' : Matrix (Fin 2) (Fin 2) E := Matrix.of fun i j ↦ φ.symm (Pi.single i 1) j
  have hM : ∀ u, u ᵥ* M = φ u := vecMul_of_single_two φ.toLinearMap
  have hM' : ∀ u, u ᵥ* M' = φ.symm u := vecMul_of_single_two φ.symm.toLinearMap
  have hs : ∀ (A : Matrix (Fin 2) (Fin 2) E) (i j : Fin 2),
      (Pi.single i (1 : E) ᵥ* A) j = A i j := fun A i j ↦ by rw [single_vecMul, one_smul]; rfl
  exact
    { val := M
      inv := M'
      val_inv := Matrix.ext fun i j ↦ by
        rw [← hs (M * M'), ← vecMul_vecMul, hM, hM', φ.symm_apply_apply]
        simp [Pi.single_apply, Matrix.one_apply, eq_comm]
      inv_val := Matrix.ext fun i j ↦ by
        rw [← hs (M' * M), ← vecMul_vecMul, hM', hM, φ.apply_symm_apply]
        simp [Pi.single_apply, Matrix.one_apply, eq_comm] }

private lemma vecMul_glOfLinearEquivTwo (φ : (Fin 2 → E) ≃ₗ[E] (Fin 2 → E)) (u : Fin 2 → E) :
    u ᵥ* (glOfLinearEquivTwo φ).1 = φ u :=
  vecMul_of_single_two φ.toLinearMap u

/-- Any `F`-subspace `W ≤ (Fin 2 → E)` of dimension `2 * ℓ` containing three pairwise
`E`-non-proportional vectors `y 0, y 1, y 2 ∈ W` with `dim_F (W ⊓ ⟨y i⟩_E) = ℓ` is
`GL(2, E)`-equivalent as a rank system to `prodSubspace S S` for some `S : Submodule F E` with
`Module.finrank F S = ℓ`. -/
theorem areEquivalentRankSystems_prodSubspace_self [FiniteDimensional F E]
    {W : Submodule F (Fin 2 → E)} {ℓ : ℕ} (hW : Module.finrank F W = 2 * ℓ)
    {y : Fin 3 → Fin 2 → E} (hyW : ∀ i, y i ∈ W)
    (hy_np : ∀ i j, i ≠ j → ∀ c : E, y i ≠ c • y j)
    (hy_dim : ∀ i,
      Module.finrank F
        ↥(W ⊓ (Submodule.span E ({y i} : Set (Fin 2 → E))).restrictScalars F) = ℓ) :
    ∃ S : Submodule F E,
      Module.finrank F S = ℓ ∧ AreEquivalentRankSystems W (prodSubspace S S) := by
  have hy_li := (pairwise_forall_ne_smul_iff_pairwise_linearIndependent y).mp hy_np
  set L : Fin 3 → Submodule F (Fin 2 → E) := fun i ↦
    (Submodule.span E ({y i} : Set (Fin 2 → E))).restrictScalars F
  have hdisj01 : (W ⊓ L 0) ⊓ (W ⊓ L 1) = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨⟨-, hz0⟩, ⟨-, hz1⟩⟩
    rcases Submodule.mem_span_singleton.mp hz0 with ⟨c₀, rfl⟩
    rcases Submodule.mem_span_singleton.mp hz1 with ⟨c₁, hzc₁⟩
    have hlin : ∑ k : Fin 2, (![c₀, -c₁] k) • (![y 0, y 1] k) = 0 := by
      simp [Fin.sum_univ_two, hzc₁, neg_smul]
    have hc₀ : c₀ = 0 :=
      Fintype.linearIndependent_iff.mp (hy_li 0 1 (by decide)) ![c₀, -c₁] hlin 0
    simp [hc₀]
  have hW_sup : (W ⊓ L 0) ⊔ (W ⊓ L 1) = W := by
    apply Submodule.eq_of_le_of_finrank_eq (sup_le inf_le_left inf_le_left)
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (W ⊓ L 0) (W ⊓ L 1)
    rw [hdisj01, finrank_bot, add_zero, hy_dim 0, hy_dim 1] at hgrass
    rw [hgrass, hW, two_mul]
  rcases Submodule.mem_sup.mp (hW_sup.symm ▸ hyW 2) with ⟨v₀, ⟨hv₀W, hv₀L⟩, v₁, ⟨hv₁W, hv₁L⟩, hv2⟩
  rcases Submodule.mem_span_singleton.mp hv₀L with ⟨α₀, rfl⟩
  rcases Submodule.mem_span_singleton.mp hv₁L with ⟨α₁, rfl⟩
  have hα₀ : α₀ ≠ 0 := by
    rintro rfl; simp only [zero_smul, zero_add] at hv2
    exact hy_np 2 1 (by decide) α₁ hv2.symm
  have hα₁ : α₁ ≠ 0 := by
    rintro rfl; simp only [zero_smul, add_zero] at hv2
    exact hy_np 2 0 (by decide) α₀ hv2.symm
  have hv_li : LinearIndependent E ![α₀ • y 0, α₁ • y 1] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have hlin : ∑ r : Fin 2, (![g 0 * α₀, g 1 * α₁] r) • (![y 0, y 1] r) = 0 := by
      simpa [Fin.sum_univ_two, mul_smul] using hg
    have hk := Fintype.linearIndependent_iff.mp (hy_li 0 1 (by decide)) _ hlin k
    fin_cases k
    · exact (mul_eq_zero.mp hk).resolve_right hα₀
    · exact (mul_eq_zero.mp hk).resolve_right hα₁
  let b : Module.Basis (Fin 2) E (Fin 2 → E) :=
    basisOfLinearIndependentOfCardEqFinrank hv_li (by simp)
  have hb0 : b 0 = α₀ • y 0 := by simp [b]
  have hb1 : b 1 = α₁ • y 1 := by simp [b]
  let B := glOfLinearEquivTwo b.equivFun
  have hB_apply : ∀ u : Fin 2 → E, u ᵥ* B.1 = b.equivFun u := vecMul_glOfLinearEquivTwo b.equivFun
  have hB_v0 : (α₀ • y 0) ᵥ* B.1 = ![1, 0] := by
    rw [hB_apply, ← hb0]; ext k; fin_cases k <;> simp
  have hB_v1 : (α₁ • y 1) ᵥ* B.1 = ![0, 1] := by
    rw [hB_apply, ← hb1]; ext k; fin_cases k <;> simp
  have hB_y0 : y 0 ᵥ* B.1 = ![α₀⁻¹, 0] := by
    have h := congrArg (α₀⁻¹ • ·) hB_v0
    rw [← smul_vecMul, inv_smul_smul₀ hα₀] at h
    simpa using h
  have hB_y1 : y 1 ᵥ* B.1 = ![0, α₁⁻¹] := by
    have h := congrArg (α₁⁻¹ • ·) hB_v1
    rw [← smul_vecMul, inv_smul_smul₀ hα₁] at h
    simpa using h
  have hB_y2 : y 2 ᵥ* B.1 = ![1, 1] := by
    rw [← hv2, add_vecMul, hB_v0, hB_v1]; ext k; fin_cases k <;> simp
  let fB : (Fin 2 → E) →ₗ[F] (Fin 2 → E) := (Matrix.vecMulLinear B.1).restrictScalars F
  set U : Submodule F (Fin 2 → E) := W.map fB
  let inlF : E →ₗ[F] (Fin 2 → E) :=
    { toFun := fun a ↦ ![a, 0]
      map_add' := fun a₁ a₂ ↦ by ext k; fin_cases k <;> simp
      map_smul' := fun r a ↦ by ext k; fin_cases k <;> simp }
  let inrF : E →ₗ[F] (Fin 2 → E) :=
    { toFun := fun a ↦ ![0, a]
      map_add' := fun a₁ a₂ ↦ by ext k; fin_cases k <;> simp
      map_smul' := fun r a ↦ by ext k; fin_cases k <;> simp }
  set S : Submodule F E := U.comap inlF
  set T : Submodule F E := U.comap inrF
  have hU_eq : U = prodSubspace S T := by
    refine le_antisymm ?_ ?_
    · have hU_sup : U = (W ⊓ L 0).map fB ⊔ (W ⊓ L 1).map fB := by
        dsimp only [U]; rw [← Submodule.map_sup, hW_sup]
      rw [hU_sup]
      refine sup_le ?_ ?_
      · rintro _ ⟨w, ⟨hwW, hw0⟩, rfl⟩
        rcases Submodule.mem_span_singleton.mp hw0 with ⟨c, rfl⟩
        have hwB : fB (c • y 0) = ![c * α₀⁻¹, 0] := by
          change (c • y 0) ᵥ* B.1 = _
          rw [smul_vecMul, hB_y0]; ext k; fin_cases k <;> simp
        have hmemU : ![c * α₀⁻¹, 0] ∈ U := hwB ▸ Submodule.mem_map_of_mem hwW
        rw [hwB, mem_prodSubspace_iff]
        exact ⟨hmemU, T.zero_mem⟩
      · rintro _ ⟨w, ⟨hwW, hw1⟩, rfl⟩
        rcases Submodule.mem_span_singleton.mp hw1 with ⟨c, rfl⟩
        have hwB : fB (c • y 1) = ![0, c * α₁⁻¹] := by
          change (c • y 1) ᵥ* B.1 = _
          rw [smul_vecMul, hB_y1]; ext k; fin_cases k <;> simp
        have hmemU : ![0, c * α₁⁻¹] ∈ U := hwB ▸ Submodule.mem_map_of_mem hwW
        rw [hwB, mem_prodSubspace_iff]
        exact ⟨S.zero_mem, hmemU⟩
    · intro x ⟨hxS, hxT⟩
      have hx_sum : x = ![x 0, 0] + ![0, x 1] := by ext k; fin_cases k <;> simp
      rw [hx_sum]
      exact U.add_mem hxS hxT
  have hS_le : Module.finrank F S ≤ ℓ := by
    let ψS : S →ₗ[F] ↥(W ⊓ L 0) :=
      { toFun := fun a ↦
          ⟨a.1 • (α₀ • y 0), by
            have haU : ![a.1, 0] ∈ U := a.2
            rcases Submodule.mem_map.mp haU with ⟨w, hwW, hw_eq⟩
            have hw_val : w = a.1 • (α₀ • y 0) := by
              apply b.equivFun.injective
              rw [← hB_apply, ← hB_apply]
              change fB w = (a.1 • (α₀ • y 0)) ᵥ* B.1
              rw [hw_eq, smul_vecMul, hB_v0]; ext k; fin_cases k <;> simp
            exact ⟨hw_val ▸ hwW, by
              rw [smul_smul]; exact Submodule.smul_mem _ (a.1 * α₀)
                (Submodule.subset_span (Set.mem_singleton _))⟩⟩
        map_add' := fun a₁ a₂ ↦ Subtype.ext (add_smul a₁.1 a₂.1 _)
        map_smul' := fun r a ↦ Subtype.ext (by
          change (r • a.1) • (α₀ • y 0) = r • (a.1 • (α₀ • y 0))
          rw [IsScalarTower.smul_assoc]) }
    have hψS_inj : Function.Injective ψS := fun a₁ a₂ h ↦ by
      have hval := congrArg (fun z : ↥(W ⊓ L 0) ↦ (z.1 ᵥ* B.1) 0) h
      dsimp only [ψS, LinearMap.coe_mk, AddHom.coe_mk] at hval
      rw [smul_vecMul a₁.1, smul_vecMul a₂.1, hB_v0] at hval
      exact Subtype.ext (by simpa using hval)
    exact (LinearMap.finrank_le_finrank_of_injective hψS_inj).trans_eq (hy_dim 0)
  have hT_le : Module.finrank F T ≤ ℓ := by
    let ψT : T →ₗ[F] ↥(W ⊓ L 1) :=
      { toFun := fun a ↦
          ⟨a.1 • (α₁ • y 1), by
            have haU : ![0, a.1] ∈ U := a.2
            rcases Submodule.mem_map.mp haU with ⟨w, hwW, hw_eq⟩
            have hw_val : w = a.1 • (α₁ • y 1) := by
              apply b.equivFun.injective
              rw [← hB_apply, ← hB_apply]
              change fB w = (a.1 • (α₁ • y 1)) ᵥ* B.1
              rw [hw_eq, smul_vecMul, hB_v1]; ext k; fin_cases k <;> simp
            exact ⟨hw_val ▸ hwW, by
              rw [smul_smul]; exact Submodule.smul_mem _ (a.1 * α₁)
                (Submodule.subset_span (Set.mem_singleton _))⟩⟩
        map_add' := fun a₁ a₂ ↦ Subtype.ext (add_smul a₁.1 a₂.1 _)
        map_smul' := fun r a ↦ Subtype.ext (by
          change (r • a.1) • (α₁ • y 1) = r • (a.1 • (α₁ • y 1))
          rw [IsScalarTower.smul_assoc]) }
    have hψT_inj : Function.Injective ψT := fun a₁ a₂ h ↦ by
      have hval := congrArg (fun z : ↥(W ⊓ L 1) ↦ (z.1 ᵥ* B.1) 1) h
      dsimp only [ψT, LinearMap.coe_mk, AddHom.coe_mk] at hval
      rw [smul_vecMul a₁.1, smul_vecMul a₂.1, hB_v1] at hval
      exact Subtype.ext (by simpa using hval)
    exact (LinearMap.finrank_le_finrank_of_injective hψT_inj).trans_eq (hy_dim 1)
  have hU_dim : Module.finrank F U = 2 * ℓ := by
    have heq_sys : AreEquivalentRankSystems W U := (areEquivalentRankSystems_def W U).mpr ⟨B, rfl⟩
    exact heq_sys.finrank_eq.symm.trans hW
  have hST_sum : Module.finrank F S + Module.finrank F T = 2 * ℓ := by
    rw [← finrank_prodSubspace, ← hU_eq, hU_dim]
  have hS_dim : Module.finrank F S = ℓ := by omega
  have hT_dim : Module.finrank F T = ℓ := by omega
  have hST_inf_ge : ℓ ≤ Module.finrank F ↥(S ⊓ T) := by
    let ψ2 : ↥(W ⊓ L 2) →ₗ[F] ↥(S ⊓ T) :=
      { toFun := fun w ↦
          ⟨(fB w.1) 0, by
            rcases Submodule.mem_span_singleton.mp w.2.2 with ⟨c, hw_c⟩
            have hfBw : fB w.1 = ![c, c] := by
              change w.1 ᵥ* B.1 = ![c, c]
              rw [← hw_c, smul_vecMul, hB_y2]; ext k; fin_cases k <;> simp
            have hmem : fB w.1 ∈ prodSubspace S T := hU_eq ▸ Submodule.mem_map_of_mem w.2.1
            rw [hfBw, mem_prodSubspace_iff] at hmem
            simpa [hfBw] using hmem⟩
        map_add' := fun w₁ w₂ ↦ Subtype.ext (by simp [map_add])
        map_smul' := fun r w ↦ Subtype.ext (by simp [map_smul]) }
    have hψ2_inj : Function.Injective ψ2 := fun w₁ w₂ h ↦ by
      have hsub : ψ2 (w₁ - w₂) = 0 := by rw [map_sub, h, sub_self]
      rcases Submodule.mem_span_singleton.mp (w₁ - w₂).2.2 with ⟨c, hc⟩
      have hfB : fB (w₁ - w₂).1 = ![c, c] := by
        change (w₁ - w₂).1 ᵥ* B.1 = ![c, c]
        rw [← hc, smul_vecMul, hB_y2]; ext k; fin_cases k <;> simp
      have hc0 : c = 0 := by
        have h0 : (fB (w₁ - w₂).1) 0 = 0 := congrArg Subtype.val hsub
        rw [hfB] at h0; simpa using h0
      have hw0 : (w₁ - w₂).1 = 0 := by rw [← hc, hc0, zero_smul]
      exact Subtype.ext (sub_eq_zero.mp hw0)
    rw [← hy_dim 2]
    exact LinearMap.finrank_le_finrank_of_injective hψ2_inj
  have hST_inf_dim : Module.finrank F ↥(S ⊓ T) = ℓ :=
    le_antisymm ((Submodule.finrank_mono inf_le_left).trans_eq hS_dim) hST_inf_ge
  have hS_eq_T : S = T := by
    have h1 : S ⊓ T = S :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left (hST_inf_dim.trans hS_dim.symm)
    have h2 : S ⊓ T = T :=
      Submodule.eq_of_le_of_finrank_eq inf_le_right (hST_inf_dim.trans hT_dim.symm)
    exact h1.symm.trans h2
  exact ⟨S, hS_dim,
    (areEquivalentRankSystems_def W _).mpr ⟨B, by rw [← hS_eq_T] at hU_eq; exact hU_eq.symm⟩⟩

/-- Scaling both factors of `prodSubspace S S` by a nonzero scalar `c : E` yields an equivalent
rank system via `c⁻¹ • 1 ∈ GL(2, E)`. -/
theorem areEquivalentRankSystems_prodSubspace_smulSubspace {c : E} (hc : c ≠ 0)
    (S : Submodule F E) :
    AreEquivalentRankSystems (prodSubspace (smulSubspace c S) (smulSubspace c S))
      (prodSubspace S S) := by
  let B : Matrix.GeneralLinearGroup (Fin 2) E :=
    { val := c⁻¹ • (1 : Matrix (Fin 2) (Fin 2) E)
      inv := c • (1 : Matrix (Fin 2) (Fin 2) E)
      val_inv := by rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hc, one_smul]
      inv_val := by
        rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul] }
  refine (areEquivalentRankSystems_def _ _).mpr ⟨B, ?_⟩
  ext y
  simp only [mem_prodSubspace_iff, Submodule.mem_map, LinearMap.restrictScalars_apply,
    Matrix.vecMulLinear_apply, mem_smulSubspace]
  constructor
  · intro ⟨hy0, hy1⟩
    refine ⟨c • y, ⟨⟨y 0, hy0, rfl⟩, ⟨y 1, hy1, rfl⟩⟩, ?_⟩
    change (c • y) ᵥ* (c⁻¹ • (1 : Matrix (Fin 2) (Fin 2) E)) = y
    rw [vecMul_smul, smul_vecMul, vecMul_one, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · rintro ⟨z, ⟨⟨s₀, hs₀, hz0⟩, ⟨s₁, hs₁, hz1⟩⟩, rfl⟩
    have hv : z ᵥ* B.1 = c⁻¹ • z := by
      change z ᵥ* (c⁻¹ • (1 : Matrix (Fin 2) (Fin 2) E)) = c⁻¹ • z
      rw [vecMul_smul, vecMul_one]
    rw [hv]
    exact ⟨by simpa [← hz0, inv_mul_cancel_left₀ hc] using hs₀,
      by simpa [← hz1, inv_mul_cancel_left₀ hc] using hs₁⟩

/-- When `Module.finrank F S = ℓ` and `1 ≤ ℓ`, `prodSubspace S S` is a `[2 * ℓ, 2]` rank
system. -/
theorem isRankSystem_prodSubspace_self [FiniteDimensional F E] {S : Submodule F E} {ℓ : ℕ}
    (hS : Module.finrank F S = ℓ) (hℓ : 1 ≤ ℓ) :
    IsRankSystem F (2 * ℓ) (prodSubspace S S) := by
  rw [isRankSystem_def, finrank_prodSubspace, hS, ← two_mul]
  refine ⟨rfl, eq_top_iff.mpr fun v _ ↦ ?_⟩
  have hS_ne : S ≠ ⊥ := by intro h0; rw [h0, finrank_bot] at hS; omega
  obtain ⟨s, hsS, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS_ne
  have he0 : ![(1 : E), 0] ∈ Submodule.span E (prodSubspace S S : Set (Fin 2 → E)) := by
    have hmem : ![s, 0] ∈ prodSubspace S S := ⟨hsS, S.zero_mem⟩
    have hsmul : s⁻¹ • ![s, (0 : E)] = ![(1 : E), 0] := by
      ext k; fin_cases k <;> simp [inv_mul_cancel₀ hs0]
    exact hsmul ▸ Submodule.smul_mem _ s⁻¹ (Submodule.subset_span hmem)
  have he1 : ![(0 : E), 1] ∈ Submodule.span E (prodSubspace S S : Set (Fin 2 → E)) := by
    have hmem : ![0, s] ∈ prodSubspace S S := ⟨S.zero_mem, hsS⟩
    have hsmul : s⁻¹ • ![(0 : E), s] = ![(0 : E), 1] := by
      ext k; fin_cases k <;> simp [inv_mul_cancel₀ hs0]
    exact hsmul ▸ Submodule.smul_mem _ s⁻¹ (Submodule.subset_span hmem)
  have hv : v = v 0 • ![(1 : E), 0] + v 1 • ![(0 : E), 1] := by ext k; fin_cases k <;> simp
  rw [hv]
  exact add_mem (Submodule.smul_mem _ (v 0) he0) (Submodule.smul_mem _ (v 1) he1)

/-- For `x ≠ 0` in `Fin 2 → E` with `x 0 = 0 ∨ x 1 = 0`,
`Module.finrank F ↥(prodSubspace S S ⊓ (orthVec x).restrictScalars F) = Module.finrank F S`. -/
theorem finrank_prodSubspace_inf_orthVec_of_coord_eq_zero (S : Submodule F E) {x : Fin 2 → E}
    (hx : x ≠ 0) (h0 : x 0 = 0 ∨ x 1 = 0) :
    Module.finrank F ↥(prodSubspace S S ⊓ (orthVec x).restrictScalars F) =
      Module.finrank F S := by
  rcases h0 with hx0 | hx1
  · have hx1_ne : x 1 ≠ 0 := fun h1 ↦ hx (by ext k; fin_cases k <;> simp [hx0, h1])
    let e : ↥(prodSubspace S S ⊓ (orthVec x).restrictScalars F) ≃ₗ[F] S :=
      { toFun := fun y ↦ ⟨y.1 0, y.2.1.1⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun s ↦ ⟨![s.1, 0], ⟨s.2, S.zero_mem⟩, by
          simp [mem_orthVec_iff, dotProduct, Fin.sum_univ_two, hx0]⟩
        left_inv := fun y ↦ Subtype.ext (by
          have hy_orth : x 0 * y.1 0 + x 1 * y.1 1 = 0 := by
            simpa [dotProduct, Fin.sum_univ_two] using y.2.2
          rw [hx0, zero_mul, zero_add] at hy_orth
          have hy1 : y.1 1 = 0 := (mul_eq_zero.mp hy_orth).resolve_left hx1_ne
          ext k; fin_cases k <;> simp [hy1])
        right_inv := fun _ ↦ Subtype.ext rfl }
    exact e.finrank_eq
  · have hx0_ne : x 0 ≠ 0 := fun h0' ↦ hx (by ext k; fin_cases k <;> simp [h0', hx1])
    let e : ↥(prodSubspace S S ⊓ (orthVec x).restrictScalars F) ≃ₗ[F] S :=
      { toFun := fun y ↦ ⟨y.1 1, y.2.1.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun s ↦ ⟨![0, s.1], ⟨S.zero_mem, s.2⟩, by
          simp [mem_orthVec_iff, dotProduct, Fin.sum_univ_two, hx1]⟩
        left_inv := fun y ↦ Subtype.ext (by
          have hy_orth : x 0 * y.1 0 + x 1 * y.1 1 = 0 := by
            simpa [dotProduct, Fin.sum_univ_two] using y.2.2
          rw [hx1, zero_mul, add_zero] at hy_orth
          have hy0 : y.1 0 = 0 := (mul_eq_zero.mp hy_orth).resolve_left hx0_ne
          ext k; fin_cases k <;> simp [hy0])
        right_inv := fun _ ↦ Subtype.ext rfl }
    exact e.finrank_eq

/-- For `x : Fin 2 → E` with `x 0 ≠ 0` and `x 1 ≠ 0`,
`Module.finrank F ↥(prodSubspace S S ⊓ (orthVec x).restrictScalars F)` equals
`Module.finrank F ↥(S ⊓ smulSubspace (-x 0 * (x 1)⁻¹) S)`. -/
theorem finrank_prodSubspace_inf_orthVec_of_coord_ne_zero (S : Submodule F E) {x : Fin 2 → E}
    (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) :
    Module.finrank F ↥(prodSubspace S S ⊓ (orthVec x).restrictScalars F) =
      Module.finrank F ↥(S ⊓ smulSubspace (-x 0 * (x 1)⁻¹) S) := by
  set α : E := -x 0 * (x 1)⁻¹
  have hα : α ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hx0) (inv_ne_zero hx1)
  have hαy : ∀ y : ↥(prodSubspace S S ⊓ (orthVec x).restrictScalars F), α * y.1 0 = y.1 1 :=
    fun y ↦ by
      have hy_orth : x 0 * y.1 0 + x 1 * y.1 1 = 0 := by
        simpa [dotProduct, Fin.sum_univ_two] using y.2.2
      dsimp only [α]
      apply mul_left_cancel₀ hx1
      calc x 1 * ((-x 0 * (x 1)⁻¹) * y.1 0)
          = -(x 1 * (x 1)⁻¹) * (x 0 * y.1 0) := by ring
        _ = -(x 0 * y.1 0) := by rw [mul_inv_cancel₀ hx1]; ring
        _ = x 1 * y.1 1 := by linear_combination -hy_orth
  let e : ↥(prodSubspace S S ⊓ (orthVec x).restrictScalars F) ≃ₗ[F]
      ↥(S ⊓ smulSubspace α S) :=
    { toFun := fun y ↦
        ⟨y.1 1, y.2.1.2, mem_smulSubspace.mpr ⟨y.1 0, y.2.1.1, hαy y⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun z ↦
        ⟨![α⁻¹ * z.1, z.1], ⟨by
          rcases mem_smulSubspace.mp z.2.2 with ⟨s, hsS, hsz⟩
          rwa [← hsz, inv_mul_cancel_left₀ hα], z.2.1⟩, by
          change ![α⁻¹ * z.1, z.1] ∈ orthVec x
          rw [mem_orthVec_iff]
          simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
          have hα_inv : α * (-x 1 * (x 0)⁻¹) = 1 := by
            dsimp only [α]
            calc (-x 0 * (x 1)⁻¹) * (-x 1 * (x 0)⁻¹)
                = (x 0 * (x 0)⁻¹) * (x 1 * (x 1)⁻¹) := by ring
              _ = 1 := by rw [mul_inv_cancel₀ hx0, mul_inv_cancel₀ hx1, one_mul]
          have hinv_eq : α⁻¹ = -x 1 * (x 0)⁻¹ :=
            mul_left_cancel₀ hα (by rw [mul_inv_cancel₀ hα, hα_inv])
          rw [hinv_eq]
          calc x 0 * (-x 1 * (x 0)⁻¹ * z.1) + x 1 * z.1
              = -(x 0 * (x 0)⁻¹) * (x 1 * z.1) + x 1 * z.1 := by ring
            _ = 0 := by rw [mul_inv_cancel₀ hx0]; ring⟩
      left_inv := fun y ↦ Subtype.ext (by
        have hy0_eq : α⁻¹ * y.1 1 = y.1 0 := by rw [← hαy y, inv_mul_cancel_left₀ hα]
        ext k; fin_cases k <;> simp [hy0_eq])
      right_inv := fun _ ↦ Subtype.ext rfl }
  exact e.finrank_eq

/-- For a `[2 * ℓ, 2]` code `C` whose system is equivalent to `prodSubspace S S`
(`Module.finrank F S = ℓ`, `1 ≤ ℓ`), `rankWeightSpectrum F C` is the image of
`cyclicInterSpectrum S` under `d ↦ 2 * ℓ - d`. -/
theorem rankWeightSpectrum_eq_image_cyclicInterSpectrum [FiniteDimensional F E] {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) {S : Submodule F E} (hS : Module.finrank F S = ℓ)
    {C : TauCeti.LinearCode E (Fin (2 * ℓ))} {G : Matrix (Fin 2) (Fin (2 * ℓ)) E}
    (hk : Module.finrank E C = 2) (hG : C.IsGeneratorMatrix G)
    (heq : AreEquivalentRankSystems (colSpanSubmodule F G) (prodSubspace S S)) :
    rankWeightSpectrum F C = (fun d ↦ 2 * ℓ - d) '' cyclicInterSpectrum S := by
  obtain ⟨G₀, hG₀_col, hk₀, hnd₀⟩ :=
    exists_code_of_isRankSystem F (isRankSystem_prodSubspace_self hS hℓ)
  have hG₀ : G₀.generatedBy.IsGeneratorMatrix G₀ := Matrix.isGeneratorMatrix_generatedBy G₀
  have hcode_eq : AreEquivalentRankCodes F C G₀.generatedBy :=
    (areEquivalentRankCodes_iff_areEquivalentRankSystems F hk hG hG₀).mpr (hG₀_col.symm ▸ heq)
  rw [hcode_eq.rankWeightSpectrum_eq]
  have hli₀ := linearIndependent_row_of_finrank_eq_of_isGeneratorMatrix hk₀ hG₀
  have hxG₀_ne : ∀ x : Fin 2 → E, x ᵥ* G₀ ≠ 0 ↔ x ≠ 0 := fun x ↦ by
    refine ⟨fun h h0 ↦ h (by simp [h0]), fun hx h0 ↦ hx ?_⟩
    rw [Fintype.linearIndependent_iff] at hli₀
    exact funext (hli₀ x (by simpa [Matrix.vecMul_eq_sum, Matrix.row_def] using h0))
  ext w
  simp only [mem_rankWeightSpectrum_iff, Matrix.mem_generatedBy_iff, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, hne, rfl⟩
    have hx : x ≠ 0 := (hxG₀_ne x).mp hne
    rw [rankWeight_vecMul_eq_sub_finrank_inf_orth F hk₀ hG₀ hnd₀ x, hG₀_col]
    by_cases h0 : x 0 = 0 ∨ x 1 = 0
    · rw [finrank_prodSubspace_inf_orthVec_of_coord_eq_zero S hx h0]
      exact ⟨Module.finrank F S, finrank_mem_cyclicInterSpectrum S, rfl⟩
    · push Not at h0
      rw [finrank_prodSubspace_inf_orthVec_of_coord_ne_zero S h0.1 h0.2]
      exact ⟨_, mem_cyclicInterSpectrum.mpr
        ⟨-x 0 * (x 1)⁻¹, mul_ne_zero (neg_ne_zero.mpr h0.1) (inv_ne_zero h0.2), rfl⟩, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    rcases mem_cyclicInterSpectrum.mp hd with ⟨α, hα, rfl⟩
    let x : Fin 2 → E := ![-α, 1]
    have hx0 : x 0 ≠ 0 := by simp [x, hα]
    have hx1 : x 1 ≠ 0 := by simp [x]
    have hx : x ≠ 0 := fun h0 ↦ hx1 (congrFun h0 1)
    have hratio : -x 0 * (x 1)⁻¹ = α := by simp [x]
    refine ⟨x ᵥ* G₀, ⟨x, rfl⟩, (hxG₀_ne x).mpr hx, ?_⟩
    rw [rankWeight_vecMul_eq_sub_finrank_inf_orth F hk₀ hG₀ hnd₀ x, hG₀_col,
      finrank_prodSubspace_inf_orthVec_of_coord_ne_zero S hx0 hx1, hratio]

/-- For a `[2 * ℓ, 2]` code `C` whose system is equivalent to `prodSubspace S S`
(`Module.finrank F S = ℓ`, `1 ≤ ℓ`), `(rankWeightSpectrum F C).ncard = ℓ + 1` holds if and only if
`cyclicInterSpectrum S = Set.Icc 0 ℓ`. -/
theorem ncard_rankWeightSpectrum_eq_iff_cyclicInterSpectrum_eq_Icc [FiniteDimensional F E]
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {S : Submodule F E} (hS : Module.finrank F S = ℓ)
    {C : TauCeti.LinearCode E (Fin (2 * ℓ))} {G : Matrix (Fin 2) (Fin (2 * ℓ)) E}
    (hk : Module.finrank E C = 2) (hG : C.IsGeneratorMatrix G)
    (heq : AreEquivalentRankSystems (colSpanSubmodule F G) (prodSubspace S S)) :
    (rankWeightSpectrum F C).ncard = ℓ + 1 ↔ cyclicInterSpectrum S = Set.Icc 0 ℓ := by
  have hsub : cyclicInterSpectrum S ⊆ Set.Icc 0 ℓ := hS ▸ cyclicInterSpectrum_subset_Icc S
  have hinj : Set.InjOn (fun d : ℕ ↦ 2 * ℓ - d) (cyclicInterSpectrum S) :=
    fun d₁ hd₁ d₂ hd₂ h ↦ by
      have h₁ := (hsub hd₁).2; have h₂ := (hsub hd₂).2; dsimp only at h; omega
  have hcard_eq : (rankWeightSpectrum F C).ncard = (cyclicInterSpectrum S).ncard := by
    rw [rankWeightSpectrum_eq_image_cyclicInterSpectrum hℓ hS hk hG heq]
    exact hinj.ncard_image
  have hIcc_card : (Set.Icc 0 ℓ).ncard = ℓ + 1 := by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega
  rw [hcard_eq]
  refine ⟨fun hc ↦ Set.eq_of_subset_of_ncard_le hsub (by rw [hc, hIcc_card]) (Set.finite_Icc 0 ℓ),
    fun heq_spec ↦ by rw [heq_spec, hIcc_card]⟩

end ProdSubspace

/-! ### 3. Canonical Type 1 and Type 2 Generator Matrices -/

section CanonicalMatrices

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private lemma span_inl_union_inr (A : Set E) :
    Submodule.span F
        ((fun a : E ↦ ![a, (0 : E)]) '' A ∪ (fun b : E ↦ ![(0 : E), b]) '' A) =
      prodSubspace (Submodule.span F A) (Submodule.span F A) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro y (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact ⟨Submodule.subset_span ha, Submodule.zero_mem _⟩
    · exact ⟨Submodule.zero_mem _, Submodule.subset_span hb⟩
  · intro y ⟨hy0, hy1⟩
    have hy_eq : y = ![y 0, 0] + ![0, y 1] := by ext k; fin_cases k <;> simp
    have h0 : ![y 0, (0 : E)] ∈ Submodule.span F
        ((fun a : E ↦ ![a, (0 : E)]) '' A ∪ (fun b : E ↦ ![(0 : E), b]) '' A) := by
      refine Submodule.span_induction ?_ (by
          have : ![(0 : E), 0] = (0 : Fin 2 → E) := by ext k; fin_cases k <;> rfl
          rw [this]; exact Submodule.zero_mem _)
        (fun u v _ _ hu hv ↦ by
          have : ![u + v, (0 : E)] = ![u, 0] + ![v, 0] := by ext k; fin_cases k <;> simp
          rw [this]; exact add_mem hu hv)
        (fun r u _ hu ↦ by
          have : ![r • u, (0 : E)] = r • ![u, 0] := by ext k; fin_cases k <;> simp
          rw [this]; exact Submodule.smul_mem _ r hu) hy0
      intro a ha
      exact Submodule.subset_span (Or.inl ⟨a, ha, rfl⟩)
    have h1 : ![(0 : E), y 1] ∈ Submodule.span F
        ((fun a : E ↦ ![a, (0 : E)]) '' A ∪ (fun b : E ↦ ![(0 : E), b]) '' A) := by
      refine Submodule.span_induction ?_ (by
          have : ![(0 : E), 0] = (0 : Fin 2 → E) := by ext k; fin_cases k <;> rfl
          rw [this]; exact Submodule.zero_mem _)
        (fun u v _ _ hu hv ↦ by
          have : ![(0 : E), u + v] = ![0, u] + ![0, v] := by ext k; fin_cases k <;> simp
          rw [this]; exact add_mem hu hv)
        (fun r u _ hu ↦ by
          have : ![(0 : E), r • u] = r • ![0, u] := by ext k; fin_cases k <;> simp
          rw [this]; exact Submodule.smul_mem _ r hu) hy1
      intro b hb
      exact Submodule.subset_span (Or.inr ⟨b, hb, rfl⟩)
    rw [hy_eq]
    exact add_mem h0 h1

/-- Canonical two-row Type 1 generator matrix
$\begin{bmatrix} 1 & \lambda & \dots & \lambda^{\ell - 1} & 0 & \dots & 0 \\
0 & \dots & 0 & 1 & \lambda & \dots & \lambda^{\ell - 1} \end{bmatrix}$
of length `2 * ℓ` over `E`. -/
def typeOneTwoRowMatrix (lam : E) (ℓ : ℕ) : Matrix (Fin 2) (Fin (2 * ℓ)) E :=
  blockPowerMatrix lam ![ℓ, ℓ] (by simp [Fin.sum_univ_two, two_mul])

/-- Unfolding characterization of `typeOneTwoRowMatrix`. -/
theorem typeOneTwoRowMatrix_def (lam : E) (ℓ : ℕ) :
    typeOneTwoRowMatrix lam ℓ =
      blockPowerMatrix lam ![ℓ, ℓ] (by simp [Fin.sum_univ_two, two_mul]) := by rfl

variable (F) in
/-- The `F`-column span of `typeOneTwoRowMatrix lam ℓ` equals `prodSubspace S₀ S₀`, where
`S₀ = Submodule.span F (Set.range (fun i : Fin ℓ ↦ lam ^ (i : ℕ)))`. -/
theorem colSpanSubmodule_typeOneTwoRowMatrix (lam : E) (ℓ : ℕ) :
    colSpanSubmodule F (typeOneTwoRowMatrix lam ℓ) =
      prodSubspace (Submodule.span F (Set.range (fun i : Fin ℓ ↦ lam ^ (i : ℕ))))
        (Submodule.span F (Set.range (fun i : Fin ℓ ↦ lam ^ (i : ℕ)))) := by
  have hn : ∑ i : Fin 2, ![ℓ, ℓ] i = 2 * ℓ := by simp [Fin.sum_univ_two, two_mul]
  let e : (Σ i : Fin 2, Fin (![ℓ, ℓ] i)) ≃ Fin (2 * ℓ) :=
    finSigmaFinEquiv.trans (finCongr hn)
  rw [colSpanSubmodule_def, ← span_inl_union_inr]
  congr 1
  rw [← e.surjective.range_comp]
  ext y
  simp only [Set.mem_range, Function.comp_apply, e, Equiv.trans_apply, finCongr_apply,
    Sigma.exists, Fin.exists_fin_two, Set.mem_union, Set.mem_image]
  constructor
  · rintro (⟨r, rfl⟩ | ⟨r, rfl⟩)
    · refine Or.inl ⟨lam ^ (r : ℕ), ⟨r, rfl⟩, ?_⟩
      ext k; fin_cases k <;> simp [typeOneTwoRowMatrix_def, col_apply]
    · refine Or.inr ⟨lam ^ (r : ℕ), ⟨r, rfl⟩, ?_⟩
      ext k; fin_cases k <;> simp [typeOneTwoRowMatrix_def, col_apply]
  · rintro (⟨_, ⟨r, rfl⟩, rfl⟩ | ⟨_, ⟨r, rfl⟩, rfl⟩)
    · refine Or.inl ⟨r, ?_⟩
      ext k; rw [col_apply, typeOneTwoRowMatrix_def]
      exact (blockPowerMatrix_apply_cast_sigma lam ![ℓ, ℓ] hn k 0 r).trans
        (by fin_cases k <;> simp)
    · refine Or.inr ⟨r, ?_⟩
      ext k; rw [col_apply, typeOneTwoRowMatrix_def]
      exact (blockPowerMatrix_apply_cast_sigma lam ![ℓ, ℓ] hn k 1 r).trans
        (by fin_cases k <;> simp)

/-- Row vector `(1, ξ, lam, ξ * lam, ..., lam ^ (l - 1), ξ * lam ^ (l - 1), lam ^ l)` of length
`2 * l + 1` used in the canonical Type 2 two-row generator matrix. -/
def typeTwoRowVec (ξ lam : E) (l : ℕ) : Fin (2 * l + 1) → E :=
  fun j ↦
    if (j : ℕ) = 2 * l then lam ^ l
    else if (j : ℕ) % 2 = 0 then lam ^ ((j : ℕ) / 2)
    else ξ * lam ^ ((j : ℕ) / 2)

/-- Pointwise unfolding of `typeTwoRowVec`. -/
@[simp, grind =]
theorem typeTwoRowVec_apply (ξ lam : E) (l : ℕ) (j : Fin (2 * l + 1)) :
    typeTwoRowVec ξ lam l j =
      if (j : ℕ) = 2 * l then lam ^ l
      else if (j : ℕ) % 2 = 0 then lam ^ ((j : ℕ) / 2)
      else ξ * lam ^ ((j : ℕ) / 2) := by rfl

/-- Canonical two-row Type 2 generator matrix of length `2 * (2 * l + 1)` placing
`typeTwoRowVec ξ lam l` in row `0` on the first `2 * l + 1` columns and in row `1` on the last
`2 * l + 1` columns (`0` elsewhere). -/
def typeTwoTwoRowMatrix (ξ lam : E) (l : ℕ) : Matrix (Fin 2) (Fin (2 * (2 * l + 1))) E :=
  Matrix.of fun i j ↦
    if hj : (j : ℕ) < 2 * l + 1 then
      if i = 0 then typeTwoRowVec ξ lam l ⟨j, hj⟩ else 0
    else
      if i = 1 then typeTwoRowVec ξ lam l ⟨(j : ℕ) - (2 * l + 1), by omega⟩ else 0

/-- Entry formula for `typeTwoTwoRowMatrix`. -/
theorem typeTwoTwoRowMatrix_apply (ξ lam : E) (l : ℕ) (i : Fin 2)
    (j : Fin (2 * (2 * l + 1))) :
    typeTwoTwoRowMatrix ξ lam l i j =
      if hj : (j : ℕ) < 2 * l + 1 then
        if i = 0 then typeTwoRowVec ξ lam l ⟨j, hj⟩ else 0
      else
        if i = 1 then typeTwoRowVec ξ lam l ⟨(j : ℕ) - (2 * l + 1), by omega⟩ else 0 := by rfl

private lemma range_typeTwoRowVec (ξ lam : E) (l : ℕ) :
    Set.range (typeTwoRowVec ξ lam l) =
      ({lam ^ l} : Set E) ∪ ⋃ i : Fin l, ({lam ^ (i : ℕ), ξ * lam ^ (i : ℕ)} : Set E) := by
  ext x
  simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion,
    Set.mem_insert_iff]
  constructor
  · rintro ⟨j, rfl⟩
    rw [typeTwoRowVec_apply]
    split_ifs with hj1 hj2
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨(j : ℕ) / 2, by omega⟩, Or.inl rfl⟩
    · exact Or.inr ⟨⟨(j : ℕ) / 2, by omega⟩, Or.inr rfl⟩
  · rintro (rfl | ⟨i, rfl | rfl⟩)
    · exact ⟨⟨2 * l, by omega⟩, by simp⟩
    · refine ⟨⟨2 * (i : ℕ), by omega⟩, ?_⟩
      have hne : 2 * (i : ℕ) ≠ 2 * l := by omega
      simp [typeTwoRowVec_apply, hne]
    · refine ⟨⟨2 * (i : ℕ) + 1, by omega⟩, ?_⟩
      have hne : 2 * (i : ℕ) + 1 ≠ 2 * l := by omega
      have hdiv : (2 * (i : ℕ) + 1) / 2 = (i : ℕ) := by omega
      simp [typeTwoRowVec_apply, hne, hdiv]

/-- Whenever `Module.finrank F K = 2`, `{1, ξ}` spans `K` over `F` if and only if `ξ ∈ K` and
`ξ ∉ (⊥ : IntermediateField F E)`. -/
theorem span_pair_one_eq_iff_mem_and_notMem_bot {K : IntermediateField F E}
    (hK : Module.finrank F K = 2) {ξ : E} :
    Submodule.span F ({1, ξ} : Set E) = K.toSubalgebra.toSubmodule ↔
      ξ ∈ K ∧ ξ ∉ (⊥ : IntermediateField F E) := by
  refine ⟨fun hspan ↦ ⟨?_, ?_⟩,
    fun ⟨hξK, hξF⟩ ↦ span_pair_one_eq_of_finrank_eq_two hK hξK hξF⟩
  · have hmem : ξ ∈ Submodule.span F ({1, ξ} : Set E) := Submodule.subset_span (Or.inr rfl)
    rw [hspan] at hmem
    exact hmem
  · intro hξF
    rcases IntermediateField.mem_bot.mp hξF with ⟨c, rfl⟩
    have hle : K.toSubalgebra.toSubmodule ≤ Submodule.span F ({(1 : E)} : Set E) := by
      rw [← hspan, Submodule.span_le]
      rintro x (rfl | rfl)
      · exact Submodule.subset_span (Set.mem_singleton _)
      · rw [show algebraMap F E c = c • (1 : E) by rw [Algebra.smul_def, mul_one]]
        exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _))
    have hdim :=
      (Submodule.finrank_mono hle).trans_eq (finrank_span_singleton (one_ne_zero (α := E)))
    change Module.finrank F K ≤ 1 at hdim
    omega

/-- Whenever `Module.finrank F K = 2`, `ξ ∈ K`, and `ξ ∉ (⊥ : IntermediateField F E)`,
`entrySpan F (typeTwoRowVec ξ lam l)` equals the hybrid Type 2 subspace
`(Submodule.span K (Set.range (fun i : Fin l ↦ lam ^ (i : ℕ)))).restrictScalars F ⊔
Submodule.span F {lam ^ l}`. -/
theorem entrySpan_typeTwoRowVec {K : IntermediateField F E} (hK : Module.finrank F K = 2)
    {ξ : E} (hξK : ξ ∈ K) (hξF : ξ ∉ (⊥ : IntermediateField F E)) (lam : E) (l : ℕ) :
    entrySpan F (typeTwoRowVec ξ lam l) =
      (Submodule.span K (Set.range (fun i : Fin l ↦ lam ^ (i : ℕ)))).restrictScalars F ⊔
        Submodule.span F {lam ^ l} := by
  rw [entrySpan_def, range_typeTwoRowVec, span_typeTwo_eq_span_quadratic_basis hK hξK hξF l lam]

variable (F) in
/-- The `F`-column span of `typeTwoTwoRowMatrix ξ lam l` equals `prodSubspace S₀ S₀` for
`S₀ = entrySpan F (typeTwoRowVec ξ lam l)`. -/
theorem colSpanSubmodule_typeTwoTwoRowMatrix_eq_entrySpan (ξ lam : E) (l : ℕ) :
    colSpanSubmodule F (typeTwoTwoRowMatrix ξ lam l) =
      prodSubspace (entrySpan F (typeTwoRowVec ξ lam l))
        (entrySpan F (typeTwoRowVec ξ lam l)) := by
  rw [colSpanSubmodule_def, entrySpan_def, ← span_inl_union_inr]
  congr 1
  ext y
  simp only [Set.mem_range, Set.mem_union, Set.mem_image]
  constructor
  · rintro ⟨j, rfl⟩
    by_cases hj : (j : ℕ) < 2 * l + 1
    · refine Or.inl ⟨typeTwoRowVec ξ lam l ⟨j, hj⟩, ⟨⟨j, hj⟩, rfl⟩, ?_⟩
      ext k; fin_cases k <;> simp [typeTwoTwoRowMatrix_apply, col_apply, hj]
    · refine Or.inr ⟨typeTwoRowVec ξ lam l ⟨(j : ℕ) - (2 * l + 1), by omega⟩,
        ⟨⟨(j : ℕ) - (2 * l + 1), by omega⟩, rfl⟩, ?_⟩
      ext k; fin_cases k <;> simp [typeTwoTwoRowMatrix_apply, col_apply, hj]
  · rintro (⟨_, ⟨r, rfl⟩, rfl⟩ | ⟨_, ⟨r, rfl⟩, rfl⟩)
    · refine ⟨⟨(r : ℕ), by omega⟩, ?_⟩
      have hj : (r : ℕ) < 2 * l + 1 := r.2
      ext k; fin_cases k <;> simp [typeTwoTwoRowMatrix_apply, col_apply, hj]
    · refine ⟨⟨(2 * l + 1) + (r : ℕ), by omega⟩, ?_⟩
      have hj : ¬ ((2 * l + 1) + (r : ℕ) < 2 * l + 1) := by omega
      ext k; fin_cases k <;> simp [typeTwoTwoRowMatrix_apply, col_apply, hj]

/-- Whenever `Module.finrank F K = 2`, `ξ ∈ K`, and `ξ ∉ (⊥ : IntermediateField F E)`,
`colSpanSubmodule F (typeTwoTwoRowMatrix ξ lam l)` equals `prodSubspace S₀ S₀` for the hybrid
Type 2 subspace `S₀`. -/
theorem colSpanSubmodule_typeTwoTwoRowMatrix {K : IntermediateField F E}
    (hK : Module.finrank F K = 2) {ξ : E} (hξK : ξ ∈ K) (hξF : ξ ∉ (⊥ : IntermediateField F E))
    (lam : E) (l : ℕ) :
    colSpanSubmodule F (typeTwoTwoRowMatrix ξ lam l) =
      prodSubspace
        ((Submodule.span K (Set.range (fun i : Fin l ↦ lam ^ (i : ℕ)))).restrictScalars F ⊔
          Submodule.span F {lam ^ l})
        ((Submodule.span K (Set.range (fun i : Fin l ↦ lam ^ (i : ℕ)))).restrictScalars F ⊔
          Submodule.span F {lam ^ l}) := by
  rw [colSpanSubmodule_typeTwoTwoRowMatrix_eq_entrySpan, entrySpan_typeTwoRowVec hK hξK hξF]

end CanonicalMatrices

/-! ### 4. Classification of Optimal $[2\ell, 2]_{q^m/q}$ Codes and Automatic Witnesses -/

section Classification

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Equivalence between the integer Type 1 degree condition and the piecewise rational bound
`if [F(lam) : F] < m then (ℓ : ℚ) ≤ ([F(lam) : F] + 1) / 2 else (ℓ : ℚ) ≤ m / 2` when
`2 * ℓ ≤ Module.finrank F E`. -/
theorem typeOne_degree_cond_iff_rat {ℓ : ℕ}
    (h2ℓ : 2 * ℓ ≤ Module.finrank F E) (lam : E) :
    (Module.finrank F ↥(IntermediateField.adjoin F ({lam} : Set E)) < Module.finrank F E →
        2 * ℓ ≤ Module.finrank F ↥(IntermediateField.adjoin F ({lam} : Set E)) + 1) ↔
      (if Module.finrank F ↥(IntermediateField.adjoin F ({lam} : Set E)) < Module.finrank F E then
          (ℓ : ℚ) ≤
            ((Module.finrank F ↥(IntermediateField.adjoin F ({lam} : Set E)) : ℚ) + 1) / 2
        else (ℓ : ℚ) ≤ (Module.finrank F E : ℚ) / 2) := by
  set d := Module.finrank F ↥(IntermediateField.adjoin F ({lam} : Set E))
  set m := Module.finrank F E
  split_ifs with hlt
  · constructor
    · intro h
      have h' : (2 * ℓ : ℚ) ≤ (d : ℚ) + 1 := by exact_mod_cast h hlt
      linarith
    · intro h _
      have h' : (2 * ℓ : ℚ) ≤ (d : ℚ) + 1 := by linarith
      exact_mod_cast h'
  · refine ⟨fun _ ↦ ?_, fun _ hlt' ↦ (hlt hlt').elim⟩
    have h' : (2 * ℓ : ℚ) ≤ (m : ℚ) := by exact_mod_cast h2ℓ
    linarith

/-- Equivalence between the integer Type 2 degree condition `2 * l < [K(lam) : K]` and the
rational inequality `(l : ℚ) < [K(lam) : K] / 2`. -/
theorem typeTwo_degree_cond_iff_rat (K : IntermediateField F E) (lam : E) (l : ℕ) :
    2 * l < Module.finrank K ↥(IntermediateField.adjoin K ({lam} : Set E)) ↔
      (l : ℚ) < (Module.finrank K ↥(IntermediateField.adjoin K ({lam} : Set E)) : ℚ) / 2 := by
  set d := Module.finrank K ↥(IntermediateField.adjoin K ({lam} : Set E))
  constructor
  · intro h
    have h' : (2 * l : ℚ) < (d : ℚ) := by exact_mod_cast h
    linarith
  · intro h
    have h' : (2 * l : ℚ) < (d : ℚ) := by linarith
    exact_mod_cast h'

private lemma entrySpan_vecMul_of_colSpan_prodSubspace {n : ℕ} (G : Matrix (Fin 2) (Fin n) E)
    {S₀ : Submodule F E} (hcol : colSpanSubmodule F G = prodSubspace S₀ S₀) (α : Fin 2 → E) :
    entrySpan F (α ᵥ* G) = smulSubspace (α 0) S₀ ⊔ smulSubspace (α 1) S₀ := by
  let L : (Fin 2 → E) →ₗ[F] E :=
    { toFun := fun u ↦ α ⬝ᵥ u
      map_add' := fun u v ↦ dotProduct_add α u v
      map_smul' := fun r u ↦ by
        simp only [RingHom.id_apply, dotProduct, Pi.smul_apply, Algebra.smul_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  have hmap : Submodule.map L (colSpanSubmodule F G) = entrySpan F (α ᵥ* G) := by
    rw [colSpanSubmodule_def, entrySpan_def, LinearMap.map_span]; congr 1; ext e
    simp only [Set.mem_image, Set.mem_range, L, LinearMap.coe_mk, AddHom.coe_mk]
    exact ⟨fun ⟨_, ⟨j, rfl⟩, h⟩ ↦ ⟨j, h⟩, fun ⟨j, h⟩ ↦ ⟨G.col j, ⟨j, rfl⟩, h⟩⟩
  rw [← hmap, hcol]
  ext e
  simp only [Submodule.mem_map, mem_prodSubspace_iff, L, LinearMap.coe_mk, AddHom.coe_mk,
    dotProduct, Fin.sum_univ_two, Submodule.mem_sup, mem_smulSubspace]
  exact ⟨fun ⟨y, ⟨hy0, hy1⟩, he⟩ ↦ ⟨α 0 * y 0, ⟨y 0, hy0, rfl⟩, α 1 * y 1, ⟨y 1, hy1, rfl⟩, he⟩,
    fun ⟨_, ⟨s₀, hs₀, rfl⟩, _, ⟨s₁, hs₁, rfl⟩, he⟩ ↦ ⟨![s₀, s₁], ⟨hs₀, hs₁⟩, he⟩⟩

private lemma prodSubspace_code_properties [FiniteDimensional F E] {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {S₀ : Submodule F E} (hS₀ : Module.finrank F S₀ = ℓ)
    {G : Matrix (Fin 2) (Fin (2 * ℓ)) E}
    (hcol : colSpanSubmodule F G = prodSubspace S₀ S₀) :
    Module.finrank E G.generatedBy = 2 ∧
      IsNondegenerateRankCode F G.generatedBy ∧
      rankWeight F ((![(1 : E), 0] : Fin 2 → E) ᵥ* G) = ℓ ∧
      rankWeight F ((![(0 : E), 1] : Fin 2 → E) ᵥ* G) = ℓ ∧
      rankWeight F ((![(1 : E), -1] : Fin 2 → E) ᵥ* G) = ℓ ∧
      (∀ i j : Fin 3, i ≠ j → ∀ a : E,
        (![![(1 : E), 0], ![(0 : E), 1], ![(1 : E), -1]] i) ᵥ* G ≠
          a • ((![![(1 : E), 0], ![(0 : E), 1], ![(1 : E), -1]] j) ᵥ* G)) := by
  obtain ⟨hsys_dim, hsys_span⟩ :=
    (isRankSystem_def F (2 * ℓ) (colSpanSubmodule F G)).mp
      (hcol.symm ▸ isRankSystem_prodSubspace_self hS₀ hℓ)
  have hli_col : LinearIndependent F G.col :=
    (finrank_colSpanSubmodule_eq_iff_linearIndependent_col F G).mp hsys_dim
  have hli_row : LinearIndependent E G.row := by
    rw [Fintype.linearIndependent_iff]
    intro x hx i
    have hxG : x ᵥ* G = 0 := by simpa [Matrix.vecMul_eq_sum, Matrix.row_def] using hx
    have hcol_orth : ∀ u ∈ colSpanSubmodule F G, x ⬝ᵥ u = 0 := by
      rw [colSpanSubmodule_def]; intro u hu
      refine Submodule.span_induction (fun _ ⟨j, hj⟩ ↦ hj ▸ congrFun hxG j) (dotProduct_zero x)
        (fun v w _ _ hv hw ↦ by rw [dotProduct_add, hv, hw, add_zero])
        (fun r v _ hv ↦ ?_) hu
      have hsmul : x ⬝ᵥ (r • v) = r • (x ⬝ᵥ v) := by
        simp only [dotProduct, Pi.smul_apply, Algebra.smul_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsmul, hv, smul_zero]
    have htop_orth : ∀ v : Fin 2 → E, x ⬝ᵥ v = 0 := fun v ↦
      Submodule.span_induction (fun u hu ↦ hcol_orth u hu) (dotProduct_zero x)
        (fun v w _ _ hv hw ↦ by rw [dotProduct_add, hv, hw, add_zero])
        (fun c v _ hv ↦ by rw [dotProduct_smul, hv, smul_eq_mul, mul_zero])
        (hsys_span ▸ trivial : v ∈ Submodule.span E (colSpanSubmodule F G : Set (Fin 2 → E)))
    simpa using htop_orth (Pi.single i 1)
  have hfin : Module.finrank E G.generatedBy = 2 := by
    have h := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy G) hli_row
    rw [← h, Fintype.card_fin]
  have hnd : IsNondegenerateRankCode F G.generatedBy :=
    (isNondegenerateRankCode_iff_linearIndependent_col_of_isGeneratorMatrix F hfin
      (Matrix.isGeneratorMatrix_generatedBy G)).mpr hli_col
  have hsmul_zero : smulSubspace (0 : E) S₀ = ⊥ := by
    ext x; simp [smulSubspace_def]
  have hsmul_neg_one : smulSubspace (-1 : E) S₀ = S₀ := by
    ext x; simp only [mem_smulSubspace]
    exact ⟨fun ⟨y, hy, hx⟩ ↦ hx ▸ (neg_one_mul y).symm ▸ S₀.neg_mem hy,
      fun hx ↦ ⟨-x, S₀.neg_mem hx, by ring⟩⟩
  have hwt0 : rankWeight F ((![(1 : E), 0] : Fin 2 → E) ᵥ* G) = ℓ := by
    have hsp : entrySpan F ((![(1 : E), 0] : Fin 2 → E) ᵥ* G) = S₀ := by
      rw [entrySpan_vecMul_of_colSpan_prodSubspace G hcol]
      simp [smulSubspace_one, hsmul_zero]
    rw [rankWeight_def, hsp, hS₀]
  have hwt1 : rankWeight F ((![(0 : E), 1] : Fin 2 → E) ᵥ* G) = ℓ := by
    have hsp : entrySpan F ((![(0 : E), 1] : Fin 2 → E) ᵥ* G) = S₀ := by
      rw [entrySpan_vecMul_of_colSpan_prodSubspace G hcol]
      simp [smulSubspace_one, hsmul_zero]
    rw [rankWeight_def, hsp, hS₀]
  have hwt2 : rankWeight F ((![(1 : E), -1] : Fin 2 → E) ᵥ* G) = ℓ := by
    have hsp : entrySpan F ((![(1 : E), -1] : Fin 2 → E) ᵥ* G) = S₀ := by
      rw [entrySpan_vecMul_of_colSpan_prodSubspace G hcol]
      simp [smulSubspace_one, hsmul_neg_one]
    rw [rankWeight_def, hsp, hS₀]
  refine ⟨hfin, hnd, hwt0, hwt1, hwt2, fun i j hij a heq ↦ ?_⟩
  set v : Fin 3 → Fin 2 → E := ![![(1 : E), 0], ![(0 : E), 1], ![(1 : E), -1]]
  rw [← smul_vecMul] at heq
  have hdiff : (v i - a • v j) ᵥ* G = 0 := by
    rw [sub_vecMul, heq, sub_self]
  have hu_eq : v i = a • v j := by
    rw [Fintype.linearIndependent_iff] at hli_row
    have h0 := funext (hli_row (v i - a • v j)
      (by simpa [Matrix.vecMul_eq_sum, Matrix.row_def] using hdiff))
    exact sub_eq_zero.mp h0
  have h0 := congrFun hu_eq 0
  have h1 := congrFun hu_eq 1
  fin_cases i <;> fin_cases j <;> (try exact hij rfl)
  · simp [v] at h0
  · simp [v] at h1; simp [v, h1] at h0
  · simp [v] at h1
  · simp [v] at h0; simp [v, ← h0] at h1
  · simp [v] at h1
  · simp [v] at h0

/-- Every canonical Type 1 code `(typeOneTwoRowMatrix lam ℓ).generatedBy` over `[Finite E]`
satisfying the Type 1 parameters (`1 ≤ ℓ`, `2 * ℓ ≤ [E : F]`, `lam ∉ ⊥`, and the subfield degree
bound) is nondegenerate of dimension `2` and $L_{\mathrm{rk}}$-optimal. -/
theorem isLRkOptimal_typeOneTwoRowMatrix [Finite E] {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (h2ℓ : 2 * ℓ ≤ Module.finrank F E) {lam : E} (hlam : lam ∉ (⊥ : IntermediateField F E))
    (hdeg : Module.finrank F ↥(IntermediateField.adjoin F ({lam} : Set E)) < Module.finrank F E →
      2 * ℓ ≤ Module.finrank F ↥(IntermediateField.adjoin F ({lam} : Set E)) + 1) :
    Module.finrank E (typeOneTwoRowMatrix lam ℓ).generatedBy = 2 ∧
      IsNondegenerateRankCode F (typeOneTwoRowMatrix lam ℓ).generatedBy ∧
      IsLRkOptimal F (typeOneTwoRowMatrix lam ℓ).generatedBy := by
  let _ : FiniteDimensional F E := Module.Finite.of_finite
  set S₀ : Submodule F E := Submodule.span F (Set.range (fun i : Fin ℓ ↦ lam ^ (i : ℕ)))
  obtain ⟨hS₀_dim, hspec⟩ :=
    cyclicInterSpectrum_eq_Icc_of_typeOne hℓ h2ℓ (c := 1) one_ne_zero hlam
      (by rw [smulSubspace_one]) hdeg
  have hcol := colSpanSubmodule_typeOneTwoRowMatrix F lam ℓ
  obtain ⟨hfin, hnd, -⟩ := prodSubspace_code_properties hℓ hS₀_dim hcol
  have hcard : (rankWeightSpectrum F (typeOneTwoRowMatrix lam ℓ).generatedBy).ncard = ℓ + 1 :=
    (ncard_rankWeightSpectrum_eq_iff_cyclicInterSpectrum_eq_Icc hℓ hS₀_dim hfin
      (Matrix.isGeneratorMatrix_generatedBy _) (hcol ▸ AreEquivalentRankSystems.refl _)).mpr
      hspec
  refine ⟨hfin, hnd, (isLRkOptimal_def F _).mpr ⟨hnd, ?_⟩⟩
  rw [hfin, hcard, maxCodeWeightSpectrumSize_two_mul_two F E hℓ h2ℓ]

/-- The three codewords `(1, 0) ᵥ* G`, `(0, 1) ᵥ* G`, and `(1, -1) ᵥ* G` of a canonical Type 1
code `G = typeOneTwoRowMatrix lam ℓ` are pairwise `E`-non-proportional codewords of rank weight
`ℓ`. -/
theorem exists_three_codewords_typeOneTwoRowMatrix [Finite E] {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (h2ℓ : 2 * ℓ ≤ Module.finrank F E) {lam : E} (hlam : lam ∉ (⊥ : IntermediateField F E))
    (hdeg : Module.finrank F ↥(IntermediateField.adjoin F ({lam} : Set E)) < Module.finrank F E →
      2 * ℓ ≤ Module.finrank F ↥(IntermediateField.adjoin F ({lam} : Set E)) + 1) :
    let G := typeOneTwoRowMatrix lam ℓ
    let c : Fin 3 → Fin (2 * ℓ) → E :=
      ![(![(1 : E), 0] : Fin 2 → E) ᵥ* G, (![(0 : E), 1] : Fin 2 → E) ᵥ* G,
        (![(1 : E), -1] : Fin 2 → E) ᵥ* G]
    (∀ i, c i ∈ G.generatedBy) ∧
      (∀ i, rankWeight F (c i) = ℓ) ∧
      (∀ i j, i ≠ j → ∀ a : E, c i ≠ a • c j) := by
  let _ : FiniteDimensional F E := Module.Finite.of_finite
  set S₀ : Submodule F E := Submodule.span F (Set.range (fun i : Fin ℓ ↦ lam ^ (i : ℕ)))
  obtain ⟨hS₀_dim, -⟩ :=
    cyclicInterSpectrum_eq_Icc_of_typeOne hℓ h2ℓ (c := 1) one_ne_zero hlam
      (by rw [smulSubspace_one]) hdeg
  obtain ⟨-, -, hwt0, hwt1, hwt2, hnp⟩ :=
    prodSubspace_code_properties hℓ hS₀_dim (colSpanSubmodule_typeOneTwoRowMatrix F lam ℓ)
  intro G c
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij a ↦ ?_⟩
  · fin_cases i <;> exact Matrix.mem_generatedBy_iff.mpr ⟨_, rfl⟩
  · fin_cases i <;> assumption
  · have h := hnp i j hij a
    fin_cases i <;> fin_cases j <;> simpa [c, G] using h

/-- Every canonical Type 2 code `(typeTwoTwoRowMatrix ξ lam l).generatedBy` over `[Finite E]`
satisfying the Type 2 parameters (`2 * (2 * l + 1) ≤ [E : F]`, `Module.finrank F K = 2`,
`span_F {1, ξ} = K`, `lam ∉ K`, and `2 * l < [K(lam) : K]`) is nondegenerate of dimension `2` and
$L_{\mathrm{rk}}$-optimal. -/
theorem isLRkOptimal_typeTwoTwoRowMatrix [Finite E] {l : ℕ}
    (h2ℓ : 2 * (2 * l + 1) ≤ Module.finrank F E) {K : IntermediateField F E}
    (hK : Module.finrank F K = 2) {ξ lam : E}
    (hspan : Submodule.span F ({1, ξ} : Set E) = K.toSubalgebra.toSubmodule)
    (hlam : lam ∉ K)
    (hdeg : 2 * l < Module.finrank K ↥(IntermediateField.adjoin K ({lam} : Set E))) :
    Module.finrank E (typeTwoTwoRowMatrix ξ lam l).generatedBy = 2 ∧
      IsNondegenerateRankCode F (typeTwoTwoRowMatrix ξ lam l).generatedBy ∧
      IsLRkOptimal F (typeTwoTwoRowMatrix ξ lam l).generatedBy := by
  let _ : FiniteDimensional F E := Module.Finite.of_finite
  obtain ⟨hξK, hξF⟩ := (span_pair_one_eq_iff_mem_and_notMem_bot hK).mp hspan
  obtain ⟨hS₀_dim, hspec⟩ := cyclicInterSpectrum_eq_Icc_of_typeTwo h2ℓ (c := 1) one_ne_zero hK
    hlam hdeg (by rw [smulSubspace_one])
  have hcol := colSpanSubmodule_typeTwoTwoRowMatrix hK hξK hξF lam l
  have hℓ : 1 ≤ 2 * l + 1 := by omega
  obtain ⟨hfin, hnd, -⟩ := prodSubspace_code_properties hℓ hS₀_dim hcol
  have hcard :
      (rankWeightSpectrum F (typeTwoTwoRowMatrix ξ lam l).generatedBy).ncard = (2 * l + 1) + 1 :=
    (ncard_rankWeightSpectrum_eq_iff_cyclicInterSpectrum_eq_Icc hℓ hS₀_dim hfin
      (Matrix.isGeneratorMatrix_generatedBy _) (hcol ▸ AreEquivalentRankSystems.refl _)).mpr
      hspec
  refine ⟨hfin, hnd, (isLRkOptimal_def F _).mpr ⟨hnd, ?_⟩⟩
  rw [hfin, hcard, maxCodeWeightSpectrumSize_two_mul_two F E hℓ h2ℓ]

/-- The three codewords `(1, 0) ᵥ* G`, `(0, 1) ᵥ* G`, and `(1, -1) ᵥ* G` of a canonical Type 2
code `G = typeTwoTwoRowMatrix ξ lam l` are pairwise `E`-non-proportional codewords of rank weight
`2 * l + 1`. -/
theorem exists_three_codewords_typeTwoTwoRowMatrix [Finite E] {l : ℕ}
    (h2ℓ : 2 * (2 * l + 1) ≤ Module.finrank F E) {K : IntermediateField F E}
    (hK : Module.finrank F K = 2) {ξ lam : E}
    (hspan : Submodule.span F ({1, ξ} : Set E) = K.toSubalgebra.toSubmodule)
    (hlam : lam ∉ K)
    (hdeg : 2 * l < Module.finrank K ↥(IntermediateField.adjoin K ({lam} : Set E))) :
    let G := typeTwoTwoRowMatrix ξ lam l
    let c : Fin 3 → Fin (2 * (2 * l + 1)) → E :=
      ![(![(1 : E), 0] : Fin 2 → E) ᵥ* G, (![(0 : E), 1] : Fin 2 → E) ᵥ* G,
        (![(1 : E), -1] : Fin 2 → E) ᵥ* G]
    (∀ i, c i ∈ G.generatedBy) ∧
      (∀ i, rankWeight F (c i) = 2 * l + 1) ∧
      (∀ i j, i ≠ j → ∀ a : E, c i ≠ a • c j) := by
  let _ : FiniteDimensional F E := Module.Finite.of_finite
  obtain ⟨hξK, hξF⟩ := (span_pair_one_eq_iff_mem_and_notMem_bot hK).mp hspan
  obtain ⟨hS₀_dim, -⟩ := cyclicInterSpectrum_eq_Icc_of_typeTwo h2ℓ (c := 1) one_ne_zero hK hlam
    hdeg (by rw [smulSubspace_one])
  obtain ⟨-, -, hwt0, hwt1, hwt2, hnp⟩ := prodSubspace_code_properties (by omega) hS₀_dim
    (colSpanSubmodule_typeTwoTwoRowMatrix hK hξK hξF lam l)
  intro G c
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij a ↦ ?_⟩
  · fin_cases i <;> exact Matrix.mem_generatedBy_iff.mpr ⟨_, rfl⟩
  · fin_cases i <;> assumption
  · have h := hnp i j hij a
    fin_cases i <;> fin_cases j <;> simpa [c, G] using h

/-- **Classification of $L_{\mathrm{rk}}$-optimal $[2\ell, 2]_{q^m/q}$ codes with three
weight-$\ell$ directions**: over a finite field extension `E / F` with `1 ≤ ℓ` and
`2 * ℓ ≤ Module.finrank F E`, let `C` be a nondegenerate `2`-dimensional linear rank-metric code of
length `2 * ℓ` admitting at least three pairwise `E`-non-proportional codewords of rank weight `ℓ`.
Then `IsLRkOptimal F C` holds if and only if `C` is equivalent either to a canonical Type 1 code
`(typeOneTwoRowMatrix lam ℓ).generatedBy` or, when `Module.finrank F E` is even and `ℓ = 2 * l + 1`,
to a canonical Type 2 code `(typeTwoTwoRowMatrix ξ lam l).generatedBy`. -/
theorem isLRkOptimal_two_dim_even_iff [Finite E] {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (h2ℓ : 2 * ℓ ≤ Module.finrank F E) {C : TauCeti.LinearCode E (Fin (2 * ℓ))}
    (hk : Module.finrank E C = 2) (hnd : IsNondegenerateRankCode F C)
    (hex : ∃ c : Fin 3 → Fin (2 * ℓ) → E,
      (∀ i, c i ∈ C) ∧ (∀ i, rankWeight F (c i) = ℓ) ∧
        (∀ i j, i ≠ j → ∀ a : E, c i ≠ a • c j)) :
    IsLRkOptimal F C ↔
      (∃ lam : E, lam ∉ (⊥ : IntermediateField F E) ∧
        (Module.finrank F ↥(IntermediateField.adjoin F ({lam} : Set E)) < Module.finrank F E →
          2 * ℓ ≤ Module.finrank F ↥(IntermediateField.adjoin F ({lam} : Set E)) + 1) ∧
        AreEquivalentRankCodes F C (typeOneTwoRowMatrix lam ℓ).generatedBy) ∨
      (Even (Module.finrank F E) ∧
        ∃ (l : ℕ) (K : IntermediateField F E) (ξ lam : E) (hℓ_eq : ℓ = 2 * l + 1),
          Module.finrank F K = 2 ∧
          Submodule.span F ({1, ξ} : Set E) = K.toSubalgebra.toSubmodule ∧
          lam ∉ K ∧
          2 * l < Module.finrank K ↥(IntermediateField.adjoin K ({lam} : Set E)) ∧
          AreEquivalentRankCodes F C
            ((typeTwoTwoRowMatrix ξ lam l).submatrix id
              (Fin.cast (congrArg (2 * ·) hℓ_eq))).generatedBy) := by
  let _ : FiniteDimensional F E := Module.Finite.of_finite
  refine ⟨fun hopt ↦ ?_, ?_⟩
  · obtain ⟨G₀, hG₀, -⟩ := C.exists_isGeneratorMatrix
    let G : Matrix (Fin 2) (Fin (2 * ℓ)) E := G₀.submatrix (Fin.cast hk.symm) id
    have hG : C.IsGeneratorMatrix G := by
      rw [TauCeti.LinearCode.isGeneratorMatrix_def] at hG₀ ⊢
      rw [← hG₀]; ext w
      simp only [Matrix.mem_generatedBy_iff]
      refine ⟨fun ⟨x, hxw⟩ ↦ ⟨x ∘ Fin.cast hk, ?_⟩, fun ⟨x, hxw⟩ ↦ ⟨x ∘ Fin.cast hk.symm, ?_⟩⟩
      · rw [← hxw]; ext j
        simp only [vecMul, dotProduct, G, submatrix_apply, id_eq, Function.comp_apply]
        exact (Equiv.sum_comp (finCongr hk.symm)
          (fun r ↦ x (Fin.cast hk r) * G₀ r j)).symm.trans
          (Finset.sum_congr rfl fun r _ ↦ by simp)
      · rw [← hxw]; ext j
        simp only [vecMul, dotProduct, G, submatrix_apply, id_eq, Function.comp_apply]
        exact Equiv.sum_comp (finCongr hk.symm) (fun r ↦ x r * G₀ r j)
    have hG_eq : G.generatedBy = C := (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG
    set U : Submodule F (Fin 2 → E) := colSpanSubmodule F G
    have hU_dim : Module.finrank F U = 2 * ℓ := (isNondegenerateRankCode_def F C).mp hnd 2 G hk hG
    rcases hex with ⟨cw, hcw_mem, hcw_wt, hcw_np⟩
    have hcw_ex : ∀ i : Fin 3, ∃ x : Fin 2 → E, x ᵥ* G = cw i := fun i ↦
      Matrix.mem_generatedBy_iff.mp (hG_eq.symm ▸ hcw_mem i)
    let x : Fin 3 → Fin 2 → E := fun i ↦ (hcw_ex i).choose
    have hx_eq : ∀ i, x i ᵥ* G = cw i := fun i ↦ (hcw_ex i).choose_spec
    have hx_np : ∀ i j, i ≠ j → ∀ a : E, x i ≠ a • x j := fun i j hij a hxa ↦
      hcw_np i j hij a (by rw [← hx_eq i, ← hx_eq j, hxa, smul_vecMul])
    have hx_ne : ∀ i, x i ≠ 0 := fun i ↦
      ne_zero_of_forall_ne_smul (hx_np i (i + 1) (by fin_cases i <;> decide))
    have horth_dim : ∀ i, Module.finrank F ↥(U ⊓ (orthVec (x i)).restrictScalars F) = ℓ :=
      fun i ↦ by
        have h := rankWeight_vecMul_add_finrank_inf_orthVec F hk hG hnd (x i)
        rw [hx_eq i, hcw_wt i] at h; dsimp only [U]; omega
    have hy_ex : ∀ i : Fin 3,
        ∃ y : Fin 2 → E, y ∈ U ⊓ (orthVec (x i)).restrictScalars F ∧ y ≠ 0 := fun i ↦ by
      have hne_bot : U ⊓ (orthVec (x i)).restrictScalars F ≠ ⊥ := by
        intro hbot; have h := horth_dim i; rw [hbot, finrank_bot] at h; omega
      obtain ⟨y, hy_mem, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      exact ⟨y, hy_mem, hy0⟩
    let y : Fin 3 → Fin 2 → E := fun i ↦ (hy_ex i).choose
    have hy_mem : ∀ i, y i ∈ U ⊓ (orthVec (x i)).restrictScalars F :=
      fun i ↦ (hy_ex i).choose_spec.1
    have hy_ne : ∀ i, y i ≠ 0 := fun i ↦ (hy_ex i).choose_spec.2
    have hspan_y : ∀ i, Submodule.span E ({y i} : Set (Fin 2 → E)) = orthVec (x i) := fun i ↦ by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_singleton_le_iff_mem]; exact (hy_mem i).2
      · rw [finrank_span_singleton (hy_ne i), finrank_orthVec_of_ne_zero (hx_ne i)]
    have hy_np : ∀ i j, i ≠ j → ∀ a : E, y i ≠ a • y j := fun i j hij a hya ↦ by
      have ha0 : a ≠ 0 := by rintro rfl; exact hy_ne i (by simpa using hya)
      have hspan_eq : Submodule.span E ({y i} : Set (Fin 2 → E)) =
          Submodule.span E ({y j} : Set (Fin 2 → E)) := by
        refine le_antisymm ?_ ?_ <;> rw [Submodule.span_singleton_le_iff_mem]
        · rw [hya]; exact Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_singleton _))
        · have hji : y j = a⁻¹ • y i := by rw [hya, inv_smul_smul₀ ha0]
          rw [hji]; exact Submodule.smul_mem _ a⁻¹ (Submodule.subset_span (Set.mem_singleton _))
      have horth_eq : orthVec (x i) = orthVec (x j) := by rwa [← hspan_y i, ← hspan_y j]
      have hx_span_eq : Submodule.span E ({x i} : Set (Fin 2 → E)) =
          Submodule.span E ({x j} : Set (Fin 2 → E)) := by
        have h := congrArg orthSubmodule horth_eq
        simpa [← orthSubmodule_span_singleton, orthSubmodule_orthSubmodule] using h
      have hxi_mem : x i ∈ Submodule.span E ({x j} : Set (Fin 2 → E)) :=
        hx_span_eq ▸ Submodule.subset_span (Set.mem_singleton _)
      rcases Submodule.mem_span_singleton.mp hxi_mem with ⟨b, hb⟩
      exact hx_np i j hij b hb.symm
    obtain ⟨S, hS_dim, hU_prod⟩ := areEquivalentRankSystems_prodSubspace_self hU_dim
      (fun i ↦ (hy_mem i).1) hy_np (fun i ↦ by rw [hspan_y i]; exact horth_dim i)
    have hcard_opt : (rankWeightSpectrum F C).ncard = ℓ + 1 := by
      have h := ((isLRkOptimal_def F C).mp hopt).2
      rwa [hk, maxCodeWeightSpectrumSize_two_mul_two F E hℓ h2ℓ] at h
    have hspec : cyclicInterSpectrum S = Set.Icc 0 ℓ :=
      (ncard_rankWeightSpectrum_eq_iff_cyclicInterSpectrum_eq_Icc hℓ hS_dim hk hG hU_prod).mp
        hcard_opt
    rcases (cyclicInterSpectrum_eq_Icc_iff hℓ h2ℓ hS_dim).mp hspec with
      ⟨c, lam, hc0, hlam, hdeg, hS_eq⟩ |
      ⟨hEven, l, K, c, lam, rfl, hK_dim, hc0, hlamK, hdeg, hS_eq⟩
    · refine Or.inl ⟨lam, hlam, hdeg, ?_⟩
      have hsys_eq : AreEquivalentRankSystems U
          (colSpanSubmodule F (typeOneTwoRowMatrix lam ℓ)) := by
        rw [colSpanSubmodule_typeOneTwoRowMatrix]
        rw [hS_eq] at hU_prod
        exact hU_prod.trans (areEquivalentRankSystems_prodSubspace_smulSubspace hc0 _)
      exact (areEquivalentRankCodes_iff_areEquivalentRankSystems F hk hG
        (Matrix.isGeneratorMatrix_generatedBy _)).mpr hsys_eq
    · obtain ⟨ξ, hξK, hξF⟩ := exists_mem_notMem_bot_of_finrank_eq_two hK_dim
      have hspan_ξ := span_pair_one_eq_of_finrank_eq_two hK_dim hξK hξF
      refine Or.inr ⟨hEven, l, K, ξ, lam, rfl, hK_dim, hspan_ξ, hlamK, hdeg, ?_⟩
      have hsub_id : (typeTwoTwoRowMatrix ξ lam l).submatrix id (Fin.cast rfl) =
          typeTwoTwoRowMatrix ξ lam l := by ext i j; rfl
      rw [hsub_id]
      have hsys_eq : AreEquivalentRankSystems U
          (colSpanSubmodule F (typeTwoTwoRowMatrix ξ lam l)) := by
        rw [colSpanSubmodule_typeTwoTwoRowMatrix hK_dim hξK hξF]
        rw [hS_eq] at hU_prod
        exact hU_prod.trans (areEquivalentRankSystems_prodSubspace_smulSubspace hc0 _)
      exact (areEquivalentRankCodes_iff_areEquivalentRankSystems F hk hG
        (Matrix.isGeneratorMatrix_generatedBy _)).mpr hsys_eq
  · rintro (⟨lam, hlam, hdeg, heq⟩ |
      ⟨-, l, K, ξ, lam, rfl, hK_dim, hspan, hlamK, hdeg, heq⟩)
    · exact heq.isLRkOptimal_iff.mpr (isLRkOptimal_typeOneTwoRowMatrix hℓ h2ℓ hlam hdeg).2.2
    · have hsub_id : (typeTwoTwoRowMatrix ξ lam l).submatrix id (Fin.cast rfl) =
          typeTwoTwoRowMatrix ξ lam l := by ext i j; rfl
      rw [hsub_id] at heq
      exact heq.isLRkOptimal_iff.mpr
        (isLRkOptimal_typeTwoTwoRowMatrix h2ℓ hK_dim hspan hlamK hdeg).2.2

end Classification

/-! ### 5. Concrete Intended-Domain Benchmarks for Type 1 and Type 2 Codes -/

section Benchmarks

/-- Concrete Type 1 `[4, 2]_{2^4/2}` benchmark over `GaloisField 2 4 / ZMod 2` (`ℓ = 2`, `m = 4`),
simultaneously satisfying every hypothesis and conclusion of `isLRkOptimal_two_dim_even_iff`. -/
theorem typeOne_benchmark_two_four :
    ∃ (lam : GaloisField 2 4)
      (C : TauCeti.LinearCode (GaloisField 2 4) (Fin 4)),
      C = (typeOneTwoRowMatrix lam 2).generatedBy ∧
      Module.finrank (ZMod 2) (GaloisField 2 4) = 4 ∧
      lam ∉ (⊥ : IntermediateField (ZMod 2) (GaloisField 2 4)) ∧
      Module.finrank (GaloisField 2 4) C = 2 ∧
      IsNondegenerateRankCode (ZMod 2) C ∧
      (∃ c : Fin 3 → Fin 4 → GaloisField 2 4,
        (∀ i, c i ∈ C) ∧ (∀ i, rankWeight (ZMod 2) (c i) = 2) ∧
          (∀ i j, i ≠ j → ∀ a : GaloisField 2 4, c i ≠ a • c j)) ∧
      IsLRkOptimal (ZMod 2) C ∧
      (rankWeightSpectrum (ZMod 2) C).ncard = 3 := by
  have hm : Module.finrank (ZMod 2) (GaloisField 2 4) = 4 := GaloisField.finrank 2 (by decide)
  obtain ⟨lam, hlam_prim⟩ := exists_primitiveElement_of_finite (ZMod 2) (GaloisField 2 4)
  have hlam_not : lam ∉ (⊥ : IntermediateField (ZMod 2) (GaloisField 2 4)) := by
    intro hmem
    have hle : IntermediateField.adjoin (ZMod 2) ({lam} : Set (GaloisField 2 4)) ≤ ⊥ :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hmem)
    rw [hlam_prim, top_le_iff] at hle
    have hd1 : Module.finrank (ZMod 2) (GaloisField 2 4) = 1 := by
      rw [← (IntermediateField.topEquiv (F := ZMod 2)
        (E := GaloisField 2 4)).toLinearEquiv.finrank_eq, ← hle, IntermediateField.finrank_bot]
    omega
  have hdeg :
      Module.finrank (ZMod 2)
          ↥(IntermediateField.adjoin (ZMod 2) ({lam} : Set (GaloisField 2 4))) <
        Module.finrank (ZMod 2) (GaloisField 2 4) →
      2 * 2 ≤
        Module.finrank (ZMod 2)
          ↥(IntermediateField.adjoin (ZMod 2) ({lam} : Set (GaloisField 2 4))) + 1 := by
    rw [hlam_prim, IntermediateField.finrank_top']; intro hlt; exact (lt_irrefl _ hlt).elim
  have h2ℓ : 2 * 2 ≤ Module.finrank (ZMod 2) (GaloisField 2 4) := by omega
  obtain ⟨hfin, hnd, hopt⟩ :=
    isLRkOptimal_typeOneTwoRowMatrix (F := ZMod 2) (ℓ := 2) (by decide) h2ℓ hlam_not hdeg
  obtain ⟨hc1, hc2, hc3⟩ :=
    exists_three_codewords_typeOneTwoRowMatrix (F := ZMod 2) (ℓ := 2) (by decide) h2ℓ hlam_not
      hdeg
  have hcard :
      (rankWeightSpectrum (ZMod 2) (typeOneTwoRowMatrix lam 2).generatedBy).ncard = 3 := by
    have h := ((isLRkOptimal_def (ZMod 2) _).mp hopt).2
    rwa [hfin, maxCodeWeightSpectrumSize_two_mul_two (ZMod 2) (GaloisField 2 4) (by decide) h2ℓ]
      at h
  exact ⟨lam, (typeOneTwoRowMatrix lam 2).generatedBy, rfl, hm, hlam_not, hfin, hnd,
    ⟨_, hc1, hc2, hc3⟩, hopt, hcard⟩

/-- Concrete Type 2 `[6, 2]_{2^6/2}` benchmark over `GaloisField 2 6 / ZMod 2` (`l = 1`, `ℓ = 3`,
`m = 6`), simultaneously satisfying every hypothesis and conclusion of
`isLRkOptimal_two_dim_even_iff`. -/
theorem typeTwo_benchmark_two_six :
    ∃ (K : IntermediateField (ZMod 2) (GaloisField 2 6)) (ξ lam : GaloisField 2 6)
      (C : TauCeti.LinearCode (GaloisField 2 6) (Fin 6)),
      C = (typeTwoTwoRowMatrix ξ lam 1).generatedBy ∧
      Even (Module.finrank (ZMod 2) (GaloisField 2 6)) ∧
      Module.finrank (ZMod 2) (GaloisField 2 6) = 6 ∧
      Module.finrank (ZMod 2) K = 2 ∧
      Submodule.span (ZMod 2) ({1, ξ} : Set (GaloisField 2 6)) = K.toSubalgebra.toSubmodule ∧
      lam ∉ K ∧
      2 * 1 < Module.finrank K ↥(IntermediateField.adjoin K ({lam} : Set (GaloisField 2 6))) ∧
      Module.finrank (GaloisField 2 6) C = 2 ∧
      IsNondegenerateRankCode (ZMod 2) C ∧
      (∃ c : Fin 3 → Fin 6 → GaloisField 2 6,
        (∀ i, c i ∈ C) ∧ (∀ i, rankWeight (ZMod 2) (c i) = 3) ∧
          (∀ i j, i ≠ j → ∀ a : GaloisField 2 6, c i ≠ a • c j)) ∧
      IsLRkOptimal (ZMod 2) C ∧
      (rankWeightSpectrum (ZMod 2) C).ncard = 4 := by
  have hm : Module.finrank (ZMod 2) (GaloisField 2 6) = 6 := GaloisField.finrank 2 (by decide)
  have hEven : Even (Module.finrank (ZMod 2) (GaloisField 2 6)) := ⟨3, by rw [hm]⟩
  obtain ⟨K, hK, -⟩ := existsUnique_intermediateField_finrank_two hEven
  obtain ⟨ξ, hξK, hξF⟩ := exists_mem_notMem_bot_of_finrank_eq_two hK
  have hspan := span_pair_one_eq_of_finrank_eq_two hK hξK hξF
  obtain ⟨lam, hlam_prim⟩ := exists_primitiveElement_of_finite K (GaloisField 2 6)
  have hmK : Module.finrank K (GaloisField 2 6) = 3 := by
    have hmul := Module.finrank_mul_finrank (ZMod 2) K (GaloisField 2 6)
    rw [hK, hm] at hmul; omega
  have hdeg :
      2 * 1 < Module.finrank K ↥(IntermediateField.adjoin K ({lam} : Set (GaloisField 2 6))) := by
    rw [hlam_prim, IntermediateField.finrank_top', hmK]; decide
  have hlamK : lam ∉ K := by
    intro hmem
    have hbot : lam ∈ (⊥ : IntermediateField K (GaloisField 2 6)) :=
      IntermediateField.mem_bot.mpr ⟨⟨lam, hmem⟩, rfl⟩
    have hle : IntermediateField.adjoin K ({lam} : Set (GaloisField 2 6)) ≤ ⊥ :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hbot)
    rw [hlam_prim, top_le_iff] at hle
    have hd1 : Module.finrank K (GaloisField 2 6) = 1 := by
      rw [← (IntermediateField.topEquiv (F := K)
        (E := GaloisField 2 6)).toLinearEquiv.finrank_eq, ← hle, IntermediateField.finrank_bot]
    omega
  have h2ℓ : 2 * (2 * 1 + 1) ≤ Module.finrank (ZMod 2) (GaloisField 2 6) := by omega
  obtain ⟨hfin, hnd, hopt⟩ :=
    isLRkOptimal_typeTwoTwoRowMatrix (F := ZMod 2) (l := 1) h2ℓ hK hspan hlamK hdeg
  obtain ⟨hc1, hc2, hc3⟩ :=
    exists_three_codewords_typeTwoTwoRowMatrix (F := ZMod 2) (l := 1) h2ℓ hK hspan hlamK hdeg
  have hcard :
      (rankWeightSpectrum (ZMod 2) (typeTwoTwoRowMatrix ξ lam 1).generatedBy).ncard = 4 := by
    have h := ((isLRkOptimal_def (ZMod 2) _).mp hopt).2
    rwa [hfin, maxCodeWeightSpectrumSize_two_mul_two (ZMod 2) (GaloisField 2 6) (by decide) h2ℓ]
      at h
  exact ⟨K, ξ, lam, (typeTwoTwoRowMatrix ξ lam 1).generatedBy, rfl, hEven, hm, hK, hspan, hlamK,
    hdeg, hfin, hnd, ⟨_, hc1, hc2, hc3⟩, hopt, hcard⟩

end Benchmarks

end Papers.arxiv_2512_13162
