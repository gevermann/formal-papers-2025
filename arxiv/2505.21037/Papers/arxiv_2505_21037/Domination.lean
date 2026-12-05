module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palle E. T. Jorgensen, James Tian,
   "Factorization of positive definite kernels. Correspondences: $C^{*}$-algebraic and operator
   valued context vs scalar valued kernels", arXiv:2505.21037, https://arxiv.org/abs/2505.21037.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.Irreducible
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Papers.arxiv_2505_21037.Basic

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Domination Order and Operator-Valued Radon--Nikodym Derivative

This module formalizes Definition 3, Theorem 4 (`\label{thm:4}`, `\eqref{eq:7}`), and
Definition 5 in Section 3 of Jorgensen and Tian,
*"Factorization of positive definite kernels. Correspondences: $C^{*}$-algebraic and operator
valued context vs scalar valued kernels"* (`arXiv:2505.21037`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_21037.KernelSet.instPartialOrder`,
  `Papers.arxiv_2505_21037.KernelSet.instOrderBot`,
  `Papers.arxiv_2505_21037.KernelSet.instIsOrderedAddMonoid`,
  `Papers.arxiv_2505_21037.KernelSet.instPosSMulMono`: the domination partial order $K \le L$
  on $\mathcal{M}$ (`Definition 3`) together with its ordered-cone structure and scalar-kernel
  equivalence `KernelSet.le_iff_posSemidef_scalarKernel_sub`.
* `Papers.arxiv_2505_21037.KernelSet.dominationIntertwiner`,
  `Papers.arxiv_2505_21037.KernelSet.dominationInclusion`: the canonical RKHS contraction
  $S : H_{\tilde{L}} \to H_{\tilde{K}}$ intertwining $\pi_L$ with $\pi_K$ and $V_L$ with $V_K$,
  together with the contractive RKHS inclusion $S^\dagger : H_{\tilde{K}} \to H_{\tilde{L}}$.
* `Papers.arxiv_2505_21037.KernelSet.le_iff_exists_commutant_op`,
  `Papers.arxiv_2505_21037.KernelSet.existsUnique_commutant_op_of_le`: Theorem 4
  (`\label{thm:4}`, `\eqref{eq:7}`) characterizing domination $K \le L$ via a unique positive
  contraction $A \in \pi_L(\mathfrak{A})'$ on $H_{\tilde{L}}$.
* `Papers.arxiv_2505_21037.KernelSet.radonNikodymDeriv`: Definition 5, the canonical
  Radon--Nikodym derivative $dK/dL = S^\dagger S \in \pi_L(\mathfrak{A})'$ with uniqueness and
  functoriality properties.

## Source correspondence

* `gpd.tex`, Section 3:
  - Definition 3: `KernelSet.instPartialOrder`, `KernelSet.instOrderBot`,
    `KernelSet.le_iff`, `KernelSet.le_iff_exists_add`,
    `KernelSet.le_iff_posSemidef_scalarKernel_sub`.
  - Theorem 4 (`\label{thm:4}`, `\eqref{eq:7}`): `KernelSet.dominationIntertwiner`,
    `KernelSet.dominationInclusion`, `KernelSet.le_iff_exists_commutant_op`,
    `KernelSet.existsUnique_commutant_op_of_le`.
  - Definition 5: `KernelSet.radonNikodymDeriv`, `KernelSet.eq_radonNikodymDeriv_iff`,
    `KernelSet.radonNikodymDeriv_self`, `KernelSet.radonNikodymDeriv_zero`,
    `KernelSet.radonNikodymDeriv_smul`, `KernelSet.radonNikodymDeriv_add`.

## Formalization Notes

None for the statements formalized in this module.
-/

public section

noncomputable section

open ComplexConjugate ContinuousLinearMap InnerProductSpace
open scoped ComplexOrder InnerProduct NNReal

namespace Papers.arxiv_2505_21037

namespace KernelSet

variable {X A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### Definition 3: Domination partial order on `KernelSet` -/

section PartialOrder

private lemma eq_zero_of_isGeneralizedPD_and_neg {D : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))}
    (hD : IsGeneralizedPD D) (hnegD : IsGeneralizedPD (-D)) : D = 0 := by
  have hD' := (isGeneralizedPD_iff D).mp hD
  have hnegD' := (isGeneralizedPD_iff (-D)).mp hnegD
  have hdiag : ∀ (s : X) (a : A) (u : H), ⟪u, D s s (star a * a) u⟫_ℂ = 0 := by
    intro s a u
    have h1 : 0 ≤ ⟪u, D s s (star a * a) u⟫_ℂ := by
      simpa using hD' 1 (fun _ ↦ s) (fun _ ↦ a) (fun _ ↦ u)
    have h2 : 0 ≤ -⟪u, D s s (star a * a) u⟫_ℂ := by
      simpa using hnegD' 1 (fun _ ↦ s) (fun _ ↦ a) (fun _ ↦ u)
    exact le_antisymm (neg_nonneg.mp h2) h1
  have hzero_inner : ∀ (s t : X) (a b : A) (u v : H), ⟪u, D s t (star a * b) v⟫_ℂ = 0 := by
    intro s t a b u v
    have h1 := hD' 2 ![s, t] ![a, b] ![u, v]
    have h2 := hnegD' 2 ![s, t] ![a, b] ![u, v]
    have h3 := hD' 2 ![s, t] ![a, b] ![u, Complex.I • v]
    have h4 := hnegD' 2 ![s, t] ![a, b] ![u, Complex.I • v]
    have hsum1 : ⟪u, D s t (star a * b) v⟫_ℂ + ⟪v, D t s (star b * a) u⟫_ℂ = 0 := by
      have ha : (∑ i : Fin 2, ∑ j : Fin 2,
            ⟪(![u, v] i : H),
              D (![s, t] i) (![s, t] j)
                (star (![a, b] i) * ![a, b] j) (![u, v] j)⟫_ℂ) =
          ⟪u, D s t (star a * b) v⟫_ℂ + ⟪v, D t s (star b * a) u⟫_ℂ := by
        simp [Fin.sum_univ_two, hdiag]
      have hb : (∑ i : Fin 2, ∑ j : Fin 2,
            ⟪(![u, v] i : H),
              (-D) (![s, t] i) (![s, t] j)
                (star (![a, b] i) * ![a, b] j) (![u, v] j)⟫_ℂ) =
          -(⟪u, D s t (star a * b) v⟫_ℂ + ⟪v, D t s (star b * a) u⟫_ℂ) := by
        simp [Fin.sum_univ_two, hdiag]
        ring
      rw [ha] at h1
      rw [hb] at h2
      exact le_antisymm (neg_nonneg.mp h2) h1
    have hsum2 : Complex.I * ⟪u, D s t (star a * b) v⟫_ℂ -
        Complex.I * ⟪v, D t s (star b * a) u⟫_ℂ = 0 := by
      have ha : (∑ i : Fin 2, ∑ j : Fin 2,
            ⟪(![u, Complex.I • v] i : H),
              D (![s, t] i) (![s, t] j)
                (star (![a, b] i) * ![a, b] j) (![u, Complex.I • v] j)⟫_ℂ) =
          Complex.I * ⟪u, D s t (star a * b) v⟫_ℂ -
            Complex.I * ⟪v, D t s (star b * a) u⟫_ℂ := by
        simp [Fin.sum_univ_two, hdiag, inner_smul_left, inner_smul_right, Complex.conj_I]
        ring
      have hb : (∑ i : Fin 2, ∑ j : Fin 2,
            ⟪(![u, Complex.I • v] i : H),
              (-D) (![s, t] i) (![s, t] j)
                (star (![a, b] i) * ![a, b] j) (![u, Complex.I • v] j)⟫_ℂ) =
          -(Complex.I * ⟪u, D s t (star a * b) v⟫_ℂ -
            Complex.I * ⟪v, D t s (star b * a) u⟫_ℂ) := by
        simp [Fin.sum_univ_two, hdiag, inner_smul_left, inner_smul_right, Complex.conj_I]
        ring
      rw [ha] at h3
      rw [hb] at h4
      exact le_antisymm (neg_nonneg.mp h4) h3
    have hcomb : (2 * Complex.I) * ⟪u, D s t (star a * b) v⟫_ℂ = 0 := by
      calc (2 * Complex.I) * ⟪u, D s t (star a * b) v⟫_ℂ
          = Complex.I * (⟪u, D s t (star a * b) v⟫_ℂ + ⟪v, D t s (star b * a) u⟫_ℂ) +
              (Complex.I * ⟪u, D s t (star a * b) v⟫_ℂ -
                Complex.I * ⟪v, D t s (star b * a) u⟫_ℂ) := by ring
        _ = 0 := by rw [hsum1, hsum2]; simp
    have hne : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    exact (mul_eq_zero.mp hcomb).resolve_left hne
  funext s t
  ext a v
  refine ext_inner_left ℂ fun u ↦ ?_
  have h0 := hzero_inner s t 1 a u v
  simpa using h0

/-- **Definition 3**: domination partial order on `KernelSet X A H`, where `K ≤ L` means that
`L - K` is generalized positive definite. -/
instance instPartialOrder : PartialOrder (KernelSet X A H) where
  le K L := IsGeneralizedPD (L.toLinearKernel - K.toLinearKernel)
  le_refl K := by
    rw [sub_self]
    exact isGeneralizedPD_zero
  le_trans K L M hKL hLM := by
    have hsub : M.toLinearKernel - K.toLinearKernel =
        (M.toLinearKernel - L.toLinearKernel) + (L.toLinearKernel - K.toLinearKernel) := by
      abel
    rw [hsub]
    exact isGeneralizedPD_add hLM hKL
  le_antisymm K L hKL hLK := by
    have hneg : -(L.toLinearKernel - K.toLinearKernel) = K.toLinearKernel - L.toLinearKernel := by
      abel
    have hzero : L.toLinearKernel - K.toLinearKernel = 0 :=
      eq_zero_of_isGeneralizedPD_and_neg hKL (hneg.symm ▸ hLK)
    have heq : L.toLinearKernel = K.toLinearKernel := sub_eq_zero.mp hzero
    refine KernelSet.ext fun s t a ↦ ?_
    have hst := congrFun (congrFun heq s) t
    have hsta := LinearMap.congr_fun hst a
    simpa [toLinearKernel_def] using hsta.symm

/-- Definitional characterization of the domination order on `KernelSet`. -/
theorem le_def (K L : KernelSet X A H) :
    (K ≤ L) = IsGeneralizedPD (L.toLinearKernel - K.toLinearKernel) := by
  rfl

/-- Characterization of `K ≤ L` via generalized positive definiteness of `L - K`. -/
theorem le_iff {K L : KernelSet X A H} :
    K ≤ L ↔ IsGeneralizedPD (L.toLinearKernel - K.toLinearKernel) := by
  rfl

/-- Explicit quadratic-form inequality characterizing `K ≤ L`. -/
theorem le_iff_sum_le {K L : KernelSet X A H} :
    K ≤ L ↔
      ∀ (N : ℕ) (s : Fin N → X) (a : Fin N → A) (u : Fin N → H),
        (∑ i : Fin N, ∑ j : Fin N,
          ⟪u i, K (s i) (s j) (star (a i) * a j) (u j)⟫_ℂ) ≤
        (∑ i : Fin N, ∑ j : Fin N,
          ⟪u i, L (s i) (s j) (star (a i) * a j) (u j)⟫_ℂ) := by
  rw [le_iff, isGeneralizedPD_iff]
  refine forall₄_congr fun N s a u ↦ ?_
  have hsub : (∑ i : Fin N, ∑ j : Fin N,
        ⟪u i, (L.toLinearKernel - K.toLinearKernel) (s i) (s j) (star (a i) * a j) (u j)⟫_ℂ) =
      (∑ i : Fin N, ∑ j : Fin N,
        ⟪u i, L (s i) (s j) (star (a i) * a j) (u j)⟫_ℂ) -
      (∑ i : Fin N, ∑ j : Fin N,
        ⟪u i, K (s i) (s j) (star (a i) * a j) (u j)⟫_ℂ) := by
    simp only [Pi.sub_apply, LinearMap.sub_apply, toLinearKernel_def, ContinuousLinearMap.coe_coe,
      sub_apply, inner_sub_right, Finset.sum_sub_distrib]
  rw [hsub, sub_nonneg]

/-- Every kernel in `KernelSet` dominates `0`. -/
@[simp]
theorem zero_le (K : KernelSet X A H) : (0 : KernelSet X A H) ≤ K := by
  rw [le_iff]
  have hsub : K.toLinearKernel - (0 : KernelSet X A H).toLinearKernel = K.toLinearKernel := by
    ext s t a v
    simp [toLinearKernel_def]
  rw [hsub]
  exact K.isGeneralizedPD

/-- `KernelSet` has bottom element `⊥ = 0`. -/
instance instOrderBot : OrderBot (KernelSet X A H) where
  bot := 0
  bot_le := zero_le

/-- Bottom element of `KernelSet` is the zero kernel. -/
@[simp]
theorem bot_eq_zero : (⊥ : KernelSet X A H) = 0 :=
  rfl

/-- Addition on `KernelSet` is monotone with respect to the domination order. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid (KernelSet X A H) where
  add_le_add_left K L hKL M := by
    rw [le_iff] at hKL ⊢
    have hsub : (L + M).toLinearKernel - (K + M).toLinearKernel =
        L.toLinearKernel - K.toLinearKernel := by
      ext s t a v
      simp [toLinearKernel_def]
    rw [hsub]
    exact hKL

/-- Nonnegative real scalar multiplication on `KernelSet` is monotone. -/
instance instPosSMulMono : PosSMulMono ℝ≥0 (KernelSet X A H) where
  smul_le_smul_of_nonneg_left c _ K L hKL := by
    rw [le_iff] at hKL ⊢
    have hsub : (c • L).toLinearKernel - (c • K).toLinearKernel =
        (c : ℝ) • (L.toLinearKernel - K.toLinearKernel) := by
      ext s t a v
      simp [toLinearKernel_def, smul_sub]
    rw [hsub]
    exact isGeneralizedPD_nnreal_smul hKL c

/-- For `c ≤ 1`, `c • L ≤ L`. -/
theorem smul_le_self {c : ℝ≥0} (hc : c ≤ 1) (L : KernelSet X A H) : c • L ≤ L := by
  rw [le_iff]
  have hsub : L.toLinearKernel - (c • L).toLinearKernel =
      (((1 - c : ℝ≥0) : ℝ) • L.toLinearKernel) := by
    ext s t a v
    simp only [Pi.sub_apply, LinearMap.sub_apply, Pi.smul_apply, LinearMap.smul_apply,
      toLinearKernel_def, ContinuousLinearMap.coe_coe, nnreal_smul_apply, sub_apply, smul_apply,
      NNReal.coe_sub hc, NNReal.coe_one, sub_smul, one_smul]
  rw [hsub]
  exact isGeneralizedPD_nnreal_smul L.isGeneralizedPD (1 - c)

/-- Scaling by a scalar `c ≤ 1` preserves domination: if `K ≤ L` and `c ≤ 1`, then `c • K ≤ L`. -/
theorem smul_le_of_le_one {c : ℝ≥0} (hc : c ≤ 1) {K L : KernelSet X A H} (hKL : K ≤ L) :
    c • K ≤ L :=
  (smul_le_smul_of_nonneg_left hKL (NNReal.coe_le_coe.mp c.2)).trans (smul_le_self hc L)

/-- Over a complete Hilbert space `H`, `K ≤ L` holds iff there exists `M : KernelSet X A H`
with `L = K + M`. -/
theorem le_iff_exists_add [CompleteSpace H] {K L : KernelSet X A H} :
    K ≤ L ↔ ∃ M : KernelSet X A H, L = K + M := by
  constructor
  · intro hKL
    refine ⟨ofLinear (le_iff.mp hKL), ?_⟩
    ext s t a
    simp [ofLinear_apply, toLinearKernel_def]
  · rintro ⟨M, rfl⟩
    rw [le_iff]
    have hsub : (K + M).toLinearKernel - K.toLinearKernel = M.toLinearKernel := by
      ext s t a v
      simp [toLinearKernel_def]
    rw [hsub]
    exact M.isGeneralizedPD

/-- Scalar-kernel equivalence for domination: `K ≤ L` iff `\tilde{L} - \tilde{K}` is a positive
semidefinite scalar kernel on `X × A × H`. -/
theorem le_iff_posSemidef_scalarKernel_sub {K L : KernelSet X A H} :
    K ≤ L ↔
      Matrix.PosSemidef (scalarKernel L.toLinearKernel - scalarKernel K.toLinearKernel) := by
  have hsub : scalarKernel L.toLinearKernel - scalarKernel K.toLinearKernel =
      scalarKernel (L.toLinearKernel - K.toLinearKernel) := by
    ext ⟨s, a, u⟩ ⟨t, b, v⟩
    simp [scalarKernel_apply, toLinearKernel_def, inner_sub_right]
  rw [hsub]
  constructor
  · intro hKL
    exact posSemidef_scalarKernel (le_iff.mp hKL)
  · intro hpsd
    rw [le_iff, isGeneralizedPD_iff]
    intro N s a u
    let D := L.toLinearKernel - K.toLinearKernel
    let f : (X × A × H) →₀ ℂ := ∑ i : Fin N, Finsupp.single (s i, a i, u i) (1 : ℂ)
    have hf := hpsd.2 f
    have hsum : (f.sum fun p z ↦ f.sum fun q w ↦ star z * scalarKernel D p q * w) =
        ∑ i : Fin N, ∑ j : Fin N,
          ⟪u i, D (s i) (s j) (star (a i) * a j) (u j)⟫_ℂ := by
      have hleft : ∀ q : X × A × H,
          (f.sum fun p z ↦ star z * scalarKernel D p q) =
            ∑ i : Fin N, scalarKernel D (s i, a i, u i) q := by
        intro q
        simp only [f]
        have hadd : ∀ (S : Finset (Fin N)),
            ((∑ i ∈ S, Finsupp.single (s i, a i, u i) (1 : ℂ)).sum
                fun p z ↦ star z * scalarKernel D p q) =
              ∑ i ∈ S, scalarKernel D (s i, a i, u i) q := by
          intro S
          classical
          induction S using Finset.induction_on with
          | empty => simp
          | insert i S hi ih =>
            rw [Finset.sum_insert hi, Finsupp.sum_add_index']
            · rw [Finsupp.sum_single_index (by simp), Finset.sum_insert hi, star_one, one_mul,
                ih]
            · intro p; simp
            · intro p z₁ z₂; simp [star_add, add_mul]
        exact hadd Finset.univ
      have houter : (f.sum fun p z ↦ f.sum fun q w ↦ star z * scalarKernel D p q * w) =
          f.sum fun q w ↦ (f.sum fun p z ↦ star z * scalarKernel D p q) * w := by
        rw [Finsupp.sum_comm]
        refine Finsupp.sum_congr fun q _ ↦ ?_
        rw [Finsupp.sum_mul]
      rw [houter]
      simp_rw [hleft]
      have hadd2 : ∀ (S : Finset (Fin N)),
          ((∑ j ∈ S, Finsupp.single (s j, a j, u j) (1 : ℂ)).sum
              fun q w ↦ (∑ i : Fin N, scalarKernel D (s i, a i, u i) q) * w) =
            ∑ j ∈ S, ∑ i : Fin N, scalarKernel D (s i, a i, u i) (s j, a j, u j) := by
        intro S
        classical
        induction S using Finset.induction_on with
        | empty => simp
        | insert j S hj ih =>
          rw [Finset.sum_insert hj, Finsupp.sum_add_index']
          · rw [Finsupp.sum_single_index (by simp), Finset.sum_insert hj, mul_one, ih]
          · intro q; simp
          · intro q w₁ w₂; simp [mul_add]
      rw [hadd2 Finset.univ, Finset.sum_comm]
      simp only [scalarKernel_apply]
    rw [← hsum]
    exact hf

end PartialOrder

/-! ### Theorem 4: RKHS domination intertwiner and commutant representation -/

section DominationTheorem

private lemma norm_finsupp_feature_le_of_le {K L : KernelSet X A H} (hKL : K ≤ L)
    (f : (X × A × H) →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ (fun p : X × A × H ↦ K.feature p.1 p.2.1 p.2.2) f‖ ≤
      1 * ‖Finsupp.linearCombination ℂ (fun p : X × A × H ↦ L.feature p.1 p.2.1 p.2.2) f‖ := by
  classical
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hK : ‖Finsupp.linearCombination ℂ (fun p : X × A × H ↦ K.feature p.1 p.2.1 p.2.2) f‖ ^ 2 =
      let e := f.support.equivFin.symm
      (∑ i : Fin f.support.card, ∑ j : Fin f.support.card,
        ⟪f (e i).1 • (e i).1.2.2,
          K (e i).1.1 (e j).1.1 (star (e i).1.2.1 * (e j).1.2.1)
            (f (e j).1 • (e j).1.2.2)⟫_ℂ).re := by
    simpa [feature_def, toLinearKernel_def] using
      norm_finsupp_kernelFeature_sq K.isGeneralizedPD f
  have hL : ‖Finsupp.linearCombination ℂ (fun p : X × A × H ↦ L.feature p.1 p.2.1 p.2.2) f‖ ^ 2 =
      let e := f.support.equivFin.symm
      (∑ i : Fin f.support.card, ∑ j : Fin f.support.card,
        ⟪f (e i).1 • (e i).1.2.2,
          L (e i).1.1 (e j).1.1 (star (e i).1.2.1 * (e j).1.2.1)
            (f (e j).1 • (e j).1.2.2)⟫_ℂ).re := by
    simpa [feature_def, toLinearKernel_def] using
      norm_finsupp_kernelFeature_sq L.isGeneralizedPD f
  rw [hK, hL]
  dsimp only
  have hle := le_iff_sum_le.mp hKL f.support.card
    (fun i ↦ (f.support.equivFin.symm i).1.1)
    (fun i ↦ (f.support.equivFin.symm i).1.2.1)
    (fun i ↦ f (f.support.equivFin.symm i).1 • (f.support.equivFin.symm i).1.2.2)
  exact hle.1

/-- Canonical RKHS domination intertwiner $S : H_{\tilde{L}} \to H_{\tilde{K}}$ for $K \le L$,
extending $\tilde{L}_{(t, a, v)} \mapsto \tilde{K}_{(t, a, v)}$ with $\|S\| \le 1$. -/
def dominationIntertwiner {K L : KernelSet X A H} (_hKL : K ≤ L) :
    L.rkhs →L[ℂ] K.rkhs :=
  (Finsupp.linearCombination ℂ (fun p : X × A × H ↦ K.feature p.1 p.2.1 p.2.2)).extendOfNorm
    (Finsupp.linearCombination ℂ (fun p : X × A × H ↦ L.feature p.1 p.2.1 p.2.2))

/-- Action of `dominationIntertwiner hKL` on canonical feature vectors. -/
@[simp]
theorem dominationIntertwiner_feature {K L : KernelSet X A H} (hKL : K ≤ L)
    (t : X) (a : A) (v : H) :
    dominationIntertwiner hKL (L.feature t a v) = K.feature t a v := by
  have happ := LinearMap.extendOfNorm_eq L.denseRange_featureCombination
    ⟨1, norm_finsupp_feature_le_of_le hKL⟩ (Finsupp.single (t, a, v) 1)
  simpa only [dominationIntertwiner, Finsupp.linearCombination_single, one_smul] using happ

/-- The domination intertwiner is a contraction: `‖dominationIntertwiner hKL‖ ≤ 1`. -/
theorem opNorm_dominationIntertwiner_le_one {K L : KernelSet X A H} (hKL : K ≤ L) :
    ‖dominationIntertwiner hKL‖ ≤ 1 :=
  LinearMap.opNorm_extendOfNorm_le L.denseRange_featureCombination zero_le_one
    (norm_finsupp_feature_le_of_le hKL)

/-- Pointwise norm contraction `‖dominationIntertwiner hKL η‖ ≤ ‖η‖`. -/
theorem norm_dominationIntertwiner_apply_le {K L : KernelSet X A H} (hKL : K ≤ L) (η : L.rkhs) :
    ‖dominationIntertwiner hKL η‖ ≤ ‖η‖ := by
  calc ‖dominationIntertwiner hKL η‖
      ≤ ‖dominationIntertwiner hKL‖ * ‖η‖ := (dominationIntertwiner hKL).le_opNorm η
    _ ≤ 1 * ‖η‖ :=
        mul_le_mul_of_nonneg_right (opNorm_dominationIntertwiner_le_one hKL) (norm_nonneg _)
    _ = ‖η‖ := one_mul _

/-- `dominationIntertwiner hKL` maps `L.factorV t` to `K.factorV t`. -/
@[simp]
theorem dominationIntertwiner_comp_factorV {K L : KernelSet X A H} (hKL : K ≤ L) (t : X) :
    dominationIntertwiner hKL ∘L L.factorV t = K.factorV t := by
  ext v
  simp

/-- `dominationIntertwiner hKL` intertwines the canonical representations `L.rep` and `K.rep`. -/
theorem dominationIntertwiner_comp_rep {K L : KernelSet X A H} (hKL : K ≤ L) (a : A) :
    dominationIntertwiner hKL ∘L L.rep a = K.rep a ∘L dominationIntertwiner hKL := by
  refine ContinuousLinearMap.ext fun η ↦ ?_
  refine L.denseRange_featureCombination.induction_on η
    (isClosed_eq ((dominationIntertwiner hKL ∘L L.rep a).continuous)
      ((K.rep a ∘L dominationIntertwiner hKL).continuous)) fun f ↦ ?_
  induction f using Finsupp.induction with
  | zero => simp
  | single_add p z g hp hg ih =>
    simp only [map_add, map_smul, Finsupp.linearCombination_single, comp_apply] at ih ⊢
    rw [rep_apply_feature, dominationIntertwiner_feature, dominationIntertwiner_feature,
      rep_apply_feature, ih]

/-- Contractive RKHS inclusion $J = S^\dagger : H_{\tilde{K}} \to H_{\tilde{L}}$ associated with
$K \le L$ (`gpd.tex` lines 347--356). -/
def dominationInclusion {K L : KernelSet X A H} (hKL : K ≤ L) :
    K.rkhs →L[ℂ] L.rkhs :=
  (dominationIntertwiner hKL)†

/-- Definitional equality `dominationInclusion hKL = (dominationIntertwiner hKL)†`. -/
theorem dominationInclusion_def {K L : KernelSet X A H} (hKL : K ≤ L) :
    dominationInclusion hKL = (dominationIntertwiner hKL)† := by
  rfl

/-- `dominationInclusion hKL` is a contraction: `‖dominationInclusion hKL‖ ≤ 1`. -/
theorem opNorm_dominationInclusion_le_one {K L : KernelSet X A H} (hKL : K ≤ L) :
    ‖dominationInclusion hKL‖ ≤ 1 := by
  rw [dominationInclusion_def, LinearIsometryEquiv.norm_map]
  exact opNorm_dominationIntertwiner_le_one hKL

/-- `dominationInclusion hKL` intertwines `K.rep` with `L.rep`. -/
theorem rep_comp_dominationInclusion {K L : KernelSet X A H} (hKL : K ≤ L) (a : A) :
    L.rep a ∘L dominationInclusion hKL = dominationInclusion hKL ∘L K.rep a := by
  have hadj := congrArg ContinuousLinearMap.adjoint (dominationIntertwiner_comp_rep hKL (star a))
  simp only [ContinuousLinearMap.adjoint_comp, ← ContinuousLinearMap.star_eq_adjoint,
    ← map_star, star_star] at hadj
  exact hadj

/-- Pointwise evaluation identity: `dominationInclusion hKL ξ` is the same function on
`X × A × H` as `ξ` (Aronszajn contractive RKHS containment
$H_{\tilde{K}} \subset H_{\tilde{L}}$). -/
theorem dominationInclusion_coe_apply {K L : KernelSet X A H} (hKL : K ≤ L)
    (ξ : K.rkhs) (s : X) (a : A) (u : H) :
    ⟪L.feature s a u, dominationInclusion hKL ξ⟫_ℂ = ⟪K.feature s a u, ξ⟫_ℂ := by
  rw [dominationInclusion_def, ContinuousLinearMap.adjoint_inner_right,
    dominationIntertwiner_feature]

/-- `dominationInclusion hKL` is injective (faithful RKHS embedding $H_{\tilde{K}} \hookrightarrow
H_{\tilde{L}}$). -/
theorem dominationInclusion_injective {K L : KernelSet X A H} (hKL : K ≤ L) :
    Function.Injective (dominationInclusion hKL) := by
  intro ξ₁ ξ₂ h
  refine eq_of_inner_kernelFeature_eq K.isGeneralizedPD fun s a u ↦ ?_
  have h1 := dominationInclusion_coe_apply hKL ξ₁ s a u
  have h2 := dominationInclusion_coe_apply hKL ξ₂ s a u
  rw [← K.feature_def s a u, ← h1, ← h2, h]

private lemma eq_of_commutant_factorization_eq [CompleteSpace H] {L : KernelSet X A H}
    {B₁ B₂ : L.rkhs →L[ℂ] L.rkhs}
    (hB₁ : B₁ ∈ L.rep.toNonUnitalStarAlgHom.commutant)
    (hB₂ : B₂ ∈ L.rep.toNonUnitalStarAlgHom.commutant)
    (hfac : ∀ s t a,
      (L.factorV s)† ∘L (L.rep a ∘L (B₁ ∘L L.factorV t)) =
      (L.factorV s)† ∘L (L.rep a ∘L (B₂ ∘L L.factorV t))) :
    B₁ = B₂ := by
  have hcomm₁ : ∀ a : A, B₁ * L.rep a = L.rep a * B₁ :=
    NonUnitalStarAlgHom.mem_commutant_iff.mp hB₁
  have hcomm₂ : ∀ a : A, B₂ * L.rep a = L.rep a * B₂ :=
    NonUnitalStarAlgHom.mem_commutant_iff.mp hB₂
  have hgen : ∀ (s t : X) (a b : A) (u v : H),
      ⟪L.feature s a u, B₁ (L.feature t b v)⟫_ℂ = ⟪L.feature s a u, B₂ (L.feature t b v)⟫_ℂ := by
    intro s t a b u v
    have hstep (B : L.rkhs →L[ℂ] L.rkhs) (hcomm : ∀ c : A, B * L.rep c = L.rep c * B) :
        ⟪L.feature s a u, B (L.feature t b v)⟫_ℂ =
          ⟪u, ((L.factorV s)† ∘L (L.rep (star a * b) ∘L (B ∘L L.factorV t))) v⟫_ℂ := by
      have hcomm_apply : B (L.rep b (L.factorV t v)) = L.rep b (B (L.factorV t v)) :=
        DFunLike.congr_fun (hcomm b) (L.factorV t v)
      rw [← L.rep_apply_factorV a s u, ← L.rep_apply_factorV b t v, hcomm_apply]
      calc ⟪L.rep a (L.factorV s u), L.rep b (B (L.factorV t v))⟫_ℂ
          = ⟪L.factorV s u, ((L.rep a)†) (L.rep b (B (L.factorV t v)))⟫_ℂ := by
              rw [← ContinuousLinearMap.adjoint_inner_right]
        _ = ⟪L.factorV s u, L.rep (star a) (L.rep b (B (L.factorV t v)))⟫_ℂ := by
              rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]
        _ = ⟪L.factorV s u, L.rep (star a * b) (B (L.factorV t v))⟫_ℂ := by
              rw [map_mul]
              rfl
        _ = ⟪u, ((L.factorV s)†) (L.rep (star a * b) (B (L.factorV t v)))⟫_ℂ := by
              rw [← ContinuousLinearMap.adjoint_inner_right]
        _ = ⟪u, ((L.factorV s)† ∘L (L.rep (star a * b) ∘L (B ∘L L.factorV t))) v⟫_ℂ := rfl
    rw [hstep B₁ hcomm₁, hstep B₂ hcomm₂, hfac s t (star a * b)]
  refine ContinuousLinearMap.ext fun η ↦ ?_
  refine eq_of_inner_kernelFeature_eq L.isGeneralizedPD fun s a u ↦ ?_
  refine L.denseRange_featureCombination.induction_on η
    (isClosed_eq (continuous_const.inner B₁.continuous) (continuous_const.inner B₂.continuous))
    fun f ↦ ?_
  induction f using Finsupp.induction with
  | zero => simp
  | single_add p z g hp hg ih =>
    simp only [map_add, map_smul, Finsupp.linearCombination_single, inner_add_right,
      inner_smul_right, ih]
    rw [← feature_def, hgen s p.1 a p.2.1 u p.2.2]

private lemma isGeneralizedPD_of_commutant_contraction [CompleteSpace H]
    {L : KernelSet X A H} {B : L.rkhs →L[ℂ] L.rkhs}
    (hB_le_one : B ≤ 1)
    (hB_comm : B ∈ L.rep.toNonUnitalStarAlgHom.commutant)
    {K : KernelSet X A H}
    (hK : ∀ s t a, K s t a = (L.factorV s)† ∘L (L.rep a ∘L (B ∘L L.factorV t))) :
    K ≤ L := by
  have h1B_nonneg : 0 ≤ (1 : L.rkhs →L[ℂ] L.rkhs) - B := sub_nonneg.mpr hB_le_one
  let C : L.rkhs →L[ℂ] L.rkhs := CFC.sqrt ((1 : L.rkhs →L[ℂ] L.rkhs) - B)
  have hC_nonneg : 0 ≤ C := CFC.sqrt_nonneg _
  have hC_sa : IsSelfAdjoint C :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hC_nonneg).isSelfAdjoint
  have hC_sq : C * C = 1 - B := CFC.sqrt_mul_sqrt_self (1 - B) h1B_nonneg
  have hB_comm' : ∀ a : A, B * L.rep a = L.rep a * B :=
    NonUnitalStarAlgHom.mem_commutant_iff.mp hB_comm
  have hC_comm : ∀ a : A, Commute C (L.rep a) := by
    intro a
    have h1B_comm : Commute ((1 : L.rkhs →L[ℂ] L.rkhs) - B) (L.rep a) := by
      change (1 - B) * L.rep a = L.rep a * (1 - B)
      rw [sub_mul, mul_sub, one_mul, mul_one, hB_comm' a]
    have hsqrt_cfc : C = cfc (NNReal.sqrt) ((1 : L.rkhs →L[ℂ] L.rkhs) - B) :=
      CFC.sqrt_eq_cfc
    rw [hsqrt_cfc]
    exact h1B_comm.cfc_nnreal NNReal.sqrt
  rw [le_iff, isGeneralizedPD_iff]
  intro N s a u
  let ξ : L.rkhs := ∑ i : Fin N, L.rep (a i) (C (L.factorV (s i) (u i)))
  have hquad : (∑ i : Fin N, ∑ j : Fin N,
        ⟪u i, (L.toLinearKernel - K.toLinearKernel) (s i) (s j) (star (a i) * a j) (u j)⟫_ℂ) =
      ⟪ξ, ξ⟫_ℂ := by
    have hterm (i j : Fin N) :
        ⟪u i, (L.toLinearKernel - K.toLinearKernel) (s i) (s j) (star (a i) * a j) (u j)⟫_ℂ =
          ⟪L.rep (a i) (C (L.factorV (s i) (u i))),
            L.rep (a j) (C (L.factorV (s j) (u j)))⟫_ℂ := by
      have hdiff : (L.toLinearKernel - K.toLinearKernel) (s i) (s j) (star (a i) * a j) =
          (L.factorV (s i))† ∘L (L.rep (star (a i) * a j) ∘L ((1 - B) ∘L L.factorV (s j))) := by
        simp only [Pi.sub_apply, LinearMap.sub_apply, toLinearKernel_def,
          ContinuousLinearMap.coe_coe, hK, ← L.factorV_adjoint_comp_rep_comp_factorV]
        ext v
        simp
      have h1B_apply : ((1 - B) (L.factorV (s j) (u j))) = C (C (L.factorV (s j) (u j))) :=
        (DFunLike.congr_fun hC_sq (L.factorV (s j) (u j))).symm
      have hcomm_j : C (L.rep (a j) (C (L.factorV (s j) (u j)))) =
          L.rep (a j) (C (C (L.factorV (s j) (u j)))) :=
        DFunLike.congr_fun (hC_comm (a j)) (C (L.factorV (s j) (u j)))
      have hcomm_i : L.rep (a i) (C (L.factorV (s i) (u i))) =
          C (L.rep (a i) (L.factorV (s i) (u i))) :=
        (DFunLike.congr_fun (hC_comm (a i)) (L.factorV (s i) (u i))).symm
      have hC_adj : C† = C := by
        rw [← ContinuousLinearMap.star_eq_adjoint]
        exact hC_sa.star_eq
      have hrep_mul : L.rep (star (a i) * a j) (C (C (L.factorV (s j) (u j)))) =
          ((L.rep (a i))†) (L.rep (a j) (C (C (L.factorV (s j) (u j))))) := by
        rw [map_mul, map_star, ContinuousLinearMap.star_eq_adjoint]
        rfl
      calc ⟪u i, (L.toLinearKernel - K.toLinearKernel) (s i) (s j)
              (star (a i) * a j) (u j)⟫_ℂ
          = ⟪L.factorV (s i) (u i),
              L.rep (star (a i) * a j) ((1 - B) (L.factorV (s j) (u j)))⟫_ℂ := by
              rw [hdiff, comp_apply, comp_apply, comp_apply,
                ContinuousLinearMap.adjoint_inner_right]
        _ = ⟪L.factorV (s i) (u i),
              ((L.rep (a i))†) (L.rep (a j) (C (C (L.factorV (s j) (u j)))))⟫_ℂ := by
              rw [h1B_apply, hrep_mul]
        _ = ⟪L.rep (a i) (L.factorV (s i) (u i)),
              C (L.rep (a j) (C (L.factorV (s j) (u j))))⟫_ℂ := by
              rw [ContinuousLinearMap.adjoint_inner_right, ← hcomm_j]
        _ = ⟪(C†) (L.rep (a i) (L.factorV (s i) (u i))),
              L.rep (a j) (C (L.factorV (s j) (u j)))⟫_ℂ := by
              rw [← ContinuousLinearMap.adjoint_inner_left]
        _ = ⟪L.rep (a i) (C (L.factorV (s i) (u i))),
              L.rep (a j) (C (L.factorV (s j) (u j)))⟫_ℂ := by
              rw [hC_adj, ← hcomm_i]
    simp_rw [hterm]
    simp only [ξ, sum_inner, inner_sum]
    exact Finset.sum_comm
  rw [hquad]
  have hinner : ⟪ξ, ξ⟫_ℂ = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [hinner]
  exact Complex.zero_le_real.mpr (sq_nonneg _)

/-- **Definition 5**: the canonical operator-valued Radon--Nikodym derivative
$dK/dL = S^\dagger S \in \pi_L(\mathfrak{A})'$ on $H_{\tilde{L}}$ for $K \le L$. -/
def radonNikodymDeriv {K L : KernelSet X A H} (hKL : K ≤ L) :
    L.rkhs →L[ℂ] L.rkhs :=
  dominationInclusion hKL ∘L dominationIntertwiner hKL

/-- Definitional unfolding of `radonNikodymDeriv`. -/
theorem radonNikodymDeriv_def {K L : KernelSet X A H} (hKL : K ≤ L) :
    radonNikodymDeriv hKL = (dominationIntertwiner hKL)† ∘L dominationIntertwiner hKL := by
  rfl

/-- `radonNikodymDeriv hKL` is positive (`0 ≤ dK/dL`). -/
theorem radonNikodymDeriv_nonneg {K L : KernelSet X A H} (hKL : K ≤ L) :
    0 ≤ radonNikodymDeriv hKL := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, radonNikodymDeriv_def]
  exact ContinuousLinearMap.isPositive_adjoint_comp_self (dominationIntertwiner hKL)

/-- `radonNikodymDeriv hKL` is contractive (`dK/dL ≤ 1`). -/
theorem radonNikodymDeriv_le_one {K L : KernelSet X A H} (hKL : K ≤ L) :
    radonNikodymDeriv hKL ≤ 1 := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff']
  refine ⟨?_, fun η ↦ ?_⟩
  · have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp (radonNikodymDeriv_nonneg hKL)
    exact (IsSelfAdjoint.one (R := L.rkhs →L[ℂ] L.rkhs)).sub hpos.isSelfAdjoint
  · have h1η : (1 : L.rkhs →L[ℂ] L.rkhs) η = η := rfl
    have hinner : ⟪(1 - radonNikodymDeriv hKL) η, η⟫_ℂ =
        ((‖η‖ ^ 2 - ‖dominationIntertwiner hKL η‖ ^ 2 : ℝ) : ℂ) := by
      rw [sub_apply, h1η, inner_sub_left, radonNikodymDeriv_def,
        comp_apply, ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K,
        inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    rw [hinner]
    refine Complex.zero_le_real.mpr ?_
    have hnorm := norm_dominationIntertwiner_apply_le hKL η
    have hsq : ‖dominationIntertwiner hKL η‖ ^ 2 ≤ ‖η‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm
    linarith

/-- `radonNikodymDeriv hKL` lies in the commutant `\pi_L(\mathfrak{A})'`. -/
theorem radonNikodymDeriv_mem_commutant {K L : KernelSet X A H} (hKL : K ≤ L) :
    radonNikodymDeriv hKL ∈ L.rep.toNonUnitalStarAlgHom.commutant := by
  rw [NonUnitalStarAlgHom.mem_commutant_iff]
  intro a
  change (dominationInclusion hKL ∘L dominationIntertwiner hKL) ∘L L.rep a =
    L.rep a ∘L (dominationInclusion hKL ∘L dominationIntertwiner hKL)
  rw [ContinuousLinearMap.comp_assoc, dominationIntertwiner_comp_rep hKL a,
    ← ContinuousLinearMap.comp_assoc, ← rep_comp_dominationInclusion hKL a,
    ContinuousLinearMap.comp_assoc]

/-- Factorization identity `\eqref{eq:7}` for `radonNikodymDeriv hKL`. -/
@[simp]
theorem factorV_adjoint_comp_rep_comp_radonNikodymDeriv [CompleteSpace H]
    {K L : KernelSet X A H} (hKL : K ≤ L) (s t : X) (a : A) :
    (L.factorV s)† ∘L (L.rep a ∘L (radonNikodymDeriv hKL ∘L L.factorV t)) = K s t a := by
  ext v
  refine ext_inner_left ℂ fun u ↦ ?_
  have h1 : (L.rep a ∘L dominationInclusion hKL) = dominationInclusion hKL ∘L K.rep a :=
    rep_comp_dominationInclusion hKL a
  have hS_t : dominationIntertwiner hKL (L.factorV t v) = K.factorV t v :=
    DFunLike.congr_fun (dominationIntertwiner_comp_factorV hKL t) v
  have hS_s : dominationIntertwiner hKL (L.factorV s u) = K.factorV s u :=
    DFunLike.congr_fun (dominationIntertwiner_comp_factorV hKL s) u
  have hrep_in : L.rep a (dominationInclusion hKL (K.factorV t v)) =
      dominationInclusion hKL (K.rep a (K.factorV t v)) :=
    DFunLike.congr_fun h1 (K.factorV t v)
  have hfacK : ((K.factorV s)†) (K.rep a (K.factorV t v)) = K s t a v :=
    DFunLike.congr_fun (K.factorV_adjoint_comp_rep_comp_factorV s t a) v
  calc ⟪u, ((L.factorV s)† ∘L (L.rep a ∘L (radonNikodymDeriv hKL ∘L L.factorV t))) v⟫_ℂ
      = ⟪L.factorV s u,
          L.rep a (dominationInclusion hKL (dominationIntertwiner hKL (L.factorV t v)))⟫_ℂ := by
          simp only [radonNikodymDeriv, comp_apply, ContinuousLinearMap.adjoint_inner_right]
    _ = ⟪L.factorV s u, L.rep a (dominationInclusion hKL (K.factorV t v))⟫_ℂ := by
          rw [hS_t]
    _ = ⟪L.factorV s u, dominationInclusion hKL (K.rep a (K.factorV t v))⟫_ℂ := by
          rw [hrep_in]
    _ = ⟪dominationIntertwiner hKL (L.factorV s u), K.rep a (K.factorV t v)⟫_ℂ := by
          rw [dominationInclusion_def, ContinuousLinearMap.adjoint_inner_right]
    _ = ⟪K.factorV s u, K.rep a (K.factorV t v)⟫_ℂ := by
          rw [hS_s]
    _ = ⟪u, ((K.factorV s)†) (K.rep a (K.factorV t v))⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right]
    _ = ⟪u, K s t a v⟫_ℂ := by
          rw [hfacK]

/-- **Theorem 4 (`\label{thm:4}`, `\eqref{eq:7}`)**: $K \le L$ in $\mathcal{M}$ if and only if
there exists a positive contraction $A \in \pi_L(\mathfrak{A})'$ on $H_{\tilde{L}}$ such that
$K(s, t)(a) = V_L(s)^* \pi_L(a) A V_L(t)$ for all $s, t \in X$ and $a \in \mathfrak{A}$. -/
theorem le_iff_exists_commutant_op [CompleteSpace H] {K L : KernelSet X A H} :
    K ≤ L ↔
      ∃ B : L.rkhs →L[ℂ] L.rkhs,
        0 ≤ B ∧ B ≤ 1 ∧ B ∈ L.rep.toNonUnitalStarAlgHom.commutant ∧
          ∀ s t a, K s t a = (L.factorV s)† ∘L (L.rep a ∘L (B ∘L L.factorV t)) := by
  constructor
  · intro hKL
    refine ⟨radonNikodymDeriv hKL, radonNikodymDeriv_nonneg hKL, radonNikodymDeriv_le_one hKL,
      radonNikodymDeriv_mem_commutant hKL, fun s t a ↦ ?_⟩
    exact (factorV_adjoint_comp_rep_comp_radonNikodymDeriv hKL s t a).symm
  · rintro ⟨B, _, hB1, hBcomm, hfac⟩
    exact isGeneralizedPD_of_commutant_contraction hB1 hBcomm hfac

/-- Uniqueness refinement of Theorem 4: when $K \le L$, the commutant operator $A$ in
`\eqref{eq:7}` is strictly unique and equals `radonNikodymDeriv hKL`. -/
theorem existsUnique_commutant_op_of_le [CompleteSpace H] {K L : KernelSet X A H} (hKL : K ≤ L) :
    ∃! B : L.rkhs →L[ℂ] L.rkhs,
      0 ≤ B ∧ B ≤ 1 ∧ B ∈ L.rep.toNonUnitalStarAlgHom.commutant ∧
        ∀ s t a, K s t a = (L.factorV s)† ∘L (L.rep a ∘L (B ∘L L.factorV t)) := by
  refine ⟨radonNikodymDeriv hKL,
    ⟨radonNikodymDeriv_nonneg hKL, radonNikodymDeriv_le_one hKL,
      radonNikodymDeriv_mem_commutant hKL,
      fun s t a ↦ (factorV_adjoint_comp_rep_comp_radonNikodymDeriv hKL s t a).symm⟩, ?_⟩
  rintro B ⟨_, _, hBcomm, hfac⟩
  refine eq_of_commutant_factorization_eq hBcomm (radonNikodymDeriv_mem_commutant hKL)
    fun s t a ↦ ?_
  rw [← hfac s t a, factorV_adjoint_comp_rep_comp_radonNikodymDeriv hKL s t a]

end DominationTheorem

/-! ### Definition 5: Uniqueness and functoriality of `radonNikodymDeriv` -/

section RadonNikodymAPI

/-- Any operator in `\pi_L(\mathfrak{A})'` realizing `\eqref{eq:7}` equals
`radonNikodymDeriv hKL`. -/
theorem eq_radonNikodymDeriv_of_eq [CompleteSpace H] {K L : KernelSet X A H} (hKL : K ≤ L)
    {B : L.rkhs →L[ℂ] L.rkhs} (hBcomm : B ∈ L.rep.toNonUnitalStarAlgHom.commutant)
    (hfac : ∀ s t a, (L.factorV s)† ∘L (L.rep a ∘L (B ∘L L.factorV t)) = K s t a) :
    B = radonNikodymDeriv hKL := by
  refine eq_of_commutant_factorization_eq hBcomm (radonNikodymDeriv_mem_commutant hKL)
    fun s t a ↦ ?_
  rw [hfac s t a, factorV_adjoint_comp_rep_comp_radonNikodymDeriv hKL s t a]

/-- Characterization of `radonNikodymDeriv hKL` as the unique commutant operator realizing
`\eqref{eq:7}`. -/
theorem eq_radonNikodymDeriv_iff [CompleteSpace H] {K L : KernelSet X A H} (hKL : K ≤ L)
    {B : L.rkhs →L[ℂ] L.rkhs} :
    B = radonNikodymDeriv hKL ↔
      B ∈ L.rep.toNonUnitalStarAlgHom.commutant ∧
        ∀ s t a, (L.factorV s)† ∘L (L.rep a ∘L (B ∘L L.factorV t)) = K s t a := by
  constructor
  · rintro rfl
    exact ⟨radonNikodymDeriv_mem_commutant hKL,
      factorV_adjoint_comp_rep_comp_radonNikodymDeriv hKL⟩
  · rintro ⟨hBcomm, hfac⟩
    exact eq_radonNikodymDeriv_of_eq hKL hBcomm hfac

/-- The positive square root $T = (dK/dL)^{1/2}$ from `gpd.tex` line 368 satisfies $T^2 = dK/dL$
and lies in the commutant $\pi_L(\mathfrak{A})'$. -/
theorem sqrt_radonNikodymDeriv_sq {K L : KernelSet X A H} (hKL : K ≤ L) :
    CFC.sqrt (radonNikodymDeriv hKL) * CFC.sqrt (radonNikodymDeriv hKL) =
      radonNikodymDeriv hKL :=
  CFC.sqrt_mul_sqrt_self (radonNikodymDeriv hKL) (radonNikodymDeriv_nonneg hKL)

/-- The positive square root `(dK/dL)^{1/2}` lies in `\pi_L(\mathfrak{A})'`. -/
theorem sqrt_radonNikodymDeriv_mem_commutant {K L : KernelSet X A H} (hKL : K ≤ L) :
    CFC.sqrt (radonNikodymDeriv hKL) ∈ L.rep.toNonUnitalStarAlgHom.commutant := by
  rw [NonUnitalStarAlgHom.mem_commutant_iff]
  intro a
  have hcomm : Commute (radonNikodymDeriv hKL) (L.rep a) :=
    NonUnitalStarAlgHom.mem_commutant_iff.mp (radonNikodymDeriv_mem_commutant hKL) a
  have hsqrt : CFC.sqrt (radonNikodymDeriv hKL) = cfc NNReal.sqrt (radonNikodymDeriv hKL) :=
    CFC.sqrt_eq_cfc
  rw [hsqrt]
  exact hcomm.cfc_nnreal NNReal.sqrt

/-- Self-derivative: `dL/dL = 1`. -/
@[simp]
theorem radonNikodymDeriv_self [CompleteSpace H] (L : KernelSet X A H) :
    radonNikodymDeriv (le_refl L) = 1 := by
  symm
  refine eq_radonNikodymDeriv_of_eq (le_refl L) ?_ fun s t a ↦ ?_
  · rw [NonUnitalStarAlgHom.mem_commutant_iff]
    intro a
    simp
  · ext v
    have hfac := DFunLike.congr_fun (L.factorV_adjoint_comp_rep_comp_factorV s t a) v
    have h1 : (1 : L.rkhs →L[ℂ] L.rkhs) (L.factorV t v) = L.factorV t v := rfl
    simpa only [comp_apply, h1] using hfac

/-- Zero derivative: `d0/dL = 0`. -/
@[simp]
theorem radonNikodymDeriv_zero [CompleteSpace H] (L : KernelSet X A H) :
    radonNikodymDeriv (zero_le L) = 0 := by
  symm
  refine eq_radonNikodymDeriv_of_eq (zero_le L) ?_ fun s t a ↦ ?_
  · rw [NonUnitalStarAlgHom.mem_commutant_iff]
    intro a
    simp
  · simp

/-- Scalar homogeneity: for `c ≤ 1`, `d(c • L)/dL = (c : ℂ) • 1`. -/
@[simp]
theorem radonNikodymDeriv_smul_self [CompleteSpace H] {c : ℝ≥0} (hc : c ≤ 1)
    (L : KernelSet X A H) :
    radonNikodymDeriv (smul_le_self hc L) = ((c : ℝ) : ℂ) • (1 : L.rkhs →L[ℂ] L.rkhs) := by
  symm
  refine eq_radonNikodymDeriv_of_eq (smul_le_self hc L) ?_ fun s t a ↦ ?_
  · rw [NonUnitalStarAlgHom.mem_commutant_iff]
    intro a
    simp
  · ext v
    have hfac := DFunLike.congr_fun (L.factorV_adjoint_comp_rep_comp_factorV s t a) v
    have h1 : (1 : L.rkhs →L[ℂ] L.rkhs) (L.factorV t v) = L.factorV t v := rfl
    simp only [comp_apply, smul_apply, h1, map_smul, nnreal_smul_apply]
    rw [← Complex.coe_smul, ← hfac]
    rfl

/-- Scalar homogeneity for general dominated kernels: if `K ≤ L` and `c ≤ 1`, then
`d(c • K)/dL = (c : ℂ) • dK/dL`. -/
theorem radonNikodymDeriv_smul [CompleteSpace H] {c : ℝ≥0} (hc : c ≤ 1)
    {K L : KernelSet X A H} (hKL : K ≤ L) :
    radonNikodymDeriv (smul_le_of_le_one hc hKL) = ((c : ℝ) : ℂ) • radonNikodymDeriv hKL := by
  symm
  refine eq_radonNikodymDeriv_of_eq (smul_le_of_le_one hc hKL) ?_ fun s t a ↦ ?_
  · rw [NonUnitalStarAlgHom.mem_commutant_iff]
    intro a
    have hcomm := NonUnitalStarAlgHom.mem_commutant_iff.mp (radonNikodymDeriv_mem_commutant hKL) a
    rw [smul_mul_assoc, mul_smul_comm, hcomm]
  · ext v
    have hfac := DFunLike.congr_fun
      (factorV_adjoint_comp_rep_comp_radonNikodymDeriv hKL s t a) v
    simp only [comp_apply, smul_apply, map_smul, nnreal_smul_apply]
    rw [← Complex.coe_smul, ← hfac]
    rfl

/-- Additivity of the Radon--Nikodym derivative: for `K₁ + K₂ ≤ L`,
`d(K₁ + K₂)/dL = dK₁/dL + dK₂/dL`. -/
theorem radonNikodymDeriv_add [CompleteSpace H] {K₁ K₂ L : KernelSet X A H}
    (h12 : K₁ + K₂ ≤ L) :
    radonNikodymDeriv h12 =
      radonNikodymDeriv ((le_add_of_nonneg_right (zero_le K₂)).trans h12) +
      radonNikodymDeriv ((le_add_of_nonneg_left (zero_le K₁)).trans h12) := by
  have h1 : K₁ ≤ L := (le_add_of_nonneg_right (zero_le K₂)).trans h12
  have h2 : K₂ ≤ L := (le_add_of_nonneg_left (zero_le K₁)).trans h12
  symm
  refine eq_radonNikodymDeriv_of_eq h12 ?_ fun s t a ↦ ?_
  · rw [NonUnitalStarAlgHom.mem_commutant_iff]
    intro a
    have hc1 := NonUnitalStarAlgHom.mem_commutant_iff.mp (radonNikodymDeriv_mem_commutant h1) a
    have hc2 := NonUnitalStarAlgHom.mem_commutant_iff.mp (radonNikodymDeriv_mem_commutant h2) a
    rw [add_mul, mul_add, hc1, hc2]
  · ext v
    have hf1 := DFunLike.congr_fun
      (factorV_adjoint_comp_rep_comp_radonNikodymDeriv h1 s t a) v
    have hf2 := DFunLike.congr_fun
      (factorV_adjoint_comp_rep_comp_radonNikodymDeriv h2 s t a) v
    simp only [comp_apply] at hf1 hf2
    simp only [comp_apply, _root_.add_apply, map_add, KernelSet.add_apply]
    exact congrArg₂ (· + ·) hf1 hf2

/-- Monotonicity of the Radon--Nikodym derivative: if `K₁ ≤ K₂ ≤ L`, then
`dK₁/dL ≤ dK₂/dL`. -/
theorem radonNikodymDeriv_mono [CompleteSpace H] {K₁ K₂ L : KernelSet X A H}
    (h12 : K₁ ≤ K₂) (h2L : K₂ ≤ L) :
    radonNikodymDeriv (h12.trans h2L) ≤ radonNikodymDeriv h2L := by
  obtain ⟨M, rfl⟩ := le_iff_exists_add.mp h12
  have hadd := radonNikodymDeriv_add h2L
  have hM : 0 ≤ radonNikodymDeriv ((le_add_of_nonneg_left (zero_le K₁)).trans h2L) :=
    radonNikodymDeriv_nonneg _
  rw [hadd]
  exact le_add_of_nonneg_right hM

end RadonNikodymAPI

end KernelSet

end Papers.arxiv_2505_21037

end
