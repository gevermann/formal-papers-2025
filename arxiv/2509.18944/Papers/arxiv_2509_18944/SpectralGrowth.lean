module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nadya Nabahi, Vladimir Shpilrain, "Easy estimates of Lyapunov exponents for random products of
matrices", arXiv:2509.18944v5 (2026-07-28), https://arxiv.org/abs/2509.18944. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.PerronReducible

import PaperLib.LinearAlgebra.Eigenspace.Fitting
import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Spectral Decomposition and Asymptotic Matrix Power Growth (`arXiv:2509.18944v5`)

This module develops the deterministic linear-algebraic and Perron–Frobenius power-growth machinery
underlying the expectation-matrix analysis of random matrix products in Nabahi and Shpilrain
(`arXiv:2509.18944v5`):

1. **Eigenvalue predicates (distinct real, largest positive, simple dominant)**:
   predicates `HasDistinctRealEigenvalues`, `IsLargestPosEigenvalue`, and
   `IsSimpleDominantEigenvalue` on `Matrix ι ι ℝ`, characterized via factorization of `M.charpoly`
   and complex root-modulus bounds, together with explicit `2 × 2` characteristic-polynomial and
   positive-discriminant criteria.
2. **Primary spectral idempotent decomposition**: via Bézout primary spectral projections
   (`Module.End.primarySpectralProj`) and Cayley–Hamilton, any matrix `M` satisfying
   `HasDistinctRealEigenvalues M` admits nonzero pairwise-orthogonal idempotents `E r` summing to
   `1` such that `M ^ n = ∑ r ∈ s, r ^ n • E r` for all `n : ℕ`, while matrices with a simple
   dominant eigenvalue admit a complex primary spectral decomposition with rank-`1`-multiplicity
   dominant term and subcritical remainder.
3. **Perron–Frobenius spectral dominance**: for an entrywise nonnegative real matrix `M` on a
   nonempty finite index type, any `μ` satisfying `IsLargestPosEigenvalue M μ` equals
   `Matrix.perronRoot M` and dominates `|r|` for every real root `r` of `M.charpoly`.
4. **Asymptotic matrix-power bounds (`O` and `Θ`)**: uniform entrywise-maximum upper bounds
   `|(M ^ n) i j| ≤ c₂ * (Matrix.perronRoot M + ε) ^ n` via Gelfand's formula,
   `|(M ^ n) i j| ≤ c₂ * μ ^ n` under `IsSimpleDominantEigenvalue M μ`, and two-sided `Θ(μ^n)`
   bounds under distinct real eigenvalues (`|r| ≤ μ`), under nonnegativity with simple dominant or
   distinct real eigenvalues, and unconditionally for strictly positive matrices.

## Main declarations

* `Papers.arxiv_2509_18944.HasDistinctRealEigenvalues`,
  `Papers.arxiv_2509_18944.hasDistinctRealEigenvalues_def`,
  `Papers.arxiv_2509_18944.hasDistinctRealEigenvalues_iff`,
  `Papers.arxiv_2509_18944.hasDistinctRealEigenvalues_iff_exists_finset`.
* `Papers.arxiv_2509_18944.charpoly_fin_two`,
  `Papers.arxiv_2509_18944.hasDistinctRealEigenvalues_fin_two_of_disc_pos`.
* `Papers.arxiv_2509_18944.IsLargestPosEigenvalue`,
  `Papers.arxiv_2509_18944.isLargestPosEigenvalue_def`,
  `Papers.arxiv_2509_18944.isLargestPosEigenvalue_iff`.
* `Papers.arxiv_2509_18944.IsSimpleDominantEigenvalue`,
  `Papers.arxiv_2509_18944.isSimpleDominantEigenvalue_def`,
  `Papers.arxiv_2509_18944.isSimpleDominantEigenvalue_iff`,
  `Papers.arxiv_2509_18944.IsSimpleDominantEigenvalue.isLargestPosEigenvalue`,
  `Papers.arxiv_2509_18944.hasDistinctRealEigenvalues_unique_largest_implies_simple_dominant`.
* `Papers.arxiv_2509_18944.exists_spectral_decomp_of_hasDistinctRealEigenvalues`.
* `Papers.arxiv_2509_18944.abs_root_le_of_nonneg_of_isLargestPosEigenvalue`.
* `Papers.arxiv_2509_18944.pow_entryMax_le_const_mul_perronRoot_add_eps`,
  `Papers.arxiv_2509_18944.pow_entryMax_O_of_simple_dominant`,
  `Papers.arxiv_2509_18944.pow_entryMax_theta_of_nonneg_of_simple_dominant`,
  `Papers.arxiv_2509_18944.pow_entryMax_theta_of_hasDistinctRealEigenvalues`,
  `Papers.arxiv_2509_18944.pow_entryMax_theta_of_nonneg`,
  `Papers.arxiv_2509_18944.pow_entryMax_theta_of_pos`.

## Source correspondence

* `Lyapunov_exp.tex` (`arXiv:2509.18944v5`, 2026-07-28):
  * `Proposition 1` (`\label{thm1}`, L80-92; `\label{cut}`, L211-227): linear-recurrence /
    expectation-matrix power decomposition, `Θ(μ^n)` asymptotic growth of the largest entry of
    `M ^ n` under nonnegative simple-dominant and distinct-real regimes, `O(μ^n)` and subcritical
    `(perronRoot M + ε)^n` upper bounds, plus the strictly positive Perron–Frobenius regime noted
    immediately after `\label{thm1}`.
-/

public section

open scoped Matrix NNReal ENNReal Topology
open Filter Polynomial

namespace Papers.arxiv_2509_18944

/-! ### 1. Distinct real eigenvalues and largest positive eigenvalue predicates -/

section EigenvaluePredicates

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real square matrix `M` has distinct real eigenvalues if its characteristic polynomial splits
into linear factors over `ℝ` and is separable (has no repeated roots). -/
@[expose] def HasDistinctRealEigenvalues (M : Matrix ι ι ℝ) : Prop :=
  M.charpoly.Splits ∧ M.charpoly.Separable

/-- Explicit unfolding of `HasDistinctRealEigenvalues`. -/
theorem hasDistinctRealEigenvalues_def (M : Matrix ι ι ℝ) :
    HasDistinctRealEigenvalues M = (M.charpoly.Splits ∧ M.charpoly.Separable) := rfl

/-- Characterization of `HasDistinctRealEigenvalues M` as splitting and separable characteristic
polynomial. -/
theorem hasDistinctRealEigenvalues_iff {M : Matrix ι ι ℝ} :
    HasDistinctRealEigenvalues M ↔ M.charpoly.Splits ∧ M.charpoly.Separable := Iff.rfl

/-- `M : Matrix ι ι ℝ` has distinct real eigenvalues if and only if its characteristic polynomial
factors as `∏ r ∈ s, (X - C r)` over a finite set `s : Finset ℝ` of cardinality
`Fintype.card ι`. -/
theorem hasDistinctRealEigenvalues_iff_exists_finset {M : Matrix ι ι ℝ} :
    HasDistinctRealEigenvalues M ↔
      ∃ s : Finset ℝ, s.card = Fintype.card ι ∧
        M.charpoly = ∏ r ∈ s, (Polynomial.X - Polynomial.C r) := by
  constructor
  · rintro ⟨hsplit, hsep⟩
    have hnodup : M.charpoly.roots.Nodup := Polynomial.nodup_roots hsep
    refine ⟨M.charpoly.roots.toFinset, ?_, ?_⟩
    · rw [Multiset.toFinset_card_of_nodup hnodup, ← hsplit.natDegree_eq_card_roots,
        Matrix.charpoly_natDegree_eq_dim]
    · conv_lhs => rw [hsplit.eq_prod_roots_of_monic M.charpoly_monic]
      rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
        Multiset.dedup_eq_self.mpr hnodup]
  · rintro ⟨s, _, hprod⟩
    rw [hasDistinctRealEigenvalues_iff, hprod]
    exact ⟨Polynomial.Splits.prod fun r _ ↦ Polynomial.Splits.X_sub_C r,
      Polynomial.separable_prod_X_sub_C_iff'.mpr fun _ _ _ _ h ↦ h⟩

/-- A real number `μ` is the largest positive eigenvalue of `M` if `0 < μ`, `μ` is a root of
`M.charpoly`, and every real root of `M.charpoly` is at most `μ`. -/
@[expose] def IsLargestPosEigenvalue (M : Matrix ι ι ℝ) (μ : ℝ) : Prop :=
  0 < μ ∧ M.charpoly.IsRoot μ ∧ ∀ r : ℝ, M.charpoly.IsRoot r → r ≤ μ

/-- Explicit unfolding of `IsLargestPosEigenvalue`. -/
theorem isLargestPosEigenvalue_def (M : Matrix ι ι ℝ) (μ : ℝ) :
    IsLargestPosEigenvalue M μ =
      (0 < μ ∧ M.charpoly.IsRoot μ ∧ ∀ r : ℝ, M.charpoly.IsRoot r → r ≤ μ) := rfl

/-- Equivalent propositional characterization of `IsLargestPosEigenvalue M μ`. -/
theorem isLargestPosEigenvalue_iff {M : Matrix ι ι ℝ} {μ : ℝ} :
    IsLargestPosEigenvalue M μ ↔
      0 < μ ∧ M.charpoly.IsRoot μ ∧ ∀ r : ℝ, M.charpoly.IsRoot r → r ≤ μ := Iff.rfl

/-- A real number `μ` is a simple dominant eigenvalue of `M` if `0 < μ`, `μ` is a root of
`M.charpoly` of multiplicity `1`, and every other complex root `z ≠ (μ : ℂ)` of
`(M.map Complex.ofReal).charpoly` satisfies `‖z‖ < μ`. -/
@[expose] def IsSimpleDominantEigenvalue (M : Matrix ι ι ℝ) (μ : ℝ) : Prop :=
  0 < μ ∧ M.charpoly.rootMultiplicity μ = 1 ∧
    ∀ z : ℂ, (M.map Complex.ofReal).charpoly.IsRoot z → z ≠ (μ : ℂ) → ‖z‖ < μ

/-- Explicit unfolding of `IsSimpleDominantEigenvalue`. -/
theorem isSimpleDominantEigenvalue_def (M : Matrix ι ι ℝ) (μ : ℝ) :
    IsSimpleDominantEigenvalue M μ =
      (0 < μ ∧ M.charpoly.rootMultiplicity μ = 1 ∧
        ∀ z : ℂ, (M.map Complex.ofReal).charpoly.IsRoot z → z ≠ (μ : ℂ) → ‖z‖ < μ) := rfl

/-- Equivalent propositional characterization of `IsSimpleDominantEigenvalue M μ`. -/
theorem isSimpleDominantEigenvalue_iff {M : Matrix ι ι ℝ} {μ : ℝ} :
    IsSimpleDominantEigenvalue M μ ↔
      0 < μ ∧ M.charpoly.rootMultiplicity μ = 1 ∧
        ∀ z : ℂ, (M.map Complex.ofReal).charpoly.IsRoot z → z ≠ (μ : ℂ) → ‖z‖ < μ := Iff.rfl

private lemma charpoly_map_ofReal (M : Matrix ι ι ℝ) :
    (M.map Complex.ofReal).charpoly = M.charpoly.map Complex.ofRealHom :=
  Matrix.charpoly_map M Complex.ofRealHom

private lemma map_ofReal_pow (M : Matrix ι ι ℝ) (n : ℕ) :
    (M.map Complex.ofReal) ^ n = (M ^ n).map Complex.ofReal :=
  (Matrix.map_pow M Complex.ofRealHom n).symm

/-- Every simple dominant eigenvalue of `M` is in particular the largest positive eigenvalue of
`M`. -/
theorem IsSimpleDominantEigenvalue.isLargestPosEigenvalue {M : Matrix ι ι ℝ} {μ : ℝ}
    (hμ : IsSimpleDominantEigenvalue M μ) : IsLargestPosEigenvalue M μ := by
  obtain ⟨hμ_pos, hmult, hdom⟩ := hμ
  have hroot : M.charpoly.IsRoot μ := by
    rw [← Polynomial.rootMultiplicity_pos M.charpoly_monic.ne_zero, hmult]
    exact zero_lt_one
  refine ⟨hμ_pos, hroot, fun r hr ↦ ?_⟩
  by_cases heq : r = μ
  · exact heq.le
  · have hCroot : (M.map Complex.ofReal).charpoly.IsRoot (r : ℂ) := by
      rw [charpoly_map_ofReal]
      exact hr.map Complex.ofRealHom
    have hne : (r : ℂ) ≠ (μ : ℂ) := fun h ↦ heq (Complex.ofReal_injective h)
    have hlt := hdom (r : ℂ) hCroot hne
    rw [Complex.norm_real, Real.norm_eq_abs] at hlt
    exact (le_abs_self r).trans hlt.le

/-- If `M` has distinct real eigenvalues, `μ` is its largest positive eigenvalue, and every other
real eigenvalue `r ≠ μ` satisfies `|r| < μ`, then `μ` is a simple dominant eigenvalue of `M`. -/
theorem hasDistinctRealEigenvalues_unique_largest_implies_simple_dominant {M : Matrix ι ι ℝ}
    {μ : ℝ} (hM : HasDistinctRealEigenvalues M) (hμ : IsLargestPosEigenvalue M μ)
    (huniq : ∀ r : ℝ, M.charpoly.IsRoot r → r ≠ μ → |r| < μ) :
    IsSimpleDominantEigenvalue M μ := by
  obtain ⟨hsplit, hsep⟩ := hM
  obtain ⟨hμ_pos, hμ_root, _⟩ := hμ
  have hle1 : M.charpoly.rootMultiplicity μ ≤ 1 :=
    Polynomial.rootMultiplicity_le_one_of_separable hsep μ
  have hge1 : 1 ≤ M.charpoly.rootMultiplicity μ :=
    (Polynomial.rootMultiplicity_pos M.charpoly_monic.ne_zero).mpr hμ_root
  refine ⟨hμ_pos, le_antisymm hle1 hge1, fun z hz hzne ↦ ?_⟩
  obtain ⟨s, _, hchar⟩ := hasDistinctRealEigenvalues_iff_exists_finset.mp ⟨hsplit, hsep⟩
  have hCchar : (M.map Complex.ofReal).charpoly =
      ∏ r ∈ s, (Polynomial.X - Polynomial.C (r : ℂ)) := by
    rw [charpoly_map_ofReal, hchar, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rfl
  rw [Polynomial.IsRoot.def, hCchar, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨r, hrs, hr_eval⟩ := hz
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hr_eval
  subst hr_eval
  have hr_root : M.charpoly.IsRoot r := by
    rw [Polynomial.IsRoot.def, hchar, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    exact ⟨r, hrs, by simp⟩
  have hr_ne : r ≠ μ := fun h ↦ hzne (congrArg Complex.ofReal h)
  have hlt := huniq r hr_root hr_ne
  rwa [Complex.norm_real, Real.norm_eq_abs]

end General

section FinTwo

/-- Explicit formula for the characteristic polynomial of a `2 × 2` real matrix in terms of its
trace `M 0 0 + M 1 1` and determinant `M 0 0 * M 1 1 - M 0 1 * M 1 0`. -/
theorem charpoly_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.charpoly = Polynomial.X ^ 2 - Polynomial.C (M 0 0 + M 1 1) * Polynomial.X +
      Polynomial.C (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne _ _ _ h01,
    Matrix.charmatrix_apply_ne _ _ _ h01.symm, map_add, map_sub, map_mul]
  ring

/-- Any `2 × 2` real matrix with strictly positive discriminant
`(M 0 0 + M 1 1) ^ 2 - 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) > 0` has distinct real eigenvalues. -/
theorem hasDistinctRealEigenvalues_fin_two_of_disc_pos (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hdisc : 0 < (M 0 0 + M 1 1) ^ 2 - 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0)) :
    HasDistinctRealEigenvalues M := by
  set t := M 0 0 + M 1 1
  set d := M 0 0 * M 1 1 - M 0 1 * M 1 0
  set Δ := t ^ 2 - 4 * d
  have hsqrt_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hdisc
  have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hdisc.le
  set r₁ := (t + Real.sqrt Δ) / 2
  set r₂ := (t - Real.sqrt Δ) / 2
  have hr_ne : r₁ ≠ r₂ := by
    intro heq
    dsimp only [r₁, r₂] at heq
    linarith
  rw [hasDistinctRealEigenvalues_iff_exists_finset]
  refine ⟨{r₁, r₂}, ?_, ?_⟩
  · rw [Finset.card_pair hr_ne, Fintype.card_fin]
  · rw [Finset.prod_pair hr_ne, charpoly_fin_two]
    have hsum : r₁ + r₂ = t := by
      dsimp only [r₁, r₂]
      ring
    have hmul : r₁ * r₂ = d := by
      calc r₁ * r₂ = (t ^ 2 - Real.sqrt Δ ^ 2) / 4 := by dsimp only [r₁, r₂]; ring
        _ = (t ^ 2 - (t ^ 2 - 4 * d)) / 4 := by rw [hsq]
        _ = d := by ring
    change Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + Polynomial.C d =
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)
    rw [← hsum, ← hmul, map_add, map_mul]
    ring

end FinTwo

end EigenvaluePredicates

/-! ### 2. Spectral power decomposition for matrices with distinct real eigenvalues -/

section SpectralDecomp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma exists_mulVec_eq_smul_iff_isRoot_charpoly {M : Matrix ι ι ℝ} {r : ℝ} :
    (∃ v : ι → ℝ, v ≠ 0 ∧ M *ᵥ v = r • v) ↔ M.charpoly.IsRoot r := by
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  have hsub : (Matrix.scalar ι r - M) *ᵥ v = r • v - M *ᵥ v := by
    ext i
    simp [Matrix.sub_mulVec]
  rw [hsub, sub_eq_zero, eq_comm]

private lemma mem_iff_isRoot_of_charpoly_eq_prod {M : Matrix ι ι ℝ} {s : Finset ℝ}
    (hchar : M.charpoly = ∏ x ∈ s, (Polynomial.X - Polynomial.C x)) (r : ℝ) :
    r ∈ s ↔ M.charpoly.IsRoot r := by
  rw [Polynomial.IsRoot.def, hchar, Polynomial.eval_prod]
  simp [Finset.prod_eq_zero_iff, sub_eq_zero]

/-- **Spectral power decomposition for matrices with distinct real eigenvalues**: if `M : Matrix ι
ι ℝ` has distinct real eigenvalues, then there exist `s : Finset ℝ` of cardinality `Fintype.card ι`
and nonzero pairwise-orthogonal idempotent matrices `E : ℝ → Matrix ι ι ℝ` summing to `1` such that
`M.charpoly = ∏ r ∈ s, (X - C r)` and `M ^ n = ∑ r ∈ s, r ^ n • E r` for all `n : ℕ`. -/
theorem exists_spectral_decomp_of_hasDistinctRealEigenvalues {M : Matrix ι ι ℝ}
    (hM : HasDistinctRealEigenvalues M) :
    ∃ (s : Finset ℝ) (E : ℝ → Matrix ι ι ℝ),
      s.card = Fintype.card ι ∧
      M.charpoly = ∏ r ∈ s, (Polynomial.X - Polynomial.C r) ∧
      (∀ r ∈ s, E r ≠ 0) ∧
      (∀ r ∈ s, E r * E r = E r) ∧
      (∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → E r * E r' = 0) ∧
      (∑ r ∈ s, E r = 1) ∧
      (∀ n : ℕ, M ^ n = ∑ r ∈ s, r ^ n • E r) := by
  obtain ⟨s, hcard, hchar⟩ := hasDistinctRealEigenvalues_iff_exists_finset.mp hM
  have hs : ∀ μ ∈ s, ∀ ν ∈ s, μ ≠ ν → IsUnit (μ - ν) :=
    fun _ _ _ _ hne ↦ isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)
  let f : Module.End ℝ (ι → ℝ) := Matrix.toLinAlgEquiv' M
  have hf_char : Polynomial.aeval f M.charpoly = 0 := by
    apply (LinearMap.toMatrixAlgEquiv' (n := ι) (R := ℝ)).injective
    rw [map_zero]
    have h1 := Polynomial.aeval_algHom_apply
      (LinearMap.toMatrixAlgEquiv' (n := ι) (R := ℝ)).toAlgHom f M.charpoly
    rw [AlgEquiv.coe_toAlgHom] at h1
    dsimp only [f] at h1 ⊢
    rw [← h1, LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv', Matrix.aeval_self_charpoly]
  have hf : Polynomial.aeval f (∏ r ∈ s, (X - C r) ^ (fun _ : ℝ ↦ 1) r) = 0 := by
    simpa only [pow_one, ← hchar] using hf_char
  let π : ℝ → Module.End ℝ (ι → ℝ) := f.primarySpectralProj s hs (fun _ ↦ 1)
  let E : ℝ → Matrix ι ι ℝ := fun r ↦ LinearMap.toMatrixAlgEquiv' (π r)
  have hME : ∀ r ∈ s, M * E r = r • E r := by
    intro r hr
    have hfπ : f * π r = r • π r := by
      refine LinearMap.ext fun x ↦ ?_
      have hx : π r x ∈ f.genEigenspace r (1 : ℕ) := by
        rw [← Module.End.range_primarySpectralProj hs hf hr]
        exact LinearMap.mem_range_self _ x
      change π r x ∈ f.genEigenspace r ((1 : ℕ) : ℕ∞) at hx
      rw [Nat.cast_one, Module.End.genEigenspace_one, LinearMap.mem_ker, LinearMap.sub_apply,
        LinearMap.smul_apply, one_apply_eq_self, sub_eq_zero] at hx
      exact hx
    have hmap := congrArg (LinearMap.toMatrixAlgEquiv' (n := ι) (R := ℝ)) hfπ
    simpa only [map_mul, map_smul, f, E, LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv'] using hmap
  have hE_sum : ∑ r ∈ s, E r = 1 := by
    have hmap := congrArg (LinearMap.toMatrixAlgEquiv' (n := ι) (R := ℝ))
      (Module.End.sum_primarySpectralProj hs hf)
    simpa only [map_sum, map_one, E] using hmap
  refine ⟨s, E, hcard, hchar, ?_, ?_, ?_, hE_sum, ?_⟩
  · intro r hr hzero
    have hroot : M.charpoly.IsRoot r := (mem_iff_isRoot_of_charpoly_eq_prod hchar r).mp hr
    obtain ⟨v, hv0, hMv⟩ := exists_mulVec_eq_smul_iff_isRoot_charpoly.mpr hroot
    have hv_eig : v ∈ f.genEigenspace r (1 : ℕ) := by
      rw [Nat.cast_one, Module.End.genEigenspace_one, LinearMap.mem_ker, LinearMap.sub_apply,
        LinearMap.smul_apply, one_apply_eq_self, sub_eq_zero]
      exact hMv
    have hπv : π r v = v :=
      Module.End.primarySpectralProj_apply_of_mem_genEigenspace hs hf hr hv_eig
    have hπ0 : π r = 0 :=
      (LinearMap.toMatrixAlgEquiv' (n := ι) (R := ℝ)).injective (hzero.trans (map_zero _).symm)
    rw [hπ0, LinearMap.zero_apply] at hπv
    exact hv0 hπv.symm
  · intro r _
    have hmap := congrArg (LinearMap.toMatrixAlgEquiv' (n := ι) (R := ℝ))
      (Module.End.isIdempotentElem_primarySpectralProj hs hf r).eq
    simpa only [map_mul, E] using hmap
  · intro r _ r' _ hne
    have hmap := congrArg (LinearMap.toMatrixAlgEquiv' (n := ι) (R := ℝ))
      (Module.End.primarySpectralProj_mul_primarySpectralProj_of_ne hs hf hne)
    simpa only [map_mul, map_zero, E] using hmap
  · intro n
    induction n with
    | zero =>
      simp only [pow_zero, one_smul, hE_sum]
    | succ n ih =>
      rw [pow_succ', ih, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Matrix.mul_smul, hME r hr, smul_smul, pow_succ]

end SpectralDecomp

/-! ### 3. Largest positive eigenvalue of a nonnegative matrix equals its Perron root -/

section NonnegPerron

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma abs_le_perronRoot_of_isRoot_charpoly {M : Matrix ι ι ℝ} {r : ℝ}
    (hr : M.charpoly.IsRoot r) : |r| ≤ Matrix.perronRoot M := by
  obtain ⟨v, hv0, hMv⟩ := exists_mulVec_eq_smul_iff_isRoot_charpoly.mpr hr
  let z : ι → ℂ := fun i ↦ (v i : ℂ)
  have hz : z ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
    exact fun h ↦ hi (Complex.ofReal_eq_zero.mp (congrFun h i))
  have hMz : M.map Complex.ofReal *ᵥ z = (r : ℂ) • z := by
    ext i
    simpa [Matrix.mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hMv i)
  have hspec : (r : ℂ) ∈ spectrum ℂ (M.map Complex.ofReal) :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨z, hz, hMz⟩
  have hle_rad : (‖(r : ℂ)‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (M.map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂_of_le (r : ℂ) hspec le_rfl
  rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot M, ← ENNReal.ofReal_coe_nnreal,
    coe_nnNorm, Complex.norm_real, Real.norm_eq_abs] at hle_rad
  exact (ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg M)).mp hle_rad

/-- For an entrywise nonnegative real matrix `M` on a nonempty finite index type, if `μ` is the
largest positive eigenvalue of `M`, then `μ` equals `Matrix.perronRoot M` and `|r| ≤ μ` for every
real root `r` of `M.charpoly`. -/
theorem abs_root_le_of_nonneg_of_isLargestPosEigenvalue [Nonempty ι] {M : Matrix ι ι ℝ}
    (hnn : ∀ i j, 0 ≤ M i j) {μ : ℝ} (hμ : IsLargestPosEigenvalue M μ) :
    μ = Matrix.perronRoot M ∧ ∀ r : ℝ, M.charpoly.IsRoot r → |r| ≤ μ := by
  obtain ⟨hμ_pos, hμ_root, hμ_max⟩ := hμ
  obtain ⟨r₀, hr₀_nn, hρ, v, _, hv0, hMv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hnn
  have hperron : Matrix.perronRoot M = r₀ := by
    rw [Matrix.perronRoot_def]
    exact (congrArg ENNReal.toReal hρ).trans (ENNReal.toReal_ofReal hr₀_nn)
  have hr₀_root : M.charpoly.IsRoot r₀ :=
    exists_mulVec_eq_smul_iff_isRoot_charpoly.mp ⟨v, hv0, hMv⟩
  have hle₁ : Matrix.perronRoot M ≤ μ := hperron ▸ hμ_max r₀ hr₀_root
  have hle₂ : μ ≤ Matrix.perronRoot M := by
    have habs := abs_le_perronRoot_of_isRoot_charpoly hμ_root
    rwa [abs_of_pos hμ_pos] at habs
  have heq : μ = Matrix.perronRoot M := le_antisymm hle₂ hle₁
  exact ⟨heq, fun r hr ↦ heq ▸ abs_le_perronRoot_of_isRoot_charpoly hr⟩

end NonnegPerron

/-! ### 4. Asymptotic `Θ(μ^n)` entrywise-maximum power bounds -/

section PowerGrowthHelpers

private lemma exists_entry_ne_zero_of_ne_zero {ι : Type*} {A : Matrix ι ι ℝ} (hA : A ≠ 0) :
    ∃ i j : ι, A i j ≠ 0 := by
  by_contra hall
  push Not at hall
  exact hA (Matrix.ext hall)

private lemma sum_filter_abs_eq_smul {ι : Type*} {s : Finset ℝ} {E : ℝ → Matrix ι ι ℝ} {μ : ℝ}
    (hμ_pos : 0 < μ) (hμ_mem : μ ∈ s) (n : ℕ) :
    ∑ r ∈ s.filter (fun r ↦ |r| = μ), r ^ n • E r =
      μ ^ n • (if Even n then E μ + (if -μ ∈ s then E (-μ) else 0)
        else E μ - (if -μ ∈ s then E (-μ) else 0)) := by
  have hne : μ ≠ -μ := by linarith
  by_cases hneg : -μ ∈ s
  · have hfilt : s.filter (fun r ↦ |r| = μ) = {μ, -μ} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, abs_eq hμ_pos.le]
      constructor
      · exact fun ⟨_, h⟩ ↦ h
      · rintro (rfl | rfl)
        · exact ⟨hμ_mem, Or.inl rfl⟩
        · exact ⟨hneg, Or.inr rfl⟩
    rw [hfilt, Finset.sum_pair hne]
    simp only [hneg, ↓reduceIte]
    by_cases heven : Even n
    · simp only [heven, ↓reduceIte, heven.neg_pow, smul_add]
    · have hodd : Odd n := Nat.not_even_iff_odd.mp heven
      simp only [heven, ↓reduceIte]
      rw [hodd.neg_pow, neg_smul, smul_sub, sub_eq_add_neg]
  · have hfilt : s.filter (fun r ↦ |r| = μ) = {μ} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_singleton, abs_eq hμ_pos.le]
      constructor
      · rintro ⟨hrs, rfl | rfl⟩
        · rfl
        · exact (hneg hrs).elim
      · rintro rfl
        exact ⟨hμ_mem, Or.inl rfl⟩
    rw [hfilt, Finset.sum_singleton]
    simp [hneg]

private lemma tendsto_sum_zero_of_forall {α : Type*} (t : Finset α) {g : α → ℕ → ℝ}
    (hg : ∀ r ∈ t, Tendsto (g r) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ r ∈ t, g r n) atTop (𝓝 0) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a u hau ih =>
    simp_rw [Finset.sum_insert hau]
    simpa only [add_zero] using
      (hg a (Finset.mem_insert_self a u)).add
        (ih fun r hr ↦ hg r (Finset.mem_insert_of_mem hr))

private lemma exists_pos_min_prefix_and_tail {μ δ : ℝ} (hμ_pos : 0 < μ) (hδ : 0 < δ)
    {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) {N₀ : ℕ} (htail : ∀ n ≥ N₀, δ * μ ^ n ≤ a n) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ n : ℕ, c₁ * μ ^ n ≤ a n := by
  let q : ℕ → ℝ := fun n ↦ a n / μ ^ n
  let S₀ : Finset ℝ := insert δ ((Finset.range N₀).image q)
  have hne : S₀.Nonempty := Finset.insert_nonempty _ _
  refine ⟨S₀.min' hne, ?_, fun n ↦ ?_⟩
  · rw [Finset.lt_min'_iff]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hδ
    · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hx'
      exact div_pos (ha_pos m) (pow_pos hμ_pos m)
  · rcases lt_or_ge n N₀ with hn | hn
    · have hmem : q n ∈ S₀ :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩)
      exact (le_div_iff₀ (pow_pos hμ_pos n)).mp (Finset.min'_le S₀ (q n) hmem)
    · have hmem : δ ∈ S₀ := Finset.mem_insert_self _ _
      exact (mul_le_mul_of_nonneg_right (Finset.min'_le S₀ δ hmem)
        (pow_nonneg hμ_pos.le n)).trans (htail n hn)

private lemma exists_mulVec_eq_smul_iff_isRoot_charpoly_complex {ι : Type*}
    [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ} {z : ℂ} :
    (∃ v : ι → ℂ, v ≠ 0 ∧ M *ᵥ v = z • v) ↔ M.charpoly.IsRoot z := by
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  have hsub : (Matrix.scalar ι z - M) *ᵥ v = z • v - M *ᵥ v := by
    ext i
    simp [Matrix.sub_mulVec]
  rw [hsub, sub_eq_zero, eq_comm]

private lemma tendsto_choose_mul_norm_pow_sub_div_pow {μ : ℝ} (hμ_pos : 0 < μ)
    {z : ℂ} (hz : ‖z‖ < μ) (j : ℕ) :
    Tendsto (fun n : ℕ ↦ (n.choose j : ℝ) * ‖z‖ ^ (n - j) / μ ^ n) atTop (𝓝 0) := by
  let r : ℝ := ‖z‖ / μ
  have hr0 : 0 ≤ r := div_nonneg (norm_nonneg z) hμ_pos.le
  have hr1 : r < 1 := (div_lt_one hμ_pos).mpr hz
  have hbase : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ j * r ^ m) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one j hr0 hr1
  have hcomp : Tendsto (fun n : ℕ ↦ ((n - j : ℕ) : ℝ) ^ j * r ^ (n - j)) atTop (𝓝 0) :=
    hbase.comp (tendsto_sub_atTop_nat j)
  have hscaled : Tendsto
      (fun n : ℕ ↦ (μ ^ j)⁻¹ * (j + 1 : ℝ) ^ j * (((n - j : ℕ) : ℝ) ^ j * r ^ (n - j)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hcomp.const_mul ((μ ^ j)⁻¹ * (j + 1 : ℝ) ^ j)
  refine squeeze_zero' (Eventually.of_forall fun n ↦ ?_) ?_ hscaled
  · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (norm_nonneg _) _))
      (pow_nonneg hμ_pos.le _)
  · refine eventually_atTop.2 ⟨j + 1, fun n hn ↦ ?_⟩
    have hj_le : j ≤ n := Nat.le_of_succ_le hn
    have hm_pos : 1 ≤ n - j := by omega
    have hn_eq : n = (n - j) + j := (Nat.sub_add_cancel hj_le).symm
    have hμ_eq : μ ^ n = μ ^ (n - j) * μ ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hj_le]
    have hdiv : (n.choose j : ℝ) * ‖z‖ ^ (n - j) / μ ^ n =
        (μ ^ j)⁻¹ * ((n.choose j : ℝ) * r ^ (n - j)) := by
      rw [hμ_eq]
      simp only [r, div_eq_mul_inv, mul_pow, mul_inv_rev]
      ring
    rw [hdiv]
    have hch : (n.choose j : ℝ) ≤ (n : ℝ) ^ j := by
      exact_mod_cast Nat.choose_le_pow n j
    have hn_le : (n : ℝ) ≤ (j + 1 : ℝ) * ((n - j : ℕ) : ℝ) := by
      have hnat : n ≤ (j + 1) * (n - j) := by
        calc n = (n - j) + j := hn_eq
          _ ≤ (n - j) + j * (n - j) := Nat.add_le_add_left (Nat.le_mul_of_pos_right j hm_pos) _
          _ = (j + 1) * (n - j) := by ring
      exact_mod_cast hnat
    have hpow_le : (n : ℝ) ^ j ≤ (j + 1 : ℝ) ^ j * ((n - j : ℕ) : ℝ) ^ j := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le j
    have h1 : (n.choose j : ℝ) * r ^ (n - j) ≤
        ((j + 1 : ℝ) ^ j * ((n - j : ℕ) : ℝ) ^ j) * r ^ (n - j) :=
      mul_le_mul_of_nonneg_right (hch.trans hpow_le) (pow_nonneg hr0 _)
    have h2 : (μ ^ j)⁻¹ * ((n.choose j : ℝ) * r ^ (n - j)) ≤
        (μ ^ j)⁻¹ * (((j + 1 : ℝ) ^ j * ((n - j : ℕ) : ℝ) ^ j) * r ^ (n - j)) :=
      mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (pow_nonneg hμ_pos.le j))
    calc (μ ^ j)⁻¹ * ((n.choose j : ℝ) * r ^ (n - j))
        ≤ (μ ^ j)⁻¹ * (((j + 1 : ℝ) ^ j * ((n - j : ℕ) : ℝ) ^ j) * r ^ (n - j)) := h2
      _ = (μ ^ j)⁻¹ * (j + 1 : ℝ) ^ j * (((n - j : ℕ) : ℝ) ^ j * r ^ (n - j)) := by ring

private lemma exists_complex_spectral_decomp_of_simple_dominant {ι : Type*}
    [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} {μ : ℝ}
    (hμ : IsSimpleDominantEigenvalue M μ) :
    ∃ (Eμ : Matrix ι ι ℂ) (R : ℕ → Matrix ι ι ℂ) (B : ℕ → ℝ),
      Eμ ≠ 0 ∧
      (∀ n : ℕ, (M.map Complex.ofReal) ^ n = (μ : ℂ) ^ n • Eμ + R n) ∧
      (∀ n : ℕ, 0 ≤ B n) ∧
      (∀ n : ℕ, ∀ i j : ι, ‖(R n) i j‖ ≤ B n) ∧
      Tendsto (fun n : ℕ ↦ B n / μ ^ n) atTop (𝓝 0) := by
  let MC : Matrix ι ι ℂ := M.map Complex.ofReal
  let s : Finset ℂ := MC.charpoly.roots.toFinset
  let k : ℂ → ℕ := fun z ↦ MC.charpoly.rootMultiplicity z
  have hprod : MC.charpoly = ∏ z ∈ s, (X - C z) ^ k z := by
    rw [(IsAlgClosed.splits MC.charpoly).eq_prod_roots_of_monic MC.charpoly_monic]
    exact Polynomial.prod_multiset_root_eq_finset_root
  have hkμ : k (μ : ℂ) = 1 := by
    dsimp only [k, MC]
    rw [charpoly_map_ofReal, show (μ : ℂ) = Complex.ofRealHom μ from rfl,
      ← Polynomial.eq_rootMultiplicity_map Complex.ofRealHom.injective μ]
    exact hμ.2.1
  have hμ_mem : (μ : ℂ) ∈ s := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots MC.charpoly_monic.ne_zero,
      ← Polynomial.rootMultiplicity_pos MC.charpoly_monic.ne_zero]
    change 0 < k (μ : ℂ)
    rw [hkμ]
    exact zero_lt_one
  let f : Module.End ℂ (ι → ℂ) := Matrix.toLinAlgEquiv' MC
  have hs : ∀ z ∈ s, ∀ w ∈ s, z ≠ w → IsUnit (z - w) :=
    fun _ _ _ _ hne ↦ isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)
  have hf_char : Polynomial.aeval f MC.charpoly = 0 := by
    apply (LinearMap.toMatrixAlgEquiv' (n := ι) (R := ℂ)).injective
    rw [map_zero]
    have h1 := Polynomial.aeval_algHom_apply
      (LinearMap.toMatrixAlgEquiv' (n := ι) (R := ℂ)).toAlgHom f MC.charpoly
    rw [AlgEquiv.coe_toAlgHom] at h1
    dsimp only [f] at h1 ⊢
    rw [← h1, LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv', Matrix.aeval_self_charpoly]
  have hf : Polynomial.aeval f (∏ z ∈ s, (X - C z) ^ k z) = 0 := by
    rwa [← hprod]
  let π : ℂ → Module.End ℂ (ι → ℂ) := f.primarySpectralProj s hs k
  have hπ_sum : ∑ z ∈ s, π z = 1 := Module.End.sum_primarySpectralProj hs hf
  have hπ_nilp : ∀ z ∈ s, (f - z • (1 : Module.End ℂ (ι → ℂ))) ^ k z * π z = 0 := by
    intro z hz
    refine LinearMap.ext fun x ↦ ?_
    have hx : π z x ∈ f.genEigenspace z (k z) := by
      rw [← Module.End.range_primarySpectralProj hs hf hz]
      exact LinearMap.mem_range_self _ x
    rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker] at hx
    exact hx
  have hπ_pow (z : ℂ) (hz : z ∈ s) (n : ℕ) :
      f ^ n * π z = ∑ j ∈ Finset.range (k z),
        (n.choose j : ℂ) • (z ^ (n - j) • ((f - z • (1 : Module.End ℂ (ι → ℂ))) ^ j * π z)) := by
    have hcomm :
        Commute (f - z • (1 : Module.End ℂ (ι → ℂ))) (z • (1 : Module.End ℂ (ι → ℂ))) := by
      simp only [Commute, SemiconjBy, mul_sub, mul_smul_comm, smul_mul_assoc,
        one_mul, mul_one, smul_sub]
    have hf_split : f = (f - z • (1 : Module.End ℂ (ι → ℂ))) + z • (1 : Module.End ℂ (ι → ℂ)) :=
      (sub_add_cancel _ _).symm
    have hbin : f ^ n = ∑ j ∈ Finset.range (n + 1),
        (f - z • (1 : Module.End ℂ (ι → ℂ))) ^ j * (z • (1 : Module.End ℂ (ι → ℂ))) ^ (n - j) *
          (n.choose j : Module.End ℂ (ι → ℂ)) := by
      conv_lhs => rw [hf_split]
      exact hcomm.add_pow n
    have hmul : f ^ n * π z = ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℂ) • (z ^ (n - j) • ((f - z • (1 : Module.End ℂ (ι → ℂ))) ^ j * π z)) := by
      rw [hbin, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [smul_pow, one_pow, mul_assoc, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ,
        smul_mul_assoc, mul_smul_comm, one_mul]
      rw [smul_comm (z ^ (n - j))]
    rw [hmul]
    let T : ℕ → Module.End ℂ (ι → ℂ) := fun j ↦
      (n.choose j : ℂ) • (z ^ (n - j) • ((f - z • (1 : Module.End ℂ (ι → ℂ))) ^ j * π z))
    have hsub1 : ∑ j ∈ Finset.range (n + 1), T j =
        ∑ j ∈ Finset.range (n + 1) ∪ Finset.range (k z), T j := by
      refine Finset.sum_subset Finset.subset_union_left fun j hj_un hj_not ↦ ?_
      have hlt : n < j := by
        rw [Finset.mem_range, not_lt] at hj_not
        exact Nat.lt_of_succ_le hj_not
      simp only [T, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_smul]
    have hsub2 : ∑ j ∈ Finset.range (k z), T j =
        ∑ j ∈ Finset.range (n + 1) ∪ Finset.range (k z), T j := by
      refine Finset.sum_subset Finset.subset_union_right fun j hj_un hj_not ↦ ?_
      rw [Finset.mem_range, not_lt] at hj_not
      have hj_eq : j = (j - k z) + k z := (Nat.sub_add_cancel hj_not).symm
      have hkill : (f - z • (1 : Module.End ℂ (ι → ℂ))) ^ j * π z = 0 := by
        conv_lhs => rw [hj_eq, pow_add, mul_assoc, hπ_nilp z hz, mul_zero]
      simp only [T, hkill, smul_zero]
    exact hsub1.trans hsub2.symm
  have hπ_dom (n : ℕ) : f ^ n * π (μ : ℂ) = (μ : ℂ) ^ n • π (μ : ℂ) := by
    simpa [hkμ] using hπ_pow (μ : ℂ) hμ_mem n
  have hπμ_ne : π (μ : ℂ) ≠ 0 := by
    have hroot : MC.charpoly.IsRoot (μ : ℂ) :=
      (Polynomial.mem_roots MC.charpoly_monic.ne_zero).mp (Multiset.mem_toFinset.mp hμ_mem)
    obtain ⟨v, hv0, hv_eig⟩ := exists_mulVec_eq_smul_iff_isRoot_charpoly_complex.mpr hroot
    have hv_gen : v ∈ f.genEigenspace (μ : ℂ) (k (μ : ℂ)) := by
      rw [hkμ, Module.End.mem_genEigenspace_nat, pow_one, LinearMap.mem_ker,
        LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, sub_eq_zero]
      exact hv_eig
    have hπv : π (μ : ℂ) v = v :=
      Module.End.primarySpectralProj_apply_of_mem_genEigenspace hs hf hμ_mem hv_gen
    intro h0
    rw [h0, LinearMap.zero_apply] at hπv
    exact hv0 hπv.symm
  let Eμ : Matrix ι ι ℂ := LinearMap.toMatrixAlgEquiv' (π (μ : ℂ))
  let Q : ℂ → ℕ → Matrix ι ι ℂ := fun z j ↦
    LinearMap.toMatrixAlgEquiv' ((f - z • (1 : Module.End ℂ (ι → ℂ))) ^ j * π z)
  let R : ℕ → Matrix ι ι ℂ := fun n ↦
    ∑ z ∈ s.erase (μ : ℂ), ∑ j ∈ Finset.range (k z),
      (n.choose j : ℂ) • (z ^ (n - j) • Q z j)
  let normQ : ℂ → ℕ → ℝ := fun z j ↦ ∑ a : ι, ∑ b : ι, ‖Q z j a b‖
  let B : ℕ → ℝ := fun n ↦
    ∑ z ∈ s.erase (μ : ℂ), ∑ j ∈ Finset.range (k z),
      (n.choose j : ℝ) * ‖z‖ ^ (n - j) * normQ z j
  have hEμ_ne : Eμ ≠ 0 := by
    intro h0
    exact hπμ_ne ((LinearMap.toMatrixAlgEquiv' (n := ι) (R := ℂ)).injective
      (h0.trans (map_zero _).symm))
  have hdecomp (n : ℕ) : MC ^ n = (μ : ℂ) ^ n • Eμ + R n := by
    have hmap_fn : LinearMap.toMatrixAlgEquiv' (f ^ n) = MC ^ n := by
      rw [map_pow]
      simp [f]
    have hfn_sum : f ^ n = f ^ n * π (μ : ℂ) + ∑ z ∈ s.erase (μ : ℂ), f ^ n * π z := by
      have h1 : f ^ n = f ^ n * ∑ z ∈ s, π z := by rw [hπ_sum, mul_one]
      conv_lhs => rw [h1, Finset.mul_sum, ← Finset.add_sum_erase s (fun z ↦ f ^ n * π z) hμ_mem]
    rw [← hmap_fn, hfn_sum, map_add, hπ_dom n, map_smul]
    congr 1
    rw [map_sum]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hzs : z ∈ s := Finset.mem_of_mem_erase hz
    rw [hπ_pow z hzs n, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul]
  have hB_nn (n : ℕ) : 0 ≤ B n :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (norm_nonneg _) _))
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hR_bound (n : ℕ) (i j : ι) : ‖(R n) i j‖ ≤ B n := by
    have hentry : (R n) i j = ∑ z ∈ s.erase (μ : ℂ), ∑ m ∈ Finset.range (k z),
        (n.choose m : ℂ) * (z ^ (n - m) * Q z m i j) := by
      simp only [R, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hentry]
    calc ‖∑ z ∈ s.erase (μ : ℂ), ∑ m ∈ Finset.range (k z),
          (n.choose m : ℂ) * (z ^ (n - m) * Q z m i j)‖
        ≤ ∑ z ∈ s.erase (μ : ℂ), ‖∑ m ∈ Finset.range (k z),
          (n.choose m : ℂ) * (z ^ (n - m) * Q z m i j)‖ := norm_sum_le _ _
      _ ≤ ∑ z ∈ s.erase (μ : ℂ), ∑ m ∈ Finset.range (k z),
          ‖(n.choose m : ℂ) * (z ^ (n - m) * Q z m i j)‖ :=
          Finset.sum_le_sum fun z _ ↦ norm_sum_le _ _
      _ = ∑ z ∈ s.erase (μ : ℂ), ∑ m ∈ Finset.range (k z),
          (n.choose m : ℝ) * ‖z‖ ^ (n - m) * ‖Q z m i j‖ := by
          refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, mul_assoc]
      _ ≤ B n := by
          refine Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun m _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (norm_nonneg _) _))
          have h1 : ‖Q z m i j‖ ≤ ∑ b : ι, ‖Q z m i b‖ :=
            Finset.single_le_sum (f := fun b : ι ↦ ‖Q z m i b‖)
              (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
          exact h1.trans (Finset.single_le_sum (f := fun a : ι ↦ ∑ b : ι, ‖Q z m a b‖)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i))
  have hB_lim : Tendsto (fun n : ℕ ↦ B n / μ ^ n) atTop (𝓝 0) := by
    have hdiv_eq (n : ℕ) : B n / μ ^ n = ∑ z ∈ s.erase (μ : ℂ),
        ∑ m ∈ Finset.range (k z),
          ((n.choose m : ℝ) * ‖z‖ ^ (n - m) / μ ^ n) * normQ z m := by
      simp only [B, Finset.sum_div]
      refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    simp_rw [hdiv_eq]
    refine tendsto_sum_zero_of_forall (s.erase (μ : ℂ)) fun z hz ↦
      tendsto_sum_zero_of_forall (Finset.range (k z)) fun m _ ↦ ?_
    obtain ⟨hzne, hzs⟩ := Finset.mem_erase.mp hz
    have hz_root : MC.charpoly.IsRoot z :=
      (Polynomial.mem_roots MC.charpoly_monic.ne_zero).mp (Multiset.mem_toFinset.mp hzs)
    have hz_lt : ‖z‖ < μ := hμ.2.2 z hz_root hzne
    simpa only [zero_mul] using
      (tendsto_choose_mul_norm_pow_sub_div_pow hμ.1 hz_lt m).mul_const (normQ z m)
  exact ⟨Eμ, R, B, hEμ_ne, hdecomp, hB_nn, hR_bound, hB_lim⟩

end PowerGrowthHelpers

section PowerGrowth

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Asymptotic `Θ(μ^n)` entrywise-maximum growth for matrices with distinct real eigenvalues**:
if `M : Matrix ι ι ℝ` has distinct real eigenvalues, `μ > 0` is a root of `M.charpoly`, and every
real root `r` of `M.charpoly` satisfies `|r| ≤ μ`, then there exist `c₁ > 0` and `c₂ > 0` such that
for every `n : ℕ`, some entry of `M ^ n` has absolute value at least `c₁ * μ ^ n` and every entry of
`M ^ n` has absolute value at most `c₂ * μ ^ n`. -/
theorem pow_entryMax_theta_of_hasDistinctRealEigenvalues {M : Matrix ι ι ℝ}
    (hM : HasDistinctRealEigenvalues M) {μ : ℝ} (hμ_pos : 0 < μ) (hμ_root : M.charpoly.IsRoot μ)
    (hle : ∀ r : ℝ, M.charpoly.IsRoot r → |r| ≤ μ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ n : ℕ, (∃ i j : ι, c₁ * μ ^ n ≤ |(M ^ n) i j|) ∧
        (∀ i j : ι, |(M ^ n) i j| ≤ c₂ * μ ^ n) := by
  obtain ⟨s, E, _, hchar, hE_ne, hE_idem, hE_orth, _, hpow⟩ :=
    exists_spectral_decomp_of_hasDistinctRealEigenvalues hM
  have hμ_mem : μ ∈ s := (mem_iff_isRoot_of_charpoly_eq_prod hchar μ).mpr hμ_root
  have hle_s : ∀ r ∈ s, |r| ≤ μ :=
    fun r hr ↦ hle r ((mem_iff_isRoot_of_charpoly_eq_prod hchar r).mp hr)
  -- Upper bound constant `c₂ > 0`
  let normE : ℝ → ℝ := fun r ↦ ∑ a : ι, ∑ b : ι, |E r a b|
  have hentry_le (r : ℝ) (i j : ι) : |E r i j| ≤ normE r := by
    have h1 : |E r i j| ≤ ∑ b : ι, |E r i b| :=
      Finset.single_le_sum (f := fun b : ι ↦ |E r i b|)
        (fun b _ ↦ abs_nonneg _) (Finset.mem_univ j)
    exact h1.trans (Finset.single_le_sum (f := fun a : ι ↦ ∑ b : ι, |E r a b|)
      (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ abs_nonneg _) (Finset.mem_univ i))
  set c₂ : ℝ := 1 + ∑ r ∈ s, normE r
  have hc₂_pos : 0 < c₂ := by
    have hnn : 0 ≤ ∑ r ∈ s, normE r :=
      Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ abs_nonneg _
    linarith
  have hupper (n : ℕ) (i j : ι) : |(M ^ n) i j| ≤ c₂ * μ ^ n := by
    rw [hpow n]
    have hsum_apply : (∑ r ∈ s, r ^ n • E r) i j = ∑ r ∈ s, r ^ n * E r i j := by
      simp [Matrix.sum_apply]
    rw [hsum_apply]
    calc |∑ r ∈ s, r ^ n * E r i j|
        ≤ ∑ r ∈ s, |r ^ n * E r i j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ r ∈ s, |r| ^ n * |E r i j| := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [abs_mul, abs_pow]
      _ ≤ ∑ r ∈ s, μ ^ n * normE r := by
          refine Finset.sum_le_sum fun r hr ↦ mul_le_mul
            (pow_le_pow_left₀ (abs_nonneg r) (hle_s r hr) n) (hentry_le r i j)
            (abs_nonneg _) (pow_nonneg hμ_pos.le n)
      _ = (∑ r ∈ s, normE r) * μ ^ n := by
          rw [← Finset.mul_sum, mul_comm]
      _ ≤ c₂ * μ ^ n :=
          mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hμ_pos.le n)
  -- Every `M ^ n` is nonzero because `E μ * M ^ n = μ ^ n • E μ ≠ 0`
  have hpow_ne (n : ℕ) : M ^ n ≠ 0 := by
    intro h0
    have hmul : E μ * M ^ n = μ ^ n • E μ := by
      rw [hpow n, Finset.mul_sum, Finset.sum_eq_single μ]
      · rw [Matrix.mul_smul, hE_idem μ hμ_mem]
      · intro r hr hne
        rw [Matrix.mul_smul, hE_orth μ hμ_mem r hr hne.symm, smul_zero]
      · exact fun hnot ↦ (hnot hμ_mem).elim
    rw [h0, Matrix.mul_zero] at hmul
    exact smul_ne_zero (pow_ne_zero n hμ_pos.ne') (hE_ne μ hμ_mem) hmul.symm
  -- Even and odd boundary combinations `P_even` and `P_odd` are both nonzero
  let P_even : Matrix ι ι ℝ := E μ + if -μ ∈ s then E (-μ) else 0
  let P_odd : Matrix ι ι ℝ := E μ - if -μ ∈ s then E (-μ) else 0
  have hμ_ne_neg : μ ≠ -μ := by linarith
  have hPeven_ne : P_even ≠ 0 := by
    intro h0
    have hmul : E μ * P_even = E μ := by
      dsimp only [P_even]
      rw [mul_add, hE_idem μ hμ_mem]
      by_cases hneg : -μ ∈ s
      · simp [hneg, hE_orth μ hμ_mem (-μ) hneg hμ_ne_neg]
      · simp [hneg]
    rw [h0, Matrix.mul_zero] at hmul
    exact hE_ne μ hμ_mem hmul.symm
  have hPodd_ne : P_odd ≠ 0 := by
    intro h0
    have hmul : E μ * P_odd = E μ := by
      dsimp only [P_odd]
      rw [mul_sub, hE_idem μ hμ_mem]
      by_cases hneg : -μ ∈ s
      · simp [hneg, hE_orth μ hμ_mem (-μ) hneg hμ_ne_neg]
      · simp [hneg]
    rw [h0, Matrix.mul_zero] at hmul
    exact hE_ne μ hμ_mem hmul.symm
  obtain ⟨ie, je, hie⟩ := exists_entry_ne_zero_of_ne_zero hPeven_ne
  obtain ⟨io, jo, hio⟩ := exists_entry_ne_zero_of_ne_zero hPodd_ne
  let δ : ℝ := min |P_even ie je| |P_odd io jo|
  have hδ_pos : 0 < δ := lt_min (abs_pos.mpr hie) (abs_pos.mpr hio)
  -- Remainder over `t = s.filter (fun r ↦ |r| ≠ μ)` decays geometrically relative to `μ ^ n`
  let t : Finset ℝ := s.filter (fun r ↦ |r| ≠ μ)
  have ht_lt : ∀ r ∈ t, |r| < μ := fun r hr ↦ by
    obtain ⟨hrs, hne⟩ := Finset.mem_filter.mp hr
    exact lt_of_le_of_ne (hle_s r hrs) hne
  let rem : ℕ → ℝ := fun n ↦ ∑ r ∈ t, (|r| / μ) ^ n * normE r
  have hrem_lim : Tendsto rem atTop (𝓝 0) :=
    tendsto_sum_zero_of_forall t fun r hr ↦ by
      have hlt1 : |r| / μ < 1 := (div_lt_one hμ_pos).mpr (ht_lt r hr)
      have hnn0 : 0 ≤ |r| / μ := div_nonneg (abs_nonneg r) hμ_pos.le
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hnn0 hlt1).mul_const (normE r)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_order.mp hrem_lim).2 (δ / 2) (half_pos hδ_pos))
  -- Witness indices for every `n : ℕ`
  have hex_pos : ∀ n : ℕ, ∃ p : ι × ι, 0 < |(M ^ n) p.1 p.2| := fun n ↦ by
    obtain ⟨i, j, hij⟩ := exists_entry_ne_zero_of_ne_zero (hpow_ne n)
    exact ⟨(i, j), abs_pos.mpr hij⟩
  choose p₀ hp₀ using hex_pos
  let idx : ℕ → ι × ι := fun n ↦
    if n < N₀ then p₀ n else if Even n then (ie, je) else (io, jo)
  have htail_bound (n : ℕ) (hn : N₀ ≤ n) :
      (δ / 2) * μ ^ n ≤ |(M ^ n) (idx n).1 (idx n).2| := by
    have hn_not : ¬ n < N₀ := not_lt.mpr hn
    simp only [idx, hn_not, ↓reduceIte]
    have hsplit : M ^ n =
        μ ^ n • (if Even n then P_even else P_odd) + ∑ r ∈ t, r ^ n • E r := by
      rw [hpow n, ← Finset.sum_filter_add_sum_filter_not s (fun r ↦ |r| = μ),
        sum_filter_abs_eq_smul hμ_pos hμ_mem n]
    set ii := (if Even n then (ie, je) else (io, jo)).1
    set jj := (if Even n then (ie, je) else (io, jo)).2
    set Pn := if Even n then P_even else P_odd
    have hPn_ge : δ ≤ |Pn ii jj| := by
      by_cases hev : Even n
      · simp only [Pn, ii, jj, hev, ↓reduceIte]; exact min_le_left _ _
      · simp only [Pn, ii, jj, hev, ↓reduceIte]; exact min_le_right _ _
    have hentry_eq : (M ^ n) ii jj = μ ^ n * Pn ii jj + ∑ r ∈ t, r ^ n * E r ii jj := by
      rw [hsplit]; simp [Matrix.sum_apply]
    have hrem_bound : |∑ r ∈ t, r ^ n * E r ii jj| ≤ μ ^ n * rem n := by
      calc |∑ r ∈ t, r ^ n * E r ii jj|
          ≤ ∑ r ∈ t, |r ^ n * E r ii jj| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ r ∈ t, (μ * (|r| / μ)) ^ n * |E r ii jj| := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [abs_mul, abs_pow, mul_div_cancel₀ _ hμ_pos.ne']
        _ ≤ ∑ r ∈ t, μ ^ n * ((|r| / μ) ^ n * normE r) := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            rw [mul_pow, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hentry_le r ii jj)
                (pow_nonneg (div_nonneg (abs_nonneg r) hμ_pos.le) n))
              (pow_nonneg hμ_pos.le n)
        _ = μ ^ n * rem n := (Finset.mul_sum _ _ _).symm
    have hlead : μ ^ n * δ ≤ |μ ^ n * Pn ii jj| := by
      rw [abs_mul, abs_of_pos (pow_pos hμ_pos n)]
      exact mul_le_mul_of_nonneg_left hPn_ge (pow_nonneg hμ_pos.le n)
    have hrev : |μ ^ n * Pn ii jj| ≤ |(M ^ n) ii jj| + |∑ r ∈ t, r ^ n * E r ii jj| := by
      have heq_sub : μ ^ n * Pn ii jj = (M ^ n) ii jj + -(∑ r ∈ t, r ^ n * E r ii jj) := by
        linarith
      calc |μ ^ n * Pn ii jj|
          = |(M ^ n) ii jj + -(∑ r ∈ t, r ^ n * E r ii jj)| := congrArg abs heq_sub
        _ ≤ |(M ^ n) ii jj| + |-(∑ r ∈ t, r ^ n * E r ii jj)| := abs_add_le _ _
        _ = |(M ^ n) ii jj| + |∑ r ∈ t, r ^ n * E r ii jj| := by rw [abs_neg]
    have hrem_lt : rem n < δ / 2 := hN₀ n hn
    have h1 : μ ^ n * rem n ≤ μ ^ n * (δ / 2) :=
      mul_le_mul_of_nonneg_left hrem_lt.le (pow_nonneg hμ_pos.le n)
    linarith
  have hidx_pos (n : ℕ) : 0 < |(M ^ n) (idx n).1 (idx n).2| := by
    rcases lt_or_ge n N₀ with hn | hn
    · simp only [idx, hn, ↓reduceIte]
      exact hp₀ n
    · exact lt_of_lt_of_le (mul_pos (half_pos hδ_pos) (pow_pos hμ_pos n)) (htail_bound n hn)
  obtain ⟨c₁, hc₁_pos, hc₁_le⟩ :=
    exists_pos_min_prefix_and_tail hμ_pos (half_pos hδ_pos) hidx_pos htail_bound
  exact ⟨c₁, c₂, hc₁_pos, hc₂_pos,
    fun n ↦ ⟨⟨(idx n).1, (idx n).2, hc₁_le n⟩, hupper n⟩⟩

/-- **Asymptotic `Θ(μ^n)` entrywise-maximum growth for nonnegative matrices with distinct real
eigenvalues**: if `M : Matrix ι ι ℝ` is entrywise nonnegative, has distinct real eigenvalues, and
`μ` is its largest positive eigenvalue, then there exist `c₁ > 0` and `c₂ > 0` such that for all
`n : ℕ`, some entry of `M ^ n` is at least `c₁ * μ ^ n` and every entry of `M ^ n` is at most
`c₂ * μ ^ n`. -/
theorem pow_entryMax_theta_of_nonneg [Nonempty ι] {M : Matrix ι ι ℝ}
    (hnn : ∀ i j, 0 ≤ M i j) (hM : HasDistinctRealEigenvalues M)
    {μ : ℝ} (hμ : IsLargestPosEigenvalue M μ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ n : ℕ, (∃ i j : ι, c₁ * μ ^ n ≤ (M ^ n) i j) ∧
        (∀ i j : ι, (M ^ n) i j ≤ c₂ * μ ^ n) := by
  obtain ⟨_, hle⟩ := abs_root_le_of_nonneg_of_isLargestPosEigenvalue hnn hμ
  obtain ⟨c₁, c₂, hc₁, hc₂, hbounds⟩ :=
    pow_entryMax_theta_of_hasDistinctRealEigenvalues hM hμ.1 hμ.2.1 hle
  refine ⟨c₁, c₂, hc₁, hc₂, fun n ↦ ?_⟩
  obtain ⟨⟨i, j, hlow⟩, hhigh⟩ := hbounds n
  rw [abs_of_nonneg (Matrix.pow_apply_nonneg hnn n i j)] at hlow
  refine ⟨⟨i, j, hlow⟩, fun a b ↦ ?_⟩
  have hab := hhigh a b
  rwa [abs_of_nonneg (Matrix.pow_apply_nonneg hnn n a b)] at hab

/-- **Asymptotic `Θ(perronRoot(M)^n)` entrywise-maximum growth for strictly positive matrices**
(without assuming distinct eigenvalues): for any entrywise strictly positive matrix
`M : Matrix ι ι ℝ` on a nonempty finite index type, there exist `c₁ > 0` and `c₂ > 0` such that for
all `n : ℕ`, some entry of `M ^ n` is at least `c₁ * Matrix.perronRoot M ^ n` and every entry of
`M ^ n` is at most `c₂ * Matrix.perronRoot M ^ n`. -/
theorem pow_entryMax_theta_of_pos [Nonempty ι] {M : Matrix ι ι ℝ}
    (hpos : ∀ i j, 0 < M i j) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ n : ℕ, (∃ i j : ι, c₁ * Matrix.perronRoot M ^ n ≤ (M ^ n) i j) ∧
        (∀ i j : ι, (M ^ n) i j ≤ c₂ * Matrix.perronRoot M ^ n) := by
  have hnn : ∀ i j, 0 ≤ M i j := fun i j ↦ (hpos i j).le
  have hprim : M.IsPrimitive :=
    ⟨hnn, 1, zero_lt_one, fun i j ↦ by simpa only [pow_one] using hpos i j⟩
  obtain ⟨r, hr, hr_eq, v, w, _, _, _, ρ, hρ, C, hC, _, _, _, _, _, hPpos, hexp, hlim⟩ :=
    hprim.exists_perronProjection_exp_bound
  set P := Matrix.vecMulVec v w
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hPi₀ : 0 < P i₀ i₀ := hPpos i₀ i₀
  -- Upper bound constant `c₂ > 0`
  have hsum_nn : 0 ≤ ∑ a : ι, ∑ b : ι, P a b :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ (hPpos a b).le
  set c₂ : ℝ := 1 + C + ∑ a : ι, ∑ b : ι, P a b
  have hc₂_pos : 0 < c₂ := by linarith
  have hupper (n : ℕ) (i j : ι) : (M ^ n) i j ≤ c₂ * r ^ n := by
    have hP_le : P i j ≤ ∑ a : ι, ∑ b : ι, P a b := by
      have h1 : P i j ≤ ∑ b : ι, P i b :=
        Finset.single_le_sum (f := fun b : ι ↦ P i b)
          (fun b _ ↦ (hPpos i b).le) (Finset.mem_univ j)
      exact h1.trans (Finset.single_le_sum (f := fun a : ι ↦ ∑ b : ι, P a b)
        (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ (hPpos a b).le) (Finset.mem_univ i))
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rw [pow_zero, pow_zero, mul_one, Matrix.one_apply]
      split_ifs <;> linarith
    · have hexp_ij := (hexp n (Nat.succ_le_of_lt hn_pos)).2 i j
      have hρ_le : C * ρ ^ n ≤ C := by
        calc C * ρ ^ n ≤ C * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ hρ.1.le hρ.2.le) hC.le
          _ = C := mul_one C
      have hscaled : ((r⁻¹ • M) ^ n) i j ≤ c₂ := by
        have h1 := (le_abs_self _).trans hexp_ij
        linarith
      have hsmul : ((r⁻¹ • M) ^ n) i j = (r ^ n)⁻¹ * (M ^ n) i j := by
        rw [smul_pow, inv_pow, Matrix.smul_apply, smul_eq_mul]
      rw [hsmul, inv_mul_eq_div, div_le_iff₀ (pow_pos hr n)] at hscaled
      exact hscaled
  -- Lower bound constant `c₁ > 0` along the `(i₀, i₀)` diagonal entry
  have hdiag_pos (n : ℕ) : 0 < (M ^ n) i₀ i₀ := by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp
    · exact Matrix.pow_apply_pos_of_le hnn zero_lt_one
        (fun a b ↦ by simpa only [pow_one] using hpos a b) (Nat.succ_le_of_lt hn_pos) i₀ i₀
  have hlim_i₀ : Tendsto (fun n ↦ ((r⁻¹ • M) ^ n) i₀ i₀) atTop (𝓝 (P i₀ i₀)) :=
    ((continuous_apply_apply i₀ i₀).tendsto P).comp hlim
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((tendsto_order.mp hlim_i₀).1 (P i₀ i₀ / 2) (half_lt_self hPi₀))
  have htail (n : ℕ) (hn : N₁ ≤ n) : (P i₀ i₀ / 2) * r ^ n ≤ (M ^ n) i₀ i₀ := by
    have hgt := (hN₁ n hn).le
    have hsmul : ((r⁻¹ • M) ^ n) i₀ i₀ = (M ^ n) i₀ i₀ / r ^ n := by
      rw [smul_pow, inv_pow, Matrix.smul_apply, smul_eq_mul, inv_mul_eq_div]
    rw [hsmul, le_div_iff₀ (pow_pos hr n)] at hgt
    exact hgt
  obtain ⟨c₁, hc₁_pos, hc₁_le⟩ :=
    exists_pos_min_prefix_and_tail hr (half_pos hPi₀) hdiag_pos htail
  rw [← hr_eq]
  exact ⟨c₁, c₂, hc₁_pos, hc₂_pos, fun n ↦ ⟨⟨i₀, i₀, hc₁_le n⟩, hupper n⟩⟩

/-- **Subcritical upper bound relative to `Matrix.perronRoot M`**: for any real matrix `M` and
any `ε > 0`, there exists `c₂ > 0` such that `|(M ^ n) i j| ≤ c₂ * (Matrix.perronRoot M + ε) ^ n`
for all `n`, `i`, and `j`. -/
theorem pow_entryMax_le_const_mul_perronRoot_add_eps {M : Matrix ι ι ℝ} {ε : ℝ} (hε : 0 < ε) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ n : ℕ, ∀ i j : ι, |(M ^ n) i j| ≤ c₂ * (Matrix.perronRoot M + ε) ^ n := by
  have hθ : Matrix.perronRoot M < Matrix.perronRoot M + ε := lt_add_of_pos_right _ hε
  obtain ⟨C, hC, ρ, ⟨hρ_pos, hρ_lt⟩, hbound⟩ := Matrix.exists_norm_pow_le_of_perronRoot_lt hθ
  refine ⟨C, hC, fun n i j ↦ (hbound n i j).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ_pos.le hρ_lt.le n) hC.le

/-- **Asymptotic `O(μ^n)` entrywise-maximum upper bound under a simple dominant eigenvalue**:
if `μ` is a simple dominant eigenvalue of `M : Matrix ι ι ℝ`, then there exists `c₂ > 0` such
that `|(M ^ n) i j| ≤ c₂ * μ ^ n` for all `n : ℕ` and `i j : ι`. -/
theorem pow_entryMax_O_of_simple_dominant {M : Matrix ι ι ℝ} {μ : ℝ}
    (hμ : IsSimpleDominantEigenvalue M μ) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ n : ℕ, ∀ i j : ι, |(M ^ n) i j| ≤ c₂ * μ ^ n := by
  obtain ⟨Eμ, R, B, _, hdecomp, hB_nn, hR_bound, hB_lim⟩ :=
    exists_complex_spectral_decomp_of_simple_dominant hμ
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_order.mp hB_lim).2 1 zero_lt_one)
  let C : ℝ := 1 + ∑ m ∈ Finset.range N₀, B m / μ ^ m
  have hC_pos : 0 < C := by
    have hsum_nn : 0 ≤ ∑ m ∈ Finset.range N₀, B m / μ ^ m :=
      Finset.sum_nonneg fun m _ ↦ div_nonneg (hB_nn m) (pow_nonneg hμ.1.le m)
    linarith
  have hB_le (n : ℕ) : B n ≤ C * μ ^ n := by
    have hq_le : B n / μ ^ n ≤ C := by
      rcases lt_or_ge n N₀ with hn | hn
      · have hle : B n / μ ^ n ≤ ∑ m ∈ Finset.range N₀, B m / μ ^ m :=
          Finset.single_le_sum (f := fun m : ℕ ↦ B m / μ ^ m)
            (fun m _ ↦ div_nonneg (hB_nn m) (pow_nonneg hμ.1.le m)) (Finset.mem_range.mpr hn)
        linarith
      · have hlt := hN₀ n hn
        have hsum_nn : 0 ≤ ∑ m ∈ Finset.range N₀, B m / μ ^ m :=
          Finset.sum_nonneg fun m _ ↦ div_nonneg (hB_nn m) (pow_nonneg hμ.1.le m)
        linarith
    exact (div_le_iff₀ (pow_pos hμ.1 n)).mp hq_le
  let normE : ℝ := ∑ a : ι, ∑ b : ι, ‖Eμ a b‖
  have hE_le (i j : ι) : ‖Eμ i j‖ ≤ normE := by
    have h1 : ‖Eμ i j‖ ≤ ∑ b : ι, ‖Eμ i b‖ :=
      Finset.single_le_sum (f := fun b : ι ↦ ‖Eμ i b‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
    exact h1.trans (Finset.single_le_sum (f := fun a : ι ↦ ∑ b : ι, ‖Eμ a b‖)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i))
  let c₂ : ℝ := normE + C
  have hc₂_pos : 0 < c₂ := by
    have hnn : 0 ≤ normE :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  refine ⟨c₂, hc₂_pos, fun n i j ↦ ?_⟩
  have hentry : (((M ^ n) i j : ℝ) : ℂ) = (μ : ℂ) ^ n * Eμ i j + (R n) i j := by
    have hmap : ((M.map Complex.ofReal) ^ n) i j = (((M ^ n) i j : ℝ) : ℂ) := by
      rw [map_ofReal_pow, Matrix.map_apply]
    rw [← hmap, hdecomp n, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  calc |(M ^ n) i j|
      = ‖(((M ^ n) i j : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖(μ : ℂ) ^ n * Eμ i j + (R n) i j‖ := by rw [hentry]
    _ ≤ ‖(μ : ℂ) ^ n * Eμ i j‖ + ‖(R n) i j‖ := norm_add_le _ _
    _ = μ ^ n * ‖Eμ i j‖ + ‖(R n) i j‖ := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμ.1]
    _ ≤ μ ^ n * normE + B n :=
        add_le_add (mul_le_mul_of_nonneg_left (hE_le i j) (pow_nonneg hμ.1.le n)) (hR_bound n i j)
    _ ≤ μ ^ n * normE + C * μ ^ n := add_le_add le_rfl (hB_le n)
    _ = c₂ * μ ^ n := by dsimp only [c₂]; ring

/-- **Asymptotic `Θ(μ^n)` entrywise-maximum growth for nonnegative matrices with a simple dominant
eigenvalue**: if `M : Matrix ι ι ℝ` is entrywise nonnegative and `μ` is a simple dominant
eigenvalue of `M`, then there exist `c₁ > 0` and `c₂ > 0` such that for all `n : ℕ`, some entry of
`M ^ n` is at least `c₁ * μ ^ n` and every entry of `M ^ n` is at most `c₂ * μ ^ n`. -/
theorem pow_entryMax_theta_of_nonneg_of_simple_dominant {M : Matrix ι ι ℝ}
    (hnn : ∀ i j, 0 ≤ M i j) {μ : ℝ} (hμ : IsSimpleDominantEigenvalue M μ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ n : ℕ, (∃ i j : ι, c₁ * μ ^ n ≤ (M ^ n) i j) ∧
        (∀ i j : ι, (M ^ n) i j ≤ c₂ * μ ^ n) := by
  obtain ⟨c₂, hc₂_pos, hupper_abs⟩ := pow_entryMax_O_of_simple_dominant hμ
  have hupper (n : ℕ) (i j : ι) : (M ^ n) i j ≤ c₂ * μ ^ n := by
    have h := hupper_abs n i j
    rwa [abs_of_nonneg (Matrix.pow_apply_nonneg hnn n i j)] at h
  obtain ⟨Eμ, R, B, hEμ_ne, hdecomp, _, hR_bound, hB_lim⟩ :=
    exists_complex_spectral_decomp_of_simple_dominant hμ
  have hE_entry : ∃ i₀ j₀ : ι, Eμ i₀ j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hEμ_ne (Matrix.ext hall)
  obtain ⟨i₀, j₀, hi₀j₀⟩ := hE_entry
  let δ : ℝ := ‖Eμ i₀ j₀‖
  have hδ_pos : 0 < δ := norm_pos_iff.mpr hi₀j₀
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_order.mp hB_lim).2 (δ / 2) (half_pos hδ_pos))
  have hμ_root : M.charpoly.IsRoot μ := hμ.isLargestPosEigenvalue.2.1
  obtain ⟨v, hv0, hMv⟩ := exists_mulVec_eq_smul_iff_isRoot_charpoly.mpr hμ_root
  have hpow_mulVec (n : ℕ) : (M ^ n) *ᵥ v = μ ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hMv, smul_smul, pow_succ]
  have hpow_ne (n : ℕ) : M ^ n ≠ 0 := by
    intro h0
    have hmul : (M ^ n) *ᵥ v = 0 := by rw [h0, Matrix.zero_mulVec]
    rw [hpow_mulVec n] at hmul
    exact smul_ne_zero (pow_ne_zero n hμ.1.ne') hv0 hmul
  have hex_pos : ∀ n : ℕ, ∃ p : ι × ι, 0 < (M ^ n) p.1 p.2 := fun n ↦ by
    obtain ⟨i, j, hij⟩ := exists_entry_ne_zero_of_ne_zero (hpow_ne n)
    exact ⟨(i, j), lt_of_le_of_ne (Matrix.pow_apply_nonneg hnn n i j) hij.symm⟩
  choose p₀ hp₀ using hex_pos
  let idx : ℕ → ι × ι := fun n ↦ if n < N₀ then p₀ n else (i₀, j₀)
  let a : ℕ → ℝ := fun n ↦ (M ^ n) (idx n).1 (idx n).2
  have htail (n : ℕ) (hn : N₀ ≤ n) : (δ / 2) * μ ^ n ≤ a n := by
    have hn_not : ¬ n < N₀ := not_lt.mpr hn
    dsimp only [a, idx]
    simp only [hn_not, ↓reduceIte]
    have hentry : (((M ^ n) i₀ j₀ : ℝ) : ℂ) = (μ : ℂ) ^ n * Eμ i₀ j₀ + (R n) i₀ j₀ := by
      have hmap : ((M.map Complex.ofReal) ^ n) i₀ j₀ = (((M ^ n) i₀ j₀ : ℝ) : ℂ) := by
        rw [map_ofReal_pow, Matrix.map_apply]
      rw [← hmap, hdecomp n, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hrev : μ ^ n * δ ≤ (M ^ n) i₀ j₀ + ‖(R n) i₀ j₀‖ := by
      have heq_sub : (μ : ℂ) ^ n * Eμ i₀ j₀ = (((M ^ n) i₀ j₀ : ℝ) : ℂ) - (R n) i₀ j₀ :=
        eq_sub_of_add_eq hentry.symm
      calc μ ^ n * δ
          = ‖(μ : ℂ) ^ n * Eμ i₀ j₀‖ := by
              rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμ.1]
        _ = ‖(((M ^ n) i₀ j₀ : ℝ) : ℂ) - (R n) i₀ j₀‖ := congrArg norm heq_sub
        _ ≤ ‖(((M ^ n) i₀ j₀ : ℝ) : ℂ)‖ + ‖(R n) i₀ j₀‖ := norm_sub_le _ _
        _ = (M ^ n) i₀ j₀ + ‖(R n) i₀ j₀‖ := by
            rw [Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (Matrix.pow_apply_nonneg hnn n i₀ j₀)]
    have hR_lt : ‖(R n) i₀ j₀‖ < (δ / 2) * μ ^ n := by
      have h1 : B n < (δ / 2) * μ ^ n := (div_lt_iff₀ (pow_pos hμ.1 n)).mp (hN₀ n hn)
      exact (hR_bound n i₀ j₀).trans_lt h1
    linarith
  have ha_pos (n : ℕ) : 0 < a n := by
    rcases lt_or_ge n N₀ with hn | hn
    · dsimp only [a, idx]
      simp only [hn, ↓reduceIte]
      exact hp₀ n
    · exact lt_of_lt_of_le (mul_pos (half_pos hδ_pos) (pow_pos hμ.1 n)) (htail n hn)
  obtain ⟨c₁, hc₁_pos, hc₁_le⟩ :=
    exists_pos_min_prefix_and_tail hμ.1 (half_pos hδ_pos) ha_pos htail
  exact ⟨c₁, c₂, hc₁_pos, hc₂_pos, fun n ↦ ⟨⟨(idx n).1, (idx n).2, hc₁_le n⟩, hupper n⟩⟩

end PowerGrowth

end Papers.arxiv_2509_18944
