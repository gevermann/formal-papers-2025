module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "p-adic Ghobber-Jaming
   Uncertainty Principle", arXiv:2506.18913, https://arxiv.org/abs/2506.18913. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18913.PadicHilbertBasis
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Data.Finset.Prod

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# $p$-adic Ghobber--Jaming Uncertainty Principle

This module formalizes the $p$-adic Ghobber--Jaming uncertainty principle and its
supporting subset projection estimates (`\label{PVP}` and `\label{RT}`) from Section 2 of
K. Mahesh Krishna, *p-adic Ghobber-Jaming Uncertainty Principle* (`arXiv:2506.18913`, source
`P-ADIC_GHOBBER-JAMING.tex`), built directly on
`Papers.arxiv_2506_18913.PadicHilbertBasis` and `PaperLib.Analysis.NormedSpace.PadicHilbert`
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2506_18913.padicSubsetNorm`, `Papers.arxiv_2506_18913.padicProj`,
  `Papers.arxiv_2506_18913.padicProjCLM`: subset seminorms `‖x‖_{S, τ}`, orthogonal coordinate
  projections `P_S`, and their continuous linear map counterparts.
* `Papers.arxiv_2506_18913.padicCrossCoherence`,
  `Papers.arxiv_2506_18913.norm_padicCrossProj_le`,
  `Papers.arxiv_2506_18913.opNorm_padicCrossProj_le`: cross-basis coherence `max_{j∈M, k∈N}
  |⟨τ_j, ω_k⟩|` and the operator-norm bound `‖P_N V P_M‖ ≤ max_{j∈M, k∈N} |⟨τ_j, ω_k⟩|`.
* `Papers.arxiv_2506_18913.padicSupport_lower_bound`,
  `Papers.arxiv_2506_18913.padicSupport_lower_bound_opNorm`: lower bound on `‖y‖_{Nᶜ, ω}` for
  vectors supported on `M` in basis `τ`.
* `Papers.arxiv_2506_18913.padicGhobberJaming_uncertainty`,
  `Papers.arxiv_2506_18913.padicGhobberJaming_uncertainty_opNorm`,
  `Papers.arxiv_2506_18913.padicGhobberJaming_uncertainty_via_opNorm`,
  `Papers.arxiv_2506_18913.padicGhobberJaming_support_uniqueness`,
  `Papers.arxiv_2506_18913.padicGhobberJaming_uncertainty_sup'`: the $p$-adic Ghobber--Jaming
  uncertainty principle and its support uniqueness corollary.
* `Papers.arxiv_2506_18913.padicGhobberJaming_witness_padicThree`: explicit non-vacuity witness
  on `Fin 2 → ℚ_[3]` constructed via Hensel's lemma with coherence `1 / 3 ∈ (0, 1)`.

## Source correspondence

- Subset projections and subset norms (lines 252--266): `padicSubsetNorm`, `padicProj`,
  `padicProjCLM`, `norm_padicProj_eq`, `padicProj_comp_unitary_norm`.
- Cross-projection bound (`\label{PVP}`, lines 267--279): `padicCrossCoherence`,
  `norm_padicCrossProj_le`, `opNorm_padicCrossProj_le`.
- Support-restricted lower bound (`\label{RT}`, lines 280--294): `padicSupport_lower_bound`,
  `padicSupport_lower_bound_opNorm`.
- $p$-adic Ghobber--Jaming Uncertainty Principle (`\label{PGJ}`, lines 240--250 and 295--310):
  `padicGhobberJaming_uncertainty`, `padicGhobberJaming_uncertainty_opNorm`,
  `padicGhobberJaming_uncertainty_via_opNorm`, `padicGhobberJaming_support_uniqueness`,
  `padicGhobberJaming_uncertainty_sup'`.

## Formalization Notes

None for lines 240--310.
-/

public section

namespace Papers.arxiv_2506_18913

open scoped NNReal

/-! ### Private bilinear helpers -/

section PadicInnerHelpers

variable {K X : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
  [NormedSpace.PadicInnerProductSpace K X]

private theorem padicInner_add_left (x y z : X) :
    NormedSpace.padicInner K (x + y) z =
      NormedSpace.padicInner K x z + NormedSpace.padicInner K y z :=
  NormedSpace.PadicInnerProductSpace.isPadicInnerProduct_padicInner.add_left x y z

private theorem padicInner_smul_left (c : K) (x y : X) :
    NormedSpace.padicInner K (c • x) y = c * NormedSpace.padicInner K x y :=
  NormedSpace.PadicInnerProductSpace.isPadicInnerProduct_padicInner.smul_left c x y

private theorem padicInner_sum_left {κ : Type*} (s : Finset κ) (f : κ → X) (y : X) :
    NormedSpace.padicInner K (∑ i ∈ s, f i) y =
      ∑ i ∈ s, NormedSpace.padicInner K (f i) y :=
  NormedSpace.PadicInnerProductSpace.isPadicInnerProduct_padicInner.sum_left s f y

private theorem padicInner_pi_eq {K' ι' : Type*} [NormedField K'] [IsUltrametricDist K']
    [Fintype ι'] (a b : ι' → K') :
    NormedSpace.padicInner K' a b = NormedSpace.piPadicInner a b :=
  NormedSpace.padicInner_pi_apply a b

end PadicInnerHelpers

/-! ### Subset norms and coordinate projections -/

/-- The subset supremum norm `‖x‖_{S, τ} = sup_{j ∈ S} ‖padicInner K x (τ j)‖` on `X`,
vanishing when `S = ∅`. -/
noncomputable def padicSubsetNorm (K : Type*) {X ι : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
    [NormedSpace.PadicInnerProductSpace K X] (τ : Module.Basis ι K X) (S : Finset ι)
    (x : X) : ℝ :=
  ((S.sup fun j ↦ ‖NormedSpace.padicInner K x (τ j)‖₊ : ℝ≥0) : ℝ)

section SubsetNormAPI

variable {K X ι : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
  [NormedSpace.PadicInnerProductSpace K X]

/-- Definitional unfolding of `padicSubsetNorm`. -/
theorem padicSubsetNorm_def (τ : Module.Basis ι K X) (S : Finset ι) (x : X) :
    padicSubsetNorm K τ S x =
      ((S.sup fun j ↦ ‖NormedSpace.padicInner K x (τ j)‖₊ : ℝ≥0) : ℝ) := by
  rfl

/-- Nonnegativity of `padicSubsetNorm`. -/
theorem padicSubsetNorm_nonneg (τ : Module.Basis ι K X) (S : Finset ι) (x : X) :
    0 ≤ padicSubsetNorm K τ S x := by
  rw [padicSubsetNorm_def]
  exact NNReal.coe_nonneg _

/-- Each coordinate inner product on `S` is bounded by `padicSubsetNorm K τ S x`. -/
theorem norm_padicInner_le_padicSubsetNorm (τ : Module.Basis ι K X) {S : Finset ι} {j : ι}
    (hj : j ∈ S) (x : X) :
    ‖NormedSpace.padicInner K x (τ j)‖ ≤ padicSubsetNorm K τ S x := by
  rw [padicSubsetNorm_def]
  exact_mod_cast Finset.le_sup (f := fun i ↦ ‖NormedSpace.padicInner K x (τ i)‖₊) hj

/-- In any $p$-adic orthonormal basis, `padicSubsetNorm K τ S x ≤ ‖x‖`. -/
theorem padicSubsetNorm_le_norm {τ : Module.Basis ι K X} (hτ : IsPadicOrthonormalBasis K τ)
    (S : Finset ι) (x : X) :
    padicSubsetNorm K τ S x ≤ ‖x‖ := by
  rw [padicSubsetNorm_def, ← coe_nnNorm]
  refine NNReal.coe_le_coe.mpr (Finset.sup_le fun j _ ↦ ?_)
  rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm]
  exact (NormedSpace.PadicInnerProductSpace.norm_padicInner_le (K := K) x (τ j)).trans
    (mul_le_of_le_one_right (norm_nonneg x) (hτ.norm_le_one j))

/-- If all coordinate inner products of `x` on `S` vanish, then `padicSubsetNorm K τ S x = 0`. -/
theorem padicSubsetNorm_eq_zero_of_forall (τ : Module.Basis ι K X) {S : Finset ι} {x : X}
    (h : ∀ j ∈ S, NormedSpace.padicInner K x (τ j) = 0) :
    padicSubsetNorm K τ S x = 0 := by
  refine le_antisymm ?_ (padicSubsetNorm_nonneg τ S x)
  rw [padicSubsetNorm_def]
  exact_mod_cast Finset.sup_le fun j hj ↦ by simp [h j hj]

/-- Equivalence characterizing vanishing of `padicSubsetNorm K τ S x`. -/
theorem padicSubsetNorm_eq_zero_iff (τ : Module.Basis ι K X) {S : Finset ι} {x : X} :
    padicSubsetNorm K τ S x = 0 ↔ ∀ j ∈ S, NormedSpace.padicInner K x (τ j) = 0 := by
  refine ⟨fun h j hj ↦ ?_, padicSubsetNorm_eq_zero_of_forall τ⟩
  have hle : ‖NormedSpace.padicInner K x (τ j)‖ ≤ 0 := by
    simpa [h] using norm_padicInner_le_padicSubsetNorm τ hj x
  exact norm_le_zero_iff.mp hle

/-- Nonempty `Finset.sup'` form of `padicSubsetNorm`. -/
theorem padicSubsetNorm_eq_sup' (τ : Module.Basis ι K X) {S : Finset ι} (hS : S.Nonempty)
    (x : X) :
    padicSubsetNorm K τ S x = S.sup' hS fun j ↦ ‖NormedSpace.padicInner K x (τ j)‖ := by
  rw [padicSubsetNorm_def]
  refine le_antisymm ?_ ?_
  · obtain ⟨j₀, hj₀, hj₀eq⟩ := S.exists_mem_eq_sup' hS
      fun j ↦ ‖NormedSpace.padicInner K x (τ j)‖₊
    rw [← Finset.sup'_eq_sup hS, hj₀eq]
    exact Finset.le_sup' (fun j ↦ ‖NormedSpace.padicInner K x (τ j)‖) hj₀
  · refine Finset.sup'_le hS _ fun j hj ↦ ?_
    exact_mod_cast Finset.le_sup (f := fun i ↦ ‖NormedSpace.padicInner K x (τ i)‖₊) hj

end SubsetNormAPI

/-- The subset coordinate projection `P_S x = ∑ j ∈ S, padicInner K x (τ j) • τ j`. -/
noncomputable def padicProj (K : Type*) {X ι : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
    [NormedSpace.PadicInnerProductSpace K X] (τ : Module.Basis ι K X) (S : Finset ι) :
    X →ₗ[K] X where
  toFun x := ∑ j ∈ S, NormedSpace.padicInner K x (τ j) • τ j
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [padicInner_add_left, add_smul]
  map_smul' c x := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [padicInner_smul_left, smul_smul]

section ProjAPI

variable {K X ι : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
  [NormedSpace.PadicInnerProductSpace K X]

/-- Definitional formula for `padicProj`. -/
theorem padicProj_def (τ : Module.Basis ι K X) (S : Finset ι) (x : X) :
    padicProj K τ S x = ∑ j ∈ S, NormedSpace.padicInner K x (τ j) • τ j := by
  rfl

/-- Evaluation of `padicProj K τ S` on a vector `x`. -/
@[simp]
theorem padicProj_apply (τ : Module.Basis ι K X) (S : Finset ι) (x : X) :
    padicProj K τ S x = ∑ j ∈ S, NormedSpace.padicInner K x (τ j) • τ j := by
  rfl

/-- In a $p$-adic orthonormal basis, the coordinate inner products of `padicProj K τ M x` vanish
outside `M`. -/
theorem padicInner_padicProj_of_notMem {τ : Module.Basis ι K X}
    (hτ : IsPadicOrthonormalBasis K τ) {M : Finset ι} {j : ι} (hj : j ∉ M) (x : X) :
    NormedSpace.padicInner K (padicProj K τ M x) (τ j) = 0 := by
  rw [padicProj_apply, padicInner_sum_left]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
  rw [padicInner_smul_left, hτ.inner_ne hij, mul_zero]

/-- In a $p$-adic orthonormal basis, `‖padicProj K τ S x‖ = padicSubsetNorm K τ S x`. -/
theorem norm_padicProj_eq {τ : Module.Basis ι K X} (hτ : IsPadicOrthonormalBasis K τ)
    (S : Finset ι) (x : X) :
    ‖padicProj K τ S x‖ = padicSubsetNorm K τ S x := by
  classical
  refine le_antisymm ?_ ?_
  · rw [padicProj_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (padicSubsetNorm_nonneg τ S x) fun j hj ↦ ?_
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hτ.norm_le_one j)).trans
      (norm_padicInner_le_padicSubsetNorm τ hj x)
  · rw [padicSubsetNorm_def, ← coe_nnNorm]
    refine NNReal.coe_le_coe.mpr (Finset.sup_le fun k hk ↦ ?_)
    rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm]
    have hinner : NormedSpace.padicInner K (padicProj K τ S x) (τ k) =
        NormedSpace.padicInner K x (τ k) := by
      rw [padicProj_apply, padicInner_sum_left]
      refine (Finset.sum_eq_single_of_mem k hk fun j _ hjk ↦ ?_).trans ?_
      · rw [padicInner_smul_left, hτ.inner_ne hjk, mul_zero]
      · rw [padicInner_smul_left, hτ.inner_self k, mul_one]
    rw [← hinner]
    exact (NormedSpace.PadicInnerProductSpace.norm_padicInner_le (K := K)
      (padicProj K τ S x) (τ k)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (hτ.norm_le_one k))

/-- Complementary subset projection decomposition `P_{Sᶜ} x + P_S x = x`. -/
theorem padicProj_compl_add [Fintype ι] [DecidableEq ι] {τ : Module.Basis ι K X}
    (hτ : IsPadicOrthonormalBasis K τ) (S : Finset ι) (x : X) :
    padicProj K τ Sᶜ x + padicProj K τ S x = x := by
  rw [padicProj_apply, padicProj_apply, Finset.sum_compl_add_sum, ← hτ.fourier_expansion x]

/-- Complementary subset projection identity `P_S x = x - P_{Sᶜ} x`. -/
theorem padicProj_eq_sub_compl [Fintype ι] [DecidableEq ι] {τ : Module.Basis ι K X}
    (hτ : IsPadicOrthonormalBasis K τ) (S : Finset ι) (x : X) :
    padicProj K τ S x = x - padicProj K τ Sᶜ x :=
  eq_sub_iff_add_eq'.mpr (padicProj_compl_add hτ S x)

/-- Contraction bound for subset projections: `‖padicProj K τ S x‖ ≤ ‖x‖`. -/
theorem norm_padicProj_le {τ : Module.Basis ι K X} (hτ : IsPadicOrthonormalBasis K τ)
    (S : Finset ι) (x : X) :
    ‖padicProj K τ S x‖ ≤ ‖x‖ := by
  rw [norm_padicProj_eq hτ S x]
  exact padicSubsetNorm_le_norm hτ S x

/-- A vector whose `τ`-coefficients vanish outside `M` is fixed by `padicProj K τ M`. -/
theorem padicProj_eq_self_of_supp [Finite ι] {τ : Module.Basis ι K X}
    (hτ : IsPadicOrthonormalBasis K τ) {M : Finset ι} {y : X}
    (hy : ∀ j ∉ M, NormedSpace.padicInner K y (τ j) = 0) :
    padicProj K τ M y = y := by
  let _ := Fintype.ofFinite ι
  rw [padicProj_apply]
  calc
    ∑ j ∈ M, NormedSpace.padicInner K y (τ j) • τ j
      = ∑ j : ι, NormedSpace.padicInner K y (τ j) • τ j :=
        Finset.sum_subset (Finset.subset_univ M) fun j _ hjM ↦ by rw [hy j hjM, zero_smul]
    _ = y := (hτ.fourier_expansion y).symm

/-- For the unitary map `V = hω.unitaryEquiv hτ` sending `ω` to `τ`, `‖P_S (V x)‖` equals
`padicSubsetNorm K ω S x`. -/
theorem padicProj_comp_unitary_norm [Fintype ι] {τ ω : Module.Basis ι K X}
    (hτ : IsPadicOrthonormalBasis K τ) (hω : IsPadicOrthonormalBasis K ω)
    (S : Finset ι) (x : X) :
    ‖padicProj K τ S (hω.unitaryEquiv hτ x)‖ = padicSubsetNorm K ω S x := by
  rw [norm_padicProj_eq hτ S (hω.unitaryEquiv hτ x)]
  simp only [padicSubsetNorm_def]
  congr 1
  refine Finset.sup_congr rfl fun j _ ↦ ?_
  rw [IsPadicOrthonormalBasis.unitaryEquiv_apply, hτ.inner_sum_smul_left]

end ProjAPI

/-- Continuous linear map version of `padicProj K τ S`. -/
noncomputable def padicProjCLM (K : Type*) {X ι : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
    [NormedSpace.PadicInnerProductSpace K X] (τ : Module.Basis ι K X) (S : Finset ι) :
    X →L[K] X :=
  (padicProj K τ S).mkContinuous
    (((S.sup fun j : ι ↦ ‖τ j‖₊ ^ 2 : ℝ≥0) : ℝ)) fun x ↦ by
      rw [padicProj_apply]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg x)) fun j hj ↦ ?_
      rw [norm_smul]
      have hinner := NormedSpace.PadicInnerProductSpace.norm_padicInner_le (K := K) x (τ j)
      have hle : ‖τ j‖ ^ 2 ≤ ((S.sup fun i : ι ↦ ‖τ i‖₊ ^ 2 : ℝ≥0) : ℝ) := by
        have hsup := Finset.le_sup (f := fun i : ι ↦ ‖τ i‖₊ ^ 2) hj
        exact_mod_cast hsup
      calc
        ‖NormedSpace.padicInner K x (τ j)‖ * ‖τ j‖
          ≤ (‖x‖ * ‖τ j‖) * ‖τ j‖ := mul_le_mul_of_nonneg_right hinner (norm_nonneg _)
        _ = ‖τ j‖ ^ 2 * ‖x‖ := by ring
        _ ≤ ((S.sup fun i : ι ↦ ‖τ i‖₊ ^ 2 : ℝ≥0) : ℝ) * ‖x‖ :=
          mul_le_mul_of_nonneg_right hle (norm_nonneg x)

section ProjCLMAPI

variable {K X ι : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
  [NormedSpace.PadicInnerProductSpace K X]

/-- Definitional evaluation formula for `padicProjCLM`. -/
theorem padicProjCLM_def (τ : Module.Basis ι K X) (S : Finset ι) (x : X) :
    padicProjCLM K τ S x = padicProj K τ S x := by
  rfl

/-- Application of `padicProjCLM K τ S` agrees with `padicProj K τ S`. -/
@[simp]
theorem padicProjCLM_apply (τ : Module.Basis ι K X) (S : Finset ι) (x : X) :
    padicProjCLM K τ S x = padicProj K τ S x := by
  rfl

end ProjCLMAPI

section ProjCLMOpNorm

variable {K X ι : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
  [NormedSpace.PadicInnerProductSpace K X]

/-- Over a nontrivially normed field, `‖padicProjCLM K τ S‖ ≤ 1`. -/
theorem norm_padicProjCLM_le_one {τ : Module.Basis ι K X}
    (hτ : IsPadicOrthonormalBasis K τ) (S : Finset ι) :
    ‖padicProjCLM K τ S‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa only [padicProjCLM_apply, one_mul] using norm_padicProj_le hτ S x

end ProjCLMOpNorm

/-! ### Cross-coherence and cross-projection bounds -/

/-- The cross-coherence `sup_{j ∈ M, k ∈ N} ‖padicInner K (τ j) (ω k)‖` of two bases `τ`, `ω`
on finite index subsets `M, N : Finset ι`, vanishing when `M ×ˢ N` is empty. -/
noncomputable def padicCrossCoherence (K : Type*) {X ι : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
    [NormedSpace.PadicInnerProductSpace K X] (τ ω : Module.Basis ι K X)
    (M N : Finset ι) : ℝ :=
  (((M ×ˢ N).sup fun p : ι × ι ↦ ‖NormedSpace.padicInner K (τ p.1) (ω p.2)‖₊ : ℝ≥0) : ℝ)

section CrossProjection

variable {K X ι : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
  [NormedSpace.PadicInnerProductSpace K X]

/-- Definitional unfolding of `padicCrossCoherence`. -/
theorem padicCrossCoherence_def (τ ω : Module.Basis ι K X) (M N : Finset ι) :
    padicCrossCoherence K τ ω M N =
      (((M ×ˢ N).sup fun p : ι × ι ↦ ‖NormedSpace.padicInner K (τ p.1) (ω p.2)‖₊ : ℝ≥0) : ℝ) := by
  rfl

/-- Nonnegativity of `padicCrossCoherence`. -/
theorem padicCrossCoherence_nonneg (τ ω : Module.Basis ι K X) (M N : Finset ι) :
    0 ≤ padicCrossCoherence K τ ω M N := by
  rw [padicCrossCoherence_def]
  exact NNReal.coe_nonneg _

/-- Any pair `(j, k) ∈ M × N` satisfies `‖padicInner K (τ j) (ω k)‖ ≤ padicCrossCoherence`. -/
theorem norm_padicInner_le_padicCrossCoherence (τ ω : Module.Basis ι K X) {M N : Finset ι}
    {j k : ι} (hj : j ∈ M) (hk : k ∈ N) :
    ‖NormedSpace.padicInner K (τ j) (ω k)‖ ≤ padicCrossCoherence K τ ω M N := by
  rw [padicCrossCoherence_def]
  have hmem : (j, k) ∈ M ×ˢ N := Finset.mem_product.mpr ⟨hj, hk⟩
  have hsup := Finset.le_sup
    (f := fun p : ι × ι ↦ ‖NormedSpace.padicInner K (τ p.1) (ω p.2)‖₊) hmem
  exact_mod_cast hsup

/-- Nonempty `Finset.sup'` form of `padicCrossCoherence`. -/
theorem padicCrossCoherence_eq_sup' (τ ω : Module.Basis ι K X) {M N : Finset ι}
    (hMN : (M ×ˢ N).Nonempty) :
    padicCrossCoherence K τ ω M N =
      (M ×ˢ N).sup' hMN fun p : ι × ι ↦ ‖NormedSpace.padicInner K (τ p.1) (ω p.2)‖ := by
  rw [padicCrossCoherence_def]
  refine le_antisymm ?_ ?_
  · obtain ⟨p₀, hp₀, hp₀eq⟩ := (M ×ˢ N).exists_mem_eq_sup' hMN
      fun p : ι × ι ↦ ‖NormedSpace.padicInner K (τ p.1) (ω p.2)‖₊
    rw [← Finset.sup'_eq_sup hMN, hp₀eq]
    exact Finset.le_sup' (fun p : ι × ι ↦ ‖NormedSpace.padicInner K (τ p.1) (ω p.2)‖) hp₀
  · refine Finset.sup'_le hMN _ fun p hp ↦ ?_
    exact_mod_cast Finset.le_sup
      (f := fun q : ι × ι ↦ ‖NormedSpace.padicInner K (τ q.1) (ω q.2)‖₊) hp

/-- Pointwise cross-projection bound `‖P_N (V (P_M x))‖ ≤ padicCrossCoherence K τ ω M N * ‖x‖`
for `V = hω.unitaryEquiv hτ`. -/
theorem norm_padicCrossProj_le [Fintype ι] {τ ω : Module.Basis ι K X}
    (hτ : IsPadicOrthonormalBasis K τ) (hω : IsPadicOrthonormalBasis K ω)
    (M N : Finset ι) (x : X) :
    ‖padicProj K τ N (hω.unitaryEquiv hτ (padicProj K τ M x))‖ ≤
      padicCrossCoherence K τ ω M N * ‖x‖ := by
  rw [norm_padicProj_eq hτ N _, padicSubsetNorm_def]
  have hnonneg : 0 ≤ padicCrossCoherence K τ ω M N * ‖x‖ :=
    mul_nonneg (padicCrossCoherence_nonneg τ ω M N) (norm_nonneg x)
  lift padicCrossCoherence K τ ω M N * ‖x‖ to ℝ≥0 using hnonneg with C hC
  refine NNReal.coe_le_coe.mpr (Finset.sup_le fun k hk ↦ ?_)
  rw [← NNReal.coe_le_coe, coe_nnNorm, hC]
  have hcoeff : NormedSpace.padicInner K (hω.unitaryEquiv hτ (padicProj K τ M x)) (τ k) =
      ∑ j ∈ M, NormedSpace.padicInner K x (τ j) * NormedSpace.padicInner K (τ j) (ω k) := by
    rw [padicProj_apply, map_sum, padicInner_sum_left]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, padicInner_smul_left, IsPadicOrthonormalBasis.unitaryEquiv_apply,
      hτ.inner_sum_smul_left]
  rw [hcoeff]
  have hbound : 0 ≤ padicCrossCoherence K τ ω M N * padicSubsetNorm K τ M x :=
    mul_nonneg (padicCrossCoherence_nonneg τ ω M N) (padicSubsetNorm_nonneg τ M x)
  refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hbound fun j hj ↦ ?_).trans ?_
  · rw [norm_mul]
    exact mul_le_mul (norm_padicInner_le_padicSubsetNorm τ hj x)
      (norm_padicInner_le_padicCrossCoherence τ ω hj hk)
      (norm_nonneg _) (padicSubsetNorm_nonneg τ M x) |>.trans_eq (mul_comm _ _)
  · exact mul_le_mul_of_nonneg_left (padicSubsetNorm_le_norm hτ M x)
      (padicCrossCoherence_nonneg τ ω M N)

end CrossProjection

section CrossProjectionOpNorm

variable {K X ι : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
  [NormedSpace.PadicInnerProductSpace K X]

/-- Operator-norm cross-projection bound `‖P_N ∘L V ∘L P_M‖ ≤ padicCrossCoherence K τ ω M N`
for `V = hω.unitaryEquiv hτ`. -/
theorem opNorm_padicCrossProj_le [Fintype ι] {τ ω : Module.Basis ι K X}
    (hτ : IsPadicOrthonormalBasis K τ) (hω : IsPadicOrthonormalBasis K ω)
    (M N : Finset ι) :
    ‖(padicProjCLM K τ N).comp
        ((hω.unitaryEquiv hτ).toLinearIsometry.toContinuousLinearMap.comp
          (padicProjCLM K τ M))‖ ≤
      padicCrossCoherence K τ ω M N :=
  ContinuousLinearMap.opNorm_le_bound _ (padicCrossCoherence_nonneg τ ω M N) fun x ↦ by
    simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, padicProjCLM_apply] using
      norm_padicCrossProj_le hτ hω M N x

end CrossProjectionOpNorm

/-! ### Support-restricted lower bounds -/

section SupportLowerBound

variable {K X ι : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
  [NormedSpace.PadicInnerProductSpace K X]

/-- Support-restricted lower bound: if `y` is supported on `M` in basis `τ`, then
`(1 - padicCrossCoherence K τ ω M N) * ‖y‖ ≤ padicSubsetNorm K ω Nᶜ y`. -/
theorem padicSupport_lower_bound [Fintype ι] [DecidableEq ι] {τ ω : Module.Basis ι K X}
    (hτ : IsPadicOrthonormalBasis K τ) (hω : IsPadicOrthonormalBasis K ω)
    (M N : Finset ι) {y : X} (hy : ∀ j ∉ M, NormedSpace.padicInner K y (τ j) = 0) :
    (1 - padicCrossCoherence K τ ω M N) * ‖y‖ ≤ padicSubsetNorm K ω Nᶜ y := by
  have hproj : padicProj K τ M y = y := padicProj_eq_self_of_supp hτ hy
  have hcross : ‖padicProj K τ N (hω.unitaryEquiv hτ y)‖ ≤
      padicCrossCoherence K τ ω M N * ‖y‖ := by
    simpa only [hproj] using norm_padicCrossProj_le hτ hω M N y
  have hsub : padicProj K τ Nᶜ (hω.unitaryEquiv hτ y) =
      hω.unitaryEquiv hτ y - padicProj K τ N (hω.unitaryEquiv hτ y) := by
    simpa only [compl_compl] using padicProj_eq_sub_compl hτ Nᶜ (hω.unitaryEquiv hτ y)
  calc
    (1 - padicCrossCoherence K τ ω M N) * ‖y‖
      = ‖y‖ - padicCrossCoherence K τ ω M N * ‖y‖ := by ring
    _ ≤ ‖y‖ - ‖padicProj K τ N (hω.unitaryEquiv hτ y)‖ := sub_le_sub_left hcross ‖y‖
    _ = ‖hω.unitaryEquiv hτ y‖ - ‖padicProj K τ N (hω.unitaryEquiv hτ y)‖ := by
        rw [(hω.unitaryEquiv hτ).norm_map y]
    _ ≤ ‖hω.unitaryEquiv hτ y - padicProj K τ N (hω.unitaryEquiv hτ y)‖ := norm_sub_norm_le _ _
    _ = ‖padicProj K τ Nᶜ (hω.unitaryEquiv hτ y)‖ := by rw [← hsub]
    _ = padicSubsetNorm K ω Nᶜ y := padicProj_comp_unitary_norm hτ hω Nᶜ y

end SupportLowerBound

section SupportLowerBoundOpNorm

variable {K X ι : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
  [NormedSpace.PadicInnerProductSpace K X]

/-- Operator-norm support-restricted lower bound: if `y` is supported on `M` in basis `τ`, then
`(1 - ‖P_N ∘L V ∘L P_M‖) * ‖y‖ ≤ padicSubsetNorm K ω Nᶜ y`. -/
theorem padicSupport_lower_bound_opNorm [Fintype ι] [DecidableEq ι]
    {τ ω : Module.Basis ι K X} (hτ : IsPadicOrthonormalBasis K τ)
    (hω : IsPadicOrthonormalBasis K ω) (M N : Finset ι) {y : X}
    (hy : ∀ j ∉ M, NormedSpace.padicInner K y (τ j) = 0) :
    (1 - ‖(padicProjCLM K τ N).comp
        ((hω.unitaryEquiv hτ).toLinearIsometry.toContinuousLinearMap.comp
          (padicProjCLM K τ M))‖) * ‖y‖ ≤
      padicSubsetNorm K ω Nᶜ y := by
  let T := (padicProjCLM K τ N).comp
    ((hω.unitaryEquiv hτ).toLinearIsometry.toContinuousLinearMap.comp (padicProjCLM K τ M))
  have hproj : padicProj K τ M y = y := padicProj_eq_self_of_supp hτ hy
  have hcross : ‖padicProj K τ N (hω.unitaryEquiv hτ y)‖ ≤ ‖T‖ * ‖y‖ := by
    have hT : ‖T y‖ ≤ ‖T‖ * ‖y‖ := T.le_opNorm y
    simpa only [T, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, padicProjCLM_apply, hproj] using hT
  have hsub : padicProj K τ Nᶜ (hω.unitaryEquiv hτ y) =
      hω.unitaryEquiv hτ y - padicProj K τ N (hω.unitaryEquiv hτ y) := by
    simpa only [compl_compl] using padicProj_eq_sub_compl hτ Nᶜ (hω.unitaryEquiv hτ y)
  calc
    (1 - ‖T‖) * ‖y‖ = ‖y‖ - ‖T‖ * ‖y‖ := by ring
    _ ≤ ‖y‖ - ‖padicProj K τ N (hω.unitaryEquiv hτ y)‖ := sub_le_sub_left hcross ‖y‖
    _ = ‖hω.unitaryEquiv hτ y‖ - ‖padicProj K τ N (hω.unitaryEquiv hτ y)‖ := by
        rw [(hω.unitaryEquiv hτ).norm_map y]
    _ ≤ ‖hω.unitaryEquiv hτ y - padicProj K τ N (hω.unitaryEquiv hτ y)‖ := norm_sub_norm_le _ _
    _ = ‖padicProj K τ Nᶜ (hω.unitaryEquiv hτ y)‖ := by rw [← hsub]
    _ = padicSubsetNorm K ω Nᶜ y := padicProj_comp_unitary_norm hτ hω Nᶜ y

end SupportLowerBoundOpNorm

/-! ### $p$-adic Ghobber--Jaming uncertainty principle -/

section UncertaintyPrinciple

variable {K X ι : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
  [NormedSpace.PadicInnerProductSpace K X]

private theorem padicGhobberJaming_uncertainty_of_bound [Fintype ι] [DecidableEq ι]
    {τ ω : Module.Basis ι K X} (hτ : IsPadicOrthonormalBasis K τ)
    (hω : IsPadicOrthonormalBasis K ω) (M N : Finset ι) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (x : X)
    (hRT : (1 - c) * ‖padicProj K τ M x‖ ≤ padicSubsetNorm K ω Nᶜ (padicProj K τ M x)) :
    ‖x‖ ≤ (1 / (1 - c)) * max (padicSubsetNorm K τ Mᶜ x) (padicSubsetNorm K ω Nᶜ x) := by
  let V := hω.unitaryEquiv hτ
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc1
  have h1c_le : 1 - c ≤ 1 := sub_le_self 1 hc0
  have h_inv_ge : 1 ≤ 1 / (1 - c) := one_le_one_div h1c_pos h1c_le
  have h_PM_le : ‖padicProj K τ M x‖ ≤ (1 / (1 - c)) *
      padicSubsetNorm K ω Nᶜ (padicProj K τ M x) := by
    calc
      ‖padicProj K τ M x‖
        = (1 / (1 - c)) * ((1 - c) * ‖padicProj K τ M x‖) := by
          field_simp [h1c_pos.ne']
      _ ≤ (1 / (1 - c)) * padicSubsetNorm K ω Nᶜ (padicProj K τ M x) :=
          mul_le_mul_of_nonneg_left hRT (by positivity)
  have h_PNc_le : padicSubsetNorm K ω Nᶜ (padicProj K τ M x) ≤
      max (‖padicProj K τ Nᶜ (V x)‖) (‖padicProj K τ Mᶜ x‖) := by
    rw [← padicProj_comp_unitary_norm hτ hω Nᶜ (padicProj K τ M x),
      padicProj_eq_sub_compl hτ M x, map_sub, map_sub, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
    rw [norm_neg]
    refine max_le (le_max_left _ _) ?_
    exact ((norm_padicProj_le hτ Nᶜ _).trans_eq (V.norm_map _)).trans (le_max_right _ _)
  have h_PM_max : ‖padicProj K τ M x‖ ≤
      (1 / (1 - c)) * max (‖padicProj K τ Mᶜ x‖) (‖padicProj K τ Nᶜ (V x)‖) := by
    refine h_PM_le.trans ?_
    rw [max_comm]
    exact mul_le_mul_of_nonneg_left h_PNc_le (by positivity)
  have h_PMc_le : ‖padicProj K τ Mᶜ x‖ ≤
      (1 / (1 - c)) * max (‖padicProj K τ Mᶜ x‖) (‖padicProj K τ Nᶜ (V x)‖) := by
    calc
      ‖padicProj K τ Mᶜ x‖
        ≤ (1 / (1 - c)) * ‖padicProj K τ Mᶜ x‖ :=
          le_mul_of_one_le_left (norm_nonneg _) h_inv_ge
      _ ≤ (1 / (1 - c)) * max (‖padicProj K τ Mᶜ x‖) (‖padicProj K τ Nᶜ (V x)‖) :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  calc
    ‖x‖ = ‖padicProj K τ Mᶜ x + padicProj K τ M x‖ := by rw [padicProj_compl_add hτ M x]
    _ ≤ max (‖padicProj K τ Mᶜ x‖) (‖padicProj K τ M x‖) :=
        IsUltrametricDist.norm_add_le_max _ _
    _ ≤ (1 / (1 - c)) * max (‖padicProj K τ Mᶜ x‖) (‖padicProj K τ Nᶜ (V x)‖) :=
        max_le h_PMc_le h_PM_max
    _ = (1 / (1 - c)) * max (padicSubsetNorm K τ Mᶜ x) (padicSubsetNorm K ω Nᶜ x) := by
        rw [norm_padicProj_eq hτ Mᶜ x, padicProj_comp_unitary_norm hτ hω Nᶜ x]

/-- **$p$-adic Ghobber--Jaming Uncertainty Principle**: if `τ` and `ω` are $p$-adic orthonormal
bases of `X` and `padicCrossCoherence K τ ω M N < 1`, then every `x : X` satisfies
`‖x‖ ≤ (1 - padicCrossCoherence K τ ω M N)⁻¹ * max (padicSubsetNorm K τ Mᶜ x)
(padicSubsetNorm K ω Nᶜ x)`. -/
theorem padicGhobberJaming_uncertainty [Fintype ι] [DecidableEq ι]
    {τ ω : Module.Basis ι K X} (hτ : IsPadicOrthonormalBasis K τ)
    (hω : IsPadicOrthonormalBasis K ω) (M N : Finset ι)
    (hMN : padicCrossCoherence K τ ω M N < 1) (x : X) :
    ‖x‖ ≤ (1 / (1 - padicCrossCoherence K τ ω M N)) *
      max (padicSubsetNorm K τ Mᶜ x) (padicSubsetNorm K ω Nᶜ x) :=
  padicGhobberJaming_uncertainty_of_bound hτ hω M N
    (padicCrossCoherence_nonneg τ ω M N) hMN x
    (padicSupport_lower_bound hτ hω M N fun _ hj ↦
      padicInner_padicProj_of_notMem hτ hj x)

/-- **Support uniqueness corollary**: under `padicCrossCoherence K τ ω M N < 1`, any vector `x`
supported on `M` in basis `τ` and supported on `N` in basis `ω` must equal `0`. -/
theorem padicGhobberJaming_support_uniqueness [Finite ι] {τ ω : Module.Basis ι K X}
    (hτ : IsPadicOrthonormalBasis K τ) (hω : IsPadicOrthonormalBasis K ω)
    (M N : Finset ι) (hMN : padicCrossCoherence K τ ω M N < 1) {x : X}
    (hxτ : ∀ j ∉ M, NormedSpace.padicInner K x (τ j) = 0)
    (hxω : ∀ k ∉ N, NormedSpace.padicInner K x (ω k) = 0) :
    x = 0 := by
  classical
  let _ := Fintype.ofFinite ι
  have hM : padicSubsetNorm K τ Mᶜ x = 0 :=
    padicSubsetNorm_eq_zero_of_forall τ fun j hj ↦ hxτ j (Finset.mem_compl.mp hj)
  have hN : padicSubsetNorm K ω Nᶜ x = 0 :=
    padicSubsetNorm_eq_zero_of_forall ω fun k hk ↦ hxω k (Finset.mem_compl.mp hk)
  have hnorm := padicGhobberJaming_uncertainty hτ hω M N hMN x
  rw [hM, hN, max_self, mul_zero] at hnorm
  exact norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg x))

/-- Nonempty `Finset.sup'` form of the $p$-adic Ghobber--Jaming uncertainty principle when
`M ×ˢ N`, `Mᶜ`, and `Nᶜ` are nonempty. -/
theorem padicGhobberJaming_uncertainty_sup' [Fintype ι] [DecidableEq ι]
    {τ ω : Module.Basis ι K X} (hτ : IsPadicOrthonormalBasis K τ)
    (hω : IsPadicOrthonormalBasis K ω) {M N : Finset ι}
    (hMN_ne : (M ×ˢ N).Nonempty) (hMc : Mᶜ.Nonempty) (hNc : Nᶜ.Nonempty)
    (hMN : (M ×ˢ N).sup' hMN_ne
      (fun p : ι × ι ↦ ‖NormedSpace.padicInner K (τ p.1) (ω p.2)‖) < 1)
    (x : X) :
    ‖x‖ ≤ (1 / (1 - (M ×ˢ N).sup' hMN_ne
        (fun p : ι × ι ↦ ‖NormedSpace.padicInner K (τ p.1) (ω p.2)‖))) *
      max (Mᶜ.sup' hMc fun j ↦ ‖NormedSpace.padicInner K x (τ j)‖)
        (Nᶜ.sup' hNc fun k ↦ ‖NormedSpace.padicInner K x (ω k)‖) := by
  rw [← padicCrossCoherence_eq_sup' τ ω hMN_ne] at hMN ⊢
  rw [← padicSubsetNorm_eq_sup' τ hMc x, ← padicSubsetNorm_eq_sup' ω hNc x]
  exact padicGhobberJaming_uncertainty hτ hω M N hMN x

end UncertaintyPrinciple

section UncertaintyPrincipleOpNorm

variable {K X ι : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
  [NormedSpace.PadicInnerProductSpace K X]

/-- Intermediate operator-norm uncertainty bound over a nontrivially normed ultrametric field:
if `‖P_N ∘L V ∘L P_M‖ < 1`, then `‖x‖ ≤ (1 / (1 - ‖P_N ∘L V ∘L P_M‖)) * max ‖x‖_{Mᶜ,τ}
‖x‖_{Nᶜ,ω}`. -/
theorem padicGhobberJaming_uncertainty_opNorm [Fintype ι] [DecidableEq ι]
    {τ ω : Module.Basis ι K X} (hτ : IsPadicOrthonormalBasis K τ)
    (hω : IsPadicOrthonormalBasis K ω) (M N : Finset ι)
    (hOp : ‖(padicProjCLM K τ N).comp
        ((hω.unitaryEquiv hτ).toLinearIsometry.toContinuousLinearMap.comp
          (padicProjCLM K τ M))‖ < 1)
    (x : X) :
    ‖x‖ ≤ (1 / (1 - ‖(padicProjCLM K τ N).comp
        ((hω.unitaryEquiv hτ).toLinearIsometry.toContinuousLinearMap.comp
          (padicProjCLM K τ M))‖)) *
      max (padicSubsetNorm K τ Mᶜ x) (padicSubsetNorm K ω Nᶜ x) :=
  padicGhobberJaming_uncertainty_of_bound hτ hω M N (norm_nonneg _) hOp x
    (padicSupport_lower_bound_opNorm hτ hω M N fun _ hj ↦
      padicInner_padicProj_of_notMem hτ hj x)

/-- Derivation of the $p$-adic Ghobber--Jaming uncertainty inequality from the intermediate
operator-norm bound via `opNorm_padicCrossProj_le`. -/
theorem padicGhobberJaming_uncertainty_via_opNorm [Fintype ι] [DecidableEq ι]
    {τ ω : Module.Basis ι K X} (hτ : IsPadicOrthonormalBasis K τ)
    (hω : IsPadicOrthonormalBasis K ω) (M N : Finset ι)
    (hMN : padicCrossCoherence K τ ω M N < 1) (x : X) :
    ‖x‖ ≤ (1 / (1 - padicCrossCoherence K τ ω M N)) *
      max (padicSubsetNorm K τ Mᶜ x) (padicSubsetNorm K ω Nᶜ x) := by
  let T := (padicProjCLM K τ N).comp
    ((hω.unitaryEquiv hτ).toLinearIsometry.toContinuousLinearMap.comp (padicProjCLM K τ M))
  have hTle : ‖T‖ ≤ padicCrossCoherence K τ ω M N := opNorm_padicCrossProj_le hτ hω M N
  have hOp : ‖T‖ < 1 := hTle.trans_lt hMN
  have h1MN : 0 < 1 - padicCrossCoherence K τ ω M N := sub_pos.mpr hMN
  have hden : 1 - padicCrossCoherence K τ ω M N ≤ 1 - ‖T‖ := sub_le_sub_left hTle 1
  have hfrac : 1 / (1 - ‖T‖) ≤ 1 / (1 - padicCrossCoherence K τ ω M N) :=
    one_div_le_one_div_of_le h1MN hden
  have hmax : 0 ≤ max (padicSubsetNorm K τ Mᶜ x) (padicSubsetNorm K ω Nᶜ x) :=
    le_max_of_le_left (padicSubsetNorm_nonneg τ Mᶜ x)
  exact (padicGhobberJaming_uncertainty_opNorm hτ hω M N hOp x).trans
    (mul_le_mul_of_nonneg_right hfrac hmax)

end UncertaintyPrincipleOpNorm

/-! ### Non-vacuity witness on `Fin 2 → ℚ_[3]` via Hensel's lemma -/

section Witness

local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private noncomputable def padicThreeWitnessEquiv (b : ℚ_[3]) (hb : b ^ 2 = -8) :
    (Fin 2 → ℚ_[3]) ≃ₗ[ℚ_[3]] (Fin 2 → ℚ_[3]) :=
  let L : (Fin 2 → ℚ_[3]) →ₗ[ℚ_[3]] (Fin 2 → ℚ_[3]) :=
    { toFun := fun c ↦ ![3 * c 0 - b * c 1, b * c 0 + 3 * c 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp [smul_eq_mul] <;> ring }
  let R : (Fin 2 → ℚ_[3]) →ₗ[ℚ_[3]] (Fin 2 → ℚ_[3]) :=
    { toFun := fun x ↦ ![3 * x 0 + b * x 1, -b * x 0 + 3 * x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp [smul_eq_mul] <;> ring }
  LinearEquiv.ofLinearMap L R
    (LinearMap.ext fun x ↦ by
      ext i
      fin_cases i <;> simp [L, R]
      · linear_combination x 0 * hb
      · linear_combination x 1 * hb)
    (LinearMap.ext fun c ↦ by
      ext i
      fin_cases i <;> simp [L, R]
      · linear_combination c 0 * hb
      · linear_combination c 1 * hb)

private noncomputable def padicThreeWitnessBasis (b : ℚ_[3]) (hb : b ^ 2 = -8) :
    Module.Basis (Fin 2) ℚ_[3] (Fin 2 → ℚ_[3]) :=
  (Pi.basisFun ℚ_[3] (Fin 2)).map (padicThreeWitnessEquiv b hb)

private theorem padicThreeWitnessBasis_zero (b : ℚ_[3]) (hb : b ^ 2 = -8) :
    padicThreeWitnessBasis b hb 0 = ![3, b] := by
  ext i
  fin_cases i <;> simp [padicThreeWitnessBasis, padicThreeWitnessEquiv]

private theorem padicThreeWitnessBasis_one (b : ℚ_[3]) (hb : b ^ 2 = -8) :
    padicThreeWitnessBasis b hb 1 = ![-b, 3] := by
  ext i
  fin_cases i <;> simp [padicThreeWitnessBasis, padicThreeWitnessEquiv]

private theorem isPadicOrthonormalBasis_padicThreeWitness (b : ℚ_[3]) (hb : b ^ 2 = -8)
    (hbnorm : ‖b‖ = 1) :
    IsPadicOrthonormalBasis ℚ_[3] (padicThreeWitnessBasis b hb) := by
  have h3norm : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by
    simpa using Padic.norm_p (p := 3)
  have h3le : ‖(3 : ℚ_[3])‖ ≤ 1 := by rw [h3norm]; norm_num
  rw [isPadicOrthonormalBasis_iff]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j k hjk ↦ ?_⟩
  · fin_cases j <;> dsimp
    · rw [padicThreeWitnessBasis_zero]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
      fin_cases i <;> simp [h3le, hbnorm]
    · rw [padicThreeWitnessBasis_one]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
      fin_cases i <;> simp [h3le, hbnorm]
  · fin_cases j <;> dsimp
    · rw [padicThreeWitnessBasis_zero, NormedSpace.piPadicInner_def, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination hb
    · rw [padicThreeWitnessBasis_one, NormedSpace.piPadicInner_def, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination hb
  · fin_cases j <;> fin_cases k <;> dsimp
    · exact absurd rfl hjk
    · rw [padicThreeWitnessBasis_zero, padicThreeWitnessBasis_one, NormedSpace.piPadicInner_def,
        Fin.sum_univ_two]
      simp [mul_comm]
    · rw [padicThreeWitnessBasis_one, padicThreeWitnessBasis_zero, NormedSpace.piPadicInner_def,
        Fin.sum_univ_two]
      simp [mul_comm, neg_mul]
    · exact absurd rfl hjk

/-- **Non-vacuity witness on `Fin 2 → ℚ_[3]`**: via Hensel's lemma on `X^2 + 8` at `1 : ℤ_[3]`,
there exist `b : ℚ_[3]` (`b^2 = -8`, `‖b‖ = 1`) and a $p$-adic orthonormal basis `ω` with
`ω 0 = ![3, b]` and `ω 1 = ![-b, 3]` whose cross-coherence against `Pi.basisFun ℚ_[3] (Fin 2)` on
`{0}`, `{0}` equals `1 / 3 ∈ (0, 1)`, yielding a nontrivial $p$-adic Ghobber--Jaming inequality. -/
theorem padicGhobberJaming_witness_padicThree :
    ∃ (b : ℚ_[3]) (ω : Module.Basis (Fin 2) ℚ_[3] (Fin 2 → ℚ_[3])),
      b ^ 2 = -8 ∧ ‖b‖ = 1 ∧
      ω 0 = ![3, b] ∧ ω 1 = ![-b, 3] ∧
      IsPadicOrthonormalBasis ℚ_[3] ω ∧
      0 < padicCrossCoherence ℚ_[3] (Pi.basisFun ℚ_[3] (Fin 2)) ω {0} {0} ∧
      padicCrossCoherence ℚ_[3] (Pi.basisFun ℚ_[3] (Fin 2)) ω {0} {0} = 1 / 3 ∧
      padicCrossCoherence ℚ_[3] (Pi.basisFun ℚ_[3] (Fin 2)) ω {0} {0} < 1 ∧
      ∀ x : Fin 2 → ℚ_[3],
        ‖x‖ ≤ (1 / (1 - padicCrossCoherence ℚ_[3] (Pi.basisFun ℚ_[3] (Fin 2)) ω {0} {0})) *
          max (padicSubsetNorm ℚ_[3] (Pi.basisFun ℚ_[3] (Fin 2)) {0}ᶜ x)
            (padicSubsetNorm ℚ_[3] ω {0}ᶜ x) := by
  let F : Polynomial ℤ_[3] := Polynomial.X ^ 2 + Polynomial.C 8
  have haeval : F.aeval (1 : ℤ_[3]) = (9 : ℤ_[3]) := by
    simp only [F, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply]
    norm_num
  have hderiv : F.derivative.aeval (1 : ℤ_[3]) = (2 : ℤ_[3]) := by
    simp only [F, Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_C,
      add_zero, Nat.cast_ofNat, map_mul]
    norm_num
  have hnorm9 : ‖(9 : ℤ_[3])‖ = (9 : ℝ)⁻¹ := by
    have h9 : (9 : ℤ_[3]) = (3 : ℤ_[3]) ^ 2 := by norm_num
    have h3 : ‖(3 : ℤ_[3])‖ = (3 : ℝ)⁻¹ := by
      change ‖((3 : ℤ_[3]) : ℚ_[3])‖ = (3 : ℝ)⁻¹
      exact_mod_cast Padic.norm_p (p := 3)
    rw [h9, norm_pow, h3]
    norm_num
  have hnorm2 : ‖(2 : ℤ_[3])‖ = 1 := by
    change ‖((2 : ℕ) : ℚ_[3])‖ = 1
    rw [Padic.norm_natCast_eq_one_iff]
    decide
  have hhensel : ‖F.aeval (1 : ℤ_[3])‖ < ‖F.derivative.aeval (1 : ℤ_[3])‖ ^ 2 := by
    rw [haeval, hderiv, hnorm9, hnorm2]
    norm_num
  obtain ⟨z, hz, hz_dist, -, -⟩ := hensels_lemma hhensel
  have hbz : (z : ℚ_[3]) ^ 2 = -8 := by
    have hz' : z ^ 2 + ((8 : ℕ) : ℤ_[3]) = 0 := by
      simpa only [F, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
        Algebra.algebraMap_self, RingHom.id_apply, Nat.cast_ofNat] using hz
    have hcast := congrArg ((↑) : ℤ_[3] → ℚ_[3]) hz'
    rw [PadicInt.coe_add, PadicInt.coe_pow, PadicInt.coe_natCast, PadicInt.coe_zero] at hcast
    norm_num at hcast
    linear_combination hcast
  have hbnorm : ‖(z : ℚ_[3])‖ = 1 := by
    have hlt : ‖(z : ℚ_[3]) - 1‖ < 1 := by
      have hcoe : (z : ℚ_[3]) - 1 = ((z - 1 : ℤ_[3]) : ℚ_[3]) := by push_cast; rfl
      rw [hcoe, PadicInt.norm_coe]
      simpa [hderiv, hnorm2] using hz_dist
    have hsub : ‖(z : ℚ_[3]) - 1‖ < ‖(1 : ℚ_[3])‖ := by simpa only [norm_one] using hlt
    have hadd : (z : ℚ_[3]) = ((z : ℚ_[3]) - 1) + 1 := by ring
    rw [hadd, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hsub.ne, norm_one]
    exact max_eq_right hlt.le
  let b : ℚ_[3] := z
  let ω := padicThreeWitnessBasis b hbz
  have hω : IsPadicOrthonormalBasis ℚ_[3] ω :=
    isPadicOrthonormalBasis_padicThreeWitness b hbz hbnorm
  have hτ : IsPadicOrthonormalBasis ℚ_[3] (Pi.basisFun ℚ_[3] (Fin 2)) :=
    isPadicOrthonormalBasis_piBasisFun_padic 3 2
  have hcoher : padicCrossCoherence ℚ_[3] (Pi.basisFun ℚ_[3] (Fin 2)) ω {0} {0} = 1 / 3 := by
    rw [padicCrossCoherence_def]
    have hprod : ({0} : Finset (Fin 2)) ×ˢ ({0} : Finset (Fin 2)) = {(0, 0)} := by decide
    rw [hprod, Finset.sup_singleton, coe_nnNorm]
    have h00 : NormedSpace.padicInner ℚ_[3] (Pi.basisFun ℚ_[3] (Fin 2) 0) (ω 0) = 3 := by
      rw [padicInner_pi_eq, NormedSpace.piPadicInner_def, Fin.sum_univ_two,
        Pi.basisFun_apply, padicThreeWitnessBasis_zero]
      simp
    rw [h00]
    simpa [one_div] using Padic.norm_p (p := 3)
  have hlt1 : padicCrossCoherence ℚ_[3] (Pi.basisFun ℚ_[3] (Fin 2)) ω {0} {0} < 1 := by
    rw [hcoher]; norm_num
  refine ⟨b, ω, hbz, hbnorm, padicThreeWitnessBasis_zero b hbz,
    padicThreeWitnessBasis_one b hbz, hω, ?_, hcoher, hlt1, fun x ↦ ?_⟩
  · rw [hcoher]; norm_num
  · exact padicGhobberJaming_uncertainty hτ hω {0} {0} hlt1 x

end Witness

end Papers.arxiv_2506_18913
