module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Konstantin Storozhuk,
"Disjointly almost trivial unbounded functionals", arXiv:2512.07227 (2025-12-08),
https://arxiv.org/abs/2512.07227. Original paper copyright (c) 2025 Konstantin Storozhuk,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.SetTheory.Cardinal.Continuum
public import Papers.arxiv_2512_07227.UltrafilterSubspace

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Continuum Codimension of Free-Ultrafilter Subspaces in `ℓ^p`

This module formalizes the uncountable and continuum-cardinality codimension bounds for the
ultrafilter zero-set subspace `lp.ultrafilterZeroSubmodule` in `ℓ^p(ℕ, ℝ)` and on arbitrary
infinite index types `α`:

1. **Finite zero sets lie outside `V_F`**: whenever `F` is a free ultrafilter on `α`, no element
   `x : ℓ^p(α, ℝ)` with finite zero set `{i : α | x i = 0}` belongs to
   `lp.ultrafilterZeroSubmodule α p F`.
2. **Exponential sequences on `ℕ`**: for `p ≠ 0` and `α < 0`, the geometric sequence
   `lp.expSeq p hp α hα` (`n ↦ 2 ^ (n * α)`) belongs to `ℓ^p(ℕ, ℝ)`. Any nontrivial finite linear
   combination of distinct exponential sequences is eventually nonzero, hence has finite zero set
   and avoids `lp.ultrafilterZeroSubmodule ℕ p F` for every free ultrafilter `F`. Consequently, the
   quotient classes are `ℝ`-linearly independent, giving
   `continuum ≤ Module.rank ℝ (ℓ^p(ℕ, ℝ) ⧸ V_F)`, uncountable rank, and infinite codimension
   (`¬ Module.Finite ℝ (ℓ^p(ℕ, ℝ) ⧸ V_F)`).
3. **Arbitrary infinite index sets**: pushing forward via any embedding `e : ℕ ↪ α` extends these
   disjointness and continuum-codimension bounds to `ℓ^p(α, ℝ)` for every infinite type `α` in any
   universe, both for free ultrafilters containing `Set.range e` and for pushforwards `F.map e`.

## Main declarations

- `Papers.arxiv_2512_07227.lp.notMem_ultrafilterZeroSubmodule_of_finite_zeroSet`,
  `Papers.arxiv_2512_07227.lp.notMem_ultrafilterZeroSubmodule_of_eventually_ne_zero`
- `Papers.arxiv_2512_07227.lp.expSeq`, `Papers.arxiv_2512_07227.lp.expSeq_def`,
  `Papers.arxiv_2512_07227.lp.expSeq_apply`, `Papers.arxiv_2512_07227.lp.expSeq_pos`
- `Papers.arxiv_2512_07227.lp.eventually_ne_zero_linearCombination_expSeq`,
  `Papers.arxiv_2512_07227.lp.finite_zeroSet_linearCombination_expSeq`,
  `Papers.arxiv_2512_07227.lp.linearCombination_expSeq_notMem_ultrafilterZeroSubmodule`,
  `Papers.arxiv_2512_07227.lp.linearIndependent_expSeq`,
  `Papers.arxiv_2512_07227.lp.linearIndependent_mkQ_expSeq`,
  `Papers.arxiv_2512_07227.lp.continuum_le_rank_quotient_ultrafilterZeroSubmodule_nat`,
  `Papers.arxiv_2512_07227.lp.aleph0_lt_rank_quotient_ultrafilterZeroSubmodule_nat`,
  `Papers.arxiv_2512_07227.lp.not_finite_quotient_ultrafilterZeroSubmodule_nat`,
  `Papers.arxiv_2512_07227.lp.exists_subspace_infinite_codim_disjoint_nat`
- `Papers.arxiv_2512_07227.lp.embedSeq`, `Papers.arxiv_2512_07227.lp.embedSeq_def`,
  `Papers.arxiv_2512_07227.lp.embedSeq_apply_embedding`,
  `Papers.arxiv_2512_07227.lp.embedSeq_apply_of_notMem`,
  `Papers.arxiv_2512_07227.lp.embedSeq_apply`, `Papers.arxiv_2512_07227.lp.embedSeq_injective`,
  `Papers.arxiv_2512_07227.lp.isFree_map_embedding`,
  `Papers.arxiv_2512_07227.lp.notMem_ultrafilterZeroSubmodule_embedSeq_of_finite_zeroSet`,
  `Papers.arxiv_2512_07227.lp.linearIndependent_mkQ_embedSeq_expSeq`,
  `Papers.arxiv_2512_07227.lp.continuum_le_rank_quotient_ultrafilterZeroSubmodule_of_mem_range`,
  `Papers.arxiv_2512_07227.lp.not_finite_quotient_ultrafilterZeroSubmodule_of_mem_range`,
  `Papers.arxiv_2512_07227.lp.continuum_le_rank_quotient_ultrafilterZeroSubmodule_map`,
  `Papers.arxiv_2512_07227.lp.not_finite_quotient_ultrafilterZeroSubmodule_map`,
  `Papers.arxiv_2512_07227.lp.exists_free_ultrafilter_infinite_codim_disjoint`,
  `Papers.arxiv_2512_07227.lp.exists_subspace_infinite_codim_disjoint`

## Source correspondence

- `main.tex` (`arXiv:2512.07227`, 2025-12-08):
  - Theorem 1 (infinite and continuum codimension of $V_{\mathcal{F}}$ on $l_p(\mathbb{N})$ via
    $x^\alpha = (2^{n\alpha})$ for $\alpha < 0$, and exception-one disjointness):
    `Papers.arxiv_2512_07227.lp.notMem_ultrafilterZeroSubmodule_of_finite_zeroSet`,
    `Papers.arxiv_2512_07227.lp.expSeq`,
    `Papers.arxiv_2512_07227.lp.eventually_ne_zero_linearCombination_expSeq`,
    `Papers.arxiv_2512_07227.lp.linearCombination_expSeq_notMem_ultrafilterZeroSubmodule`,
    `Papers.arxiv_2512_07227.lp.linearIndependent_expSeq`,
    `Papers.arxiv_2512_07227.lp.linearIndependent_mkQ_expSeq`,
    `Papers.arxiv_2512_07227.lp.continuum_le_rank_quotient_ultrafilterZeroSubmodule_nat`,
    `Papers.arxiv_2512_07227.lp.aleph0_lt_rank_quotient_ultrafilterZeroSubmodule_nat`,
    `Papers.arxiv_2512_07227.lp.not_finite_quotient_ultrafilterZeroSubmodule_nat`,
    `Papers.arxiv_2512_07227.lp.exists_subspace_infinite_codim_disjoint_nat`.
  - Remark 2 (validity of Theorem 1 on function spaces over an arbitrary infinite set):
    `Papers.arxiv_2512_07227.lp.embedSeq`, `Papers.arxiv_2512_07227.lp.isFree_map_embedding`,
    `Papers.arxiv_2512_07227.lp.notMem_ultrafilterZeroSubmodule_embedSeq_of_finite_zeroSet`,
    `Papers.arxiv_2512_07227.lp.linearIndependent_mkQ_embedSeq_expSeq`,
    `Papers.arxiv_2512_07227.lp.continuum_le_rank_quotient_ultrafilterZeroSubmodule_of_mem_range`,
    `Papers.arxiv_2512_07227.lp.not_finite_quotient_ultrafilterZeroSubmodule_of_mem_range`,
    `Papers.arxiv_2512_07227.lp.continuum_le_rank_quotient_ultrafilterZeroSubmodule_map`,
    `Papers.arxiv_2512_07227.lp.not_finite_quotient_ultrafilterZeroSubmodule_map`,
    `Papers.arxiv_2512_07227.lp.exists_free_ultrafilter_infinite_codim_disjoint`,
    `Papers.arxiv_2512_07227.lp.exists_subspace_infinite_codim_disjoint`.

## Formalization Notes

None.
-/

@[expose] public section

open Cardinal Filter Set
open scoped ENNReal lp

namespace Papers.arxiv_2512_07227

namespace lp

section FiniteZeroSet

/-- For a free ultrafilter `F` on `α`, no element of `ℓ^p(α, ℝ)` with finite zero set lies in
`ultrafilterZeroSubmodule α p F`. -/
theorem notMem_ultrafilterZeroSubmodule_of_finite_zeroSet (α : Type*) (p : ℝ≥0∞)
    {F : Ultrafilter α} (hF : F.IsFree) {x : ℓ^p(α, ℝ)} (hx : {i : α | x i = 0}.Finite) :
    x ∉ ultrafilterZeroSubmodule α p F := by
  rw [mem_ultrafilterZeroSubmodule_iff]
  exact (Ultrafilter.isFree_iff_notMem_of_finite F).mp hF _ hx

/-- On `ℕ`, any element of `ℓ^p(ℕ, ℝ)` that is eventually nonzero at infinity avoids
`ultrafilterZeroSubmodule ℕ p F` for every free ultrafilter `F`. -/
theorem notMem_ultrafilterZeroSubmodule_of_eventually_ne_zero {p : ℝ≥0∞} {F : Ultrafilter ℕ}
    (hF : F.IsFree) {x : ℓ^p(ℕ, ℝ)} (hx : ∀ᶠ n in Filter.atTop, x n ≠ 0) :
    x ∉ ultrafilterZeroSubmodule ℕ p F := by
  refine notMem_ultrafilterZeroSubmodule_of_finite_zeroSet ℕ p hF ?_
  rw [← Nat.cofinite_eq_atTop] at hx
  simpa only [Filter.eventually_cofinite, not_not] using hx

end FiniteZeroSet

section ExponentialSequences

/-- For `p ≠ 0` and `a < 0`, the geometric sequence `n ↦ 2 ^ (n * a)` satisfies `Memℓp _ p`. -/
theorem memℓp_expSeq {p : ℝ≥0∞} (hp : p ≠ 0) {a : ℝ} (ha : a < 0) :
    Memℓp (fun n : ℕ ↦ (2 : ℝ) ^ ((n : ℝ) * a)) p := by
  refine Memℓp.of_norm_le_geometric (C := 1) (r := (2 : ℝ) ^ a)
    (Real.rpow_nonneg (by norm_num) a) (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two ha)
    (fun n ↦ ?_) hp
  have hpow : (2 : ℝ) ^ ((n : ℝ) * a) = ((2 : ℝ) ^ a) ^ n := by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  rw [hpow, one_mul, Real.norm_of_nonneg (pow_nonneg (Real.rpow_nonneg (by norm_num) a) n)]

/-- For `p ≠ 0` and `a < 0`, the geometric sequence `n ↦ 2 ^ (n * a)` viewed as an element of
`ℓ^p(ℕ, ℝ)`. -/
noncomputable def expSeq (p : ℝ≥0∞) (hp : p ≠ 0) (a : ℝ) (ha : a < 0) : ℓ^p(ℕ, ℝ) :=
  ⟨fun n : ℕ ↦ (2 : ℝ) ^ ((n : ℝ) * a), memℓp_expSeq hp ha⟩

/-- Function-level unfolding of `lp.expSeq`. -/
theorem expSeq_def (p : ℝ≥0∞) (hp : p ≠ 0) (a : ℝ) (ha : a < 0) :
    (expSeq p hp a ha : ℕ → ℝ) = fun n : ℕ ↦ (2 : ℝ) ^ ((n : ℝ) * a) :=
  rfl

/-- Coordinate evaluation of `lp.expSeq p hp a ha` at `n : ℕ`. -/
@[simp, grind =]
theorem expSeq_apply (p : ℝ≥0∞) (hp : p ≠ 0) (a : ℝ) (ha : a < 0) (n : ℕ) :
    expSeq p hp a ha n = (2 : ℝ) ^ ((n : ℝ) * a) :=
  rfl

/-- Every coordinate of `lp.expSeq p hp a ha` is strictly positive. -/
theorem expSeq_pos (p : ℝ≥0∞) (hp : p ≠ 0) (a : ℝ) (ha : a < 0) (n : ℕ) :
    0 < expSeq p hp a ha n :=
  Real.rpow_pos_of_pos two_pos _

/-- Any nontrivial finite `ℝ`-linear combination of distinct exponential sequences `lp.expSeq` is
eventually nonzero as `n → ∞`. -/
theorem eventually_ne_zero_linearCombination_expSeq {p : ℝ≥0∞} (hp : p ≠ 0)
    {l : Set.Iio (0 : ℝ) →₀ ℝ} (hl : l ≠ 0) :
    ∀ᶠ n in Filter.atTop,
      (Finsupp.linearCombination ℝ (fun a : Set.Iio (0 : ℝ) ↦ expSeq p hp a.1 a.2) l) n ≠ 0 := by
  have hne : l.support.Nonempty := Finsupp.support_nonempty_iff.mpr hl
  let aMax : Set.Iio (0 : ℝ) := l.support.max' hne
  have haMax_mem : aMax ∈ l.support := Finset.max'_mem _ hne
  have hc : l aMax ≠ 0 := Finsupp.mem_support_iff.mp haMax_mem
  let tailRatio : ℕ → ℝ := fun n ↦
    ∑ a ∈ l.support.erase aMax, l a * ((2 : ℝ) ^ (a.1 - aMax.1)) ^ n
  have htail_zero : Filter.Tendsto tailRatio Filter.atTop (nhds 0) := by
    have hzero_sum : (0 : ℝ) = ∑ _a ∈ l.support.erase aMax, (0 : ℝ) := by simp
    rw [hzero_sum]
    refine tendsto_finsetSum _ fun a ha ↦ ?_
    have hne_a : a ≠ aMax := (Finset.mem_erase.mp ha).1
    have hmem_a : a ∈ l.support := (Finset.mem_erase.mp ha).2
    have hlt_a : a.1 < aMax.1 :=
      lt_of_le_of_ne (Finset.le_max' l.support a hmem_a) (Subtype.coe_ne_coe.mpr hne_a)
    have hr0 : 0 ≤ (2 : ℝ) ^ (a.1 - aMax.1) := Real.rpow_nonneg (by norm_num) _
    have hr1 : (2 : ℝ) ^ (a.1 - aMax.1) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hlt_a)
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (l a)
  have hlim : Filter.Tendsto (fun n ↦ l aMax + tailRatio n) Filter.atTop (nhds (l aMax)) := by
    simpa only [add_zero] using tendsto_const_nhds.add htail_zero
  filter_upwards [hlim.eventually_ne hc] with n hn
  have hfactor : ∀ a : Set.Iio (0 : ℝ),
      (2 : ℝ) ^ ((n : ℝ) * a.1) = (2 : ℝ) ^ ((n : ℝ) * aMax.1) * ((2 : ℝ) ^ (a.1 - aMax.1)) ^ n :=
    fun a ↦ by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (a.1 - aMax.1)) n, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add two_pos, mul_comm (a.1 - aMax.1) (n : ℝ)]
      congr 1
      ring
  have hval :
      (Finsupp.linearCombination ℝ (fun a : Set.Iio (0 : ℝ) ↦ expSeq p hp a.1 a.2) l) n =
        (2 : ℝ) ^ ((n : ℝ) * aMax.1) * (l aMax + tailRatio n) := by
    have hsum :
        (Finsupp.linearCombination ℝ (fun a : Set.Iio (0 : ℝ) ↦ expSeq p hp a.1 a.2) l) n =
          ∑ a ∈ l.support, l a * (2 : ℝ) ^ ((n : ℝ) * a.1) := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      change (∑ a ∈ l.support, l a • expSeq p hp a.1 a.2 : ℓ^p(ℕ, ℝ)) n = _
      rw [lp.coeFn_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      change (l a • expSeq p hp a.1 a.2 : ℓ^p(ℕ, ℝ)) n = _
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      exact congrArg (l a * ·) (expSeq_apply p hp a.1 a.2 n)
    rw [hsum, ← Finset.add_sum_erase _ _ haMax_mem, mul_add, Finset.mul_sum]
    rw [hfactor aMax, sub_self, Real.rpow_zero, one_pow, mul_one, mul_comm (l aMax)]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hfactor a]
    ring
  rw [hval]
  exact mul_ne_zero (Real.rpow_pos_of_pos two_pos _).ne' hn

/-- Any nontrivial finite `ℝ`-linear combination of distinct exponential sequences `lp.expSeq` has
a finite zero set in `ℕ`. -/
theorem finite_zeroSet_linearCombination_expSeq {p : ℝ≥0∞} (hp : p ≠ 0)
    {l : Set.Iio (0 : ℝ) →₀ ℝ} (hl : l ≠ 0) :
    {n : ℕ | (Finsupp.linearCombination ℝ
      (fun a : Set.Iio (0 : ℝ) ↦ expSeq p hp a.1 a.2) l) n = 0}.Finite := by
  have hev := eventually_ne_zero_linearCombination_expSeq hp hl
  rw [← Nat.cofinite_eq_atTop] at hev
  simpa only [Filter.eventually_cofinite, not_not] using hev

/-- No nontrivial finite `ℝ`-linear combination of the exponential sequences `lp.expSeq` belongs
to `ultrafilterZeroSubmodule ℕ p F` for any free ultrafilter `F` on `ℕ`. -/
theorem linearCombination_expSeq_notMem_ultrafilterZeroSubmodule {p : ℝ≥0∞} (hp : p ≠ 0)
    {F : Ultrafilter ℕ} (hF : F.IsFree) {l : Set.Iio (0 : ℝ) →₀ ℝ} (hl : l ≠ 0) :
    Finsupp.linearCombination ℝ (fun a : Set.Iio (0 : ℝ) ↦ expSeq p hp a.1 a.2) l ∉
      ultrafilterZeroSubmodule ℕ p F :=
  notMem_ultrafilterZeroSubmodule_of_eventually_ne_zero hF
    (eventually_ne_zero_linearCombination_expSeq hp hl)

/-- The exponential sequences `lp.expSeq p hp a ha` (`a < 0`) are `ℝ`-linearly independent in
`ℓ^p(ℕ, ℝ)`. -/
theorem linearIndependent_expSeq {p : ℝ≥0∞} (hp : p ≠ 0) :
    LinearIndependent ℝ (fun a : Set.Iio (0 : ℝ) ↦ expSeq p hp a.1 a.2) := by
  rw [linearIndependent_iff]
  intro l hl
  by_contra hne
  have hnot := linearCombination_expSeq_notMem_ultrafilterZeroSubmodule hp
    (Ultrafilter.isFree_hyperfilter ℕ) hne
  rw [hl] at hnot
  exact hnot (ultrafilterZeroSubmodule ℕ p (Filter.hyperfilter ℕ)).zero_mem

/-- For any free ultrafilter `F` on `ℕ`, the quotient classes of `lp.expSeq p hp a ha` (`a < 0`)
in `ℓ^p(ℕ, ℝ) ⧸ ultrafilterZeroSubmodule ℕ p F` are `ℝ`-linearly independent. -/
theorem linearIndependent_mkQ_expSeq {p : ℝ≥0∞} (hp : p ≠ 0) {F : Ultrafilter ℕ} (hF : F.IsFree) :
    LinearIndependent ℝ
      (fun a : Set.Iio (0 : ℝ) ↦ (ultrafilterZeroSubmodule ℕ p F).mkQ (expSeq p hp a.1 a.2)) := by
  rw [linearIndependent_iff]
  intro l hl
  by_contra hne
  have hmap :
      (ultrafilterZeroSubmodule ℕ p F).mkQ
        (Finsupp.linearCombination ℝ (fun a : Set.Iio (0 : ℝ) ↦ expSeq p hp a.1 a.2) l) = 0 := by
    simpa only [LinearMap.map_finsupp_linearCombination, Function.comp_def] using hl
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmap
  exact linearCombination_expSeq_notMem_ultrafilterZeroSubmodule hp hF hne hmap

/-- For any `p ≠ 0` and any free ultrafilter `F` on `ℕ`, the codimension of
`ultrafilterZeroSubmodule ℕ p F` in `ℓ^p(ℕ, ℝ)` is at least the continuum `𝔠`. -/
theorem continuum_le_rank_quotient_ultrafilterZeroSubmodule_nat {p : ℝ≥0∞} (hp : p ≠ 0)
    {F : Ultrafilter ℕ} (hF : F.IsFree) :
    continuum ≤ Module.rank ℝ (ℓ^p(ℕ, ℝ) ⧸ ultrafilterZeroSubmodule ℕ p F) := by
  have hle := (linearIndependent_mkQ_expSeq hp hF).cardinal_le_rank
  rwa [Cardinal.mk_Iio_real 0] at hle

/-- For any `p ≠ 0` and any free ultrafilter `F` on `ℕ`, the codimension of
`ultrafilterZeroSubmodule ℕ p F` in `ℓ^p(ℕ, ℝ)` is strictly greater than `ℵ₀` (uncountable). -/
theorem aleph0_lt_rank_quotient_ultrafilterZeroSubmodule_nat {p : ℝ≥0∞} (hp : p ≠ 0)
    {F : Ultrafilter ℕ} (hF : F.IsFree) :
    Cardinal.aleph0 < Module.rank ℝ (ℓ^p(ℕ, ℝ) ⧸ ultrafilterZeroSubmodule ℕ p F) :=
  Cardinal.aleph0_lt_continuum.trans_le
    (continuum_le_rank_quotient_ultrafilterZeroSubmodule_nat hp hF)

/-- For any `p ≠ 0` and any free ultrafilter `F` on `ℕ`, the quotient
`ℓ^p(ℕ, ℝ) ⧸ ultrafilterZeroSubmodule ℕ p F` is infinite-dimensional over `ℝ`. -/
theorem not_finite_quotient_ultrafilterZeroSubmodule_nat {p : ℝ≥0∞} (hp : p ≠ 0)
    {F : Ultrafilter ℕ} (hF : F.IsFree) :
    ¬ Module.Finite ℝ (ℓ^p(ℕ, ℝ) ⧸ ultrafilterZeroSubmodule ℕ p F) := fun _ ↦
  (aleph0_lt_rank_quotient_ultrafilterZeroSubmodule_nat hp hF).not_gt
    (Module.rank_lt_aleph0 ℝ (ℓ^p(ℕ, ℝ) ⧸ ultrafilterZeroSubmodule ℕ p F))

/-- In `ℓ^p(ℕ, ℝ)` (`1 ≤ p ≤ ∞`), there exists a real vector subspace `V` of infinite (indeed at
least continuum) codimension such that for every pairwise disjoint subset `A ⊆ ℓ^p(ℕ, ℝ)`, all
elements of `A` except at most one belong to `V`. -/
theorem exists_subspace_infinite_codim_disjoint_nat (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ V : Submodule ℝ ℓ^p(ℕ, ℝ),
      continuum ≤ Module.rank ℝ (ℓ^p(ℕ, ℝ) ⧸ V) ∧
      ¬ Module.Finite ℝ (ℓ^p(ℕ, ℝ) ⧸ V) ∧
      ∀ A : Set ℓ^p(ℕ, ℝ), A.Pairwise VectorLattice.Disjoint →
        (A \ (V : Set ℓ^p(ℕ, ℝ))).Subsingleton := by
  have hp : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  refine ⟨ultrafilterZeroSubmodule ℕ p (Filter.hyperfilter ℕ),
    continuum_le_rank_quotient_ultrafilterZeroSubmodule_nat hp (Ultrafilter.isFree_hyperfilter ℕ),
    not_finite_quotient_ultrafilterZeroSubmodule_nat hp (Ultrafilter.isFree_hyperfilter ℕ),
    fun _ hA ↦ subsingleton_diff_ultrafilterZeroSubmodule hA⟩

end ExponentialSequences

section InfiniteSetExtension

/-- Extending `x : ℓ^p(β, ℝ)` by `0` outside `Set.range e` for an injection `e : β ↪ α` yields an
element satisfying `Memℓp _ p`. -/
theorem memℓp_extend {β α : Type*} (e : β ↪ α) {p : ℝ≥0∞} (x : ℓ^p(β, ℝ)) :
    Memℓp (Function.extend e (⇑x) (0 : α → ℝ)) p := by
  rcases eq_or_ne p 0 with rfl | hp0
  · refine memℓp_zero (((lp.memℓp x).finite_dsupport.image e).subset fun i hi ↦ ?_)
    have hir : i ∈ Set.range e := by
      by_contra hnot
      exact hi (by rw [Function.extend_apply' _ _ _ hnot]; rfl)
    obtain ⟨b, rfl⟩ := hir
    exact ⟨b, by simpa only [mem_ofPred_eq, e.injective.extend_apply] using hi, rfl⟩
  · rcases eq_or_ne p ⊤ with rfl | hp_top
    · obtain ⟨C, hC⟩ := (lp.memℓp x).bddAbove
      refine memℓp_infty ⟨max C 0, ?_⟩
      rintro _ ⟨i, rfl⟩
      by_cases hir : i ∈ Set.range e
      · obtain ⟨b, rfl⟩ := hir
        change ‖Function.extend e (⇑x) (0 : α → ℝ) (e b)‖ ≤ max C 0
        rw [e.injective.extend_apply]
        exact (hC ⟨b, rfl⟩).trans (le_max_left C 0)
      · change ‖Function.extend e (⇑x) (0 : α → ℝ) i‖ ≤ max C 0
        simp [Function.extend_apply' _ _ _ hir]
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
      rw [memℓp_gen_iff hp_pos]
      rw [← Function.Injective.summable_iff
        (f := fun i : α ↦ ‖Function.extend e (⇑x) (0 : α → ℝ) i‖ ^ p.toReal) e.injective]
      · simpa only [Function.comp_def, e.injective.extend_apply] using
          (memℓp_gen_iff hp_pos).mp (lp.memℓp x)
      · intro i hi
        simp [Function.extend_apply' _ _ _ hi, hp_pos.ne']

/-- Pushforward `ℝ`-linear embedding `ℓ^p(β, ℝ) →ₗ[ℝ] ℓ^p(α, ℝ)` along an injection `e : β ↪ α`,
extending coordinates by `0` outside `Set.range e`. -/
noncomputable def embedSeq {β α : Type*} (e : β ↪ α) (p : ℝ≥0∞) : ℓ^p(β, ℝ) →ₗ[ℝ] ℓ^p(α, ℝ) where
  toFun x := ⟨Function.extend e (⇑x) (0 : α → ℝ), memℓp_extend e x⟩
  map_add' x y := by
    ext i
    change Function.extend e (⇑(x + y)) (0 : α → ℝ) i =
      Function.extend e (⇑x) (0 : α → ℝ) i + Function.extend e (⇑y) (0 : α → ℝ) i
    rw [lp.coeFn_add]
    by_cases hi : i ∈ Set.range e
    · obtain ⟨b, rfl⟩ := hi
      simp only [e.injective.extend_apply, Pi.add_apply]
    · simp only [Function.extend_apply' _ _ _ hi, Pi.zero_apply, add_zero]
  map_smul' c x := by
    ext i
    change Function.extend e (⇑(c • x)) (0 : α → ℝ) i =
      c * Function.extend e (⇑x) (0 : α → ℝ) i
    rw [lp.coeFn_smul]
    by_cases hi : i ∈ Set.range e
    · obtain ⟨b, rfl⟩ := hi
      simp only [e.injective.extend_apply, Pi.smul_apply, smul_eq_mul]
    · simp only [Function.extend_apply' _ _ _ hi, Pi.zero_apply, mul_zero]

/-- Coordinatewise unfolding of `lp.embedSeq`. -/
theorem embedSeq_def {β α : Type*} (e : β ↪ α) (p : ℝ≥0∞) (x : ℓ^p(β, ℝ)) :
    (embedSeq e p x : α → ℝ) = Function.extend e (⇑x) (0 : α → ℝ) :=
  rfl

/-- Evaluating `lp.embedSeq e p x` at `e b` recovers `x b`. -/
@[simp, grind =]
theorem embedSeq_apply_embedding {β α : Type*} (e : β ↪ α) (p : ℝ≥0∞) (x : ℓ^p(β, ℝ)) (b : β) :
    embedSeq e p x (e b) = x b :=
  e.injective.extend_apply (⇑x) (0 : α → ℝ) b

/-- Evaluating `lp.embedSeq e p x` outside `Set.range e` returns `0`. -/
theorem embedSeq_apply_of_notMem {β α : Type*} (e : β ↪ α) (p : ℝ≥0∞) (x : ℓ^p(β, ℝ))
    {i : α} (hi : i ∉ Set.range e) : embedSeq e p x i = 0 :=
  Function.extend_apply' (⇑x) (0 : α → ℝ) i hi

/-- Coordinate evaluation formula for `lp.embedSeq e p x`. -/
theorem embedSeq_apply {β α : Type*} (e : β ↪ α) (p : ℝ≥0∞) (x : ℓ^p(β, ℝ)) (i : α) :
    embedSeq e p x i = Function.extend e (⇑x) (0 : α → ℝ) i :=
  rfl

/-- `lp.embedSeq e p` is injective. -/
theorem embedSeq_injective {β α : Type*} (e : β ↪ α) (p : ℝ≥0∞) :
    Function.Injective (embedSeq e p) := fun x y hxy ↦ by
  ext b
  have hb : embedSeq e p x (e b) = embedSeq e p y (e b) :=
    congrArg (fun z : ℓ^p(α, ℝ) ↦ z (e b)) hxy
  simpa only [embedSeq_apply_embedding] using hb

/-- Pushing forward a free ultrafilter along an embedding `e : β ↪ α` yields a free ultrafilter on
`α`. -/
theorem isFree_map_embedding {β α : Type*} {e : β ↪ α} {F : Ultrafilter β} (hF : F.IsFree) :
    (F.map e).IsFree := by
  rw [Ultrafilter.isFree_iff_notMem_of_finite]
  intro s hs hmem
  have hpre : (e ⁻¹' s).Finite := hs.preimage e.injective.injOn
  exact (Ultrafilter.isFree_iff_notMem_of_finite F).mp hF _ hpre (Ultrafilter.mem_map.mp hmem)

/-- If `F` is a free ultrafilter on `α` concentrating on `Set.range e` (`e : β ↪ α`), then the
pushforward along `e` of any `w : ℓ^p(β, ℝ)` with finite zero set avoids
`ultrafilterZeroSubmodule α p F`. -/
theorem notMem_ultrafilterZeroSubmodule_embedSeq_of_finite_zeroSet {β α : Type*} {e : β ↪ α}
    {p : ℝ≥0∞} {F : Ultrafilter α} (hF : F.IsFree) (hRange : Set.range e ∈ (F : Filter α))
    {w : ℓ^p(β, ℝ)} (hw : {b : β | w b = 0}.Finite) :
    embedSeq e p w ∉ ultrafilterZeroSubmodule α p F := by
  intro hwV
  rw [mem_ultrafilterZeroSubmodule_iff] at hwV
  have hinter : {i : α | embedSeq e p w i = 0} ∩ Set.range e ∈ (F : Filter α) :=
    Filter.inter_mem hwV hRange
  have hsub : {i : α | embedSeq e p w i = 0} ∩ Set.range e ⊆ e '' {b : β | w b = 0} := by
    rintro _ ⟨hi0, b, rfl⟩
    refine ⟨b, ?_, rfl⟩
    simpa only [mem_ofPred_eq, embedSeq_apply_embedding] using hi0
  exact (Ultrafilter.isFree_iff_notMem_of_finite F).mp hF _ (hw.image e)
    (Filter.mem_of_superset hinter hsub)

/-- For an embedding `e : ℕ ↪ α` and a free ultrafilter `F` on `α` with `Set.range e ∈ F`, the
quotient classes of `embedSeq e p (expSeq p hp a ha)` (`a < 0`) in
`ℓ^p(α, ℝ) ⧸ ultrafilterZeroSubmodule α p F` are `ℝ`-linearly independent. -/
theorem linearIndependent_mkQ_embedSeq_expSeq {α : Type*} (e : ℕ ↪ α) {p : ℝ≥0∞} (hp : p ≠ 0)
    {F : Ultrafilter α} (hF : F.IsFree) (hRange : Set.range e ∈ (F : Filter α)) :
    LinearIndependent ℝ
      (fun a : Set.Iio (0 : ℝ) ↦
        (ultrafilterZeroSubmodule α p F).mkQ (embedSeq e p (expSeq p hp a.1 a.2))) := by
  rw [linearIndependent_iff]
  intro l hl
  by_contra hne
  have hmap :
      (ultrafilterZeroSubmodule α p F).mkQ
        (embedSeq e p (Finsupp.linearCombination ℝ
          (fun a : Set.Iio (0 : ℝ) ↦ expSeq p hp a.1 a.2) l)) = 0 := by
    simpa only [LinearMap.map_finsupp_linearCombination, Function.comp_def] using hl
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmap
  exact notMem_ultrafilterZeroSubmodule_embedSeq_of_finite_zeroSet hF hRange
    (finite_zeroSet_linearCombination_expSeq hp hne) hmap

/-- For an embedding `e : ℕ ↪ α`, `p ≠ 0`, and a free ultrafilter `F` on `α` with
`Set.range e ∈ F`, the codimension of `ultrafilterZeroSubmodule α p F` in `ℓ^p(α, ℝ)` is at least
`𝔠`. -/
theorem continuum_le_rank_quotient_ultrafilterZeroSubmodule_of_mem_range {α : Type*} (e : ℕ ↪ α)
    {p : ℝ≥0∞} (hp : p ≠ 0) {F : Ultrafilter α} (hF : F.IsFree)
    (hRange : Set.range e ∈ (F : Filter α)) :
    continuum ≤ Module.rank ℝ (ℓ^p(α, ℝ) ⧸ ultrafilterZeroSubmodule α p F) := by
  have hle := (linearIndependent_mkQ_embedSeq_expSeq e hp hF hRange).cardinal_lift_le_rank
  rwa [Cardinal.mk_Iio_real 0, Cardinal.lift_continuum, Cardinal.lift_uzero] at hle

/-- For an embedding `e : ℕ ↪ α`, `p ≠ 0`, and a free ultrafilter `F` on `α` with
`Set.range e ∈ F`, the quotient `ℓ^p(α, ℝ) ⧸ ultrafilterZeroSubmodule α p F` is
infinite-dimensional over `ℝ`. -/
theorem not_finite_quotient_ultrafilterZeroSubmodule_of_mem_range {α : Type*} (e : ℕ ↪ α)
    {p : ℝ≥0∞} (hp : p ≠ 0) {F : Ultrafilter α} (hF : F.IsFree)
    (hRange : Set.range e ∈ (F : Filter α)) :
    ¬ Module.Finite ℝ (ℓ^p(α, ℝ) ⧸ ultrafilterZeroSubmodule α p F) := by
  intro hfin
  have hlt := Module.rank_lt_aleph0 ℝ (ℓ^p(α, ℝ) ⧸ ultrafilterZeroSubmodule α p F)
  have hle : Cardinal.aleph0 < Module.rank ℝ (ℓ^p(α, ℝ) ⧸ ultrafilterZeroSubmodule α p F) :=
    Cardinal.aleph0_lt_continuum.trans_le
      (continuum_le_rank_quotient_ultrafilterZeroSubmodule_of_mem_range e hp hF hRange)
  exact hlt.not_gt hle

/-- For an embedding `e : ℕ ↪ α`, `p ≠ 0`, and a free ultrafilter `F` on `ℕ`, the pushforward
`F.map e` yields a subspace `ultrafilterZeroSubmodule α p (F.map e)` of `ℓ^p(α, ℝ)` whose
codimension is at least `𝔠`. -/
theorem continuum_le_rank_quotient_ultrafilterZeroSubmodule_map {α : Type*} (e : ℕ ↪ α)
    {p : ℝ≥0∞} (hp : p ≠ 0) {F : Ultrafilter ℕ} (hF : F.IsFree) :
    continuum ≤
      Module.rank ℝ (ℓ^p(α, ℝ) ⧸ ultrafilterZeroSubmodule α p (F.map e)) :=
  continuum_le_rank_quotient_ultrafilterZeroSubmodule_of_mem_range e hp (isFree_map_embedding hF)
    (Ultrafilter.mem_map.mpr (Filter.univ_mem' fun _ ↦ ⟨_, rfl⟩))

/-- For an embedding `e : ℕ ↪ α`, `p ≠ 0`, and a free ultrafilter `F` on `ℕ`, the quotient
`ℓ^p(α, ℝ) ⧸ ultrafilterZeroSubmodule α p (F.map e)` is infinite-dimensional over `ℝ`. -/
theorem not_finite_quotient_ultrafilterZeroSubmodule_map {α : Type*} (e : ℕ ↪ α) {p : ℝ≥0∞}
    (hp : p ≠ 0) {F : Ultrafilter ℕ} (hF : F.IsFree) :
    ¬ Module.Finite ℝ (ℓ^p(α, ℝ) ⧸ ultrafilterZeroSubmodule α p (F.map e)) :=
  not_finite_quotient_ultrafilterZeroSubmodule_of_mem_range e hp (isFree_map_embedding hF)
    (Ultrafilter.mem_map.mpr (Filter.univ_mem' fun _ ↦ ⟨_, rfl⟩))

/-- On any infinite index type `α` and for `1 ≤ p ≤ ∞`, there exists a free ultrafilter `F` on `α`
whose zero-set subspace `ultrafilterZeroSubmodule α p F` has at least continuum (hence infinite)
codimension in `ℓ^p(α, ℝ)` and contains all elements except at most one of every pairwise disjoint
subset. -/
theorem exists_free_ultrafilter_infinite_codim_disjoint (α : Type*) [Infinite α] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] :
    ∃ F : Ultrafilter α, F.IsFree ∧
      continuum ≤ Module.rank ℝ (ℓ^p(α, ℝ) ⧸ ultrafilterZeroSubmodule α p F) ∧
      ¬ Module.Finite ℝ (ℓ^p(α, ℝ) ⧸ ultrafilterZeroSubmodule α p F) ∧
      ∀ A : Set ℓ^p(α, ℝ), A.Pairwise VectorLattice.Disjoint →
        (A \ (ultrafilterZeroSubmodule α p F : Set ℓ^p(α, ℝ))).Subsingleton := by
  have hp : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  let e : ℕ ↪ α := Infinite.natEmbedding α
  refine ⟨(Filter.hyperfilter ℕ).map e, isFree_map_embedding (Ultrafilter.isFree_hyperfilter ℕ),
    continuum_le_rank_quotient_ultrafilterZeroSubmodule_map e hp (Ultrafilter.isFree_hyperfilter ℕ),
    not_finite_quotient_ultrafilterZeroSubmodule_map e hp (Ultrafilter.isFree_hyperfilter ℕ),
    fun _ hA ↦ subsingleton_diff_ultrafilterZeroSubmodule hA⟩

/-- On any infinite index type `α` and for `1 ≤ p ≤ ∞`, there exists a real vector subspace `V` of
`ℓ^p(α, ℝ)` of at least continuum (hence infinite) codimension such that for every pairwise disjoint
subset `A ⊆ ℓ^p(α, ℝ)`, all elements of `A` except at most one belong to `V`. -/
theorem exists_subspace_infinite_codim_disjoint (α : Type*) [Infinite α] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] :
    ∃ V : Submodule ℝ ℓ^p(α, ℝ),
      continuum ≤ Module.rank ℝ (ℓ^p(α, ℝ) ⧸ V) ∧
      ¬ Module.Finite ℝ (ℓ^p(α, ℝ) ⧸ V) ∧
      ∀ A : Set ℓ^p(α, ℝ), A.Pairwise VectorLattice.Disjoint →
        (A \ (V : Set ℓ^p(α, ℝ))).Subsingleton := by
  obtain ⟨F, _, hrank, hfin, hdisj⟩ := exists_free_ultrafilter_infinite_codim_disjoint α p
  exact ⟨ultrafilterZeroSubmodule α p F, hrank, hfin, hdisj⟩

end InfiniteSetExtension

end lp

end Papers.arxiv_2512_07227
