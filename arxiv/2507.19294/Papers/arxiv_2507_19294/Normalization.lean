module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastiaan J. Braams,
   "A Better Linear Unbiased Estimator for Averages over Discrete Structures",
   arXiv:2507.19294 (v1), https://arxiv.org/abs/2507.19294v1 (arXiv math.ST, 2025-07-25).
   Original paper copyright (c) 2025 Bastiaan J. Braams, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2507_19294.AuxFunctions

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv

/-!
# Normalization Constant and Fixed-Point Iteration

This module analyzes the normalization fixed-point equation $Z = \phi(Z)$ across all boundary and
interior regimes from Bastiaan J. Braams, *A Better Linear Unbiased Estimator for Averages over
Discrete Structures* (`arXiv:2507.19294v1`, `main.tex`), establishing
well-definedness of the Horvitz--Thompson inclusion-probability estimator in degenerate sample
regimes and proving strict monotonicity, strict convexity, strict contraction, unique solvability,
and global monotone convergence of Picard, Good--Turing-initialized Picard, Newton, and secant
iterations in the interior regime $2 \le M < N$.

## Main declarations

- Boundary cases (`N = 0`, `N = 1`, `M = 1`, `M = N`, and concentrated $N \to \infty$ limit):
  `sampledSet_eq_empty_of_totalCount_eq_zero`, `normIterMap_zero_trials`,
  `htEstimator_of_sampledSet_empty`, `existsUnique_mem_sampledSet_of_totalCount_eq_one`,
  `normIterMap_one_trial`, `htEstimator_one_trial`, `normIterMap_singleton`,
  `normIterMap_singleton_fixedPt`, `normIterMap_singleton_unique_fixedPt`,
  `tendsto_iterate_normIterMap_singleton`, `htEstimator_singleton_at_subsetMass`,
  `div_lt_normIterTerm`, `lt_normIterMap_of_sampledCard_eq_totalCount`,
  `tendsto_iterate_normIterMap_atTop_of_sampledCard_eq_totalCount`,
  `tendsto_div_mul_inclusionProb_atTop`,
  `tendsto_htEstimator_atTop_of_sampledCard_eq_totalCount`,
  `tendsto_htEstimator_atTop_trials_of_concentrated`,
  `tendsto_htEstimator_atTop_trials_of_full_support` (in `Papers.arxiv_2507_19294`).
- Interior regime $2 \le |S| < N$ (monotonicity, strict convexity, contraction, solvers, and
  non-vacuity witness):
  `lt_subsetMass_of_two_le_card`, `lt_normIterMap_at_subsetMass`, `tendsto_normIterMap_div_atTop`,
  `eventually_normIterMap_lt`, `hasDerivAt_normIterTerm`, `hasDerivAt_normIterMap`,
  `deriv_normIterMap_pos`, `deriv_normIterMap_lt_card_div`, `strictMonoOn_normIterMap`,
  `deriv_deriv_normIterMap_pos`, `strictConvexOn_normIterMap`, `mapsTo_normIterMap_Ici`,
  `contractingWith_normIterMap_Ici`, `existsUnique_fixedPt_normIterMap`, `normFixedPt`,
  `subsetMass_le_normFixedPt`, `subsetMass_lt_normFixedPt`, `normIterMap_normFixedPt`,
  `eq_normFixedPt_of_fixedPt`, `htEstimator_normFixedPt_one`, `tendsto_iterate_normIterMap`,
  `tendsto_iterate_normIterMap_goodTuring`, `newtonStep`, `tendsto_iterate_newtonStep`,
  `secantStep`, `secantSeq`, `tendsto_secantSeq`,
  `exists_interior_normalization_witness` (in `Papers.arxiv_2507_19294`).

## Source correspondence

- Estimator `eq:avf`, fixed-point equation `eq:itz`, and solver overview
  (`main.tex`, lines 119–133): `htEstimator_normFixedPt_one`,
  `mapsTo_normIterMap_Ici`, `contractingWith_normIterMap_Ici`, `existsUnique_fixedPt_normIterMap`,
  `normFixedPt`, `tendsto_iterate_normIterMap`, `newtonStep`, `tendsto_iterate_newtonStep`,
  `secantStep`, `secantSeq`, `tendsto_secantSeq`.
- Boundary cases and limits (`main.tex`, lines 135–150, 190–193):
  `sampledSet_eq_empty_of_totalCount_eq_zero`, `normIterMap_zero_trials`,
  `htEstimator_of_sampledSet_empty`, `existsUnique_mem_sampledSet_of_totalCount_eq_one`,
  `normIterMap_one_trial`, `htEstimator_one_trial`, `normIterMap_singleton`,
  `normIterMap_singleton_fixedPt`, `normIterMap_singleton_unique_fixedPt`,
  `tendsto_iterate_normIterMap_singleton`, `htEstimator_singleton_at_subsetMass`,
  `div_lt_normIterTerm`, `lt_normIterMap_of_sampledCard_eq_totalCount`,
  `tendsto_iterate_normIterMap_atTop_of_sampledCard_eq_totalCount`,
  `tendsto_div_mul_inclusionProb_atTop`, `tendsto_htEstimator_atTop_of_sampledCard_eq_totalCount`,
  `tendsto_htEstimator_atTop_trials_of_concentrated`,
  `tendsto_htEstimator_atTop_trials_of_full_support`.
- Main case $2 \le M < N$ and Good--Turing initialization (`main.tex`, lines 151–189, 194–198):
  `lt_subsetMass_of_two_le_card`, `lt_normIterMap_at_subsetMass`, `tendsto_normIterMap_div_atTop`,
  `eventually_normIterMap_lt`, `hasDerivAt_normIterTerm`, `hasDerivAt_normIterMap`,
  `deriv_normIterMap_pos`, `deriv_normIterMap_lt_card_div`, `strictMonoOn_normIterMap`,
  `deriv_deriv_normIterMap_pos`, `strictConvexOn_normIterMap`,
  `tendsto_iterate_normIterMap_goodTuring`, `exists_interior_normalization_witness`.

## Formalization Notes

None in this module; see `Papers/arxiv_2507_19294/AuxFunctions.lean` and
`README.md#formalization-notes` for the inline exponent typo in the $\eta$ motivation step.
-/

@[expose] public section

noncomputable section

open Filter Finset
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2507_19294

/-! ### Boundary cases and asymptotic limits -/

section BoundaryFintype

variable {D : Type*} [Fintype D]

/-- When the total sample count is zero (`totalCount c = 0`), the sampled set is empty. -/
theorem sampledSet_eq_empty_of_totalCount_eq_zero {c : D → ℕ} (hc : totalCount c = 0) :
    sampledSet c = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
    have h1 : 1 ≤ c i := (mem_sampledSet_iff c i).mp hi
    have hle : c i ≤ totalCount c := totalCount_def c ▸
      Finset.single_le_sum (fun j _ ↦ Nat.zero_le (c j)) (Finset.mem_univ i)
    omega

/-- When the sampled set is empty, `htEstimator` evaluates to `0` for every observable `f`. -/
theorem htEstimator_of_sampledSet_empty (p : D → ℝ) (Z : ℝ) (N : ℕ) {c : D → ℕ}
    (hc : sampledSet c = ∅) (f : D → ℝ) : htEstimator p Z N c f = 0 := by
  rw [htEstimator_eq_sum_sampledSet, hc, Finset.sum_empty, mul_zero]

/-- When the total sample count equals `1`, there is a unique domain element `i₀` such that the
sampled set equals `{i₀}`. -/
theorem existsUnique_mem_sampledSet_of_totalCount_eq_one {c : D → ℕ} (hc : totalCount c = 1) :
    ∃! i₀ : D, sampledSet c = {i₀} := by
  have hle : (sampledSet c).card ≤ 1 := sampledCard_def c ▸ hc ▸ sampledCard_le_totalCount c
  have hne : (sampledSet c).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsum := sum_sampledSet_count_eq_totalCount c; rw [hemp, Finset.sum_empty, hc] at hsum
    omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp
    (le_antisymm hle (Nat.succ_le_of_lt (Finset.card_pos.mpr hne)))
  exact ⟨i₀, hi₀, fun j hj ↦ Finset.singleton_injective (hj.symm.trans hi₀)⟩

/-- At `N = 1` trial with `Z ≠ 0` and singleton sampled set `{i₀}` where `p i₀ ≠ 0`,
`htEstimator` evaluates to `f i₀`. -/
theorem htEstimator_one_trial {p : D → ℝ} {Z : ℝ} (hZ : Z ≠ 0) {c : D → ℕ} {i₀ : D}
    (hS : sampledSet c = {i₀}) (hpi : p i₀ ≠ 0) (f : D → ℝ) : htEstimator p Z 1 c f = f i₀ := by
  rw [htEstimator_eq_sum_sampledSet, hS, Finset.sum_singleton, inclusionProb_one_trial]
  field_simp [hZ, hpi]

/-- When `sampledSet c = {i₀}` with `p i₀ ≠ 0` and `1 ≤ N`, evaluating `htEstimator` at
`Z = subsetMass p {i₀}` yields `f i₀`. -/
theorem htEstimator_singleton_at_subsetMass {p : D → ℝ} {c : D → ℕ} {i₀ : D}
    (hS : sampledSet c = {i₀}) (hp : p i₀ ≠ 0) {N : ℕ} (hN : 1 ≤ N) (f : D → ℝ) :
    htEstimator p (subsetMass p {i₀}) N c f = f i₀ := by
  rw [htEstimator_eq_sum_sampledSet, hS, Finset.sum_singleton, subsetMass_singleton,
    inclusionProb_def, div_self hp, sub_self, zero_pow (by omega), sub_zero, div_one,
    inv_mul_cancel_left₀ hp]

end BoundaryFintype

section BoundaryNoFintype

variable {D : Type*}

/-- At `N = 0` trials on the empty sampled set, `normIterMap` evaluates to `0`. -/
@[simp, grind =]
theorem normIterMap_zero_trials (p : D → ℝ) (Z : ℝ) : normIterMap p ∅ 0 Z = 0 := by
  simp [normIterMap_def]

/-- At `N = 1` trial on a singleton `{i₀}` with `p i₀ ≠ 0` and `Z ≠ 0`, the fixed-point map
`normIterMap` is the identity `Z ↦ Z`. -/
theorem normIterMap_one_trial (p : D → ℝ) {i₀ : D} (hpi : p i₀ ≠ 0) {Z : ℝ} (hZ : Z ≠ 0) :
    normIterMap p {i₀} 1 Z = Z := by
  rw [normIterMap_def, Finset.sum_singleton, normIterTerm_def, pow_one]; field_simp [hpi, hZ]; ring

/-- On a singleton `{i₀}`, `normIterMap` equals `P({i₀}) / (1 - (1 - P({i₀}) / Z)^N)`. -/
theorem normIterMap_singleton (p : D → ℝ) (i₀ : D) (N : ℕ) (Z : ℝ) :
    normIterMap p {i₀} N Z = subsetMass p {i₀} / (1 - (1 - subsetMass p {i₀} / Z) ^ N) := by
  rw [normIterMap_def, Finset.sum_singleton, normIterTerm_def, subsetMass_singleton]

/-- On a singleton `{i₀}` with `1 ≤ N` and `p i₀ ≠ 0`, `subsetMass p {i₀}` is a fixed point of
`normIterMap p {i₀} N`. -/
theorem normIterMap_singleton_fixedPt (p : D → ℝ) (i₀ : D) {N : ℕ} (hN : 1 ≤ N) (hp : p i₀ ≠ 0) :
    normIterMap p {i₀} N (subsetMass p {i₀}) = subsetMass p {i₀} := by
  rw [normIterMap_singleton, subsetMass_singleton, div_self hp, sub_self, zero_pow (by omega),
    sub_zero, div_one]

/-- On a singleton `{i₀}` with `2 ≤ N` and `0 < p i₀`, `subsetMass p {i₀}` is the unique fixed
point of `normIterMap p {i₀} N` in `Set.Ici (subsetMass p {i₀})`. -/
theorem normIterMap_singleton_unique_fixedPt (p : D → ℝ) (i₀ : D) {N : ℕ} (hN : 2 ≤ N)
    (hp : 0 < p i₀) {Z : ℝ} (hZ : subsetMass p {i₀} ≤ Z)
    (hfix : normIterMap p {i₀} N Z = Z) :
    Z = subsetMass p {i₀} := by
  by_contra hne
  have hlt : p i₀ < Z := lt_of_le_of_ne (subsetMass_singleton p i₀ ▸ hZ)
    (Ne.symm (subsetMass_singleton p i₀ ▸ hne))
  have hZpos : 0 < Z := hp.trans hlt
  let x : ℝ := p i₀ / Z
  let u : ℝ := 1 - x
  have hu0 : 0 < u := sub_pos.mpr ((div_lt_one hZpos).mpr hlt)
  have hu1 : u < 1 := sub_lt_self 1 (div_pos hp hZpos)
  have hden_pos : 0 < 1 - u ^ N := sub_pos.mpr (pow_lt_one₀ hu0.le hu1 (by omega))
  have hgeom : 1 - u ^ N = (∑ k ∈ Finset.range N, u ^ k) * x := by
    simpa [u] using (geom_sum_mul_neg u N).symm
  rw [normIterMap_def, Finset.sum_singleton, normIterTerm_def] at hfix
  have hmul : p i₀ = Z * (1 - u ^ N) := (div_eq_iff hden_pos.ne').mp hfix
  have h1 : p i₀ = p i₀ * ∑ k ∈ Finset.range N, u ^ k := by
    calc p i₀ = Z * ((∑ k ∈ Finset.range N, u ^ k) * x) := by rw [hmul, hgeom]
      _ = p i₀ * ∑ k ∈ Finset.range N, u ^ k := by
        rw [show Z * ((∑ k ∈ Finset.range N, u ^ k) * x) =
          (Z * x) * ∑ k ∈ Finset.range N, u ^ k by ring, mul_div_cancel₀ (p i₀) hZpos.ne']
  have hsum_gt1 : 1 < ∑ k ∈ Finset.range N, u ^ k := by
    classical
    rw [show Finset.range N = insert 0 (insert 1 (((Finset.range N).erase 0).erase 1)) by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_erase]; omega,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [pow_zero, pow_one]
    linarith [Finset.sum_nonneg fun k (_ : k ∈ ((Finset.range N).erase 0).erase 1) ↦
      pow_nonneg hu0.le k]
  nlinarith [hp]

/-- Strict lower bound `Z / N < a / (1 - (1 - a / Z)^N)` when `2 ≤ N` and `0 < a ≤ Z`. -/
theorem div_lt_normIterTerm {a Z : ℝ} {N : ℕ} (hN : 2 ≤ N) (ha : 0 < a) (haZ : a ≤ Z) :
    Z / N < normIterTerm a N Z := by
  have hZ : 0 < Z := ha.trans_le haZ
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let u : ℝ := 1 - a / Z
  have hu0 : 0 ≤ u := sub_nonneg.mpr ((div_le_one hZ).mpr haZ)
  have hu1 : u < 1 := sub_lt_self 1 (div_pos ha hZ)
  have hden_pos : 0 < 1 - u ^ N := sub_pos.mpr (pow_lt_one₀ hu0 hu1 (by omega))
  have hgeom : 1 - u ^ N = (∑ k ∈ Finset.range N, u ^ k) * (a / Z) := by
    simpa [u] using (geom_sum_mul_neg u N).symm
  have hsum_lt : ∑ k ∈ Finset.range N, u ^ k < N :=
    (Finset.sum_lt_sum (fun k _ ↦ pow_le_one₀ hu0 hu1.le)
      ⟨1, Finset.mem_range.mpr (by omega), by simpa using hu1⟩).trans_eq (by simp)
  rw [normIterTerm_def]; change Z / N < a / (1 - u ^ N)
  rw [div_lt_div_iff₀ hNpos hden_pos, hgeom, show Z * ((∑ k ∈ Finset.range N, u ^ k) * (a / Z)) =
    (Z * (a / Z)) * ∑ k ∈ Finset.range N, u ^ k by ring, mul_div_cancel₀ a hZ.ne']
  exact mul_lt_mul_of_pos_left hsum_lt ha

/-- Large-`Z` limit `a / (Z * (1 - (1 - a / Z)^N)) → 1 / N` as `Z → ∞` for `a ≠ 0` and `1 ≤ N`. -/
theorem tendsto_div_mul_inclusionProb_atTop {a : ℝ} (ha : a ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun Z : ℝ ↦ a / (Z * (1 - (1 - a / Z) ^ N))) atTop (𝓝 (1 / (N : ℝ))) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htend_div : Tendsto (fun Z : ℝ ↦ a / Z) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have htend_u : Tendsto (fun Z : ℝ ↦ 1 - a / Z) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub htend_div
  have htend_sum : Tendsto (fun Z : ℝ ↦ ∑ k ∈ Finset.range N, (1 - a / Z) ^ k) atTop (𝓝 ↑N) := by
    simpa using (tendsto_finsetSum (Finset.range N) fun k _ ↦ htend_u.pow k)
  have htend_inv : Tendsto (fun Z : ℝ ↦ 1 / ∑ k ∈ Finset.range N, (1 - a / Z) ^ k) atTop
      (𝓝 (1 / (N : ℝ))) := tendsto_const_nhds.div htend_sum hN0
  refine htend_inv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Z hZ
  have hgeom : 1 - (1 - a / Z) ^ N = (∑ k ∈ Finset.range N, (1 - a / Z) ^ k) * (a / Z) := by
    have h := geom_sum_mul_neg (1 - a / Z) N; rw [show 1 - (1 - a / Z) = a / Z by ring] at h
    exact h.symm
  have hden : Z * ((∑ k ∈ Finset.range N, (1 - a / Z) ^ k) * (a / Z)) =
      a * ∑ k ∈ Finset.range N, (1 - a / Z) ^ k := by field_simp [hZ.ne']
  rw [hgeom, hden, ← div_div, div_self ha]

/-! ### Main case $2 \le M < N$: subset bounds, asymptotics, derivatives, and convexity -/

/-- When `2 ≤ S.card` and `p` is strictly positive on `S`, every element `i ∈ S` has weight strictly
less than `subsetMass p S`. -/
theorem lt_subsetMass_of_two_le_card {p : D → ℝ} {S : Finset D} (hM : 2 ≤ S.card)
    (hp : ∀ i ∈ S, 0 < p i) {i : D} (hi : i ∈ S) :
    p i < subsetMass p S := by
  classical
  have herase_card : 0 < (S.erase i).card := by rw [Finset.card_erase_of_mem hi]; omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp herase_card
  have herase_pos : 0 < ∑ k ∈ S.erase i, p k :=
    Finset.sum_pos (fun k hk ↦ hp k (Finset.mem_of_mem_erase hk)) ⟨j, hj⟩
  rw [subsetMass_def, ← Finset.add_sum_erase S p hi]
  linarith

/-- When `2 ≤ S.card`, `p` is strictly positive on `S`, and `1 ≤ N`, `subsetMass p S` is strictly
increased by `normIterMap p S N`. -/
theorem lt_normIterMap_at_subsetMass {p : D → ℝ} {S : Finset D} (hM : 2 ≤ S.card)
    (hp : ∀ i ∈ S, 0 < p i) {N : ℕ} (hN : 1 ≤ N) :
    subsetMass p S < normIterMap p S N (subsetMass p S) := by
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hPS_pos : 0 < subsetMass p S := (hp i₀ hi₀).trans (lt_subsetMass_of_two_le_card hM hp hi₀)
  have hterm : ∀ i ∈ S, p i < normIterTerm (p i) N (subsetMass p S) := by
    intro i hi
    have hlt := lt_subsetMass_of_two_le_card hM hp hi
    have hu_pos : 0 < 1 - p i / subsetMass p S := sub_pos.mpr ((div_lt_one hPS_pos).mpr hlt)
    have hu_lt : 1 - p i / subsetMass p S < 1 := sub_lt_self 1 (div_pos (hp i hi) hPS_pos)
    have hden_pos : 0 < 1 - (1 - p i / subsetMass p S) ^ N :=
      sub_pos.mpr (pow_lt_one₀ hu_pos.le hu_lt (by omega))
    rw [normIterTerm_def, lt_div_iff₀ hden_pos]
    exact mul_lt_of_lt_one_right (hp i hi) (sub_lt_self 1 (pow_pos hu_pos N))
  rw [subsetMass_def, normIterMap_def, ← subsetMass_def]
  exact Finset.sum_lt_sum (fun i hi ↦ (hterm i hi).le) ⟨i₀, hi₀, hterm i₀ hi₀⟩

/-- Asymptotic slope `normIterMap p S N Z / Z → S.card / N` as `Z → ∞` when `p` is nonvanishing on
`S` and `1 ≤ N`. -/
theorem tendsto_normIterMap_div_atTop {p : D → ℝ} {S : Finset D} (hp : ∀ i ∈ S, p i ≠ 0)
    {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun Z : ℝ ↦ normIterMap p S N Z / Z) atTop (𝓝 ((S.card : ℝ) / (N : ℝ))) := by
  have hsum := tendsto_finsetSum S fun i hi ↦ tendsto_div_mul_inclusionProb_atTop (hp i hi) hN
  rw [Finset.sum_const, nsmul_eq_mul, mul_one_div] at hsum
  refine hsum.congr fun Z ↦ ?_
  rw [normIterMap_def, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [normIterTerm_def, div_div, mul_comm]

/-- Eventually for large `Z`, `normIterMap p S N Z < Z` whenever `p` is nonvanishing on `S` and
`S.card < N`. -/
theorem eventually_normIterMap_lt {p : D → ℝ} {S : Finset D} (hp : ∀ i ∈ S, p i ≠ 0) {N : ℕ}
    (hMN : S.card < N) : ∀ᶠ Z : ℝ in atTop, normIterMap p S N Z < Z := by
  have hlt1 : (S.card : ℝ) / (N : ℝ) < 1 :=
    (div_lt_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_lt.mpr hMN)
  filter_upwards [(tendsto_normIterMap_div_atTop hp (by omega)).eventually (gt_mem_nhds hlt1),
    eventually_gt_atTop (0 : ℝ)] with Z hZ_div hZ_pos
  exact (div_lt_one hZ_pos).mp hZ_div

/-- Derivative of `normIterTerm a N` at `Z` when `1 ≤ N` and `0 < a < Z`:
$\phi_a'(Z) = N^{-1} (-(N a / Z)^2 \psi_N'(N a / Z))$. -/
theorem hasDerivAt_normIterTerm {a Z : ℝ} {N : ℕ} (hN : 1 ≤ N) (ha : 0 < a) (haZ : a < Z) :
    HasDerivAt (normIterTerm a N)
      ((N : ℝ)⁻¹ * (-(N * a / Z) ^ 2 * deriv (iterAuxPsi N) (N * a / Z))) Z := by
  have hZpos : 0 < Z := ha.trans haZ
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hpsi := hasDerivAt_iterAuxPsi hN (div_pos (mul_pos hNpos ha) hZpos)
    ((div_lt_iff₀ hZpos).mpr (mul_lt_mul_of_pos_left haZ hNpos)).le
  have hinner : HasDerivAt (fun x : ℝ ↦ N * a / x) (-(N * a) / Z ^ 2) Z := by
    simpa [div_eq_mul_inv, neg_div] using ((hasDerivAt_inv hZpos.ne').const_mul (N * a))
  rw [show normIterTerm a N = fun x : ℝ ↦ a * iterAuxPsi N (N * a / x) from
    funext fun _ ↦ normIterTerm_eq_mul_iterAuxPsi hN]
  refine ((HasDerivAt.comp Z hpsi hinner).const_mul a).congr_deriv ?_
  rw [hpsi.deriv]; field_simp [hNpos.ne', hZpos.ne']

private lemma hasDerivAt_normIterMap_of_forall_lt {p : D → ℝ} {S : Finset D}
    (hp : ∀ i ∈ S, 0 < p i) {N : ℕ} (hN : 1 ≤ N) {Z : ℝ} (hZ : ∀ i ∈ S, p i < Z) :
    HasDerivAt (normIterMap p S N)
      (∑ i ∈ S, (N : ℝ)⁻¹ * (-(N * p i / Z) ^ 2 * deriv (iterAuxPsi N) (N * p i / Z))) Z := by
  rw [funext (normIterMap_def p S N)]
  exact HasDerivAt.fun_sum fun i hi ↦ hasDerivAt_normIterTerm hN (hp i hi) (hZ i hi)

/-- Derivative of `normIterMap p S N` at `Z ≥ subsetMass p S` when `2 ≤ S.card`, `0 < p` on `S`,
and `1 ≤ N`. -/
theorem hasDerivAt_normIterMap {p : D → ℝ} {S : Finset D} (hM : 2 ≤ S.card)
    (hp : ∀ i ∈ S, 0 < p i) {N : ℕ} (hN : 1 ≤ N) {Z : ℝ} (hZ : subsetMass p S ≤ Z) :
    HasDerivAt (normIterMap p S N)
      (∑ i ∈ S, (N : ℝ)⁻¹ * (-(N * p i / Z) ^ 2 * deriv (iterAuxPsi N) (N * p i / Z))) Z :=
  hasDerivAt_normIterMap_of_forall_lt hp hN fun _ hi ↦
    (lt_subsetMass_of_two_le_card hM hp hi).trans_le hZ

/-- Strict positivity `0 < deriv (normIterMap p S N) Z` for `Z ≥ subsetMass p S` when `2 ≤ S.card`,
`0 < p` on `S`, and `1 ≤ N`. -/
theorem deriv_normIterMap_pos {p : D → ℝ} {S : Finset D} (hM : 2 ≤ S.card)
    (hp : ∀ i ∈ S, 0 < p i) {N : ℕ} (hN : 1 ≤ N) {Z : ℝ} (hZ : subsetMass p S ≤ Z) :
    0 < deriv (normIterMap p S N) Z := by
  rw [(hasDerivAt_normIterMap hM hp hN hZ).deriv]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  refine Finset.sum_pos (fun i hi ↦ ?_) ⟨i₀, hi₀⟩
  have hiZ : p i < Z := (lt_subsetMass_of_two_le_card hM hp hi).trans_le hZ
  have hZpos : 0 < Z := (hp i hi).trans hiZ
  exact mul_pos (inv_pos.mpr hNpos) (neg_sq_mul_deriv_iterAuxPsi_pos hN
    (div_pos (mul_pos hNpos (hp i hi)) hZpos)
    ((div_lt_iff₀ hZpos).mpr (mul_lt_mul_of_pos_left hiZ hNpos)))

/-- Strict upper bound `deriv (normIterMap p S N) Z < S.card / N` for `Z ≥ subsetMass p S` when
`2 ≤ S.card`, `0 < p` on `S`, and `2 ≤ N`. -/
theorem deriv_normIterMap_lt_card_div {p : D → ℝ} {S : Finset D} (hM : 2 ≤ S.card)
    (hp : ∀ i ∈ S, 0 < p i) {N : ℕ} (hN : 2 ≤ N) {Z : ℝ} (hZ : subsetMass p S ≤ Z) :
    deriv (normIterMap p S N) Z < (S.card : ℝ) / (N : ℝ) := by
  rw [(hasDerivAt_normIterMap hM hp (by omega) hZ).deriv]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hlt_term : ∀ i ∈ S,
      (N : ℝ)⁻¹ * (-(N * p i / Z) ^ 2 * deriv (iterAuxPsi N) (N * p i / Z)) < (N : ℝ)⁻¹ :=
    fun i hi ↦ by
      have hiZ : p i < Z := (lt_subsetMass_of_two_le_card hM hp hi).trans_le hZ
      have hZpos : 0 < Z := (hp i hi).trans hiZ
      exact mul_lt_of_lt_one_right (inv_pos.mpr hNpos)
        (neg_sq_mul_deriv_iterAuxPsi_lt_one hN (div_pos (mul_pos hNpos (hp i hi)) hZpos)
          ((div_lt_iff₀ hZpos).mpr (mul_lt_mul_of_pos_left hiZ hNpos)))
  exact (Finset.sum_lt_sum (fun i hi ↦ (hlt_term i hi).le) ⟨i₀, hi₀, hlt_term i₀ hi₀⟩).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv])

/-- `normIterMap p S N` is strictly monotone on `Set.Ici (subsetMass p S)` when `2 ≤ S.card`,
`0 < p` on `S`, and `1 ≤ N`. -/
theorem strictMonoOn_normIterMap {p : D → ℝ} {S : Finset D} (hM : 2 ≤ S.card)
    (hp : ∀ i ∈ S, 0 < p i) {N : ℕ} (hN : 1 ≤ N) :
    StrictMonoOn (normIterMap p S N) (Set.Ici (subsetMass p S)) :=
  strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun _ hZ ↦ (hasDerivAt_normIterMap hM hp hN hZ).continuousAt.continuousWithinAt)
    (fun _ hZ ↦ deriv_normIterMap_pos hM hp hN (interior_subset hZ))

/-- Strict positivity of the second derivative `0 < deriv (deriv (normIterMap p S N)) Z` for
`Z ≥ subsetMass p S` when `2 ≤ S.card`, `0 < p` on `S`, and `2 ≤ N`. -/
theorem deriv_deriv_normIterMap_pos {p : D → ℝ} {S : Finset D} (hM : 2 ≤ S.card)
    (hp : ∀ i ∈ S, 0 < p i) {N : ℕ} (hN : 2 ≤ N) {Z : ℝ} (hZ : subsetMass p S ≤ Z) :
    0 < deriv (deriv (normIterMap p S N)) Z := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨B, hB1, hBZ⟩ := exists_between (((Finset.sup'_lt_iff ⟨i₀, hi₀⟩).mpr fun i hi ↦
    lt_subsetMass_of_two_le_card hM hp hi).trans_le hZ)
  have hBp : ∀ i ∈ S, p i < B := fun i hi ↦ (Finset.le_sup' p hi).trans_lt hB1
  have hZpos : 0 < Z := (hp i₀ hi₀).trans ((hBp i₀ hi₀).trans hBZ)
  let G : D → ℝ → ℝ := fun i x ↦
    (N : ℝ)⁻¹ * (-(N * p i / x) ^ 2 * deriv (iterAuxPsi N) (N * p i / x))
  have hev : deriv (normIterMap p S N) =ᶠ[𝓝 Z] fun x ↦ ∑ i ∈ S, G i x := by
    filter_upwards [Ioi_mem_nhds hBZ] with x hx
    exact (hasDerivAt_normIterMap_of_forall_lt hp (by omega) fun i hi ↦ (hBp i hi).trans hx).deriv
  let F : ℝ → ℝ := fun t ↦ t ^ 2 * deriv (iterAuxPsi N) t
  have hG_deriv : ∀ i ∈ S, HasDerivAt (G i)
      ((N : ℝ)⁻¹ * (deriv F (N * p i / Z) * (N * p i / Z ^ 2))) Z := fun i hi ↦ by
    have ht0 : 0 < N * p i / Z := div_pos (mul_pos hNpos (hp i hi)) hZpos
    have htN : N * p i / Z < N :=
      (div_lt_iff₀ hZpos).mpr (mul_lt_mul_of_pos_left ((hBp i hi).trans hBZ) hNpos)
    have hF_diff :=
      differentiableAt_of_deriv_ne_zero (deriv_sq_mul_deriv_iterAuxPsi_pos hN ht0 htN).ne'
    have hinner : HasDerivAt (fun x : ℝ ↦ N * p i / x) (-(N * p i) / Z ^ 2) Z := by
      simpa [div_eq_mul_inv, neg_div] using ((hasDerivAt_inv hZpos.ne').const_mul (N * p i))
    rw [show G i = fun x ↦ (N : ℝ)⁻¹ * -F (N * p i / x) by ext x; dsimp [G, F]; ring]
    exact (((HasDerivAt.comp Z hF_diff.hasDerivAt hinner).neg).const_mul (N : ℝ)⁻¹).congr_deriv
      (by ring)
  rw [((HasDerivAt.fun_sum hG_deriv).congr_of_eventuallyEq hev).deriv]
  refine Finset.sum_pos (fun i hi ↦ mul_pos (inv_pos.mpr hNpos)
    (mul_pos (deriv_sq_mul_deriv_iterAuxPsi_pos hN (div_pos (mul_pos hNpos (hp i hi)) hZpos)
        ((div_lt_iff₀ hZpos).mpr (mul_lt_mul_of_pos_left ((hBp i hi).trans hBZ) hNpos)))
      (div_pos (mul_pos hNpos (hp i hi)) (pow_pos hZpos 2)))) ⟨i₀, hi₀⟩

/-- `normIterMap p S N` is strictly convex on `Set.Ici (subsetMass p S)` when `2 ≤ S.card`,
`0 < p` on `S`, and `2 ≤ N`. -/
theorem strictConvexOn_normIterMap {p : D → ℝ} {S : Finset D} (hM : 2 ≤ S.card)
    (hp : ∀ i ∈ S, 0 < p i) {N : ℕ} (hN : 2 ≤ N) :
    StrictConvexOn ℝ (Set.Ici (subsetMass p S)) (normIterMap p S N) :=
  strictConvexOn_of_deriv2_pos' (convex_Ici _)
    (fun _ hZ ↦ (hasDerivAt_normIterMap hM hp (by omega) hZ).continuousAt.continuousWithinAt)
    (fun _ hZ ↦ by simpa [Function.iterate_succ, Function.iterate_zero] using
      deriv_deriv_normIterMap_pos hM hp hN hZ)

end BoundaryNoFintype

section BoundaryDivergenceAndLimits

variable {D : Type*} [Fintype D]

/-- When `sampledCard c = N` with `2 ≤ N` and `0 < p` on `sampledSet c`, `normIterMap` strictly
increases every `Z ≥ subsetMass p (sampledSet c)`. -/
theorem lt_normIterMap_of_sampledCard_eq_totalCount {p : D → ℝ} {c : D → ℕ} {N : ℕ}
    (hN : 2 ≤ N) (hM : sampledCard c = N) (hp_pos : ∀ i ∈ sampledSet c, 0 < p i) {Z : ℝ}
    (hZ : subsetMass p (sampledSet c) ≤ Z) :
    Z < normIterMap p (sampledSet c) N Z := by
  have hcard : 2 ≤ (sampledSet c).card := by rw [← sampledCard_def]; omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < (sampledSet c).card)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hterm_lt : ∀ i ∈ sampledSet c, Z / N < normIterTerm (p i) N Z := fun i hi ↦
    div_lt_normIterTerm hN (hp_pos i hi)
      ((lt_subsetMass_of_two_le_card hcard hp_pos hi).le.trans hZ)
  calc Z = ((sampledSet c).card : ℝ) * (Z / N) := by
        rw [← sampledCard_def, hM, mul_div_cancel₀ _ hNpos.ne']
    _ = ∑ _i ∈ sampledSet c, (Z / N) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ < ∑ i ∈ sampledSet c, normIterTerm (p i) N Z :=
        Finset.sum_lt_sum (fun i hi ↦ (hterm_lt i hi).le) ⟨i₀, hi₀, hterm_lt i₀ hi₀⟩
    _ = normIterMap p (sampledSet c) N Z := (normIterMap_def p (sampledSet c) N Z).symm

/-- When `sampledCard c = N` with `2 ≤ N` and `0 < p` on `sampledSet c`, Picard iterates of
`normIterMap` starting at any `Z₀ ≥ subsetMass p (sampledSet c)` diverge to `+∞`. -/
theorem tendsto_iterate_normIterMap_atTop_of_sampledCard_eq_totalCount {p : D → ℝ} {c : D → ℕ}
    {N : ℕ} (hN : 2 ≤ N) (hM : sampledCard c = N) (hp_pos : ∀ i ∈ sampledSet c, 0 < p i)
    {Z₀ : ℝ} (hZ₀ : subsetMass p (sampledSet c) ≤ Z₀) :
    Tendsto (fun k : ℕ ↦ (normIterMap p (sampledSet c) N)^[k] Z₀) atTop atTop := by
  let S := sampledSet c
  let φ := normIterMap p S N
  have hcard : 2 ≤ S.card := by dsimp [S]; rw [← sampledCard_def]; omega
  have hge : ∀ k : ℕ, subsetMass p S ≤ φ^[k] Z₀ := fun k ↦ by
    induction k with
    | zero => exact hZ₀
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (lt_normIterMap_of_sampledCard_eq_totalCount hN hM hp_pos ih).le
  have hmono : Monotone (fun k : ℕ ↦ φ^[k] Z₀) := monotone_nat_of_le_succ fun k ↦ by
    rw [Function.iterate_succ_apply']
    exact (lt_normIterMap_of_sampledCard_eq_totalCount hN hM hp_pos (hge k)).le
  rcases tendsto_atTop_of_monotone hmono with hdiv | ⟨L, hL⟩
  · exact hdiv
  · have hL_ge : subsetMass p S ≤ L := ge_of_tendsto hL (Eventually.of_forall hge)
    have hcont := (hasDerivAt_normIterMap hcard hp_pos (by omega : 1 ≤ N) hL_ge).continuousAt
    have hshift : Tendsto (fun k : ℕ ↦ φ (φ^[k] Z₀)) atTop (𝓝 L) := by
      simpa [Function.iterate_succ_apply'] using (tendsto_add_atTop_iff_nat 1).mpr hL
    exact False.elim ((lt_normIterMap_of_sampledCard_eq_totalCount hN hM hp_pos hL_ge).ne'
      (tendsto_nhds_unique (hcont.tendsto.comp hL) hshift))

/-- When `sampledCard c = N = totalCount c ≥ 1` and `p` is nonvanishing on `sampledSet c`,
`htEstimator p Z N c f` converges to `blueEstimator N c f` as `Z → ∞`. -/
theorem tendsto_htEstimator_atTop_of_sampledCard_eq_totalCount {p : D → ℝ} {c : D → ℕ} {N : ℕ}
    (hN : 1 ≤ N) (hMN : sampledCard c = N) (hsum : totalCount c = N)
    (hp_pos : ∀ i ∈ sampledSet c, p i ≠ 0) (f : D → ℝ) :
    Tendsto (fun Z : ℝ ↦ htEstimator p Z N c f) atTop (𝓝 (blueEstimator N c f)) := by
  have hc1 := (sampledCard_eq_totalCount_iff c).mp (hMN.trans hsum.symm)
  have hblue : blueEstimator N c f = ∑ i ∈ sampledSet c, (1 / (N : ℝ)) * f i := by
    rw [blueEstimator_eq_sum_sampledSet, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hc1 i hi, Nat.cast_one, one_mul, one_div]
  rw [hblue]
  refine (tendsto_finsetSum (sampledSet c) fun i hi ↦
      (tendsto_div_mul_inclusionProb_atTop (hp_pos i hi) hN).mul_const (f i)).congr fun Z ↦ ?_
  rw [htEstimator_eq_sum_sampledSet, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [inclusionProb_def, ← mul_assoc, inv_mul_eq_div, div_div, mul_comm Z]

/-- Concentrated-mass large-`N` limit: when `0 < p` on a nonempty `sampledSet c`, evaluating
`htEstimator` at `Z = subsetMass p (sampledSet c)` converges as `N → ∞` to the exact weighted
average `(subsetMass p (sampledSet c))⁻¹ * ∑ i ∈ sampledSet c, p i * f i`. -/
theorem tendsto_htEstimator_atTop_trials_of_concentrated {p : D → ℝ} {c : D → ℕ}
    (hp_pos : ∀ i ∈ sampledSet c, 0 < p i) (hS_ne : (sampledSet c).Nonempty) (f : D → ℝ) :
    Tendsto (fun N : ℕ ↦ htEstimator p (subsetMass p (sampledSet c)) N c f) atTop
      (𝓝 ((subsetMass p (sampledSet c))⁻¹ * ∑ i ∈ sampledSet c, p i * f i)) := by
  have hPS_pos : 0 < subsetMass p (sampledSet c) := subsetMass_def p _ ▸ Finset.sum_pos hp_pos hS_ne
  have hterm : ∀ i ∈ sampledSet c,
      Tendsto (fun N : ℕ ↦ (p i / inclusionProb p (subsetMass p (sampledSet c)) N i) * f i)
        atTop (𝓝 (p i * f i)) := fun i hi ↦ by
    rcases eq_or_lt_of_le (subsetMass_def p _ ▸
        Finset.single_le_sum (fun j hj ↦ (hp_pos j hj).le) hi) with heq | hlt
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      rw [inclusionProb_def, ← heq, div_self (hp_pos i hi).ne', sub_self, zero_pow (by omega),
        sub_zero, div_one]
    · have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
        (sub_nonneg.mpr ((div_le_one hPS_pos).mpr hlt.le))
        (sub_lt_self 1 (div_pos (hp_pos i hi) hPS_pos))
      have hinc : Tendsto (fun N : ℕ ↦ inclusionProb p (subsetMass p (sampledSet c)) N i)
          atTop (𝓝 1) := by simp_rw [inclusionProb_def]; simpa using tendsto_const_nhds.sub hpow
      have hquot : Tendsto (fun N : ℕ ↦ p i / inclusionProb p (subsetMass p (sampledSet c)) N i)
          atTop (𝓝 (p i)) := by simpa [div_eq_mul_inv] using (hinc.inv₀ one_ne_zero).const_mul (p i)
      exact hquot.mul_const (f i)
  exact ((tendsto_finsetSum (sampledSet c) hterm).const_mul
    (subsetMass p (sampledSet c))⁻¹).congr fun N ↦
      (htEstimator_eq_sum_sampledSet p (subsetMass p (sampledSet c)) N c f).symm

end BoundaryDivergenceAndLimits

/-! ### Contraction, unique fixed point, Picard, Good--Turing, Newton, and Secant convergence -/

section ContractionAndFixedPoint

variable {D : Type*}

/-- Forward invariance: `normIterMap p S N` maps `Set.Ici (subsetMass p S)` into itself when
`2 ≤ S.card`, `0 < p` on `S`, and `1 ≤ N`. -/
theorem mapsTo_normIterMap_Ici {p : D → ℝ} {S : Finset D} (hM : 2 ≤ S.card)
    (hp : ∀ i ∈ S, 0 < p i) {N : ℕ} (hN : 1 ≤ N) :
    Set.MapsTo (normIterMap p S N) (Set.Ici (subsetMass p S)) (Set.Ici (subsetMass p S)) :=
  fun _ hZ ↦ Set.mem_Ici.mpr ((lt_normIterMap_at_subsetMass hM hp hN).le.trans
    ((strictMonoOn_normIterMap hM hp hN).monotoneOn (Set.mem_Ici.mpr le_rfl) hZ hZ))

/-- Strict contraction: when `2 ≤ S.card`, `0 < p` on `S`, and `S.card < N`, the restriction of
`normIterMap p S N` to `Set.Ici (subsetMass p S)` is a strict contraction with constant
`S.card / N < 1`. -/
theorem contractingWith_normIterMap_Ici {p : D → ℝ} {S : Finset D} (hM : 2 ≤ S.card)
    (hp : ∀ i ∈ S, 0 < p i) {N : ℕ} (hMN : S.card < N) :
    ContractingWith ((S.card : NNReal) / (N : NNReal))
      ((mapsTo_normIterMap_Ici hM hp (by omega)).restrict (normIterMap p S N) _ _) := by
  have hNpos : (0 : NNReal) < (N : NNReal) := Nat.cast_pos.mpr (by omega)
  have hlip_on : LipschitzOnWith ((S.card : NNReal) / (N : NNReal)) (normIterMap p S N)
      (Set.Ici (subsetMass p S)) := by
    refine (convex_Ici _).lipschitzOnWith_of_nnNorm_deriv_le
      (fun _ hZ ↦ (hasDerivAt_normIterMap hM hp (by omega) hZ).differentiableAt) fun Z hZ ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_div, NNReal.coe_natCast,
      NNReal.coe_natCast, abs_of_pos (deriv_normIterMap_pos hM hp (by omega) hZ)]
    exact (deriv_normIterMap_lt_card_div hM hp (by omega) hZ).le
  exact ⟨(div_lt_one hNpos).mpr (Nat.cast_lt.mpr hMN),
    hlip_on.mapsToRestrict (mapsTo_normIterMap_Ici hM hp (by omega))⟩

/-- Existence and uniqueness of the normalization fixed point `Z ≥ subsetMass p S` satisfying
`normIterMap p S N Z = Z` when `2 ≤ S.card`, `0 < p` on `S`, and `S.card < N`. -/
theorem existsUnique_fixedPt_normIterMap {p : D → ℝ} {S : Finset D} (hM : 2 ≤ S.card)
    (hp : ∀ i ∈ S, 0 < p i) {N : ℕ} (hMN : S.card < N) :
    ∃! Z : ℝ, subsetMass p S ≤ Z ∧ normIterMap p S N Z = Z := by
  have hsc : IsComplete (Set.Ici (subsetMass p S)) := isClosed_Ici.isComplete
  have hmaps := mapsTo_normIterMap_Ici hM hp (N := N) (by omega)
  have hcontr := contractingWith_normIterMap_Ici hM hp hMN
  obtain ⟨Zstar, hZ_mem, hZ_fix, -, -⟩ :=
    hcontr.exists_fixedPoint' hsc hmaps (Set.mem_Ici.mpr le_rfl) (edist_ne_top _ _)
  refine ⟨Zstar, ⟨hZ_mem, hZ_fix⟩, fun Z ⟨hZ_ge, hZ_eq⟩ ↦ ?_⟩
  let fS := hmaps.restrict (normIterMap p S N) _ _
  exact congrArg Subtype.val (hcontr.fixedPoint_unique'
    (Subtype.ext hZ_eq : Function.IsFixedPt fS ⟨Z, hZ_ge⟩)
    (Subtype.ext hZ_fix : Function.IsFixedPt fS ⟨Zstar, hZ_mem⟩))

/-- The unique normalization constant `Z ≥ subsetMass p S` solving `normIterMap p S N Z = Z`
in the interior regime `2 ≤ S.card < N` with `0 < p` on `S`. -/
def normFixedPt {p : D → ℝ} {S : Finset D} (hM : 2 ≤ S.card) (hp : ∀ i ∈ S, 0 < p i)
    {N : ℕ} (hMN : S.card < N) : ℝ :=
  (existsUnique_fixedPt_normIterMap hM hp hMN).choose

/-- `normFixedPt` is bounded below by `subsetMass p S`. -/
theorem subsetMass_le_normFixedPt {p : D → ℝ} {S : Finset D} (hM : 2 ≤ S.card)
    (hp : ∀ i ∈ S, 0 < p i) {N : ℕ} (hMN : S.card < N) :
    subsetMass p S ≤ normFixedPt hM hp hMN :=
  (existsUnique_fixedPt_normIterMap hM hp hMN).choose_spec.1.1

/-- Fixed-point equation `normIterMap p S N (normFixedPt hM hp hMN) = normFixedPt hM hp hMN`. -/
@[simp, grind =]
theorem normIterMap_normFixedPt {p : D → ℝ} {S : Finset D} (hM : 2 ≤ S.card)
    (hp : ∀ i ∈ S, 0 < p i) {N : ℕ} (hMN : S.card < N) :
    normIterMap p S N (normFixedPt hM hp hMN) = normFixedPt hM hp hMN :=
  (existsUnique_fixedPt_normIterMap hM hp hMN).choose_spec.1.2

/-- Strict inequality `subsetMass p S < normFixedPt hM hp hMN`. -/
theorem subsetMass_lt_normFixedPt {p : D → ℝ} {S : Finset D} (hM : 2 ≤ S.card)
    (hp : ∀ i ∈ S, 0 < p i) {N : ℕ} (hMN : S.card < N) :
    subsetMass p S < normFixedPt hM hp hMN :=
  lt_of_le_of_ne (subsetMass_le_normFixedPt hM hp hMN) fun heq ↦ by
    have hlt := lt_normIterMap_at_subsetMass hM hp (N := N) (by omega)
    rw [heq, normIterMap_normFixedPt] at hlt; exact hlt.false

/-- Uniqueness characterization of `normFixedPt`: any `Z ≥ subsetMass p S` satisfying
`normIterMap p S N Z = Z` equals `normFixedPt hM hp hMN`. -/
theorem eq_normFixedPt_of_fixedPt {p : D → ℝ} {S : Finset D} (hM : 2 ≤ S.card)
    (hp : ∀ i ∈ S, 0 < p i) {N : ℕ} (hMN : S.card < N) {Z : ℝ}
    (hZ : subsetMass p S ≤ Z) (hfix : normIterMap p S N Z = Z) :
    Z = normFixedPt hM hp hMN :=
  (existsUnique_fixedPt_normIterMap hM hp hMN).choose_spec.2 Z ⟨hZ, hfix⟩

/-- Picard iteration: starting from any `Z₀ ≥ subsetMass p S`, the iterates
`(normIterMap p S N)^[k] Z₀` converge to `normFixedPt hM hp hMN` as `k → ∞`. -/
theorem tendsto_iterate_normIterMap {p : D → ℝ} {S : Finset D} (hM : 2 ≤ S.card)
    (hp : ∀ i ∈ S, 0 < p i) {N : ℕ} (hMN : S.card < N) {Z₀ : ℝ}
    (hZ₀ : subsetMass p S ≤ Z₀) :
    Tendsto (fun k : ℕ ↦ (normIterMap p S N)^[k] Z₀) atTop (𝓝 (normFixedPt hM hp hMN)) := by
  obtain ⟨Zstar, hZ_mem, hZ_fix, h_tendsto, -⟩ :=
    (contractingWith_normIterMap_Ici hM hp hMN).exists_fixedPoint' isClosed_Ici.isComplete
      (mapsTo_normIterMap_Ici hM hp (by omega)) hZ₀ (edist_ne_top _ _)
  rwa [eq_normFixedPt_of_fixedPt hM hp hMN hZ_mem hZ_fix] at h_tendsto

end ContractionAndFixedPoint

section FintypeFixedPointAndGoodTuring

variable {D : Type*} [Fintype D]

/-- Exactness on the constant observable `1`: when `Z` is set to `normFixedPt` on `sampledSet c`,
`htEstimator` evaluates `fun _ ↦ 1` to `1`. -/
theorem htEstimator_normFixedPt_one {p : D → ℝ} {c : D → ℕ}
    (hM : 2 ≤ (sampledSet c).card) (hp : ∀ i ∈ sampledSet c, 0 < p i)
    {N : ℕ} (hMN : (sampledSet c).card < N) :
    htEstimator p (normFixedPt hM hp hMN) N c (fun _ ↦ 1) = 1 := by
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < (sampledSet c).card)
  have hZ_pos : 0 < normFixedPt hM hp hMN :=
    ((hp i₀ hi₀).trans (lt_subsetMass_of_two_le_card hM hp hi₀)).trans
      (subsetMass_lt_normFixedPt hM hp hMN)
  exact (htEstimator_one_eq_one_iff hZ_pos.ne' N c).mpr (normIterMap_normFixedPt hM hp hMN).symm

/-- Picard iteration initialized at the Good--Turing estimate `goodTuringInitialZ p c N` converges
to `normFixedPt` whenever `2 ≤ sampledCard c < N`, `0 ≤ p`, and `0 < p` on `sampledSet c`. -/
theorem tendsto_iterate_normIterMap_goodTuring {p : D → ℝ} {c : D → ℕ}
    (hM : 2 ≤ sampledCard c) {N : ℕ} (hMN : sampledCard c < N)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_pos : ∀ i ∈ sampledSet c, 0 < p i) :
    Tendsto (fun k : ℕ ↦ (normIterMap p (sampledSet c) N)^[k] (goodTuringInitialZ p c N))
      atTop (𝓝 (normFixedPt (sampledCard_def c ▸ hM) hp_pos (sampledCard_def c ▸ hMN))) :=
  tendsto_iterate_normIterMap (sampledCard_def c ▸ hM) hp_pos (sampledCard_def c ▸ hMN)
    (subsetMass_le_goodTuringInitialZ hp_nonneg ((singletonCount_le_sampledCard c).trans_lt hMN))

end FintypeFixedPointAndGoodTuring

section NewtonAndSecant

variable {D : Type*}

/-- One step of Newton's method for solving `normIterMap p S N Z - Z = 0`:
$Z \mapsto Z - (\phi(Z) - Z) / (\phi'(Z) - 1)$. -/
def newtonStep (p : D → ℝ) (S : Finset D) (N : ℕ) (Z : ℝ) : ℝ :=
  Z - (normIterMap p S N Z - Z) / (deriv (normIterMap p S N) Z - 1)

/-- Definitional expansion of `newtonStep`. -/
theorem newtonStep_def (p : D → ℝ) (S : Finset D) (N : ℕ) (Z : ℝ) :
    newtonStep p S N Z = Z - (normIterMap p S N Z - Z) / (deriv (normIterMap p S N) Z - 1) := rfl

private lemma sub_normIterMap_strictMonoOn {p : D → ℝ} {S : Finset D} (hM : 2 ≤ S.card)
    (hp : ∀ i ∈ S, 0 < p i) {N : ℕ} (hMN : S.card < N) :
    StrictMonoOn (fun Z : ℝ ↦ Z - normIterMap p S N Z) (Set.Ici (subsetMass p S)) := by
  have h1N : 1 ≤ N := by omega
  have h2N : 2 ≤ N := by omega
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun _ hZ ↦ continuousWithinAt_id.sub
      (hasDerivAt_normIterMap hM hp h1N hZ).continuousAt.continuousWithinAt) fun Z hZ ↦ ?_
  have hZ' : subsetMass p S ≤ Z := interior_subset hZ
  have hd : HasDerivAt (fun x : ℝ ↦ x - normIterMap p S N x)
      (1 - deriv (normIterMap p S N) Z) Z :=
    (hasDerivAt_id Z).sub (hasDerivAt_normIterMap hM hp h1N hZ').differentiableAt.hasDerivAt
  rw [hd.deriv]
  linarith [(deriv_normIterMap_lt_card_div hM hp h2N hZ').trans
    ((div_lt_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_lt.mpr hMN))]

private lemma newtonStep_bounds {p : D → ℝ} {S : Finset D} (hM : 2 ≤ S.card)
    (hp : ∀ i ∈ S, 0 < p i) {N : ℕ} (hMN : S.card < N) {Z : ℝ}
    (hZ_ge : subsetMass p S ≤ Z) (hZ_le : Z ≤ normFixedPt hM hp hMN) :
    Z ≤ newtonStep p S N Z ∧ newtonStep p S N Z ≤ normFixedPt hM hp hMN := by
  have h2N : 2 ≤ N := by omega
  have hderiv_lt1 : deriv (normIterMap p S N) Z < 1 :=
    (deriv_normIterMap_lt_card_div hM hp h2N hZ_ge).trans
      ((div_lt_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_lt.mpr hMN))
  have h1_sub_pos : 0 < 1 - deriv (normIterMap p S N) Z := sub_pos.mpr hderiv_lt1
  have hstep_eq : newtonStep p S N Z =
      Z + (normIterMap p S N Z - Z) / (1 - deriv (normIterMap p S N) Z) := by
    rw [newtonStep_def]; have hden : deriv (normIterMap p S N) Z - 1 ≠ 0 := by linarith
    field_simp [hden, h1_sub_pos.ne']; ring
  rcases eq_or_lt_of_le hZ_le with rfl | hZ_lt
  · simp [hstep_eq, normIterMap_normFixedPt]
  · have hZstar_mem : normFixedPt hM hp hMN ∈ Set.Ici (subsetMass p S) :=
      subsetMass_le_normFixedPt hM hp hMN
    have hg_lt := sub_normIterMap_strictMonoOn hM hp hMN hZ_ge hZstar_mem hZ_lt
    dsimp only at hg_lt; rw [normIterMap_normFixedPt, sub_self] at hg_lt
    have hleft : Z ≤ newtonStep p S N Z := hstep_eq ▸
      le_add_of_nonneg_right (div_nonneg (by linarith) h1_sub_pos.le)
    have hslope := (strictConvexOn_normIterMap hM hp h2N).deriv_lt_slope hZ_ge hZstar_mem hZ_lt
      (hasDerivAt_normIterMap hM hp (by omega) hZ_ge).differentiableAt
    rw [slope_def_field] at hslope
    have hlin := (lt_div_iff₀ (sub_pos.mpr hZ_lt)).mp hslope; rw [normIterMap_normFixedPt] at hlin
    have hdiv_lt : (normIterMap p S N Z - Z) / (1 - deriv (normIterMap p S N) Z) <
        normFixedPt hM hp hMN - Z := (div_lt_iff₀ h1_sub_pos).mpr (by linarith)
    exact ⟨hleft, by rw [hstep_eq]; linarith⟩

/-- Newton iteration: starting from any `Z₀ ∈ Set.Icc (subsetMass p S) (normFixedPt hM hp hMN)`,
the iterates `(newtonStep p S N)^[k] Z₀` converge monotonically to `normFixedPt hM hp hMN`. -/
theorem tendsto_iterate_newtonStep {p : D → ℝ} {S : Finset D} (hM : 2 ≤ S.card)
    (hp : ∀ i ∈ S, 0 < p i) {N : ℕ} (hMN : S.card < N) {Z₀ : ℝ}
    (hZ₀ : Z₀ ∈ Set.Icc (subsetMass p S) (normFixedPt hM hp hMN)) :
    Tendsto (fun k : ℕ ↦ (newtonStep p S N)^[k] Z₀) atTop (𝓝 (normFixedPt hM hp hMN)) := by
  have h2N : 2 ≤ N := by omega
  have hmem : ∀ k : ℕ, (newtonStep p S N)^[k] Z₀ ∈
      Set.Icc (subsetMass p S) (normFixedPt hM hp hMN) := fun k ↦ by
    induction k with
    | zero => exact hZ₀
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hle1, hle2⟩ := newtonStep_bounds hM hp hMN ih.1 ih.2
      exact ⟨ih.1.trans hle1, hle2⟩
  let L := ⨆ k : ℕ, (newtonStep p S N)^[k] Z₀
  have hL_tend : Tendsto (fun k : ℕ ↦ (newtonStep p S N)^[k] Z₀) atTop (𝓝 L) :=
    tendsto_atTop_ciSup (monotone_nat_of_le_succ fun k ↦ by
        rw [Function.iterate_succ_apply']
        exact (newtonStep_bounds hM hp hMN (hmem k).1 (hmem k).2).1)
      ⟨normFixedPt hM hp hMN, Set.forall_mem_range.mpr fun k ↦ (hmem k).2⟩
  have hL_ge : subsetMass p S ≤ L :=
    ge_of_tendsto hL_tend (Eventually.of_forall fun k ↦ (hmem k).1)
  have hden_L_ne : deriv (normIterMap p S N) L - 1 ≠ 0 := by
    linarith [(deriv_normIterMap_lt_card_div hM hp h2N hL_ge).trans
      ((div_lt_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_lt.mpr hMN))]
  have hnu_cont : ContinuousAt (newtonStep p S N) L := by
    rw [funext (newtonStep_def p S N)]
    exact continuousAt_id.sub (((hasDerivAt_normIterMap hM hp (by omega)
        hL_ge).continuousAt.sub continuousAt_id).div
      ((differentiableAt_of_deriv_ne_zero
        (deriv_deriv_normIterMap_pos hM hp h2N hL_ge).ne').continuousAt.sub continuousAt_const)
      hden_L_ne)
  have hshift : Tendsto (fun k : ℕ ↦ newtonStep p S N ((newtonStep p S N)^[k] Z₀)) atTop (𝓝 L) :=
    by simpa [Function.iterate_succ_apply'] using (tendsto_add_atTop_iff_nat 1).mpr hL_tend
  have hnu_fix := tendsto_nhds_unique (hnu_cont.tendsto.comp hL_tend) hshift
  rw [newtonStep_def] at hnu_fix
  have hphi_fix : normIterMap p S N L = L :=
    (div_eq_zero_iff.mp (by linarith :
      (normIterMap p S N L - L) / (deriv (normIterMap p S N) L - 1) = 0)).elim
      (by intro h; linarith) fun h ↦ False.elim (hden_L_ne h)
  rwa [← eq_normFixedPt_of_fixedPt hM hp hMN hL_ge hphi_fix]

/-- Two-point secant update for solving `Z - normIterMap p S N Z = 0`:
$v - \frac{(v - \phi(v))(v - u)}{(v - \phi(v)) - (u - \phi(u))}$. -/
def secantStep (p : D → ℝ) (S : Finset D) (N : ℕ) (u v : ℝ) : ℝ :=
  v - (v - normIterMap p S N v) * (v - u) /
    ((v - normIterMap p S N v) - (u - normIterMap p S N u))

/-- Definitional expansion of `secantStep`. -/
theorem secantStep_def (p : D → ℝ) (S : Finset D) (N : ℕ) (u v : ℝ) :
    secantStep p S N u v = v - (v - normIterMap p S N v) * (v - u) /
      ((v - normIterMap p S N v) - (u - normIterMap p S N u)) := rfl

/-- Recursive sequence of secant iterates starting from initial points `Z₀` and `Z₁`. -/
def secantSeq (p : D → ℝ) (S : Finset D) (N : ℕ) (Z₀ Z₁ : ℝ) : ℕ → ℝ
  | 0 => Z₀
  | 1 => Z₁
  | k + 2 => secantStep p S N (secantSeq p S N Z₀ Z₁ k) (secantSeq p S N Z₀ Z₁ (k + 1))

@[simp, grind =] theorem secantSeq_zero (p : D → ℝ) (S : Finset D) (N : ℕ) (Z₀ Z₁ : ℝ) :
    secantSeq p S N Z₀ Z₁ 0 = Z₀ := rfl

@[simp, grind =] theorem secantSeq_one (p : D → ℝ) (S : Finset D) (N : ℕ) (Z₀ Z₁ : ℝ) :
    secantSeq p S N Z₀ Z₁ 1 = Z₁ := rfl

@[simp, grind =] theorem secantSeq_add_two (p : D → ℝ) (S : Finset D) (N : ℕ) (Z₀ Z₁ : ℝ) (k : ℕ) :
    secantSeq p S N Z₀ Z₁ (k + 2) =
      secantStep p S N (secantSeq p S N Z₀ Z₁ k) (secantSeq p S N Z₀ Z₁ (k + 1)) := rfl

private lemma secantStep_bounds {p : D → ℝ} {S : Finset D} (hM : 2 ≤ S.card)
    (hp : ∀ i ∈ S, 0 < p i) {N : ℕ} (hMN : S.card < N) {u v : ℝ}
    (hu : subsetMass p S ≤ u) (huv : u < v) (hv : v ≤ normFixedPt hM hp hMN) :
    v ≤ secantStep p S N u v ∧ secantStep p S N u v ≤ normFixedPt hM hp hMN ∧
      (v < normFixedPt hM hp hMN → v < secantStep p S N u v ∧
        secantStep p S N u v < normFixedPt hM hp hMN) := by
  have h2N : 2 ≤ N := by omega
  let Zstar := normFixedPt hM hp hMN
  let g : ℝ → ℝ := fun x ↦ x - normIterMap p S N x
  have hg_mono := sub_normIterMap_strictMonoOn hM hp hMN
  have hv_ge : subsetMass p S ≤ v := hu.trans huv.le
  have hZstar_ge : subsetMass p S ≤ Zstar := subsetMass_le_normFixedPt hM hp hMN
  have hden_pos : 0 < g v - g u := sub_pos.mpr (hg_mono hu hv_ge huv)
  have hgZstar : g Zstar = 0 := by dsimp [g, Zstar]; rw [normIterMap_normFixedPt, sub_self]
  have hgv_le : g v ≤ 0 := (eq_or_lt_of_le hv).elim (fun h ↦ h ▸ hgZstar.le)
    fun hlt ↦ (hg_mono hv_ge hZstar_ge hlt).le.trans hgZstar.le
  have hstep_g : secantStep p S N u v = v + (-g v) * (v - u) / (g v - g u) := by
    rw [secantStep_def]; dsimp [g]; ring
  have hvu_pos : 0 < v - u := sub_pos.mpr huv
  have hleft : v ≤ secantStep p S N u v := hstep_g ▸ le_add_of_nonneg_right
    (div_nonneg (mul_nonneg (neg_nonneg.mpr hgv_le) hvu_pos.le) hden_pos.le)
  rcases eq_or_lt_of_le hv with rfl | hv_lt
  · exact ⟨hleft, by rw [hstep_g, hgZstar, neg_zero, zero_mul, zero_div, add_zero],
      fun h ↦ False.elim h.false⟩
  · have hgv_lt : g v < 0 := by linarith [hg_mono hv_ge hZstar_ge hv_lt]
    have hstrict_left : v < secantStep p S N u v := hstep_g ▸
      lt_add_of_pos_right v (div_pos (mul_pos (neg_pos.mpr hgv_lt) hvu_pos) hden_pos)
    have hphi_sec := (strictConvexOn_normIterMap hM hp h2N).secant_strict_mono hv_ge hu hZstar_ge
      huv.ne hv_lt.ne' (huv.trans hv_lt)
    have hslope_phi : (normIterMap p S N v - normIterMap p S N u) / (v - u) <
        (normIterMap p S N Zstar - normIterMap p S N v) / (Zstar - v) := by
      rwa [← show (normIterMap p S N u - normIterMap p S N v) / (u - v) =
          (normIterMap p S N v - normIterMap p S N u) / (v - u) by rw [← neg_div_neg_eq]; ring_nf]
    have hZstar_sub_pos : 0 < Zstar - v := sub_pos.mpr hv_lt
    have hg_slope_gt : (g Zstar - g v) / (Zstar - v) < (g v - g u) / (v - u) := by
      have h1 : (g v - g u) / (v - u) = 1 - (normIterMap p S N v - normIterMap p S N u) / (v - u) :=
        by dsimp [g]; field_simp [hvu_pos.ne']; ring
      have h2 : (g Zstar - g v) / (Zstar - v) =
          1 - (normIterMap p S N Zstar - normIterMap p S N v) / (Zstar - v) := by
        dsimp [g]; field_simp [hZstar_sub_pos.ne']; ring
      linarith
    rw [hgZstar, zero_sub] at hg_slope_gt
    have hmul_lt : (-g v) * (v - u) < (Zstar - v) * (g v - g u) := by
      linarith [(div_lt_div_iff₀ hZstar_sub_pos hvu_pos).mp hg_slope_gt]
    have hstrict_right : secantStep p S N u v < Zstar := by
      linarith [hstep_g, (div_lt_iff₀ hden_pos).mpr hmul_lt]
    exact ⟨hleft, hstrict_right.le, fun _ ↦ ⟨hstrict_left, hstrict_right⟩⟩

/-- Secant iteration: starting from any two distinct points
`subsetMass p S ≤ Z₀ < Z₁ ≤ normFixedPt hM hp hMN`, the secant sequence `secantSeq p S N Z₀ Z₁`
converges monotonically to `normFixedPt hM hp hMN`. -/
theorem tendsto_secantSeq {p : D → ℝ} {S : Finset D} (hM : 2 ≤ S.card)
    (hp : ∀ i ∈ S, 0 < p i) {N : ℕ} (hMN : S.card < N) {Z₀ Z₁ : ℝ}
    (hZ₀ : subsetMass p S ≤ Z₀) (h01 : Z₀ < Z₁) (hZ₁ : Z₁ ≤ normFixedPt hM hp hMN) :
    Tendsto (secantSeq p S N Z₀ Z₁) atTop (𝓝 (normFixedPt hM hp hMN)) := by
  rcases eq_or_lt_of_le hZ₁ with rfl | hZ₁_lt
  · have hconst : ∀ k : ℕ, secantSeq p S N Z₀ (normFixedPt hM hp hMN) (k + 1) =
        normFixedPt hM hp hMN := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show k + 1 + 1 = k + 2 by omega, secantSeq_add_two, ih, secantStep_def,
          normIterMap_normFixedPt, sub_self, zero_mul, zero_div, sub_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    exact (hconst m).symm
  · have hinv : ∀ k : ℕ, subsetMass p S ≤ secantSeq p S N Z₀ Z₁ k ∧
        secantSeq p S N Z₀ Z₁ k < secantSeq p S N Z₀ Z₁ (k + 1) ∧
        secantSeq p S N Z₀ Z₁ (k + 1) < normFixedPt hM hp hMN := fun k ↦ by
      induction k with
      | zero => simpa using ⟨hZ₀, h01, hZ₁_lt⟩
      | succ k ih =>
        rw [show k + 1 + 1 = k + 2 by omega, secantSeq_add_two]
        obtain ⟨hgt, hlt⟩ := (secantStep_bounds hM hp hMN ih.1 ih.2.1 ih.2.2.le).2.2 ih.2.2
        exact ⟨ih.1.trans ih.2.1.le, hgt, hlt⟩
    let z := secantSeq p S N Z₀ Z₁
    let L := ⨆ k : ℕ, z k
    have hL_tend : Tendsto z atTop (𝓝 L) :=
      tendsto_atTop_ciSup (monotone_nat_of_le_succ fun k ↦ (hinv k).2.1.le)
        ⟨normFixedPt hM hp hMN,
          Set.forall_mem_range.mpr fun k ↦ ((hinv k).2.1.trans (hinv k).2.2).le⟩
    have hL_ge : subsetMass p S ≤ L :=
      ge_of_tendsto hL_tend (Eventually.of_forall fun k ↦ (hinv k).1)
    let g : ℝ → ℝ := fun x ↦ x - normIterMap p S N x
    have hg_cont : ContinuousAt g L :=
      continuousAt_id.sub (hasDerivAt_normIterMap hM hp (by omega) hL_ge).continuousAt
    have hz1_tend := (tendsto_add_atTop_iff_nat 1).mpr hL_tend
    have hdiff_tend : Tendsto (fun k : ℕ ↦ z (k + 2) - z (k + 1)) atTop (𝓝 0) := by
      simpa using ((tendsto_add_atTop_iff_nat 2).mpr hL_tend).sub hz1_tend
    have hgz1_nonneg : ∀ k : ℕ, 0 ≤ -g (z (k + 1)) := fun k ↦ by
      have hlt := sub_normIterMap_strictMonoOn hM hp hMN ((hinv k).1.trans (hinv k).2.1.le)
        (subsetMass_le_normFixedPt hM hp hMN) (hinv k).2.2
      dsimp only [g] at hlt ⊢; rw [normIterMap_normFixedPt, sub_self] at hlt; linarith
    have hgz1_le : ∀ k : ℕ, -g (z (k + 1)) ≤ z (k + 2) - z (k + 1) := fun k ↦ by
      have hk := hinv k
      have hzk1_ge : subsetMass p S ≤ z (k + 1) := hk.1.trans hk.2.1.le
      have hdiff_pos : 0 < z (k + 1) - z k := sub_pos.mpr hk.2.1
      have hphi_lt := strictMonoOn_normIterMap hM hp (N := N) (by omega) hk.1 hzk1_ge hk.2.1
      have hslope_lt1 : (g (z (k + 1)) - g (z k)) / (z (k + 1) - z k) < 1 := by
        have hrew : (g (z (k + 1)) - g (z k)) / (z (k + 1) - z k) =
            1 - (normIterMap p S N (z (k + 1)) - normIterMap p S N (z k)) / (z (k + 1) - z k) := by
          dsimp [g]; field_simp [hdiff_pos.ne']; ring
        linarith [div_pos (sub_pos.mpr hphi_lt) hdiff_pos]
      have hden_pos := sub_pos.mpr (sub_normIterMap_strictMonoOn hM hp hMN hk.1 hzk1_ge hk.2.1)
      have hstep : z (k + 2) - z (k + 1) =
          (-g (z (k + 1))) * (z (k + 1) - z k) / (g (z (k + 1)) - g (z k)) := by
        change secantSeq p S N Z₀ Z₁ (k + 2) - z (k + 1) = _
        rw [secantSeq_add_two, secantStep_def]; dsimp [z, g]; ring
      rw [hstep, le_div_iff₀ hden_pos]
      exact mul_le_mul_of_nonneg_left ((div_lt_one hdiff_pos).mp hslope_lt1).le (hgz1_nonneg k)
    have hneg_gL : -g L = 0 := tendsto_nhds_unique ((hg_cont.tendsto.comp hz1_tend).neg)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff_tend hgz1_nonneg hgz1_le)
    rwa [← eq_normFixedPt_of_fixedPt hM hp hMN hL_ge (by dsimp [g] at hneg_gL; linarith)]

end NewtonAndSecant

/-! ### Singleton monotone convergence, full-support consistency, and interior witness -/

section SingletonConvergenceAndWitnesses

private lemma normIterMap_singleton_bounds {D : Type*} {p : D → ℝ} (i₀ : D) {N : ℕ}
    (hN : 2 ≤ N) (hp : 0 < p i₀) {Z : ℝ} (hZ : subsetMass p {i₀} ≤ Z) :
    subsetMass p {i₀} ≤ normIterMap p {i₀} N Z ∧ normIterMap p {i₀} N Z ≤ Z := by
  have hpZ : p i₀ ≤ Z := subsetMass_singleton p i₀ ▸ hZ
  have hZpos : 0 < Z := hp.trans_le hpZ
  let x : ℝ := p i₀ / Z
  let u : ℝ := 1 - x
  have hu0 : 0 ≤ u := sub_nonneg.mpr ((div_le_one hZpos).mpr hpZ)
  have hu1 : u < 1 := sub_lt_self 1 (div_pos hp hZpos)
  have hden_pos : 0 < 1 - u ^ N := sub_pos.mpr (pow_lt_one₀ hu0 hu1 (by omega))
  rw [normIterMap_singleton, subsetMass_singleton]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hden_pos]
    exact mul_le_of_le_one_right hp.le (sub_le_self 1 (pow_nonneg hu0 N))
  · have hgeom : 1 - u ^ N = (∑ k ∈ Finset.range N, u ^ k) * x := by
      simpa [u] using (geom_sum_mul_neg u N).symm
    have hsum_ge1 : 1 ≤ ∑ k ∈ Finset.range N, u ^ k := by
      calc (1 : ℝ) = u ^ 0 := (pow_zero u).symm
        _ ≤ ∑ k ∈ Finset.range N, u ^ k :=
            Finset.single_le_sum (fun k _ ↦ pow_nonneg hu0 k) (Finset.mem_range.mpr (by omega))
    rw [div_le_iff₀ hden_pos, hgeom, show Z * ((∑ k ∈ Finset.range N, u ^ k) * x) =
      p i₀ * ∑ k ∈ Finset.range N, u ^ k by
        rw [show Z * ((∑ k ∈ Finset.range N, u ^ k) * x) =
          (Z * x) * ∑ k ∈ Finset.range N, u ^ k by ring, mul_div_cancel₀ (p i₀) hZpos.ne']]
    exact le_mul_of_one_le_right hp.le hsum_ge1

/-- Global monotone convergence on a singleton `{i₀}`: for `2 ≤ N`, `0 < p i₀`, and
`subsetMass p {i₀} ≤ Z₀`, the Picard iterates `(normIterMap p {i₀} N)^[k] Z₀` decrease
monotonically to `subsetMass p {i₀}` as `k → ∞`. -/
theorem tendsto_iterate_normIterMap_singleton {D : Type*} {p : D → ℝ} (i₀ : D) {N : ℕ}
    (hN : 2 ≤ N) (hp : 0 < p i₀) {Z₀ : ℝ} (hZ₀ : subsetMass p {i₀} ≤ Z₀) :
    Tendsto (fun k : ℕ ↦ (normIterMap p {i₀} N)^[k] Z₀) atTop (𝓝 (subsetMass p {i₀})) := by
  let φ := normIterMap p {i₀} N
  have hge : ∀ k : ℕ, subsetMass p {i₀} ≤ φ^[k] Z₀ := fun k ↦ by
    induction k with
    | zero => exact hZ₀
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (normIterMap_singleton_bounds i₀ hN hp ih).1
  have hanti : Antitone (fun k : ℕ ↦ φ^[k] Z₀) := antitone_nat_of_succ_le fun k ↦ by
    rw [Function.iterate_succ_apply']
    exact (normIterMap_singleton_bounds i₀ hN hp (hge k)).2
  let L := ⨅ k : ℕ, φ^[k] Z₀
  have hL_tend : Tendsto (fun k : ℕ ↦ φ^[k] Z₀) atTop (𝓝 L) :=
    tendsto_atTop_ciInf hanti ⟨subsetMass p {i₀}, Set.forall_mem_range.mpr hge⟩
  have hL_ge : subsetMass p {i₀} ≤ L := le_ciInf hge
  have hpL : p i₀ ≤ L := subsetMass_singleton p i₀ ▸ hL_ge
  have hLpos : 0 < L := hp.trans_le hpL
  have hdenL_ne : 1 - (1 - p i₀ / L) ^ N ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ (sub_nonneg.mpr ((div_le_one hLpos).mpr hpL))
      (sub_lt_self 1 (div_pos hp hLpos)) (by omega))).ne'
  have hcont : ContinuousAt φ L := by
    rw [show φ = fun x : ℝ ↦ p i₀ / (1 - (1 - p i₀ / x) ^ N) from
      funext fun x ↦ by dsimp only [φ]; rw [normIterMap_singleton, subsetMass_singleton]]
    exact continuousAt_const.div (continuousAt_const.sub
      ((continuousAt_const.sub (continuousAt_const.div continuousAt_id hLpos.ne')).pow N))
      hdenL_ne
  have hshift : Tendsto (fun k : ℕ ↦ φ (φ^[k] Z₀)) atTop (𝓝 L) := by
    simpa [Function.iterate_succ_apply'] using (tendsto_add_atTop_iff_nat 1).mpr hL_tend
  have hL_fix : normIterMap p {i₀} N L = L :=
    tendsto_nhds_unique (hcont.tendsto.comp hL_tend) hshift
  rwa [normIterMap_singleton_unique_fixedPt p i₀ hN hp hL_ge hL_fix] at hL_tend

/-- Full-support large-`N` consistency: when `0 < p` on a nonempty `sampledSet c` that carries all
of `totalMass p` (`p i = 0` outside `sampledSet c`), evaluating `htEstimator` at `Z = totalMass p`
converges as `N → ∞` to the true weighted average `weightedAvg p f`. -/
theorem tendsto_htEstimator_atTop_trials_of_full_support {D : Type*} [Fintype D]
    {p : D → ℝ} {c : D → ℕ}
    (hp_pos : ∀ i ∈ sampledSet c, 0 < p i) (hS_ne : (sampledSet c).Nonempty)
    (hfull : subsetMass p (sampledSet c) = totalMass p)
    (hp_zero : ∀ i ∉ sampledSet c, p i = 0) (f : D → ℝ) :
    Tendsto (fun N : ℕ ↦ htEstimator p (totalMass p) N c f) atTop (𝓝 (weightedAvg p f)) := by
  have havg : weightedAvg p f =
      (subsetMass p (sampledSet c))⁻¹ * ∑ i ∈ sampledSet c, p i * f i := by
    rw [weightedAvg_def, ← hfull]
    congr 1
    exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
      rw [hp_zero i hi, zero_mul]).symm
  rw [← hfull, havg]
  exact tendsto_htEstimator_atTop_trials_of_concentrated hp_pos hS_ne f

/-- Non-vacuity witness for the interior normalization regime `2 ≤ (sampledSet c).card < N`:
on `Fin 3` with weights `p = ![2, 1, 1]` and sample counts `c = ![2, 1, 0]` (`N = 3`, `M = 2`,
`M' = 1`), both `normFixedPt` and `goodTuringInitialZ` lie strictly above
`subsetMass p (sampledSet c)` and `htEstimator` at `normFixedPt` reproduces `1` on the constant
observable `1`. -/
theorem exists_interior_normalization_witness :
    ∃ (p : Fin 3 → ℝ) (c : Fin 3 → ℕ)
      (hM : 2 ≤ (sampledSet c).card) (hp : ∀ i ∈ sampledSet c, 0 < p i)
      (hMN : (sampledSet c).card < 3),
      totalCount c = 3 ∧
      (∀ i, 0 ≤ p i) ∧
      subsetMass p (sampledSet c) < normFixedPt hM hp hMN ∧
      subsetMass p (sampledSet c) < goodTuringInitialZ p c 3 ∧
      htEstimator p (normFixedPt hM hp hMN) 3 c (fun _ ↦ 1) = 1 := by
  let p : Fin 3 → ℝ := ![2, 1, 1]
  let c : Fin 3 → ℕ := ![2, 1, 0]
  have hS : sampledSet c = {0, 1} := by decide
  have hM : 2 ≤ (sampledSet c).card := by decide
  have hMN : (sampledSet c).card < 3 := by decide
  have htot : totalCount c = 3 := by decide
  have hsing : singletonCount c = 1 := by decide
  have hp : ∀ i ∈ sampledSet c, 0 < p i := by
    intro i hi
    rw [hS] at hi
    fin_cases hi <;> norm_num [p]
  have hp_nonneg : ∀ i, 0 ≤ p i := by
    intro i
    fin_cases i <;> norm_num [p]
  have hsub : subsetMass p (sampledSet c) = 3 := by
    rw [subsetMass_def, hS, Finset.sum_pair (by decide)]
    norm_num [p]
  have hgt : goodTuringInitialZ p c 3 = 9 / 2 := by
    rw [goodTuringInitialZ_def, goodTuringMissingMass_def, hsub, hsing]
    norm_num
  refine ⟨p, c, hM, hp, hMN, htot, hp_nonneg, subsetMass_lt_normFixedPt hM hp hMN, ?_,
    htEstimator_normFixedPt_one hM hp hMN⟩
  rw [hsub, hgt]
  norm_num

end SingletonConvergenceAndWitnesses

end Papers.arxiv_2507_19294
