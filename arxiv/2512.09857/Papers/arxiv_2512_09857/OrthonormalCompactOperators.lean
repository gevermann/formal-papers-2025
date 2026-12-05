module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svetlana Gorokhova, "On ortho and
   disjointly compact operators acting to Frechet spaces", arXiv:2512.09857,
   https://arxiv.org/abs/2512.09857. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2512_09857.OrthonormalCompact

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.AbsConvex
import Mathlib.Analysis.LocallyConvex.ContinuousOfBounded
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Orthonormal Compactness for Single Operators

This module formalizes the orthonormal compactness characterizations for single linear operators
acting from an infinite-dimensional real Hilbert space into Fréchet, metrizable locally convex,
and Banach spaces from Svetlana Gorokhova, *"On ortho and disjointly compact operators acting to
Fréchet spaces"* (`arXiv:2512.09857`), together with benchmark instantiations and counterexamples,
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `orthonormal_compact_op_totallyBounded_metrizable_tfae`: precompactness (`TotallyBounded`) and
  `seminormDist q`-nullity equivalence for operators into countable-seminorm locally convex spaces
  (without completeness).
* `orthonormal_compact_op_withSeminorms_metrizable_tfae`,
  `orthonormal_compact_op_metrizable_tfae`: relative compactness (`IsCompact (closure ...)`,
  equivalently `IsCompactOperator T`) and nullity equivalences for operators into Hausdorff
  countable-seminorm and metrizable locally convex spaces without completeness.
* `orthonormal_compact_op_withSeminorms_tfae`, `orthonormal_compact_op_frechet_tfae`:
  orthonormal compactness equivalences for operators `T : H →ₗ[ℝ] F` into a Fréchet space `F`.
* `isCompactOperator_banach_tfae`: orthonormal compactness equivalence for operators
  `T : H →ₗ[ℝ] X` into a Banach space `X`, deduced directly from the Fréchet-space criterion
  (`orthonormal_compact_op_frechet_tfae`).
* `halmos_not_compact_of_orthonormal_seq_bounded`: Halmos's diagonal counterexample (`ℓ² → ℓ²`
  taking `e_n ↦ e_n`) showing that mere boundedness on orthonormal sequences does not imply
  compactness.
* `not_isCompact_closure_of_totallyBounded_incomplete_metrizable`: counterexample illustrating the
  gap between `TotallyBounded` and `IsCompact (closure ...)` in an incomplete normed space `Y`.
* `exists_bounded_basis_compact_not_isCompactOperator`: Halmos's single-orthonormal-basis
  counterexample showing a bounded operator compact on one orthonormal basis need not be compact.
* `frechet_seq_space_inclusion_compact`: benchmark instantiation on `H = ℓ²(ℕ, ℝ)` and the
  Fréchet sequence space `F = ℕ → ℝ`.

## Source correspondence

* `\label{theorem-G2024}` (Section 3, Theorem 3.2, lines 240–252; metrizable remark, lines
  275–276, which holds verbatim with literal `IsCompact (closure ...)` and `IsCompactOperator T`
  without completeness): `orthonormal_compact_op_frechet_tfae`,
  `orthonormal_compact_op_withSeminorms_tfae`, `orthonormal_compact_op_metrizable_tfae`,
  `orthonormal_compact_op_withSeminorms_metrizable_tfae`,
  `orthonormal_compact_op_totallyBounded_metrizable_tfae`.
* `\label{oc-prop}` (Section 2, Proposition 2.1, lines 76–79 and line 274):
  `isCompactOperator_banach_tfae`.
* Section 2, lines 72–73 (orthonormal boundedness non-sufficiency, Halmos's diagonal example):
  `halmos_not_compact_of_orthonormal_seq_bounded`.
* Section 2, lines 82–83 (single-basis non-sufficiency):
  `exists_bounded_basis_compact_not_isCompactOperator`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_2512_09857

section OperatorCriteria

/-- Every orthonormal sequence in a real inner product space has inner products with any fixed
vector tending to `0`. -/
private lemma orthonormal_tendsto_inner_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : ℕ → H} (hu : Orthonormal ℝ u) (y : H) :
    Tendsto (fun n ↦ ⟪y, u n⟫_ℝ) atTop (𝓝 0) := by
  have hsum : Summable (fun n ↦ ‖⟪u n, y⟫_ℝ‖ ^ 2) := hu.inner_products_summable y
  have hlim : Tendsto (fun n ↦ ‖⟪u n, y⟫_ℝ‖ ^ 2) atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have hnorm : Tendsto (fun n ↦ |⟪y, u n⟫_ℝ|) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n ↦ |⟪y, u n⟫_ℝ| ^ 2) atTop (𝓝 0) := by
      simpa only [real_inner_comm, Real.norm_eq_abs] using hlim
    have hsqrt := hsq.sqrt
    simpa only [Real.sqrt_sq (abs_nonneg _), Real.sqrt_zero] using hsqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hnorm)

/-- Every orthonormal sequence in a real Hilbert space converges weakly to `0`. -/
private lemma tendsto_weak_zero_of_orthonormal {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {u : ℕ → H} (hu : Orthonormal ℝ u) :
    Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 0) := by
  have hzero : toWeakSpace ℝ H 0 = (0 : WeakSpace ℝ H) := rfl
  rw [← hzero, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro f
  rw [map_zero]
  let y : H := (InnerProductSpace.toDual ℝ H).symm f
  have hf_eq (z : H) : f z = ⟪y, z⟫_ℝ := by
    rw [← (InnerProductSpace.toDual ℝ H).apply_symm_apply f]
    simp [y]
  simp_rw [hf_eq]
  exact orthonormal_tendsto_inner_zero hu y

/-- If `M ≤ seminormDist q y 0` and `(2⁻¹ : ℝ) ^ N₀ < M / 2`, then at least one of the first
`N₀` seminorms satisfies `M / (2 * (N₀ + 1 : ℝ)) ≤ q k y`. -/
private lemma exists_seminorm_ge_of_seminormDist_ge {Y : Type*}
    [AddCommGroup Y] [Module ℝ Y] (q : ℕ → Seminorm ℝ Y)
    {M : ℝ} (hM_pos : 0 < M) {N₀ : ℕ} (hN₀_le : (2⁻¹ : ℝ) ^ N₀ < M / 2)
    {y : Y} (hy : M ≤ seminormDist q y 0) :
    ∃ k < N₀, M / (2 * (N₀ + 1 : ℝ)) ≤ q k y := by
  by_contra h_all
  push Not at h_all
  have h_head : ∑ k ∈ Finset.range N₀,
      (2⁻¹ : ℝ) ^ (k + 1) * (q k y / (1 + q k y)) < M / 2 := by
    calc ∑ k ∈ Finset.range N₀,
          (2⁻¹ : ℝ) ^ (k + 1) * (q k y / (1 + q k y))
        ≤ ∑ k ∈ Finset.range N₀, 1 * (M / (2 * (N₀ + 1 : ℝ))) := by
            refine Finset.sum_le_sum fun k hk ↦ mul_le_mul ?_ ?_ (by positivity) (by positivity)
            · exact pow_le_one₀ (by positivity) (by norm_num)
            · have hnn : 0 ≤ q k y := apply_nonneg _ _
              exact (div_le_self hnn (by linarith)).trans (h_all k (Finset.mem_range.mp hk)).le
      _ = (N₀ : ℝ) * (M / (2 * (N₀ + 1 : ℝ))) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ < M / 2 := by
            have hlt : (N₀ : ℝ) / (N₀ + 1 : ℝ) < 1 := by
              rw [div_lt_one (by positivity)]; linarith
            calc (N₀ : ℝ) * (M / (2 * (N₀ + 1 : ℝ)))
                = ((N₀ : ℝ) / (N₀ + 1 : ℝ)) * (M / 2) := by
                    field_simp [show (N₀ : ℝ) + 1 ≠ 0 by positivity]
              _ < 1 * (M / 2) := mul_lt_mul_of_pos_right hlt (half_pos hM_pos)
              _ = M / 2 := one_mul _
  have h_tail : ∑' k : ℕ, (2⁻¹ : ℝ) ^ (k + N₀ + 1) *
      (q (k + N₀) y / (1 + q (k + N₀) y)) ≤ (2⁻¹ : ℝ) ^ N₀ := by
    have hs_orig : Summable (fun k ↦ (2⁻¹ : ℝ) ^ (k + N₀ + 1) *
        (q (k + N₀) y / (1 + q (k + N₀) y))) := by
      have hs0 := (summable_seminormDist_term q y 0).comp_injective
        (fun a b (h : a + N₀ = b + N₀) ↦ by omega)
      refine hs0.congr fun k ↦ ?_
      simp only [Function.comp_apply, sub_zero]
    have hs_rhs : Summable (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ N₀ * (2⁻¹ : ℝ) ^ (k + 1)) := by
      refine ((summable_geometric_two' 1).mul_left ((2⁻¹ : ℝ) ^ N₀)).congr fun k ↦ ?_
      change (2⁻¹ : ℝ) ^ N₀ * ((1 : ℝ) / 2 / 2 ^ k) = (2⁻¹ : ℝ) ^ N₀ * (2⁻¹ : ℝ) ^ (k + 1)
      congr 1
      rw [one_div, div_eq_mul_inv, ← inv_pow, ← pow_succ']
    have ht : ∑' k : ℕ, (2⁻¹ : ℝ) ^ (k + N₀ + 1) *
        (q (k + N₀) y / (1 + q (k + N₀) y)) ≤
        ∑' k : ℕ, (2⁻¹ : ℝ) ^ N₀ * (2⁻¹ : ℝ) ^ (k + 1) := by
      refine hs_orig.tsum_le_tsum (fun k ↦ ?_) hs_rhs
      have hnn : 0 ≤ q (k + N₀) y := apply_nonneg _ _
      have hpow : (2⁻¹ : ℝ) ^ (k + N₀ + 1) = (2⁻¹ : ℝ) ^ N₀ * (2⁻¹ : ℝ) ^ (k + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]
      exact mul_le_of_le_one_right (by positivity)
        (div_le_one_of_le₀ (by linarith) (by positivity))
    have hgeom : ∑' k : ℕ, (2⁻¹ : ℝ) ^ N₀ * (2⁻¹ : ℝ) ^ (k + 1) = (2⁻¹ : ℝ) ^ N₀ := by
      rw [tsum_mul_left]
      have h1 : ∑' k : ℕ, (2⁻¹ : ℝ) ^ (k + 1) = 1 := by
        have hgs := hasSum_geometric_of_lt_one (by positivity) (by norm_num : (2⁻¹ : ℝ) < 1)
        have h1' : ∑' k : ℕ, (2⁻¹ : ℝ) ^ k = 2 := by rw [hgs.tsum_eq]; norm_num
        have : ∑' k : ℕ, (2⁻¹ : ℝ) ^ (k + 1) = (2⁻¹ : ℝ) * ∑' k : ℕ, (2⁻¹ : ℝ) ^ k := by
          rw [← tsum_mul_left]
          refine tsum_congr fun k ↦ by ring
        rw [this, h1']; norm_num
      rw [h1, mul_one]
    exact ht.trans_eq hgeom
  have h_sum_eq : seminormDist q y 0 =
      (∑ k ∈ Finset.range N₀, (2⁻¹ : ℝ) ^ (k + 1) * (q k y / (1 + q k y))) +
      ∑' k : ℕ, (2⁻¹ : ℝ) ^ (k + N₀ + 1) * (q (k + N₀) y / (1 + q (k + N₀) y)) := by
    rw [seminormDist_def]
    have heq := (summable_seminormDist_term q y 0).sum_add_tsum_nat_add N₀
    simpa only [sub_zero, add_assoc] using heq.symm
  linarith

/-- If `T : H →ₗ[ℝ] Y` maps every orthonormal basis set of `H` to a totally bounded set in a
countable-seminorm uniform additive group `Y`, then `T` is continuous. -/
private lemma continuous_of_orthonormalBasisSet_totallyBounded {H Y : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hH : ¬ FiniteDimensional ℝ H)
    [AddCommGroup Y] [Module ℝ Y] [UniformSpace Y] [IsUniformAddGroup Y]
    {q : ℕ → Seminorm ℝ Y} (hq : WithSeminorms q)
    {T : H →ₗ[ℝ] Y}
    (h2 : ∀ ℰ : Set H, IsOrthonormalBasisSet ℰ → TotallyBounded (T '' ℰ)) :
    Continuous T := by
  have : ContinuousSMul ℝ Y := hq.continuousSMul
  have : LocallyConvexSpace ℝ Y := hq.toLocallyConvexSpace
  have h3_set : ∀ u : ℕ → H, Orthonormal ℝ u →
      Bornology.IsVonNBounded ℝ {y | ∃ S ∈ ({T} : Set (H →ₗ[ℝ] Y)), ∃ n : ℕ, S (u n) = y} := by
    intro u hu
    obtain ⟨ℰ, huℰ, hℰ⟩ := Orthonormal.exists_isOrthonormalBasisSet_extension hu.toSubtypeRange
    refine isVonNBounded_of_totallyBounded_withSeminorms hq ((h2 ℰ hℰ).subset ?_)
    rintro y ⟨S, hS, n, rfl⟩
    rw [Set.mem_singleton_iff] at hS
    subst hS
    exact ⟨u n, huℰ ⟨n, rfl⟩, rfl⟩
  have hset_bdd :=
    ((isTopologicallyBoundedSet_tfae hH ({T} : Set (H →ₗ[ℝ] Y))).out 3 1).mp h3_set
  rw [isTopologicallyBoundedSet_singleton_iff] at hset_bdd
  exact (isTopologicallyBoundedOp_iff_continuous T).mp hset_bdd

/-- Given a totally bounded sequence `(z j)` in `Y` whose terms each satisfy `δ ≤ q k (z j)` for
some `k < N₀`, there exist a fixed index `c₀`, a center `v₁ : Y`, and a strictly increasing
subsequence `ψ` along which `δ ≤ q c₀ (z (ψ j))` and `q c₀ (z (ψ j) - v₁) < δ / 4`. -/
private lemma exists_subseq_seminorm_ge_close_of_totallyBounded {Y : Type*}
    [AddCommGroup Y] [Module ℝ Y] [UniformSpace Y] [IsUniformAddGroup Y]
    {q : ℕ → Seminorm ℝ Y} (hq : WithSeminorms q)
    {z : ℕ → Y} (hz_tb : TotallyBounded (Set.range z))
    {N₀ : ℕ} {δ : ℝ} (hδ_pos : 0 < δ)
    (h_some_k : ∀ j : ℕ, ∃ k < N₀, δ ≤ q k (z j)) :
    ∃ c₀ : ℕ, ∃ v₁ : Y, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      (∀ j : ℕ, δ ≤ q c₀ (z (ψ j))) ∧
      (∀ j : ℕ, q c₀ (z (ψ j) - v₁) < δ / 4) := by
  classical
  choose k_of hk_lt hk_ge using h_some_k
  obtain ⟨k₀, hk₀_inf⟩ :=
    Finite.exists_infinite_fiber (fun j : ℕ ↦ (⟨k_of j, hk_lt j⟩ : Fin N₀))
  let S₁ : Set ℕ := {j : ℕ | (⟨k_of j, hk_lt j⟩ : Fin N₀) = k₀}
  let _ : Infinite S₁ := hk₀_inf
  let e₁ : ℕ ≃o S₁ := Nat.Subtype.orderIsoOfNat S₁
  let ψ₁ : ℕ → ℕ := fun m ↦ (e₁ m : ℕ)
  have hψ₁_mono : StrictMono ψ₁ := fun _ _ hab ↦ e₁.strictMono hab
  let c₀ : ℕ := k₀.1
  have hqk₀_ge (m : ℕ) : δ ≤ q c₀ (z (ψ₁ m)) := by
    have hk_eq : k_of (e₁ m) = c₀ := congrArg Fin.val (e₁ m).2
    simpa [ψ₁, c₀, hk_eq] using hk_ge (e₁ m)
  have hUk₀ : (q c₀).ball (0 : Y) (δ / 4) ∈ 𝓝 (0 : Y) := by
    rw [Seminorm.ball_zero_eq_preimage_ball]
    refine (Metric.isOpen_ball.preimage (hq.continuous_seminorm c₀)).mem_nhds ?_
    change dist (q c₀ 0) 0 < δ / 4
    rw [map_zero, dist_self]
    positivity
  have h_range_tb : TotallyBounded (Set.range (z ∘ ψ₁)) :=
    hz_tb.subset (by rintro y ⟨m, rfl⟩; exact ⟨ψ₁ m, rfl⟩)
  obtain ⟨t₁, ht₁_fin, ht₁_cov⟩ :=
    totallyBounded_iff_subset_finite_iUnion_nhds_zero.mp h_range_tb ((q c₀).ball 0 (δ / 4)) hUk₀
  have hmem_t₁ (m : ℕ) : ∃ v ∈ t₁, q c₀ (z (ψ₁ m) - v) < δ / 4 := by
    have hcov := ht₁_cov ⟨m, rfl⟩
    simp only [Set.mem_iUnion, exists_prop] at hcov
    obtain ⟨v, hvt, w, hw, hvw⟩ := hcov
    refine ⟨v, hvt, ?_⟩
    have hw' : q c₀ w < δ / 4 := by simpa [Seminorm.mem_ball_zero] using hw
    have heq : z (ψ₁ m) - v = w := by
      have : v + w = z (ψ₁ m) := by simpa [vadd_eq_add] using hvw
      rw [← this]; abel
    rwa [heq]
  choose v_t₁ hv₁_mem hv₁_dist using hmem_t₁
  let _ : Finite t₁ := ht₁_fin.to_subtype
  obtain ⟨v₁, hv₁_inf⟩ :=
    Finite.exists_infinite_fiber (fun m : ℕ ↦ (⟨v_t₁ m, hv₁_mem m⟩ : t₁))
  let S₂ : Set ℕ := {m : ℕ | (⟨v_t₁ m, hv₁_mem m⟩ : t₁) = v₁}
  let _ : Infinite S₂ := hv₁_inf
  let e₂ : ℕ ≃o S₂ := Nat.Subtype.orderIsoOfNat S₂
  let ψ : ℕ → ℕ := fun j ↦ ψ₁ (e₂ j)
  have hψ_mono : StrictMono ψ := hψ₁_mono.comp fun _ _ hab ↦ e₂.strictMono hab
  refine ⟨c₀, (v₁ : Y), ψ, hψ_mono, fun j ↦ hqk₀_ge (e₂ j), fun j ↦ ?_⟩
  have hv_j : v_t₁ (e₂ j) = (v₁ : Y) := congrArg Subtype.val (e₂ j).2
  simpa [ψ, hv_j] using hv₁_dist (e₂ j)

/-- If `T : H →ₗ[ℝ] Y` maps every orthonormal basis set of `H` to a totally bounded set in a
countable-seminorm uniform additive group `Y`, then `seminormDist q (T (x n)) 0 → 0` for every
orthonormal sequence `x : ℕ → H`. -/
private lemma tendsto_seminormDist_zero_of_orthonormalBasisSet_totallyBounded {H Y : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hH : ¬ FiniteDimensional ℝ H)
    [AddCommGroup Y] [Module ℝ Y] [UniformSpace Y] [IsUniformAddGroup Y]
    {q : ℕ → Seminorm ℝ Y} (hq : WithSeminorms q)
    {T : H →ₗ[ℝ] Y}
    (h2 : ∀ ℰ : Set H, IsOrthonormalBasisSet ℰ → TotallyBounded (T '' ℰ))
    {x : ℕ → H} (hx : Orthonormal ℝ x) :
    Tendsto (fun n ↦ seminormDist q (T (x n)) 0) atTop (𝓝 0) := by
  have : ContinuousSMul ℝ Y := hq.continuousSMul
  have : LocallyConvexSpace ℝ Y := hq.toLocallyConvexSpace
  have hT_cont : Continuous T := continuous_of_orthonormalBasisSet_totallyBounded hH hq h2
  by_contra hnot
  have hnot_lim : ¬ Tendsto (fun n ↦ seminormDist q (T (x n)) 0) atTop (𝓝 0) := hnot
  rw [Metric.tendsto_atTop] at hnot_lim
  push Not at hnot_lim
  obtain ⟨M, hM_pos, hM_freq⟩ := hnot_lim
  have h_ex (N : ℕ) : ∃ n ≥ N, M ≤ seminormDist q (T (x n)) 0 := by
    obtain ⟨n, hn, hdist⟩ := hM_freq N
    refine ⟨n, hn, ?_⟩
    simpa [Real.dist_eq, abs_of_nonneg (seminormDist_nonneg q _ _)] using hdist
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (h_ex 0))
    (fun _ prev ↦ Classical.choose (h_ex (prev + 1)))
  have hφ_succ (k : ℕ) : φ k < φ (k + 1) := by
    change φ k < Classical.choose (h_ex (φ k + 1))
    exact Nat.lt_of_succ_le (Classical.choose_spec (h_ex (φ k + 1))).1
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ hφ_succ
  have hφ_ge (k : ℕ) : M ≤ seminormDist q (T (x (φ k))) 0 := by
    cases k with
    | zero => exact (Classical.choose_spec (h_ex 0)).2
    | succ k => exact (Classical.choose_spec (h_ex (φ k + 1))).2
  obtain ⟨ℰ, hxℰ, hℰ⟩ := Orthonormal.exists_isOrthonormalBasisSet_extension hx.toSubtypeRange
  have h_tb : TotallyBounded (Set.range (T ∘ x ∘ φ)) :=
    (h2 ℰ hℰ).subset (by rintro y ⟨k, rfl⟩; exact ⟨x (φ k), hxℰ ⟨φ k, rfl⟩, rfl⟩)
  obtain ⟨N₀, hN₀_le⟩ : ∃ N₀ : ℕ, (2⁻¹ : ℝ) ^ N₀ < M / 2 := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1)
    exact (hp.eventually (gt_mem_nhds (half_pos hM_pos))).exists
  let δ : ℝ := M / (2 * (N₀ + 1 : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have h_some_k (j : ℕ) : ∃ k < N₀, δ ≤ q k (T (x (φ j))) :=
    exists_seminorm_ge_of_seminormDist_ge q hM_pos hN₀_le (hφ_ge j)
  obtain ⟨c₀, v₁, ψ, hψ_mono, hqc₀_ge, hqc₀_close⟩ :=
    exists_subseq_seminorm_ge_close_of_totallyBounded hq h_tb hδ_pos h_some_k
  let s_open : Set Y := (q c₀).ball (0 : Y) δ
  have hs₀ : (0 : Y) ∈ s_open := by simp [s_open, hδ_pos]
  have hs_conv : Convex ℝ s_open := (q c₀).convex_ball 0 δ
  have hs_open : IsOpen s_open := by
    dsimp only [s_open]
    rw [Seminorm.ball_zero_eq_preimage_ball]
    exact Metric.isOpen_ball.preimage (hq.continuous_seminorm c₀)
  let z₀ : Y := T (x (φ (ψ 0)))
  have hz₀_not : z₀ ∉ s_open := by
    simp only [s_open, Seminorm.mem_ball_zero, not_lt]
    exact hqc₀_ge 0
  obtain ⟨f, hf_z₀, hf_ball⟩ := separate_convex_open_set hs₀ hs_conv hs_open hz₀_not
  have hf_ge_half (j : ℕ) : (2⁻¹ : ℝ) < f (T (x (φ (ψ j)))) := by
    have dj : q c₀ (T (x (φ (ψ j))) - v₁) < δ / 4 := hqc₀_close j
    have d0 : q c₀ (z₀ - v₁) < δ / 4 := hqc₀_close 0
    have hdiff_lt : q c₀ (z₀ - T (x (φ (ψ j)))) < δ / 2 := by
      calc q c₀ (z₀ - T (x (φ (ψ j))))
          = q c₀ ((z₀ - v₁) - (T (x (φ (ψ j))) - v₁)) := by congr 1; abel
        _ ≤ q c₀ (z₀ - v₁) + q c₀ (T (x (φ (ψ j))) - v₁) := map_sub_le_add _ _ _
        _ < δ / 4 + δ / 4 := add_lt_add d0 dj
        _ = δ / 2 := by ring
    have h2_mem : (2 : ℝ) • (z₀ - T (x (φ (ψ j)))) ∈ s_open := by
      simp only [s_open, Seminorm.mem_ball_zero, map_smul_eq_mul, Real.norm_ofNat]
      linarith
    have hlt1 : f ((2 : ℝ) • (z₀ - T (x (φ (ψ j))))) < 1 := hf_ball _ h2_mem
    rw [map_smul, smul_eq_mul, map_sub, hf_z₀] at hlt1
    linarith
  let T_clm : H →L[ℝ] Y := ⟨T, hT_cont⟩
  let comp_f : StrongDual ℝ H := f.comp T_clm
  have h_weak : Tendsto (fun j ↦ toWeakSpace ℝ H (x (φ (ψ j)))) atTop (𝓝 0) :=
    (tendsto_weak_zero_of_orthonormal hx).comp (hφ_mono.comp hψ_mono).tendsto_atTop
  have h_f_lim : Tendsto (fun j ↦ f (T (x (φ (ψ j))))) atTop (𝓝 0) := by
    have hzero : toWeakSpace ℝ H 0 = (0 : WeakSpace ℝ H) := rfl
    rw [← hzero, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at h_weak
    simpa [comp_f, T_clm, map_zero] using h_weak comp_f
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp h_f_lim (2⁻¹ : ℝ) (by positivity)
  have h1 := hf_ge_half J
  have h2 : |f (T (x (φ (ψ J))))| < 2⁻¹ := by simpa [Real.dist_eq] using hJ J le_rfl
  linarith [(abs_lt.mp h2).2]

/-- If `T : H →ₗ[ℝ] Y` sends every orthonormal sequence to a `seminormDist q`-null sequence,
then `T` sends every bounded orthogonal sequence to a `seminormDist q`-null sequence. -/
private lemma tendsto_seminormDist_zero_of_boundedOrthogonalSeq {H Y : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    {q : ℕ → Seminorm ℝ Y} (hq : WithSeminorms q)
    {T : H →ₗ[ℝ] Y}
    (h3 : ∀ x : ℕ → H, Orthonormal ℝ x →
      Tendsto (fun n ↦ seminormDist q (T (x n)) 0) atTop (𝓝 0))
    {x : ℕ → H} (hx : IsBoundedOrthogonalSeq x) :
    Tendsto (fun n ↦ seminormDist q (T (x n)) 0) atTop (𝓝 0) := by
  classical
  have : ContinuousSMul ℝ Y := hq.continuousSMul
  have : LocallyConvexSpace ℝ Y := hq.toLocallyConvexSpace
  obtain ⟨M, hM_le⟩ := isBounded_iff_forall_norm_le.mp hx.1
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hx_norm (n : ℕ) : ‖x n‖ ≤ M' := (hM_le (x n) ⟨n, rfl⟩).trans (le_max_left M 1)
  let S : Set ℕ := {n : ℕ | x n ≠ 0}
  by_cases hS : S.Infinite
  · let _ : Infinite S := hS.to_subtype
    let e : ℕ ≃o S := Nat.Subtype.orderIsoOfNat S
    let u : ℕ → H := fun k ↦ ‖x (e k)‖⁻¹ • x (e k)
    have hu : Orthonormal ℝ u := by
      rw [orthonormal_iff_ite]
      intro j k
      by_cases hjk : j = k
      · subst hjk
        have hn : ‖u j‖ = 1 := norm_smul_inv_norm (e j).2
        rw [real_inner_self_eq_norm_sq, hn]
        norm_num
      · have hejk : (e j : ℕ) ≠ (e k : ℕ) := fun h ↦ hjk (e.injective (Subtype.ext h))
        simp [u, inner_smul_left, inner_smul_right, hx.2 hejk, hjk]
    have hu_lim : Tendsto (fun k ↦ seminormDist q (T (u k)) 0) atTop (𝓝 0) := h3 u hu
    have hu_tendsto : Tendsto (T ∘ u) atTop (𝓝 0) :=
      (tendsto_seminormDist_zero_iff hq).mp hu_lim
    have h_scale_zero : Tendsto (fun n ↦ T (x n)) atTop (𝓝 0) := by
      rw [Filter.tendsto_iff_forall_eventually_mem]
      intro U hU
      obtain ⟨V, ⟨hV_nhds, hV_bal⟩, hVU⟩ := (nhds_basis_balanced ℝ Y).mem_iff.mp hU
      have hV_scale : ∃ V₁ ∈ 𝓝 (0 : Y), M' • V₁ ⊆ V := by
        have hcont : ContinuousAt (fun y : Y ↦ M' • y) 0 :=
          (continuous_const_smul M').continuousAt
        rw [ContinuousAt, smul_zero] at hcont
        exact ⟨_, hcont hV_nhds, Set.image_subset_iff.mpr fun _ hx ↦ hx⟩
      obtain ⟨V₁, hV₁_nhds, hV₁_sub⟩ := hV_scale
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hu_tendsto.eventually hV₁_nhds)
      refine Filter.eventually_atTop.mpr ⟨e K, fun n hn ↦ ?_⟩
      by_cases hxn : x n = 0
      · rw [hxn, map_zero]; exact mem_of_mem_nhds hU
      · let k : ℕ := e.symm ⟨n, hxn⟩
        have hek : (e k : ℕ) = n := by simp [k]
        have hk_ge : K ≤ k := by
          by_contra hlt
          have hlt' : (e k : ℕ) < (e K : ℕ) := e.strictMono (not_le.mp hlt)
          omega
        have hTuk : T (u k) ∈ V₁ := hK k hk_ge
        have hM_Tuk : M' • T (u k) ∈ V := hV₁_sub (Set.smul_mem_smul_set hTuk)
        have hratio : ‖‖x n‖ / M'‖ ≤ 1 := by
          rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hM'_pos.le), div_le_one hM'_pos]
          exact hx_norm n
        have hTxn_eq : T (x n) = (‖x n‖ / M') • (M' • T (u k)) := by
          have hxu : x n = ‖x n‖ • u k := by
            dsimp only [u]
            rw [hek, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hxn), one_smul]
          conv_lhs => rw [hxu, map_smul]
          rw [smul_smul]; congr 1; field_simp [hM'_pos.ne']
        rw [hTxn_eq]
        exact hVU (hV_bal.smul_mem hratio hM_Tuk)
    exact (tendsto_seminormDist_zero_iff hq).mpr h_scale_zero
  · have hS_fin : S.Finite := Set.not_infinite.mp hS
    obtain ⟨N, hN⟩ := hS_fin.bddAbove
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨N + 1, fun n hn ↦ ?_⟩
    have hxn : x n = 0 := by
      by_contra hne
      have : n ≤ N := hN hne
      omega
    simpa [hxn, map_zero] using hε

/-- Precompactness (`TotallyBounded`) and `seminormDist q`-nullity equivalences for a single
linear operator `T : H →ₗ[ℝ] Y` into a countable-seminorm uniform additive group. -/
private lemma singleton_orthonormal_op_withSeminorms_tfae {H Y : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hH : ¬ FiniteDimensional ℝ H)
    [AddCommGroup Y] [Module ℝ Y] [UniformSpace Y] [IsUniformAddGroup Y]
    {q : ℕ → Seminorm ℝ Y} (hq : WithSeminorms q)
    (T : H →ₗ[ℝ] Y) :
    List.TFAE
      [ TotallyBounded (T '' Metric.closedBall 0 1),
        ∀ ℰ : Set H, IsOrthonormalBasisSet ℰ → TotallyBounded (T '' ℰ),
        ∀ x : ℕ → H, Orthonormal ℝ x →
          Tendsto (fun n ↦ seminormDist q (T (x n)) 0) atTop (𝓝 0),
        ∀ x : ℕ → H, IsBoundedOrthogonalSeq x →
          Tendsto (fun n ↦ seminormDist q (T (x n)) 0) atTop (𝓝 0) ] := by
  have hset :=
    orthonormal_compact_set_totallyBounded_metrizable_tfae hH hq ({T} : Set (H →ₗ[ℝ] Y))
  have h01_set := hset.out 1 2
  have h20_set := hset.out 3 1
  have h01 : TotallyBounded (T '' Metric.closedBall 0 1) ↔
      ∀ ℰ : Set H, IsOrthonormalBasisSet ℰ → TotallyBounded (T '' ℰ) := by
    simpa only [Set.mem_singleton_iff, Set.iUnion_iUnion_eq_left] using h01_set
  have h_tb_of_null :
      (∀ x : ℕ → H, Orthonormal ℝ x →
        Tendsto (fun n ↦ seminormDist q (T (x n)) 0) atTop (𝓝 0)) →
      ∀ x : ℕ → H, Orthonormal ℝ x →
        TotallyBounded {y | ∃ S ∈ ({T} : Set (H →ₗ[ℝ] Y)), ∃ n : ℕ, S (x n) = y} := by
    intro hnull x hx
    have hlim : Tendsto (T ∘ x) atTop (𝓝 0) :=
      (tendsto_seminormDist_zero_iff hq).mp (hnull x hx)
    have hset_eq : {y | ∃ S ∈ ({T} : Set (H →ₗ[ℝ] Y)), ∃ n : ℕ, S (x n) = y} =
        Set.range (T ∘ x) := by
      ext y; simp [Function.comp_apply, eq_comm]
    rw [hset_eq]
    exact hlim.cauchySeq.totallyBounded_range
  tfae_have 1 ↔ 2 := h01
  tfae_have 2 → 3 := fun h2 _ hx ↦
    tendsto_seminormDist_zero_of_orthonormalBasisSet_totallyBounded hH hq h2 hx
  tfae_have 3 → 4 := fun h3 _ hx ↦
    tendsto_seminormDist_zero_of_boundedOrthogonalSeq hq h3 hx
  tfae_have 4 → 3 := fun h x hx ↦ h x (Orthonormal.isBoundedOrthogonalSeq hx)
  tfae_have 3 → 1 := fun h3 ↦ by
    have htb := h20_set.mp (h_tb_of_null h3)
    simpa only [Set.mem_singleton_iff, Set.iUnion_iUnion_eq_left] using htb
  tfae_finish

/-- Precompactness (`TotallyBounded`) and `seminormDist q`-nullity characterization for a linear
operator `T : H →ₗ[ℝ] Y` from an infinite-dimensional real Hilbert space `H`
(`¬ FiniteDimensional ℝ H`) into a real uniform additive group `Y` (`[IsUniformAddGroup Y]`)
whose topology is generated by a countable family of seminorms `q : ℕ → Seminorm ℝ Y` (without
assuming completeness or Hausdorffness of `Y`). The following are equivalent:
1. `T '' Metric.closedBall 0 1` is totally bounded;
2. `T '' ℰ` is totally bounded for every orthonormal basis set `ℰ` of `H`;
3. `seminormDist q (T (x n)) 0 → 0` as `n → ∞` for every orthonormal sequence `x : ℕ → H`;
4. `seminormDist q (T (x n)) 0 → 0` as `n → ∞` for every bounded orthogonal sequence
   `x : ℕ → H`. -/
theorem orthonormal_compact_op_totallyBounded_metrizable_tfae {H Y : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hH : ¬ FiniteDimensional ℝ H)
    [AddCommGroup Y] [Module ℝ Y] [UniformSpace Y] [IsUniformAddGroup Y]
    {q : ℕ → Seminorm ℝ Y} (hq : WithSeminorms q)
    (T : H →ₗ[ℝ] Y) :
    List.TFAE
      [ TotallyBounded (T '' Metric.closedBall 0 1),
        ∀ ℰ : Set H, IsOrthonormalBasisSet ℰ → TotallyBounded (T '' ℰ),
        ∀ x : ℕ → H, Orthonormal ℝ x →
          Tendsto (fun n ↦ seminormDist q (T (x n)) 0) atTop (𝓝 0),
        ∀ x : ℕ → H, IsBoundedOrthogonalSeq x →
          Tendsto (fun n ↦ seminormDist q (T (x n)) 0) atTop (𝓝 0) ] :=
  singleton_orthonormal_op_withSeminorms_tfae hH hq T

/-- Countable-seminorm metrizable orthonormal compactness criterion: for a linear operator
`T : H →ₗ[ℝ] Y` from an infinite-dimensional real Hilbert space `H` into a Hausdorff uniform
additive group `Y` whose topology is generated by `q : ℕ → Seminorm ℝ Y` (without assuming
completeness of `Y`), relative compactness of `T '' Metric.closedBall 0 1`, relative compactness
of `T '' ℰ` on every orthonormal basis set `ℰ`, `seminormDist q`-nullity along every orthonormal
sequence, `seminormDist q`-nullity along every bounded orthogonal sequence, and
`IsCompactOperator T` are all equivalent. -/
theorem orthonormal_compact_op_withSeminorms_metrizable_tfae {H Y : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hH : ¬ FiniteDimensional ℝ H)
    [AddCommGroup Y] [Module ℝ Y] [UniformSpace Y] [IsUniformAddGroup Y]
    [T2Space Y] {q : ℕ → Seminorm ℝ Y} (hq : WithSeminorms q)
    (T : H →ₗ[ℝ] Y) :
    List.TFAE
      [ IsCompact (closure (T '' Metric.closedBall 0 1)),
        ∀ ℰ : Set H, IsOrthonormalBasisSet ℰ → IsCompact (closure (T '' ℰ)),
        ∀ x : ℕ → H, Orthonormal ℝ x →
          Tendsto (fun n ↦ seminormDist q (T (x n)) 0) atTop (𝓝 0),
        ∀ x : ℕ → H, IsBoundedOrthogonalSeq x →
          Tendsto (fun n ↦ seminormDist q (T (x n)) 0) atTop (𝓝 0),
        IsCompactOperator T ] := by
  have : ContinuousSMul ℝ Y := hq.continuousSMul
  have hset :=
    orthonormal_compact_set_withSeminorms_metrizable_tfae hH hq ({T} : Set (H →ₗ[ℝ] Y))
  have htb := singleton_orthonormal_op_withSeminorms_tfae hH hq T
  have hcomp_iff : IsCompactOperator T ↔ IsCompact (closure (T '' Metric.closedBall 0 1)) :=
    isCompactOperator_iff_isCompact_closure_image_closedBall T zero_lt_one
  have h01 := hset.out 1 2
  have h20 := hset.out 3 1
  have h12_tb := htb.out 2 3
  have h23_tb := htb.out 3 4
  have h32_tb := htb.out 4 3
  tfae_have 1 ↔ 2 := by
    simpa only [Set.mem_singleton_iff, Set.iUnion_iUnion_eq_left] using h01
  tfae_have 2 → 3 := fun h2 x hx ↦
    h12_tb.mp (fun ℰ hℰ ↦ (h2 ℰ hℰ).totallyBounded.subset subset_closure) x hx
  tfae_have 3 → 4 := h23_tb.mp
  tfae_have 4 → 3 := h32_tb.mp
  tfae_have 3 → 1 := fun h3 ↦ by
    have hset3 : ∀ x : ℕ → H, Orthonormal ℝ x →
        IsCompact (closure {y | ∃ S ∈ ({T} : Set (H →ₗ[ℝ] Y)), ∃ n : ℕ, S (x n) = y}) := by
      intro x hx
      have hlim : Tendsto (T ∘ x) atTop (𝓝 0) :=
        (tendsto_seminormDist_zero_iff hq).mp (h3 x hx)
      have hset_eq : {y | ∃ S ∈ ({T} : Set (H →ₗ[ℝ] Y)), ∃ n : ℕ, S (x n) = y} =
          Set.range (T ∘ x) := by
        ext y; simp [Function.comp_apply, eq_comm]
      rw [hset_eq]
      exact (hlim.isCompact_insert_range).closure_of_subset (Set.subset_insert 0 _)
    have h1 := h20.mp hset3
    simpa only [Set.mem_singleton_iff, Set.iUnion_iUnion_eq_left] using h1
  tfae_have 1 ↔ 5 := hcomp_iff.symm
  tfae_finish

/-- Topology-intrinsic metrizable locally convex orthonormal compactness criterion: for a linear
operator `T : H →ₗ[ℝ] Y` from an infinite-dimensional real Hilbert space `H` into a Hausdorff
metrizable locally convex topological vector space `Y` (without assuming completeness of `Y` or
fixing a uniformity), relative compactness of `T '' Metric.closedBall 0 1`, relative compactness
of `T '' ℰ` on every orthonormal basis set `ℰ`, topological convergence
`Tendsto (T ∘ x) atTop (𝓝 0)` along every orthonormal sequence and along every bounded
orthogonal sequence, and `IsCompactOperator T` are all equivalent. -/
theorem orthonormal_compact_op_metrizable_tfae {H Y : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hH : ¬ FiniteDimensional ℝ H)
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [T2Space Y] [TopologicalSpace.MetrizableSpace Y] [ContinuousSMul ℝ Y]
    [LocallyConvexSpace ℝ Y] (T : H →ₗ[ℝ] Y) :
    List.TFAE
      [ IsCompact (closure (T '' Metric.closedBall 0 1)),
        ∀ ℰ : Set H, IsOrthonormalBasisSet ℰ → IsCompact (closure (T '' ℰ)),
        ∀ x : ℕ → H, Orthonormal ℝ x → Tendsto (T ∘ x) atTop (𝓝 0),
        ∀ x : ℕ → H, IsBoundedOrthogonalSeq x → Tendsto (T ∘ x) atTop (𝓝 0),
        IsCompactOperator T ] := by
  let _ : UniformSpace Y := IsTopologicalAddGroup.rightUniformSpace Y
  have : IsUniformAddGroup Y := isUniformAddGroup_of_addCommGroup
  obtain ⟨q, hq⟩ := exists_withSeminorms_nat_of_metrizable (Y := Y)
  have htfae := orthonormal_compact_op_withSeminorms_metrizable_tfae hH hq T
  have hlim_iff (x : ℕ → H) :
      Tendsto (fun n ↦ seminormDist q (T (x n)) 0) atTop (𝓝 0) ↔ Tendsto (T ∘ x) atTop (𝓝 0) :=
    tendsto_seminormDist_zero_iff hq
  simp only [hlim_iff] at htfae
  exact htfae

/-- Countable-seminorm Fréchet orthonormal compactness criterion: for a linear operator
`T : H →ₗ[ℝ] F` from an infinite-dimensional real Hilbert space `H` into a complete Hausdorff
uniform additive group `F` whose topology is generated by `q : ℕ → Seminorm ℝ F`, relative
compactness of `T '' Metric.closedBall 0 1`, relative compactness of `T '' ℰ` for every
orthonormal basis set `ℰ`, `seminormDist q`-nullity along every orthonormal sequence,
`seminormDist q`-nullity along every bounded orthogonal sequence, and `IsCompactOperator T` are
all equivalent. -/
theorem orthonormal_compact_op_withSeminorms_tfae {H F : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hH : ¬ FiniteDimensional ℝ H)
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [IsUniformAddGroup F]
    [T2Space F] [CompleteSpace F] {q : ℕ → Seminorm ℝ F} (hq : WithSeminorms q)
    (T : H →ₗ[ℝ] F) :
    List.TFAE
      [ IsCompact (closure (T '' Metric.closedBall 0 1)),
        ∀ ℰ : Set H, IsOrthonormalBasisSet ℰ → IsCompact (closure (T '' ℰ)),
        ∀ x : ℕ → H, Orthonormal ℝ x →
          Tendsto (fun n ↦ seminormDist q (T (x n)) 0) atTop (𝓝 0),
        ∀ x : ℕ → H, IsBoundedOrthogonalSeq x →
          Tendsto (fun n ↦ seminormDist q (T (x n)) 0) atTop (𝓝 0),
        IsCompactOperator T ] := by
  have : ContinuousSMul ℝ F := hq.continuousSMul
  have htfae := singleton_orthonormal_op_withSeminorms_tfae hH hq T
  have hiff (S : Set F) : IsCompact (closure S) ↔ TotallyBounded S :=
    ⟨fun h ↦ h.totallyBounded.subset subset_closure,
      fun h ↦ h.closure.isCompact_of_isComplete isClosed_closure.isComplete⟩
  have hcomp_iff : IsCompactOperator T ↔ IsCompact (closure (T '' Metric.closedBall 0 1)) :=
    isCompactOperator_iff_isCompact_closure_image_closedBall T zero_lt_one
  have h01 := htfae.out 1 2
  have h12 := htfae.out 2 3
  have h23 := htfae.out 3 4
  tfae_have 1 ↔ 2 := by simpa only [hiff] using h01
  tfae_have 2 ↔ 3 := by simpa only [hiff] using h12
  tfae_have 3 ↔ 4 := h23
  tfae_have 1 ↔ 5 := hcomp_iff.symm
  tfae_finish

/-- Orthonormal compactness criterion for a linear operator `T : H →ₗ[ℝ] F` from an
infinite-dimensional real Hilbert space `H` (`¬ FiniteDimensional ℝ H`) into a real Fréchet
space `F` (`[IsFrechetSpace ℝ F]`). The following are equivalent:
1. `closure (T '' Metric.closedBall 0 1)` is compact;
2. `closure (T '' ℰ)` is compact for every orthonormal basis set `ℰ` of `H`;
3. `T (x n) → 0` as `n → ∞` for every orthonormal sequence `x : ℕ → H`;
4. `T (x n) → 0` as `n → ∞` for every bounded orthogonal sequence `x : ℕ → H`;
5. `IsCompactOperator T`. -/
theorem orthonormal_compact_op_frechet_tfae {H F : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hH : ¬ FiniteDimensional ℝ H)
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [IsFrechetSpace ℝ F]
    (T : H →ₗ[ℝ] F) :
    List.TFAE
      [ IsCompact (closure (T '' Metric.closedBall 0 1)),
        ∀ ℰ : Set H, IsOrthonormalBasisSet ℰ → IsCompact (closure (T '' ℰ)),
        ∀ x : ℕ → H, Orthonormal ℝ x → Tendsto (T ∘ x) atTop (𝓝 0),
        ∀ x : ℕ → H, IsBoundedOrthogonalSeq x → Tendsto (T ∘ x) atTop (𝓝 0),
        IsCompactOperator T ] := by
  have := ‹IsFrechetSpace ℝ F›.isUniformAddGroup
  have := ‹IsFrechetSpace ℝ F›.t2Space
  have := ‹IsFrechetSpace ℝ F›.completeSpace
  obtain ⟨q, -, hq⟩ := IsFrechetSpace.exists_monotone_nat (𝕜 := ℝ) (E := F)
  have htfae := orthonormal_compact_op_withSeminorms_tfae hH hq T
  have hlim_iff (x : ℕ → H) :
      Tendsto (fun n ↦ seminormDist q (T (x n)) 0) atTop (𝓝 0) ↔ Tendsto (T ∘ x) atTop (𝓝 0) :=
    tendsto_seminormDist_zero_iff hq
  simp only [hlim_iff] at htfae
  exact htfae

/-- Orthonormal compactness criterion for Banach-valued operators, deduced from the Fréchet-space
characterization `orthonormal_compact_op_frechet_tfae`: for a linear operator `T : H →ₗ[ℝ] X`
from an infinite-dimensional real Hilbert space `H` into a real Banach space `X`, relative
compactness of `T '' Metric.closedBall 0 1`, relative compactness of `T '' ℰ` on every
orthonormal basis set `ℰ`, norm-nullity `‖T (x n)‖ → 0` along every orthonormal sequence, and
`IsCompactOperator T` are all equivalent. -/
theorem isCompactOperator_banach_tfae {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hH : ¬ FiniteDimensional ℝ H)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (T : H →ₗ[ℝ] X) :
    List.TFAE
      [ IsCompact (closure (T '' Metric.closedBall 0 1)),
        ∀ ℰ : Set H, IsOrthonormalBasisSet ℰ → IsCompact (closure (T '' ℰ)),
        ∀ x : ℕ → H, Orthonormal ℝ x → Tendsto (fun n ↦ ‖T (x n)‖) atTop (𝓝 0),
        IsCompactOperator T ] := by
  have : IsFrechetSpace ℝ X := IsFrechetSpace.of_normed
  have htfae := orthonormal_compact_op_frechet_tfae hH T
  have hnorm_iff (x : ℕ → H) :
      Tendsto (T ∘ x) atTop (𝓝 0) ↔ Tendsto (fun n ↦ ‖T (x n)‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero
  have h01 := htfae.out 1 2
  have h12 := htfae.out 2 3
  have h04 := htfae.out 1 5
  tfae_have 1 ↔ 2 := h01
  tfae_have 2 ↔ 3 := by simpa only [hnorm_iff] using h12
  tfae_have 1 ↔ 4 := h04
  tfae_finish

end OperatorCriteria

section CounterexamplesAndBenchmarks

/-- Standard orthonormal basis sequence `(e_n)` in `ℓ²(ℕ, ℝ)`. -/
private noncomputable def l2StdBasis (n : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)

/-- The standard basis sequence `(e_n)` in `ℓ²(ℕ, ℝ)` is orthonormal. -/
private lemma l2StdBasis_orthonormal : Orthonormal ℝ l2StdBasis := by
  rw [orthonormal_iff_ite]
  intro m n
  dsimp only [l2StdBasis]
  rw [lp.inner_single_left, lp.single_apply]
  by_cases hmn : m = n
  · subst hmn; simp
  · simp [hmn]

/-- The range of the standard basis `(e_n)` is an orthonormal basis set of `ℓ²(ℕ, ℝ)`. -/
private lemma l2StdBasis_isOrthonormalBasisSet :
    IsOrthonormalBasisSet (Set.range l2StdBasis) := by
  refine ⟨l2StdBasis_orthonormal.toSubtypeRange, ?_⟩
  rw [Submodule.eq_bot_iff]
  intro v hv
  ext i
  rw [Submodule.mem_orthogonal] at hv
  have hi_mem : l2StdBasis i ∈ Submodule.span ℝ (Set.range l2StdBasis) :=
    Submodule.subset_span ⟨i, rfl⟩
  have hinner : ⟪l2StdBasis i, v⟫_ℝ = 0 := hv (l2StdBasis i) hi_mem
  dsimp only [l2StdBasis] at hinner
  rw [lp.inner_single_left] at hinner
  simpa using hinner

/-- `ℓ²(ℕ, ℝ)` is not finite-dimensional over `ℝ`. -/
private lemma not_finiteDimensional_l2Nat : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfd
  have hli : LinearIndependent ℝ l2StdBasis := l2StdBasis_orthonormal.linearIndependent
  have hdim := hli.cardinal_le_rank
  have hfin_rank : Module.rank ℝ (lp (fun _ : ℕ ↦ ℝ) 2) < Cardinal.aleph0 :=
    Module.rank_lt_aleph0 ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
  exact not_le_of_gt hfin_rank (by simpa using hdim)

/-- Halmos's diagonal counterexample: on the separable infinite-dimensional real Hilbert space
`ℓ²(ℕ, ℝ)`, the identity operator maps every orthonormal sequence to a bounded set (in fact
bounded in norm by `1`), yet is not compact because the image of the standard orthonormal basis
`(e_n)` is not null (`‖e_n‖ = 1`). -/
theorem halmos_not_compact_of_orthonormal_seq_bounded :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    ¬ FiniteDimensional ℝ H ∧
      (∀ x : ℕ → H, Orthonormal ℝ x →
        Bornology.IsBounded (Set.range fun n ↦ (LinearMap.id : H →ₗ[ℝ] H) (x n))) ∧
      ¬ IsCompactOperator (LinearMap.id : H →ₗ[ℝ] H) := by
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  refine ⟨not_finiteDimensional_l2Nat, fun x hx ↦ ?_, fun hcomp ↦ ?_⟩
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    simp [hx.norm_eq_one n]
  · have htfae :=
      isCompactOperator_banach_tfae not_finiteDimensional_l2Nat (LinearMap.id : H →ₗ[ℝ] H)
    have h43 : IsCompactOperator (LinearMap.id : H →ₗ[ℝ] H) ↔
        ∀ x : ℕ → H, Orthonormal ℝ x →
          Tendsto (fun n ↦ ‖(LinearMap.id : H →ₗ[ℝ] H) (x n)‖) atTop (𝓝 0) :=
      htfae.out 4 3
    have hnull := (h43.mp hcomp) _ l2StdBasis_orthonormal
    have hlim1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := by
      refine hnull.congr fun n ↦ ?_
      simp [l2StdBasis_orthonormal.norm_eq_one n]
    have hzero : (1 : ℝ) = 0 := tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) hlim1
    exact one_ne_zero hzero

/-- Witness illustrating the gap between `TotallyBounded` and `IsCompact (closure ...)` in an
incomplete normed (hence metrizable locally convex) space `Y`: taking `H = ℓ²(ℕ, ℝ)` and
`Y = span(e_n)` (the incomplete normed space of finitely supported sequences), the family
`𝒯 = {S_k | k : ℕ}` with `S_k(x) = ⟪e₀, x⟫ • ∑_{j < k} 2⁻¹^(j + 1) • e_j` satisfies the
precompactness (`TotallyBounded`) conditions of
`orthonormal_compact_set_totallyBounded_metrizable_tfae`, yet
`closure (⋃ T ∈ 𝒯, T '' closedBall 0 1)` is not compact in `Y` because `(S_k(e₀))` converges in
`ℓ²(ℕ, ℝ)` to `∑_{j ≥ 0} 2⁻¹^(j + 1) • e_j ∉ Y`. (In contrast, the `IsCompact (closure ...)`
equivalences in `orthonormal_compact_set_metrizable_tfae` and
`orthonormal_compact_op_metrizable_tfae` hold verbatim without completeness of `Y`.) -/
theorem not_isCompact_closure_of_totallyBounded_incomplete_metrizable :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let Y := Submodule.span ℝ (Set.range fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ))
    ∃ 𝒯 : Set (H →ₗ[ℝ] Y),
      TotallyBounded (⋃ T ∈ 𝒯, T '' Metric.closedBall 0 1) ∧
      (∀ x : ℕ → H, Orthonormal ℝ x →
        TotallyBounded {y | ∃ T ∈ 𝒯, ∃ n : ℕ, T (x n) = y}) ∧
      ¬ IsCompact (closure (⋃ T ∈ 𝒯, T '' Metric.closedBall 0 1)) := by
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  let e : ℕ → H := l2StdBasis
  let Y := Submodule.span ℝ (Set.range e)
  let eY (n : ℕ) : Y := ⟨e n, Submodule.subset_span ⟨n, rfl⟩⟩
  let sY (k : ℕ) : Y := ∑ j ∈ Finset.range k, (2⁻¹ : ℝ) ^ (j + 1) • eY j
  let S (k : ℕ) : H →ₗ[ℝ] Y :=
    { toFun := fun x ↦ ⟪e 0, x⟫_ℝ • sY k
      map_add' := fun x y ↦ by rw [inner_add_right, add_smul]
      map_smul' := fun c x ↦ by rw [inner_smul_right, smul_smul]; rfl }
  have he_ortho : Orthonormal ℝ e := l2StdBasis_orthonormal
  have hs_cauchy : CauchySeq (fun k ↦ (sY k : H)) := by
    have hnorm : ∀ j : ℕ, ‖(2⁻¹ : ℝ) ^ (j + 1) • e j‖ ≤ (2⁻¹ : ℝ) ^ (j + 1) := fun j ↦ by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), he_ortho.norm_eq_one j, mul_one]
    have hdiff : ∀ k : ℕ, dist ((sY k : H)) ((sY (k + 1) : H)) ≤ (1 / 2) * (1 / 2) ^ k := fun k ↦ by
      have hs_eq : (sY (k + 1) : H) - (sY k : H) = (2⁻¹ : ℝ) ^ (k + 1) • e k := by
        simp [sY, eY, Finset.sum_range_succ]
      rw [dist_comm, dist_eq_norm, hs_eq]
      refine (hnorm k).trans_eq ?_
      rw [pow_succ']; ring
    exact cauchySeq_of_le_geometric (1 / 2) (1 / 2) (by norm_num) hdiff
  obtain ⟨y₀, hy₀⟩ := cauchySeq_tendsto_of_complete hs_cauchy
  have eval_single (j m : ℕ) :
      (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 m) (e j) = if j = m then 1 else 0 := by
    change lp.single (E := fun _ : ℕ ↦ ℝ) 2 j (1 : ℝ) m = if j = m then 1 else 0
    rw [lp.single_apply]
    split_ifs with h1 <;> simp_all [eq_comm]
  have hy₀_coord (m : ℕ) : y₀ m = (2⁻¹ : ℝ) ^ (m + 1) := by
    let ev := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 m
    have hlim_m : Tendsto (fun k ↦ ev (sY k : H)) atTop (𝓝 (ev y₀)) :=
      ev.continuous.continuousAt.tendsto.comp hy₀
    have hevent : ∀ᶠ k in atTop, ev (sY k : H) = (2⁻¹ : ℝ) ^ (m + 1) := by
      refine eventually_atTop.mpr ⟨m + 1, fun k hk ↦ ?_⟩
      have hval : (sY k : H) = ∑ j ∈ Finset.range k, (2⁻¹ : ℝ) ^ (j + 1) • e j := by
        simp [sY, eY]
      rw [hval, map_sum]
      simp_rw [map_smul]
      dsimp only [ev]
      simp_rw [eval_single]
      rw [Finset.sum_eq_single m]
      · simp
      · intro j _ hjm; simp [hjm]
      · intro hm; exact False.elim (hm (Finset.mem_range.mpr (by omega)))
    exact tendsto_nhds_unique hlim_m (tendsto_const_nhds.congr' (hevent.mono fun _ h ↦ h.symm))
  have hy₀_notMem : y₀ ∉ Y := by
    intro hy₀_mem
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hy₀_mem
    obtain ⟨c, hc_sum⟩ := hy₀_mem
    let N : ℕ := c.support.sup id
    let ev := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 (N + 1)
    have hcoord : ev (c.sum fun j a ↦ a • e j) = 0 := by
      rw [Finsupp.sum, map_sum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_le : j ≤ N := Finset.le_sup (f := id) hj
      have hne : j ≠ N + 1 := by omega
      rw [map_smul]
      dsimp only [ev]
      rw [eval_single]
      simp [hne]
    rw [hc_sum] at hcoord
    change y₀ (N + 1) = 0 at hcoord
    rw [hy₀_coord (N + 1)] at hcoord
    exact (by positivity : (0 : ℝ) < (2⁻¹ : ℝ) ^ (N + 1 + 1)) |>.ne' hcoord
  let 𝒯 : Set (H →ₗ[ℝ] Y) := Set.range S
  have hS_tb_H :
      TotallyBounded ((Subtype.val : Y → H) '' (⋃ T ∈ 𝒯, T '' Metric.closedBall 0 1)) := by
    have hK_cpt : IsCompact (closure (Set.range fun k : ℕ ↦ (sY k : H))) :=
      hy₀.cauchySeq.totallyBounded_range.closure.isCompact_of_isComplete
        isClosed_closure.isComplete
    have hprod_cpt : IsCompact
        ((fun p : ℝ × H ↦ p.1 • p.2) ''
          (Set.Icc (-1 : ℝ) 1 ×ˢ closure (Set.range fun k ↦ (sY k : H)))) :=
      (isCompact_Icc.prod hK_cpt).image continuous_smul
    refine hprod_cpt.totallyBounded.subset ?_
    rintro _ ⟨w, hw, rfl⟩
    simp only [Set.mem_iUnion, Set.mem_image, exists_prop] at hw
    obtain ⟨T, ⟨k, rfl⟩, x, hx, rfl⟩ := hw
    refine ⟨(⟪e 0, x⟫_ℝ, (sY k : H)), ⟨?_, subset_closure ⟨k, rfl⟩⟩, rfl⟩
    have hle : |⟪e 0, x⟫_ℝ| ≤ 1 := by
      calc |⟪e 0, x⟫_ℝ| ≤ ‖e 0‖ * ‖x‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * 1 := mul_le_mul (he_ortho.norm_eq_one 0).le
            (by simpa [Metric.mem_closedBall, dist_zero_right] using hx) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    exact abs_le.mp hle
  have hS_tb_Y : TotallyBounded (⋃ T ∈ 𝒯, T '' Metric.closedBall 0 1) := by
    have hi : IsUniformInducing (Subtype.val : Y → H) :=
      isUniformEmbedding_subtype_val.isUniformInducing
    exact (totallyBounded_preimage hi hS_tb_H).subset (Set.subset_preimage_image _ _)
  refine ⟨𝒯, hS_tb_Y, fun x hx ↦ hS_tb_Y.subset ?_, fun hcpt ↦ ?_⟩
  · rintro y ⟨T, hT, n, rfl⟩
    exact Set.mem_biUnion hT ⟨x n, by simp [Metric.mem_closedBall, dist_zero_right,
      hx.norm_eq_one n], rfl⟩
  · have hs_mem (k : ℕ) : sY k ∈ closure (⋃ T ∈ 𝒯, T '' Metric.closedBall (0 : H) 1) := by
      refine subset_closure (Set.mem_biUnion ⟨k, rfl⟩ ?_)
      refine ⟨e 0, by simp [Metric.mem_closedBall, dist_zero_right, he_ortho.norm_eq_one 0], ?_⟩
      simp [S, he_ortho.norm_eq_one 0]
    obtain ⟨y_lim, _, φ, hφ_mono, hφ_lim⟩ := hcpt.isSeqCompact hs_mem
    have hφ_lim_H : Tendsto (fun k ↦ (sY (φ k) : H)) atTop (𝓝 (y_lim : H)) :=
      continuous_subtype_val.continuousAt.tendsto.comp hφ_lim
    have h_eq : (y_lim : H) = y₀ :=
      tendsto_nhds_unique hφ_lim_H (hy₀.comp hφ_mono.tendsto_atTop)
    exact hy₀_notMem (h_eq ▸ y_lim.2)

/-- Starting index `k(k + 1) / 2` of the `k`-th triangular block. -/
private def halmosBlockStart (k : ℕ) : ℕ := k * (k + 1) / 2

private lemma halmosBlockStart_succ (k : ℕ) :
    halmosBlockStart (k + 1) = halmosBlockStart k + (k + 1) := by
  dsimp only [halmosBlockStart]
  have h2 : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
  obtain ⟨m, hm⟩ := h2
  have h1 : (k + 1) * (k + 2) = 2 * (m + (k + 1)) := by
    calc (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
      _ = 2 * m + 2 * (k + 1) := by rw [hm]
      _ = 2 * (m + (k + 1)) := by ring
  rw [hm, h1]
  omega

private lemma halmosBlockStart_mono : Monotone halmosBlockStart :=
  monotone_nat_of_le_succ fun k ↦ by rw [halmosBlockStart_succ]; omega

/-- The `k`-th disjoint block `[k(k + 1) / 2, (k + 1)(k + 2) / 2)` of size `k + 1`. -/
private def halmosBlock (k : ℕ) : Finset ℕ :=
  Finset.Ico (halmosBlockStart k) (halmosBlockStart (k + 1))

private lemma halmosBlock_card (k : ℕ) : (halmosBlock k).card = k + 1 := by
  dsimp only [halmosBlock]
  rw [Nat.card_Ico, halmosBlockStart_succ]
  omega

private lemma halmosBlock_disjoint {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (halmosBlock j) (halmosBlock k) := by
  rw [Finset.disjoint_left]
  intro n hnj hnk
  simp only [halmosBlock, Finset.mem_Ico] at hnj hnk
  rcases lt_or_gt_of_ne hjk with h | h
  · have : halmosBlockStart (j + 1) ≤ halmosBlockStart k := halmosBlockStart_mono h
    omega
  · have : halmosBlockStart (k + 1) ≤ halmosBlockStart j := halmosBlockStart_mono h
    omega

private lemma exists_mem_halmosBlock (n : ℕ) : ∃ k : ℕ, n ∈ halmosBlock k := by
  have hlt : n < halmosBlockStart (n + 1) := by
    dsimp only [halmosBlockStart]
    have h2 : 2 ∣ (n + 1) * (n + 2) := Nat.even_mul_succ_self (n + 1) |>.two_dvd
    obtain ⟨m, hm⟩ := h2
    have h2n : 2 * n < 2 * m := by nlinarith
    rw [hm]
    omega
  let k := Nat.find (⟨n + 1, hlt⟩ : ∃ m, n < halmosBlockStart m)
  have hk_lt : n < halmosBlockStart k := Nat.find_spec (⟨n + 1, hlt⟩ : ∃ m, n < halmosBlockStart m)
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0] at hk_lt
    simp [halmosBlockStart] at hk_lt
  refine ⟨k - 1, Finset.mem_Ico.mpr ⟨?_, ?_⟩⟩
  · by_contra hlt'
    have h1 : n < halmosBlockStart (k - 1) := not_le.mp hlt'
    have := Nat.find_min (⟨n + 1, hlt⟩ : ∃ m, n < halmosBlockStart m) (by omega : k - 1 < k)
    exact this h1
  · rwa [show k - 1 + 1 = k by omega]

/-- Normalized block-average vector `(k + 1)^(-1/2) ∑_{i ∈ halmosBlock k} e_i` in `ℓ²(ℕ, ℝ)`. -/
private noncomputable def halmosBlockVec (k : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  (Real.sqrt (k + 1 : ℝ))⁻¹ • ∑ i ∈ halmosBlock k, l2StdBasis i

/-- The block-average vectors `(halmosBlockVec k)` form an orthonormal sequence in `ℓ²(ℕ, ℝ)`. -/
private lemma halmosBlockVec_orthonormal : Orthonormal ℝ halmosBlockVec := by
  rw [orthonormal_iff_ite]
  intro j k
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, halmosBlockVec, inner_smul_left, inner_smul_right, map_inv₀,
      conj_trivial, inner_sum, sum_inner]
    have hsum : ∑ i ∈ halmosBlock j, ∑ m ∈ halmosBlock j, ⟪l2StdBasis i, l2StdBasis m⟫_ℝ =
        (j + 1 : ℝ) := by
      have h1 : ∀ i ∈ halmosBlock j,
          ∑ m ∈ halmosBlock j, ⟪l2StdBasis i, l2StdBasis m⟫_ℝ = 1 := fun i hi ↦ by
        rw [Finset.sum_eq_single i]
        · simp [l2StdBasis_orthonormal.norm_eq_one i]
        · intro m _ hmi; exact l2StdBasis_orthonormal.inner_eq_zero hmi.symm
        · intro hi'; exact False.elim (hi' hi)
      rw [Finset.sum_congr rfl h1, Finset.sum_const, halmosBlock_card, nsmul_eq_mul, mul_one]
      push_cast; rfl
    have hsum' :
        (∑ i ∈ halmosBlock j, (Real.sqrt (j + 1 : ℝ))⁻¹ *
          ∑ m ∈ halmosBlock j, ⟪l2StdBasis m, l2StdBasis i⟫_ℝ) =
          (Real.sqrt (j + 1 : ℝ))⁻¹ * (j + 1 : ℝ) := by
      rw [← Finset.mul_sum]
      congr 1
      calc ∑ i ∈ halmosBlock j, ∑ m ∈ halmosBlock j, ⟪l2StdBasis m, l2StdBasis i⟫_ℝ
          = ∑ i ∈ halmosBlock j, ∑ m ∈ halmosBlock j, ⟪l2StdBasis i, l2StdBasis m⟫_ℝ :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦
                real_inner_comm (l2StdBasis i) (l2StdBasis m)
        _ = (j + 1 : ℝ) := hsum
    rw [hsum']
    have hpos : (0 : ℝ) < j + 1 := by positivity
    have hsq : Real.sqrt (j + 1 : ℝ) ^ 2 = j + 1 := Real.sq_sqrt hpos.le
    field_simp [hpos.ne']
    exact hsq.symm
  · simp only [hjk, ↓reduceIte, halmosBlockVec, inner_smul_left, inner_smul_right, map_inv₀,
      conj_trivial, inner_sum, sum_inner]
    have hsum : ∑ i ∈ halmosBlock k, (Real.sqrt (j + 1 : ℝ))⁻¹ *
        ∑ m ∈ halmosBlock j, ⟪l2StdBasis m, l2StdBasis i⟫_ℝ = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hinner0 : ∑ m ∈ halmosBlock j, ⟪l2StdBasis m, l2StdBasis i⟫_ℝ = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hmi : m ≠ i := fun h ↦
          (Finset.disjoint_left.mp (halmosBlock_disjoint hjk) hm) (h ▸ hi)
        exact l2StdBasis_orthonormal.inner_eq_zero hmi
      rw [hinner0, mul_zero]
    rw [hsum, mul_zero]

/-- Closed span of `{halmosBlockVec k | k : ℕ}` in `ℓ²(ℕ, ℝ)`. -/
private noncomputable def halmosBlockSubmodule : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  (Submodule.span ℝ (Set.range halmosBlockVec)).topologicalClosure

private lemma halmosBlockSubmodule_completeSpace : CompleteSpace ↥halmosBlockSubmodule :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- Orthogonal projection onto `halmosBlockSubmodule`. -/
private noncomputable def halmosBlockProj : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  let _ : CompleteSpace ↥halmosBlockSubmodule := halmosBlockSubmodule_completeSpace
  let _ : halmosBlockSubmodule.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace halmosBlockSubmodule
  halmosBlockSubmodule.subtypeL.comp halmosBlockSubmodule.orthogonalProjectionOnto

/-- `halmosBlockProj` fixes every block-average vector `halmosBlockVec k`. -/
private lemma halmosBlockProj_apply_blockVec (k : ℕ) :
    halmosBlockProj (halmosBlockVec k) = halmosBlockVec k := by
  have huk : halmosBlockVec k ∈ halmosBlockSubmodule :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)
  let _ : CompleteSpace ↥halmosBlockSubmodule := halmosBlockSubmodule_completeSpace
  have : halmosBlockSubmodule.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace halmosBlockSubmodule
  dsimp only [halmosBlockProj]
  rw [ContinuousLinearMap.comp_apply,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨halmosBlockVec k, huk⟩]
  rfl

/-- `halmosBlockProj` is not a compact operator because it fixes the orthonormal sequence
`(halmosBlockVec k)`. -/
private lemma halmosBlockProj_not_compact : ¬ IsCompactOperator halmosBlockProj := by
  intro hcomp
  have htfae :=
    isCompactOperator_banach_tfae not_finiteDimensional_l2Nat halmosBlockProj.toLinearMap
  have h43 : IsCompactOperator halmosBlockProj.toLinearMap ↔
      ∀ x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2, Orthonormal ℝ x →
        Tendsto (fun n ↦ ‖halmosBlockProj (x n)‖) atTop (𝓝 0) :=
    htfae.out 4 3
  have hnull := (h43.mp hcomp) halmosBlockVec halmosBlockVec_orthonormal
  have hlim1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := by
    refine hnull.congr fun k ↦ ?_
    rw [halmosBlockProj_apply_blockVec k, halmosBlockVec_orthonormal.norm_eq_one k]
  have hzero : (1 : ℝ) = 0 := tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) hlim1
  exact one_ne_zero hzero

/-- Action of `halmosBlockProj` on the standard basis vector `e_n` belonging to `halmosBlock k`. -/
private lemma halmosBlockProj_apply_stdBasis {n k : ℕ} (hnk : n ∈ halmosBlock k) :
    halmosBlockProj (l2StdBasis n) =
      ⟪halmosBlockVec k, l2StdBasis n⟫_ℝ • halmosBlockVec k := by
  have h_orth :
      l2StdBasis n - ⟪halmosBlockVec k, l2StdBasis n⟫_ℝ • halmosBlockVec k ∈
        halmosBlockSubmoduleᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    have h_dense_orth : ∀ w ∈ Submodule.span ℝ (Set.range halmosBlockVec),
        ⟪w, l2StdBasis n - ⟪halmosBlockVec k, l2StdBasis n⟫_ℝ • halmosBlockVec k⟫_ℝ = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem _ hmem =>
        rcases hmem with ⟨j, rfl⟩
        rw [inner_sub_right, inner_smul_right]
        by_cases hjk : j = k
        · subst hjk
          have hn1 : ⟪halmosBlockVec j, halmosBlockVec j⟫_ℝ = 1 := by
            rw [real_inner_self_eq_norm_sq, halmosBlockVec_orthonormal.norm_eq_one j, one_pow]
          rw [hn1, mul_one, sub_self]
        · have h_uj_en : ⟪halmosBlockVec j, l2StdBasis n⟫_ℝ = 0 := by
            simp only [halmosBlockVec, inner_smul_left, conj_trivial, sum_inner]
            have hsum : ∑ i ∈ halmosBlock j, ⟪l2StdBasis i, l2StdBasis n⟫_ℝ = 0 := by
              refine Finset.sum_eq_zero fun i hi ↦ ?_
              have hin : i ≠ n := fun h ↦
                (Finset.disjoint_left.mp (halmosBlock_disjoint hjk) hi) (h ▸ hnk)
              exact l2StdBasis_orthonormal.inner_eq_zero hin
            rw [hsum, mul_zero]
          rw [h_uj_en, halmosBlockVec_orthonormal.inner_eq_zero hjk, mul_zero, sub_self]
      | zero => simp
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
    let f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
      InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
        (l2StdBasis n - ⟪halmosBlockVec k, l2StdBasis n⟫_ℝ • halmosBlockVec k)
    have hf_zero : halmosBlockSubmodule ≤ LinearMap.ker f.toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_singleton.preimage f.continuous)
      intro w hw
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, f,
        InnerProductSpace.toDual_apply_apply]
      rw [real_inner_comm]
      exact h_dense_orth w hw
    have hfv := hf_zero hv
    rw [LinearMap.mem_ker] at hfv
    simp only [ContinuousLinearMap.coe_coe, f, InnerProductSpace.toDual_apply_apply] at hfv
    rw [real_inner_comm]
    exact hfv
  have huk : ⟪halmosBlockVec k, l2StdBasis n⟫_ℝ • halmosBlockVec k ∈ halmosBlockSubmodule :=
    halmosBlockSubmodule.smul_mem _
      (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩))
  have he_split : l2StdBasis n =
      ⟪halmosBlockVec k, l2StdBasis n⟫_ℝ • halmosBlockVec k +
        (l2StdBasis n - ⟪halmosBlockVec k, l2StdBasis n⟫_ℝ • halmosBlockVec k) := by
    abel
  let _ : CompleteSpace ↥halmosBlockSubmodule := halmosBlockSubmodule_completeSpace
  have : halmosBlockSubmodule.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace halmosBlockSubmodule
  have hproj : halmosBlockSubmodule.orthogonalProjectionOnto (l2StdBasis n) =
      ⟨⟪halmosBlockVec k, l2StdBasis n⟫_ℝ • halmosBlockVec k, huk⟩ := by
    conv_lhs => rw [he_split]
    rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, huk⟩,
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal h_orth, add_zero]
  dsimp only [halmosBlockProj]
  rw [ContinuousLinearMap.comp_apply, hproj]
  rfl

/-- Norm of `halmosBlockProj (e_n)` when `n ∈ halmosBlock k`. -/
private lemma halmosBlockProj_norm_stdBasis {n k : ℕ} (hnk : n ∈ halmosBlock k) :
    ‖halmosBlockProj (l2StdBasis n)‖ = (Real.sqrt (k + 1 : ℝ))⁻¹ := by
  rw [halmosBlockProj_apply_stdBasis hnk, norm_smul, halmosBlockVec_orthonormal.norm_eq_one k,
    mul_one, Real.norm_eq_abs]
  have hinner : ⟪halmosBlockVec k, l2StdBasis n⟫_ℝ = (Real.sqrt (k + 1 : ℝ))⁻¹ := by
    simp only [halmosBlockVec, inner_smul_left, conj_trivial, sum_inner]
    rw [Finset.sum_eq_single n]
    · simp [l2StdBasis_orthonormal.norm_eq_one n]
    · intro i _ hin; exact l2StdBasis_orthonormal.inner_eq_zero hin
    · intro hn'; exact False.elim (hn' hnk)
  rw [hinner, abs_of_nonneg (by positivity)]

/-- `halmosBlockProj` maps the standard basis `(e_n)` onto a sequence converging to `0`, hence
with compact closure. -/
private lemma halmosBlockProj_image_stdBasis_isCompact :
    IsCompact (closure (halmosBlockProj '' Set.range l2StdBasis)) := by
  have hPe_tendsto : Tendsto (fun n ↦ halmosBlockProj (l2StdBasis n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (ε⁻¹ ^ 2)
    refine ⟨halmosBlockStart K₀, fun n hn ↦ ?_⟩
    obtain ⟨k, hnk⟩ := exists_mem_halmosBlock n
    have hk_ge : K₀ ≤ k := by
      by_contra hlt
      have hk_lt : k + 1 ≤ K₀ := by omega
      have h1 : n < halmosBlockStart K₀ :=
        (Finset.mem_Ico.mp hnk).2.trans_le (halmosBlockStart_mono hk_lt)
      omega
    rw [halmosBlockProj_norm_stdBasis hnk, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have hk_gt : ε⁻¹ ^ 2 < (k + 1 : ℝ) :=
      lt_of_lt_of_le hK₀ (by exact_mod_cast (by omega : K₀ ≤ k + 1))
    have hsqrt_gt : ε⁻¹ < Real.sqrt (k + 1 : ℝ) := by
      rw [← Real.sqrt_sq (inv_pos.mpr hε).le]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hk_gt
    exact inv_lt_of_inv_lt₀ hε hsqrt_gt
  have h_eq : halmosBlockProj '' Set.range l2StdBasis =
      Set.range (fun n ↦ halmosBlockProj (l2StdBasis n)) := by
    ext y
    simp only [Set.mem_image, Set.mem_range]
    exact ⟨by rintro ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨n, rfl⟩,
      by rintro ⟨n, rfl⟩; exact ⟨l2StdBasis n, ⟨n, rfl⟩, rfl⟩⟩
  rw [h_eq]
  exact hPe_tendsto.cauchySeq.totallyBounded_range.closure.isCompact_of_isComplete
    isClosed_closure.isComplete

/-- Halmos's single-orthonormal-basis counterexample: there exists an infinite-dimensional real
Hilbert space `H` (namely `ℓ²(ℕ, ℝ)`), a bounded linear operator `P : H →L[ℝ] H`, and an
orthonormal basis set `ℰ` of `H` such that `closure (P '' ℰ)` is compact, yet `P` is not
compact (`¬ IsCompactOperator P`). Specifically, `P` is the orthogonal projection onto the closed
span of unit averages over disjoint blocks `B_k = [k(k+1)/2, (k+1)(k+2)/2)` of size `k + 1`. -/
theorem exists_bounded_basis_compact_not_isCompactOperator :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H),
      ¬ FiniteDimensional ℝ H ∧
      ∃ (P : H →L[ℝ] H) (ℰ : Set H),
        IsOrthonormalBasisSet ℰ ∧
        IsCompact (closure (P '' ℰ)) ∧
        ¬ IsCompactOperator P :=
  ⟨lp (fun _ : ℕ ↦ ℝ) 2, inferInstance, inferInstance, inferInstance,
    not_finiteDimensional_l2Nat, halmosBlockProj, Set.range l2StdBasis,
    l2StdBasis_isOrthonormalBasisSet, halmosBlockProj_image_stdBasis_isCompact,
    halmosBlockProj_not_compact⟩

/-- Benchmark instantiation of `orthonormal_compact_op_frechet_tfae` on an infinite-dimensional
Fréchet space `F = ℕ → ℝ` (real sequence space `ℝ^ℕ`) with the standard Hilbert space
`H = ℓ²(ℕ, ℝ)`: the coordinate inclusion `T(x)(n) = x n` into `ℕ → ℝ` satisfies the orthonormal
nullity criterion (coordinate functionals evaluate to `0` weakly), hence maps the unit ball of `ℓ²`
onto a relatively compact subset of `ℕ → ℝ`. -/
theorem frechet_seq_space_inclusion_compact :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let T : H →ₗ[ℝ] (ℕ → ℝ) :=
      { toFun := fun x n ↦ x n
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    IsCompact (closure (T '' Metric.closedBall 0 1)) := by
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  let T : H →ₗ[ℝ] (ℕ → ℝ) :=
    { toFun := fun x n ↦ x n
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hpi := withSeminorms_pi (𝕜 := ℝ) (E := fun _ : ℕ ↦ ℝ) fun _ ↦ norm_withSeminorms ℝ ℝ
  let _ : IsFrechetSpace ℝ (ℕ → ℝ) := IsFrechetSpace.of_withSeminorms hpi
  have htfae := orthonormal_compact_op_frechet_tfae not_finiteDimensional_l2Nat T
  refine (htfae.out 3 1).mp fun x hx ↦ ?_
  rw [tendsto_pi_nhds]
  intro m
  have hcoord_eq (n : ℕ) : (T (x n)) m = ⟪lp.single (E := fun _ : ℕ ↦ ℝ) 2 m (1 : ℝ), x n⟫_ℝ := by
    rw [lp.inner_single_left, real_inner_comm]
    dsimp [T]
    change (x n) m = 1 * (x n) m
    rw [one_mul]
  simp_rw [Function.comp_apply, hcoord_eq]
  exact orthonormal_tendsto_inner_zero hx _

end CounterexamplesAndBenchmarks

end Papers.arxiv_2512_09857
