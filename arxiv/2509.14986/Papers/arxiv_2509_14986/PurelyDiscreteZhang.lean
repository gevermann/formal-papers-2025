module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Alonso-Gutiérrez, Eduardo Lucas,
   Javier Martín Goñi, "A discrete approach to Zhang's projection inequality",
   arXiv:2509.14986 (v1), https://arxiv.org/abs/2509.14986v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14986.PurelyDiscreteBerwald

import PaperLib.Geometry.Convex.LatticeBrunnMinkowski.DiscreteBerwald
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Purely Discrete Berwald and Zhang Inequalities and Their Continuous Limit

Second half of Section 5 (`sec:AnotherDiscreteApproach`) of Alonso-Gutiérrez, Lucas, and
Martín Goñi (`arXiv:2509.14986`, v1), proved under standard Lean axioms.

## Main declarations

- `discreteAffineModel`, `tsum_rpow_mul_discreteAffineModel`: the `(n - 1)⁻¹`-affine comparison
  function `g_p` (`eq:Definitiong_p`) and its moment identity (`eq:Sumg_p`).
- `steinerCubeSliceCount_locallyConst_right`, `exists_crossing_discrete_berwald`: right local
  constancy of `\tilde{f}` and the crossing-point lemma (`lem:existenceDiscreter0`), proved via the
  strictly positive infimum `sInf {r > 0 | \tilde{f}(r) ≤ g_p(r)}`.
- `exists_zero_inf_crossing_failure`: concrete planar rectangle `[-1, 0] × [-2, 2]` showing that
  taking `sInf {r ≥ 0 | \tilde{f}(r) ≤ g_p(r)}` yields `0` and fails `f(1) ≤ g_1(1)`.
- `completely_discrete_berwald`: the purely discrete Berwald inequality
  (`thm:CompletelyDiscreteBerwald`).
- `tsum_pow_mul_steinerSliceCount_eq_half_integral`, `tsum_steinerCubeSliceCount_eq_half_add`,
  `purely_discrete_zhang`: horizontal-slice symmetry identities, Remark `rmk:RemarkM=0`, and the
  purely discrete Zhang inequality (`thm:PurelyDiscreteZhang`).
- `zhang_pre_integration_steiner_of_purely_discrete`: independent derivation of the continuous
  Steiner pre-integration inequality (`thm:ZhangPreIntegration2`) from `purely_discrete_zhang`
  (`prop:FromPurelyDiscreteZhangDiscreteZhangToZhang`).
- `purelyDiscreteZhang_symmCube_witness`: non-degenerate intended-domain witness in every
  dimension `n ≥ 1`.

## Source correspondence

Corresponds to `arXiv:2509.14986` (v1), `DiscreteZhangsInequality-Arxiv.tex`:
`thm:PurelyDiscreteZhang`, `rmk:RemarkM=0`, `eq:Sumg_p`, `lem:existenceDiscreter0`,
`thm:CompletelyDiscreteBerwald`, and `prop:FromPurelyDiscreteZhangDiscreteZhangToZhang`.

## Formalization Notes

In the proof of `lem:existenceDiscreter0`, defining `\tilde{r}_0(p) = \inf \{r ≥ 0 : \tilde{f}(r) ≤
g_p(r)\}` can yield `\tilde{r}_0(p) = 0` when `\tilde{f}(0) = G_{n-1}(P_{e_n^\perp}(K))` (see
`exists_zero_inf_crossing_failure`), and in the `\tilde{r}_0(p) = M` subcase `r_0(p)` must lie in
`(M, M + 1]` rather than arbitrary `r_0(p) > M`. Restricting the infimum to `r > 0` and choosing
`r_0(p) = M + 1 / 2` in that subcase repairs the proof unconditionally. In the proof of
`prop:FromPurelyDiscreteZhangDiscreteZhangToZhang`, `B_{m_{0,λ}}(n+1)` is printed without its
`^{-1}` exponent; applying `thm:PurelyDiscreteZhang` with `B_{m_{0,λ}}(n+1)^{-1}` yields the stated
limit.
-/

public section

namespace Papers.arxiv_2509_14986

open Convex Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Pointwise Topology

/-! ### 1. Comparison Model `g_p` (`eq:Definitiong_p`, `eq:Sumg_p`) -/

section DiscreteAffineModel

/-- The `(n - 1)⁻¹`-affine comparison function `g_p(x)` (`eq:Definitiong_p`):
`(1 - x / m₀) ^ (n - 1) * G_{n-1}(P_{e_n^\perp}(K))` on `[0, m₀]` and `0` elsewhere. -/
noncomputable def discreteAffineModel (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n)))
    (m₀ x : ℝ) : ℝ :=
  if 0 ≤ x ∧ x ≤ m₀ then
    (1 - x / m₀) ^ (n - 1) * (latticePointCount (n - 1) (projCoord n '' K) : ℝ)
  else 0

theorem discreteAffineModel_def (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))) (m₀ : ℝ) :
    discreteAffineModel n K m₀ = fun x ↦
      if 0 ≤ x ∧ x ≤ m₀ then
        (1 - x / m₀) ^ (n - 1) * (latticePointCount (n - 1) (projCoord n '' K) : ℝ)
      else 0 := by rfl

@[simp] theorem discreteAffineModel_apply (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n)))
    (m₀ x : ℝ) :
    discreteAffineModel n K m₀ x =
      if 0 ≤ x ∧ x ≤ m₀ then
        (1 - x / m₀) ^ (n - 1) * (latticePointCount (n - 1) (projCoord n '' K) : ℝ)
      else 0 := by rfl

theorem discreteAffineModel_of_mem_Icc (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n)))
    {m₀ x : ℝ} (hx0 : 0 ≤ x) (hxm : x ≤ m₀) :
    discreteAffineModel n K m₀ x =
      (1 - x / m₀) ^ (n - 1) * (latticePointCount (n - 1) (projCoord n '' K) : ℝ) := by
  rw [discreteAffineModel_apply, ite_eq_left_iff.mpr fun h ↦ (h ⟨hx0, hxm⟩).elim]

theorem discreteAffineModel_zero (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n)))
    {m₀ : ℝ} (hm₀ : 0 ≤ m₀) :
    discreteAffineModel n K m₀ 0 = (latticePointCount (n - 1) (projCoord n '' K) : ℝ) := by
  rw [discreteAffineModel_of_mem_Icc n K le_rfl hm₀, zero_div, sub_zero, one_pow, one_mul]

theorem discreteAffineModel_eq_zero_of_gt (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n)))
    {m₀ x : ℝ} (hx : m₀ < x) : discreteAffineModel n K m₀ x = 0 := by
  rw [discreteAffineModel_apply, ite_eq_right_iff.mpr fun h ↦ (not_lt_of_ge h.2 hx).elim]

theorem discreteAffineModel_nonneg (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n)))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (x : ℝ) : 0 ≤ discreteAffineModel n K m₀ x := by
  rw [discreteAffineModel_apply]
  split_ifs with h
  · exact mul_nonneg (pow_nonneg (sub_nonneg.mpr ((div_le_one hm₀).mpr h.2)) _)
      (Nat.cast_nonneg _)
  · exact le_rfl

theorem discreteAffineModel_antitone (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n)))
    {m₀ : ℝ} (hm₀ : 0 < m₀) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    discreteAffineModel n K m₀ y ≤ discreteAffineModel n K m₀ x := by
  by_cases hy : y ≤ m₀
  · rw [discreteAffineModel_of_mem_Icc n K (hx.trans hxy) hy,
      discreteAffineModel_of_mem_Icc n K hx (hxy.trans hy)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one hm₀).mpr hy))
        (sub_le_sub_left (div_le_div_of_nonneg_right hxy hm₀.le) 1) (n - 1))
      (Nat.cast_nonneg _)
  · rw [discreteAffineModel_eq_zero_of_gt n K (not_le.mp hy)]
    exact discreteAffineModel_nonneg n K hm₀ x

theorem summable_rpow_mul_discreteAffineModel (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n)))
    (m₀ q : ℝ) :
    Summable (fun k : ℕ ↦ q * (k : ℝ) ^ (q - 1) * discreteAffineModel n K m₀ k) := by
  refine summable_of_ne_finset_zero (s := Finset.range (⌊max m₀ 0⌋₊ + 1)) fun k hk ↦ ?_
  have hlt : m₀ < (k : ℝ) := (le_max_left m₀ 0).trans_lt <|
    (Nat.lt_floor_add_one (max m₀ 0)).trans_le
      (by exact_mod_cast Nat.le_of_not_lt (Finset.mem_range.not.mp hk))
  rw [discreteAffineModel_eq_zero_of_gt n K hlt, mul_zero]

/-- Moment identity for the comparison model `g_p` (`eq:Sumg_p`):
`∑' k, q k^{q - 1} g_p(k) = m₀ ^ q * B_{m₀}(q) * G_{n-1}(P_{e_n^\perp}(K))`. -/
theorem tsum_rpow_mul_discreteAffineModel (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n)))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (q : ℝ) :
    ∑' k : ℕ, q * (k : ℝ) ^ (q - 1) * discreteAffineModel n K m₀ k =
      m₀ ^ q * discreteBetaSum n m₀ q *
        (latticePointCount (n - 1) (projCoord n '' K) : ℝ) := by
  rw [tsum_eq_sum (s := Finset.range (⌊m₀⌋₊ + 1)) fun k hk ↦ by
      have hlt : m₀ < (k : ℝ) := (Nat.lt_floor_add_one m₀).trans_le
        (by exact_mod_cast Nat.le_of_not_lt (Finset.mem_range.not.mp hk))
      rw [discreteAffineModel_eq_zero_of_gt n K hlt, mul_zero],
    rpow_mul_discreteBetaSum n hm₀ q, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : (k : ℝ) ≤ m₀ :=
    (Nat.le_floor_iff hm₀.le).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  rw [discreteAffineModel_of_mem_Icc n K (Nat.cast_nonneg k) hkm]
  ring

end DiscreteAffineModel

/-! ### 2. Right Local Constancy, Lemma `lem:existenceDiscreter0`, & Counterexample -/

section CrossingLemma

variable {n : ℕ} [NeZero n] {K : Set (EuclideanSpace ℝ (Fin n))}

private theorem steinerSlice_add_cube_eq_iUnion_gt (hK : IsConvexBody K)
    {r₁ : ℝ} (hr₁0 : 0 ≤ r₁)
    (hr₁lt : r₁ < sSup ((fun y ↦ fiberLength n K y / 2) '' (projCoord n '' K))) :
    steinerSlice n (steinerSymm n K) r₁ + openSymmUnitCube (n - 1) =
      ⋃ r₂ ∈ Ioi r₁, (steinerSlice n (steinerSymm n K) r₂ + openSymmUnitCube (n - 1)) := by
  refine Subset.antisymm ?_ (iUnion₂_subset fun r₂ hr₂ ↦
    add_subset_add_right (steinerSlice_steinerSymm_antitone hK.isCompact hK.convex hr₁0
      (mem_Ioi.mp hr₂).le))
  rintro x ⟨y, hy, u, hu, rfl⟩
  rw [steinerSlice_steinerSymm_eq_superlevel hK.isCompact hK.convex r₁] at hy
  have hy_len : r₁ ≤ fiberLength n K y / 2 := by simpa [abs_of_nonneg hr₁0] using hy.2
  have hne_im : ((fun w ↦ fiberLength n K w / 2) '' (projCoord n '' K)).Nonempty :=
    (hK.nonempty.image _).image _
  obtain ⟨_, ⟨yStar, hyStarP, rfl⟩, hyStar_gt⟩ := exists_lt_of_lt_csSup hne_im hr₁lt
  have hcont : Continuous fun t : ℝ ↦ u + t • (y - yStar) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hopen : IsOpen ((fun t : ℝ ↦ u + t • (y - yStar)) ⁻¹' openSymmUnitCube (n - 1)) :=
    (isOpen_openSymmUnitCube (n - 1)).preimage hcont
  have h0mem : (0 : ℝ) ∈ (fun t : ℝ ↦ u + t • (y - yStar)) ⁻¹' openSymmUnitCube (n - 1) := by
    simpa using hu
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0mem
  set t : ℝ := min 1 (ε / 2)
  have ht_pos : 0 < t := lt_min one_pos (half_pos hε)
  have ht_le1 : t ≤ 1 := min_le_left _ _
  have hu' : u + t • (y - yStar) ∈ openSymmUnitCube (n - 1) :=
    hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hε))
  set yt := (1 - t) • y + t • yStar
  have hytP : yt ∈ projCoord n '' K :=
    (isConvexBody_projCoord hK).convex hy.1 hyStarP (sub_nonneg.mpr ht_le1) ht_pos.le
      (sub_add_cancel 1 t)
  have hconc := (concaveOn_fiberLength hK.convex hK.isBounded).2 hy.1 hyStarP
    (sub_nonneg.mpr ht_le1) ht_pos.le (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at hconc
  set r₂ : ℝ := fiberLength n K yt / 2
  have hr₂_gt : r₁ < r₂ := by
    have h1 : (1 - t) * r₁ ≤ (1 - t) * (fiberLength n K y / 2) :=
      mul_le_mul_of_nonneg_left hy_len (sub_nonneg.mpr ht_le1)
    have h2 : t * r₁ < t * (fiberLength n K yStar / 2) := mul_lt_mul_of_pos_left hyStar_gt ht_pos
    dsimp only [r₂]; linarith
  refine mem_iUnion₂.mpr ⟨r₂, mem_Ioi.mpr hr₂_gt, yt, ?_, u + t • (y - yStar), hu', ?_⟩
  · rw [steinerSlice_steinerSymm_eq_superlevel hK.isCompact hK.convex r₂]
    exact ⟨hytP, by rw [abs_of_nonneg (hr₁0.trans hr₂_gt.le)]⟩
  · dsimp only [yt]; module

/-- Right local constancy of `\tilde{f}` below the half-maximum fiber length (proof of
`lem:existenceDiscreter0`). -/
theorem steinerCubeSliceCount_locallyConst_right (hK : IsConvexBody K)
    {r₁ : ℝ} (hr₁0 : 0 ≤ r₁)
    (hr₁lt : r₁ < sSup ((fun y ↦ fiberLength n K y / 2) '' (projCoord n '' K))) :
    ∃ r₂ : ℝ, r₁ < r₂ ∧ ∀ r ∈ Icc r₁ r₂,
      steinerCubeSliceCount n K r = steinerCubeSliceCount n K r₁ := by
  have hfin := finite_preimage_intVecToEuclidean_of_isBounded
    ((isBounded_steinerSlice (isBounded_steinerSymm hK.isBounded) r₁).add
      (isBounded_openSymmUnitCube (n - 1)))
  rcases hfin.toFinset.eq_empty_or_nonempty with hemp | hne
  · refine ⟨r₁ + 1, by linarith, fun r hr ↦ ?_⟩
    have h0 : steinerCubeSliceCount n K r₁ = 0 := by
      rw [steinerCubeSliceCount_eq_add_cube, latticePointCount_def,
        Set.ncard_eq_toFinset_card _ hfin, hemp, Finset.card_empty]
    have hle := steinerCubeSliceCount_antitone hK.isCompact hK.convex hr₁0 hr.1
    omega
  · have hex : ∀ z ∈ hfin.toFinset, ∃ s > r₁,
        intVecToEuclidean (n - 1) z ∈
          steinerSlice n (steinerSymm n K) s + openSymmUnitCube (n - 1) := by
      intro z hz
      have hmem := (Set.Finite.mem_toFinset _).mp hz
      rw [mem_preimage, steinerSlice_add_cube_eq_iUnion_gt hK hr₁0 hr₁lt, mem_iUnion₂] at hmem
      obtain ⟨s, hs, hzs⟩ := hmem
      exact ⟨s, mem_Ioi.mp hs, hzs⟩
    classical
    let rho : (Fin (n - 1) → ℤ) → ℝ := fun z ↦
      if h : z ∈ hfin.toFinset then (hex z h).choose else r₁ + 1
    set r₂ : ℝ := hfin.toFinset.inf' hne rho
    have hrho : ∀ z (hz : z ∈ hfin.toFinset), rho z = (hex z hz).choose := fun z hz ↦ by
      simp only [rho, hz, ↓reduceDIte]
    have hr₂_gt : r₁ < r₂ := (Finset.lt_inf'_iff hne).mpr fun z hz ↦ by
      rw [hrho z hz]; exact (hex z hz).choose_spec.1
    refine ⟨r₂, hr₂_gt, fun r hr ↦ le_antisymm
      (steinerCubeSliceCount_antitone hK.isCompact hK.convex hr₁0 hr.1) ?_⟩
    have hfin_r := finite_preimage_intVecToEuclidean_of_isBounded
      ((isBounded_steinerSlice (isBounded_steinerSymm hK.isBounded) r).add
        (isBounded_openSymmUnitCube (n - 1)))
    rw [steinerCubeSliceCount_eq_add_cube, steinerCubeSliceCount_eq_add_cube,
      latticePointCount_def, latticePointCount_def, Set.ncard_eq_toFinset_card _ hfin,
      Set.ncard_eq_toFinset_card _ hfin_r]
    refine Finset.card_le_card fun z hz ↦ (Set.Finite.mem_toFinset _).mpr ?_
    have hspec := (hex z hz).choose_spec
    have hr_le : r ≤ (hex z hz).choose :=
      hr.2.trans ((Finset.inf'_le rho hz).trans_eq (hrho z hz))
    exact add_subset_add_right
      (steinerSlice_steinerSymm_antitone hK.isCompact hK.convex (hr₁0.trans hr.1) hr_le) hspec.2

/-- **Lemma `lem:existenceDiscreter0`**: for every convex body `K ⊆ ℝ^n` (`[NeZero n]`) with
`0 ∈ P_{e_n^\perp}(K)` and `1 ≤ M`, and any `m₀ ≥ M` with `1 < m₀`, there exists a strictly
positive crossing point `r₀ > 0` such that `g_p(k) ≤ \tilde{f}(k)` for all `k < r₀` and
`f(k) ≤ g_p(k)` for all `k ≥ r₀`. -/
theorem exists_crossing_discrete_berwald (hK : IsConvexBody K)
    (h0P : (0 : EuclideanSpace ℝ (Fin (n - 1))) ∈ projCoord n '' K)
    (hM : 1 ≤ steinerMaxHeight n K) {m₀ : ℝ}
    (hm₀_ge : steinerMaxHeight n K ≤ m₀) (hm₀_gt1 : 1 < m₀) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      (∀ k : ℕ, (k : ℝ) < r₀ →
        discreteAffineModel n K m₀ k ≤ (steinerCubeSliceCount n K k : ℝ)) ∧
      (∀ k : ℕ, r₀ ≤ (k : ℝ) →
        (steinerSliceCount n K k : ℝ) ≤ discreteAffineModel n K m₀ k) := by
  have hm₀_pos : 0 < m₀ := zero_lt_one.trans hm₀_gt1
  set M := steinerMaxIntHeight n K
  have hM_eq : steinerMaxHeight n K = (M : ℝ) := steinerMaxHeight_eq_natCast hK.isBounded h0P
  have hM_le_m0 : (M : ℝ) ≤ m₀ := hM_eq ▸ hm₀_ge
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := hM_eq ▸ hM
  have hf_zero_of_gt_M : ∀ k : ℕ, (M : ℝ) < (k : ℝ) → steinerSliceCount n K k = 0 := fun k hk ↦ by
    have hk_ge : ((M : ℝ) + 1) ≤ (k : ℝ) := by
      have : M < k := by exact_mod_cast hk
      exact_mod_cast (show M + 1 ≤ k by omega)
    have h0 : steinerSliceCount n K ((M : ℝ) + 1) = 0 :=
      steinerSliceCount_steinerMaxIntHeight_add_one (n := n) hK.isBounded
    have hle := steinerSliceCount_antitone hK.isCompact hK.convex (by positivity) hk_ge
    exact Nat.eq_zero_of_le_zero (hle.trans_eq h0)
  rcases Nat.eq_or_lt_of_le (NeZero.one_le (n := n)) with hn1 | hn2
  · subst hn1
    have hP_eq : projCoord 1 '' K = {0} := by
      ext y; rw [show y = 0 by ext i; exact Fin.elim0 i]; simp [h0P]
    refine ⟨(M : ℝ) + 1 / 2, by linarith, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · have hk_le : (k : ℝ) ≤ (M : ℝ) := by
        have : k ≤ M := by
          by_contra h; push Not at h
          have : (M : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h
          linarith
        exact_mod_cast this
      have hsupp := Icc_zero_steinerMaxHeight_subset_support_steinerSliceCount hK.isCompact
        hK.convex h0P ⟨Nat.cast_nonneg k, hM_eq.symm ▸ hk_le⟩
      rw [Function.mem_support, Nat.cast_ne_zero] at hsupp
      have hcube_ge1 : (1 : ℝ) ≤ (steinerCubeSliceCount 1 K k : ℝ) := by
        have := steinerSliceCount_le_steinerCubeSliceCount hK.isBounded (k : ℝ)
        exact_mod_cast (show 1 ≤ steinerCubeSliceCount 1 K k by omega)
      rw [discreteAffineModel_of_mem_Icc 1 K (Nat.cast_nonneg k) (hk_le.trans hM_le_m0), hP_eq,
        latticePointCount_singleton_zero]
      simpa using hcube_ge1
    · rw [hf_zero_of_gt_M k (by linarith), Nat.cast_zero]
      exact discreteAffineModel_nonneg 1 K hm₀_pos (k : ℝ)
  · have hn2' : 2 ≤ n := hn2
    set G := (latticePointCount (n - 1) (projCoord n '' K) : ℝ)
    have hG_pos : 0 < G := Nat.cast_pos.mpr
      (steinerSymm_inter_int_nonempty_and_fiberLatticeCount_pos_of_zero_mem_projCoord
        hK.isBounded h0P).2.2.1
    set H := sSup ((fun y ↦ fiberLength n K y / 2) '' (projCoord n '' K))
    have hM_le_H : (M : ℝ) ≤ H := by
      have hM_supp := Icc_zero_steinerMaxHeight_subset_support_steinerSliceCount hK.isCompact
        hK.convex h0P ⟨Nat.cast_nonneg M, hM_eq.ge⟩
      have hM_cube := support_steinerSliceCount_subset_steinerCubeSliceCount hK.isBounded hM_supp
      rw [Function.mem_support, Nat.cast_ne_zero] at hM_cube
      exact (support_steinerCubeSliceCount_inter_Ici_subset_Icc hK.isCompact hK.convex
        ⟨hM_cube, Nat.cast_nonneg M⟩).2
    have hH_pos : 0 < H := lt_of_lt_of_le (by linarith) hM_le_H
    let A : Set ℝ :=
      {r : ℝ | 0 < r ∧ (steinerCubeSliceCount n K r : ℝ) ≤ discreteAffineModel n K m₀ r}
    have hA_ne : A.Nonempty := ⟨max H 0 + 1, by positivity, by
      rw [steinerCubeSliceCount_eq_zero_of_gt_half_sSup hK.isCompact hK.convex
          (lt_of_le_of_lt (le_max_left H 0) (by linarith)), Nat.cast_zero]
      exact discreteAffineModel_nonneg n K hm₀_pos _⟩
    have hA_bdd : BddBelow A := ⟨0, fun _ hr ↦ hr.1.le⟩
    set rtilde : ℝ := sInf A
    obtain ⟨δ, hδ_pos, hδ_const⟩ := steinerCubeSliceCount_locallyConst_right hK le_rfl hH_pos
    have hrtilde_pos : 0 < rtilde := by
      have hmin_pos : 0 < min δ m₀ := lt_min hδ_pos hm₀_pos
      refine lt_of_lt_of_le hmin_pos (le_csInf hA_ne fun r hr ↦ ?_)
      by_contra hlt; push Not at hlt
      have hr_le_δ : r ≤ δ := hlt.le.trans (min_le_left _ _)
      have hr_le_m0 : r ≤ m₀ := hlt.le.trans (min_le_right _ _)
      have hf_eq : steinerCubeSliceCount n K r = steinerCubeSliceCount n K 0 :=
        hδ_const r ⟨hr.1.le, hr_le_δ⟩
      have hf0_ge : G ≤ (steinerCubeSliceCount n K 0 : ℝ) := Nat.cast_le.mpr <| by
        simpa [steinerSliceCount_zero] using
          steinerSliceCount_le_steinerCubeSliceCount hK.isBounded 0
      have hpow_lt : (1 - r / m₀) ^ (n - 1) < 1 :=
        pow_lt_one₀ (sub_nonneg.mpr ((div_le_one hm₀_pos).mpr hr_le_m0))
          (sub_lt_self 1 (div_pos hr.1 hm₀_pos)) (by omega)
      have hg_lt : discreteAffineModel n K m₀ r < G := by
        rw [discreteAffineModel_of_mem_Icc n K hr.1.le hr_le_m0]
        exact (mul_lt_mul_of_pos_right hpow_lt hG_pos).trans_eq (one_mul G)
      have hfr : (steinerCubeSliceCount n K r : ℝ) = (steinerCubeSliceCount n K 0 : ℝ) := by
        exact_mod_cast hf_eq
      linarith [hr.2]
    have hlt_rtilde : ∀ k : ℕ, (k : ℝ) < rtilde →
        discreteAffineModel n K m₀ k ≤ (steinerCubeSliceCount n K k : ℝ) := fun k hk ↦ by
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · rw [Nat.cast_zero, discreteAffineModel_zero n K hm₀_pos.le]
        exact Nat.cast_le.mpr <| by
          simpa [steinerSliceCount_zero] using
            steinerSliceCount_le_steinerCubeSliceCount hK.isBounded 0
      · by_contra hgt; push Not at hgt
        have hmem : (k : ℝ) ∈ A := ⟨by exact_mod_cast hk_pos, hgt.le⟩
        linarith [csInf_le hA_bdd hmem]
    rcases lt_trichotomy rtilde (M : ℝ) with hrt_lt | hrt_eq | hrt_gt
    · refine ⟨rtilde, hrtilde_pos, hlt_rtilde, fun k hk ↦ ?_⟩
      by_cases hkM : (k : ℝ) ≤ (M : ℝ)
      · obtain ⟨r₂, hr₂_gt, hr₂_const⟩ := steinerCubeSliceCount_locallyConst_right hK
          hrtilde_pos.le (hrt_lt.trans_le hM_le_H)
        obtain ⟨s, hsA, hs_lt⟩ := exists_lt_of_csInf_lt hA_ne hr₂_gt
        have hrt_le_s : rtilde ≤ s := csInf_le hA_bdd hsA
        have hft_le_g : (steinerCubeSliceCount n K rtilde : ℝ) ≤
            discreteAffineModel n K m₀ rtilde := by
          have heq : steinerCubeSliceCount n K s = steinerCubeSliceCount n K rtilde :=
            hr₂_const s ⟨hrt_le_s, hs_lt.le⟩
          exact (by exact_mod_cast heq.symm : (steinerCubeSliceCount n K rtilde : ℝ) =
            (steinerCubeSliceCount n K s : ℝ)).trans_le
            (hsA.2.trans (discreteAffineModel_antitone n K hm₀_pos hrtilde_pos.le hrt_le_s))
        rcases eq_or_lt_of_le hk with heq | hlt
        · rw [← heq]
          exact (Nat.cast_le.mpr
            (steinerSliceCount_le_steinerCubeSliceCount hK.isBounded rtilde)).trans hft_le_g
        · set lam : ℝ := rtilde / (k : ℝ)
          have hk_pos : (0 : ℝ) < (k : ℝ) := hrtilde_pos.trans hlt
          have hlam0 : 0 < lam := div_pos hrtilde_pos hk_pos
          have hlam1 : lam < 1 := (div_lt_one hk_pos).mpr hlt
          have hsub : (1 - lam) • steinerSlice n (steinerSymm n K) 0 +
              lam • steinerSlice n (steinerSymm n K) (k : ℝ) + openSymmUnitCube (n - 1) ⊆
              steinerSlice n (steinerSymm n K) rtilde + openSymmUnitCube (n - 1) := by
            refine add_subset_add_right ?_
            rintro _ ⟨_, ⟨y₀, hy₀, rfl⟩, _, ⟨yk, hyk, rfl⟩, rfl⟩
            dsimp only
            rw [mem_steinerSlice_iff] at hy₀ hyk ⊢
            convert convex_steinerSymm hK.convex hy₀ hyk (sub_nonneg.mpr hlam1.le) hlam0.le
              (sub_add_cancel 1 lam) using 1
            rw [map_add, map_smul, map_smul, smul_add, smul_add, zero_smul, smul_zero, add_zero,
              smul_smul, add_assoc]
            dsimp only [lam]; rw [div_mul_cancel₀ _ hk_pos.ne']
          have hD0_ne : (steinerSlice n (steinerSymm n K) 0).Nonempty := by
            rw [steinerSlice_steinerSymm_zero]; exact ⟨0, h0P⟩
          have hDk_ne : (steinerSlice n (steinerSymm n K) (k : ℝ)).Nonempty := by
            have hsupp := Icc_zero_steinerMaxHeight_subset_support_steinerSliceCount hK.isCompact
              hK.convex h0P ⟨Nat.cast_nonneg k, hM_eq.symm ▸ hkM⟩
            rw [Function.mem_support, Nat.cast_ne_zero, steinerSliceCount_def] at hsupp
            obtain ⟨z, hz⟩ := (latticePointCount_pos_iff
              (isBounded_steinerSlice (isBounded_steinerSymm hK.isBounded) (k : ℝ))).mp
              (Nat.pos_of_ne_zero hsupp)
            exact ⟨_, hz⟩
          have hbm := discrete_brunn_minkowski (n := n - 1) (by omega) hlam0 hlam1 hD0_ne
            (isBounded_steinerSlice (isBounded_steinerSymm hK.isBounded) 0) hDk_ne
            (isBounded_steinerSlice (isBounded_steinerSymm hK.isBounded) (k : ℝ))
          have hmono : (latticePointCount (n - 1)
              ((1 - lam) • steinerSlice n (steinerSymm n K) 0 +
                lam • steinerSlice n (steinerSymm n K) (k : ℝ) +
                openSymmUnitCube (n - 1)) : ℝ) ≤ (steinerCubeSliceCount n K rtilde : ℝ) := by
            rw [steinerCubeSliceCount_eq_add_cube]
            exact_mod_cast latticePointCount_mono hsub
              ((isBounded_steinerSlice (isBounded_steinerSymm hK.isBounded) rtilde).add
                (isBounded_openSymmUnitCube _))
          have hbm' : (1 - lam) * G ^ (1 / ((n - 1 : ℕ) : ℝ)) +
              lam * (steinerSliceCount n K k : ℝ) ^ (1 / ((n - 1 : ℕ) : ℝ)) ≤
              (steinerCubeSliceCount n K rtilde : ℝ) ^ (1 / ((n - 1 : ℕ) : ℝ)) := by
            have hbm2 := hbm.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hmono (by positivity))
            rwa [steinerSlice_steinerSymm_zero, ← steinerSliceCount_def] at hbm2
          have hpow_g : ∀ x : ℝ, 0 ≤ x → x ≤ m₀ →
              (discreteAffineModel n K m₀ x) ^ (1 / ((n - 1 : ℕ) : ℝ)) =
                (1 - x / m₀) * G ^ (1 / ((n - 1 : ℕ) : ℝ)) := fun x hx0 hxm ↦ by
            rw [discreteAffineModel_of_mem_Icc n K hx0 hxm,
              Real.mul_rpow (pow_nonneg (sub_nonneg.mpr ((div_le_one hm₀_pos).mpr hxm)) _)
                hG_pos.le,
              ← Real.rpow_natCast, ← Real.rpow_mul (sub_nonneg.mpr ((div_le_one hm₀_pos).mpr hxm)),
              mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
          have hg_comb : (discreteAffineModel n K m₀ rtilde) ^ (1 / ((n - 1 : ℕ) : ℝ)) =
              (1 - lam) * G ^ (1 / ((n - 1 : ℕ) : ℝ)) +
                lam * (discreteAffineModel n K m₀ k) ^ (1 / ((n - 1 : ℕ) : ℝ)) := by
            rw [hpow_g rtilde hrtilde_pos.le (hrt_lt.le.trans hM_le_m0),
              hpow_g (k : ℝ) (Nat.cast_nonneg k) (hkM.trans hM_le_m0)]
            have hlin : 1 - rtilde / m₀ = (1 - lam) + lam * (1 - (k : ℝ) / m₀) := by
              dsimp only [lam]; field_simp [hk_pos.ne', hm₀_pos.ne']; ring
            calc (1 - rtilde / m₀) * G ^ (1 / ((n - 1 : ℕ) : ℝ))
                = ((1 - lam) + lam * (1 - (k : ℝ) / m₀)) * G ^ (1 / ((n - 1 : ℕ) : ℝ)) := by
                  rw [hlin]
              _ = _ := by ring
          have hpow_le : (steinerSliceCount n K k : ℝ) ^ (1 / ((n - 1 : ℕ) : ℝ)) ≤
              (discreteAffineModel n K m₀ k) ^ (1 / ((n - 1 : ℕ) : ℝ)) := by
            have hcmp : (1 - lam) * G ^ (1 / ((n - 1 : ℕ) : ℝ)) +
                lam * (steinerSliceCount n K k : ℝ) ^ (1 / ((n - 1 : ℕ) : ℝ)) ≤
                (1 - lam) * G ^ (1 / ((n - 1 : ℕ) : ℝ)) +
                  lam * (discreteAffineModel n K m₀ k) ^ (1 / ((n - 1 : ℕ) : ℝ)) :=
              hbm'.trans ((Real.rpow_le_rpow (Nat.cast_nonneg _) hft_le_g (by positivity)).trans_eq
                hg_comb)
            exact le_of_mul_le_mul_left (by linarith) hlam0
          have hrpow_cancel : ∀ x : ℝ, 0 ≤ x → (x ^ (1 / ((n - 1 : ℕ) : ℝ))) ^ (n - 1) = x :=
            fun x hx ↦ by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hx,
                one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
          have hraised := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) hpow_le (n - 1)
          rwa [hrpow_cancel _ (Nat.cast_nonneg _),
            hrpow_cancel _ (discreteAffineModel_nonneg n K hm₀_pos _)] at hraised
      · rw [hf_zero_of_gt_M k (not_le.mp hkM), Nat.cast_zero]
        exact discreteAffineModel_nonneg n K hm₀_pos _
    · by_cases hfM : (steinerSliceCount n K M : ℝ) ≤ discreteAffineModel n K m₀ M
      · refine ⟨rtilde, hrtilde_pos, hlt_rtilde, fun k hk ↦ ?_⟩
        rw [hrt_eq] at hk
        rcases eq_or_lt_of_le hk with heq | hgt
        · rw [← heq]; exact hfM
        · rw [hf_zero_of_gt_M k hgt, Nat.cast_zero]
          exact discreteAffineModel_nonneg n K hm₀_pos _
      · push Not at hfM
        refine ⟨(M : ℝ) + 1 / 2, by linarith, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
        · have hk_le : k ≤ M := by
            by_contra h; push Not at h
            have : (M : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h
            linarith
          rcases eq_or_lt_of_le hk_le with rfl | hlt
          · exact hfM.le.trans
              (Nat.cast_le.mpr (steinerSliceCount_le_steinerCubeSliceCount hK.isBounded (M : ℝ)))
          · exact hlt_rtilde k (by rw [hrt_eq]; exact_mod_cast hlt)
        · rw [hf_zero_of_gt_M k (by linarith), Nat.cast_zero]
          exact discreteAffineModel_nonneg n K hm₀_pos _
    · refine ⟨rtilde, hrtilde_pos, hlt_rtilde, fun k hk ↦ ?_⟩
      rw [hf_zero_of_gt_M k (hrt_gt.trans_le hk), Nat.cast_zero]
      exact discreteAffineModel_nonneg n K hm₀_pos _

/-- Proof-step counterexample for Lemma `lem:existenceDiscreter0`: on the rectangle
`K = [-1, 0] × [-2, 2] ⊆ ℝ^2`, all hypotheses `(H)` hold, `m₀ = 5` satisfies `lem:Existencem0` at
`p = 1`, and yet `sInf {r ≥ 0 | \tilde{f}(r) ≤ g_1(r)} = 0` while `g_1(1) < f(1)`. -/
theorem exists_zero_inf_crossing_failure :
    let K : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | -1 ≤ x 0 ∧ x 0 ≤ 0 ∧ -2 ≤ x 1 ∧ x 1 ≤ 2}
    IsConvexBody K ∧ (0 : EuclideanSpace ℝ (Fin 1)) ∈ projCoord 2 '' K ∧
      (∀ z : Fin 1 → ℤ, intVecToEuclidean 1 z ∈ projCoord 2 '' K →
        fiberLatticeCount 2 (steinerSymm 2 K) (intVecToEuclidean 1 z) ≤
          fiberLatticeCount 2 (steinerSymm 2 K) 0) ∧
      1 ≤ steinerMaxHeight 2 K ∧ steinerMaxHeight 2 K ≤ 5 ∧
      (5 : ℝ) ^ (1 : ℝ) * discreteBetaSum 2 5 1 =
        (latticePointCount 1 (projCoord 2 '' K) : ℝ)⁻¹ *
          ∑' k : ℕ, (1 : ℝ) * (k : ℝ) ^ ((1 : ℝ) - 1) * (steinerCubeSliceCount 2 K k : ℝ) ∧
      sInf {r : ℝ | 0 ≤ r ∧
          (steinerCubeSliceCount 2 K r : ℝ) ≤ discreteAffineModel 2 K 5 r} = 0 ∧
      discreteAffineModel 2 K 5 1 < (steinerSliceCount 2 K 1 : ℝ) := by
  intro K
  have h0ne : (0 : Fin 2) ≠ lastIdx 2 := fun h ↦ by
    have := congrArg Fin.val h; rw [lastIdx_val] at this; norm_num at this
  have h1eq : (1 : Fin 2) = lastIdx 2 := Fin.ext (by rw [lastIdx_val]; rfl)
  have hKconv : Convex ℝ K := fun x hx y hy a b ha hb hab ↦ by
    simp only [K, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2.1, hy.2.1],
      by nlinarith [hx.2.2.1, hy.2.2.1], by nlinarith [hx.2.2.2, hy.2.2.2]⟩
  have hKeq : K = (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm ''
      (Set.univ.pi fun i : Fin 2 ↦ if i = 0 then Icc (-1 : ℝ) 0 else Icc (-2 : ℝ) 2) := by
    ext x
    simp only [K, Set.mem_ofPred_eq, mem_image, mem_univ_pi]
    refine ⟨fun hx ↦ ⟨fun i ↦ x i, fun i ↦ by fin_cases i <;> simp [hx.1, hx.2.1, hx.2.2.1,
      hx.2.2.2], by ext i; rfl⟩, fun ⟨v, hv, hvx⟩ ↦ by
      rw [← hvx]
      have h0 : v 0 ∈ Icc (-1 : ℝ) 0 := by simpa using hv 0
      have h1 : v 1 ∈ Icc (-2 : ℝ) 2 := by simpa using hv 1
      exact ⟨(Set.mem_Icc.mp h0).1, (Set.mem_Icc.mp h0).2,
        (Set.mem_Icc.mp h1).1, (Set.mem_Icc.mp h1).2⟩⟩
  have hKcpt : IsCompact K := by
    rw [hKeq]
    refine (isCompact_univ_pi fun i ↦ ?_).image (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ))
    split_ifs <;> exact isCompact_Icc
  have hKbody : IsConvexBody K := by
    refine ⟨hKconv, hKcpt, ⟨WithLp.toLp 2 ![-(1 / 2), 0], interior_maximal
      (t := Metric.ball (WithLp.toLp 2 ![-(1 / 2), 0]) (1 / 4 : ℝ)) (fun x hx ↦ ?_) isOpen_ball
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))⟩⟩
    have hdist : ‖x - WithLp.toLp 2 ![-(1 / 2), 0]‖ < 1 / 4 := by simpa [dist_eq_norm] using hx
    have hx0 : |x 0 - -(1 / 2)| < 1 / 4 := by
      have h := (PiLp.norm_apply_le (x - WithLp.toLp 2 ![-(1 / 2), 0]) 0).trans_lt hdist
      rw [Real.norm_eq_abs] at h; exact h
    have hx1 : |x 1| < 1 / 4 := by
      have h := (PiLp.norm_apply_le (x - WithLp.toLp 2 ![-(1 / 2), 0]) 1).trans_lt hdist
      rw [Real.norm_eq_abs] at h; simpa using (show |x 1 - 0| < 1 / 4 from h)
    have h0' := abs_lt.mp hx0; have h1' := abs_lt.mp hx1
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hP : projCoord 2 '' K = {y : EuclideanSpace ℝ (Fin 1) | -1 ≤ y 0 ∧ y 0 ≤ 0} := by
    ext y
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ by
        simp only [Set.mem_ofPred_eq]
        have hy0 : y 0 = x 0 := by rw [← hxy]; rfl
        rw [hy0]; exact ⟨hx.1, hx.2.1⟩,
      fun hy ↦ ⟨WithLp.toLp 2 ![y 0, 0], ⟨hy.1, hy.2, by norm_num, by norm_num⟩,
        by ext i; fin_cases i; rfl⟩⟩
  have h0P : (0 : EuclideanSpace ℝ (Fin 1)) ∈ projCoord 2 '' K := by
    rw [hP]; exact ⟨by norm_num, by norm_num⟩
  have hfib : ∀ y ∈ projCoord 2 '' K, fiberSlice 2 K y = Icc (-2 : ℝ) 2 := fun y hy ↦ by
    rw [hP] at hy; ext t
    simp only [mem_fiberSlice_iff, K, Set.mem_ofPred_eq, Set.mem_Icc]
    have hc0 : (embedHyperplane 2 y + t • lastBasisVec 2) 0 = y 0 := by
      rw [PiLp.add_apply, PiLp.smul_apply, embedHyperplane_apply, lastBasisVec_apply]; simp [h0ne]
    have hc1 : (embedHyperplane 2 y + t • lastBasisVec 2) 1 = t := by
      rw [PiLp.add_apply, PiLp.smul_apply, embedHyperplane_apply, lastBasisVec_apply]; simp [h1eq]
    rw [hc0, hc1]; exact ⟨fun h ↦ ⟨h.2.2.1, h.2.2.2⟩, fun h ↦ ⟨hy.1, hy.2, h.1, h.2⟩⟩
  have hlen : ∀ y ∈ projCoord 2 '' K, fiberLength 2 K y = 4 := fun y hy ↦ by
    rw [fiberLength_def, hfib y hy, measureReal_def, Real.volume_Icc]; norm_num
  have hmax : ∀ z : Fin 1 → ℤ, intVecToEuclidean 1 z ∈ projCoord 2 '' K →
      fiberLatticeCount 2 (steinerSymm 2 K) (intVecToEuclidean 1 z) ≤
        fiberLatticeCount 2 (steinerSymm 2 K) 0 := fun z hz ↦
    fiberLatticeCount_steinerSymm_mono hKcpt hKconv hz h0P (by rw [hlen _ hz, hlen _ h0P])
  have hM_int : steinerMaxIntHeight 2 K = 2 := by
    rw [steinerMaxIntHeight_eq_floor_half_fiberLength_zero hKcpt hKconv h0P hmax, hlen _ h0P]
    norm_num
  have hM_eq : steinerMaxHeight 2 K = 2 := by
    rw [steinerMaxHeight_eq_natCast hKbody.isBounded h0P, hM_int]; norm_num
  have hpreP : intVecToEuclidean 1 ⁻¹' (projCoord 2 '' K) =
      ((({fun _ ↦ (-1 : ℤ), fun _ ↦ (0 : ℤ)} : Finset (Fin 1 → ℤ)) : Set (Fin 1 → ℤ))) := by
    ext z; simp only [mem_preimage, hP, Set.mem_ofPred_eq, intVecToEuclidean_apply,
      Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> norm_num⟩
    have hz1 : (-1 : ℤ) ≤ z 0 := by exact_mod_cast h1
    have hz2 : z 0 ≤ 0 := by exact_mod_cast h2
    rcases (show z 0 = -1 ∨ z 0 = 0 by omega) with hz | hz
    · left; ext i; fin_cases i; exact hz
    · right; ext i; fin_cases i; exact hz
  have hG : latticePointCount 1 (projCoord 2 '' K) = 2 := by
    rw [latticePointCount_def, hpreP, Set.ncard_coe_finset, Finset.card_pair]
    intro h; have := congrFun h 0; norm_num at this
  have hPadd : projCoord 2 '' K + openSymmUnitCube 1 =
      {y : EuclideanSpace ℝ (Fin 1) | -2 < y 0 ∧ y 0 < 1} := by
    ext y; simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨a, ha, u, hu, hsum⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
    · rw [hP] at ha; simp only [Set.mem_ofPred_eq] at ha
      have hu0 : |u 0| < 1 := mem_openSymmUnitCube_iff.mp hu 0
      have hy0 : y 0 = a 0 + u 0 := by rw [← hsum]; rfl
      have hlt := abs_lt.mp hu0
      exact ⟨by linarith [ha.1, hlt.1], by linarith [ha.2, hlt.2]⟩
    · set a0 : ℝ := max (-1) (min 0 (y 0))
      refine ⟨WithLp.toLp 2 ![a0], by rw [hP]; exact ⟨le_max_left _ _, max_le (by norm_num)
          (min_le_left _ _)⟩,
        WithLp.toLp 2 ![y 0 - a0], mem_openSymmUnitCube_iff.mpr fun i ↦ by
          fin_cases i; change |y 0 - a0| < 1; rw [abs_lt]
          dsimp only [a0]
          rcases le_total (y 0) (-1) with hle | hge
          · rw [min_eq_right (by linarith), max_eq_left hle]; constructor <;> linarith
          · rcases le_total (y 0) 0 with hle0 | hge0
            · rw [min_eq_right hle0, max_eq_right hge]; constructor <;> linarith
            · rw [min_eq_left hge0, max_eq_right (by norm_num)]; constructor <;> linarith,
        by ext i; fin_cases i; change a0 + (y 0 - a0) = y 0; ring⟩
  have hprePadd : intVecToEuclidean 1 ⁻¹' (projCoord 2 '' K + openSymmUnitCube 1) =
      ((({fun _ ↦ (-1 : ℤ), fun _ ↦ (0 : ℤ)} : Finset (Fin 1 → ℤ)) : Set (Fin 1 → ℤ))) := by
    ext z; simp only [mem_preimage, hPadd, Set.mem_ofPred_eq, intVecToEuclidean_apply,
      Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> norm_num⟩
    have hz1 : (-2 : ℤ) < z 0 := by exact_mod_cast h1
    have hz2 : z 0 < 1 := by exact_mod_cast h2
    rcases (show z 0 = -1 ∨ z 0 = 0 by omega) with hz | hz
    · left; ext i; fin_cases i; exact hz
    · right; ext i; fin_cases i; exact hz
  have hGadd : latticePointCount 1 (projCoord 2 '' K + openSymmUnitCube 1) = 2 := by
    rw [latticePointCount_def, hprePadd, Set.ncard_coe_finset, Finset.card_pair]
    intro h; have := congrFun h 0; norm_num at this
  have hslice_eq : ∀ r : ℝ, 0 ≤ r → steinerSlice 2 (steinerSymm 2 K) r =
      if r ≤ 2 then projCoord 2 '' K else ∅ := fun r hr ↦ by
    rw [steinerSlice_steinerSymm_eq_superlevel hKcpt hKconv r]
    split_ifs with hle
    · ext y; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro hy; rw [hlen y hy, abs_of_nonneg hr]; linarith
    · ext y; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
      intro hy; rw [hlen y hy, abs_of_nonneg hr]; linarith
  have hf_eq : ∀ r : ℝ, 0 ≤ r → steinerSliceCount 2 K r = if r ≤ 2 then 2 else 0 := fun r hr ↦ by
    rw [steinerSliceCount_def, hslice_eq r hr]
    split_ifs <;> simp [hG, latticePointCount_empty]
  have hft_eq : ∀ r : ℝ, 0 ≤ r →
      steinerCubeSliceCount 2 K r = if r ≤ 2 then 2 else 0 := fun r hr ↦ by
    rw [steinerCubeSliceCount_eq_add_cube, hslice_eq r hr]
    split_ifs <;> simp [hGadd, empty_add, latticePointCount_empty]
  have hbeta5 : (5 : ℝ) ^ (1 : ℝ) * discreteBetaSum 2 5 1 = 3 := by
    rw [rpow_mul_discreteBetaSum 2 (by norm_num : (0 : ℝ) < 5) 1]
    have hfl : ⌊(5 : ℝ)⌋₊ = 5 := by norm_num
    rw [hfl]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  have htsum : ∑' k : ℕ, (1 : ℝ) * (k : ℝ) ^ ((1 : ℝ) - 1) * (steinerCubeSliceCount 2 K k : ℝ) =
      6 := by
    rw [tsum_rpow_mul_steinerCubeSliceCount_eq_sum (N := 3) (fun k hk ↦ by
      rw [hft_eq (k : ℝ) (Nat.cast_nonneg k)]
      have hgt : ¬ ((k : ℝ) ≤ 2) := by
        have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      rw [ite_eq_right_iff.mpr fun h ↦ (hgt h).elim]) 1]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, sub_self,
      Real.rpow_zero, mul_one, one_mul, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    rw [hft_eq 0 (by norm_num), hft_eq 1 (by norm_num), hft_eq 2 (by norm_num)]
    norm_num
  have hsInf0 : sInf {r : ℝ | 0 ≤ r ∧
      (steinerCubeSliceCount 2 K r : ℝ) ≤ discreteAffineModel 2 K 5 r} = 0 := by
    have h0mem : (0 : ℝ) ∈ {r : ℝ | 0 ≤ r ∧
        (steinerCubeSliceCount 2 K r : ℝ) ≤ discreteAffineModel 2 K 5 r} := by
      refine ⟨le_rfl, ?_⟩
      rw [hft_eq 0 le_rfl, discreteAffineModel_zero 2 K (by norm_num), hG]; norm_num
    exact le_antisymm (csInf_le ⟨0, fun _ hr ↦ hr.1⟩ h0mem)
      (le_csInf ⟨0, h0mem⟩ fun _ hr ↦ hr.1)
  have hfail : discreteAffineModel 2 K 5 1 < (steinerSliceCount 2 K 1 : ℝ) := by
    rw [discreteAffineModel_of_mem_Icc 2 K (by norm_num) (by norm_num),
      hf_eq 1 (by norm_num), hG]
    norm_num
  exact ⟨hKbody, h0P, hmax, by rw [hM_eq]; norm_num, by rw [hM_eq]; norm_num,
    by rw [hbeta5, htsum, hG]; norm_num, hsInf0, hfail⟩

end CrossingLemma

/-! ### 3. Theorem `thm:CompletelyDiscreteBerwald` -/

section CompletelyDiscreteBerwald

variable {n : ℕ} [NeZero n] {K : Set (EuclideanSpace ℝ (Fin n))}

theorem summable_rpow_mul_steinerSliceCount (hKc : IsCompact K) (hKconv : Convex ℝ K) (q : ℝ) :
    Summable (fun k : ℕ ↦ q * (k : ℝ) ^ (q - 1) * (steinerSliceCount n K k : ℝ)) := by
  let N : ℕ := ⌊max (sSup ((fun y ↦ fiberLength n K y / 2) '' (projCoord n '' K))) 0⌋₊ + 1
  refine summable_of_ne_finset_zero (s := Finset.range N) fun k hk ↦ ?_
  have hlt : sSup ((fun y ↦ fiberLength n K y / 2) '' (projCoord n '' K)) < (k : ℝ) := by
    have hkN : N ≤ k := Nat.le_of_not_lt (Finset.mem_range.not.mp hk)
    calc sSup ((fun y ↦ fiberLength n K y / 2) '' (projCoord n '' K))
        ≤ max (sSup ((fun y ↦ fiberLength n K y / 2) '' (projCoord n '' K))) 0 := le_max_left _ _
      _ < (N : ℝ) := by push_cast [N]; exact Nat.lt_floor_add_one _
      _ ≤ (k : ℝ) := by exact_mod_cast hkN
  have h0 : steinerCubeSliceCount n K k = 0 :=
    steinerCubeSliceCount_eq_zero_of_gt_half_sSup hKc hKconv hlt
  have hle := steinerSliceCount_le_steinerCubeSliceCount hKc.isBounded (k : ℝ)
  have hf0 : steinerSliceCount n K k = 0 := by omega
  rw [hf0, Nat.cast_zero, mul_zero]

/-- **Theorem `thm:CompletelyDiscreteBerwald`**: for any convex body `K ⊆ ℝ^n` (`[NeZero n]`)
with `0 ∈ P_{e_n^\perp}(K)` and `1 ≤ M`, any `1 ≤ p < q`, and `m₀` from Lemma `lem:Existencem0`,
the `q`-th discrete normalized moment of `f` is bounded by the `p`-th discrete normalized moment
of `\tilde{f}`. -/
theorem completely_discrete_berwald (hK : IsConvexBody K)
    (h0P : (0 : EuclideanSpace ℝ (Fin (n - 1))) ∈ projCoord n '' K)
    (hM : 1 ≤ steinerMaxHeight n K) {p q m₀ : ℝ} (hp : 1 ≤ p) (hpq : p < q)
    (hm₀_ge : steinerMaxHeight n K ≤ m₀) (hm₀_gt1 : 1 < m₀)
    (hm₀_eq : m₀ ^ p * discreteBetaSum n m₀ p =
      (latticePointCount (n - 1) (projCoord n '' K) : ℝ)⁻¹ *
        ∑' k : ℕ, p * (k : ℝ) ^ (p - 1) * (steinerCubeSliceCount n K k : ℝ)) :
    ((discreteBetaSum n m₀ q)⁻¹ / (latticePointCount (n - 1) (projCoord n '' K) : ℝ) *
        ∑' k : ℕ, q * (k : ℝ) ^ (q - 1) * (steinerSliceCount n K k : ℝ)) ^ (1 / q) ≤
      ((discreteBetaSum n m₀ p)⁻¹ / (latticePointCount (n - 1) (projCoord n '' K) : ℝ) *
        ∑' k : ℕ, p * (k : ℝ) ^ (p - 1) * (steinerCubeSliceCount n K k : ℝ)) ^ (1 / p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hq_gt1 : 1 < q := lt_of_le_of_lt hp hpq
  have hq_pos : 0 < q := zero_lt_one.trans hq_gt1
  have hm₀_pos : 0 < m₀ := zero_lt_one.trans hm₀_gt1
  set G := (latticePointCount (n - 1) (projCoord n '' K) : ℝ)
  have hG_pos : 0 < G := Nat.cast_pos.mpr
    (steinerSymm_inter_int_nonempty_and_fiberLatticeCount_pos_of_zero_mem_projCoord
      hK.isBounded h0P).2.2.1
  have hBp_pos : 0 < discreteBetaSum n m₀ p := discreteBetaSum_pos n hm₀_gt1 hp
  have hBq_pos : 0 < discreteBetaSum n m₀ q := discreteBetaSum_pos n hm₀_gt1 hq_gt1.le
  obtain ⟨r₀, hr₀_pos, hr₀_lt, hr₀_ge⟩ :=
    exists_crossing_discrete_berwald hK h0P hM hm₀_ge hm₀_gt1
  set H := sSup ((fun y ↦ fiberLength n K y / 2) '' (projCoord n '' K))
  let N : ℕ := max (⌊max H 0⌋₊ + 1) (⌊m₀⌋₊ + 1)
  have hcutoff : ∀ k : ℕ, N ≤ k →
      steinerSliceCount n K k = 0 ∧ steinerCubeSliceCount n K k = 0 ∧
        discreteAffineModel n K m₀ k = 0 := fun k hk ↦ by
    have hk1 : ⌊max H 0⌋₊ + 1 ≤ k := (le_max_left _ _).trans hk
    have hk2 : ⌊m₀⌋₊ + 1 ≤ k := (le_max_right _ _).trans hk
    have hltH : H < (k : ℝ) := (le_max_left H 0).trans_lt <|
      (Nat.lt_floor_add_one (max H 0)).trans_le (by exact_mod_cast hk1)
    have hltm : m₀ < (k : ℝ) := (Nat.lt_floor_add_one m₀).trans_le (by exact_mod_cast hk2)
    have hft0 : steinerCubeSliceCount n K k = 0 :=
      steinerCubeSliceCount_eq_zero_of_gt_half_sSup hK.isCompact hK.convex hltH
    have hf0 : steinerSliceCount n K k = 0 := by
      have := steinerSliceCount_le_steinerCubeSliceCount hK.isBounded (k : ℝ); omega
    exact ⟨hf0, hft0, discreteAffineModel_eq_zero_of_gt n K hltm⟩
  have hpt : ∀ k : ℕ,
      (k : ℝ) ^ (q - 1) * ((steinerSliceCount n K k : ℝ) - discreteAffineModel n K m₀ k) ≤
        r₀ ^ (q - p) * ((k : ℝ) ^ (p - 1) *
          ((steinerCubeSliceCount n K k : ℝ) - discreteAffineModel n K m₀ k)) := fun k ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [Nat.cast_zero, Real.zero_rpow (by linarith), zero_mul]
      have h0_le : discreteAffineModel n K m₀ 0 ≤ (steinerCubeSliceCount n K 0 : ℝ) := by
        rw [discreteAffineModel_zero n K hm₀_pos.le]
        exact Nat.cast_le.mpr <| by
          simpa [steinerSliceCount_zero] using
            steinerSliceCount_le_steinerCubeSliceCount hK.isBounded 0
      exact mul_nonneg (Real.rpow_nonneg hr₀_pos.le _)
        (mul_nonneg (Real.rpow_nonneg le_rfl _) (sub_nonneg.mpr h0_le))
    · have hk_rpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
      have hsplit : (k : ℝ) ^ (q - 1) = (k : ℝ) ^ (q - p) * (k : ℝ) ^ (p - 1) := by
        rw [← Real.rpow_add hk_rpos]; congr 1; ring
      have hf_le_ft : (steinerSliceCount n K k : ℝ) ≤ (steinerCubeSliceCount n K k : ℝ) :=
        Nat.cast_le.mpr (steinerSliceCount_le_steinerCubeSliceCount hK.isBounded (k : ℝ))
      by_cases hkr : (k : ℝ) < r₀
      · have hg_le : discreteAffineModel n K m₀ k ≤ (steinerCubeSliceCount n K k : ℝ) :=
          hr₀_lt k hkr
        have hstep1 : (k : ℝ) ^ (q - 1) *
            ((steinerSliceCount n K k : ℝ) - discreteAffineModel n K m₀ k) ≤
            (k : ℝ) ^ (q - 1) *
              ((steinerCubeSliceCount n K k : ℝ) - discreteAffineModel n K m₀ k) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right hf_le_ft _)
            (Real.rpow_nonneg hk_rpos.le _)
        have hpow_le : (k : ℝ) ^ (q - p) ≤ r₀ ^ (q - p) :=
          Real.rpow_le_rpow hk_rpos.le hkr.le (sub_nonneg.mpr hpq.le)
        calc (k : ℝ) ^ (q - 1) * ((steinerSliceCount n K k : ℝ) - discreteAffineModel n K m₀ k)
            ≤ (k : ℝ) ^ (q - 1) *
                ((steinerCubeSliceCount n K k : ℝ) - discreteAffineModel n K m₀ k) := hstep1
          _ = (k : ℝ) ^ (q - p) * ((k : ℝ) ^ (p - 1) *
                ((steinerCubeSliceCount n K k : ℝ) - discreteAffineModel n K m₀ k)) := by
              rw [hsplit, mul_assoc]
          _ ≤ r₀ ^ (q - p) * ((k : ℝ) ^ (p - 1) *
                ((steinerCubeSliceCount n K k : ℝ) - discreteAffineModel n K m₀ k)) :=
              mul_le_mul_of_nonneg_right hpow_le
                (mul_nonneg (Real.rpow_nonneg hk_rpos.le _) (sub_nonneg.mpr hg_le))
      · push Not at hkr
        have hf_le_g : (steinerSliceCount n K k : ℝ) ≤ discreteAffineModel n K m₀ k :=
          hr₀_ge k hkr
        have hpow_ge : r₀ ^ (q - p) ≤ (k : ℝ) ^ (q - p) :=
          Real.rpow_le_rpow hr₀_pos.le hkr (sub_nonneg.mpr hpq.le)
        have hnonpos : (k : ℝ) ^ (p - 1) *
            ((steinerSliceCount n K k : ℝ) - discreteAffineModel n K m₀ k) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hk_rpos.le _) (sub_nonpos.mpr hf_le_g)
        have hstep1 : (k : ℝ) ^ (q - p) * ((k : ℝ) ^ (p - 1) *
            ((steinerSliceCount n K k : ℝ) - discreteAffineModel n K m₀ k)) ≤
            r₀ ^ (q - p) * ((k : ℝ) ^ (p - 1) *
              ((steinerSliceCount n K k : ℝ) - discreteAffineModel n K m₀ k)) := by
          have := mul_le_mul_of_nonpos_right hpow_ge hnonpos; exact this
        have hstep2 : r₀ ^ (q - p) * ((k : ℝ) ^ (p - 1) *
            ((steinerSliceCount n K k : ℝ) - discreteAffineModel n K m₀ k)) ≤
            r₀ ^ (q - p) * ((k : ℝ) ^ (p - 1) *
              ((steinerCubeSliceCount n K k : ℝ) - discreteAffineModel n K m₀ k)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (sub_le_sub_right hf_le_ft _)
              (Real.rpow_nonneg hk_rpos.le _))
            (Real.rpow_nonneg hr₀_pos.le _)
        calc (k : ℝ) ^ (q - 1) * ((steinerSliceCount n K k : ℝ) - discreteAffineModel n K m₀ k)
            = (k : ℝ) ^ (q - p) * ((k : ℝ) ^ (p - 1) *
                ((steinerSliceCount n K k : ℝ) - discreteAffineModel n K m₀ k)) := by
              rw [hsplit, mul_assoc]
          _ ≤ _ := hstep1.trans hstep2
  have hsum_p_eq : ∑ k ∈ Finset.range N, (k : ℝ) ^ (p - 1) * (steinerCubeSliceCount n K k : ℝ) =
      ∑ k ∈ Finset.range N, (k : ℝ) ^ (p - 1) * discreteAffineModel n K m₀ k := by
    have h1 : ∑' k : ℕ, p * (k : ℝ) ^ (p - 1) * (steinerCubeSliceCount n K k : ℝ) =
        ∑' k : ℕ, p * (k : ℝ) ^ (p - 1) * discreteAffineModel n K m₀ k := by
      rw [tsum_rpow_mul_discreteAffineModel n K hm₀_pos p, hm₀_eq, inv_mul_eq_div,
        div_mul_cancel₀ _ hG_pos.ne']
    rw [tsum_eq_sum (s := Finset.range N) fun k hk ↦ by
        rw [(hcutoff k (Nat.le_of_not_lt (Finset.mem_range.not.mp hk))).2.1, Nat.cast_zero,
          mul_zero],
      tsum_eq_sum (s := Finset.range N) fun k hk ↦ by
        rw [(hcutoff k (Nat.le_of_not_lt (Finset.mem_range.not.mp hk))).2.2, mul_zero]] at h1
    have h2 : p * ∑ k ∈ Finset.range N, (k : ℝ) ^ (p - 1) * (steinerCubeSliceCount n K k : ℝ) =
        p * ∑ k ∈ Finset.range N, (k : ℝ) ^ (p - 1) * discreteAffineModel n K m₀ k := by
      simpa only [Finset.mul_sum, mul_assoc] using h1
    exact mul_left_cancel₀ hp_pos.ne' h2
  have hsum_q_le : ∑' k : ℕ, q * (k : ℝ) ^ (q - 1) * (steinerSliceCount n K k : ℝ) ≤
      ∑' k : ℕ, q * (k : ℝ) ^ (q - 1) * discreteAffineModel n K m₀ k := by
    rw [tsum_eq_sum (s := Finset.range N) fun k hk ↦ by
        rw [(hcutoff k (Nat.le_of_not_lt (Finset.mem_range.not.mp hk))).1, Nat.cast_zero,
          mul_zero],
      tsum_eq_sum (s := Finset.range N) fun k hk ↦ by
        rw [(hcutoff k (Nat.le_of_not_lt (Finset.mem_range.not.mp hk))).2.2, mul_zero]]
    have hdiff := Finset.sum_le_sum (s := Finset.range N) fun k _ ↦ hpt k
    rw [← Finset.mul_sum] at hdiff
    have hzero : ∑ k ∈ Finset.range N, (k : ℝ) ^ (p - 1) *
        ((steinerCubeSliceCount n K k : ℝ) - discreteAffineModel n K m₀ k) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hsum_p_eq, sub_self]
    rw [hzero, mul_zero] at hdiff
    have hle : ∑ k ∈ Finset.range N, (k : ℝ) ^ (q - 1) * (steinerSliceCount n K k : ℝ) ≤
        ∑ k ∈ Finset.range N, (k : ℝ) ^ (q - 1) * discreteAffineModel n K m₀ k := by
      simp_rw [mul_sub, Finset.sum_sub_distrib] at hdiff; linarith
    have := mul_le_mul_of_nonneg_left hle hq_pos.le
    simpa only [Finset.mul_sum, mul_assoc] using this
  have hlhs_nn : 0 ≤ (discreteBetaSum n m₀ q)⁻¹ / G *
      ∑' k : ℕ, q * (k : ℝ) ^ (q - 1) * (steinerSliceCount n K k : ℝ) :=
    mul_nonneg (div_nonneg (inv_nonneg.mpr hBq_pos.le) hG_pos.le)
      (tsum_nonneg fun k ↦ mul_nonneg (mul_nonneg hq_pos.le
        (Real.rpow_nonneg (Nat.cast_nonneg k) _)) (Nat.cast_nonneg _))
  have hmid : ((discreteBetaSum n m₀ q)⁻¹ / G *
      ∑' k : ℕ, q * (k : ℝ) ^ (q - 1) * discreteAffineModel n K m₀ k) ^ (1 / q) = m₀ := by
    rw [tsum_rpow_mul_discreteAffineModel n K hm₀_pos q]
    have hsimp : (discreteBetaSum n m₀ q)⁻¹ / G *
        (m₀ ^ q * discreteBetaSum n m₀ q * G) = m₀ ^ q := by
      field_simp [hBq_pos.ne', hG_pos.ne']
    rw [hsimp, ← Real.rpow_mul hm₀_pos.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
  have hrhs : ((discreteBetaSum n m₀ p)⁻¹ / G *
      ∑' k : ℕ, p * (k : ℝ) ^ (p - 1) * (steinerCubeSliceCount n K k : ℝ)) ^ (1 / p) = m₀ := by
    have hsimp : (discreteBetaSum n m₀ p)⁻¹ / G *
        ∑' k : ℕ, p * (k : ℝ) ^ (p - 1) * (steinerCubeSliceCount n K k : ℝ) = m₀ ^ p := by
      calc (discreteBetaSum n m₀ p)⁻¹ / G *
            ∑' k : ℕ, p * (k : ℝ) ^ (p - 1) * (steinerCubeSliceCount n K k : ℝ)
          = (discreteBetaSum n m₀ p)⁻¹ *
              (G⁻¹ * ∑' k : ℕ, p * (k : ℝ) ^ (p - 1) * (steinerCubeSliceCount n K k : ℝ)) := by
            ring
        _ = (discreteBetaSum n m₀ p)⁻¹ * (m₀ ^ p * discreteBetaSum n m₀ p) := by rw [← hm₀_eq]
        _ = m₀ ^ p := by field_simp [hBp_pos.ne']
    rw [hsimp, ← Real.rpow_mul hm₀_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  calc ((discreteBetaSum n m₀ q)⁻¹ / G *
          ∑' k : ℕ, q * (k : ℝ) ^ (q - 1) * (steinerSliceCount n K k : ℝ)) ^ (1 / q)
      ≤ ((discreteBetaSum n m₀ q)⁻¹ / G *
          ∑' k : ℕ, q * (k : ℝ) ^ (q - 1) * discreteAffineModel n K m₀ k) ^ (1 / q) :=
        Real.rpow_le_rpow hlhs_nn
          (mul_le_mul_of_nonneg_left hsum_q_le
            (div_nonneg (inv_nonneg.mpr hBq_pos.le) hG_pos.le))
          (by positivity)
    _ = m₀ := hmid
    _ = _ := hrhs.symm

end CompletelyDiscreteBerwald

/-! ### 4. Symmetry Identities, `rmk:RemarkM=0`, & Theorem `thm:PurelyDiscreteZhang` -/

section PurelyDiscreteZhang

variable {n : ℕ} [NeZero n] {K : Set (EuclideanSpace ℝ (Fin n))}

private theorem sum_Icc_neg_even {ψ : ℤ → ℝ} (hψ : ∀ k : ℤ, ψ (-k) = ψ k) (N : ℕ) :
    (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ψ k) + ψ 0 =
      2 * ∑ m ∈ Finset.range (N + 1), ψ (m : ℤ) := by
  induction N with
  | zero => simp; ring
  | succ N ih =>
    have hsplit : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert (-((N + 1 : ℕ) : ℤ))
          (insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : ((N + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    have hnot2 : -((N + 1 : ℕ) : ℤ) ∉
        insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot2, Finset.sum_insert hnot1, hψ ((N + 1 : ℕ) : ℤ),
      Finset.sum_range_succ]
    linarith

private theorem sum_lattice_lastInt_eq_sum_slices {A : Set (EuclideanSpace ℝ (Fin n))}
    (hAb : Bornology.IsBounded A) {N : ℕ}
    (hN : ∀ w : Fin n → ℤ, intVecToEuclidean n w ∈ A → |(lastInt n w : ℤ)| ≤ (N : ℤ))
    (φ : ℤ → ℝ) :
    ∑ w ∈ (finite_preimage_intVecToEuclidean_of_isBounded hAb).toFinset, φ (lastInt n w) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        φ k * (latticePointCount (n - 1) (steinerSlice n A (k : ℝ)) : ℝ) := by
  have hfinA := finite_preimage_intVecToEuclidean_of_isBounded hAb
  have hmaps : ∀ w ∈ hfinA.toFinset, lastInt n w ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) :=
    fun w hw ↦ Finset.mem_Icc.mpr (abs_le.mp (hN w (mem_preimage.mp (hfinA.mem_toFinset.mp hw))))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst : ∑ w ∈ hfinA.toFinset with lastInt n w = k, φ (lastInt n w) =
      ∑ _w ∈ hfinA.toFinset with lastInt n _w = k, φ k :=
    Finset.sum_congr rfl fun w hw ↦ by rw [(Finset.mem_filter.mp hw).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hfinS := finite_preimage_intVecToEuclidean_of_isBounded (isBounded_steinerSlice hAb (k : ℝ))
  rw [latticePointCount_def, Set.ncard_eq_toFinset_card _ hfinS]
  congr 1
  refine Finset.card_bij (fun w _ ↦ initInt n w) (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_)
    (fun z hz ↦ ?_)
  · obtain ⟨hwA, hwk⟩ := Finset.mem_filter.mp hw
    rw [Set.Finite.mem_toFinset, mem_preimage, mem_steinerSlice_iff, ← intVecToEuclidean_snocInt,
      ← hwk, snocInt_initInt_lastInt]
    exact mem_preimage.mp (hfinA.mem_toFinset.mp hwA)
  · have h1 := (Finset.mem_filter.mp hw₁).2
    have h2 := (Finset.mem_filter.mp hw₂).2
    rw [← snocInt_initInt_lastInt n w₁, ← snocInt_initInt_lastInt n w₂, heq, h1, h2]
  · refine ⟨snocInt n z k, Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ?_,
      lastInt_snocInt n z k⟩, initInt_snocInt n z k⟩
    rw [mem_preimage, intVecToEuclidean_snocInt]
    exact mem_steinerSlice_iff.mp (mem_preimage.mp (hfinS.mem_toFinset.mp hz))

private theorem steinerSlice_steinerSymm_neg (hKc : IsCompact K) (hKconv : Convex ℝ K) (r : ℝ) :
    steinerSlice n (steinerSymm n K) (-r) = steinerSlice n (steinerSymm n K) r := by
  rw [steinerSlice_steinerSymm_eq_superlevel hKc hKconv (-r),
    steinerSlice_steinerSymm_eq_superlevel hKc hKconv r]
  simp only [abs_neg]

/-- Horizontal-slice moment identity on `S_{e_n}(K)`:
`∑' k, k^n f(k) = (1/2) ∫_{S_{e_n}(K)} |⟪x, e_n⟫|^n dG_n(x)`. -/
theorem tsum_pow_mul_steinerSliceCount_eq_half_integral
    (hKc : IsCompact K) (hKconv : Convex ℝ K) :
    ∑' k : ℕ, (k : ℝ) ^ n * (steinerSliceCount n K k : ℝ) =
      (1 / 2 : ℝ) *
        ∫ x in steinerSymm n K, |⟪x, lastBasisVec n⟫_ℝ| ^ n ∂(latticeMeasure n) := by
  have hSb := isBounded_steinerSymm hKc.isBounded
  have hfinS := finite_preimage_intVecToEuclidean_of_isBounded hSb
  obtain ⟨R, _, hR⟩ := hSb.exists_pos_norm_lt
  set H := sSup ((fun y ↦ fiberLength n K y / 2) '' (projCoord n '' K))
  let N : ℕ := max (⌊R⌋₊ + 1) (⌊max H 0⌋₊ + 1)
  have hN : ∀ w : Fin n → ℤ, intVecToEuclidean n w ∈ steinerSymm n K →
      |(lastInt n w : ℤ)| ≤ (N : ℤ) := fun w hw ↦ by
    have hle := (PiLp.norm_apply_le (intVecToEuclidean n w) (lastIdx n)).trans (hR _ hw).le
    rw [intVecToEuclidean_apply, Real.norm_eq_abs] at hle
    have h1 : ((|(lastInt n w : ℤ)| : ℤ) : ℝ) ≤ (N : ℝ) := by
      rw [Int.cast_abs]; change |(w (lastIdx n) : ℝ)| ≤ (N : ℝ)
      exact hle.trans ((Nat.lt_floor_add_one R).le.trans
        (by exact_mod_cast le_max_left (⌊R⌋₊ + 1) (⌊max H 0⌋₊ + 1)))
    exact_mod_cast h1
  have hzero : ∀ k : ℕ, N + 1 ≤ k → steinerSliceCount n K k = 0 := fun k hk ↦ by
    have hltH : H < (k : ℝ) := (le_max_left H 0).trans_lt <|
      (Nat.lt_floor_add_one (max H 0)).trans_le <| by
        exact_mod_cast (le_max_right (⌊R⌋₊ + 1) (⌊max H 0⌋₊ + 1)).trans (by omega)
    have h0 := steinerCubeSliceCount_eq_zero_of_gt_half_sSup hKc hKconv hltH
    have hle := steinerSliceCount_le_steinerCubeSliceCount hKc.isBounded (k : ℝ)
    omega
  have hint_eq : ∫ x in steinerSymm n K, |⟪x, lastBasisVec n⟫_ℝ| ^ n ∂(latticeMeasure n) =
      ∑ w ∈ hfinS.toFinset, |(lastInt n w : ℝ)| ^ n := by
    rw [setIntegral_latticeMeasure_eq_sum hfinS]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [inner_lastBasisVec, intVecToEuclidean_apply]; rfl
  rw [hint_eq, sum_lattice_lastInt_eq_sum_slices hSb hN (fun k : ℤ ↦ |(k : ℝ)| ^ n)]
  let ψ : ℤ → ℝ := fun k ↦
    |(k : ℝ)| ^ n * (latticePointCount (n - 1) (steinerSlice n (steinerSymm n K) (k : ℝ)) : ℝ)
  have heven : ∀ k : ℤ, ψ (-k) = ψ k := fun k ↦ by
    dsimp only [ψ]
    rw [Int.cast_neg, abs_neg, steinerSlice_steinerSymm_neg hKc hKconv]
  have hpair := sum_Icc_neg_even heven N
  have h0term : ψ 0 = 0 := by
    dsimp only [ψ]
    rw [Int.cast_zero, abs_zero, zero_pow (NeZero.ne n), zero_mul]
  rw [h0term, add_zero] at hpair
  change ∑' k : ℕ, (k : ℝ) ^ n * (steinerSliceCount n K k : ℝ) =
    (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ψ k
  rw [hpair, tsum_eq_sum (s := Finset.range (N + 1)) fun k hk ↦ by
    rw [hzero k (Nat.le_of_not_lt (Finset.mem_range.not.mp hk)), Nat.cast_zero, mul_zero]]
  have hcongr : ∑ m ∈ Finset.range (N + 1), ψ (m : ℤ) =
      ∑ k ∈ Finset.range (N + 1), (k : ℝ) ^ n * (steinerSliceCount n K k : ℝ) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [ψ]
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg m), steinerSliceCount_def]
  rw [hcongr]; ring

/-- Horizontal-slice sum identity on `S_{e_n}(K) + C_{n-1}`:
`∑' k, \tilde{f}(k) = (1/2) (G_n(S_{e_n}(K) + C_{n-1}) + G_{n-1}(P_{e_n^\perp}(K) + C_{n-1}))`. -/
theorem tsum_steinerCubeSliceCount_eq_half_add (hKc : IsCompact K) (hKconv : Convex ℝ K) :
    ∑' k : ℕ, (steinerCubeSliceCount n K k : ℝ) =
      (1 / 2 : ℝ) *
        ((latticePointCount n (steinerSymm n K + embeddedOpenCube n) : ℝ) +
          (latticePointCount (n - 1) (projCoord n '' K + openSymmUnitCube (n - 1)) : ℝ)) := by
  set S := steinerSymm n K + embeddedOpenCube n
  have hSb : Bornology.IsBounded S :=
    (isBounded_steinerSymm hKc.isBounded).add (isBounded_embeddedOpenCube n)
  have hfinS := finite_preimage_intVecToEuclidean_of_isBounded hSb
  obtain ⟨R, _, hR⟩ := hSb.exists_pos_norm_lt
  set H := sSup ((fun y ↦ fiberLength n K y / 2) '' (projCoord n '' K))
  let N : ℕ := max (⌊R⌋₊ + 1) (⌊max H 0⌋₊ + 1)
  have hN : ∀ w : Fin n → ℤ, intVecToEuclidean n w ∈ S →
      |(lastInt n w : ℤ)| ≤ (N : ℤ) := fun w hw ↦ by
    have hle := (PiLp.norm_apply_le (intVecToEuclidean n w) (lastIdx n)).trans (hR _ hw).le
    rw [intVecToEuclidean_apply, Real.norm_eq_abs] at hle
    have h1 : ((|(lastInt n w : ℤ)| : ℤ) : ℝ) ≤ (N : ℝ) := by
      rw [Int.cast_abs]; change |(w (lastIdx n) : ℝ)| ≤ (N : ℝ)
      exact hle.trans ((Nat.lt_floor_add_one R).le.trans
        (by exact_mod_cast le_max_left (⌊R⌋₊ + 1) (⌊max H 0⌋₊ + 1)))
    exact_mod_cast h1
  have hzero : ∀ k : ℕ, N + 1 ≤ k → steinerCubeSliceCount n K k = 0 := fun k hk ↦
    steinerCubeSliceCount_eq_zero_of_gt_half_sSup hKc hKconv <|
      (le_max_left H 0).trans_lt <| (Nat.lt_floor_add_one (max H 0)).trans_le <| by
        exact_mod_cast (le_max_right (⌊R⌋₊ + 1) (⌊max H 0⌋₊ + 1)).trans (by omega)
  have hcount_eq : (latticePointCount n S : ℝ) = ∑ _w ∈ hfinS.toFinset, (1 : ℝ) := by
    rw [latticePointCount_def, Set.ncard_eq_toFinset_card _ hfinS, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  have hfib := sum_lattice_lastInt_eq_sum_slices hSb hN (fun _ : ℤ ↦ (1 : ℝ))
  simp only [one_mul] at hfib
  let ψ : ℤ → ℝ := fun k ↦ (latticePointCount (n - 1) (steinerSlice n S (k : ℝ)) : ℝ)
  have heven : ∀ k : ℤ, ψ (-k) = ψ k := fun k ↦ by
    dsimp only [ψ, S]
    rw [Int.cast_neg, steinerSlice_steinerSymm_add_embeddedOpenCube,
      steinerSlice_steinerSymm_add_embeddedOpenCube, steinerSlice_steinerSymm_neg hKc hKconv]
  have hpair := sum_Icc_neg_even heven N
  have h0eq : ψ 0 =
      (latticePointCount (n - 1) (projCoord n '' K + openSymmUnitCube (n - 1)) : ℝ) := by
    dsimp only [ψ, S]
    rw [Int.cast_zero, steinerSlice_steinerSymm_add_embeddedOpenCube, steinerSlice_steinerSymm_zero]
  rw [h0eq] at hpair
  change ∑' k : ℕ, (steinerCubeSliceCount n K k : ℝ) =
    (1 / 2 : ℝ) * ((latticePointCount n S : ℝ) +
      (latticePointCount (n - 1) (projCoord n '' K + openSymmUnitCube (n - 1)) : ℝ))
  rw [hcount_eq, hfib]
  change ∑' k : ℕ, (steinerCubeSliceCount n K k : ℝ) =
    (1 / 2 : ℝ) * ((∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ψ k) +
      (latticePointCount (n - 1) (projCoord n '' K + openSymmUnitCube (n - 1)) : ℝ))
  rw [hpair, tsum_eq_sum (s := Finset.range (N + 1)) fun k hk ↦ by
    rw [hzero k (Nat.le_of_not_lt (Finset.mem_range.not.mp hk)), Nat.cast_zero]]
  have hcongr : ∑ m ∈ Finset.range (N + 1), ψ (m : ℤ) =
      ∑ k ∈ Finset.range (N + 1), (steinerCubeSliceCount n K k : ℝ) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [ψ]
    rw [Int.cast_natCast, steinerCubeSliceCount_def]
  rw [hcongr]; ring

/-- **Theorem `thm:PurelyDiscreteZhang`** (including Remark `rmk:RemarkM=0`): for every convex
body `K ⊆ ℝ^n` (`[NeZero n]`) with `0 ∈ P_{e_n^\perp}(K)` whose vertical lattice-point count on
`S_{e_n}(K)` is maximized at `0`, there exists `m₀ ≥ M` with `1 < m₀` satisfying the purely
discrete Zhang inequality. -/
theorem purely_discrete_zhang (hK : IsConvexBody K)
    (h0P : (0 : EuclideanSpace ℝ (Fin (n - 1))) ∈ projCoord n '' K)
    (hmax : ∀ z : Fin (n - 1) → ℤ, intVecToEuclidean (n - 1) z ∈ projCoord n '' K →
      fiberLatticeCount n (steinerSymm n K) (intVecToEuclidean (n - 1) z) ≤
        fiberLatticeCount n (steinerSymm n K) 0) :
    ∃ m₀ : ℝ, steinerMaxHeight n K ≤ m₀ ∧ 1 < m₀ ∧
      (((n + 1 : ℝ) * (discreteBetaSum n m₀ (n + 1))⁻¹ /
          (discreteBetaSum n m₀ 1)⁻¹ ^ (n + 1)) * (2 : ℝ) ^ n *
          ∫ x in steinerSymm n K, |⟪x, lastBasisVec n⟫_ℝ| ^ n ∂(latticeMeasure n)) ≤
        ((latticePointCount n (steinerSymm n K + embeddedOpenCube n) : ℝ) +
          (latticePointCount (n - 1) (projCoord n '' K + openSymmUnitCube (n - 1)) : ℝ)) ^
            (n + 1) /
          (latticePointCount (n - 1) (projCoord n '' K) : ℝ) ^ n := by
  have hM_eq : steinerMaxHeight n K = (steinerMaxIntHeight n K : ℝ) :=
    steinerMaxHeight_eq_natCast hK.isBounded h0P
  rcases Nat.eq_zero_or_pos (steinerMaxIntHeight n K) with hM0 | hMpos
  · refine ⟨2, by rw [hM_eq, hM0]; norm_num, by norm_num, ?_⟩
    have hint0 : ∫ x in steinerSymm n K, |⟪x, lastBasisVec n⟫_ℝ| ^ n ∂(latticeMeasure n) = 0 := by
      have hfinS := finite_preimage_intVecToEuclidean_of_isBounded
        (isBounded_steinerSymm hK.isBounded)
      rw [setIntegral_latticeMeasure_eq_sum hfinS]
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      have hwS : intVecToEuclidean n w ∈ steinerSymm n K :=
        mem_preimage.mp (hfinS.mem_toFinset.mp hw)
      have hle1 : w (lastIdx n) ≤ 0 := by
        simpa [hM0] using lastIdx_le_steinerMaxIntHeight hK.isBounded hwS
      have hnegS : intVecToEuclidean n (snocInt n (initInt n w) (-(lastInt n w))) ∈
          steinerSymm n K := by
        rw [mem_steinerSymm_iff_of_isCompact_convex hK.isCompact hK.convex] at hwS ⊢
        rw [projCoord_intVecToEuclidean, initInt_snocInt, intVecToEuclidean_apply,
          show snocInt n (initInt n w) (-(lastInt n w)) (lastIdx n) = -(w (lastIdx n)) from
            lastInt_snocInt n (initInt n w) (-(lastInt n w)),
          Int.cast_neg, abs_neg]
        simpa [projCoord_intVecToEuclidean, intVecToEuclidean_apply] using hwS
      have hle2 : -(w (lastIdx n)) ≤ 0 := by
        have := lastIdx_le_steinerMaxIntHeight hK.isBounded hnegS
        rw [show snocInt n (initInt n w) (-(lastInt n w)) (lastIdx n) = -(w (lastIdx n)) from
          lastInt_snocInt n _ _, hM0, Nat.cast_zero] at this
        exact this
      have hw0 : w (lastIdx n) = 0 := by omega
      rw [inner_lastBasisVec, intVecToEuclidean_apply, hw0, Int.cast_zero, abs_zero,
        zero_pow (NeZero.ne n)]
    rw [hint0, mul_zero]
    positivity
  · have hM1 : 1 ≤ steinerMaxHeight n K := by rw [hM_eq]; exact_mod_cast hMpos
    obtain ⟨m₀, hm₀_ge, hm₀_gt1, hm₀_eq⟩ := exists_m0 hK h0P hmax hM1 le_rfl
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have hq_gt : (1 : ℝ) < (n : ℝ) + 1 := by linarith
    have hber := completely_discrete_berwald hK h0P hM1 le_rfl hq_gt hm₀_ge hm₀_gt1 hm₀_eq
    set G := (latticePointCount (n - 1) (projCoord n '' K) : ℝ)
    have hG_pos : 0 < G := Nat.cast_pos.mpr
      (steinerSymm_inter_int_nonempty_and_fiberLatticeCount_pos_of_zero_mem_projCoord
        hK.isBounded h0P).2.2.1
    have hB1_pos : 0 < discreteBetaSum n m₀ 1 := discreteBetaSum_pos n hm₀_gt1 le_rfl
    have hBq_pos : 0 < discreteBetaSum n m₀ (n + 1) := discreteBetaSum_pos n hm₀_gt1 hq_gt.le
    have hsum_f : ∑' k : ℕ, ((n : ℝ) + 1) * (k : ℝ) ^ (((n : ℝ) + 1) - 1) *
        (steinerSliceCount n K k : ℝ) =
        ((n : ℝ) + 1) * ((1 / 2 : ℝ) *
          ∫ x in steinerSymm n K, |⟪x, lastBasisVec n⟫_ℝ| ^ n ∂(latticeMeasure n)) := by
      have h1 : ∀ k : ℕ, ((n : ℝ) + 1) * (k : ℝ) ^ (((n : ℝ) + 1) - 1) *
          (steinerSliceCount n K k : ℝ) =
          ((n : ℝ) + 1) * ((k : ℝ) ^ n * (steinerSliceCount n K k : ℝ)) := fun k ↦ by
        rw [add_sub_cancel_right, Real.rpow_natCast, mul_assoc]
      simp_rw [h1, tsum_mul_left, tsum_pow_mul_steinerSliceCount_eq_half_integral hK.isCompact
        hK.convex]
    have hsum_ft : ∑' k : ℕ, (1 : ℝ) * (k : ℝ) ^ ((1 : ℝ) - 1) *
        (steinerCubeSliceCount n K k : ℝ) =
        (1 / 2 : ℝ) * ((latticePointCount n (steinerSymm n K + embeddedOpenCube n) : ℝ) +
          (latticePointCount (n - 1) (projCoord n '' K + openSymmUnitCube (n - 1)) : ℝ)) := by
      simp_rw [sub_self, Real.rpow_zero, mul_one, one_mul]
      exact tsum_steinerCubeSliceCount_eq_half_add hK.isCompact hK.convex
    rw [hsum_f, hsum_ft, div_one, Real.rpow_one] at hber
    set I := ∫ x in steinerSymm n K, |⟪x, lastBasisVec n⟫_ℝ| ^ n ∂(latticeMeasure n)
    set C := (latticePointCount n (steinerSymm n K + embeddedOpenCube n) : ℝ) +
      (latticePointCount (n - 1) (projCoord n '' K + openSymmUnitCube (n - 1)) : ℝ)
    have hI_nn : 0 ≤ I := setIntegral_nonneg (isCompact_steinerSymm hK.isCompact
      hK.convex).measurableSet fun _ _ ↦ pow_nonneg (abs_nonneg _) n
    have hlhs_nn : 0 ≤ (discreteBetaSum n m₀ (n + 1))⁻¹ / G * (((n : ℝ) + 1) * ((1 / 2 : ℝ) * I)) :=
      by positivity
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hlhs_nn _) hber (n + 1)
    rw [← Real.rpow_natCast _ (n + 1), ← Real.rpow_mul hlhs_nn,
      show 1 / ((n : ℝ) + 1) * ((n + 1 : ℕ) : ℝ) = 1 by
        push_cast; exact one_div_mul_cancel (by positivity), Real.rpow_one] at hpow
    refine ⟨m₀, hm₀_ge, hm₀_gt1, ?_⟩
    have hscale : 0 < G * (2 : ℝ) ^ (n + 1) / (discreteBetaSum n m₀ 1)⁻¹ ^ (n + 1) := by
      positivity
    have hmul := mul_le_mul_of_nonneg_left hpow hscale.le
    refine (le_of_eq ?_).trans (hmul.trans_eq ?_)
    · rw [pow_succ (2 : ℝ) n]
      field_simp [hG_pos.ne', hB1_pos.ne']
    · rw [mul_pow, div_pow, mul_pow, one_div, inv_pow, pow_succ G n]
      field_simp [hG_pos.ne', hB1_pos.ne']
      rw [← mul_pow (2 : ℝ) (1 / 2 : ℝ) (n + 1)]
      norm_num

end PurelyDiscreteZhang

/-! ### 5. Corollary `prop:FromPurelyDiscreteZhangDiscreteZhangToZhang` -/

section ContinuousLimit

variable {n : ℕ} [NeZero n] {K : Set (EuclideanSpace ℝ (Fin n))}

omit [NeZero n] in
private theorem projCoord_image_vadd (v : EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    projCoord n '' (v +ᵥ A) = projCoord n v +ᵥ (projCoord n '' A) := by
  ext y; simp only [mem_image, mem_vadd_set, vadd_eq_add]
  exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨projCoord n a, ⟨a, ha, rfl⟩, by rw [← h, map_add]⟩,
    fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨v + a, ⟨a, ha, rfl⟩, by rw [← h, map_add]⟩⟩

private theorem steinerSymm_vadd (v : EuclideanSpace ℝ (Fin n)) (hKc : IsCompact K)
    (hKconv : Convex ℝ K) :
    steinerSymm n (v +ᵥ K) = embedHyperplane n (projCoord n v) +ᵥ steinerSymm n K := by
  ext x
  rw [mem_steinerSymm_iff_of_isCompact_convex (hKc.vadd v) (hKconv.vadd v),
    mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
    mem_steinerSymm_iff_of_isCompact_convex hKc hKconv,
    projCoord_image_vadd v K, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
    fiberLength_vadd v K (projCoord n x)]
  have hp : projCoord n (-embedHyperplane n (projCoord n v) + x) =
      -projCoord n v + projCoord n x := by
    rw [map_add, map_neg, projCoord_embedHyperplane]
  have hl : (-embedHyperplane n (projCoord n v) + x) (lastIdx n) = x (lastIdx n) := by
    rw [PiLp.add_apply, PiLp.neg_apply, embedHyperplane_apply_lastIdx, neg_zero, zero_add]
  rw [hp, hl, neg_add_eq_sub]

omit [NeZero n] in
private theorem volume_real_projCoord_vadd (v : EuclideanSpace ℝ (Fin n)) :
    volume.real (projCoord n '' (v +ᵥ K)) = volume.real (projCoord n '' K) := by
  rw [projCoord_image_vadd v K, measureReal_def, measure_vadd, ← measureReal_def]

private theorem integral_steinerSymm_vadd (v : EuclideanSpace ℝ (Fin n)) (hKc : IsCompact K)
    (hKconv : Convex ℝ K) :
    ∫ x in steinerSymm n (v +ᵥ K), |⟪x, lastBasisVec n⟫_ℝ| ^ n =
      ∫ x in steinerSymm n K, |⟪x, lastBasisVec n⟫_ℝ| ^ n := by
  rw [steinerSymm_vadd v hKc hKconv]
  have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin n) ↦
      embedHyperplane n (projCoord n v) + x) volume volume :=
    measurePreserving_add_left volume _
  have hemb : MeasurableEmbedding (fun x : EuclideanSpace ℝ (Fin n) ↦
      embedHyperplane n (projCoord n v) + x) := measurableEmbedding_addLeft _
  have hpre : (fun x ↦ embedHyperplane n (projCoord n v) + x) ⁻¹'
      (embedHyperplane n (projCoord n v) +ᵥ steinerSymm n K) = steinerSymm n K := by
    ext x; simp [mem_vadd_set_iff_neg_vadd_mem]
  rw [← hmp.setIntegral_preimage_emb hemb (fun x ↦ |⟪x, lastBasisVec n⟫_ℝ| ^ n)
    (embedHyperplane n (projCoord n v) +ᵥ steinerSymm n K), hpre]
  refine setIntegral_congr_fun (isCompact_steinerSymm hKc hKconv).measurableSet fun x _ ↦ ?_
  simp only [inner_lastBasisVec, PiLp.add_apply, embedHyperplane_apply_lastIdx, zero_add]

private theorem zhang_pre_integration_steiner_of_max_at_zero (hK : IsConvexBody K)
    (hmax_len : ∀ y, fiberLength n K y ≤ fiberLength n K 0) :
    ((Nat.choose (2 * n) n : ℝ) / (n : ℝ) ^ n) * (2 : ℝ) ^ n *
        ∫ x in steinerSymm n K, |⟪x, lastBasisVec n⟫_ℝ| ^ n ≤
      (volume.real K) ^ (n + 1) / (volume.real (projCoord n '' K)) ^ n := by
  have hlen0_pos : 0 < fiberLength n K 0 := by
    by_contra hle; push Not at hle
    have h0 : fiberLength n K 0 = 0 := le_antisymm hle (fiberLength_nonneg K 0)
    have hvol0 : volume.real K = 0 := by
      rw [← integral_fiberLength_eq_volumeReal hK.isCompact]
      refine setIntegral_eq_zero_of_forall_eq_zero fun y _ ↦
        le_antisymm ((hmax_len y).trans_eq h0) (fiberLength_nonneg K y)
    linarith [hK.volumeReal_pos]
  have h0P : (0 : EuclideanSpace ℝ (Fin (n - 1))) ∈ projCoord n '' K := by
    by_contra hnot; rw [fiberLength_eq_zero_of_notMem_projCoord hnot] at hlen0_pos
    exact lt_irrefl _ hlen0_pos
  have hex_lam : ∀ lam : ℝ, 0 < lam →
      ∃ m₀ : ℝ, steinerMaxHeight n (lam • K) ≤ m₀ ∧ 1 < m₀ ∧
        (((n + 1 : ℝ) * (discreteBetaSum n m₀ (n + 1))⁻¹ /
            (discreteBetaSum n m₀ 1)⁻¹ ^ (n + 1)) * (2 : ℝ) ^ n *
            ∫ x in steinerSymm n (lam • K), |⟪x, lastBasisVec n⟫_ℝ| ^ n ∂(latticeMeasure n)) ≤
          ((latticePointCount n (steinerSymm n (lam • K) + embeddedOpenCube n) : ℝ) +
            (latticePointCount (n - 1)
              (projCoord n '' (lam • K) + openSymmUnitCube (n - 1)) : ℝ)) ^ (n + 1) /
            (latticePointCount (n - 1) (projCoord n '' (lam • K)) : ℝ) ^ n := fun lam hlam ↦ by
    have hKlam : IsConvexBody (lam • K) := hK.smul hlam.ne'
    have h0Plam : (0 : EuclideanSpace ℝ (Fin (n - 1))) ∈ projCoord n '' (lam • K) := by
      rw [image_smul_set (projCoord n) lam K]; exact ⟨0, h0P, smul_zero lam⟩
    have hmax_lam : ∀ z : Fin (n - 1) → ℤ,
        intVecToEuclidean (n - 1) z ∈ projCoord n '' (lam • K) →
        fiberLatticeCount n (steinerSymm n (lam • K)) (intVecToEuclidean (n - 1) z) ≤
          fiberLatticeCount n (steinerSymm n (lam • K)) 0 := fun z hz ↦ by
      refine fiberLatticeCount_steinerSymm_mono hKlam.isCompact hKlam.convex hz h0Plam ?_
      have heq1 : fiberLength n (lam • K) (intVecToEuclidean (n - 1) z) =
          lam * fiberLength n K (lam⁻¹ • intVecToEuclidean (n - 1) z) := by
        simpa [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul] using
          fiberLength_smul_pos K hlam (lam⁻¹ • intVecToEuclidean (n - 1) z)
      have heq0 : fiberLength n (lam • K) 0 = lam * fiberLength n K 0 := by
        simpa [smul_zero] using fiberLength_smul_pos K hlam 0
      rw [heq1, heq0]
      exact mul_le_mul_of_nonneg_left (hmax_len _) hlam.le
    exact purely_discrete_zhang hKlam h0Plam hmax_lam
  classical
  let m0 : ℝ → ℝ := fun lam ↦ if h : 0 < lam then (hex_lam lam h).choose else 2
  have hm0_eq : ∀ lam (hlam : 0 < lam), m0 lam = (hex_lam lam hlam).choose := fun lam hlam ↦ by
    simp only [m0, hlam, ↓reduceDIte]
  have hm0_top : Tendsto m0 atTop atTop := by
    have hlin : Tendsto (fun lam : ℝ ↦ lam * (fiberLength n K 0 / 2) - 1) atTop atTop :=
      (tendsto_id.atTop_mul_const (half_pos hlen0_pos)).atTop_add tendsto_const_nhds
    refine tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨1, fun lam hlam ↦ ?_⟩) hlin
    have hlam0 : 0 < lam := zero_lt_one.trans_le hlam
    have hKlam : IsConvexBody (lam • K) := hK.smul hlam0.ne'
    have h0Plam : (0 : EuclideanSpace ℝ (Fin (n - 1))) ∈ projCoord n '' (lam • K) := by
      rw [image_smul_set (projCoord n) lam K]; exact ⟨0, h0P, smul_zero lam⟩
    have hmax_lam : ∀ z : Fin (n - 1) → ℤ,
        intVecToEuclidean (n - 1) z ∈ projCoord n '' (lam • K) →
        fiberLatticeCount n (steinerSymm n (lam • K)) (intVecToEuclidean (n - 1) z) ≤
          fiberLatticeCount n (steinerSymm n (lam • K)) 0 := fun z hz ↦ by
      refine fiberLatticeCount_steinerSymm_mono hKlam.isCompact hKlam.convex hz h0Plam ?_
      have heq1 : fiberLength n (lam • K) (intVecToEuclidean (n - 1) z) =
          lam * fiberLength n K (lam⁻¹ • intVecToEuclidean (n - 1) z) := by
        simpa [smul_smul, mul_inv_cancel₀ hlam0.ne', one_smul] using
          fiberLength_smul_pos K hlam0 (lam⁻¹ • intVecToEuclidean (n - 1) z)
      have heq0 : fiberLength n (lam • K) 0 = lam * fiberLength n K 0 := by
        simpa [smul_zero] using fiberLength_smul_pos K hlam0 0
      rw [heq1, heq0]; exact mul_le_mul_of_nonneg_left (hmax_len _) hlam0.le
    have hM_eq : steinerMaxHeight n (lam • K) =
        (⌊lam * (fiberLength n K 0 / 2)⌋₊ : ℝ) := by
      rw [steinerMaxHeight_eq_natCast hKlam.isBounded h0Plam,
        steinerMaxIntHeight_eq_floor_half_fiberLength_zero hKlam.isCompact hKlam.convex h0Plam
          hmax_lam]
      have heq0 : fiberLength n (lam • K) 0 = lam * fiberLength n K 0 := by
        simpa [smul_zero] using fiberLength_smul_pos K hlam0 0
      rw [heq0, mul_div_assoc]
    have hge : steinerMaxHeight n (lam • K) ≤ m0 lam := by
      rw [hm0_eq lam hlam0]; exact (hex_lam lam hlam0).choose_spec.1
    rw [hM_eq] at hge
    linarith [Nat.lt_floor_add_one (lam * (fiberLength n K 0 / 2))]
  have hn1 : 1 ≤ n := NeZero.one_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hSbody : IsConvexBody (steinerSymm n K) := isConvexBody_steinerSymm hK
  have hPbody : IsConvexBody (projCoord n '' K) := isConvexBody_projCoord hK
  have hcoeff_lim : Tendsto (fun lam : ℝ ↦
      ((n + 1 : ℝ) * (discreteBetaSum n (m0 lam) (n + 1))⁻¹ /
        (discreteBetaSum n (m0 lam) 1)⁻¹ ^ (n + 1)) * (2 : ℝ) ^ n) atTop
      (𝓝 (((Nat.choose (2 * n) n : ℝ) / (n : ℝ) ^ n) * (2 : ℝ) ^ n)) := by
    have hBq := (tendsto_discreteBetaSum n (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1)).comp hm0_top
    have hB1 := (tendsto_discreteBetaSum n (le_rfl : (1 : ℝ) ≤ 1)).comp hm0_top
    have hBq_inv := hBq.inv₀ (inv_ne_zero (realBinom_pos (n - 1) (by linarith)).ne')
    have hB1_inv := hB1.inv₀ (inv_ne_zero (realBinom_pos (n - 1) (by linarith)).ne')
    rw [inv_inv, realBinom_sub_one_add_one hn1] at hBq_inv
    rw [inv_inv, realBinom_one, Nat.cast_sub hn1, Nat.cast_one, sub_add_cancel] at hB1_inv
    have hratio := (((tendsto_const_nhds (x := (n + 1 : ℝ))).mul hBq_inv).div (hB1_inv.pow (n + 1))
      (pow_ne_zero (n + 1) hn_pos.ne')).mul (tendsto_const_nhds (x := (2 : ℝ) ^ n))
    have hconst : (n + 1 : ℝ) * (Nat.choose (2 * n) (n - 1) : ℝ) / (n : ℝ) ^ (n + 1) =
        (Nat.choose (2 * n) n : ℝ) / (n : ℝ) ^ n := by
      have hch := inv_mul_choose_two_mul_sub_one hn1
      rw [pow_succ]
      calc (n + 1 : ℝ) * (Nat.choose (2 * n) (n - 1) : ℝ) / ((n : ℝ) ^ n * (n : ℝ))
          = (n + 1 : ℝ) * ((n : ℝ)⁻¹ * (Nat.choose (2 * n) (n - 1) : ℝ)) / (n : ℝ) ^ n := by
            field_simp [hn_pos.ne']
        _ = (n + 1 : ℝ) * (((n : ℝ) + 1)⁻¹ * (Nat.choose (2 * n) n : ℝ)) / (n : ℝ) ^ n := by
            rw [hch]
        _ = (Nat.choose (2 * n) n : ℝ) / (n : ℝ) ^ n := by
            field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]
    rw [hconst] at hratio
    exact hratio.congr fun _ ↦ rfl
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ |⟪x, lastBasisVec n⟫_ℝ| ^ n
  have hg_cont : Continuous g :=
    (continuous_abs.comp (Continuous.inner continuous_id continuous_const)).pow n
  have hint_lim := tendsto_integral_latticeMeasure_smul_div_rpow hSbody.isBounded
    (hSbody.convex.addHaar_frontier volume) hg_cont.continuousOn
  have hlhs_lim : Tendsto (fun lam : ℝ ↦
      (((n + 1 : ℝ) * (discreteBetaSum n (m0 lam) (n + 1))⁻¹ /
          (discreteBetaSum n (m0 lam) 1)⁻¹ ^ (n + 1)) * (2 : ℝ) ^ n *
          ∫ x in steinerSymm n (lam • K), |⟪x, lastBasisVec n⟫_ℝ| ^ n ∂(latticeMeasure n)) /
        lam ^ (2 * n)) atTop
      (𝓝 (((Nat.choose (2 * n) n : ℝ) / (n : ℝ) ^ n) * (2 : ℝ) ^ n *
        ∫ x in steinerSymm n K, |⟪x, lastBasisVec n⟫_ℝ| ^ n)) := by
    refine (hcoeff_lim.mul hint_lim).congr' (eventually_atTop.mpr ⟨1, fun lam hlam ↦ ?_⟩)
    have hlam0 : 0 < lam := zero_lt_one.trans_le hlam
    dsimp only [g]
    rw [steinerSymm_smul_nonneg K hlam0.le]
    have hscale : ∫ x in lam • steinerSymm n K,
        |⟪lam⁻¹ • x, lastBasisVec n⟫_ℝ| ^ n ∂(latticeMeasure n) =
        (lam ^ n)⁻¹ *
          ∫ x in lam • steinerSymm n K, |⟪x, lastBasisVec n⟫_ℝ| ^ n ∂(latticeMeasure n) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (hSbody.smul hlam0.ne').measurableSet fun x _ ↦ ?_
      rw [real_inner_smul_left, abs_mul, abs_of_pos (inv_pos.mpr hlam0), mul_pow, inv_pow]
    rw [hscale, show lam ^ (2 * n) = lam ^ n * lam ^ n by rw [two_mul, pow_add]]
    field_simp [hlam0.ne']
  have hnum1 : Tendsto (fun lam : ℝ ↦
      (latticePointCount n (lam • steinerSymm n K + embeddedOpenCube n) : ℝ) / lam ^ n)
      atTop (𝓝 (volume.real K)) := by
    rw [← volume_real_steinerSymm hK.isCompact hK.convex]
    exact tendsto_latticePointCount_smul_add_div_rpow hSbody.isBounded
      (hSbody.convex.addHaar_frontier volume) (isBounded_embeddedOpenCube n)
      (zero_mem_embeddedOpenCube n)
  have hnum2 : Tendsto (fun lam : ℝ ↦
      lam⁻¹ * ((latticePointCount (n - 1)
        (lam • (projCoord n '' K) + openSymmUnitCube (n - 1)) : ℝ) / lam ^ (n - 1)))
      atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.mul (tendsto_latticePointCount_smul_add_div_rpow
      hPbody.isBounded (hPbody.convex.addHaar_frontier volume)
      (isBounded_openSymmUnitCube (n - 1)) (zero_mem_openSymmUnitCube (n - 1)))
  have hden : Tendsto (fun lam : ℝ ↦
      (latticePointCount (n - 1) (lam • (projCoord n '' K)) : ℝ) / lam ^ (n - 1))
      atTop (𝓝 (volume.real (projCoord n '' K))) :=
    tendsto_latticePointCount_smul_div_rpow_of_convex hPbody.convex hPbody.isBounded
  have hrhs_lim : Tendsto (fun lam : ℝ ↦
      (((latticePointCount n (steinerSymm n (lam • K) + embeddedOpenCube n) : ℝ) +
          (latticePointCount (n - 1)
            (projCoord n '' (lam • K) + openSymmUnitCube (n - 1)) : ℝ)) ^ (n + 1) /
          (latticePointCount (n - 1) (projCoord n '' (lam • K)) : ℝ) ^ n) /
        lam ^ (2 * n)) atTop
      (𝓝 ((volume.real K) ^ (n + 1) / (volume.real (projCoord n '' K)) ^ n)) := by
    have hcomb := ((hnum1.add hnum2).pow (n + 1)).div (hden.pow n)
      (pow_ne_zero n hPbody.volumeReal_pos.ne')
    rw [add_zero] at hcomb
    refine hcomb.congr' (eventually_atTop.mpr ⟨1, fun lam hlam ↦ ?_⟩)
    have hlam0 : 0 < lam := zero_lt_one.trans_le hlam
    change ((latticePointCount n (lam • steinerSymm n K + embeddedOpenCube n) : ℝ) / lam ^ n +
        lam⁻¹ * ((latticePointCount (n - 1)
          (lam • (projCoord n '' K) + openSymmUnitCube (n - 1)) : ℝ) / lam ^ (n - 1))) ^ (n + 1) /
        ((latticePointCount (n - 1) (lam • (projCoord n '' K)) : ℝ) / lam ^ (n - 1)) ^ n =
      (((latticePointCount n (steinerSymm n (lam • K) + embeddedOpenCube n) : ℝ) +
          (latticePointCount (n - 1)
            (projCoord n '' (lam • K) + openSymmUnitCube (n - 1)) : ℝ)) ^ (n + 1) /
          (latticePointCount (n - 1) (projCoord n '' (lam • K)) : ℝ) ^ n) /
        lam ^ (2 * n)
    rw [steinerSymm_smul_nonneg K hlam0.le, image_smul_set (projCoord n) lam K]
    have hpow_n : lam ^ (n - 1) * lam = lam ^ n := by
      conv_rhs => rw [← Nat.sub_add_cancel hn1, pow_succ]
    have h2n : lam ^ (2 * n) * (lam ^ (n - 1)) ^ n = (lam ^ n) ^ (n + 1) := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
      rw [Nat.succ_sub_one, Nat.succ_eq_add_one]; ring
    have hlam_ne : lam ≠ 0 := hlam0.ne'
    have hG_ne : (latticePointCount (n - 1) (lam • (projCoord n '' K)) : ℝ) ≠ 0 := by
      have hpos : 0 < latticePointCount (n - 1) (lam • (projCoord n '' K)) :=
        (latticePointCount_pos_iff (hPbody.isBounded.smul₀ lam)).mpr
          ⟨0, 0, h0P, by simp⟩
      exact (Nat.cast_pos.mpr hpos).ne'
    rw [show lam⁻¹ * ((latticePointCount (n - 1)
          (lam • (projCoord n '' K) + openSymmUnitCube (n - 1)) : ℝ) / lam ^ (n - 1)) =
        (latticePointCount (n - 1)
          (lam • (projCoord n '' K) + openSymmUnitCube (n - 1)) : ℝ) / lam ^ n by
      rw [← hpow_n]; field_simp [hlam_ne]]
    rw [← add_div, div_pow, div_pow]
    calc ((latticePointCount n (lam • steinerSymm n K + embeddedOpenCube n) : ℝ) +
            (latticePointCount (n - 1)
              (lam • (projCoord n '' K) + openSymmUnitCube (n - 1)) : ℝ)) ^ (n + 1) /
            (lam ^ n) ^ (n + 1) /
          ((latticePointCount (n - 1) (lam • (projCoord n '' K)) : ℝ) ^ n / (lam ^ (n - 1)) ^ n)
        = (((latticePointCount n (lam • steinerSymm n K + embeddedOpenCube n) : ℝ) +
              (latticePointCount (n - 1)
                (lam • (projCoord n '' K) + openSymmUnitCube (n - 1)) : ℝ)) ^ (n + 1) /
            (latticePointCount (n - 1) (lam • (projCoord n '' K)) : ℝ) ^ n) *
          ((lam ^ (n - 1)) ^ n / (lam ^ n) ^ (n + 1)) := by
          field_simp [hlam_ne, hG_ne]
      _ = _ := by rw [← h2n]; field_simp [hlam_ne, hG_ne]
  refine le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (eventually_atTop.mpr ⟨1, fun lam hlam ↦ ?_⟩)
  have hlam0 : 0 < lam := zero_lt_one.trans_le hlam
  exact div_le_div_of_nonneg_right
    (by rw [hm0_eq lam hlam0]; exact (hex_lam lam hlam0).choose_spec.2.2)
    (pow_nonneg hlam0.le (2 * n))

/-- **Corollary `prop:FromPurelyDiscreteZhangDiscreteZhangToZhang`**: independent derivation of
Theorem `thm:ZhangPreIntegration2` directly from `purely_discrete_zhang` by translating `K` so
that its maximum fiber length along `e_n` is attained at `0`, dilating by `λ → ∞`, and taking the
limit. -/
theorem zhang_pre_integration_steiner_of_purely_discrete (hK : IsConvexBody K) :
    ((Nat.choose (2 * n) n : ℝ) / (n : ℝ) ^ n) * (2 : ℝ) ^ n *
        ∫ x in steinerSymm n K, |⟪x, lastBasisVec n⟫_ℝ| ^ n ≤
      (volume.real K) ^ (n + 1) / (volume.real (projCoord n '' K)) ^ n := by
  obtain ⟨v, hv⟩ := exists_vadd_max_fiberLength_at_zero hK
  have h := zhang_pre_integration_steiner_of_max_at_zero (hK.vadd v) hv
  rwa [integral_steinerSymm_vadd v hK.isCompact hK.convex,
    volume_real_projCoord_vadd v, measureReal_def, measure_vadd, ← measureReal_def] at h

end ContinuousLimit

/-! ### 6. Concrete Non-Degenerate Intended-Domain Witness -/

section Witness

/-- Non-degenerate intended-domain witness in every dimension `n ≥ 1`: the symmetric unit cube
`[-1, 1]^n` jointly satisfies all hypotheses of `exists_m0`, `exists_crossing_discrete_berwald`,
`completely_discrete_berwald`, and `purely_discrete_zhang`, with `steinerMaxHeight n K = 1`. -/
theorem purelyDiscreteZhang_symmCube_witness (n : ℕ) [NeZero n] :
    let K := symmUnitCube n
    IsConvexBody K ∧ (0 : EuclideanSpace ℝ (Fin (n - 1))) ∈ projCoord n '' K ∧
      (∀ z : Fin (n - 1) → ℤ, intVecToEuclidean (n - 1) z ∈ projCoord n '' K →
        fiberLatticeCount n (steinerSymm n K) (intVecToEuclidean (n - 1) z) ≤
          fiberLatticeCount n (steinerSymm n K) 0) ∧
      1 ≤ steinerMaxHeight n K := by
  intro K
  have hKbody : IsConvexBody K := isConvexBody_symmUnitCube n
  have h0P : (0 : EuclideanSpace ℝ (Fin (n - 1))) ∈ projCoord n '' K :=
    ⟨0, zero_mem_symmUnitCube n, map_zero _⟩
  have hP : projCoord n '' K = symmUnitCube (n - 1) := by
    ext y
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ mem_symmUnitCube_iff.mpr fun i ↦ by
        rw [← hxy, projCoord_apply]; exact mem_symmUnitCube_iff.mp hx _,
      fun hy ↦ ⟨embedHyperplane n y, mem_symmUnitCube_iff.mpr fun j ↦ by
        rw [embedHyperplane_apply]; split_ifs with hj
        · exact mem_symmUnitCube_iff.mp hy ⟨j.1, hj⟩
        · simp, projCoord_embedHyperplane n y⟩⟩
  have hfib : ∀ y ∈ projCoord n '' K, fiberSlice n K y = Icc (-1 : ℝ) 1 := fun y hy ↦ by
    rw [hP] at hy; ext t
    rw [mem_fiberSlice_iff, mem_symmUnitCube_iff, Set.mem_Icc, ← abs_le]
    refine ⟨fun h ↦ by
        have hlast := h (lastIdx n)
        simpa [PiLp.add_apply, PiLp.smul_apply, embedHyperplane_apply_lastIdx,
          lastBasisVec_apply_lastIdx] using hlast,
      fun ht j ↦ ?_⟩
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, embedHyperplane_apply, lastBasisVec_apply]
    by_cases hj : j.1 < n - 1
    · have hne : j ≠ lastIdx n := fun h ↦ by rw [h, lastIdx_val] at hj; exact lt_irrefl _ hj
      simp [hj, hne, mem_symmUnitCube_iff.mp hy ⟨j.1, hj⟩]
    · have heq : j = lastIdx n := Fin.ext (by have := j.isLt; rw [lastIdx_val]; omega)
      simp [heq, ht]
  have hlen : ∀ y ∈ projCoord n '' K, fiberLength n K y = 2 := fun y hy ↦ by
    rw [fiberLength_def, hfib y hy, measureReal_def, Real.volume_Icc]; norm_num
  have hmax : ∀ z : Fin (n - 1) → ℤ, intVecToEuclidean (n - 1) z ∈ projCoord n '' K →
      fiberLatticeCount n (steinerSymm n K) (intVecToEuclidean (n - 1) z) ≤
        fiberLatticeCount n (steinerSymm n K) 0 := fun z hz ↦
    fiberLatticeCount_steinerSymm_mono hKbody.isCompact hKbody.convex hz h0P
      (by rw [hlen _ hz, hlen _ h0P])
  have hM : steinerMaxHeight n K = 1 := by
    rw [steinerMaxHeight_eq_natCast hKbody.isBounded h0P,
      steinerMaxIntHeight_eq_floor_half_fiberLength_zero hKbody.isCompact hKbody.convex h0P hmax,
      hlen 0 h0P]
    norm_num
  exact ⟨hKbody, h0P, hmax, by rw [hM]⟩

end Witness

end Papers.arxiv_2509_14986
