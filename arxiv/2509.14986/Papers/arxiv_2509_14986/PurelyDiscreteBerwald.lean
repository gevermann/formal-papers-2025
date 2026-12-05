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

public import Papers.arxiv_2509_14986.Preliminaries
public import PaperLib.Geometry.IsotropicConvex.Berwald.Basic

import PaperLib.Geometry.Convex.LatticeBrunnMinkowski.DiscreteBerwald
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Purely Discrete Berwald Preliminaries and Existence of `m_0(p)`

First half of Section 5 (`sec:AnotherDiscreteApproach`) together with Remark
`rmk:Condition0InProjection` and the Section 4 boundary characterization of zero-`μ` convex bodies
from Alonso-Gutiérrez, Lucas, and Martín Goñi (`arXiv:2509.14986`, v1), proved under standard Lean
axioms.

## Main declarations

- `discreteBetaSum`, `rpow_mul_discreteBetaSum`, `tendsto_discreteBetaSum`: the discrete beta sum
  `B_m(p)` and its asymptotic limit `B_x(p) → (realBinom (n - 1) p)⁻¹` as `x → ∞` (`lem:limit`).
- `fiberLatticeCount`, `projCoord_inter_int_nonempty_iff_steinerSymm`,
  `steinerSymm_inter_int_nonempty_and_fiberLatticeCount_pos_of_zero_mem_projCoord`: vertical fiber
  lattice counts and Remark `rmk:Condition0InProjection`.
- `mem_frontier_and_fiberSlice_eq_singleton_of_hybridMeasure_zero`: Section 4 boundary
  characterization when `μ(K) = 0`.
- `steinerSlice`, `steinerSliceCount`, `steinerCubeSliceCount`, `steinerMaxHeight`,
  `steinerMaxIntHeight`, `exists_planarHexagon_steinerMaxIntHeight_one_cubeSliceCount_pos`:
  horizontal slice enumerators `f`, `\tilde{f}`, maximum integer height `M`, and Remark
  `rmk:Supports` including the planar hexagon example.
- `exists_m0`: existence of `m_0(p) ≥ M` with `m_0(p) > 1` matching the `\tilde{f}` moment
  (`lem:Existencem0`, `rmk:m0(p)>1`) for every `[NeZero n]`.

## Source correspondence

Corresponds to `arXiv:2509.14986` (v1), `DiscreteZhangsInequality-Arxiv.tex`: `eq:DefinitionBm(p)`,
`rmk:Condition0InProjection`, Section 4 boundary remark, `eq:DefinitionfTilde`,
`eq:DefinitionfSinTilde`, `lem:limit`, `rmk:Supports`, `lem:Existencem0`, and `rmk:m0(p)>1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_14986

open Convex Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Pointwise Topology

/-! ### 1. The Discrete Beta Sum `B_m(p)` and Lemma `lem:limit` -/

section DiscreteBetaSum

/-- The discrete beta sum
`B_m(p) = ∑_{k=0}^{⌊m⌋} (p / m) (1 - k / m)^{n - 1} (k / m)^{p - 1}` (`eq:DefinitionBm(p)`),
with the convention `0 ^ 0 = 1`. -/
noncomputable def discreteBetaSum (n : ℕ) (m p : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (⌊m⌋₊ + 1),
    (p / m) * (1 - (k : ℝ) / m) ^ (n - 1) * ((k : ℝ) / m) ^ (p - 1)

theorem discreteBetaSum_def (n : ℕ) (m p : ℝ) :
    discreteBetaSum n m p =
      ∑ k ∈ Finset.range (⌊m⌋₊ + 1),
        (p / m) * (1 - (k : ℝ) / m) ^ (n - 1) * ((k : ℝ) / m) ^ (p - 1) := by
  rfl

/-- Rescaled identity `m ^ p * B_m(p) = ∑_{k=0}^{⌊m⌋} p (1 - k / m)^{n - 1} k^{p - 1}`
(`eq:Identityh_p`). -/
theorem rpow_mul_discreteBetaSum (n : ℕ) {m : ℝ} (hm : 0 < m) (p : ℝ) :
    m ^ p * discreteBetaSum n m p =
      ∑ k ∈ Finset.range (⌊m⌋₊ + 1),
        p * (1 - (k : ℝ) / m) ^ (n - 1) * (k : ℝ) ^ (p - 1) := by
  rw [discreteBetaSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.div_rpow (Nat.cast_nonneg k) hm.le]
  have hmp : m * m ^ (p - 1) = m ^ p := by
    calc m * m ^ (p - 1) = m ^ (1 : ℝ) * m ^ (p - 1) := by rw [Real.rpow_one]
      _ = m ^ p := by rw [← Real.rpow_add hm, add_sub_cancel]
  have hmp1_ne : m ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hm (p - 1)).ne'
  field_simp [hm.ne', hmp1_ne]
  rw [← hmp]; ring

/-- For `1 < p` and `m < 1`, `B_m(p) = 0`. -/
theorem discreteBetaSum_eq_zero_of_lt_one (n : ℕ) {m p : ℝ} (hp : 1 < p) (hm : m < 1) :
    discreteBetaSum n m p = 0 := by
  rw [discreteBetaSum_def, Nat.floor_eq_zero.mpr hm, Finset.range_one, Finset.sum_singleton]
  simp [Real.zero_rpow (sub_ne_zero.mpr hp.ne')]

/-- For `2 ≤ n`, `1 < p`, and `0 < m ≤ 1`, `B_m(p) = 0`. -/
theorem discreteBetaSum_eq_zero_of_le_one {n : ℕ} (hn : 2 ≤ n) {m p : ℝ} (hp : 1 < p)
    (hm0 : 0 < m) (hm1 : m ≤ 1) : discreteBetaSum n m p = 0 := by
  rcases eq_or_lt_of_le hm1 with rfl | hm
  · rw [discreteBetaSum_def, Nat.floor_one, Finset.sum_range_succ, Finset.range_one,
      Finset.sum_singleton]
    simp [Real.zero_rpow (sub_ne_zero.mpr hp.ne'), zero_pow (show n - 1 ≠ 0 by omega)]
  · exact discreteBetaSum_eq_zero_of_lt_one n hp hm

/-- For `0 < m < 1`, `B_m(1) = 1 / m`. -/
theorem discreteBetaSum_one_of_lt_one (n : ℕ) {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    discreteBetaSum n m 1 = 1 / m := by
  have h := rpow_mul_discreteBetaSum n hm0 1
  rw [Real.rpow_one, Nat.floor_eq_zero.mpr hm1, Finset.range_one, Finset.sum_singleton] at h
  simp only [Nat.cast_zero, zero_div, sub_zero, one_pow, sub_self, Real.rpow_zero, mul_one] at h
  exact (eq_div_iff hm0.ne').mpr (by linarith)

/-- For `2 ≤ n` and `0 < m ≤ 1`, `B_m(1) = 1 / m`. -/
theorem discreteBetaSum_one_of_le_one {n : ℕ} (hn : 2 ≤ n) {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) :
    discreteBetaSum n m 1 = 1 / m := by
  rcases eq_or_lt_of_le hm1 with rfl | hm
  · rw [discreteBetaSum_def, Nat.floor_one, Finset.sum_range_succ, Finset.range_one,
      Finset.sum_singleton]
    simp [zero_pow (show n - 1 ≠ 0 by omega)]
  · exact discreteBetaSum_one_of_lt_one n hm0 hm

private theorem discreteBetaSum_term_nonneg (n : ℕ) {m p : ℝ} (hm : 0 < m) (hp : 1 ≤ p)
    {k : ℕ} (hk : k ∈ Finset.range (⌊m⌋₊ + 1)) :
    0 ≤ (p / m) * (1 - (k : ℝ) / m) ^ (n - 1) * ((k : ℝ) / m) ^ (p - 1) := by
  have hkm : (k : ℝ) ≤ m :=
    (Nat.le_floor_iff hm.le).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  exact mul_nonneg (mul_nonneg (div_nonneg (by linarith) hm.le)
    (pow_nonneg (sub_nonneg.mpr ((div_le_one hm).mpr hkm)) _))
    (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg k) hm.le) _)

/-- Nonnegativity of `B_m(p)` for `0 < m` and `1 ≤ p`. -/
theorem discreteBetaSum_nonneg (n : ℕ) {m p : ℝ} (hm : 0 < m) (hp : 1 ≤ p) :
    0 ≤ discreteBetaSum n m p :=
  Finset.sum_nonneg fun _ hk ↦ discreteBetaSum_term_nonneg n hm hp hk

/-- Strict positivity of `B_m(p)` for `1 < m` and `1 ≤ p` (Remark `rmk:m0(p)>1`). -/
theorem discreteBetaSum_pos (n : ℕ) {m p : ℝ} (hm : 1 < m) (hp : 1 ≤ p) :
    0 < discreteBetaSum n m p := by
  have hm0 : 0 < m := zero_lt_one.trans hm
  have h1mem : 1 ∈ Finset.range (⌊m⌋₊ + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_floor_iff hm0.le).mpr (by simpa using hm.le)))
  rw [discreteBetaSum_def]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (fun _ hk ↦ discreteBetaSum_term_nonneg n hm0 hp hk) h1mem)
  simp only [Nat.cast_one]
  exact mul_pos (mul_pos (div_pos (by linarith) hm0)
    (pow_pos (sub_pos.mpr ((div_lt_one hm0).mpr hm)) _))
    (Real.rpow_pos_of_pos (div_pos one_pos hm0) _)

/-- **Lemma `lem:limit`**: for any `n : ℕ` and `1 ≤ p`,
`B_x(p) → (realBinom (n - 1) p)⁻¹` as `x → ∞`. -/
theorem tendsto_discreteBetaSum (n : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun x : ℝ ↦ discreteBetaSum n x p) atTop (𝓝 (realBinom (n - 1) p)⁻¹) := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he_mp : MeasurePreserving e volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))
  let K : Set (EuclideanSpace ℝ (Fin 1)) := e ⁻¹' Icc (0 : ℝ) 1
  have hKc : Convex ℝ K :=
    (convex_Icc (0 : ℝ) 1).linear_preimage (EuclideanSpace.proj 0).toLinearMap
  have hKb : Bornology.IsBounded K :=
    (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 1))).mpr ⟨1, fun y hy ↦ by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖y‖ ^ 2 ≤ 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
        have : 0 ≤ y 0 ∧ y 0 ≤ 1 := hy; nlinarith
      nlinarith [norm_nonneg y]⟩
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ p * (1 - y 0) ^ (n - 1) * |y 0| ^ (p - 1)
  have hg_cont : Continuous g := by
    have h0 : Continuous (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous
    exact (continuous_const.mul ((continuous_const.sub h0).pow (n - 1))).mul
      ((continuous_abs.comp h0).rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hp))
  have hlim := tendsto_integral_latticeMeasure_smul_div_rpow hKb
    (hKc.addHaar_frontier volume) hg_cont.continuousOn
  have hint : ∫ y in K, g y = (realBinom (n - 1) p)⁻¹ := by
    have h1 : ∫ y in K, g y = ∫ s in Icc (0 : ℝ) 1, p * (1 - s) ^ (n - 1) * |s| ^ (p - 1) :=
      he_mp.setIntegral_preimage_emb e.measurableEmbedding
        (fun s ↦ p * (1 - s) ^ (n - 1) * |s| ^ (p - 1)) (Icc 0 1)
    have h2 : ∫ s in Icc (0 : ℝ) 1, p * (1 - s) ^ (n - 1) * |s| ^ (p - 1) =
        ∫ s in (0 : ℝ)..1, p * s ^ (p - 1) * (1 - s) ^ (n - 1) := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hs; rw [abs_of_nonneg hs.1]; ring
    have hrb := realBinom_mul_integral_cone (n - 1) (lt_of_lt_of_le zero_lt_one hp)
    exact eq_inv_of_mul_eq_one_right (by rw [h1, h2]; exact hrb)
  rw [hint] at hlim
  refine hlim.congr' (eventually_atTop.mpr ⟨1, fun x hx ↦ ?_⟩)
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hfin := finite_preimage_intVecToEuclidean_of_isBounded (hKb.smul₀ x)
  have hmem_iff : ∀ z : Fin 1 → ℤ, z ∈ hfin.toFinset ↔ 0 ≤ z 0 ∧ (z 0 : ℝ) ≤ x := fun z ↦ by
    rw [Set.Finite.mem_toFinset, mem_preimage, mem_smul_set]
    refine ⟨fun ⟨y, hyK, hyx⟩ ↦ ?_, fun ⟨hz0, hzx⟩ ↦ ⟨WithLp.toLp 2 (fun _ ↦ (z 0 : ℝ) / x),
        ⟨div_nonneg (by exact_mod_cast hz0) hx0.le, (div_le_one hx0).mpr hzx⟩, by
          ext i; fin_cases i; simp [intVecToEuclidean_apply, mul_div_cancel₀ _ hx0.ne']⟩⟩
    have hy0 : 0 ≤ y 0 ∧ y 0 ≤ 1 := hyK
    have h0 : x * y 0 = (z 0 : ℝ) := by
      simpa [intVecToEuclidean_apply] using congrArg (· (0 : Fin 1)) hyx
    exact ⟨by exact_mod_cast (h0 ▸ mul_nonneg hx0.le hy0.1), by nlinarith [hy0.2]⟩
  dsimp only
  rw [setIntegral_latticeMeasure_eq_sum hfin, pow_one, Finset.sum_div, discreteBetaSum_def]
  refine Finset.sum_bij (fun z _ ↦ (z 0).toNat) (fun z hz ↦ ?_) (fun z₁ hz₁ z₂ hz₂ h ↦ ?_)
    (fun k hk ↦ ?_) (fun z hz ↦ ?_)
  · obtain ⟨h0, hle⟩ := (hmem_iff z).mp hz
    have hcast : ((z 0).toNat : ℝ) = (z 0 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h0
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_floor_iff hx0.le).mpr (hcast ▸ hle)))
  · ext i; fin_cases i
    have := congrArg (Nat.cast (R := ℤ)) h
    rwa [Int.toNat_of_nonneg ((hmem_iff z₁).mp hz₁).1,
      Int.toNat_of_nonneg ((hmem_iff z₂).mp hz₂).1] at this
  · refine ⟨fun _ ↦ (k : ℤ), (hmem_iff _).mpr ⟨Int.natCast_nonneg k,
      (Nat.le_floor_iff hx0.le).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))⟩, by simp⟩
  · have h0 := ((hmem_iff z).mp hz).1
    have hcast : ((z 0).toNat : ℝ) = (z 0 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h0
    simp only [g, PiLp.smul_apply, smul_eq_mul, intVecToEuclidean_apply, hcast]
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hx0.le) (by exact_mod_cast h0)), inv_mul_eq_div]
    ring

end DiscreteBetaSum

/-! ### 2. Vertical Fiber Lattice Counts, `rmk:Condition0InProjection`, & Boundary Remark -/

section FiberLatticeCounts

/-- Number of integer points on the vertical fiber `A ∩ (y + ⟨e_n⟩)`,
`G_1(A ∩ (y + ⟨e_n⟩))`. -/
noncomputable def fiberLatticeCount (n : ℕ) [NeZero n] (A : Set (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin (n - 1))) : ℕ :=
  ((Int.cast : ℤ → ℝ) ⁻¹' fiberSlice n A y).ncard

theorem fiberLatticeCount_def (n : ℕ) [NeZero n] (A : Set (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin (n - 1))) :
    fiberLatticeCount n A y = ((Int.cast : ℤ → ℝ) ⁻¹' fiberSlice n A y).ncard := by rfl

section
variable {n : ℕ} [NeZero n] {A K : Set (EuclideanSpace ℝ (Fin n))}

theorem fiberLatticeCount_eq_zero_of_notMem_projCoord {y : EuclideanSpace ℝ (Fin (n - 1))}
    (hy : y ∉ projCoord n '' A) : fiberLatticeCount n A y = 0 := by
  rw [fiberLatticeCount_def, fiberSlice_eq_empty_of_notMem_projCoord hy, preimage_empty,
    Set.ncard_empty]

theorem zero_mem_fiberSlice_steinerSymm {y : EuclideanSpace ℝ (Fin (n - 1))}
    (hy : y ∈ projCoord n '' K) : (0 : ℝ) ∈ fiberSlice n (steinerSymm n K) y := by
  obtain ⟨x, hx, rfl⟩ := hy
  refine ⟨x (lastIdx n), x (lastIdx n), ?_, ?_, by simp⟩
  all_goals simpa [embedHyperplane_add_lastIdx_smul] using hx

/-- Exact lattice-point count on a vertical fiber of `S_{e_n}(K)` for compact convex `K`:
`G_1(S_{e_n}(K) ∩ (y + ⟨e_n⟩)) = 2 ⌊\vol_1(K ∩ (y + ⟨e_n⟩)) / 2⌋ + 1`. -/
theorem fiberLatticeCount_steinerSymm_eq (hKc : IsCompact K) (hKconv : Convex ℝ K)
    {y : EuclideanSpace ℝ (Fin (n - 1))} (hy : y ∈ projCoord n '' K) :
    fiberLatticeCount n (steinerSymm n K) y = 2 * ⌊fiberLength n K y / 2⌋₊ + 1 := by
  set a : ℝ := fiberLength n K y / 2
  have ha : 0 ≤ a := div_nonneg (fiberLength_nonneg K y) two_pos.le
  set m : ℕ := ⌊a⌋₊
  have hpre : (Int.cast : ℤ → ℝ) ⁻¹' fiberSlice n (steinerSymm n K) y =
      ((Finset.Icc (-(m : ℤ)) (m : ℤ) : Finset ℤ) : Set ℤ) := by
    rw [fiberSlice_steinerSymm_of_isCompact_convex hKc hKconv hy]
    ext k; simp only [mem_preimage, Set.mem_Icc, Finset.mem_coe, Finset.mem_Icc]
    have hle_iff : ∀ j : ℤ, (j : ℝ) ≤ a ↔ j ≤ (m : ℤ) := fun j ↦ by
      refine ⟨fun hj ↦ ?_, fun hj ↦ (by exact_mod_cast hj : (j : ℝ) ≤ m).trans (Nat.floor_le ha)⟩
      rcases le_or_gt 0 j with hj0 | hj0
      · have hcast : (j.toNat : ℝ) = (j : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hj0
        have hnat : (j.toNat : ℤ) ≤ m :=
          by exact_mod_cast (Nat.le_floor_iff ha).mpr (hcast.trans_le hj)
        rwa [Int.toNat_of_nonneg hj0] at hnat
      · exact hj0.le.trans (Int.natCast_nonneg m)
    change -a ≤ (k : ℝ) ∧ (k : ℝ) ≤ a ↔ _
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨neg_le.mp ((hle_iff (-k)).mp (by push_cast; linarith)),
        (hle_iff k).mp h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by have := (hle_iff (-k)).mpr (neg_le.mpr h1); push_cast at this; linarith,
        (hle_iff k).mpr h2⟩⟩
  rw [fiberLatticeCount_def, hpre, Set.ncard_coe_finset]
  have hcard := Int.card_Icc_of_le (-(m : ℤ)) (m : ℤ) (by omega); omega

theorem fiberLatticeCount_steinerSymm_le_iff (hKc : IsCompact K) (hKconv : Convex ℝ K)
    {y₁ y₂ : EuclideanSpace ℝ (Fin (n - 1))}
    (hy₁ : y₁ ∈ projCoord n '' K) (hy₂ : y₂ ∈ projCoord n '' K) :
    fiberLatticeCount n (steinerSymm n K) y₁ ≤ fiberLatticeCount n (steinerSymm n K) y₂ ↔
      ⌊fiberLength n K y₁ / 2⌋₊ ≤ ⌊fiberLength n K y₂ / 2⌋₊ := by
  rw [fiberLatticeCount_steinerSymm_eq hKc hKconv hy₁,
    fiberLatticeCount_steinerSymm_eq hKc hKconv hy₂]; omega

theorem fiberLatticeCount_steinerSymm_mono (hKc : IsCompact K) (hKconv : Convex ℝ K)
    {y₁ y₂ : EuclideanSpace ℝ (Fin (n - 1))}
    (hy₁ : y₁ ∈ projCoord n '' K) (hy₂ : y₂ ∈ projCoord n '' K)
    (hlen : fiberLength n K y₁ ≤ fiberLength n K y₂) :
    fiberLatticeCount n (steinerSymm n K) y₁ ≤ fiberLatticeCount n (steinerSymm n K) y₂ :=
  (fiberLatticeCount_steinerSymm_le_iff hKc hKconv hy₁ hy₂).mpr
    (Nat.floor_mono (div_le_div_of_nonneg_right hlen two_pos.le))

/-- **Remark `rmk:Condition0InProjection` (equivalence)**:
`P_{e_n^\perp}(K) ∩ ℤ^{n-1}` is nonempty iff `S_{e_n}(K) ∩ ℤ^n` is nonempty. -/
theorem projCoord_inter_int_nonempty_iff_steinerSymm :
    (projCoord n '' K ∩ euclideanIntPoints (n - 1)).Nonempty ↔
      (steinerSymm n K ∩ euclideanIntPoints n).Nonempty := by
  refine ⟨fun ⟨_, hyP, z, h⟩ ↦ ⟨intVecToEuclidean n (snocInt n z 0), ?_, snocInt n z 0, rfl⟩,
    fun ⟨_, hxS, w, h⟩ ↦ ⟨projCoord n (intVecToEuclidean n w),
      projCoord_image_steinerSymm n K ▸ ⟨_, h ▸ hxS, rfl⟩, initInt n w,
      (projCoord_intVecToEuclidean n w).symm⟩⟩
  have h0 := zero_mem_fiberSlice_steinerSymm (h ▸ hyP)
  rw [mem_fiberSlice_iff, zero_smul, add_zero] at h0
  simpa [intVecToEuclidean_snocInt] using h0

/-- **Remark `rmk:Condition0InProjection`**: if `0 ∈ P_{e_n^\perp}(K)` for bounded `K`, then
both `P_{e_n^\perp}(K) ∩ ℤ^{n-1}` and `S_{e_n}(K) ∩ ℤ^n` are nonempty,
`G_{n-1}(P_{e_n^\perp}(K)) ≥ 1`, and `G_1(S_{e_n}(K) ∩ ⟨e_n⟩) ≥ 1`. -/
theorem steinerSymm_inter_int_nonempty_and_fiberLatticeCount_pos_of_zero_mem_projCoord
    (hKb : Bornology.IsBounded K) (h0P : (0 : EuclideanSpace ℝ (Fin (n - 1))) ∈ projCoord n '' K) :
    (projCoord n '' K ∩ euclideanIntPoints (n - 1)).Nonempty ∧
      (steinerSymm n K ∩ euclideanIntPoints n).Nonempty ∧
      1 ≤ latticePointCount (n - 1) (projCoord n '' K) ∧
      1 ≤ fiberLatticeCount n (steinerSymm n K) 0 := by
  have hPne : (projCoord n '' K ∩ euclideanIntPoints (n - 1)).Nonempty := ⟨0, h0P, 0, map_zero _⟩
  have hfib_fin : ((Int.cast : ℤ → ℝ) ⁻¹' fiberSlice n (steinerSymm n K) 0).Finite := by
    obtain ⟨R, hR⟩ := (fiberSlice_isBounded (isBounded_steinerSymm hKb) 0).exists_norm_le
    exact (Finset.Icc ⌊-R⌋ ⌈R⌉).finite_toSet.subset fun k hk ↦
      have h := abs_le.mp (by simpa [Real.norm_eq_abs] using hR (k : ℝ) hk)
      Finset.mem_Icc.mpr ⟨Int.floor_le_iff.mpr (by linarith), Int.le_ceil_iff.mpr (by linarith)⟩
  refine ⟨hPne, projCoord_inter_int_nonempty_iff_steinerSymm.mp hPne,
    (latticePointCount_pos_iff (isBounded_projCoord hKb)).mpr ⟨0, by simpa using h0P⟩, ?_⟩
  rw [fiberLatticeCount_def]
  exact Nat.succ_le_of_lt ((Set.ncard_pos hfib_fin).mpr
    ⟨0, by simpa using zero_mem_fiberSlice_steinerSymm h0P⟩)

/-- Boundary characterization for zero hybrid measure: if `K` is a convex body with
`μ(K) = 0`, then every integer point `x ∈ K ∩ ℤ^n` lies on `frontier K` and satisfies
`fiberSlice n K (projCoord n x) = {x (lastIdx n)}`. -/
theorem mem_frontier_and_fiberSlice_eq_singleton_of_hybridMeasure_zero
    (hK : IsConvexBody K) (hμ : (hybridMeasure n).real K = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hxK : x ∈ K) (hxZ : x ∈ euclideanIntPoints n) :
    x ∈ frontier K ∧ fiberSlice n K (projCoord n x) = {x (lastIdx n)} := by
  obtain ⟨w, rfl⟩ := hxZ
  have hfin := finite_preimage_intVecToEuclidean_of_isBounded (isBounded_projCoord hK.isBounded)
  have hz_mem : initInt n w ∈ hfin.toFinset :=
    (Set.Finite.mem_toFinset _).mpr <| by
      rw [mem_preimage, ← projCoord_intVecToEuclidean]; exact ⟨_, hxK, rfl⟩
  have hsum : ∑ z ∈ hfin.toFinset, fiberLength n K (intVecToEuclidean (n - 1) z) = 0 := by
    rwa [← hybridMeasure_real_eq_sum_of_convex hK.convex hK.isBounded]
  have hlen0 : fiberLength n K (projCoord n (intVecToEuclidean n w)) = 0 := by
    rw [projCoord_intVecToEuclidean]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ fiberLength_nonneg K _).mp hsum _ hz_mem
  have hmem_slice : intVecToEuclidean n w (lastIdx n) ∈
      fiberSlice n K (projCoord n (intVecToEuclidean n w)) := by
    rwa [mem_fiberSlice_iff, embedHyperplane_add_lastIdx_smul]
  have hIb := fiberSlice_isBounded hK.isBounded (projCoord n (intVecToEuclidean n w))
  have hsup_eq_inf : sSup (fiberSlice n K (projCoord n (intVecToEuclidean n w))) =
      sInf (fiberSlice n K (projCoord n (intVecToEuclidean n w))) := by
    linarith [fiberLength_eq_sSup_sub_sInf hK.convex hK.isBounded ⟨_, hxK, rfl⟩]
  have hslice : fiberSlice n K (projCoord n (intVecToEuclidean n w)) =
      {intVecToEuclidean n w (lastIdx n)} := by
    ext t
    refine ⟨fun ht ↦ mem_singleton_iff.mpr ?_, fun ht ↦ ht ▸ hmem_slice⟩
    linarith [csInf_le hIb.bddBelow ht, le_csSup hIb.bddAbove ht,
      csInf_le hIb.bddBelow hmem_slice, le_csSup hIb.bddAbove hmem_slice]
  refine ⟨⟨subset_closure hxK, fun hx_int ↦ ?_⟩, hslice⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hx_int
  have hmem' : intVecToEuclidean n w (lastIdx n) + ε / 2 ∈
      fiberSlice n K (projCoord n (intVecToEuclidean n w)) := by
    rw [mem_fiberSlice_iff, add_smul, ← add_assoc, embedHyperplane_add_lastIdx_smul]
    exact interior_subset (hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_lastBasisVec,
        mul_one, Real.norm_eq_abs, abs_of_pos (half_pos hε)]; linarith))
  rw [hslice, mem_singleton_iff] at hmem'; linarith

end
end FiberLatticeCounts

/-! ### 3. Horizontal Slice Enumerators `f`, `\tilde{f}`, Maximum Height `M`, & `rmk:Supports` -/

section HorizontalSlices

/-- Horizontal slice `{y ∈ ℝ^{n-1} | embedHyperplane n y + r • e_n ∈ A}` at height `r`. -/
def steinerSlice (n : ℕ) [NeZero n] (A : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin (n - 1))) :=
  {y | embedHyperplane n y + r • lastBasisVec n ∈ A}

theorem steinerSlice_def (n : ℕ) [NeZero n] (A : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    steinerSlice n A r = {y | embedHyperplane n y + r • lastBasisVec n ∈ A} := by rfl

@[simp] theorem mem_steinerSlice_iff {n : ℕ} [NeZero n] {A : Set (EuclideanSpace ℝ (Fin n))}
    {r : ℝ} {y : EuclideanSpace ℝ (Fin (n - 1))} :
    y ∈ steinerSlice n A r ↔ embedHyperplane n y + r • lastBasisVec n ∈ A := by rfl

/-- Horizontal slice lattice-point count `f(r) = G_{n-1}(S_{e_n}(K) ∩ {⟨x, e_n⟩ = r})`
(`eq:DefinitionfSinTilde`). -/
noncomputable def steinerSliceCount (n : ℕ) [NeZero n]
    (K : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) : ℕ :=
  latticePointCount (n - 1) (steinerSlice n (steinerSymm n K) r)

theorem steinerSliceCount_def (n : ℕ) [NeZero n] (K : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    steinerSliceCount n K r = latticePointCount (n - 1) (steinerSlice n (steinerSymm n K) r) := by
  rfl

/-- Enlarged horizontal slice lattice-point count
`\tilde{f}(r) = G_{n-1}((S_{e_n}(K) + C_{n-1}) ∩ {⟨x, e_n⟩ = r})` (`eq:DefinitionfTilde`). -/
noncomputable def steinerCubeSliceCount (n : ℕ) [NeZero n]
    (K : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) : ℕ :=
  latticePointCount (n - 1) (steinerSlice n (steinerSymm n K + embeddedOpenCube n) r)

theorem steinerCubeSliceCount_def (n : ℕ) [NeZero n]
    (K : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    steinerCubeSliceCount n K r =
      latticePointCount (n - 1) (steinerSlice n (steinerSymm n K + embeddedOpenCube n) r) := by rfl

/-- Maximum integer height `M = sup_{x ∈ S_{e_n}(K) ∩ ℤ^n} ⟨x, e_n⟩` (`Hypotheses (H)` b). -/
noncomputable def steinerMaxHeight (n : ℕ) [NeZero n]
    (K : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sSup ((fun x ↦ ⟪x, lastBasisVec n⟫_ℝ) '' (steinerSymm n K ∩ euclideanIntPoints n))

theorem steinerMaxHeight_def (n : ℕ) [NeZero n] (K : Set (EuclideanSpace ℝ (Fin n))) :
    steinerMaxHeight n K =
      sSup ((fun x ↦ ⟪x, lastBasisVec n⟫_ℝ) '' (steinerSymm n K ∩ euclideanIntPoints n)) := by rfl

/-- Natural-number maximum integer height on `S_{e_n}(K) ∩ ℤ^n`. -/
noncomputable def steinerMaxIntHeight (n : ℕ) [NeZero n]
    (K : Set (EuclideanSpace ℝ (Fin n))) : ℕ :=
  sSup {k : ℕ | ∃ z : Fin n → ℤ,
    intVecToEuclidean n z ∈ steinerSymm n K ∧ z (lastIdx n) = (k : ℤ)}

theorem steinerMaxIntHeight_def (n : ℕ) [NeZero n] (K : Set (EuclideanSpace ℝ (Fin n))) :
    steinerMaxIntHeight n K = sSup {k : ℕ | ∃ z : Fin n → ℤ,
      intVecToEuclidean n z ∈ steinerSymm n K ∧ z (lastIdx n) = (k : ℤ)} := by rfl

section
variable {n : ℕ} [NeZero n] {A B K : Set (EuclideanSpace ℝ (Fin n))}

theorem steinerSlice_eq_projCoord_inter (A : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    steinerSlice n A r = projCoord n '' (A ∩ {x | ⟪x, lastBasisVec n⟫_ℝ = r}) := by
  ext y
  refine ⟨fun hy ↦ ⟨embedHyperplane n y + r • lastBasisVec n, ⟨hy, by simp⟩, by simp⟩, ?_⟩
  rintro ⟨x, ⟨hxA, hxr⟩, rfl⟩
  have hxr' : x (lastIdx n) = r := by simpa [Set.mem_ofPred_eq] using hxr
  rwa [mem_steinerSlice_iff, ← hxr', embedHyperplane_add_lastIdx_smul]

theorem steinerSlice_mono (hAB : A ⊆ B) (r : ℝ) : steinerSlice n A r ⊆ steinerSlice n B r :=
  fun _ hy ↦ hAB hy

theorem steinerSlice_subset_projCoord (A : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    steinerSlice n A r ⊆ projCoord n '' A := by
  rw [steinerSlice_eq_projCoord_inter]; exact image_mono inter_subset_left

theorem isBounded_steinerSlice (hAb : Bornology.IsBounded A) (r : ℝ) :
    Bornology.IsBounded (steinerSlice n A r) :=
  (isBounded_projCoord hAb).subset (steinerSlice_subset_projCoord A r)

theorem convex_steinerSlice (hAc : Convex ℝ A) (r : ℝ) : Convex ℝ (steinerSlice n A r) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  rw [mem_steinerSlice_iff] at hy₁ hy₂ ⊢
  convert hAc hy₁ hy₂ ha hb hab using 1
  calc embedHyperplane n (a • y₁ + b • y₂) + r • lastBasisVec n
      = a • embedHyperplane n y₁ + b • embedHyperplane n y₂ + (a + b) • (r • lastBasisVec n) := by
        rw [map_add, map_smul, map_smul, hab, one_smul]
    _ = _ := by module

/-- Horizontal slice decomposition with the embedded open cube:
`steinerSlice n (A + C_{n-1}) r = steinerSlice n A r + (-1, 1)^{n-1}`. -/
theorem steinerSlice_add_embeddedOpenCube (A : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    steinerSlice n (A + embeddedOpenCube n) r = steinerSlice n A r + openSymmUnitCube (n - 1) := by
  ext y
  refine ⟨fun ⟨a, ha, c, hc, hsum⟩ ↦ ?_, fun ⟨y₁, hy₁, u, hu, h⟩ ↦
    ⟨embedHyperplane n y₁ + r • lastBasisVec n, hy₁, embedHyperplane n u, ⟨u, hu, rfl⟩,
      by rw [← h, map_add]; abel⟩⟩
  rw [mem_embeddedOpenCube_iff] at hc
  have ha_last : a (lastIdx n) = r := by
    have h := congrArg (· (lastIdx n)) hsum
    simpa [hc.2] using h
  refine ⟨projCoord n a, by rwa [mem_steinerSlice_iff, ← ha_last, embedHyperplane_add_lastIdx_smul],
    projCoord n c, hc.1, by simpa using congrArg (projCoord n) hsum⟩

theorem steinerSlice_steinerSymm_add_embeddedOpenCube
    (K : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    steinerSlice n (steinerSymm n K + embeddedOpenCube n) r =
      steinerSlice n (steinerSymm n K) r + openSymmUnitCube (n - 1) :=
  steinerSlice_add_embeddedOpenCube (steinerSymm n K) r

theorem steinerSlice_steinerSymm_zero (K : Set (EuclideanSpace ℝ (Fin n))) :
    steinerSlice n (steinerSymm n K) 0 = projCoord n '' K := by
  ext y
  refine ⟨fun hy ↦ projCoord_image_steinerSymm n K ▸ ⟨embedHyperplane n y, by simpa using hy,
      by simp⟩, fun hy ↦ by simpa [mem_steinerSlice_iff] using zero_mem_fiberSlice_steinerSymm hy⟩

theorem steinerSlice_steinerSymm_eq_superlevel (hKc : IsCompact K) (hKconv : Convex ℝ K) (r : ℝ) :
    steinerSlice n (steinerSymm n K) r =
      {y ∈ projCoord n '' K | |r| ≤ fiberLength n K y / 2} := by
  ext y; simp [mem_steinerSlice_iff, mem_steinerSymm_iff_of_isCompact_convex hKc hKconv]

theorem steinerSlice_steinerSymm_antitone (hKc : IsCompact K) (hKconv : Convex ℝ K)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) :
    steinerSlice n (steinerSymm n K) r₂ ⊆ steinerSlice n (steinerSymm n K) r₁ := by
  rw [steinerSlice_steinerSymm_eq_superlevel hKc hKconv r₂,
    steinerSlice_steinerSymm_eq_superlevel hKc hKconv r₁]
  rintro y ⟨hyP, hle⟩
  exact ⟨hyP, (abs_of_nonneg hr₁).le.trans (h12.trans ((abs_of_nonneg (hr₁.trans h12)) ▸ hle))⟩

theorem steinerSliceCount_zero (K : Set (EuclideanSpace ℝ (Fin n))) :
    steinerSliceCount n K 0 = latticePointCount (n - 1) (projCoord n '' K) := by
  rw [steinerSliceCount_def, steinerSlice_steinerSymm_zero]

theorem steinerCubeSliceCount_eq_add_cube (K : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    steinerCubeSliceCount n K r = latticePointCount (n - 1)
      (steinerSlice n (steinerSymm n K) r + openSymmUnitCube (n - 1)) := by
  rw [steinerCubeSliceCount_def, steinerSlice_steinerSymm_add_embeddedOpenCube]

theorem steinerCubeSliceCount_zero (K : Set (EuclideanSpace ℝ (Fin n))) :
    steinerCubeSliceCount n K 0 =
      latticePointCount (n - 1) (projCoord n '' K + openSymmUnitCube (n - 1)) := by
  rw [steinerCubeSliceCount_eq_add_cube, steinerSlice_steinerSymm_zero]

/-- **Remark `rmk:Supports` (pointwise bound)**: `f(r) ≤ \tilde{f}(r)` for all `r : ℝ`. -/
theorem steinerSliceCount_le_steinerCubeSliceCount (hKb : Bornology.IsBounded K) (r : ℝ) :
    steinerSliceCount n K r ≤ steinerCubeSliceCount n K r := by
  rw [steinerSliceCount_def, steinerCubeSliceCount_eq_add_cube]
  exact latticePointCount_mono
    (fun y hy ↦ ⟨y, hy, 0, zero_mem_openSymmUnitCube (n - 1), add_zero y⟩)
    ((isBounded_steinerSlice (isBounded_steinerSymm hKb) r).add (isBounded_openSymmUnitCube _))

theorem steinerSliceCount_antitone (hKc : IsCompact K) (hKconv : Convex ℝ K)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) :
    steinerSliceCount n K r₂ ≤ steinerSliceCount n K r₁ :=
  latticePointCount_mono (steinerSlice_steinerSymm_antitone hKc hKconv hr₁ h12)
    (isBounded_steinerSlice (isBounded_steinerSymm hKc.isBounded) r₁)

theorem steinerCubeSliceCount_antitone (hKc : IsCompact K) (hKconv : Convex ℝ K)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) :
    steinerCubeSliceCount n K r₂ ≤ steinerCubeSliceCount n K r₁ := by
  rw [steinerCubeSliceCount_eq_add_cube, steinerCubeSliceCount_eq_add_cube]
  exact latticePointCount_mono
    (add_subset_add_right (steinerSlice_steinerSymm_antitone hKc hKconv hr₁ h12))
    ((isBounded_steinerSlice (isBounded_steinerSymm hKc.isBounded) r₁).add
      (isBounded_openSymmUnitCube _))

theorem bddAbove_half_fiberLength_image (hKb : Bornology.IsBounded K) :
    BddAbove ((fun y ↦ fiberLength n K y / 2) '' (projCoord n '' K)) := by
  obtain ⟨R, hRpos, hR⟩ := hKb.exists_pos_norm_lt
  refine ⟨R, fun _ ⟨y, _, hy⟩ ↦ hy ▸ ?_⟩
  have hle : fiberLength n K y ≤ 2 * R := by
    rw [fiberLength_def]
    refine (measureReal_mono (fun t ht ↦ abs_le.mp <| by
      simpa [Real.norm_eq_abs] using
        (PiLp.norm_apply_le (embedHyperplane n y + t • lastBasisVec n) (lastIdx n)).trans
          (hR _ ht).le) isCompact_Icc.measure_lt_top.ne).trans_eq ?_
    rw [measureReal_def, Real.volume_Icc, show R - -R = 2 * R by ring,
      ENNReal.toReal_ofReal (by positivity)]
  linarith

theorem steinerSlice_steinerSymm_eq_empty_of_gt_half_sSup
    (hKc : IsCompact K) (hKconv : Convex ℝ K) {r : ℝ}
    (hr : sSup ((fun y ↦ fiberLength n K y / 2) '' (projCoord n '' K)) < r) :
    steinerSlice n (steinerSymm n K) r = ∅ := by
  rw [steinerSlice_steinerSymm_eq_superlevel hKc hKconv r, Set.eq_empty_iff_forall_notMem]
  rintro y ⟨hyP, hle⟩
  linarith [le_abs_self r, le_csSup (bddAbove_half_fiberLength_image hKc.isBounded) ⟨y, hyP, rfl⟩]

theorem steinerCubeSliceCount_eq_zero_of_gt_half_sSup
    (hKc : IsCompact K) (hKconv : Convex ℝ K) {r : ℝ}
    (hr : sSup ((fun y ↦ fiberLength n K y / 2) '' (projCoord n '' K)) < r) :
    steinerCubeSliceCount n K r = 0 := by
  rw [steinerCubeSliceCount_eq_add_cube,
    steinerSlice_steinerSymm_eq_empty_of_gt_half_sSup hKc hKconv hr,
    empty_add, latticePointCount_empty]

private theorem bddAbove_steinerMaxIntHeight_set (hKb : Bornology.IsBounded K) :
    BddAbove {k : ℕ | ∃ z : Fin n → ℤ,
      intVecToEuclidean n z ∈ steinerSymm n K ∧ z (lastIdx n) = (k : ℤ)} := by
  obtain ⟨R, hRpos, hR⟩ := (isBounded_steinerSymm hKb).exists_pos_norm_lt
  refine ⟨⌊R⌋₊, fun k ⟨z, hzS, hzk⟩ ↦ (Nat.le_floor_iff hRpos.le).mpr ?_⟩
  have h := (PiLp.norm_apply_le (intVecToEuclidean n z) (lastIdx n)).trans (hR _ hzS).le
  rw [intVecToEuclidean_apply, hzk, Real.norm_eq_abs] at h
  exact (le_abs_self (k : ℝ)).trans (by simpa using h)

/-- Attainment of `steinerMaxIntHeight n K` on `S_{e_n}(K) ∩ ℤ^n`. -/
theorem exists_intVecToEuclidean_mem_steinerSymm_lastIdx_eq_steinerMaxIntHeight
    (hKb : Bornology.IsBounded K) (h0P : (0 : EuclideanSpace ℝ (Fin (n - 1))) ∈ projCoord n '' K) :
    ∃ z : Fin n → ℤ, intVecToEuclidean n z ∈ steinerSymm n K ∧
      z (lastIdx n) = (steinerMaxIntHeight n K : ℤ) := by
  have hne : {k : ℕ | ∃ z : Fin n → ℤ,
      intVecToEuclidean n z ∈ steinerSymm n K ∧ z (lastIdx n) = (k : ℤ)}.Nonempty :=
    ⟨0, 0, by
      have h0 := zero_mem_fiberSlice_steinerSymm h0P
      rw [mem_fiberSlice_iff, zero_smul, add_zero] at h0
      simpa [map_zero] using h0, rfl⟩
  exact Nat.sSup_mem hne (bddAbove_steinerMaxIntHeight_set hKb)

theorem lastIdx_le_steinerMaxIntHeight (hKb : Bornology.IsBounded K)
    {z : Fin n → ℤ} (hz : intVecToEuclidean n z ∈ steinerSymm n K) :
    z (lastIdx n) ≤ (steinerMaxIntHeight n K : ℤ) := by
  rcases le_or_gt 0 (z (lastIdx n)) with h0 | h0
  · have hle : ((z (lastIdx n)).toNat : ℤ) ≤ (steinerMaxIntHeight n K : ℤ) := by
      exact_mod_cast le_csSup (bddAbove_steinerMaxIntHeight_set hKb)
        ⟨z, hz, (Int.toNat_of_nonneg h0).symm⟩
    rwa [Int.toNat_of_nonneg h0] at hle
  · exact h0.le.trans (Int.natCast_nonneg _)

/-- For bounded `K` with `0 ∈ P_{e_n^\perp}(K)`, `steinerMaxHeight n K` equals the natural cast of
`steinerMaxIntHeight n K`. -/
theorem steinerMaxHeight_eq_natCast (hKb : Bornology.IsBounded K)
    (h0P : (0 : EuclideanSpace ℝ (Fin (n - 1))) ∈ projCoord n '' K) :
    steinerMaxHeight n K = (steinerMaxIntHeight n K : ℝ) := by
  obtain ⟨z₀, hz₀S, hz₀k⟩ :=
    exists_intVecToEuclidean_mem_steinerSymm_lastIdx_eq_steinerMaxIntHeight hKb h0P
  have hmem : ((steinerMaxIntHeight n K : ℕ) : ℝ) ∈
      (fun x ↦ ⟪x, lastBasisVec n⟫_ℝ) '' (steinerSymm n K ∩ euclideanIntPoints n) :=
    ⟨intVecToEuclidean n z₀, ⟨hz₀S, z₀, rfl⟩, by simp [intVecToEuclidean_apply, hz₀k]⟩
  have hbdd : ∀ r ∈ (fun x ↦ ⟪x, lastBasisVec n⟫_ℝ) '' (steinerSymm n K ∩ euclideanIntPoints n),
      r ≤ (steinerMaxIntHeight n K : ℝ) := by
    rintro _ ⟨_, ⟨hxS, w, rfl⟩, rfl⟩
    dsimp only; rw [inner_lastBasisVec, intVecToEuclidean_apply]
    exact_mod_cast lastIdx_le_steinerMaxIntHeight hKb hxS
  rw [steinerMaxHeight_def]
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hbdd) (le_csSup ⟨_, hbdd⟩ hmem)

/-- Under hypothesis (H) a), the maximum integer height `M` equals `⌊\vol_1(K ∩ ⟨e_n⟩) / 2⌋`. -/
theorem steinerMaxIntHeight_eq_floor_half_fiberLength_zero
    (hKc : IsCompact K) (hKconv : Convex ℝ K)
    (h0P : (0 : EuclideanSpace ℝ (Fin (n - 1))) ∈ projCoord n '' K)
    (hmax : ∀ z : Fin (n - 1) → ℤ, intVecToEuclidean (n - 1) z ∈ projCoord n '' K →
      fiberLatticeCount n (steinerSymm n K) (intVecToEuclidean (n - 1) z) ≤
        fiberLatticeCount n (steinerSymm n K) 0) :
    steinerMaxIntHeight n K = ⌊fiberLength n K 0 / 2⌋₊ := by
  set m := ⌊fiberLength n K 0 / 2⌋₊
  have hm_mem : intVecToEuclidean n (snocInt n 0 (m : ℤ)) ∈ steinerSymm n K := by
    rw [mem_steinerSymm_iff_of_isCompact_convex hKc hKconv, projCoord_intVecToEuclidean,
      initInt_snocInt, map_zero, intVecToEuclidean_apply,
      show snocInt n 0 (m : ℤ) (lastIdx n) = (m : ℤ) from lastInt_snocInt n 0 (m : ℤ),
      Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg m)]
    exact ⟨h0P, Nat.floor_le (div_nonneg (fiberLength_nonneg K 0) two_pos.le)⟩
  refine le_antisymm ?_ (le_csSup (bddAbove_steinerMaxIntHeight_set hKc.isBounded)
    ⟨snocInt n 0 (m : ℤ), hm_mem, lastInt_snocInt n 0 (m : ℤ)⟩)
  obtain ⟨z, hzS, hzk⟩ :=
    exists_intVecToEuclidean_mem_steinerSymm_lastIdx_eq_steinerMaxIntHeight hKc.isBounded h0P
  have hz_prop := (mem_steinerSymm_iff_of_isCompact_convex hKc hKconv).mp hzS
  rw [projCoord_intVecToEuclidean, intVecToEuclidean_apply, hzk, Int.cast_natCast,
    abs_of_nonneg (Nat.cast_nonneg (steinerMaxIntHeight n K))] at hz_prop
  exact ((Nat.le_floor_iff (div_nonneg (fiberLength_nonneg K _) two_pos.le)).mpr hz_prop.2).trans
    ((fiberLatticeCount_steinerSymm_le_iff hKc hKconv hz_prop.1 h0P).mp (hmax _ hz_prop.1))

theorem steinerMaxHeight_smul_lastBasisVec_mem_steinerSymm
    (hKc : IsCompact K) (hKconv : Convex ℝ K)
    (h0P : (0 : EuclideanSpace ℝ (Fin (n - 1))) ∈ projCoord n '' K)
    (hmax : ∀ z : Fin (n - 1) → ℤ, intVecToEuclidean (n - 1) z ∈ projCoord n '' K →
      fiberLatticeCount n (steinerSymm n K) (intVecToEuclidean (n - 1) z) ≤
        fiberLatticeCount n (steinerSymm n K) 0) :
    (steinerMaxIntHeight n K : ℝ) • lastBasisVec n ∈ steinerSymm n K := by
  rw [mem_steinerSymm_iff_of_isCompact_convex hKc hKconv,
    steinerMaxIntHeight_eq_floor_half_fiberLength_zero hKc hKconv h0P hmax]
  simp only [map_smul, projCoord_lastBasisVec, smul_zero, PiLp.smul_apply, smul_eq_mul,
    lastBasisVec_apply_lastIdx, mul_one]
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact ⟨h0P, Nat.floor_le (div_nonneg (fiberLength_nonneg K 0) two_pos.le)⟩

/-- **Remark `rmk:Supports`**: `supp(f) ⊆ supp(\tilde{f})`. -/
theorem support_steinerSliceCount_subset_steinerCubeSliceCount (hKb : Bornology.IsBounded K) :
    Function.support (fun r ↦ (steinerSliceCount n K r : ℝ)) ⊆
      Function.support (fun r ↦ (steinerCubeSliceCount n K r : ℝ)) := fun r hr ↦ by
  rw [Function.mem_support, Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero] at hr ⊢
  exact lt_of_lt_of_le hr (steinerSliceCount_le_steinerCubeSliceCount hKb r)

/-- **Remark `rmk:Supports`**: `[0, M] ⊆ supp(f)`. -/
theorem Icc_zero_steinerMaxHeight_subset_support_steinerSliceCount
    (hKc : IsCompact K) (hKconv : Convex ℝ K)
    (h0P : (0 : EuclideanSpace ℝ (Fin (n - 1))) ∈ projCoord n '' K) :
    Icc 0 (steinerMaxHeight n K) ⊆ Function.support (fun r ↦ (steinerSliceCount n K r : ℝ)) := by
  intro r hr
  rw [steinerMaxHeight_eq_natCast hKc.isBounded h0P] at hr
  obtain ⟨z, hzS, hzk⟩ :=
    exists_intVecToEuclidean_mem_steinerSymm_lastIdx_eq_steinerMaxIntHeight hKc.isBounded h0P
  have hz_prop := (mem_steinerSymm_iff_of_isCompact_convex hKc hKconv).mp hzS
  rw [projCoord_intVecToEuclidean, intVecToEuclidean_apply, hzk, Int.cast_natCast,
    abs_of_nonneg (Nat.cast_nonneg (steinerMaxIntHeight n K))] at hz_prop
  rw [Function.mem_support, Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, steinerSliceCount_def,
    latticePointCount_pos_iff (isBounded_steinerSlice (isBounded_steinerSymm hKc.isBounded) r)]
  refine ⟨initInt n z, ?_⟩
  rw [steinerSlice_steinerSymm_eq_superlevel hKc hKconv r]
  exact ⟨hz_prop.1, by rw [abs_of_nonneg hr.1]; exact hr.2.trans hz_prop.2⟩

/-- **Remark `rmk:Supports`**: `f(M + 1) = 0`. -/
theorem steinerSliceCount_steinerMaxIntHeight_add_one (hKb : Bornology.IsBounded K) :
    steinerSliceCount n K ((steinerMaxIntHeight n K : ℝ) + 1) = 0 := by
  by_contra hne
  obtain ⟨z, hz⟩ := (latticePointCount_pos_iff
    (isBounded_steinerSlice (isBounded_steinerSymm hKb) _)).mp (Nat.pos_of_ne_zero hne)
  have hmem : intVecToEuclidean n (snocInt n z ((steinerMaxIntHeight n K : ℤ) + 1)) ∈
      steinerSymm n K := by simpa [intVecToEuclidean_snocInt] using hz
  have hle := lastIdx_le_steinerMaxIntHeight hKb hmem
  have hlast : snocInt n z ((steinerMaxIntHeight n K : ℤ) + 1) (lastIdx n) =
      (steinerMaxIntHeight n K : ℤ) + 1 := lastInt_snocInt n z _
  omega

/-- **Remark `rmk:Supports`**: `supp(f) ∩ [0, ∞) ⊆ [0, M + 1)`. -/
theorem support_steinerSliceCount_inter_Ici_subset_Ico
    (hKc : IsCompact K) (hKconv : Convex ℝ K)
    (h0P : (0 : EuclideanSpace ℝ (Fin (n - 1))) ∈ projCoord n '' K) :
    Function.support (fun r ↦ (steinerSliceCount n K r : ℝ)) ∩ Ici 0 ⊆
      Ico 0 (steinerMaxHeight n K + 1) := by
  rintro r ⟨hr_supp, hr0⟩
  rw [steinerMaxHeight_eq_natCast hKc.isBounded h0P]; refine ⟨hr0, ?_⟩
  by_contra hge; push Not at hge
  have h0 := steinerSliceCount_steinerMaxIntHeight_add_one (n := n) hKc.isBounded
  have hle := steinerSliceCount_antitone hKc hKconv (by positivity) hge
  rw [Function.mem_support, Nat.cast_ne_zero] at hr_supp; omega

/-- **Remark `rmk:Supports`**:
`supp(\tilde{f}) ∩ [0, ∞) ⊆ [0, (1/2) sup_{y ∈ P_{e_n^\perp}(K)} \vol_1(K ∩ (y + ⟨e_n⟩))]`. -/
theorem support_steinerCubeSliceCount_inter_Ici_subset_Icc
    (hKc : IsCompact K) (hKconv : Convex ℝ K) :
    Function.support (steinerCubeSliceCount n K) ∩ Ici 0 ⊆
      Icc 0 (sSup ((fun y ↦ fiberLength n K y / 2) '' (projCoord n '' K))) := by
  rintro r ⟨hr_supp, hr0⟩; refine ⟨hr0, ?_⟩
  by_contra hgt; push Not at hgt
  exact hr_supp (steinerCubeSliceCount_eq_zero_of_gt_half_sSup hKc hKconv hgt)

end

private lemma mem_convex_of_vert_seg {K : Set (EuclideanSpace ℝ (Fin 2))} (hKc : Convex ℝ K)
    {a b c d x₀ x₁ : ℝ} (h1 : WithLp.toLp 2 ![a, c] ∈ K) (h2 : WithLp.toLp 2 ![a, -c] ∈ K)
    (h3 : WithLp.toLp 2 ![b, d] ∈ K) (h4 : WithLp.toLp 2 ![b, -d] ∈ K)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hx0 : x₀ = (1 - t) * a + t * b)
    (hH : 0 < (1 - t) * c + t * d) (hx1 : |x₁| ≤ (1 - t) * c + t * d) :
    WithLp.toLp 2 ![x₀, x₁] ∈ K := by
  set H := (1 - t) * c + t * d
  have htop : WithLp.toLp 2 ![x₀, H] ∈ K := by
    convert hKc h1 h3 (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t) using 1
    ext j; fin_cases j
    · change x₀ = (1 - t) * a + t * b; exact hx0
    · change H = (1 - t) * c + t * d; rfl
  have hbot : WithLp.toLp 2 ![x₀, -H] ∈ K := by
    convert hKc h2 h4 (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t) using 1
    ext j; fin_cases j
    · change x₀ = (1 - t) * a + t * b; exact hx0
    · change -H = (1 - t) * (-c) + t * (-d); dsimp only [H]; ring
  set s := (x₁ + H) / (2 * H)
  have hs0 : 0 ≤ s := div_nonneg (by linarith [(abs_le.mp hx1).1]) (by linarith)
  have hs1 : s ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [(abs_le.mp hx1).2])
  convert hKc htop hbot hs0 (sub_nonneg.mpr hs1) (add_sub_cancel s 1) using 1
  ext j; fin_cases j
  · change x₀ = s * x₀ + (1 - s) * x₀; ring
  · change x₁ = s * H + (1 - s) * (-H); dsimp only [s]; field_simp [hH.ne']; ring

/-- **Remark `rmk:Supports` (planar hexagon example, L1012)**: for every integer `k > 1`,
`K = convexHull ℝ {(0, ±1), (1/2, ±k), (1, ±1)} ⊆ ℝ^2` is an `e_2`-symmetric convex body with
`0 ∈ P_{e_2^\perp}(K)`, `steinerMaxIntHeight 2 K = 1`, yet `0 < steinerCubeSliceCount 2 K k`. -/
theorem exists_planarHexagon_steinerMaxIntHeight_one_cubeSliceCount_pos
    {k : ℕ} (hk : 1 < k) :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ
      {WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, -1],
       WithLp.toLp 2 ![1 / 2, (k : ℝ)], WithLp.toLp 2 ![1 / 2, -(k : ℝ)],
       WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![1, -1]}
    IsConvexBody K ∧ steinerSymm 2 K = K ∧ (0 : EuclideanSpace ℝ (Fin 1)) ∈ projCoord 2 '' K ∧
      steinerMaxIntHeight 2 K = 1 ∧ 0 < steinerCubeSliceCount 2 K k := by
  intro K
  let V : Set (EuclideanSpace ℝ (Fin 2)) :=
    {WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, -1],
     WithLp.toLp 2 ![1 / 2, (k : ℝ)], WithLp.toLp 2 ![1 / 2, -(k : ℝ)],
     WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![1, -1]}
  have hk_real : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  let P : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧
      |x 1| ≤ 1 + 2 * ((k : ℝ) - 1) * x 0 ∧ |x 1| ≤ 1 + 2 * ((k : ℝ) - 1) * (1 - x 0)}
  have hP_conv : Convex ℝ P := fun x hx y hy a b ha hb hab ↦ by
    have hbd : ∀ c d : ℝ, |x 1| ≤ c → |y 1| ≤ d → |a * x 1 + b * y 1| ≤ a * c + b * d :=
      fun c d hxc hyd ↦ (abs_add_le _ _).trans <| by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        exact add_le_add (mul_le_mul_of_nonneg_left hxc ha) (mul_le_mul_of_nonneg_left hyd hb)
    simp only [P, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2.1, hy.2.1],
      (hbd _ _ hx.2.2.1 hy.2.2.1).trans_eq (by linear_combination hab),
      (hbd _ _ hx.2.2.2 hy.2.2.2).trans_eq (by linear_combination (1 + 2 * ((k : ℝ) - 1)) * hab)⟩
  have hKP : K = P := by
    refine Subset.antisymm (convexHull_min ?_ hP_conv) (fun x hx ↦ ?_)
    · rintro _ (rfl | rfl | rfl | rfl | rfl | rfl) <;>
        simp only [P, Set.mem_ofPred_eq, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
        exact ⟨by norm_num, by norm_num,
          by rw [abs_le]; constructor <;> linarith,
          by rw [abs_le]; constructor <;> linarith⟩
    · have hsub : V ⊆ K := subset_convexHull ℝ V
      have hx_eq : x = WithLp.toLp 2 ![x 0, x 1] := by ext j; fin_cases j <;> rfl
      rw [hx_eq]
      by_cases hxhalf : x 0 ≤ 1 / 2
      · exact mem_convex_of_vert_seg (a := 0) (b := 1 / 2) (c := 1) (d := (k : ℝ))
          (convex_convexHull ℝ V) (hsub (by simp [V])) (hsub (by simp [V])) (hsub (by simp [V]))
          (hsub (by simp [V])) (t := 2 * x 0) (by linarith [hx.1]) (by linarith) (by ring)
          (by nlinarith [hx.1]) (by linarith [hx.2.2.1])
      · exact mem_convex_of_vert_seg (a := 1) (b := 1 / 2) (c := 1) (d := (k : ℝ))
          (convex_convexHull ℝ V) (hsub (by simp [V])) (hsub (by simp [V])) (hsub (by simp [V]))
          (hsub (by simp [V])) (t := 2 * (1 - x 0)) (by linarith [hx.2.1]) (by linarith) (by ring)
          (by nlinarith [hx.2.1]) (by linarith [hx.2.2.2])
  have hKbody : IsConvexBody K := by
    refine ⟨convex_convexHull ℝ V, (Set.toFinite V).isCompact_convexHull ℝ,
      ⟨WithLp.toLp 2 ![1 / 2, 0], interior_maximal (t := Metric.ball (WithLp.toLp 2 ![1 / 2, 0])
        (1 / 4 : ℝ)) (fun x hx ↦ ?_) isOpen_ball
        (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))⟩⟩
    rw [hKP]
    have hdist : ‖x - WithLp.toLp 2 ![1 / 2, 0]‖ < 1 / 4 := by simpa [dist_eq_norm] using hx
    have hx0 : |x 0 - 1 / 2| < 1 / 4 := by
      have h := (PiLp.norm_apply_le (x - WithLp.toLp 2 ![1 / 2, 0]) 0).trans_lt hdist
      rw [Real.norm_eq_abs] at h
      exact h
    have hx1 : |x 1| < 1 / 4 := by
      have h := (PiLp.norm_apply_le (x - WithLp.toLp 2 ![1 / 2, 0]) 1).trans_lt hdist
      rw [Real.norm_eq_abs] at h
      simpa using (show |x 1 - 0| < 1 / 4 from h)
    have h0' := abs_lt.mp hx0
    exact ⟨by linarith, by linarith, by nlinarith, by nlinarith⟩
  have h0ne : (0 : Fin 2) ≠ lastIdx 2 := fun h ↦ by
    have := congrArg Fin.val h; rw [lastIdx_val] at this; norm_num at this
  have h1eq : (1 : Fin 2) = lastIdx 2 := Fin.ext (by rw [lastIdx_val]; rfl)
  have hline : ∀ (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
      (embedHyperplane 2 (projCoord 2 x) + t • lastBasisVec 2) 0 = x 0 ∧
      (embedHyperplane 2 (projCoord 2 x) + t • lastBasisVec 2) 1 = t := fun x t ↦ by
    constructor
    · rw [PiLp.add_apply, PiLp.smul_apply, embedHyperplane_apply, lastBasisVec_apply]
      simp [h0ne]; rfl
    · rw [PiLp.add_apply, PiLp.smul_apply, embedHyperplane_apply, lastBasisVec_apply]
      simp [h1eq]
  have hsym : steinerSymm 2 K = K := by
    ext x; rw [mem_steinerSymm_iff, hKP]
    refine ⟨fun ⟨t₁, t₂, ht₁, ht₂, htx⟩ ↦ ?_, fun hx ↦ ⟨x 1, -x 1,
      by rwa [show embedHyperplane 2 (projCoord 2 x) + x 1 • lastBasisVec 2 = x from
        embedHyperplane_add_lastIdx_smul 2 x],
      ⟨(hline x (-x 1)).1.symm ▸ hx.1, (hline x (-x 1)).1.symm ▸ hx.2.1,
        by rw [(hline x (-x 1)).1, (hline x (-x 1)).2, abs_neg]; exact hx.2.2.1,
        by rw [(hline x (-x 1)).1, (hline x (-x 1)).2, abs_neg]; exact hx.2.2.2⟩,
      by change x 1 = (x 1 - -x 1) / 2; ring⟩⟩
    have h1 := hline x t₁; have h2 := hline x t₂
    have habs : |x 1| ≤ (|t₁| + |t₂|) / 2 := by
      rw [show x 1 = (t₁ - t₂) / 2 from htx, abs_div, abs_two]
      exact div_le_div_of_nonneg_right (abs_sub t₁ t₂) two_pos.le
    exact ⟨h1.1 ▸ ht₁.1, h1.1 ▸ ht₁.2.1,
      habs.trans (by linarith [h1.1 ▸ h1.2 ▸ ht₁.2.2.1, h2.1 ▸ h2.2 ▸ ht₂.2.2.1]),
      habs.trans (by linarith [h1.1 ▸ h1.2 ▸ ht₁.2.2.2, h2.1 ▸ h2.2 ▸ ht₂.2.2.2])⟩
  have h0P : (0 : EuclideanSpace ℝ (Fin 1)) ∈ projCoord 2 '' K :=
    ⟨WithLp.toLp 2 ![0, 1], subset_convexHull ℝ V (by simp [V]), by ext i; fin_cases i; rfl⟩
  have hM1 : steinerMaxIntHeight 2 K = 1 := by
    have h1mem : 1 ∈ {m : ℕ | ∃ z : Fin 2 → ℤ,
        intVecToEuclidean 2 z ∈ steinerSymm 2 K ∧ z (lastIdx 2) = (m : ℤ)} :=
      ⟨![0, 1], hsym.symm ▸ by
        have hmemV : WithLp.toLp 2 ![0, 1] ∈ K := subset_convexHull ℝ V (by simp [V])
        convert hmemV using 1
        ext j; fin_cases j <;> simp [intVecToEuclidean_apply], rfl⟩
    refine le_antisymm (csSup_le ⟨1, h1mem⟩ fun m ⟨z, hzS, hzm⟩ ↦ ?_)
      (le_csSup (bddAbove_steinerMaxIntHeight_set hKbody.isBounded) h1mem)
    rw [hsym, hKP] at hzS
    have h0' : (0 : ℝ) ≤ (z 0 : ℝ) := by simpa [intVecToEuclidean_apply] using hzS.1
    have h1' : (z 0 : ℝ) ≤ 1 := by simpa [intVecToEuclidean_apply] using hzS.2.1
    have hz0_ge : (0 : ℤ) ≤ z 0 := by exact_mod_cast h0'
    have hz0_le : z 0 ≤ 1 := by exact_mod_cast h1'
    have habs : |(z 1 : ℝ)| ≤ 1 := by
      rcases (show z 0 = 0 ∨ z 0 = 1 by omega) with hz0 | hz0
      · simpa [intVecToEuclidean_apply, hz0] using hzS.2.2.1
      · simpa [intVecToEuclidean_apply, hz0] using hzS.2.2.2
    have hzm' : (z 1 : ℝ) = (m : ℝ) := by exact_mod_cast hzm
    exact_mod_cast (show (m : ℝ) ≤ 1 by linarith [(abs_le.mp habs).2])
  have hcube_pos : 0 < steinerCubeSliceCount 2 K k := by
    rw [steinerCubeSliceCount_eq_add_cube,
      latticePointCount_pos_iff ((isBounded_steinerSlice (isBounded_steinerSymm hKbody.isBounded)
        (k : ℝ)).add (isBounded_openSymmUnitCube 1))]
    refine ⟨0, WithLp.toLp 2 ![1 / 2], ?_, WithLp.toLp 2 ![-(1 / 2)],
      fun i ↦ by fin_cases i; norm_num, by ext i; fin_cases i; simp⟩
    rw [mem_steinerSlice_iff, hsym]
    have hmemV : WithLp.toLp 2 ![1 / 2, (k : ℝ)] ∈ K := subset_convexHull ℝ V (by simp [V])
    convert hmemV using 1
    ext j; fin_cases j <;>
      rw [PiLp.add_apply, PiLp.smul_apply, embedHyperplane_apply, lastBasisVec_apply]
    · simp [h0ne]
    · simp [← h1eq]
  exact ⟨hKbody, hsym, h0P, hM1, hcube_pos⟩

end HorizontalSlices

/-! ### 4. Lemma `lem:Existencem0` and Remark `rmk:m0(p)>1` -/

section ExistenceM0

variable {n : ℕ} [NeZero n] {K : Set (EuclideanSpace ℝ (Fin n))}

/-- Summability of `k ↦ p * k ^ (p - 1) * \tilde{f}(k)` for compact convex `K`. -/
theorem summable_rpow_mul_steinerCubeSliceCount (hKc : IsCompact K) (hKconv : Convex ℝ K)
    (p : ℝ) :
    Summable (fun k : ℕ ↦ p * (k : ℝ) ^ (p - 1) * (steinerCubeSliceCount n K k : ℝ)) := by
  let N : ℕ := ⌊max (sSup ((fun y ↦ fiberLength n K y / 2) '' (projCoord n '' K))) 0⌋₊ + 1
  refine summable_of_ne_finset_zero (s := Finset.range N) fun k hk ↦ ?_
  have hlt : sSup ((fun y ↦ fiberLength n K y / 2) '' (projCoord n '' K)) < (k : ℝ) := by
    have hkN : N ≤ k := Nat.le_of_not_lt (Finset.mem_range.not.mp hk)
    calc sSup ((fun y ↦ fiberLength n K y / 2) '' (projCoord n '' K))
        ≤ max (sSup ((fun y ↦ fiberLength n K y / 2) '' (projCoord n '' K))) 0 := le_max_left _ _
      _ < (N : ℝ) := by push_cast [N]; exact Nat.lt_floor_add_one _
      _ ≤ (k : ℝ) := by exact_mod_cast hkN
  rw [steinerCubeSliceCount_eq_zero_of_gt_half_sSup hKc hKconv hlt, Nat.cast_zero, mul_zero]

/-- Finite-sum truncation of `∑' k : ℕ, p * k ^ (p - 1) * \tilde{f}(k)` above any vanishing cutoff
`N`. -/
theorem tsum_rpow_mul_steinerCubeSliceCount_eq_sum
    {N : ℕ} (hN : ∀ k : ℕ, N ≤ k → steinerCubeSliceCount n K k = 0) (p : ℝ) :
    ∑' k : ℕ, p * (k : ℝ) ^ (p - 1) * (steinerCubeSliceCount n K k : ℝ) =
      ∑ k ∈ Finset.range N, p * (k : ℝ) ^ (p - 1) * (steinerCubeSliceCount n K k : ℝ) :=
  tsum_eq_sum fun k hk ↦ by
    rw [hN k (Nat.le_of_not_lt (Finset.mem_range.not.mp hk)), Nat.cast_zero, mul_zero]

private theorem continuousOn_rpow_mul_discreteBetaSum {n : ℕ} (hn : 2 ≤ n) (p : ℝ) :
    ContinuousOn (fun x : ℝ ↦ x ^ p * discreteBetaSum n x p) (Ioi 0) := by
  intro x₀ hx₀
  set N : ℕ := ⌊x₀⌋₊ + 1
  have hN : x₀ < (N : ℝ) := by push_cast [N]; exact Nat.lt_floor_add_one x₀
  let f : ℕ → ℝ → ℝ := fun k x ↦ p * (max (1 - (k : ℝ) / x) 0) ^ (n - 1) * (k : ℝ) ^ (p - 1)
  have hf_cont : ∀ k, ContinuousAt (f k) x₀ := fun k ↦
    (continuousAt_const.mul (((continuousAt_const.sub
      (continuousAt_const.div continuousAt_id (mem_Ioi.mp hx₀).ne')).max
      continuousAt_const).pow (n - 1))).mul continuousAt_const
  have hH_cont : ContinuousAt (fun x ↦ ∑ k ∈ Finset.range (N + 1), f k x) x₀ := by
    induction (Finset.range (N + 1)) using Finset.cons_induction with
    | empty => simpa using continuousAt_const
    | cons a s ha ih =>
      simp only [Finset.sum_cons]; exact (hf_cont a).add ih
  have heq : (fun x : ℝ ↦ x ^ p * discreteBetaSum n x p) =ᶠ[𝓝 x₀]
      (fun x ↦ ∑ k ∈ Finset.range (N + 1), f k x) := by
    filter_upwards [(isOpen_Ioo (a := (0 : ℝ)) (b := (N : ℝ))).mem_nhds ⟨hx₀, hN⟩] with x hx
    rw [rpow_mul_discreteBetaSum n hx.1 p]
    have hsub : Finset.range (⌊x⌋₊ + 1) ⊆ Finset.range (N + 1) := Finset.range_mono
      (Nat.add_le_add_right ((Nat.floor_mono hx.2.le).trans_eq (Nat.floor_natCast N)) 1)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : (k : ℝ) ≤ x :=
        (Nat.le_floor_iff hx.1.le).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      dsimp only [f]; rw [max_eq_left (sub_nonneg.mpr ((div_le_one hx.1).mpr hkm))]
    · intro k _ hk_not
      have hlt : x < (k : ℝ) := (Nat.lt_floor_add_one x).trans_le
        (by exact_mod_cast Nat.le_of_not_lt (Finset.mem_range.not.mp hk_not))
      dsimp only [f]
      rw [max_eq_right (sub_nonpos.mpr ((one_le_div hx.1).mpr hlt.le)),
        zero_pow (show n - 1 ≠ 0 by omega), mul_zero, zero_mul]
  exact (hH_cont.congr heq.symm).continuousWithinAt

/-- **Lemma `lem:Existencem0` & Remark `rmk:m0(p)>1`**: for any convex body `K ⊆ ℝ^n`
(`[NeZero n]`) with `0 ∈ P_{e_n^\perp}(K)` satisfying hypotheses `(H)` (fiber-lattice maximality
at `0` and `M ≥ 1`), and any `p ≥ 1`, there exists `m_0 ≥ M` with `m_0 > 1` such that
`m_0 ^ p * B_{m_0}(p) = G_{n-1}(P_{e_n^\perp}(K))⁻¹ * ∑' k, p k^{p-1} \tilde{f}(k)`. -/
theorem exists_m0 (hK : IsConvexBody K)
    (h0P : (0 : EuclideanSpace ℝ (Fin (n - 1))) ∈ projCoord n '' K)
    (hmax : ∀ z : Fin (n - 1) → ℤ, intVecToEuclidean (n - 1) z ∈ projCoord n '' K →
      fiberLatticeCount n (steinerSymm n K) (intVecToEuclidean (n - 1) z) ≤
        fiberLatticeCount n (steinerSymm n K) 0)
    (hM : 1 ≤ steinerMaxHeight n K) {p : ℝ} (hp : 1 ≤ p) :
    ∃ m₀ : ℝ, steinerMaxHeight n K ≤ m₀ ∧ 1 < m₀ ∧
      m₀ ^ p * discreteBetaSum n m₀ p =
        (latticePointCount (n - 1) (projCoord n '' K) : ℝ)⁻¹ *
          ∑' k : ℕ, p * (k : ℝ) ^ (p - 1) * (steinerCubeSliceCount n K k : ℝ) := by
  set M := steinerMaxIntHeight n K
  have hM_eq : steinerMaxHeight n K = (M : ℝ) := steinerMaxHeight_eq_natCast hK.isBounded h0P
  have hM_pos : 1 ≤ M := by exact_mod_cast (hM_eq ▸ hM)
  have hM_eq_floor : M = ⌊fiberLength n K 0 / 2⌋₊ :=
    steinerMaxIntHeight_eq_floor_half_fiberLength_zero hK.isCompact hK.convex h0P hmax
  rcases Nat.eq_or_lt_of_le (NeZero.one_le (n := n)) with hn1 | hn2
  · subst hn1
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
    refine ⟨(M : ℝ) + 1 / 2, by rw [hM_eq]; linarith, by linarith, ?_⟩
    have hm0_pos : (0 : ℝ) < (M : ℝ) + 1 / 2 := by positivity
    have hfl : ⌊(M : ℝ) + 1 / 2⌋₊ = M :=
      (Nat.floor_eq_iff hm0_pos.le).mpr ⟨by linarith, by linarith⟩
    have heq0 : ∀ y : EuclideanSpace ℝ (Fin (1 - 1)), y = 0 := fun y ↦ by ext i; exact Fin.elim0 i
    have hP_eq : projCoord 1 '' K = {0} := by
      ext y; rw [heq0 y]; simp [h0P]
    have hcube : openSymmUnitCube 0 = {0} := by
      ext y; rw [heq0 y]; simp
    have hslice_eq : ∀ k : ℕ, steinerCubeSliceCount 1 K k = if k ≤ M then 1 else 0 := fun k ↦ by
      rw [steinerCubeSliceCount_eq_add_cube,
        steinerSlice_steinerSymm_eq_superlevel hK.isCompact hK.convex (k : ℝ)]
      by_cases hk : k ≤ M
      · have hle : |(k : ℝ)| ≤ fiberLength 1 K 0 / 2 := by
          rw [abs_of_nonneg (Nat.cast_nonneg k)]
          exact (by exact_mod_cast hk : (k : ℝ) ≤ (M : ℝ)).trans
            (hM_eq_floor ▸ Nat.floor_le (div_nonneg (fiberLength_nonneg K 0) two_pos.le))
        have hs : {y ∈ projCoord 1 '' K | |(k : ℝ)| ≤ fiberLength 1 K y / 2} = {0} := by
          ext y; rw [heq0 y]
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, iff_true]
          exact ⟨h0P, hle⟩
        rw [ite_eq_left_iff.mpr fun h ↦ (h hk).elim, hs, hcube, singleton_add_singleton, add_zero,
          latticePointCount_singleton_zero]
      · have hgt : fiberLength 1 K 0 / 2 < (k : ℝ) :=
          (hM_eq_floor ▸ Nat.lt_floor_add_one _).trans_le
            (by exact_mod_cast (show M + 1 ≤ k by omega))
        have hs : {y ∈ projCoord 1 '' K | |(k : ℝ)| ≤ fiberLength 1 K y / 2} = ∅ := by
          ext y; rw [heq0 y]
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
          intro _; rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]; exact hgt
        rw [ite_eq_right_iff.mpr fun h ↦ (hk h).elim, hs, empty_add, latticePointCount_empty]
    rw [rpow_mul_discreteBetaSum 1 hm0_pos p, hfl, hP_eq, latticePointCount_singleton_zero,
      Nat.cast_one, inv_one, one_mul,
      tsum_rpow_mul_steinerCubeSliceCount_eq_sum (N := M + 1) (fun k hk ↦ by
        rw [hslice_eq k, ite_eq_right_iff.mpr (by omega)]) p]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hslice_eq k,
      ite_eq_left_iff.mpr fun h ↦ (h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).elim]
    simp
  · have hn2' : 2 ≤ n := hn2
    set G := (latticePointCount (n - 1) (projCoord n '' K) : ℝ)
    have hG_pos : 0 < G := Nat.cast_pos.mpr
      (steinerSymm_inter_int_nonempty_and_fiberLatticeCount_pos_of_zero_mem_projCoord
        hK.isBounded h0P).2.2.1
    let term : ℕ → ℝ := fun k ↦ p * (k : ℝ) ^ (p - 1) * (steinerCubeSliceCount n K k : ℝ)
    have hterm_nn : ∀ k, 0 ≤ term k := fun k ↦
      mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg k) _))
        (Nat.cast_nonneg _)
    have hsumm : Summable term := summable_rpow_mul_steinerCubeSliceCount hK.isCompact hK.convex p
    set S : ℝ := G⁻¹ * ∑' k : ℕ, term k
    let hp_fun : ℝ → ℝ := fun x ↦ x ^ p * discreteBetaSum n x p
    have hf1_pos : 1 ≤ steinerCubeSliceCount n K 1 := by
      have hs := Icc_zero_steinerMaxHeight_subset_support_steinerSliceCount hK.isCompact hK.convex
        h0P ⟨zero_le_one, hM⟩
      rw [Function.mem_support, Nat.cast_ne_zero] at hs
      have hle := steinerSliceCount_le_steinerCubeSliceCount hK.isBounded 1
      have : steinerCubeSliceCount n K ((1 : ℕ) : ℝ) = steinerCubeSliceCount n K 1 := by simp
      omega
    have hhp1_lt : hp_fun 1 < S := by
      rcases eq_or_lt_of_le hp with rfl | hp1
      · have h1 : hp_fun 1 = 1 := by
          simp [hp_fun, discreteBetaSum_one_of_le_one hn2' zero_lt_one le_rfl]
        have h0_ge : G ≤ (steinerCubeSliceCount n K 0 : ℝ) := Nat.cast_le.mpr <| by
          simpa [steinerSliceCount_zero] using
            steinerSliceCount_le_steinerCubeSliceCount hK.isBounded 0
        have hsum_ge : term 0 + term 1 ≤ ∑' k : ℕ, term k := by
          simpa using hsumm.sum_le_tsum ({0, 1} : Finset ℕ) fun k _ ↦ hterm_nn k
        have ht0 : term 0 = (steinerCubeSliceCount n K 0 : ℝ) := by simp [term]
        have ht1 : (1 : ℝ) ≤ term 1 := by
          simp only [term, Nat.cast_one, sub_self, Real.rpow_zero, mul_one, one_mul]
          exact_mod_cast hf1_pos
        rw [h1, show S = G⁻¹ * ∑' k : ℕ, term k from rfl, inv_mul_eq_div, one_lt_div hG_pos]
        linarith
      · have h1 : hp_fun 1 = 0 := by
          simp [hp_fun, discreteBetaSum_eq_zero_of_le_one hn2' hp1 zero_lt_one le_rfl]
        have ht1 : 0 < term 1 := by
          have : (0 : ℝ) < (steinerCubeSliceCount n K 1 : ℝ) := by exact_mod_cast hf1_pos
          simp only [term, Nat.cast_one, Real.one_rpow, mul_one]; positivity
        rw [h1]
        exact mul_pos (inv_pos.mpr hG_pos)
          (lt_of_lt_of_le ht1 (hsumm.le_tsum 1 fun k _ ↦ hterm_nn k))
    have hlim_top : Tendsto hp_fun atTop atTop :=
      (tendsto_rpow_atTop (lt_of_lt_of_le zero_lt_one hp)).atTop_mul_pos
        (inv_pos.mpr (realBinom_pos (n - 1) (by linarith))) (tendsto_discreteBetaSum n hp)
    obtain ⟨b, hb1, hSb⟩ := ((eventually_gt_atTop (1 : ℝ)).and
      (hlim_top.eventually_ge_atTop S)).exists
    obtain ⟨m₀, ⟨hm0_ge, _⟩, hm0_eq⟩ := intermediate_value_Icc hb1.le
      ((continuousOn_rpow_mul_discreteBetaSum hn2' p).mono fun x hx ↦
        lt_of_lt_of_le zero_lt_one hx.1) ⟨hhp1_lt.le, hSb⟩
    have hm0_gt1 : 1 < m₀ := lt_of_le_of_ne hm0_ge fun h ↦ hhp1_lt.ne (h ▸ hm0_eq)
    have hM_le_m0 : steinerMaxHeight n K ≤ m₀ := by
      rw [hM_eq]; by_contra hlt; push Not at hlt
      have hm0_pos : 0 < m₀ := zero_lt_one.trans hm0_gt1
      have hM_mem := steinerMaxHeight_smul_lastBasisVec_mem_steinerSymm hK.isCompact hK.convex
        h0P hmax
      have hm0_mem : m₀ • lastBasisVec n ∈ steinerSymm n K := by
        have h0S : (0 : EuclideanSpace ℝ (Fin n)) ∈ steinerSymm n K := by
          simpa [mem_fiberSlice_iff] using zero_mem_fiberSlice_steinerSymm h0P
        have hM_rpos : (0 : ℝ) < (M : ℝ) := by positivity
        convert convex_steinerSymm hK.convex h0S hM_mem
          (sub_nonneg.mpr ((div_le_one hM_rpos).mpr hlt.le)) (div_nonneg hm0_pos.le hM_rpos.le)
          (sub_add_cancel 1 _) using 1
        rw [smul_zero, zero_add, smul_smul, div_mul_cancel₀ _ hM_rpos.ne']
      have hslice_ge : ∀ k ∈ Finset.range (⌊m₀⌋₊ + 1),
          (1 - (k : ℝ) / m₀) ^ (n - 1) * G ≤ (steinerCubeSliceCount n K k : ℝ) := by
        intro k hk
        set lam : ℝ := (k : ℝ) / m₀
        have hlam0 : 0 ≤ lam := div_nonneg (Nat.cast_nonneg k) hm0_pos.le
        have hlam1 : lam ≤ 1 := (div_le_one hm0_pos).mpr
          ((Nat.le_floor_iff hm0_pos.le).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
        have hsub : (1 - lam) • (projCoord n '' K) + lam • {(0 : EuclideanSpace ℝ (Fin (n - 1)))} +
            openSymmUnitCube (n - 1) ⊆
            steinerSlice n (steinerSymm n K) (k : ℝ) + openSymmUnitCube (n - 1) := by
          refine add_subset_add_right ?_
          rintro _ ⟨_, ⟨y, hyP, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
          dsimp only
          rw [mem_singleton_iff.mp hw, smul_zero, add_zero, mem_steinerSlice_iff]
          convert convex_steinerSymm hK.convex
            (by simpa [mem_fiberSlice_iff] using zero_mem_fiberSlice_steinerSymm hyP)
            hm0_mem (sub_nonneg.mpr hlam1) hlam0 (sub_add_cancel 1 lam) using 1
          rw [map_smul, smul_smul]; dsimp only [lam]; rw [div_mul_cancel₀ _ hm0_pos.ne']
        have hbm := discrete_brunn_minkowski_of_le (n := n - 1) (by omega) hlam0 hlam1
          ⟨0, h0P⟩ (isBounded_projCoord hK.isBounded) ⟨0, mem_singleton 0⟩
          Bornology.isBounded_singleton
        have hmono : (latticePointCount (n - 1) ((1 - lam) • (projCoord n '' K) +
            lam • {(0 : EuclideanSpace ℝ (Fin (n - 1)))} + openSymmUnitCube (n - 1)) : ℝ) ≤
            (steinerCubeSliceCount n K k : ℝ) := by
          rw [steinerCubeSliceCount_eq_add_cube]
          exact_mod_cast latticePointCount_mono hsub
            ((isBounded_steinerSlice (isBounded_steinerSymm hK.isBounded) (k : ℝ)).add
              (isBounded_openSymmUnitCube _))
        have hpow_le : (1 - lam) * G ^ (1 / ((n - 1 : ℕ) : ℝ)) ≤
            (steinerCubeSliceCount n K k : ℝ) ^ (1 / ((n - 1 : ℕ) : ℝ)) :=
          le_trans (le_add_of_nonneg_right
              (mul_nonneg hlam0 (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
            (hbm.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hmono (by positivity)))
        have hrpow_cancel : ∀ x : ℝ, 0 ≤ x → (x ^ (1 / ((n - 1 : ℕ) : ℝ))) ^ (n - 1) = x :=
          fun x hx ↦ by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx,
              one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
        have hraised := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hlam1)
          (Real.rpow_nonneg hG_pos.le _)) hpow_le (n - 1)
        rwa [mul_pow, hrpow_cancel G hG_pos.le, hrpow_cancel _ (Nat.cast_nonneg _)] at hraised
      have hsum_le : G * hp_fun m₀ ≤ ∑ k ∈ Finset.range (⌊m₀⌋₊ + 1), term k := by
        dsimp only [hp_fun]
        rw [rpow_mul_discreteBetaSum n hm0_pos p, Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have h := mul_le_mul_of_nonneg_left (hslice_ge k hk)
          (mul_nonneg (by linarith : (0 : ℝ) ≤ p) (Real.rpow_nonneg (Nat.cast_nonneg k) (p - 1)))
        dsimp only [term]; linarith
      have hM_notMem : M ∉ Finset.range (⌊m₀⌋₊ + 1) := by
        rw [Finset.mem_range, not_lt, Nat.succ_le_iff]; exact (Nat.floor_lt hm0_pos.le).mpr hlt
      have hM_term_pos : 0 < term M := by
        have hM_supp := Icc_zero_steinerMaxHeight_subset_support_steinerSliceCount hK.isCompact
          hK.convex h0P ⟨Nat.cast_nonneg M, hM_eq.ge⟩
        rw [Function.mem_support, Nat.cast_ne_zero] at hM_supp
        have hM_cube : 0 < (steinerCubeSliceCount n K M : ℝ) := Nat.cast_pos.mpr
          (lt_of_lt_of_le (Nat.pos_of_ne_zero hM_supp)
            (steinerSliceCount_le_steinerCubeSliceCount hK.isBounded (M : ℝ)))
        exact mul_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos (by positivity) _)) hM_cube
      have hstrict : ∑ k ∈ Finset.range (⌊m₀⌋₊ + 1), term k < ∑' k : ℕ, term k := by
        have hle := hsumm.sum_le_tsum (insert M (Finset.range (⌊m₀⌋₊ + 1))) fun k _ ↦ hterm_nn k
        rw [Finset.sum_insert hM_notMem] at hle; linarith
      have hGS : G * hp_fun m₀ = ∑' k : ℕ, term k := by
        rw [show hp_fun m₀ = S from hm0_eq]; dsimp only [S]; rw [mul_inv_cancel_left₀ hG_pos.ne']
      linarith
    exact ⟨m₀, hM_le_m0, hm0_gt1, hm0_eq⟩

end ExistenceM0

end Papers.arxiv_2509_14986
