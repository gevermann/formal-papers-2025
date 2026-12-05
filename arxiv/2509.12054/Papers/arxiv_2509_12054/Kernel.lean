module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Valentin Skvortsov,
"Analogues of s-potential and s-energy of mass distribution on Cantor dyadic group and their
relation to Hausdorff dimension", arXiv:2509.12054 (v1), https://arxiv.org/abs/2509.12054.
Original paper copyright (c) 2025 Valentin Skvortsov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See Papers/arxiv-2509.12054/README.md.
-/

public import Papers.arxiv_2509_12054.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Dyadic `s`-Kernels, Haar Integrability, and Truncated Potential/Energy Convergence

This module formalizes in Lean 4 (with standard axioms) the properties of the dyadic `s`-kernel
`rieszKernel`, its truncations `truncRieszKernel`, and its coset-constant Walsh polynomial
companion `walshPolyKernel` from Section 3 and the opening of Section 4 of Valentin Skvortsov,
*Analogues of `s`-potential and `s`-energy of mass distribution on Cantor dyadic group and their
relation to Hausdorff dimension* (`arXiv:2509.12054v1`).

All declarations live strictly in `namespace Papers.«arxiv-2509.12054»`.
-/

public section

namespace Papers.arxiv_2509_12054

open CantorDyadicGroup Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. Dyadic `s`-Kernel, Truncated Kernels, and Walsh Polynomial Companion -/

private theorem ofReal_two_inv_pow (n : ℕ) :
    ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) = (2 : ℝ≥0∞)⁻¹ ^ n := by
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
    ENNReal.ofReal_ofNat]

private theorem two_inv_pow_pos (n : ℕ) : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ ^ n :=
  ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) n

private theorem measurableSet_dyadicSecondCoset (n : ℕ) :
    MeasurableSet (dyadicSecondCoset n) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [dyadicSecondCoset_eq_sdiff (Nat.pos_of_ne_zero hn0), dyadicFirstCoset_def,
      dyadicFirstCoset_def]
    exact (measurableSet_dyadicSubgroup (n - 1)).diff (measurableSet_dyadicSubgroup n)

private theorem zero_notMem_dyadicSecondCoset (n : ℕ) :
    (0 : CantorDyadicGroup) ∉ dyadicSecondCoset n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · intro h0; have h1 := ((mem_dyadicSecondCoset_iff (Nat.pos_of_ne_zero hn0)).mp h0).2; simp at h1

private theorem firstNonzero_eq_sub_one_of_mem_dyadicSecondCoset {n : ℕ} (hn : 1 ≤ n)
    {x : CantorDyadicGroup} (hx : x ∈ dyadicSecondCoset n) : firstNonzero x = n - 1 := by
  have hx0 : x ≠ 0 := fun h ↦ zero_notMem_dyadicSecondCoset n (h ▸ hx)
  by_contra hne
  exact disjoint_left.mp (pairwise_disjoint_dyadicSecondCoset (by omega : firstNonzero x + 1 ≠ n))
    (mem_dyadicSecondCoset_firstNonzero_succ hx0) hx

private theorem mem_dyadicSubgroup_iff_le_firstNonzero {n : ℕ} {x : CantorDyadicGroup}
    (hx0 : x ≠ 0) : x ∈ dyadicSubgroup n ↔ n ≤ firstNonzero x := by
  rw [mem_dyadicSubgroup_iff]
  refine ⟨fun h ↦ le_of_not_gt fun hlt ↦ ?_,
    fun h i hi ↦ apply_eq_zero_of_lt_firstNonzero (hi.trans_le h)⟩
  have h0 := h (firstNonzero x) hlt; rw [apply_firstNonzero_eq_one hx0] at h0
  exact (by decide : (1 : ZMod 2) ≠ 0) h0

private theorem measurable_firstNonzero : Measurable firstNonzero := by
  have hge : ∀ k : ℕ, MeasurableSet {x : CantorDyadicGroup | k ≤ firstNonzero x} := fun k ↦ by
    rcases k with _ | m
    · simp
    · have heq : {x : CantorDyadicGroup | m + 1 ≤ firstNonzero x} =
          (dyadicSubgroup (m + 1) : Set CantorDyadicGroup) \ {0} := by
        ext x; rcases eq_or_ne x 0 with rfl | hx0
        · simp
        · simp [hx0, mem_dyadicSubgroup_iff_le_firstNonzero hx0]
      exact heq ▸ (measurableSet_dyadicSubgroup (m + 1)).diff (MeasurableSet.singleton 0)
  intro S _
  have hS : firstNonzero ⁻¹' S =
      ⋃ k ∈ S, ({x | k ≤ firstNonzero x} \ {x | k + 1 ≤ firstNonzero x}) := by
    ext x; simp only [mem_preimage, mem_iUnion, Set.mem_sdiff, mem_ofPred_eq]
    exact ⟨fun hx ↦ ⟨firstNonzero x, hx, le_rfl, by omega⟩,
      fun ⟨k, hkS, h1, h2⟩ ↦ by rwa [show firstNonzero x = k by omega]⟩
  exact hS ▸ MeasurableSet.biUnion (Set.to_countable S) fun k _ ↦ (hge k).diff (hge (k + 1))

/-- On `dyadicSecondCoset n` (`1 ≤ n`), `rieszKernel s` takes value `2 ^ (s * (n - 1))`. -/
theorem rieszKernel_of_mem_dyadicSecondCoset (s : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {x : CantorDyadicGroup} (hx : x ∈ dyadicSecondCoset n) :
    rieszKernel s x = (2 : ℝ) ^ (s * ((n : ℝ) - 1)) := by
  have hx0 : x ≠ 0 := fun h ↦ zero_notMem_dyadicSecondCoset n (h ▸ hx)
  rw [rieszKernel_of_ne_zero s hx0, firstNonzero_eq_sub_one_of_mem_dyadicSecondCoset hn hx,
    Nat.cast_sub hn, Nat.cast_one]

/-- Nonnegativity of `rieszKernel s`. -/
theorem rieszKernel_nonneg (s : ℝ) (x : CantorDyadicGroup) : 0 ≤ rieszKernel s x := by
  rw [rieszKernel_def]; split_ifs <;> positivity

/-- Strict positivity of `rieszKernel s x` for `x ≠ 0`. -/
theorem rieszKernel_pos {s : ℝ} {x : CantorDyadicGroup} (hx : x ≠ 0) : 0 < rieszKernel s x := by
  rw [rieszKernel_of_ne_zero s hx]; positivity

/-- Symmetry of `rieszKernel s` under negation. -/
theorem rieszKernel_neg (s : ℝ) (x : CantorDyadicGroup) :
    rieszKernel s (-x) = rieszKernel s x := by
  rw [neg_eq_self]

/-- Symmetry of `rieszKernel s (x - y)` in `x` and `y`. -/
theorem rieszKernel_sub_comm (s : ℝ) (x y : CantorDyadicGroup) :
    rieszKernel s (x - y) = rieszKernel s (y - x) := by
  rw [← neg_sub y x, neg_eq_self]

/-- Borel measurability of `rieszKernel s`. -/
@[fun_prop] theorem measurable_rieszKernel (s : ℝ) : Measurable (rieszKernel s) := by
  rw [funext (rieszKernel_def s)]
  exact Measurable.ite (MeasurableSet.singleton 0) measurable_const
    ((continuous_const.rpow (continuous_const.mul (continuous_algebraMap ℕ ℝ))
      (fun _ ↦ Or.inl two_ne_zero)).measurable.comp measurable_firstNonzero)

/-- For `0 ≤ s` and nonzero `x ∈ dyadicFirstCoset n`, `2 ^ (n * s) ≤ rieszKernel s x`. -/
theorem two_rpow_le_rieszKernel {s : ℝ} (hs : 0 ≤ s) {n : ℕ} {x : CantorDyadicGroup}
    (hx : x ∈ dyadicFirstCoset n) (hx0 : x ≠ 0) : (2 : ℝ) ^ ((n : ℝ) * s) ≤ rieszKernel s x := by
  rw [dyadicFirstCoset_def] at hx
  rw [rieszKernel_of_ne_zero s hx0, mul_comm (n : ℝ) s]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr ((mem_dyadicSubgroup_iff_le_firstNonzero hx0).mp hx)) hs)

/-- The unpunctured lower bound `2 ^ (n * s) ≤ rieszKernel s x` fails on `dyadicFirstCoset n` for
every `s : ℝ` and `n : ℕ`, since `0 ∈ dyadicFirstCoset n` while `rieszKernel s 0 = 0`. -/
theorem not_forall_two_rpow_le_rieszKernel (s : ℝ) (n : ℕ) :
    ¬ (∀ x ∈ dyadicFirstCoset n, (2 : ℝ) ^ ((n : ℝ) * s) ≤ rieszKernel s x) := fun h ↦
  not_lt_of_ge (rieszKernel_zero s ▸ h 0 (by simp)) (by positivity)

/-- Nonnegativity of `truncRieszKernel s n`. -/
theorem truncRieszKernel_nonneg (s : ℝ) (n : ℕ) (x : CantorDyadicGroup) :
    0 ≤ truncRieszKernel s n x := by
  rw [truncRieszKernel_def]
  split_ifs <;> first | exact le_rfl | positivity | exact rieszKernel_nonneg s x

/-- For `0 ≤ s`, `truncRieszKernel s n` is bounded above by `rieszKernel s`. -/
theorem truncRieszKernel_le_rieszKernel {s : ℝ} (hs : 0 ≤ s) (n : ℕ) (x : CantorDyadicGroup) :
    truncRieszKernel s n x ≤ rieszKernel s x := by
  rw [truncRieszKernel_def]; split_ifs with hx0 hxn
  · simp [hx0]
  · exact two_rpow_le_rieszKernel hs (by rw [dyadicFirstCoset_def]; exact hxn) hx0
  · exact le_rfl

/-- Monotonicity of `n ↦ truncRieszKernel s n x` for `0 ≤ s`. -/
theorem monotone_truncRieszKernel {s : ℝ} (hs : 0 ≤ s) (x : CantorDyadicGroup) :
    Monotone (fun n ↦ truncRieszKernel s n x) := by
  intro m n hmn; dsimp only; rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · by_cases hxn : x ∈ dyadicSubgroup n
    · rw [truncRieszKernel_of_mem_dyadicSubgroup_of_ne_zero s (dyadicSubgroup_antitone hmn hxn) hx0,
        truncRieszKernel_of_mem_dyadicSubgroup_of_ne_zero s hxn hx0]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) hs)
    · rw [truncRieszKernel_of_notMem_dyadicSubgroup s hxn]
      exact truncRieszKernel_le_rieszKernel hs m x

/-- Pointwise convergence of `truncRieszKernel s n x` to `rieszKernel s x` as `n → ∞`. -/
theorem tendsto_truncRieszKernel (s : ℝ) (x : CantorDyadicGroup) :
    Tendsto (fun n ↦ truncRieszKernel s n x) atTop (𝓝 (rieszKernel s x)) := by
  refine tendsto_atTop_of_eventually_const (i₀ := firstNonzero x + 1) fun n hn ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · exact truncRieszKernel_of_notMem_dyadicSubgroup s
      (by rw [mem_dyadicSubgroup_iff_le_firstNonzero hx0]; omega)

/-- Borel measurability of `truncRieszKernel s n`. -/
@[fun_prop] theorem measurable_truncRieszKernel (s : ℝ) (n : ℕ) :
    Measurable (truncRieszKernel s n) := by
  rw [funext (truncRieszKernel_def s n)]
  exact Measurable.ite (MeasurableSet.singleton 0) measurable_const
    (Measurable.ite (measurableSet_dyadicSubgroup n) measurable_const (measurable_rieszKernel s))

/-- For `0 ≤ s`, `m ≤ n`, and nonzero `x ∈ dyadicFirstCoset m`,
`2 ^ (m * s) ≤ truncRieszKernel s n x`. -/
theorem two_rpow_le_truncRieszKernel {s : ℝ} (hs : 0 ≤ s) {m n : ℕ} (hmn : m ≤ n)
    {x : CantorDyadicGroup} (hx : x ∈ dyadicFirstCoset m) (hx0 : x ≠ 0) :
    (2 : ℝ) ^ ((m : ℝ) * s) ≤ truncRieszKernel s n x := by
  rw [dyadicFirstCoset_def] at hx
  exact (truncRieszKernel_of_mem_dyadicSubgroup_of_ne_zero s hx hx0).symm.trans_le
    (monotone_truncRieszKernel hs x hmn)

/-- The unpunctured lower bound `2 ^ (m * s) ≤ truncRieszKernel s n x` fails on
`dyadicFirstCoset m` for all `s : ℝ` and `m n : ℕ`, since `0 ∈ dyadicFirstCoset m` while
`truncRieszKernel s n 0 = 0`. -/
theorem not_forall_two_rpow_le_truncRieszKernel (s : ℝ) (m n : ℕ) :
    ¬ (∀ x ∈ dyadicFirstCoset m, (2 : ℝ) ^ ((m : ℝ) * s) ≤ truncRieszKernel s n x) := fun h ↦
  not_lt_of_ge (truncRieszKernel_zero s n ▸ h 0 (by simp)) (by positivity)

/-- Pointwise difference `walshPolyKernel s n x - truncRieszKernel s n x` supported at `0`. -/
theorem walshPolyKernel_sub_truncRieszKernel (s : ℝ) (n : ℕ) (x : CantorDyadicGroup) :
    walshPolyKernel s n x - truncRieszKernel s n x =
      @ite ℝ (x = 0) (Classical.propDecidable _) ((2 : ℝ) ^ ((n : ℝ) * s)) 0 := by
  rcases eq_or_ne x 0 with rfl | hx <;> simp [walshPolyKernel_eq_truncRieszKernel_of_ne_zero, *]

/-- Under any atomless measure `μ`, `truncRieszKernel s n =ᵐ[μ] walshPolyKernel s n`. -/
theorem truncRieszKernel_ae_eq_walshPolyKernel (s : ℝ) (n : ℕ)
    {μ : Measure CantorDyadicGroup} [NullSingletonClass μ] :
    truncRieszKernel s n =ᵐ[μ] walshPolyKernel s n := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : CantorDyadicGroup))] with x hx
  exact (walshPolyKernel_eq_truncRieszKernel_of_ne_zero s n hx).symm

/-- `walshPolyKernel s n` is constant on every level-`n` coset `dyadicCoset n x`. -/
theorem walshPolyKernel_eq_of_mem_dyadicCoset {n : ℕ} {x y : CantorDyadicGroup}
    (hy : y ∈ dyadicCoset n x) (s : ℝ) : walshPolyKernel s n y = walshPolyKernel s n x := by
  by_cases hxn : x ∈ dyadicSubgroup n
  · have hyn : y ∈ dyadicSubgroup n := mem_dyadicSubgroup_iff.mpr fun i hi ↦
      (mem_dyadicCoset_iff.mp hy i hi).trans (mem_dyadicSubgroup_iff.mp hxn i hi)
    rw [walshPolyKernel_of_mem_dyadicSubgroup s hyn, walshPolyKernel_of_mem_dyadicSubgroup s hxn]
  · have hyn : y ∉ dyadicSubgroup n := fun hyn ↦ hxn (mem_dyadicSubgroup_iff.mpr fun i hi ↦
      (mem_dyadicCoset_iff.mp hy i hi).symm.trans (mem_dyadicSubgroup_iff.mp hyn i hi))
    have hx0 : x ≠ 0 := fun h ↦ hxn (h ▸ (dyadicSubgroup n).zero_mem)
    have hklt := lt_of_not_ge ((mem_dyadicSubgroup_iff_le_firstNonzero hx0).not.mp hxn)
    have hy_shell : y ∈ dyadicSecondCoset (firstNonzero x + 1) := by
      rw [mem_dyadicSecondCoset_iff (Nat.le_add_left 1 _)]; simp only [Nat.add_sub_cancel]
      exact ⟨fun i hi ↦ (mem_dyadicCoset_iff.mp hy i (hi.trans hklt)).trans
          (apply_eq_zero_of_lt_firstNonzero hi),
        (mem_dyadicCoset_iff.mp hy _ hklt).trans (apply_firstNonzero_eq_one hx0)⟩
    rw [walshPolyKernel_of_notMem_dyadicSubgroup s hyn,
      walshPolyKernel_of_notMem_dyadicSubgroup s hxn,
      rieszKernel_of_mem_dyadicSecondCoset s (Nat.le_add_left 1 _) hy_shell,
      rieszKernel_of_ne_zero s hx0]
    push_cast; ring_nf

/-- Telescoping decomposition of `walshPolyKernel s n` (`1 ≤ n`) into indicators of
`dyadicSubgroup j` (`1 ≤ j ≤ n`). -/
theorem walshPolyKernel_eq_one_add_sum (s : ℝ) {n : ℕ} (hn : 1 ≤ n) (x : CantorDyadicGroup) :
    walshPolyKernel s n x = 1 + ∑ j ∈ Finset.Icc 1 n,
      ((2 : ℝ) ^ ((j : ℝ) * s) - (2 : ℝ) ^ (((j - 1 : ℕ) : ℝ) * s)) *
        (dyadicSubgroup j : Set CantorDyadicGroup).indicator 1 x := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    by_cases hx1 : x ∈ dyadicSubgroup 1
    · rw [walshPolyKernel_of_mem_dyadicSubgroup s hx1, indicator_of_mem hx1]; simp
    · rw [walshPolyKernel_of_notMem_dyadicSubgroup s hx1,
        rieszKernel_of_mem_dyadicSecondCoset s le_rfl
          (by rw [dyadicSecondCoset_eq_sdiff le_rfl, Nat.sub_self]
              exact ⟨by simp [dyadicFirstCoset_def], hx1⟩),
        indicator_of_notMem hx1]; simp
  | succ m hm ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hstep : 1 + ∑ j ∈ Finset.Icc 1 (m + 1),
        ((2 : ℝ) ^ ((j : ℝ) * s) - (2 : ℝ) ^ (((j - 1 : ℕ) : ℝ) * s)) *
          (dyadicSubgroup j : Set CantorDyadicGroup).indicator 1 x =
        walshPolyKernel s m x + ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * s) - (2 : ℝ) ^ ((m : ℝ) * s)) *
          (dyadicSubgroup (m + 1) : Set CantorDyadicGroup).indicator 1 x := by
      rw [hIcc, Finset.sum_insert (by simp)]; simp only [Nat.add_sub_cancel]; linarith [ih]
    rw [hstep]
    by_cases hxm1 : x ∈ dyadicSubgroup (m + 1)
    · rw [walshPolyKernel_of_mem_dyadicSubgroup s hxm1,
        walshPolyKernel_of_mem_dyadicSubgroup s (dyadicSubgroup_antitone (Nat.le_succ m) hxm1),
        indicator_of_mem hxm1]; simp
    · rw [indicator_of_notMem hxm1, mul_zero, add_zero,
        walshPolyKernel_of_notMem_dyadicSubgroup s hxm1]
      by_cases hxm : x ∈ dyadicSubgroup m
      · rw [walshPolyKernel_of_mem_dyadicSubgroup s hxm, rieszKernel_of_mem_dyadicSecondCoset s
          (Nat.le_add_left 1 m) (by rw [dyadicSecondCoset_succ]; exact ⟨hxm, hxm1⟩)]
        push_cast; ring_nf
      · rw [walshPolyKernel_of_notMem_dyadicSubgroup s hxm]

/-! ### 2. Haar Integrability of `ϕ_s` and Divergence at `s = 1` -/

private theorem lintegral_rieszKernel_haar_eq_tsum (s : ℝ) :
    ∫⁻ x, ENNReal.ofReal (rieszKernel s x) ∂haar =
      ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (s * (k : ℝ))) * (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := by
  rw [← lintegral_add_compl _ (MeasurableSet.singleton 0),
    setLIntegral_measure_zero _ _ (measure_singleton (0 : CantorDyadicGroup)), zero_add,
    compl_zero_eq_iUnion_dyadicSecondCoset,
    lintegral_iUnion (fun k ↦ measurableSet_dyadicSecondCoset (k + 1))
      (pairwise_disjoint_dyadicSecondCoset.comp_of_injective (add_left_injective 1))]
  refine tsum_congr fun k ↦ ?_
  have hcongr : EqOn (fun x ↦ ENNReal.ofReal (rieszKernel s x))
      (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ (s * (k : ℝ)))) (dyadicSecondCoset (k + 1)) :=
    fun x hx ↦ congrArg ENNReal.ofReal <| by
      rw [rieszKernel_of_mem_dyadicSecondCoset s (Nat.le_add_left 1 k) hx]; push_cast; ring_nf
  rw [setLIntegral_congr_fun (measurableSet_dyadicSecondCoset (k + 1)) hcongr,
    setLIntegral_const, haar_dyadicSecondCoset (Nat.le_add_left 1 k)]

/-- For `0 < s < 1`, `∫⁻ x, ofReal (rieszKernel s x) ∂haar = ofReal (2 - 2 ^ s)⁻¹`. -/
theorem lintegral_rieszKernel_haar {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∫⁻ x, ENNReal.ofReal (rieszKernel s x) ∂haar = ENNReal.ofReal ((2 - (2 : ℝ) ^ s)⁻¹) := by
  rw [lintegral_rieszKernel_haar_eq_tsum]
  let r : ℝ := (2 : ℝ) ^ s / 2
  have h1_lt : (1 : ℝ) < (2 : ℝ) ^ s := Real.one_lt_rpow (by norm_num) hs0
  have h2s_lt : (2 : ℝ) ^ s < 2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (x := 2) (by norm_num) hs1
  have hr0 : 0 ≤ r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hterm : ∀ k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (s * (k : ℝ))) * (2 : ℝ≥0∞)⁻¹ ^ (k + 1) =
      ENNReal.ofReal ((2 : ℝ)⁻¹ * r ^ k) := fun k ↦ by
    rw [← ofReal_two_inv_pow, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [Real.rpow_mul (by positivity), Real.rpow_natCast]; dsimp [r]; ring
  simp_rw [hterm]
  have hsum : Summable (fun k : ℕ ↦ (2 : ℝ)⁻¹ * r ^ k) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum, tsum_mul_left,
    tsum_geometric_of_lt_one hr0 hr1]
  congr 1; dsimp [r]; have hne : 2 - (2 : ℝ) ^ s ≠ 0 := by linarith
  field_simp [hne]

/-- For `0 < s < 1`, `rieszKernel s` is Bochner integrable with respect to `haar`. -/
theorem integrable_rieszKernel_haar {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Integrable (rieszKernel s) haar := by
  refine ⟨(measurable_rieszKernel s).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (rieszKernel_nonneg s)),
    lintegral_rieszKernel_haar hs0 hs1]
  exact ENNReal.ofReal_lt_top

/-- For `0 < s < 1`, the Haar integral of `rieszKernel s` equals `(2 - 2 ^ s)⁻¹`. -/
theorem integral_rieszKernel_haar {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∫ x, rieszKernel s x ∂haar = (2 - (2 : ℝ) ^ s)⁻¹ := by
  have h2s_lt : (2 : ℝ) ^ s < 2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (x := 2) (by norm_num) hs1
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (rieszKernel_nonneg s))
      (measurable_rieszKernel s).aestronglyMeasurable,
    lintegral_rieszKernel_haar hs0 hs1, ENNReal.toReal_ofReal (by positivity)]

/-- At `s = 1`, the lower Lebesgue integral of `rieszKernel 1` against `haar` is `⊤`. -/
theorem lintegral_rieszKernel_one_haar : ∫⁻ x, ENNReal.ofReal (rieszKernel 1 x) ∂haar = ⊤ := by
  rw [lintegral_rieszKernel_haar_eq_tsum]
  have hterm : ∀ k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((1 : ℝ) * (k : ℝ))) *
      (2 : ℝ≥0∞)⁻¹ ^ (k + 1) = (2 : ℝ≥0∞)⁻¹ := fun k ↦ by
    rw [one_mul, Real.rpow_natCast, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat,
      pow_succ', ← mul_assoc, mul_comm _ ((2 : ℝ≥0∞)⁻¹ ^ k), ← mul_assoc, ← ENNReal.inv_pow,
      ENNReal.inv_mul_cancel (by positivity) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), one_mul]
  simp_rw [hterm]; exact ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)

/-- At `s = 1`, `rieszKernel 1` is not Bochner integrable with respect to `haar`. -/
theorem not_integrable_rieszKernel_one_haar : ¬ Integrable (rieszKernel 1) haar := fun h ↦ by
  have hfin := (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (rieszKernel_nonneg 1))).mp h.2
  rw [lintegral_rieszKernel_one_haar] at hfin; exact lt_irrefl ⊤ hfin

/-! ### 3. `s`-Potential, `s`-Energy, Bochner Bridges, and Monotone Convergence -/

/-- For any `SFinite` measure `μ`, `rieszPotential s μ` is Borel measurable. -/
@[fun_prop] theorem measurable_rieszPotential (s : ℝ) (μ : Measure CantorDyadicGroup)
    [SFinite μ] : Measurable (rieszPotential s μ) := by
  rw [funext (rieszPotential_def s μ)]
  exact (ENNReal.measurable_ofReal.comp
    ((measurable_rieszKernel s).comp continuous_sub.measurable)).lintegral_prod_right'

private theorem truncRieszKernel_le_bound (s : ℝ) (n : ℕ) (x : CantorDyadicGroup) :
    truncRieszKernel s n x ≤ (2 : ℝ) ^ (|s| * (n : ℝ)) := by
  rw [truncRieszKernel_def]; split_ifs with hx0 hxn
  · positivity
  · refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [mul_comm (n : ℝ) s]; exact mul_le_mul_of_nonneg_right (le_abs_self s) (Nat.cast_nonneg n)
  · rw [rieszKernel_of_ne_zero s hx0]
    have hklt := lt_of_not_ge ((mem_dyadicSubgroup_iff_le_firstNonzero hx0).not.mp hxn)
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      ((mul_le_mul_of_nonneg_right (le_abs_self s) (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hklt.le) (abs_nonneg s)))

private theorem integrable_truncRieszKernel_sub (s : ℝ) (n : ℕ) (μ : Measure CantorDyadicGroup)
    [IsFiniteMeasure μ] (x : CantorDyadicGroup) :
    Integrable (fun y ↦ truncRieszKernel s n (x - y)) μ :=
  Integrable.of_mem_Icc 0 ((2 : ℝ) ^ (|s| * (n : ℝ)))
    ((measurable_truncRieszKernel s n).comp (continuous_sub_left x).measurable).aemeasurable
    (Eventually.of_forall fun y ↦
      ⟨truncRieszKernel_nonneg s n (x - y), truncRieszKernel_le_bound s n (x - y)⟩)

private theorem measurable_measure_sdiff_singleton (μ : Measure CantorDyadicGroup)
    (S : Set CantorDyadicGroup) : Measurable (fun x : CantorDyadicGroup ↦ μ (S \ {x})) := by
  have hcnt : ∃ c : ℝ≥0∞, {x : CantorDyadicGroup | μ (S \ {x}) ≠ c}.Countable := by
    rcases eq_or_ne (μ S) ⊤ with htop | hfin
    · refine ⟨⊤, Set.Subsingleton.countable fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
      by_contra hne
      have hcov : S ⊆ (S \ {x₁}) ∪ (S \ {x₂}) := fun z hz ↦
        (eq_or_ne z x₁).elim (fun h ↦ Or.inr ⟨hz, h ▸ hne⟩) (fun h ↦ Or.inl ⟨hz, h⟩)
      have hle := (measure_mono (μ := μ) hcov).trans (measure_union_le (S \ {x₁}) (S \ {x₂}))
      rw [htop] at hle
      exact (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hx₁, lt_top_iff_ne_top.mpr hx₂⟩).ne
        (top_unique hle)
    · refine ⟨μ S, ?_⟩
      have htsum : (∑' x : S, μ {x.1}) ≠ ⊤ := by
        refine ne_of_lt (lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr hfin))
        rw [tsum_eq_iSup_sum]; refine iSup_le fun F ↦ ?_
        calc
          (∑ x ∈ F, μ {x.1}) = μ (⋃ x ∈ F, ({x.1} : Set CantorDyadicGroup)) :=
            (measure_biUnion_finset (μ := μ)
              (fun a _ b _ hab ↦ disjoint_singleton.mpr fun h ↦ hab (Subtype.ext h))
              fun _ _ ↦ MeasurableSet.singleton _).symm
          _ ≤ μ S := measure_mono (iUnion₂_subset fun x _ ↦ singleton_subset_iff.mpr x.2)
      refine ((Summable.countable_support_ennreal htsum).image Subtype.val).mono fun x hx_ne ↦ ?_
      simp only [mem_ofPred_eq] at hx_ne
      by_cases hxS : x ∈ S
      · refine (mem_image _ _ _).mpr ⟨⟨x, hxS⟩, ?_, rfl⟩
        rw [Function.mem_support]; exact fun (h0 : μ {x} = 0) ↦ hx_ne (measure_sdiff_null h0)
      · exact absurd (congrArg μ (sdiff_eq_left.mpr (disjoint_singleton_right.mpr hxS))) hx_ne
  obtain ⟨c, hc⟩ := hcnt
  intro T hT
  let D := {x : CantorDyadicGroup | μ (S \ {x}) ≠ c}
  have hpre : (fun x ↦ μ (S \ {x})) ⁻¹' T =
      (D ∩ (fun x ↦ μ (S \ {x})) ⁻¹' T) ∪ (Dᶜ ∩ (fun _ ↦ c) ⁻¹' T) := by
    ext x; by_cases hxD : x ∈ D
    · simp [hxD]
    · simp [hxD, not_ne_iff.mp hxD]
  exact hpre ▸ (hc.mono inter_subset_left).measurableSet.union
    (hc.measurableSet.compl.inter (measurable_const hT))

private theorem measurable_truncRieszPotential_any (s : ℝ) (n : ℕ)
    (μ : Measure CantorDyadicGroup) : Measurable (truncRieszPotential s n μ) := by
  have hC_meas : ∀ j : Fin (2 ^ n), MeasurableSet (dyadicEnumCoset n j) := fun j ↦ by
    rw [dyadicEnumCoset_eq_dyadicCoset]; exact measurableSet_dyadicCoset n _
  have hmeas_on : ∀ j : Fin (2 ^ n), Measurable (fun x : CantorDyadicGroup ↦
      (dyadicEnumCoset n j).indicator (truncRieszPotential s n μ) x) := fun j ↦ by
    let B : ℝ≥0∞ := ∫⁻ y in (dyadicEnumCoset n j)ᶜ,
      ENNReal.ofReal (walshPolyKernel s n (dyadicEnumRep n j - y)) ∂μ
    have hB : ∀ x ∈ dyadicEnumCoset n j, truncRieszPotential s n μ x =
        B + ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) * s)) * μ (dyadicEnumCoset n j \ {x}) :=
      fun x hx ↦ by
      have hx_rep : x ∈ dyadicCoset n (dyadicEnumRep n j) := by
        rwa [← dyadicEnumCoset_eq_dyadicCoset]
      have hxCj : dyadicCoset n x = dyadicEnumCoset n j := by
        rw [dyadicEnumCoset_eq_dyadicCoset]; exact (dyadicCoset_eq_iff.mpr hx_rep).symm
      rw [truncRieszPotential_def, ← lintegral_add_compl _ (hC_meas j), add_comm]; congr 1
      · refine setLIntegral_congr_fun (hC_meas j).compl fun y hy ↦ congrArg ENNReal.ofReal ?_
        have hxy_not : x - y ∉ dyadicSubgroup n := fun hsub ↦ (hxCj ▸ hy) (by
          rw [dyadicCoset_def, mem_ofPred_eq, ← neg_sub x y, neg_eq_self]; exact hsub)
        have hcos : x - y ∈ dyadicCoset n (dyadicEnumRep n j - y) :=
          mem_dyadicCoset_iff.mpr fun i hi ↦ by simp [mem_dyadicCoset_iff.mp hx_rep i hi]
        rw [truncRieszKernel_of_notMem_dyadicSubgroup s hxy_not,
          ← walshPolyKernel_of_notMem_dyadicSubgroup s hxy_not,
          walshPolyKernel_eq_of_mem_dyadicCoset hcos s]
      · nth_rw 1 [← Set.sdiff_union_of_subset (singleton_subset_iff.mpr hx)]
        rw [lintegral_union (MeasurableSet.singleton x) disjoint_sdiff_self_left]
        simp only [lintegral_singleton, sub_self, truncRieszKernel_zero, ENNReal.ofReal_zero,
          zero_mul, add_zero]
        have hcongr_j : EqOn (fun y ↦ ENNReal.ofReal (truncRieszKernel s n (x - y)))
            (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) * s)))
            (dyadicEnumCoset n j \ {x}) := fun y ⟨hyCj, hyx⟩ ↦ congrArg ENNReal.ofReal <| by
          rw [← hxCj] at hyCj
          have hsub : x - y ∈ dyadicSubgroup n := by rw [← neg_sub y x, neg_eq_self]; exact hyCj
          exact truncRieszKernel_of_mem_dyadicSubgroup_of_ne_zero s hsub
            (sub_ne_zero.mpr fun h ↦ hyx (mem_singleton_iff.mpr h.symm))
        rw [setLIntegral_congr_fun ((hC_meas j).diff (MeasurableSet.singleton x)) hcongr_j,
          setLIntegral_const]
    rw [indicator_congr hB]
    exact (measurable_const.add
      (measurable_const.mul (measurable_measure_sdiff_singleton μ _))).indicator (hC_meas j)
  have hsum_eq : truncRieszPotential s n μ =
      fun x ↦ ∑ j : Fin (2 ^ n), (dyadicEnumCoset n j).indicator (truncRieszPotential s n μ) x := by
    ext x
    obtain ⟨j₀, hj₀⟩ := mem_iUnion.mp (by rw [iUnion_dyadicEnumCoset]; trivial :
      x ∈ ⋃ j : Fin (2 ^ n), dyadicEnumCoset n j)
    rw [Finset.sum_eq_single j₀ (fun j _ hne ↦ indicator_of_notMem
      (disjoint_left.mp (pairwise_disjoint_dyadicEnumCoset n hne.symm) hj₀) _) (by simp)]
    exact (indicator_of_mem hj₀ _).symm
  exact hsum_eq ▸ Finset.measurable_sum Finset.univ fun j _ ↦ hmeas_on j

/-- Bochner integral representation of `truncRieszPotential s n μ x` for finite `μ`. -/
theorem truncRieszPotential_eq_ofReal_integral (s : ℝ) (n : ℕ) (μ : Measure CantorDyadicGroup)
    [IsFiniteMeasure μ] (x : CantorDyadicGroup) :
    truncRieszPotential s n μ x = ENNReal.ofReal (∫ y, truncRieszKernel s n (x - y) ∂μ) := by
  rw [truncRieszPotential_def, ← ofReal_integral_eq_lintegral_ofReal
    (integrable_truncRieszKernel_sub s n μ x)
    (Eventually.of_forall fun y ↦ truncRieszKernel_nonneg s n (x - y))]

/-- Real evaluation `(truncRieszPotential s n μ x).toReal` as a Bochner integral for finite `μ`. -/
theorem toReal_truncRieszPotential (s : ℝ) (n : ℕ) (μ : Measure CantorDyadicGroup)
    [IsFiniteMeasure μ] (x : CantorDyadicGroup) :
    (truncRieszPotential s n μ x).toReal = ∫ y, truncRieszKernel s n (x - y) ∂μ := by
  rw [truncRieszPotential_eq_ofReal_integral,
    ENNReal.toReal_ofReal (integral_nonneg fun y ↦ truncRieszKernel_nonneg s n (x - y))]

private theorem integrable_toReal_truncRieszPotential (s : ℝ) (n : ℕ)
    (μ : Measure CantorDyadicGroup) [IsFiniteMeasure μ] :
    Integrable (fun x ↦ ∫ y, truncRieszKernel s n (x - y) ∂μ) μ := by
  rw [funext fun x ↦ (toReal_truncRieszPotential s n μ x).symm]
  refine Integrable.of_mem_Icc 0 ((2 : ℝ) ^ (|s| * (n : ℝ)) * μ.real Set.univ)
    (measurable_truncRieszPotential_any s n μ).ennreal_toReal.aemeasurable
    (Eventually.of_forall fun x ↦ ⟨ENNReal.toReal_nonneg, ?_⟩)
  rw [toReal_truncRieszPotential]
  exact (integral_mono (integrable_truncRieszKernel_sub s n μ x) (integrable_const _)
    fun y ↦ truncRieszKernel_le_bound s n (x - y)).trans_eq
    (by rw [integral_const, smul_eq_mul, mul_comm])

/-- Iterated Bochner integral representation of `truncRieszEnergy s n μ` for finite `μ`. -/
theorem truncRieszEnergy_eq_ofReal_integral (s : ℝ) (n : ℕ) (μ : Measure CantorDyadicGroup)
    [IsFiniteMeasure μ] : truncRieszEnergy s n μ =
      ENNReal.ofReal (∫ x, (∫ y, truncRieszKernel s n (x - y) ∂μ) ∂μ) := by
  rw [truncRieszEnergy_def, funext (truncRieszPotential_eq_ofReal_integral s n μ),
    ← ofReal_integral_eq_lintegral_ofReal (integrable_toReal_truncRieszPotential s n μ)
      (Eventually.of_forall fun _ ↦ integral_nonneg fun y ↦ truncRieszKernel_nonneg s n (_ - y))]

/-- Iterated Bochner integral formula for `(truncRieszEnergy s n μ).toReal` for finite `μ`. -/
theorem toReal_truncRieszEnergy (s : ℝ) (n : ℕ) (μ : Measure CantorDyadicGroup)
    [IsFiniteMeasure μ] :
    (truncRieszEnergy s n μ).toReal = ∫ x, (∫ y, truncRieszKernel s n (x - y) ∂μ) ∂μ := by
  rw [truncRieszEnergy_eq_ofReal_integral, ENNReal.toReal_ofReal
    (integral_nonneg fun x ↦ integral_nonneg fun y ↦ truncRieszKernel_nonneg s n (x - y))]

/-- Exact relation between the double Bochner integral of `walshPolyKernel s n (x - y)` and
`(truncRieszEnergy s n μ).toReal` for finite `μ`, isolating the diagonal atomic term. -/
theorem double_integral_walshPolyKernel_eq (s : ℝ) (n : ℕ) (μ : Measure CantorDyadicGroup)
    [IsFiniteMeasure μ] : ∫ x, (∫ y, walshPolyKernel s n (x - y) ∂μ) ∂μ =
      (truncRieszEnergy s n μ).toReal + (2 : ℝ) ^ ((n : ℝ) * s) * ∫ x, μ.real {x} ∂μ := by
  let c : ℝ := (2 : ℝ) ^ ((n : ℝ) * s)
  have hc_ne : c ≠ 0 := by positivity
  have hinner : ∀ x : CantorDyadicGroup, (∫ y, walshPolyKernel s n (x - y) ∂μ) =
      (∫ y, truncRieszKernel s n (x - y) ∂μ) + c * μ.real {x} := fun x ↦ by
    have hpt : ∀ y, walshPolyKernel s n (x - y) = truncRieszKernel s n (x - y) +
        ({x} : Set CantorDyadicGroup).indicator (fun _ ↦ c) y := fun y ↦ by
      by_cases hxy : y = x
      · subst hxy; simp [c]
      · rw [walshPolyKernel_eq_truncRieszKernel_of_ne_zero s n (sub_ne_zero.mpr (Ne.symm hxy))]
        simp [hxy]
    simp_rw [hpt]
    rw [integral_add (integrable_truncRieszKernel_sub s n μ x)
        ((integrableOn_const (hs := measure_ne_top μ {x})).integrable_indicator
          (MeasurableSet.singleton x)),
      integral_indicator_const c (MeasurableSet.singleton x), smul_eq_mul, mul_comm]
  have hwalsh_cont : Continuous (fun x ↦ ∫ y, walshPolyKernel s n (x - y) ∂μ) := by
    rw [continuous_iff_continuousAt]; intro x
    refine (continuousAt_const (y := ∫ y, walshPolyKernel s n (x - y) ∂μ)).congr ?_
    filter_upwards [(isOpen_dyadicCoset n x).mem_nhds (self_mem_dyadicCoset n x)] with x' hx'
    exact integral_congr_ae (Eventually.of_forall fun y ↦ (walshPolyKernel_eq_of_mem_dyadicCoset
      (mem_dyadicCoset_iff.mpr fun i hi ↦ by simp [mem_dyadicCoset_iff.mp hx' i hi]) s).symm)
  have hwalsh_outer : Integrable (fun x ↦ ∫ y, walshPolyKernel s n (x - y) ∂μ) μ :=
    hwalsh_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have htrunc_outer := integrable_toReal_truncRieszPotential s n μ
  have hatom_int : Integrable (fun x ↦ μ.real {x}) μ := by
    have hcmul : (fun x ↦ c * μ.real {x}) = (fun x ↦ ∫ y, walshPolyKernel s n (x - y) ∂μ) -
        fun x ↦ ∫ y, truncRieszKernel s n (x - y) ∂μ := by ext x; simp [hinner x]
    exact ((hcmul.symm ▸ hwalsh_outer.sub htrunc_outer).const_mul c⁻¹).congr
      (Eventually.of_forall fun x ↦ inv_mul_cancel_left₀ hc_ne (μ.real {x}))
  simp_rw [hinner]
  rw [integral_add htrunc_outer (hatom_int.const_mul c), integral_const_mul,
    ← toReal_truncRieszEnergy]

/-- For an atomless finite measure `μ`, the double Bochner integral of `walshPolyKernel s n (x - y)`
equals `(truncRieszEnergy s n μ).toReal`. -/
theorem double_integral_walshPolyKernel_of_nullSingleton (s : ℝ) (n : ℕ)
    (μ : Measure CantorDyadicGroup) [IsFiniteMeasure μ] [NullSingletonClass μ] :
    ∫ x, (∫ y, walshPolyKernel s n (x - y) ∂μ) ∂μ = (truncRieszEnergy s n μ).toReal := by
  rw [double_integral_walshPolyKernel_eq]; simp [measureReal_def, measure_singleton]

/-- Monotonicity of `n ↦ truncRieszPotential s n μ x` for `0 ≤ s`. -/
theorem monotone_truncRieszPotential {s : ℝ} (hs : 0 ≤ s) (μ : Measure CantorDyadicGroup)
    (x : CantorDyadicGroup) : Monotone (fun n ↦ truncRieszPotential s n μ x) := fun _ _ hmn ↦ by
  simp only [truncRieszPotential_def]
  exact lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (monotone_truncRieszKernel hs (x - y) hmn)

/-- Monotone convergence of `truncRieszPotential s n μ x` to `rieszPotential s μ x` for `0 ≤ s`. -/
theorem tendsto_truncRieszPotential {s : ℝ} (hs : 0 ≤ s) (μ : Measure CantorDyadicGroup)
    (x : CantorDyadicGroup) :
    Tendsto (fun n ↦ truncRieszPotential s n μ x) atTop (𝓝 (rieszPotential s μ x)) := by
  have hmono : Monotone (fun n y ↦ ENNReal.ofReal (truncRieszKernel s n (x - y))) :=
    fun _ _ hmn y ↦ ENNReal.ofReal_le_ofReal (monotone_truncRieszKernel hs (x - y) hmn)
  have hsup : (fun y ↦ ⨆ n, ENNReal.ofReal (truncRieszKernel s n (x - y))) =
      fun y ↦ ENNReal.ofReal (rieszKernel s (x - y)) := funext fun y ↦
    tendsto_nhds_unique (tendsto_atTop_iSup fun _ _ hab ↦ hmono hab y)
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_truncRieszKernel s (x - y)))
  have hlim : (⨆ n, truncRieszPotential s n μ x) = rieszPotential s μ x := by
    simp only [truncRieszPotential_def, rieszPotential_def, ← hsup]
    exact (lintegral_iSup (fun n ↦ ENNReal.measurable_ofReal.comp
      ((measurable_truncRieszKernel s n).comp (continuous_sub_left x).measurable)) hmono).symm
  exact hlim ▸ tendsto_atTop_iSup (monotone_truncRieszPotential hs μ x)

/-- Monotonicity of `n ↦ truncRieszEnergy s n μ` for `0 ≤ s`. -/
theorem monotone_truncRieszEnergy {s : ℝ} (hs : 0 ≤ s) (μ : Measure CantorDyadicGroup) :
    Monotone (fun n ↦ truncRieszEnergy s n μ) := fun _ _ hmn ↦ by
  simp only [truncRieszEnergy_def]
  exact lintegral_mono fun x ↦ monotone_truncRieszPotential hs μ x hmn

/-- Monotone convergence of `truncRieszEnergy s n μ` to `rieszEnergy s μ` for `0 ≤ s`. -/
theorem tendsto_truncRieszEnergy {s : ℝ} (hs : 0 ≤ s) (μ : Measure CantorDyadicGroup) :
    Tendsto (fun n ↦ truncRieszEnergy s n μ) atTop (𝓝 (rieszEnergy s μ)) := by
  have hsup : (fun x ↦ ⨆ n, truncRieszPotential s n μ x) = rieszPotential s μ := funext fun x ↦
    tendsto_nhds_unique (tendsto_atTop_iSup (monotone_truncRieszPotential hs μ x))
      (tendsto_truncRieszPotential hs μ x)
  have hlim : (⨆ n, truncRieszEnergy s n μ) = rieszEnergy s μ := by
    simp only [truncRieszEnergy_def, rieszEnergy_def, ← hsup]
    exact (lintegral_iSup (fun n ↦ measurable_truncRieszPotential_any s n μ)
      fun _ _ hab x ↦ monotone_truncRieszPotential hs μ x hab).symm
  exact hlim ▸ tendsto_atTop_iSup (monotone_truncRieszEnergy hs μ)

end Papers.arxiv_2509_12054
