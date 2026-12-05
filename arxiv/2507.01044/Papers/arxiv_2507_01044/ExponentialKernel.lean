module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Borkar, Parthe Pandit, "Asymptotic
   convexity of wide and shallow neural networks", arXiv:2507.01044 (v1),
   https://arxiv.org/abs/2507.01044. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Normed
public import Papers.arxiv_2507_01044.Notation

/-!
# Two-Sided Exponential Averaging Kernels and Network Output

This module formalizes the finite-width and infinite-width two-sided exponential averaging
kernels and the aggregated shallow-and-wide network output from Section II of Vivek S. Borkar
and Parthe Pandit, *"Asymptotic convexity of wide and shallow neural networks"*
(`arXiv:2507.01044v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_01044.kernelDenominator`, `Papers.arxiv_2507_01044.kernelNormConst`,
  `Papers.arxiv_2507_01044.kernelFinite`: finite-width exponential weights
  `K_N^α(i) = C_N(α) α^{|i|}` on `{-N, …, N}`, their closed-form geometric evaluation, positivity,
  and normalization `∑_{i=-N}^N K_N^α(i) = 1`.
* `Papers.arxiv_2507_01044.kernelInfNormConst`, `Papers.arxiv_2507_01044.kernelInfinite`:
  infinite-width exponential weights `K_∞^α(i) = ((1 - α)/(1 + α)) α^{|i|}` on `ℤ`, their
  summability, normalization `∑_{i ∈ ℤ} K_∞^α(i) = 1`, pointwise limit `K_N^α(i) → K_∞^α(i)`,
  and exact `ℓ¹(ℤ)` error identity `4 α^{N+1} / (1 + α)`.
* `Papers.arxiv_2507_01044.networkOutput`: the aggregated output `∑_{i=-N}^N K_N^α(i) Y_n^i`.

## Source correspondence

* Section II, Items 4 & 7, equation `(2.2)` `\label{alpha}` (lines 106–114, 125):
  `kernelDenominator`, `kernelNormConst`, `kernelFinite`, `networkOutput`, `kernelInfNormConst`,
  `kernelInfinite`, and their normalization and `N → ∞` convergence theorems.
-/

public section

namespace Papers.arxiv_2507_01044

open Filter Topology Set Finset

variable {p d s : ℕ}

/-! ### Finite and Infinite Two-Sided Exponential Kernels -/

/-- The unnormalized finite geometric sum `∑_{i=-N}^N α^{|i|}` of the two-sided exponential kernel
on `symmIcc N`. -/
def kernelDenominator (α : ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ symmIcc N, α ^ i.natAbs

theorem kernelDenominator_def (α : ℝ) (N : ℕ) :
    kernelDenominator α N = ∑ i ∈ symmIcc N, α ^ i.natAbs := by rfl

/-- The normalizing constant `C_N(α) = (∑_{i=-N}^N α^{|i|})⁻¹` of the finite-width exponential
kernel `K_N^α`. -/
noncomputable def kernelNormConst (α : ℝ) (N : ℕ) : ℝ :=
  (kernelDenominator α N)⁻¹

theorem kernelNormConst_def (α : ℝ) (N : ℕ) :
    kernelNormConst α N = (kernelDenominator α N)⁻¹ := by rfl

/-- The finite-width two-sided exponential kernel `K_N^α(i) = C_N(α) α^{|i|}` for `-N ≤ i ≤ N`
(and `0` outside `symmIcc N`). -/
noncomputable def kernelFinite (α : ℝ) (N : ℕ) (i : ℤ) : ℝ :=
  if i ∈ symmIcc N then kernelNormConst α N * α ^ i.natAbs else 0

theorem kernelFinite_def (α : ℝ) (N : ℕ) (i : ℤ) :
    kernelFinite α N i = if i ∈ symmIcc N then kernelNormConst α N * α ^ i.natAbs else 0 := by rfl

theorem kernelFinite_of_mem {α : ℝ} {N : ℕ} {i : ℤ} (hi : i ∈ symmIcc N) :
    kernelFinite α N i = kernelNormConst α N * α ^ i.natAbs := by
  simp [kernelFinite, hi]

theorem kernelFinite_of_notMem {α : ℝ} {N : ℕ} {i : ℤ} (hi : i ∉ symmIcc N) :
    kernelFinite α N i = 0 := by
  simp [kernelFinite, hi]

@[simp]
theorem kernelFinite_neg (α : ℝ) (N : ℕ) (i : ℤ) :
    kernelFinite α N (-i) = kernelFinite α N i := by
  simp only [kernelFinite, neg_mem_symmIcc_iff, Int.natAbs_neg]

@[simp]
theorem kernelFinite_zero (α : ℝ) (N : ℕ) :
    kernelFinite α N 0 = kernelNormConst α N := by
  simp [kernelFinite]

@[simp]
theorem kernelDenominator_zero (α : ℝ) : kernelDenominator α 0 = 1 := by
  simp [kernelDenominator]

theorem kernelDenominator_succ (α : ℝ) (N : ℕ) :
    kernelDenominator α (N + 1) = kernelDenominator α N + 2 * α ^ (N + 1) := by
  rw [kernelDenominator, symmIcc_succ, Finset.sum_insert, Finset.sum_insert]
  · have hneg : (-((N : ℤ) + 1)).natAbs = N + 1 := by omega
    have hpos : ((N : ℤ) + 1).natAbs = N + 1 := by omega
    rw [hneg, hpos, ← kernelDenominator]
    ring
  · simp only [mem_symmIcc_iff]
    omega
  · simp only [Finset.mem_insert, mem_symmIcc_iff]
    omega

/-- Decomposition of `kernelDenominator α N` into the central `i = 0` term and twice the positive
half-sum `∑_{m=1}^N α^m`. -/
theorem kernelDenominator_eq (α : ℝ) (N : ℕ) :
    kernelDenominator α N = 1 + 2 * ∑ m ∈ Finset.Icc 1 N, α ^ m := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotMem : N + 1 ∉ Finset.Icc 1 N := by simp only [Finset.mem_Icc]; omega
    rw [kernelDenominator_succ, ih, hIcc, Finset.sum_insert hnotMem]
    ring

@[simp]
theorem kernelDenominator_one (N : ℕ) :
    kernelDenominator 1 N = 2 * (N : ℝ) + 1 := by
  simp [kernelDenominator, card_symmIcc]

/-- Closed-form geometric formula for `kernelDenominator α N` when `α ≠ 1`:
`∑_{i=-N}^N α^{|i|} = (1 + α - 2 α^{N+1}) / (1 - α)`. -/
theorem kernelDenominator_closed_form {α : ℝ} (hα : α ≠ 1) (N : ℕ) :
    kernelDenominator α N = (1 + α - 2 * α ^ (N + 1)) / (1 - α) := by
  have hsub : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  induction N with
  | zero =>
    rw [kernelDenominator_zero, zero_add, pow_one]
    field_simp [hsub]; ring
  | succ N ih =>
    rw [kernelDenominator_succ, ih]
    field_simp [hsub]; ring

theorem one_le_kernelDenominator {α : ℝ} (hα0 : 0 ≤ α) (N : ℕ) :
    1 ≤ kernelDenominator α N := by
  rw [kernelDenominator_eq]
  have hsum : 0 ≤ ∑ m ∈ Finset.Icc 1 N, α ^ m :=
    Finset.sum_nonneg fun m _ ↦ pow_nonneg hα0 m
  linarith

theorem kernelDenominator_pos {α : ℝ} (hα0 : 0 ≤ α) (N : ℕ) :
    0 < kernelDenominator α N :=
  lt_of_lt_of_le zero_lt_one (one_le_kernelDenominator hα0 N)

theorem kernelDenominator_ne_zero {α : ℝ} (hα0 : 0 ≤ α) (N : ℕ) :
    kernelDenominator α N ≠ 0 :=
  (kernelDenominator_pos hα0 N).ne'

theorem kernelNormConst_pos {α : ℝ} (hα0 : 0 ≤ α) (N : ℕ) :
    0 < kernelNormConst α N :=
  inv_pos.mpr (kernelDenominator_pos hα0 N)

theorem kernelNormConst_nonneg {α : ℝ} (hα0 : 0 ≤ α) (N : ℕ) :
    0 ≤ kernelNormConst α N :=
  (kernelNormConst_pos hα0 N).le

theorem kernelNormConst_le_one {α : ℝ} (hα0 : 0 ≤ α) (N : ℕ) :
    kernelNormConst α N ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_kernelDenominator hα0 N)

/-- Closed-form expression for the finite normalizing constant `C_N(α)` when `α ≠ 1`. -/
theorem kernelNormConst_closed_form {α : ℝ} (hα : α ≠ 1) (N : ℕ) :
    kernelNormConst α N = (1 - α) / (1 + α - 2 * α ^ (N + 1)) := by
  rw [kernelNormConst, kernelDenominator_closed_form hα, inv_div]

theorem kernelFinite_nonneg {α : ℝ} (hα0 : 0 ≤ α) (N : ℕ) (i : ℤ) :
    0 ≤ kernelFinite α N i := by
  rw [kernelFinite]
  split_ifs
  · exact mul_nonneg (kernelNormConst_nonneg hα0 N) (pow_nonneg hα0 i.natAbs)
  · exact le_rfl

theorem kernelFinite_pos_of_mem {α : ℝ} (hα0 : 0 < α) (N : ℕ) {i : ℤ} (hi : i ∈ symmIcc N) :
    0 < kernelFinite α N i := by
  rw [kernelFinite_of_mem hi]
  exact mul_pos (kernelNormConst_pos hα0.le N) (pow_pos hα0 i.natAbs)

/-- Normalization identity `∑_{i=-N}^N K_N^α(i) = 1` for the finite exponential kernel. -/
@[simp]
theorem sum_kernelFinite {α : ℝ} (hα0 : 0 ≤ α) (N : ℕ) :
    ∑ i ∈ symmIcc N, kernelFinite α N i = 1 := by
  have hcongr :
      ∑ i ∈ symmIcc N, kernelFinite α N i =
        ∑ i ∈ symmIcc N, kernelNormConst α N * α ^ i.natAbs :=
    Finset.sum_congr rfl fun _ hi ↦ kernelFinite_of_mem hi
  rw [hcongr, ← Finset.mul_sum, ← kernelDenominator, kernelNormConst,
    inv_mul_cancel₀ (kernelDenominator_ne_zero hα0 N)]

theorem kernelFinite_le_one {α : ℝ} (hα0 : 0 ≤ α) (N : ℕ) (i : ℤ) :
    kernelFinite α N i ≤ 1 := by
  by_cases hi : i ∈ symmIcc N
  · calc
      kernelFinite α N i ≤ ∑ j ∈ symmIcc N, kernelFinite α N j :=
        Finset.single_le_sum (fun j _ ↦ kernelFinite_nonneg hα0 N j) hi
      _ = 1 := sum_kernelFinite hα0 N
  · rw [kernelFinite_of_notMem hi]; exact zero_le_one

theorem kernelFinite_mem_Icc {α : ℝ} (hα0 : 0 ≤ α) (N : ℕ) (i : ℤ) :
    kernelFinite α N i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨kernelFinite_nonneg hα0 N i, kernelFinite_le_one hα0 N i⟩

/-- The normalizing constant `C(α) = (1 - α) / (1 + α)` of the infinite two-sided exponential
kernel `K_∞^α`. -/
noncomputable def kernelInfNormConst (α : ℝ) : ℝ :=
  (1 - α) / (1 + α)

theorem kernelInfNormConst_def (α : ℝ) :
    kernelInfNormConst α = (1 - α) / (1 + α) := by rfl

/-- The infinite two-sided exponential kernel `K_∞^α(i) = C(α) α^{|i|}` on `ℤ`. -/
noncomputable def kernelInfinite (α : ℝ) (i : ℤ) : ℝ :=
  kernelInfNormConst α * α ^ i.natAbs

theorem kernelInfinite_def (α : ℝ) (i : ℤ) :
    kernelInfinite α i = kernelInfNormConst α * α ^ i.natAbs := by rfl

@[simp]
theorem kernelInfinite_neg (α : ℝ) (i : ℤ) :
    kernelInfinite α (-i) = kernelInfinite α i := by
  simp [kernelInfinite]

@[simp]
theorem kernelInfinite_zero (α : ℝ) :
    kernelInfinite α 0 = kernelInfNormConst α := by
  simp [kernelInfinite]

theorem kernelInfNormConst_pos {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    0 < kernelInfNormConst α := by
  rw [kernelInfNormConst]; exact div_pos (by linarith) (by linarith)

theorem kernelInfNormConst_nonneg {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    0 ≤ kernelInfNormConst α := by
  rw [kernelInfNormConst]; exact div_nonneg (by linarith) (by linarith)

theorem kernelInfNormConst_le_one {α : ℝ} (hα0 : 0 ≤ α) :
    kernelInfNormConst α ≤ 1 := by
  rw [kernelInfNormConst, div_le_iff₀ (by linarith)]; linarith

theorem kernelInfinite_nonneg {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (i : ℤ) :
    0 ≤ kernelInfinite α i :=
  mul_nonneg (kernelInfNormConst_nonneg hα0 hα1) (pow_nonneg hα0 i.natAbs)

theorem kernelInfinite_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (i : ℤ) :
    0 < kernelInfinite α i :=
  mul_pos (kernelInfNormConst_pos hα0.le hα1) (pow_pos hα0 i.natAbs)

/-- As `N → ∞`, the finite geometric sum `kernelDenominator α N` converges to `(1 + α) / (1 - α)`
for `α ∈ [0, 1)`. -/
theorem tendsto_kernelDenominator_atTop {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Tendsto (kernelDenominator α) atTop (𝓝 ((1 + α) / (1 - α))) := by
  have hfun :
      kernelDenominator α = fun N : ℕ ↦ (1 + α - 2 * (α * α ^ N)) / (1 - α) := by
    ext N; rw [kernelDenominator_closed_form hα1.ne, pow_succ']
  rw [hfun]
  have hpow : Tendsto (fun N : ℕ ↦ α ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1
  have hnum : Tendsto (fun N : ℕ ↦ 1 + α - 2 * (α * α ^ N)) atTop (𝓝 (1 + α)) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_const_nhds.mul hpow))
  exact hnum.div_const (1 - α)

/-- As `N → ∞`, the finite normalizing constant `C_N(α)` converges to `C(α) = (1 - α) / (1 + α)`
for `α ∈ [0, 1)`. -/
theorem tendsto_kernelNormConst_atTop {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Tendsto (kernelNormConst α) atTop (𝓝 (kernelInfNormConst α)) := by
  have hne : (1 + α) / (1 - α) ≠ 0 := div_ne_zero (by linarith) (by linarith)
  have hinv := (tendsto_kernelDenominator_atTop hα0 hα1).inv₀ hne
  rw [kernelInfNormConst_def, ← inv_div]
  exact hinv

/-- Pointwise convergence `K_N^α(i) → K_∞^α(i)` as `N → ∞` for every `i ∈ ℤ` and `α ∈ [0, 1)`. -/
theorem tendsto_kernelFinite_atTop {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (i : ℤ) :
    Tendsto (fun N ↦ kernelFinite α N i) atTop (𝓝 (kernelInfinite α i)) := by
  have hlim :
      Tendsto (fun N ↦ kernelNormConst α N * α ^ i.natAbs) atTop (𝓝 (kernelInfinite α i)) :=
    (tendsto_kernelNormConst_atTop hα0 hα1).mul_const (α ^ i.natAbs)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop i.natAbs] with N hN
  exact (kernelFinite_of_mem (mem_symmIcc_iff_natAbs_le.mpr hN)).symm

/-- For `α ∈ [0, 1)`, the two-sided geometric series `i ↦ α^{|i|}` has `HasSum` equal to
`(1 + α) / (1 - α)`. -/
theorem hasSum_pow_natAbs_int {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    HasSum (fun i : ℤ ↦ α ^ i.natAbs) ((1 + α) / (1 - α)) := by
  have hgeom : HasSum (fun n : ℕ ↦ α ^ (n : ℤ).natAbs) (1 - α)⁻¹ := by
    simpa using hasSum_geometric_of_lt_one hα0 hα1
  have hgeom_neg : HasSum (fun n : ℕ ↦ α ^ (-(n : ℤ)).natAbs) (1 - α)⁻¹ := by
    simpa using hasSum_geometric_of_lt_one hα0 hα1
  have hsum := HasSum.of_nat_of_neg (f := fun i : ℤ ↦ α ^ i.natAbs) hgeom hgeom_neg
  have hval : (1 - α)⁻¹ + (1 - α)⁻¹ - α ^ (0 : ℤ).natAbs = (1 + α) / (1 - α) := by
    have hne : 1 - α ≠ 0 := by linarith
    simp only [Int.natAbs_zero, pow_zero]
    field_simp [hne]; ring
  rwa [hval] at hsum

theorem summable_pow_natAbs_int {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Summable (fun i : ℤ ↦ α ^ i.natAbs) :=
  (hasSum_pow_natAbs_int hα0 hα1).summable

theorem tsum_pow_natAbs_int {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    (∑' i : ℤ, α ^ i.natAbs) = (1 + α) / (1 - α) :=
  (hasSum_pow_natAbs_int hα0 hα1).tsum_eq

/-- For `α ∈ [0, 1)`, the infinite exponential kernel `K_∞^α` has `HasSum` equal to `1` on `ℤ`. -/
theorem hasSum_kernelInfinite {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    HasSum (kernelInfinite α) 1 := by
  have h := (hasSum_pow_natAbs_int hα0 hα1).mul_left (kernelInfNormConst α)
  have hval : kernelInfNormConst α * ((1 + α) / (1 - α)) = 1 := by
    rw [kernelInfNormConst]
    have h1 : 1 - α ≠ 0 := by linarith
    have h2 : 1 + α ≠ 0 := by linarith
    field_simp [h1, h2]
  rwa [hval] at h

theorem summable_kernelInfinite {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Summable (kernelInfinite α) :=
  (hasSum_kernelInfinite hα0 hα1).summable

/-- Normalization identity `∑_{i=-∞}^∞ K_∞^α(i) = 1` for the infinite exponential kernel. -/
@[simp]
theorem tsum_kernelInfinite {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    (∑' i : ℤ, kernelInfinite α i) = 1 :=
  (hasSum_kernelInfinite hα0 hα1).tsum_eq

theorem kernelInfinite_le_one {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (i : ℤ) :
    kernelInfinite α i ≤ 1 := by
  calc
    kernelInfinite α i ≤ ∑' j : ℤ, kernelInfinite α j :=
      (summable_kernelInfinite hα0 hα1).le_tsum i fun j _ ↦ kernelInfinite_nonneg hα0 hα1.le j
    _ = 1 := tsum_kernelInfinite hα0 hα1

/-- Partial sum of the infinite exponential kernel `K_∞^α` on the finite window `symmIcc N`:
`∑_{i=-N}^N K_∞^α(i) = 1 - 2 α^{N+1} / (1 + α)`. -/
theorem sum_kernelInfinite_symmIcc {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (N : ℕ) :
    ∑ i ∈ symmIcc N, kernelInfinite α i = 1 - 2 * α ^ (N + 1) / (1 + α) := by
  simp only [kernelInfinite, ← Finset.mul_sum]
  rw [← kernelDenominator_def, kernelDenominator_closed_form hα1.ne, kernelInfNormConst]
  have h1 : 1 - α ≠ 0 := by linarith
  have h2 : 1 + α ≠ 0 := by linarith
  field_simp [h1, h2]

/-- For `α ∈ [0, 1)`, the finite normalizing constant dominates the infinite normalizing constant:
`C(α) ≤ C_N(α)`. -/
theorem kernelInfNormConst_le_kernelNormConst {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (N : ℕ) :
    kernelInfNormConst α ≤ kernelNormConst α N := by
  have hpos : 0 < kernelDenominator α N := kernelDenominator_pos hα0 N
  rw [kernelNormConst, le_inv_comm₀ (kernelInfNormConst_pos hα0 hα1) hpos,
    kernelDenominator_closed_form hα1.ne, kernelInfNormConst, inv_div]
  have h1 : 0 < 1 - α := by linarith
  rw [div_le_div_iff_of_pos_right h1]
  have hpow : 0 ≤ 2 * α ^ (N + 1) := by positivity
  linarith

/-- On the finite window `symmIcc N`, the `ℓ¹` difference between `K_N^α` and `K_∞^α` equals
`2 α^{N+1} / (1 + α)`. -/
theorem sum_abs_kernelFinite_sub_kernelInfinite {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (N : ℕ) :
    ∑ i ∈ symmIcc N, |kernelFinite α N i - kernelInfinite α i| =
      2 * α ^ (N + 1) / (1 + α) := by
  have hcongr :
      ∑ i ∈ symmIcc N, |kernelFinite α N i - kernelInfinite α i| =
        ∑ i ∈ symmIcc N, (kernelFinite α N i - kernelInfinite α i) := by
    refine Finset.sum_congr rfl fun i hi ↦ abs_of_nonneg ?_
    rw [kernelFinite_of_mem hi, kernelInfinite, ← sub_mul]
    exact mul_nonneg (sub_nonneg.mpr (kernelInfNormConst_le_kernelNormConst hα0 hα1 N))
      (pow_nonneg hα0 i.natAbs)
  rw [hcongr, Finset.sum_sub_distrib, sum_kernelFinite hα0 N,
    sum_kernelInfinite_symmIcc hα0 hα1 N]
  ring

/-- Outside the finite window `symmIcc N`, the tail sum of `K_∞^α` equals
`2 α^{N+1} / (1 + α)`. -/
theorem tsum_kernelInfinite_compl_symmIcc {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (N : ℕ) :
    (∑' i : {i : ℤ // i ∉ symmIcc N}, kernelInfinite α i.1) =
      2 * α ^ (N + 1) / (1 + α) := by
  have hsplit :=
    (summable_kernelInfinite hα0 hα1).sum_add_tsum_compl (s := symmIcc N)
  rw [tsum_kernelInfinite hα0 hα1, sum_kernelInfinite_symmIcc hα0 hα1 N] at hsplit
  change 1 - 2 * α ^ (N + 1) / (1 + α) +
    (∑' i : {i : ℤ // i ∉ symmIcc N}, kernelInfinite α i.1) = 1 at hsplit
  linarith

/-- Exact `ℓ¹(ℤ)` distance between the finite kernel `K_N^α` and the infinite kernel `K_∞^α`:
the window difference plus the tail mass equals `4 α^{N+1} / (1 + α)`. -/
theorem sum_abs_kernelFinite_sub_kernelInfinite_add_tail {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (N : ℕ) :
    (∑ i ∈ symmIcc N, |kernelFinite α N i - kernelInfinite α i|) +
      (∑' i : {i : ℤ // i ∉ symmIcc N}, kernelInfinite α i.1) =
      4 * α ^ (N + 1) / (1 + α) := by
  rw [sum_abs_kernelFinite_sub_kernelInfinite hα0 hα1 N,
    tsum_kernelInfinite_compl_symmIcc hα0 hα1 N]
  ring

/-- Full-lattice `ℓ¹(ℤ)` distance `∑_{i ∈ ℤ} |K_N^α(i) - K_∞^α(i)| = 4 α^{N+1} / (1 + α)`. -/
theorem tsum_abs_kernelFinite_sub_kernelInfinite {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (N : ℕ) :
    (∑' i : ℤ, |kernelFinite α N i - kernelInfinite α i|) =
      4 * α ^ (N + 1) / (1 + α) := by
  have hsum_finite : Summable (kernelFinite α N) :=
    summable_of_ne_finset_zero (s := symmIcc N) fun _ hi ↦ kernelFinite_of_notMem hi
  have hsum_diff : Summable (fun i : ℤ ↦ |kernelFinite α N i - kernelInfinite α i|) :=
    (hsum_finite.sub (summable_kernelInfinite hα0 hα1)).abs
  rw [← hsum_diff.sum_add_tsum_compl (s := symmIcc N)]
  change (∑ i ∈ symmIcc N, |kernelFinite α N i - kernelInfinite α i|) +
    (∑' i : {i : ℤ // i ∉ symmIcc N}, |kernelFinite α N i.1 - kernelInfinite α i.1|) =
    4 * α ^ (N + 1) / (1 + α)
  have htail :
      (∑' i : {i : ℤ // i ∉ symmIcc N}, |kernelFinite α N i.1 - kernelInfinite α i.1|) =
        ∑' i : {i : ℤ // i ∉ symmIcc N}, kernelInfinite α i.1 := by
    refine tsum_congr fun i ↦ ?_
    rw [kernelFinite_of_notMem i.2, zero_sub, abs_neg,
      abs_of_nonneg (kernelInfinite_nonneg hα0 hα1.le i.1)]
  rw [htail, sum_abs_kernelFinite_sub_kernelInfinite_add_tail hα0 hα1 N]

/-- The aggregated output `∑_{i=-N}^N K_N^α(i) Y_n^i` of the shallow and wide neural network with
last-layer weights `K_N^α`. -/
noncomputable def networkOutput (α : ℝ) (N : ℕ)
    (Y : ℤ → EuclideanSpace ℝ (Fin s)) : EuclideanSpace ℝ (Fin s) :=
  ∑ i ∈ symmIcc N, kernelFinite α N i • Y i

theorem networkOutput_def (α : ℝ) (N : ℕ) (Y : ℤ → EuclideanSpace ℝ (Fin s)) :
    networkOutput α N Y = ∑ i ∈ symmIcc N, kernelFinite α N i • Y i := by rfl

/-- Expansion of the network output `∑_{i=-N}^N K_N^α(i) Y_n^i` when
`Y_n^i = f_{β_i}(X) + ξ_n^i`. -/
theorem networkOutput_ioMap (α : ℝ) (N : ℕ)
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin s))
    (B : ℤ → EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin d))
    (ξ : ℤ → EuclideanSpace ℝ (Fin s)) :
    networkOutput α N (fun i ↦ ioMap f (B i) x (ξ i)) =
      ∑ i ∈ symmIcc N, kernelFinite α N i • (f (B i) x + ξ i) := by
  simp only [networkOutput, ioMap_def]

/-- Separation of the network output into the signal contribution and the weighted noise average. -/
theorem networkOutput_ioMap_split (α : ℝ) (N : ℕ)
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin s))
    (B : ℤ → EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin d))
    (ξ : ℤ → EuclideanSpace ℝ (Fin s)) :
    networkOutput α N (fun i ↦ ioMap f (B i) x (ξ i)) =
      (∑ i ∈ symmIcc N, kernelFinite α N i • f (B i) x) +
        ∑ i ∈ symmIcc N, kernelFinite α N i • ξ i := by
  simp only [networkOutput, ioMap_def, smul_add, Finset.sum_add_distrib]

end Papers.arxiv_2507_01044
