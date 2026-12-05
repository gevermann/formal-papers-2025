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

public import PaperLib.Analysis.CantorDyadicGroup.Basic
public import PaperLib.Analysis.CantorDyadicGroup.Walsh
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Definitions and Section 2 Recalls for `arXiv:2509.12054v1`

Thin shared definitions for Valentin Skvortsov, *Analogues of `s`-potential and `s`-energy of mass
distribution on Cantor dyadic group and their relation to Hausdorff dimension*
(`arXiv:2509.12054v1`), with 1-to-1 recalls of Section 2 preliminaries from
`PaperLib.Analysis.CantorDyadicGroup`:
`singleton_zero_eq_iInter_dyadicFirstCoset`, `compl_singleton_zero_eq_iUnion_dyadicSecondCoset`,
`haar_dyadicSubgroup_eq_two_inv_pow`, `haar_dyadicCoset_eq_two_inv_pow`,
`pontryagin_dist_eq_tsum`, `mem_dyadicCoset_of_pontryagin_dist_lt`,
`pontryagin_dist_le_of_mem_dyadicCoset`, `pontryagin_dist_lt_iff_mem_dyadicCoset`,
`exists_mem_dyadicCoset_pontryagin_dist_eq`, `not_forall_pontryagin_dist_lt_iff_mem_dyadicCoset`,
`walsh_eq_neg_one_pow_dyadic_sum`, `walsh_eq_one_on_dyadicFirstCoset`,
`walsh_eq_neg_one_on_dyadicSecondCoset`, and `integral_walsh_dyadicCoset_eq_zero`.
All declarations live strictly in `namespace Papers.«arxiv-2509.12054»`.
-/

public section

namespace Papers.arxiv_2509_12054

open CantorDyadicGroup Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. Section 2 Preliminaries (Recalls from `PaperLib.Analysis.CantorDyadicGroup`) -/

/-- Equation (1a) (`\label{sum}`): `{0} = ⋂ n, K_{n+1}^1`. -/
theorem singleton_zero_eq_iInter_dyadicFirstCoset :
    (⋂ n : ℕ, dyadicFirstCoset (n + 1)) = {0} :=
  CantorDyadicGroup.iInter_dyadicFirstCoset_succ

/-- Equation (1b) (`\label{sum}`): `G \ {0} = ⋃ n, K_{n+1}^2`. -/
theorem compl_singleton_zero_eq_iUnion_dyadicSecondCoset :
    ({0} : Set CantorDyadicGroup)ᶜ = ⋃ n : ℕ, dyadicSecondCoset (n + 1) :=
  CantorDyadicGroup.compl_zero_eq_iUnion_dyadicSecondCoset

/-- Normalized Haar measure of the subgroup `G_n`: `λ(G_n) = 2⁻ⁿ`. -/
theorem haar_dyadicSubgroup_eq_two_inv_pow (n : ℕ) :
    haar (dyadicSubgroup n : Set CantorDyadicGroup) = (2 : ℝ≥0∞)⁻¹ ^ n :=
  CantorDyadicGroup.haar_dyadicSubgroup n

/-- Normalized Haar measure of any coset `K_n(x)`: `λ(K_n(x)) = 2⁻ⁿ`. -/
theorem haar_dyadicCoset_eq_two_inv_pow (n : ℕ) (x : CantorDyadicGroup) :
    haar (dyadicCoset n x) = (2 : ℝ≥0∞)⁻¹ ^ n :=
  CantorDyadicGroup.haar_dyadicCoset n x

/-- Equation (2) (`\label{rho}`): Pontryagin–Fine metric
`ρ(x, y) = ∑_{i=0}^∞ 2^{-(i+1)} |x_i - y_i|`. -/
theorem pontryagin_dist_eq_tsum (x y : CantorDyadicGroup) :
    dist x y = ∑' i : ℕ, (2 : ℝ)⁻¹ ^ (i + 1) * |((x i).val : ℝ) - ((y i).val : ℝ)| :=
  CantorDyadicGroup.dist_eq x y

/-- Forward direction of Equation (3) (`\label{rhoKn}`): `ρ(x, y) < 2⁻ⁿ → y ∈ K_n(x)`. -/
theorem mem_dyadicCoset_of_pontryagin_dist_lt {n : ℕ} {x y : CantorDyadicGroup}
    (h : dist x y < (2 : ℝ)⁻¹ ^ n) : y ∈ dyadicCoset n x :=
  CantorDyadicGroup.mem_dyadicCoset_of_dist_lt h

/-- Non-strict converse of Equation (3) (`\label{rhoKn}`): `y ∈ K_n(x) → ρ(x, y) ≤ 2⁻ⁿ`. -/
theorem pontryagin_dist_le_of_mem_dyadicCoset {n : ℕ} {x y : CantorDyadicGroup}
    (h : y ∈ dyadicCoset n x) : dist x y ≤ (2 : ℝ)⁻¹ ^ n :=
  CantorDyadicGroup.dist_le_of_mem_dyadicCoset h

/-- Sharp equivalence for Equation (3) (`\label{rhoKn}`):
`ρ(x, y) < 2⁻ⁿ ↔ y ∈ K_n(x) ∧ ∃ i ≥ n, x_i = y_i`. -/
theorem pontryagin_dist_lt_iff_mem_dyadicCoset {n : ℕ} {x y : CantorDyadicGroup} :
    dist x y < (2 : ℝ)⁻¹ ^ n ↔ y ∈ dyadicCoset n x ∧ ∃ i ≥ n, x i = y i :=
  CantorDyadicGroup.dist_lt_iff_mem_dyadicCoset

/-- Tail-antipodal witness attaining `ρ(x, y) = 2⁻ⁿ` inside `K_n(x)`. -/
theorem exists_mem_dyadicCoset_pontryagin_dist_eq (n : ℕ) (x : CantorDyadicGroup) :
    ∃ y ∈ dyadicCoset n x, dist x y = (2 : ℝ)⁻¹ ^ n :=
  CantorDyadicGroup.exists_mem_dyadicCoset_dist_eq n x

/-- Counterexample to the literal converse in Equation (3) (`\label{rhoKn}`): for every `n : ℕ`,
`ρ(x, y) < 2⁻ⁿ ↔ y ∈ K_n(x)` fails at tail-antipodal pairs in `K_n(x)`. -/
theorem not_forall_pontryagin_dist_lt_iff_mem_dyadicCoset (n : ℕ) :
    ¬ (∀ x y : CantorDyadicGroup, dist x y < (2 : ℝ)⁻¹ ^ n ↔ y ∈ dyadicCoset n x) :=
  CantorDyadicGroup.not_forall_dist_lt_iff_mem_dyadicCoset n

/-- Equations (4)–(5) (`\label{drops}`, `\label{wnG}`): Walsh function formula from binary
expansion. -/
theorem walsh_eq_neg_one_pow_dyadic_sum {k m : ℕ} {d : ℕ → ℕ}
    (hk : k = ∑ i ∈ Finset.range (m + 1), d i * 2 ^ i) (hd : ∀ i ≤ m, d i = 0 ∨ d i = 1)
    (x : CantorDyadicGroup) :
    walsh k x = (-1 : ℝ) ^ (∑ i ∈ Finset.range (m + 1), d i * (x i).val) :=
  CantorDyadicGroup.walsh_eq_neg_one_pow_sum_of_eq_sum_two_pow hk hd x

/-- Equation (6a) (`\label{1-1}`): `w_k(x) = 1` on `K_n^1` for `k < 2^n`. -/
theorem walsh_eq_one_on_dyadicFirstCoset {k n : ℕ} (hk : k < 2 ^ n) {x : CantorDyadicGroup}
    (hx : x ∈ dyadicFirstCoset n) : walsh k x = 1 :=
  CantorDyadicGroup.walsh_eq_one_of_mem_dyadicFirstCoset hk hx

/-- Equation (6b) (`\label{1-1}`): `w_k(x) = -1` on `K_n^2` for `2^{n-1} ≤ k < 2^n`. -/
theorem walsh_eq_neg_one_on_dyadicSecondCoset {n k : ℕ} (hn : 1 ≤ n) (hk_lo : 2 ^ (n - 1) ≤ k)
    (hk_hi : k < 2 ^ n) {x : CantorDyadicGroup} (hx : x ∈ dyadicSecondCoset n) :
    walsh k x = -1 :=
  CantorDyadicGroup.walsh_eq_neg_one_of_mem_dyadicSecondCoset hn hk_lo hk_hi hx

/-- Equation (7) (`\label{0}`): `∫_{K_{n-1}(a)} w_k dλ = 0` for `2^{n-1} ≤ k < 2^n`. -/
theorem integral_walsh_dyadicCoset_eq_zero {n k : ℕ} (hn : 1 ≤ n) (hk_lo : 2 ^ (n - 1) ≤ k)
    (hk_hi : k < 2 ^ n) (a : CantorDyadicGroup) :
    ∫ x in dyadicCoset (n - 1) a, walsh k x ∂haar = 0 :=
  CantorDyadicGroup.setIntegral_dyadicCoset_walsh_eq_zero hn hk_lo hk_hi a

/-! ### 2. Dyadic `s`-Kernel, Truncations, and Walsh Polynomial Companion -/

/-- The dyadic Riesz `s`-kernel `ϕ_s` on `CantorDyadicGroup`, equal to `0` at `0` and
`2 ^ (s * firstNonzero x)` for `x ≠ 0`. -/
noncomputable def rieszKernel (s : ℝ) (x : CantorDyadicGroup) : ℝ :=
  @ite ℝ (x = 0) (Classical.propDecidable _) 0 ((2 : ℝ) ^ (s * (firstNonzero x : ℝ)))

/-- Definitional unfolding of `rieszKernel`. -/
theorem rieszKernel_def (s : ℝ) (x : CantorDyadicGroup) :
    rieszKernel s x =
      @ite ℝ (x = 0) (Classical.propDecidable _) 0 ((2 : ℝ) ^ (s * (firstNonzero x : ℝ))) := by
  rfl

/-- `rieszKernel s 0 = 0`. -/
@[simp, grind =] theorem rieszKernel_zero (s : ℝ) : rieszKernel s 0 = 0 := by
  simp [rieszKernel_def]

/-- On nonzero elements, `rieszKernel s x = 2 ^ (s * firstNonzero x)`. -/
theorem rieszKernel_of_ne_zero (s : ℝ) {x : CantorDyadicGroup} (hx : x ≠ 0) :
    rieszKernel s x = (2 : ℝ) ^ (s * (firstNonzero x : ℝ)) := by
  simp [rieszKernel_def, hx]

/-- The level-`n` truncated dyadic `s`-kernel `ϕ_s^n`, equal to `0` at `0`, `2 ^ (n * s)` on
`dyadicSubgroup n \ {0}`, and `rieszKernel s x` outside `dyadicSubgroup n`. -/
noncomputable def truncRieszKernel (s : ℝ) (n : ℕ) (x : CantorDyadicGroup) : ℝ :=
  @ite ℝ (x = 0) (Classical.propDecidable _) 0
    (if x ∈ dyadicSubgroup n then (2 : ℝ) ^ ((n : ℝ) * s) else rieszKernel s x)

/-- Definitional unfolding of `truncRieszKernel`. -/
theorem truncRieszKernel_def (s : ℝ) (n : ℕ) (x : CantorDyadicGroup) :
    truncRieszKernel s n x = @ite ℝ (x = 0) (Classical.propDecidable _) 0
      (if x ∈ dyadicSubgroup n then (2 : ℝ) ^ ((n : ℝ) * s) else rieszKernel s x) := by
  rfl

/-- `truncRieszKernel s n 0 = 0`. -/
@[simp, grind =] theorem truncRieszKernel_zero (s : ℝ) (n : ℕ) :
    truncRieszKernel s n 0 = 0 := by
  simp [truncRieszKernel_def]

/-- Outside `dyadicSubgroup n`, `truncRieszKernel s n` agrees with `rieszKernel s`. -/
theorem truncRieszKernel_of_notMem_dyadicSubgroup (s : ℝ) {n : ℕ} {x : CantorDyadicGroup}
    (hx : x ∉ dyadicSubgroup n) : truncRieszKernel s n x = rieszKernel s x := by
  have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ (dyadicSubgroup n).zero_mem)
  rw [truncRieszKernel_def]; split_ifs <;> tauto

/-- On `dyadicSubgroup n \ {0}`, `truncRieszKernel s n` equals `2 ^ (n * s)`. -/
theorem truncRieszKernel_of_mem_dyadicSubgroup_of_ne_zero (s : ℝ) {n : ℕ}
    {x : CantorDyadicGroup} (hx : x ∈ dyadicSubgroup n) (hx0 : x ≠ 0) :
    truncRieszKernel s n x = (2 : ℝ) ^ ((n : ℝ) * s) := by
  rw [truncRieszKernel_def]; split_ifs <;> tauto

/-- Unpunctured coset-constant companion kernel to `truncRieszKernel s n`, equal to `2 ^ (n * s)`
on `dyadicSubgroup n` and `rieszKernel s x` outside `dyadicSubgroup n`. -/
noncomputable def walshPolyKernel (s : ℝ) (n : ℕ) (x : CantorDyadicGroup) : ℝ :=
  if x ∈ dyadicSubgroup n then (2 : ℝ) ^ ((n : ℝ) * s) else rieszKernel s x

/-- Definitional unfolding of `walshPolyKernel`. -/
theorem walshPolyKernel_def (s : ℝ) (n : ℕ) (x : CantorDyadicGroup) :
    walshPolyKernel s n x =
      if x ∈ dyadicSubgroup n then (2 : ℝ) ^ ((n : ℝ) * s) else rieszKernel s x := by
  rfl

/-- `walshPolyKernel s n 0 = 2 ^ (n * s)`. -/
@[simp, grind =] theorem walshPolyKernel_zero (s : ℝ) (n : ℕ) :
    walshPolyKernel s n 0 = (2 : ℝ) ^ ((n : ℝ) * s) := by
  simp [walshPolyKernel_def]

/-- On `dyadicSubgroup n`, `walshPolyKernel s n` takes value `2 ^ (n * s)`. -/
theorem walshPolyKernel_of_mem_dyadicSubgroup (s : ℝ) {n : ℕ} {x : CantorDyadicGroup}
    (hx : x ∈ dyadicSubgroup n) : walshPolyKernel s n x = (2 : ℝ) ^ ((n : ℝ) * s) := by
  simp [walshPolyKernel_def, hx]

/-- Outside `dyadicSubgroup n`, `walshPolyKernel s n` agrees with `rieszKernel s`. -/
theorem walshPolyKernel_of_notMem_dyadicSubgroup (s : ℝ) {n : ℕ} {x : CantorDyadicGroup}
    (hx : x ∉ dyadicSubgroup n) : walshPolyKernel s n x = rieszKernel s x := by
  simp [walshPolyKernel_def, hx]

/-- On nonzero elements, `walshPolyKernel s n` agrees with `truncRieszKernel s n`. -/
theorem walshPolyKernel_eq_truncRieszKernel_of_ne_zero (s : ℝ) (n : ℕ) {x : CantorDyadicGroup}
    (hx : x ≠ 0) : walshPolyKernel s n x = truncRieszKernel s n x := by
  simp [walshPolyKernel_def, truncRieszKernel_def, hx]

/-! ### 3. `s`-Potential and `s`-Energy Definitions -/

/-- The `ℝ≥0∞`-valued dyadic Riesz `s`-potential `Φ_s μ x = ∫⁻ y, ofReal (ϕ_s (x - y)) ∂μ`. -/
noncomputable def rieszPotential (s : ℝ) (μ : Measure CantorDyadicGroup)
    (x : CantorDyadicGroup) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (rieszKernel s (x - y)) ∂μ

/-- Definitional unfolding of `rieszPotential`. -/
theorem rieszPotential_def (s : ℝ) (μ : Measure CantorDyadicGroup) (x : CantorDyadicGroup) :
    rieszPotential s μ x = ∫⁻ y, ENNReal.ofReal (rieszKernel s (x - y)) ∂μ := by
  rfl

/-- The `ℝ≥0∞`-valued dyadic Riesz `s`-energy `I_s(μ) = ∫⁻ x, Φ_s μ x ∂μ`. -/
noncomputable def rieszEnergy (s : ℝ) (μ : Measure CantorDyadicGroup) : ℝ≥0∞ :=
  ∫⁻ x, rieszPotential s μ x ∂μ

/-- Definitional unfolding of `rieszEnergy`. -/
theorem rieszEnergy_def (s : ℝ) (μ : Measure CantorDyadicGroup) :
    rieszEnergy s μ = ∫⁻ x, rieszPotential s μ x ∂μ := by
  rfl

/-- The level-`n` truncated `s`-potential `Φ_s^n μ x = ∫⁻ y, ofReal (ϕ_s^n (x - y)) ∂μ`. -/
noncomputable def truncRieszPotential (s : ℝ) (n : ℕ) (μ : Measure CantorDyadicGroup)
    (x : CantorDyadicGroup) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (truncRieszKernel s n (x - y)) ∂μ

/-- Definitional unfolding of `truncRieszPotential`. -/
theorem truncRieszPotential_def (s : ℝ) (n : ℕ) (μ : Measure CantorDyadicGroup)
    (x : CantorDyadicGroup) :
    truncRieszPotential s n μ x = ∫⁻ y, ENNReal.ofReal (truncRieszKernel s n (x - y)) ∂μ := by
  rfl

/-- The level-`n` truncated `s`-energy `I_s^n(μ) = ∫⁻ x, Φ_s^n μ x ∂μ`. -/
noncomputable def truncRieszEnergy (s : ℝ) (n : ℕ) (μ : Measure CantorDyadicGroup) : ℝ≥0∞ :=
  ∫⁻ x, truncRieszPotential s n μ x ∂μ

/-- Definitional unfolding of `truncRieszEnergy`. -/
theorem truncRieszEnergy_def (s : ℝ) (n : ℕ) (μ : Measure CantorDyadicGroup) :
    truncRieszEnergy s n μ = ∫⁻ x, truncRieszPotential s n μ x ∂μ := by
  rfl

end Papers.arxiv_2509_12054
