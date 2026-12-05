module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Viguerie and Elisa Iacomini,
   "Aging and mortality of persons with HIV: a novel Kalman Filtering and DMD framework",
   arXiv:2503.16297v1, https://arxiv.org/abs/2503.16297v1. Original paper copyright (c) 2025
   Alex Viguerie and Elisa Iacomini, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
public import Papers.arxiv_2503_16297.AgeStructuredPDE
public import Papers.arxiv_2503_16297.EnsembleKalman
public import Papers.arxiv_2503_16297.NonnegDMD

/-!
# Spectral Mortality Forecasting and Coupled Demographic Projection

Spectral asymptotic analysis of nonnegative Dynamic Mode Decomposition (DMD) mortality operators,
irreducible and primitive Perron--Frobenius stationary mortality theory, continuous age-basis
coupled PDE and Ensemble Kalman Inversion (EKI) forecast nonnegativity, and a biologically-scaled
11-year (`2009`--`2019`) master witness on two age cohorts.

## Main declarations

* **Modal power expansion and spectral asymptotic limit**:
  `pow_map_ofReal_mulVec_modal_sum`, `norm_pow_map_ofReal_mulVec_sub_le`,
  `tendsto_pow_map_ofReal_mulVec_modal_limit`, `pow_nonnegDMDForecast_modal_sum`,
  `norm_nonnegDMDForecast_sub_le`, `tendsto_nonnegDMDForecast_modal_limit`.
* **Irreducible and primitive Perron--Frobenius mortality asymptotics**:
  `IsIrreducible.isEntrywiseNonneg`, `IsIrreducible.pos_of_fixed_nonneg`,
  `IsIrreducible.exists_eq_smul_of_fixed_pos`,
  `IsIrreducible.rootMultiplicity_one_of_fixed_pos`,
  `IsIrreducible.perronRoot_eq_one_of_fixed_pos`,
  `IsIrreducible.perronProjection_mulVec_pos`,
  `IsPrimitive.tendsto_nonnegDMDForecast_of_fixed_pos`,
  `IsPrimitive.tendsto_nonnegDMDForecast_and_pos_of_fixed_pos`.
* **Coupled nonnegative DMD + age-structured PDE + EKI forecast pipeline**:
  `interpolatedProfile`, `interpolatedProfile_def`, `interpolatedProfile_apply`,
  `continuous_interpolatedProfile`, `interpolatedProfile_nonneg`, `forecast_pipeline_nonneg`.
* **Biologically-scaled 11-snapshot master witness**:
  `demoTransition`, `demoTransition_def`, `demoBaseMortality`, `demoBaseMortality_def`,
  `demoMortalitySeq`, `demoMortalitySeq_def`, `demoMortalitySeq_apply`,
  `demoTransition_mulVec_ones`, `demoTransition_mulVec_secondary`,
  `nonnegDMDForecast_demoTransition_eq`, `demoMortalitySeq_bounds`, `demoMortalitySeq_pos`,
  `demoMortalitySeq_temporal_regularity`, `isEntrywiseNonneg_demoTransition`,
  `isPrimitive_demoTransition`, `isIrreducible_demoTransition`,
  `demoTransition_mul_snapshotLeft`, `isNonnegDMD_demoTransition`,
  `mulVec_transpose_snapshotLeft_demoMortalitySeq_injective`,
  `existsUnique_isNonnegDMD_demoMortalitySeq`, `isNonnegDMD_demoMortalitySeq_iff`,
  `perronRoot_demoTransition`, `perronProjection_demoTransition_mulVec_base`,
  `tendsto_nonnegDMDForecast_demoTransition`.

## Source correspondence

`arXiv:2503.16297v1`:
* Section 3.2.1 (`\eqref{mortLim}`): complex and real eigenmode forecast
  expansions, geometric decay bounds, and long-term modal limit `a₁ • v₁` via
  `pow_map_ofReal_mulVec_modal_sum`, `norm_pow_map_ofReal_mulVec_sub_le`,
  `tendsto_pow_map_ofReal_mulVec_modal_limit`, `pow_nonnegDMDForecast_modal_sum`,
  `norm_nonnegDMDForecast_sub_le`, `tendsto_nonnegDMDForecast_modal_limit`.
* Section 3.2.1 Perron--Frobenius Remark: strict positivity, algebraic and geometric
  simplicity of the unit eigenvalue, and primitive rank-one convergence via
  `IsIrreducible.isEntrywiseNonneg`, `IsIrreducible.pos_of_fixed_nonneg`,
  `IsIrreducible.exists_eq_smul_of_fixed_pos`,
  `IsIrreducible.rootMultiplicity_one_of_fixed_pos`,
  `IsIrreducible.perronRoot_eq_one_of_fixed_pos`,
  `IsIrreducible.perronProjection_mulVec_pos`,
  `IsPrimitive.tendsto_nonnegDMDForecast_of_fixed_pos`,
  `IsPrimitive.tendsto_nonnegDMDForecast_and_pos_of_fixed_pos`.
* Sections 2.1, 2.2, 2.3.3, and 3.2.2--3.2.3 (`\eqref{eq:model}`, `\label{alg:InvKF}`,
  `\eqref{mortRateScen}`, `\eqref{diagRateScen}`): coupled discrete-to-continuous nonnegative
  DMD + McKendrick--von Foerster PDE + EKI mortality forecast workflow via
  `interpolatedProfile`, `continuous_interpolatedProfile`, `interpolatedProfile_nonneg`,
  `forecast_pipeline_nonneg`.
* Sections 2.3.3--2.3.4 and 3.2.1 (`\eqref{mortRateScen}`, `\eqref{strictPos}`, `\eqref{tempReg}`,
  `\eqref{mortLim}`): 11-snapshot (`2009`--`2019`) biologically-scaled witness with eigenvalues
  `1` and `87 / 100 = 0.87` via `demoTransition`, `demoBaseMortality`, `demoMortalitySeq`, and
  their uniqueness and convergence theorems.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology Matrix

namespace Papers.arxiv_2503_16297

/-! ### 1. Modal Power Expansion and Spectral Asymptotic Limit -/

section ModalLimit

private lemma mulVec_sum_aux {m n ι R : Type*} [Fintype n] [CommSemiring R]
    (A : Matrix m n R) (s : Finset ι) (f : ι → n → R) :
    A *ᵥ (∑ i ∈ s, f i) = ∑ i ∈ s, A *ᵥ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Matrix.mulVec_add, ih, Finset.sum_insert ha]

private lemma pow_mulVec_modal_sum_aux {m ι R : Type*} [Fintype m] [DecidableEq m]
    [CommSemiring R] {B : Matrix m m R} {v₁ : m → R} {s : Finset ι} {ξ : ι → R}
    {v : ι → m → R} {a₁ : R} {a : ι → R} {μ₀ : m → R}
    (hv₁ : B *ᵥ v₁ = v₁) (hv : ∀ i ∈ s, B *ᵥ v i = ξ i • v i)
    (hμ₀ : μ₀ = a₁ • v₁ + ∑ i ∈ s, a i • v i) (k : ℕ) :
    (B ^ k) *ᵥ μ₀ = a₁ • v₁ + ∑ i ∈ s, (ξ i ^ k * a i) • v i := by
  have hv₁' : B *ᵥ v₁ = (1 : R) • v₁ := by rwa [one_smul]
  rw [hμ₀, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.pow_mulVec_eq_pow_smul hv₁' k, one_pow,
    one_smul, mulVec_sum_aux]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Matrix.mulVec_smul, Matrix.pow_mulVec_eq_pow_smul (hv i hi) k, smul_smul, mul_comm]

private lemma norm_pow_mulVec_sub_le_aux {m ι 𝕜 : Type*} [Fintype m] [DecidableEq m]
    [NormedField 𝕜] {B : Matrix m m 𝕜} {v₁ : m → 𝕜} {s : Finset ι} {ξ : ι → 𝕜}
    {v : ι → m → 𝕜} {a₁ : 𝕜} {a : ι → 𝕜} {μ₀ : m → 𝕜} {ρ : ℝ}
    (hv₁ : B *ᵥ v₁ = v₁) (hv : ∀ i ∈ s, B *ᵥ v i = ξ i • v i)
    (hμ₀ : μ₀ = a₁ • v₁ + ∑ i ∈ s, a i • v i) (hρ : ∀ i ∈ s, ‖ξ i‖ ≤ ρ) (k : ℕ) :
    ‖(B ^ k) *ᵥ μ₀ - a₁ • v₁‖ ≤ (∑ i ∈ s, ‖a i‖ * ‖v i‖) * ρ ^ k := by
  calc ‖(B ^ k) *ᵥ μ₀ - a₁ • v₁‖
      = ‖∑ i ∈ s, (ξ i ^ k * a i) • v i‖ := by
          rw [pow_mulVec_modal_sum_aux hv₁ hv hμ₀ k, add_sub_cancel_left]
    _ ≤ ∑ i ∈ s, ‖(ξ i ^ k * a i) • v i‖ := norm_sum_le s _
    _ = ∑ i ∈ s, (‖a i‖ * ‖v i‖) * ‖ξ i‖ ^ k := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, norm_mul, norm_pow]
          ring
    _ ≤ ∑ i ∈ s, (‖a i‖ * ‖v i‖) * ρ ^ k := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hρ i hi) k)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (∑ i ∈ s, ‖a i‖ * ‖v i‖) * ρ ^ k := (Finset.sum_mul _ _ _).symm

private lemma tendsto_finset_sum_zero_aux {α β ι : Type*} [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {l : Filter α} {s : Finset ι}
    {f : ι → α → β} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, tendsto_const_nhds]
  | insert j t hj ih =>
    have hj0 := hf j (Finset.mem_insert_self j t)
    have ht0 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert hj, add_zero] using hj0.add ht0

private lemma tendsto_pow_mulVec_modal_limit_aux {m ι 𝕜 : Type*} [Fintype m] [DecidableEq m]
    [NormedField 𝕜] {B : Matrix m m 𝕜} {v₁ : m → 𝕜} {s : Finset ι} {ξ : ι → 𝕜}
    {v : ι → m → 𝕜} {a₁ : 𝕜} {a : ι → 𝕜} {μ₀ : m → 𝕜}
    (hv₁ : B *ᵥ v₁ = v₁) (hv : ∀ i ∈ s, B *ᵥ v i = ξ i • v i)
    (hξ : ∀ i ∈ s, ‖ξ i‖ < 1) (hμ₀ : μ₀ = a₁ • v₁ + ∑ i ∈ s, a i • v i) :
    Tendsto (fun k : ℕ ↦ (B ^ k) *ᵥ μ₀) atTop (𝓝 (a₁ • v₁)) := by
  have hsum : Tendsto (fun k : ℕ ↦ ∑ i ∈ s, (ξ i ^ k * a i) • v i) atTop (𝓝 0) :=
    tendsto_finset_sum_zero_aux fun i hi ↦ by
      have hpow : Tendsto (fun k : ℕ ↦ ξ i ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hξ i hi)
      simpa only [zero_mul, zero_smul] using (hpow.mul_const (a i)).smul_const (v i)
  have hadd : Tendsto (fun k : ℕ ↦ a₁ • v₁ + ∑ i ∈ s, (ξ i ^ k * a i) • v i)
      atTop (𝓝 (a₁ • v₁)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hsum
  exact hadd.congr fun k ↦ (pow_mulVec_modal_sum_aux hv₁ hv hμ₀ k).symm

/-- Exact complex eigenmode power expansion of `((M.map Complex.ofReal) ^ k) *ᵥ μ₀` for an initial
vector `μ₀ = a₁ • v₁ + ∑ i ∈ s, a i • v i` decomposed into a unit-eigenvalue mode `v₁` and
secondary complex eigenmodes `(ξ i, v i)`. -/
theorem pow_map_ofReal_mulVec_modal_sum {m ι : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} {v₁ : m → ℂ} {s : Finset ι} {ξ : ι → ℂ} {v : ι → m → ℂ}
    {a₁ : ℂ} {a : ι → ℂ} {μ₀ : m → ℂ}
    (hv₁ : M.map Complex.ofReal *ᵥ v₁ = v₁)
    (hv : ∀ i ∈ s, M.map Complex.ofReal *ᵥ v i = ξ i • v i)
    (hμ₀ : μ₀ = a₁ • v₁ + ∑ i ∈ s, a i • v i) (k : ℕ) :
    ((M.map Complex.ofReal) ^ k) *ᵥ μ₀ = a₁ • v₁ + ∑ i ∈ s, (ξ i ^ k * a i) • v i :=
  pow_mulVec_modal_sum_aux hv₁ hv hμ₀ k

/-- Quantitative geometric error bound on `((M.map Complex.ofReal) ^ k) *ᵥ μ₀ - a₁ • v₁` when all
secondary complex eigenvalues satisfy `‖ξ i‖ ≤ ρ`. -/
theorem norm_pow_map_ofReal_mulVec_sub_le {m ι : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} {v₁ : m → ℂ} {s : Finset ι} {ξ : ι → ℂ} {v : ι → m → ℂ}
    {a₁ : ℂ} {a : ι → ℂ} {μ₀ : m → ℂ} {ρ : ℝ}
    (hv₁ : M.map Complex.ofReal *ᵥ v₁ = v₁)
    (hv : ∀ i ∈ s, M.map Complex.ofReal *ᵥ v i = ξ i • v i)
    (hμ₀ : μ₀ = a₁ • v₁ + ∑ i ∈ s, a i • v i)
    (hρ : ∀ i ∈ s, ‖ξ i‖ ≤ ρ) (k : ℕ) :
    ‖((M.map Complex.ofReal) ^ k) *ᵥ μ₀ - a₁ • v₁‖ ≤ (∑ i ∈ s, ‖a i‖ * ‖v i‖) * ρ ^ k :=
  norm_pow_mulVec_sub_le_aux hv₁ hv hμ₀ hρ k

/-- Complex modal asymptotic limit: if `M.map Complex.ofReal` fixes `v₁` and every secondary
eigenmode `v i` (`i ∈ s`) has complex eigenvalue `ξ i` with `‖ξ i‖ < 1`, then the iterated
forecast `((M.map Complex.ofReal) ^ k) *ᵥ μ₀` converges to `a₁ • v₁` as `k → ∞`. -/
theorem tendsto_pow_map_ofReal_mulVec_modal_limit {m ι : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} {v₁ : m → ℂ} {s : Finset ι} {ξ : ι → ℂ} {v : ι → m → ℂ}
    {a₁ : ℂ} {a : ι → ℂ} {μ₀ : m → ℂ}
    (hv₁ : M.map Complex.ofReal *ᵥ v₁ = v₁)
    (hv : ∀ i ∈ s, M.map Complex.ofReal *ᵥ v i = ξ i • v i)
    (hξ : ∀ i ∈ s, ‖ξ i‖ < 1)
    (hμ₀ : μ₀ = a₁ • v₁ + ∑ i ∈ s, a i • v i) :
    Tendsto (fun k : ℕ ↦ ((M.map Complex.ofReal) ^ k) *ᵥ μ₀) atTop (𝓝 (a₁ • v₁)) :=
  tendsto_pow_mulVec_modal_limit_aux hv₁ hv hξ hμ₀

/-- Real eigenmode expansion of the `k`-step forecast `nonnegDMDForecast M μ₀ k` into a fixed mode
`a₁ • v₁` and damped real eigenmodes `(ξ i ^ k * a i) • v i`. -/
theorem pow_nonnegDMDForecast_modal_sum {m ι : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} {v₁ : m → ℝ} {s : Finset ι} {ξ : ι → ℝ} {v : ι → m → ℝ}
    {a₁ : ℝ} {a : ι → ℝ} {μ₀ : m → ℝ}
    (hv₁ : M *ᵥ v₁ = v₁)
    (hv : ∀ i ∈ s, M *ᵥ v i = ξ i • v i)
    (hμ₀ : μ₀ = a₁ • v₁ + ∑ i ∈ s, a i • v i) (k : ℕ) :
    nonnegDMDForecast M μ₀ k = a₁ • v₁ + ∑ i ∈ s, (ξ i ^ k * a i) • v i := by
  rw [nonnegDMDForecast_def]
  exact pow_mulVec_modal_sum_aux hv₁ hv hμ₀ k

/-- Quantitative geometric decay bound on `nonnegDMDForecast M μ₀ k - a₁ • v₁` when every
secondary real eigenvalue satisfies `|ξ i| ≤ ρ`. -/
theorem norm_nonnegDMDForecast_sub_le {m ι : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} {v₁ : m → ℝ} {s : Finset ι} {ξ : ι → ℝ} {v : ι → m → ℝ}
    {a₁ : ℝ} {a : ι → ℝ} {μ₀ : m → ℝ} {ρ : ℝ}
    (hv₁ : M *ᵥ v₁ = v₁)
    (hv : ∀ i ∈ s, M *ᵥ v i = ξ i • v i)
    (hμ₀ : μ₀ = a₁ • v₁ + ∑ i ∈ s, a i • v i)
    (hρ : ∀ i ∈ s, |ξ i| ≤ ρ) (k : ℕ) :
    ‖nonnegDMDForecast M μ₀ k - a₁ • v₁‖ ≤ (∑ i ∈ s, |a i| * ‖v i‖) * ρ ^ k := by
  rw [nonnegDMDForecast_def]
  simpa only [Real.norm_eq_abs] using
    norm_pow_mulVec_sub_le_aux hv₁ hv hμ₀ (fun i hi ↦ by simpa [Real.norm_eq_abs] using hρ i hi) k

/-- Real modal asymptotic limit: if `M *ᵥ v₁ = v₁` and every secondary real eigenvalue `ξ i`
(`i ∈ s`) satisfies `|ξ i| < 1`, then `nonnegDMDForecast M μ₀ k` converges to `a₁ • v₁` as
`k → ∞`. -/
theorem tendsto_nonnegDMDForecast_modal_limit {m ι : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} {v₁ : m → ℝ} {s : Finset ι} {ξ : ι → ℝ} {v : ι → m → ℝ}
    {a₁ : ℝ} {a : ι → ℝ} {μ₀ : m → ℝ}
    (hv₁ : M *ᵥ v₁ = v₁)
    (hv : ∀ i ∈ s, M *ᵥ v i = ξ i • v i)
    (hξ : ∀ i ∈ s, |ξ i| < 1)
    (hμ₀ : μ₀ = a₁ • v₁ + ∑ i ∈ s, a i • v i) :
    Tendsto (fun k : ℕ ↦ nonnegDMDForecast M μ₀ k) atTop (𝓝 (a₁ • v₁)) := by
  refine (tendsto_pow_mulVec_modal_limit_aux hv₁ hv
    (fun i hi ↦ by simpa [Real.norm_eq_abs] using hξ i hi) hμ₀).congr fun k ↦ ?_
  rw [nonnegDMDForecast_def]

end ModalLimit

/-! ### 2. Irreducible and Primitive Perron--Frobenius Asymptotics -/

section PerronAsymptotics

/-- Every irreducible real matrix is entrywise nonnegative (`Matrix.IsEntrywiseNonneg`). -/
theorem IsIrreducible.isEntrywiseNonneg {m : Type*} {M : Matrix m m ℝ}
    (hM : M.IsIrreducible) : M.IsEntrywiseNonneg :=
  Matrix.isEntrywiseNonneg_iff.mpr hM.nonneg

/-- Strict positivity of a fixed mortality eigenvector: any nonzero entrywise nonnegative vector
`w` fixed by an irreducible real matrix `M` (`M *ᵥ w = w`) is strictly positive in every entry. -/
theorem IsIrreducible.pos_of_fixed_nonneg {m : Type*} [Fintype m] {M : Matrix m m ℝ}
    {w : m → ℝ} (hM : M.IsIrreducible) (hw_nonneg : ∀ i, 0 ≤ w i) (hw_ne : w ≠ 0)
    (hfixed : M *ᵥ w = w) : ∀ i, 0 < w i :=
  fun i ↦ hM.pos_of_mulVec_eq_smul hw_nonneg hw_ne (by rwa [one_smul]) i

/-- Geometric simplicity of the fixed mortality space: if an irreducible real matrix `M` fixes a
strictly positive vector `w`, then every fixed vector `u` (`M *ᵥ u = u`) is a scalar multiple of
`w`. -/
theorem IsIrreducible.exists_eq_smul_of_fixed_pos {m : Type*} [Fintype m]
    {M : Matrix m m ℝ} {w u : m → ℝ} (hM : M.IsIrreducible) (hw : ∀ i, 0 < w i)
    (hfixed : M *ᵥ w = w) (hu : M *ᵥ u = u) : ∃ c : ℝ, u = c • w :=
  hM.exists_eq_smul_of_mulVec_eq_smul hw (by rwa [one_smul]) (by rwa [one_smul])

/-- Algebraic simplicity of eigenvalue `1`: if an irreducible real matrix `M` on a nonempty finite
type fixes a strictly positive vector `w`, then `1` is a simple root of `M.charpoly`. -/
theorem IsIrreducible.rootMultiplicity_one_of_fixed_pos {m : Type*} [Fintype m]
    [DecidableEq m] [Nonempty m] {M : Matrix m m ℝ} {w : m → ℝ}
    (hM : M.IsIrreducible) (hw : ∀ i, 0 < w i) (hfixed : M *ᵥ w = w) :
    M.charpoly.rootMultiplicity 1 = 1 :=
  hM.rootMultiplicity_charpoly_eq_one hw (by rwa [one_smul])

/-- Unit Perron root characterization: if an irreducible real matrix `M` on a nonempty finite type
fixes a strictly positive vector `v₁`, then `M.perronRoot = 1`. -/
theorem IsIrreducible.perronRoot_eq_one_of_fixed_pos {m : Type*} [Fintype m] [Nonempty m]
    {M : Matrix m m ℝ} {v₁ : m → ℝ} (hM : M.IsIrreducible) (hv₁ : ∀ i, 0 < v₁ i)
    (hfixed : M *ᵥ v₁ = v₁) : M.perronRoot = 1 :=
  Matrix.perronRoot_eq_of_isIrreducible_mulVec hM zero_le_one hv₁ (by rwa [one_smul])

/-- Applying the Perron projection `hM.perronProjection` of an irreducible real matrix `M` to any
nonzero nonnegative initial profile `μ₀` yields a vector with strictly positive entries in every
age group. -/
theorem IsIrreducible.perronProjection_mulVec_pos {m : Type*} [Fintype m] [Nonempty m]
    {M : Matrix m m ℝ} (hM : M.IsIrreducible) {μ₀ : m → ℝ}
    (hμ₀_nonneg : ∀ i, 0 ≤ μ₀ i) (hμ₀_ne : μ₀ ≠ 0) :
    ∀ i, 0 < (hM.perronProjection *ᵥ μ₀) i :=
  fun i ↦ Matrix.mulVec_pos hM.perronProjection_pos hμ₀_nonneg hμ₀_ne i

/-- Primitive rank-one forecast convergence: if a primitive real matrix `M` on a nonempty finite
type fixes a strictly positive vector `v₁`, then for every initial vector `μ₀ : m → ℝ`,
`nonnegDMDForecast M μ₀ k` converges to `hM.isIrreducible.perronProjection *ᵥ μ₀` as `k → ∞`. -/
theorem IsPrimitive.tendsto_nonnegDMDForecast_of_fixed_pos {m : Type*} [Fintype m]
    [DecidableEq m] [Nonempty m] {M : Matrix m m ℝ} {v₁ : m → ℝ}
    (hM : M.IsPrimitive) (hv₁ : ∀ i, 0 < v₁ i) (hfixed : M *ᵥ v₁ = v₁) (μ₀ : m → ℝ) :
    Tendsto (fun k : ℕ ↦ nonnegDMDForecast M μ₀ k) atTop
      (𝓝 (hM.isIrreducible.perronProjection *ᵥ μ₀)) := by
  have hr : M.perronRoot = 1 :=
    IsIrreducible.perronRoot_eq_one_of_fixed_pos hM.isIrreducible hv₁ hfixed
  have hpow : Tendsto (fun k : ℕ ↦ M ^ k) atTop (𝓝 hM.isIrreducible.perronProjection) := by
    have hlim := hM.tendsto_pow_perronRoot_inv_smul
    rwa [hr, inv_one, one_smul] at hlim
  have hcont : Continuous (fun A : Matrix m m ℝ ↦ A *ᵥ μ₀) :=
    continuous_id.matrix_mulVec continuous_const
  exact ((hcont.tendsto hM.isIrreducible.perronProjection).comp hpow).congr fun k ↦
    (nonnegDMDForecast_def M μ₀ k).symm

/-- For a primitive matrix `M` fixing a strictly positive vector `v₁` and any nonzero nonnegative
initial mortality profile `μ₀`, `nonnegDMDForecast M μ₀ k` converges to
`hM.isIrreducible.perronProjection *ᵥ μ₀`, and that limiting profile is strictly positive in every
age group. -/
theorem IsPrimitive.tendsto_nonnegDMDForecast_and_pos_of_fixed_pos {m : Type*} [Fintype m]
    [DecidableEq m] [Nonempty m] {M : Matrix m m ℝ} {v₁ μ₀ : m → ℝ}
    (hM : M.IsPrimitive) (hv₁ : ∀ i, 0 < v₁ i) (hfixed : M *ᵥ v₁ = v₁)
    (hμ₀_nonneg : ∀ i, 0 ≤ μ₀ i) (hμ₀_ne : μ₀ ≠ 0) :
    Tendsto (fun k : ℕ ↦ nonnegDMDForecast M μ₀ k) atTop
        (𝓝 (hM.isIrreducible.perronProjection *ᵥ μ₀)) ∧
      ∀ i, 0 < (hM.isIrreducible.perronProjection *ᵥ μ₀) i :=
  ⟨IsPrimitive.tendsto_nonnegDMDForecast_of_fixed_pos hM hv₁ hfixed μ₀,
    IsIrreducible.perronProjection_mulVec_pos hM.isIrreducible hμ₀_nonneg hμ₀_ne⟩

end PerronAsymptotics

/-! ### 3. Coupled Nonnegative DMD, Age-Structured PDE, and EKI Forecast Pipeline -/

section CoupledPipeline

/-- Continuous age profile `a ↦ ∑ i, coeff i * basis i a` obtained by interpolating a discrete
age-node vector `coeff : m → ℝ` against age basis functions `basis : m → ℝ → ℝ`. -/
def interpolatedProfile {m : Type*} [Fintype m] (basis : m → ℝ → ℝ) (coeff : m → ℝ)
    (a : ℝ) : ℝ :=
  ∑ i : m, coeff i * basis i a

/-- Definitional formula for `Matrix.interpolatedProfile`. -/
theorem interpolatedProfile_def {m : Type*} [Fintype m] (basis : m → ℝ → ℝ) (coeff : m → ℝ) :
    interpolatedProfile basis coeff = fun a ↦ ∑ i : m, coeff i * basis i a := rfl

@[simp, grind =]
theorem interpolatedProfile_apply {m : Type*} [Fintype m] (basis : m → ℝ → ℝ) (coeff : m → ℝ)
    (a : ℝ) :
    interpolatedProfile basis coeff a = ∑ i : m, coeff i * basis i a := rfl

private lemma continuous_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | insert j t hj ih =>
    have hj_c := hf j (Finset.mem_insert_self j t)
    have ht_c := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert hj]
    exact continuous_add.comp (hj_c.prodMk ht_c)

/-- Continuity of `interpolatedProfile basis coeff` when every basis function `basis i` is
continuous. -/
theorem continuous_interpolatedProfile {m : Type*} [Fintype m] {basis : m → ℝ → ℝ}
    (hbasis : ∀ i, Continuous (basis i)) (coeff : m → ℝ) :
    Continuous (interpolatedProfile basis coeff) := by
  rw [interpolatedProfile_def]
  exact continuous_finset_sum_aux Finset.univ fun i _ ↦ continuous_const.mul (hbasis i)

/-- Nonnegativity of `interpolatedProfile basis coeff a` under nonnegative discrete coefficients
`coeff` and nonnegative basis evaluations `basis i a`. -/
theorem interpolatedProfile_nonneg {m : Type*} [Fintype m] {basis : m → ℝ → ℝ}
    {coeff : m → ℝ} {a : ℝ} (hcoeff : ∀ i, 0 ≤ coeff i) (hbasis : ∀ i, 0 ≤ basis i a) :
    0 ≤ interpolatedProfile basis coeff a := by
  rw [interpolatedProfile_apply]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hcoeff i) (hbasis i)

/-- End-to-end positivity of the coupled demographic forecast pipeline: if `M` and `Λ` are
nonnegative DMD operators for mortality and new-diagnosis snapshots, baseline profiles `μBase` and
`srcBase` are nonnegative, the age-interpolation basis is nonnegative on `[0, ∞)` (with no
continuity assumption on `basis`), and `u` solves the zero-inflow age-structured PDE driven by the
`k`-step interpolated DMD forecasts with nonnegative initial datum `u₀`, then:
1. both `k`-step DMD forecasts `M.nonnegDMDForecast μBase k` and `Λ.nonnegDMDForecast srcBase k`
   are entrywise nonnegative,
2. the forecast population density `u a t` is nonnegative for all `a ≥ 0` and `t ∈ [t₀, t_end]`,
3. for every sub-year time grid `t_grid` in `[t₀, t_end]`, nonnegative step `dt`, and nonnegative
   age nodes `ageNodes`, the EKI accumulated annual mortality output is nonnegative in every age
   group. -/
theorem forecast_pipeline_nonneg {m p₁ p₂ : Type*} [Fintype m] [DecidableEq m]
    [Fintype p₁] [Fintype p₂]
    {X₁_μ X₂_μ : Matrix m p₁ ℝ} {M : Matrix m m ℝ}
    {X₁_src X₂_src : Matrix m p₂ ℝ} {Λ : Matrix m m ℝ}
    {μBase srcBase : m → ℝ} {basis : m → ℝ → ℝ}
    {k : ℕ} {u : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {t₀ t_end : ℝ}
    (hM : IsNonnegDMD X₁_μ X₂_μ M)
    (hΛ : IsNonnegDMD X₁_src X₂_src Λ)
    (hμBase : ∀ i, 0 ≤ μBase i)
    (hsrcBase : ∀ i, 0 ≤ srcBase i)
    (hbasis_nonneg : ∀ i, ∀ a ≥ 0, 0 ≤ basis i a)
    (hu : IsZeroInflowAgeStructuredSol u
      (fun a _t ↦ interpolatedProfile basis (nonnegDMDForecast M μBase k) a)
      (fun a _t ↦ interpolatedProfile basis (nonnegDMDForecast Λ srcBase k) a)
      u₀ t₀ t_end)
    (hu₀ : ∀ a ≥ 0, 0 ≤ u₀ a) :
    (∀ i, 0 ≤ nonnegDMDForecast M μBase k i) ∧
    (∀ i, 0 ≤ nonnegDMDForecast Λ srcBase k i) ∧
    (∀ a ≥ 0, ∀ t ∈ Set.Icc t₀ t_end, 0 ≤ u a t) ∧
    (∀ {n_steps : ℕ} {t_grid : Fin n_steps → ℝ}, (∀ s, t_grid s ∈ Set.Icc t₀ t_end) →
      ∀ {dt : ℝ}, 0 ≤ dt →
      ∀ {ageNodes : m → ℝ}, (∀ i, 0 ≤ ageNodes i) →
      ∀ i, 0 ≤ ekiAccumulatedMortality dt
        (nonnegDMDForecast M μBase k) (fun s i ↦ u (ageNodes i) (t_grid s)) i) := by
  have hμ_fore : ∀ i, 0 ≤ nonnegDMDForecast M μBase k i :=
    nonnegDMDForecast_nonneg (isNonnegDMD_iff.mp hM).1 hμBase k
  have hsrc_fore : ∀ i, 0 ≤ nonnegDMDForecast Λ srcBase k i :=
    nonnegDMDForecast_nonneg (isNonnegDMD_iff.mp hΛ).1 hsrcBase k
  have hμ_nonneg : ∀ a ≥ 0, ∀ _t ∈ Set.Icc t₀ t_end,
      0 ≤ interpolatedProfile basis (nonnegDMDForecast M μBase k) a :=
    fun a ha _ _ ↦ interpolatedProfile_nonneg hμ_fore fun i ↦ hbasis_nonneg i a ha
  have hsrc_nonneg : ∀ a ≥ 0, ∀ _t ∈ Set.Icc t₀ t_end,
      0 ≤ interpolatedProfile basis (nonnegDMDForecast Λ srcBase k) a :=
    fun a ha _ _ ↦ interpolatedProfile_nonneg hsrc_fore fun i ↦ hbasis_nonneg i a ha
  have hu_nonneg : ∀ a ≥ 0, ∀ t ∈ Set.Icc t₀ t_end, 0 ≤ u a t :=
    fun _ ha _ ht ↦ hu.nonneg hu₀ hμ_nonneg hsrc_nonneg ha ht
  refine ⟨hμ_fore, hsrc_fore, hu_nonneg,
    fun {n_steps} {t_grid} ht_grid {dt} hdt {ageNodes} hageNodes i ↦ ?_⟩
  exact ekiAccumulatedMortality_nonneg hdt hμ_fore
    (fun s j ↦ hu_nonneg (ageNodes j) (hageNodes j) (t_grid s) (ht_grid s)) i

end CoupledPipeline

/-! ### 4. Biologically-Scaled Intended-Domain Master Witness -/

section MasterWitness

open scoped Matrix.Norms.Frobenius

/-- Biologically-scaled `2 × 2` nonnegative mortality transition operator with Perron eigenvalue `1`
and secondary damping eigenvalue `87 / 100`. -/
def demoTransition : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 93 / 100
    | 0, 1 => 7 / 100
    | 1, 0 => 6 / 100
    | 1, 1 => 94 / 100

/-- Definitional formula for `Matrix.demoTransition`. -/
theorem demoTransition_def :
    demoTransition = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 93 / 100
      | 0, 1 => 7 / 100
      | 1, 0 => 6 / 100
      | 1, 1 => 94 / 100 := rfl

/-- Baseline two-cohort annual mortality vector `![3 / 100, 4 / 100]`. -/
def demoBaseMortality : Fin 2 → ℝ := ![3 / 100, 4 / 100]

/-- Definitional formula for `Matrix.demoBaseMortality`. -/
theorem demoBaseMortality_def : demoBaseMortality = ![3 / 100, 4 / 100] := rfl

/-- 11-snapshot annual mortality sequence (`t : Fin 11`) generated by iterating `demoTransition`
from `demoBaseMortality`. -/
def demoMortalitySeq (t : Fin 11) : Fin 2 → ℝ :=
  (demoTransition ^ (t : ℕ)) *ᵥ demoBaseMortality

/-- Definitional formula for `Matrix.demoMortalitySeq`. -/
theorem demoMortalitySeq_def (t : Fin 11) :
    demoMortalitySeq t = (demoTransition ^ (t : ℕ)) *ᵥ demoBaseMortality := rfl

@[simp, grind =]
theorem demoMortalitySeq_apply (t : Fin 11) (i : Fin 2) :
    demoMortalitySeq t i = ((demoTransition ^ (t : ℕ)) *ᵥ demoBaseMortality) i := rfl

/-- Strictly positive fixed Perron eigenvector `![1, 1]` of `demoTransition` for eigenvalue `1`. -/
theorem demoTransition_mulVec_ones : demoTransition *ᵥ ![1, 1] = ![1, 1] := by
  ext i
  fin_cases i <;> simp [demoTransition, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

/-- Secondary eigenvector `![7, -6]` of `demoTransition` for exact eigenvalue `87 / 100`. -/
theorem demoTransition_mulVec_secondary :
    demoTransition *ᵥ ![7, -6] = (87 / 100 : ℝ) • ![7, -6] := by
  ext i
  fin_cases i <;> simp [demoTransition, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

private lemma demoBaseMortality_modal_decomp :
    demoBaseMortality = (23 / 650 : ℝ) • ![1, 1] + (-1 / 1300 : ℝ) • ![7, -6] := by
  ext i
  fin_cases i <;> simp [demoBaseMortality] <;> norm_num

/-- Closed-form spectral formula for every `k`-step forecast of `demoTransition` starting from
`demoBaseMortality`. -/
theorem nonnegDMDForecast_demoTransition_eq (k : ℕ) :
    nonnegDMDForecast demoTransition demoBaseMortality k =
      (23 / 650 : ℝ) • ![1, 1] + ((87 / 100 : ℝ) ^ k * (-1 / 1300)) • ![7, -6] := by
  have hdecomp : demoBaseMortality =
      (23 / 650 : ℝ) • ![1, 1] + ∑ _i ∈ ({0} : Finset (Fin 1)), (-1 / 1300 : ℝ) • ![7, -6] := by
    simpa only [Finset.sum_singleton] using demoBaseMortality_modal_decomp
  simpa only [Finset.sum_singleton] using
    pow_nonnegDMDForecast_modal_sum demoTransition_mulVec_ones
      (s := ({0} : Finset (Fin 1))) (ξ := fun _ ↦ 87 / 100) (v := fun _ ↦ ![7, -6])
      (a := fun _ ↦ -1 / 1300) (fun _ _ ↦ demoTransition_mulVec_secondary) hdecomp k

/-- Every entry of the 11-year mortality sequence `demoMortalitySeq` lies in the biologically
realistic annual mortality interval `[3 / 100, 4 / 100]`. -/
theorem demoMortalitySeq_bounds (t : Fin 11) (i : Fin 2) :
    3 / 100 ≤ demoMortalitySeq t i ∧ demoMortalitySeq t i ≤ 4 / 100 := by
  have hpow_nn : 0 ≤ (87 / 100 : ℝ) ^ (t : ℕ) := pow_nonneg (by norm_num) _
  have hpow_le : (87 / 100 : ℝ) ^ (t : ℕ) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  revert i
  rw [Fin.forall_fin_two]
  have h0 := congrFun (nonnegDMDForecast_demoTransition_eq (t : ℕ)) 0
  have h1 := congrFun (nonnegDMDForecast_demoTransition_eq (t : ℕ)) 1
  rw [nonnegDMDForecast_def] at h0 h1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0 h1
  simp only [demoMortalitySeq_apply, h0, h1]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Every entry of `demoMortalitySeq` is strictly positive. -/
theorem demoMortalitySeq_pos (t : Fin 11) (i : Fin 2) : 0 < demoMortalitySeq t i := by
  linarith [(demoMortalitySeq_bounds t i).1]

/-- The 11-year witness `demoMortalitySeq` satisfies the two-sided temporal regularity condition
that consecutive annual mortality rates neither double nor halve in any age cohort. -/
theorem demoMortalitySeq_temporal_regularity (j : Fin 10) (i : Fin 2) :
    demoMortalitySeq j.castSucc i < 2 * demoMortalitySeq j.succ i ∧
      demoMortalitySeq j.succ i < 2 * demoMortalitySeq j.castSucc i := by
  obtain ⟨hl₁, hu₁⟩ := demoMortalitySeq_bounds j.castSucc i
  obtain ⟨hl₂, hu₂⟩ := demoMortalitySeq_bounds j.succ i
  exact ⟨by linarith, by linarith⟩

/-- `demoTransition` is entrywise nonnegative. -/
theorem isEntrywiseNonneg_demoTransition : demoTransition.IsEntrywiseNonneg :=
  Matrix.isEntrywiseNonneg_iff.mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [demoTransition] <;> norm_num

/-- `demoTransition` is primitive (all entries are strictly positive at power `k = 1`). -/
theorem isPrimitive_demoTransition : demoTransition.IsPrimitive := by
  refine ⟨fun i j ↦ isEntrywiseNonneg_demoTransition.apply i j, 1, Nat.one_pos, fun i j ↦ ?_⟩
  rw [pow_one]
  fin_cases i <;> fin_cases j <;> simp [demoTransition]

/-- `demoTransition` is irreducible. -/
theorem isIrreducible_demoTransition : demoTransition.IsIrreducible :=
  isPrimitive_demoTransition.isIrreducible

/-- Exact shift identity `demoTransition * snapshotLeft demoMortalitySeq =
snapshotRight demoMortalitySeq`. -/
theorem demoTransition_mul_snapshotLeft :
    demoTransition * snapshotLeft demoMortalitySeq = snapshotRight demoMortalitySeq := by
  ext i j
  have hcol : (demoTransition *ᵥ fun l ↦ snapshotLeft demoMortalitySeq l j) i =
      snapshotRight demoMortalitySeq i j := by
    have hvec : (fun l ↦ snapshotLeft demoMortalitySeq l j) = demoMortalitySeq j.castSucc := by
      ext l
      rw [snapshotLeft_apply]
    have hj : (j.castSucc : ℕ) + 1 = (j.succ : ℕ) := by
      rw [Fin.val_castSucc, Fin.val_succ]
    rw [hvec, demoMortalitySeq_def, Matrix.mulVec_mulVec, ← pow_succ', hj,
      ← demoMortalitySeq_apply, snapshotRight_apply]
  simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hcol

/-- `demoTransition` is a nonnegative DMD operator for the snapshot pair of `demoMortalitySeq`. -/
theorem isNonnegDMD_demoTransition :
    IsNonnegDMD (snapshotLeft demoMortalitySeq) (snapshotRight demoMortalitySeq)
      demoTransition := by
  rw [isNonnegDMD_iff]
  refine ⟨isEntrywiseNonneg_demoTransition, fun B _ ↦ ?_⟩
  rw [demoTransition_mul_snapshotLeft, sub_self, norm_zero]
  exact norm_nonneg (B * snapshotLeft demoMortalitySeq - snapshotRight demoMortalitySeq)

/-- Full row rank of `snapshotLeft demoMortalitySeq`: `(snapshotLeft demoMortalitySeq)ᵀ.mulVec` is
injective, witnessed by the nonzero `2 × 2` determinant of snapshot columns `0` and `1`. -/
theorem mulVec_transpose_snapshotLeft_demoMortalitySeq_injective :
    Function.Injective (snapshotLeft demoMortalitySeq)ᵀ.mulVec := by
  intro u v huv
  have h0 := congrFun huv 0
  have h1 := congrFun huv 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
    snapshotLeft_apply] at h0 h1
  have hc00 : demoMortalitySeq (0 : Fin 10).castSucc 0 = 3 / 100 := by
    simp [demoMortalitySeq_apply, demoBaseMortality]
  have hc01 : demoMortalitySeq (0 : Fin 10).castSucc 1 = 4 / 100 := by
    simp [demoMortalitySeq_apply, demoBaseMortality]
  have hc10 : demoMortalitySeq (1 : Fin 10).castSucc 0 = 307 / 10000 := by
    simp only [demoMortalitySeq_apply, Fin.val_castSucc, Fin.val_one, pow_one,
      demoTransition, demoBaseMortality, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hc11 : demoMortalitySeq (1 : Fin 10).castSucc 1 = 394 / 10000 := by
    simp only [demoMortalitySeq_apply, Fin.val_castSucc, Fin.val_one, pow_one,
      demoTransition, demoBaseMortality, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  rw [hc00, hc01] at h0
  rw [hc10, hc11] at h1
  funext i
  revert i
  rw [Fin.forall_fin_two]
  exact ⟨by linarith, by linarith⟩

/-- Existence and uniqueness of the nonnegative DMD operator on `demoMortalitySeq`. -/
theorem existsUnique_isNonnegDMD_demoMortalitySeq :
    ∃! M : Matrix (Fin 2) (Fin 2) ℝ,
      IsNonnegDMD (snapshotLeft demoMortalitySeq) (snapshotRight demoMortalitySeq) M :=
  existsUnique_isNonnegDMD_of_mulVec_injective
    mulVec_transpose_snapshotLeft_demoMortalitySeq_injective (snapshotRight demoMortalitySeq)

/-- `demoTransition` is the unique nonnegative DMD operator of `demoMortalitySeq`. -/
theorem isNonnegDMD_demoMortalitySeq_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    IsNonnegDMD (snapshotLeft demoMortalitySeq) (snapshotRight demoMortalitySeq) M ↔
      M = demoTransition := by
  refine ⟨fun hM ↦ ?_, fun hEq ↦ hEq ▸ isNonnegDMD_demoTransition⟩
  exact existsUnique_isNonnegDMD_demoMortalitySeq.unique hM isNonnegDMD_demoTransition

/-- `demoTransition` has Perron root equal to `1`. -/
theorem perronRoot_demoTransition : demoTransition.perronRoot = 1 :=
  IsIrreducible.perronRoot_eq_one_of_fixed_pos isIrreducible_demoTransition
    (fun i ↦ by fin_cases i <;> norm_num) demoTransition_mulVec_ones

/-- Explicit evaluation of the canonical rank-one Perron projection of `demoTransition` on
`demoBaseMortality`: `P *ᵥ ![3 / 100, 4 / 100] = (23 / 650) • ![1, 1]`. -/
theorem perronProjection_demoTransition_mulVec_base :
    isIrreducible_demoTransition.perronProjection *ᵥ demoBaseMortality =
      (23 / 650 : ℝ) • ![1, 1] := by
  have hP : Matrix.vecMulVec (![1, 1] : Fin 2 → ℝ) ![6 / 13, 7 / 13] =
      isIrreducible_demoTransition.perronProjection := by
    refine isIrreducible_demoTransition.vecMulVec_eq_perronProjection
      (r₁ := 1) (r₂ := 1)
      (fun i ↦ by fin_cases i <;> norm_num)
      (fun i ↦ by fin_cases i <;> norm_num)
      (by simpa only [one_smul] using demoTransition_mulVec_ones)
      ?_ ?_
    · ext i
      fin_cases i <;>
        simp [demoTransition, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
    · simp [dotProduct, Fin.sum_univ_two]
      norm_num
  rw [← hP]
  ext i
  fin_cases i <;>
    simp [demoBaseMortality, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] <;> norm_num

/-- Asymptotic mortality forecast limit on the master witness: iterating `demoTransition` on
`demoBaseMortality` converges to the strictly positive uniform rate `(23 / 650) • ![1, 1]`. -/
theorem tendsto_nonnegDMDForecast_demoTransition :
    Tendsto (fun k : ℕ ↦ nonnegDMDForecast demoTransition demoBaseMortality k) atTop
      (𝓝 ((23 / 650 : ℝ) • ![1, 1])) := by
  rw [← perronProjection_demoTransition_mulVec_base]
  exact IsPrimitive.tendsto_nonnegDMDForecast_of_fixed_pos isPrimitive_demoTransition
    (fun i ↦ by fin_cases i <;> norm_num) demoTransition_mulVec_ones demoBaseMortality

end MasterWitness

end Papers.arxiv_2503_16297
