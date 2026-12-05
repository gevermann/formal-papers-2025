module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye-Chao Liu, Jannis Halbey, Sebastian
   Pokutta, Sébastien Designolle, "Unified Toolbox for Multipartite Entanglement Certification",
   arXiv:2507.17435 (v3), https://arxiv.org/abs/2507.17435, DOI:
   https://doi.org/10.1103/tfsh-lwdj. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ConditionalGradient
public import PaperLib.Optimization.FrankWolfe.LineSearch
public import Papers.arxiv_2507_17435.DistanceAndWitness

/-!
# Vanilla Frank-Wolfe Algorithm and Dual-Gap Entanglement Criterion

Linear minimization oracle (LMO) over multipartite `k`-separable states, pure-state LMO reduction,
vanilla Frank-Wolfe algorithm with exact line search and `O(1 / (t + 2))` convergence, geometric
characterization of `k`-entanglement, and Frank-Wolfe dual-gap entanglement criteria
(`arXiv:2507.17435v3`), proved under standard Lean axioms.

## Main declarations

- **Frobenius real inner product and separable LMO**:
  `frobenius_real_inner_eq_re_trace_conjTranspose_mul`, `IsSeparableLMO`,
  `isSeparableLMO_iff_isLinearMinOracle`, `isSeparableLMO_iff_forall_pure`,
  `sInf_re_trace_kSeparableStates_eq_pure`, `exists_pure_isSeparableLMO`, and
  `exists_piKronecker_isSeparableLMO`.
- **Frank-Wolfe dual gap and exact line search**:
  `fwDualGapPair`, `fwDualGapPair_eq_stateDistSq`, `fwDualGap`, `fwDualGap_eq_frankWolfeGap`,
  `IsSeparableLMO.fwDualGap_eq`, `dualGapEfficiency`, `vanillaFWStep`, `isMinOn_vanillaFWStep`,
  `IsVanillaFWSeq`, `IsVanillaFWSeq.isExactLineSearchFW`, `exists_isVanillaFWSeq`,
  `IsVanillaFWSeq.stateDistSq_sub_sepDistSq_le`, and `IsVanillaFWSeq.exists_fwDualGapPair_lt`.
- **Geometric and dual-gap entanglement criteria**:
  `isKEntangled_iff_exists_forall_norm_sub_lt`, `isKEntangled_of_fwDualGapPair_lt_stateDistSq`,
  `isKEntangled_of_dualGapEfficiency_lt_one`, `isKEntangled_iff_exists_fwDualGap_lt_stateDistSq`,
  `isKEntangled_iff_exists_iterate_fwDualGapPair_lt`,
  `isKEntangled_iff_exists_iterate_dualGapEfficiency_lt_one`, and
  `exists_isKEntangled_stateDistSq_le_fwDualGapPair_fin_two`.

## Source correspondence

Read against `LHPD25_v3.tex` (`arXiv:2507.17435v3`):
- Lines 193-211 and 223-229 (`\eqref{eq:heuristic}`):
  `IsSeparableLMO`, `isSeparableLMO_iff_isLinearMinOracle`,
  `sInf_re_trace_kSeparableStates_eq_pure`, `exists_pure_isSeparableLMO`,
  `exists_piKronecker_isSeparableLMO`, `vanillaFWStep`, `IsVanillaFWSeq`,
  `IsVanillaFWSeq.stateDistSq_succ_le`, and `exists_isVanillaFWSeq`.
- Lines 237-248: `isKEntangled_iff_exists_forall_norm_sub_lt`.
- Lines 250-265 (eq. (3), eq. (4)): `fwDualGapPair`,
  `fwDualGapPair_eq_stateDistSq`, `fwDualGap`, `dualGapEfficiency`,
  `isKEntangled_of_fwDualGapPair_lt_stateDistSq`, `isKEntangled_of_dualGapEfficiency_lt_one`,
  `isKEntangled_iff_exists_fwDualGap_lt_stateDistSq`,
  `isKEntangled_iff_exists_iterate_fwDualGapPair_lt`, and
  `isKEntangled_iff_exists_iterate_dualGapEfficiency_lt_one`.

## Formalization notes

- Corollary 2 (`\label{coro:criterion}`, lines 256-258) writes that `ρ` is entangled if and only if
  `f(ρ, σ_t) > g_t` without quantifying over the iterate index `t`. Sufficiency holds at any single
  iterate `σ_t ∈ 𝒮_k` (`isKEntangled_of_fwDualGapPair_lt_stateDistSq`), whereas necessity holds
  existentially over `σ ∈ 𝒮_k` (`isKEntangled_iff_exists_fwDualGap_lt_stateDistSq`) and eventually
  along any exact-line-search Frank-Wolfe trajectory
  (`isKEntangled_iff_exists_iterate_fwDualGapPair_lt`), but not at an arbitrary single iterate
  (`exists_isKEntangled_stateDistSq_le_fwDualGapPair_fin_two`).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_17435

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Real Frobenius inner product and linear minimization oracle on `𝒮_k` -/

section SeparableLMO

section GeneralMatrix

variable {m : Type*} [Fintype m]

/-- The real Frobenius inner product `⟪A, B⟫_ℝ` on complex matrices equals `Re Tr(Aᴴ B)`. -/
theorem frobenius_real_inner_eq_re_trace_conjTranspose_mul (A B : Matrix m m ℂ) :
    ⟪A, B⟫_ℝ = ((Aᴴ * B).trace).re := by
  have hc := congrArg Complex.re (Matrix.frobenius_inner_eq_trace_conjTranspose_mul A B)
  rw [Matrix.frobenius_inner_eq_sum_conj_mul] at hc
  simp only [Matrix.frobenius_inner_def, Complex.inner, Complex.re_sum] at hc ⊢
  refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_).trans hc
  rw [mul_comm]

/-- For a Hermitian matrix `A`, the real Frobenius inner product `⟪A, B⟫_ℝ` equals `Re Tr(A B)`. -/
theorem frobenius_real_inner_eq_re_trace_mul_of_isHermitian {A : Matrix m m ℂ}
    (hA : A.IsHermitian) (B : Matrix m m ℂ) :
    ⟪A, B⟫_ℝ = ((A * B).trace).re := by
  rw [frobenius_real_inner_eq_re_trace_conjTranspose_mul, hA.eq]

/-- Dual-gap pairing `g(ρ, σ, ψ) = Re Tr((σ - ρ)ᴴ (σ - ψ))` between gradient `σ - ρ` and
conditional-gradient displacement `σ - ψ`. -/
def fwDualGapPair (ρ σ ψ : Matrix m m ℂ) : ℝ :=
  (((σ - ρ)ᴴ * (σ - ψ)).trace).re

/-- Definitional equation for `fwDualGapPair`. -/
theorem fwDualGapPair_def (ρ σ ψ : Matrix m m ℂ) :
    fwDualGapPair ρ σ ψ = (((σ - ρ)ᴴ * (σ - ψ)).trace).re := by rfl

/-- Expression of `fwDualGapPair` via the real Frobenius inner product `⟪σ - ρ, σ - ψ⟫_ℝ`. -/
theorem fwDualGapPair_eq_inner (ρ σ ψ : Matrix m m ℂ) :
    fwDualGapPair ρ σ ψ = ⟪σ - ρ, σ - ψ⟫_ℝ := by
  rw [fwDualGapPair_def, frobenius_real_inner_eq_re_trace_conjTranspose_mul]

/-- For Hermitian `ρ` and `σ`, `fwDualGapPair ρ σ ψ = Re Tr((σ - ρ)(σ - ψ))`. -/
theorem fwDualGapPair_of_isHermitian {ρ σ : Matrix m m ℂ} (hρ : ρ.IsHermitian)
    (hσ : σ.IsHermitian) (ψ : Matrix m m ℂ) :
    fwDualGapPair ρ σ ψ = (((σ - ρ) * (σ - ψ)).trace).re := by
  rw [fwDualGapPair_def, (hσ.sub hρ).eq]

/-- `fwDualGapPair ρ σ σ` vanishes. -/
@[simp] theorem fwDualGapPair_self_right (ρ σ : Matrix m m ℂ) :
    fwDualGapPair ρ σ σ = 0 := by
  simp [fwDualGapPair_def]

/-- Parallelogram / polarization rewrite of the dual gap:
`g_t = f(ρ, σ_t) + f(σ_t, ψ_t) - f(ρ, ψ_t)`. -/
theorem fwDualGapPair_eq_stateDistSq (ρ σ ψ : Matrix m m ℂ) :
    fwDualGapPair ρ σ ψ = stateDistSq ρ σ + stateDistSq σ ψ - stateDistSq ρ ψ := by
  rw [fwDualGapPair_def, re_trace_conjTranspose_sub_mul_sub_eq_stateDistSq]

/-- Exact quadratic expansion of `stateDistSq ρ (σ + γ • (ψ - σ))` along a line-search ray. -/
theorem stateDistSq_lineSearch_eq (ρ σ ψ : Matrix m m ℂ) (γ : ℝ) :
    stateDistSq ρ (σ + γ • (ψ - σ)) =
      stateDistSq ρ σ - γ * fwDualGapPair ρ σ ψ + (1 / 2 : ℝ) * ‖ψ - σ‖ ^ 2 * γ ^ 2 := by
  have hpol := re_trace_conjTranspose_sub_mul_sub_eq_stateDistSq ρ σ (σ + γ • (ψ - σ))
  have hsub : σ - (σ + γ • (ψ - σ)) = γ • (σ - ψ) := by
    rw [smul_sub, smul_sub]; abel
  have hlhs : (((σ - ρ)ᴴ * (σ - (σ + γ • (ψ - σ)))).trace).re = γ * fwDualGapPair ρ σ ψ := by
    rw [hsub, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul,
      fwDualGapPair_def]
  have hstep : stateDistSq σ (σ + γ • (ψ - σ)) = (1 / 2 : ℝ) * ‖ψ - σ‖ ^ 2 * γ ^ 2 := by
    rw [stateDistSq_def, hsub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_rev]
    ring
  linarith

/-- Dual gap efficiency ratio `r_t = g_t / f(ρ, σ_t)`. -/
def dualGapEfficiency (ρ σ ψ : Matrix m m ℂ) : ℝ :=
  fwDualGapPair ρ σ ψ / stateDistSq ρ σ

/-- Definitional equation for `dualGapEfficiency`. -/
theorem dualGapEfficiency_def (ρ σ ψ : Matrix m m ℂ) :
    dualGapEfficiency ρ σ ψ = fwDualGapPair ρ σ ψ / stateDistSq ρ σ := by rfl

/-- When `σ ≠ ρ`, `dualGapEfficiency ρ σ ψ < 1` is equivalent to
`fwDualGapPair ρ σ ψ < stateDistSq ρ σ`. -/
theorem dualGapEfficiency_lt_one_iff {ρ σ ψ : Matrix m m ℂ} (hne : σ ≠ ρ) :
    dualGapEfficiency ρ σ ψ < 1 ↔ fwDualGapPair ρ σ ψ < stateDistSq ρ σ := by
  rw [dualGapEfficiency_def, div_lt_one (stateDistSq_pos_iff.mpr hne.symm)]

/-- Closed-form exact line-search step size
`min 1 (max 0 (Re Tr((σ - ρ)ᴴ (σ - ψ)) / ‖ψ - σ‖ ^ 2))` for `stateDistSq ρ`. -/
def vanillaFWStep (ρ σ ψ : Matrix m m ℂ) : ℝ :=
  min 1 (max 0 (fwDualGapPair ρ σ ψ / ‖ψ - σ‖ ^ 2))

/-- Definitional equation for `vanillaFWStep`. -/
theorem vanillaFWStep_def (ρ σ ψ : Matrix m m ℂ) :
    vanillaFWStep ρ σ ψ = min 1 (max 0 (fwDualGapPair ρ σ ψ / ‖ψ - σ‖ ^ 2)) := by rfl

/-- `vanillaFWStep ρ σ σ` vanishes. -/
@[simp] theorem vanillaFWStep_self (ρ σ : Matrix m m ℂ) :
    vanillaFWStep ρ σ σ = 0 := by
  simp [vanillaFWStep_def]

/-- `vanillaFWStep ρ σ ψ` always lies in `Set.Icc 0 1`. -/
theorem vanillaFWStep_mem_Icc (ρ σ ψ : Matrix m m ℂ) :
    vanillaFWStep ρ σ ψ ∈ Set.Icc 0 1 := by
  rw [vanillaFWStep_def]
  exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

/-- When `0 ≤ fwDualGapPair ρ σ ψ`, `vanillaFWStep ρ σ ψ` coincides with
`Optimization.frankWolfeShortStep 1 (σ - ρ) σ ψ`. -/
theorem vanillaFWStep_eq_frankWolfeShortStep {ρ σ ψ : Matrix m m ℂ}
    (hg : 0 ≤ fwDualGapPair ρ σ ψ) :
    vanillaFWStep ρ σ ψ = Optimization.frankWolfeShortStep 1 (σ - ρ) σ ψ := by
  rw [vanillaFWStep_def, Optimization.frankWolfeShortStep_def,
    max_eq_right (div_nonneg hg (sq_nonneg _)), fwDualGapPair_eq_inner, one_mul,
    norm_sub_rev ψ σ]

private lemma sq_sub_clamped_le {q c γ : ℝ} (hc : 0 ≤ c) (hγ : γ ∈ Set.Icc 0 c) :
    (min c (max 0 q) - q) ^ 2 ≤ (γ - q) ^ 2 := by
  rcases hγ with ⟨hγ0, hγc⟩
  by_cases hq0 : q ≤ 0
  · rw [max_eq_left hq0, min_eq_right hc]
    nlinarith
  · push Not at hq0
    rw [max_eq_right hq0.le]
    by_cases hqc : q ≤ c
    · rw [min_eq_right hqc, sub_self, zero_pow two_ne_zero]
      exact sq_nonneg _
    · push Not at hqc
      rw [min_eq_left hqc.le]
      nlinarith

/-- Closed-form exact line search optimality: `vanillaFWStep ρ σ ψ` minimizes
`γ ↦ stateDistSq ρ (σ + γ • (ψ - σ))` over `Set.Icc 0 1`. -/
theorem isMinOn_vanillaFWStep (ρ σ ψ : Matrix m m ℂ) :
    IsMinOn (fun γ : ℝ ↦ stateDistSq ρ (σ + γ • (ψ - σ))) (Set.Icc 0 1)
      (vanillaFWStep ρ σ ψ) := by
  intro γ hγ
  simp only [Set.mem_ofPred_eq]
  by_cases hψσ : ψ = σ
  · subst hψσ; simp
  · set d : ℝ := ‖ψ - σ‖ ^ 2
    have hd_pos : 0 < d := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hψσ))
    set g : ℝ := fwDualGapPair ρ σ ψ
    set γStar : ℝ := vanillaFWStep ρ σ ψ
    rw [stateDistSq_lineSearch_eq ρ σ ψ γStar, stateDistSq_lineSearch_eq ρ σ ψ γ]
    have hsq := sq_sub_clamped_le (q := g / d) zero_le_one hγ
    have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (1 / 2 : ℝ) * d by positivity)
    have hid1 : (1 / 2 : ℝ) * d * (γStar - g / d) ^ 2 =
        -γStar * g + (1 / 2 : ℝ) * d * γStar ^ 2 + g ^ 2 / (2 * d) := by
      field_simp [hd_pos.ne']; ring
    have hid2 : (1 / 2 : ℝ) * d * (γ - g / d) ^ 2 =
        -γ * g + (1 / 2 : ℝ) * d * γ ^ 2 + g ^ 2 / (2 * d) := by
      field_simp [hd_pos.ne']; ring
    have hγStar_eq : min 1 (max 0 (g / d)) = γStar := rfl
    rw [hγStar_eq, hid1, hid2] at hmul
    linarith

end GeneralMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Linear minimization oracle (LMO) predicate on `kSeparableStates α k`: `ψ ∈ 𝒮_k` minimizes the
directional derivative `τ ↦ Re Tr((σ - ρ)ᴴ τ)` over all `τ ∈ 𝒮_k`. -/
def IsSeparableLMO (α : ι → Type*) [∀ i, Fintype (α i)] (k : ℕ)
    (ρ σ ψ : Matrix (∀ i, α i) (∀ i, α i) ℂ) : Prop :=
  ψ ∈ kSeparableStates α k ∧
    ∀ τ ∈ kSeparableStates α k,
      (((σ - ρ)ᴴ * ψ).trace).re ≤ (((σ - ρ)ᴴ * τ).trace).re

/-- Definitional equation for `IsSeparableLMO`. -/
theorem isSeparableLMO_def (α : ι → Type*) [∀ i, Fintype (α i)] (k : ℕ)
    (ρ σ ψ : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    IsSeparableLMO α k ρ σ ψ =
      (ψ ∈ kSeparableStates α k ∧
        ∀ τ ∈ kSeparableStates α k,
          (((σ - ρ)ᴴ * ψ).trace).re ≤ (((σ - ρ)ᴴ * τ).trace).re) := by rfl

/-- Characterization of `IsSeparableLMO`. -/
@[simp] theorem isSeparableLMO_iff {α : ι → Type*} [∀ i, Fintype (α i)] {k : ℕ}
    {ρ σ ψ : Matrix (∀ i, α i) (∀ i, α i) ℂ} :
    IsSeparableLMO α k ρ σ ψ ↔
      ψ ∈ kSeparableStates α k ∧
        ∀ τ ∈ kSeparableStates α k,
          (((σ - ρ)ᴴ * ψ).trace).re ≤ (((σ - ρ)ᴴ * τ).trace).re := by rfl

/-- Feasibility `ψ ∈ kSeparableStates α k` of an LMO output. -/
theorem IsSeparableLMO.mem {α : ι → Type*} [∀ i, Fintype (α i)] {k : ℕ}
    {ρ σ ψ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (h : IsSeparableLMO α k ρ σ ψ) :
    ψ ∈ kSeparableStates α k := h.1

/-- Linear optimality of an LMO output against any `τ ∈ kSeparableStates α k`. -/
theorem IsSeparableLMO.le {α : ι → Type*} [∀ i, Fintype (α i)] {k : ℕ}
    {ρ σ ψ τ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (h : IsSeparableLMO α k ρ σ ψ)
    (hτ : τ ∈ kSeparableStates α k) :
    (((σ - ρ)ᴴ * ψ).trace).re ≤ (((σ - ρ)ᴴ * τ).trace).re :=
  h.2 τ hτ

/-- Equivalence between `IsSeparableLMO` and the upstream canonical `Optimization.IsLinearMinOracle`
with respect to the real Frobenius inner product. -/
theorem isSeparableLMO_iff_isLinearMinOracle {α : ι → Type*} [∀ i, Fintype (α i)] {k : ℕ}
    {ρ σ ψ : Matrix (∀ i, α i) (∀ i, α i) ℂ} :
    IsSeparableLMO α k ρ σ ψ ↔
      Optimization.IsLinearMinOracle (kSeparableStates α k) (σ - ρ) ψ := by
  simp only [isSeparableLMO_iff, Optimization.isLinearMinOracle_iff,
    frobenius_real_inner_eq_re_trace_conjTranspose_mul]

/-- For Hermitian `ρ` and `σ`, `IsSeparableLMO` minimizes `τ ↦ Re Tr((σ - ρ) τ)` over `𝒮_k`. -/
theorem isSeparableLMO_iff_of_isHermitian {α : ι → Type*} [∀ i, Fintype (α i)] {k : ℕ}
    {ρ σ ψ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    IsSeparableLMO α k ρ σ ψ ↔
      ψ ∈ kSeparableStates α k ∧
        ∀ τ ∈ kSeparableStates α k,
          (((σ - ρ) * ψ).trace).re ≤ (((σ - ρ) * τ).trace).re := by
  simp only [isSeparableLMO_iff, (hσ.sub hρ).eq]

/-- Dual-gap dominance: if `IsSeparableLMO α k ρ σ ψ`, then
`fwDualGapPair ρ σ τ ≤ fwDualGapPair ρ σ ψ` for every `τ ∈ kSeparableStates α k`. -/
theorem IsSeparableLMO.fwDualGapPair_le {α : ι → Type*} [∀ i, Fintype (α i)] {k : ℕ}
    {ρ σ ψ τ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (h : IsSeparableLMO α k ρ σ ψ)
    (hτ : τ ∈ kSeparableStates α k) :
    fwDualGapPair ρ σ τ ≤ fwDualGapPair ρ σ ψ := by
  have hle := h.le hτ
  simp only [fwDualGapPair_def, mul_sub, Matrix.trace_sub, Complex.sub_re]
  linarith

/-- Nonnegativity of `fwDualGapPair ρ σ ψ` when `σ ∈ 𝒮_k` and `IsSeparableLMO α k ρ σ ψ`. -/
theorem IsSeparableLMO.fwDualGapPair_nonneg {α : ι → Type*} [∀ i, Fintype (α i)] {k : ℕ}
    {ρ σ ψ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hσ : σ ∈ kSeparableStates α k)
    (h : IsSeparableLMO α k ρ σ ψ) :
    0 ≤ fwDualGapPair ρ σ ψ := by
  have hle := h.fwDualGapPair_le hσ
  rwa [fwDualGapPair_self_right] at hle

/-- Pure-state reduction of the LMO: a state `ψ ∈ 𝒮_k` minimizes `τ ↦ Re Tr((σ - ρ)ᴴ τ)` over all
mixed `k`-separable states if and only if it minimizes it over all pure `k`-separable states. -/
theorem isSeparableLMO_iff_forall_pure {α : ι → Type*} [∀ i, Fintype (α i)] {k : ℕ}
    {ρ σ ψ : Matrix (∀ i, α i) (∀ i, α i) ℂ} :
    IsSeparableLMO α k ρ σ ψ ↔
      ψ ∈ kSeparableStates α k ∧
        ∀ φ ∈ kSeparablePureStates α k,
          (((σ - ρ)ᴴ * ψ).trace).re ≤ (((σ - ρ)ᴴ * φ).trace).re := by
  rw [isSeparableLMO_iff]
  refine ⟨fun ⟨hψ, hmin⟩ ↦ ⟨hψ, fun φ hφ ↦
    hmin φ (kSeparablePureStates_subset_kSeparableStates α k hφ)⟩,
    fun ⟨hψ, hpure⟩ ↦ ⟨hψ, ?_⟩⟩
  have hconv : Convex ℝ {τ : Matrix (∀ i, α i) (∀ i, α i) ℂ |
      (((σ - ρ)ᴴ * ψ).trace).re ≤ (((σ - ρ)ᴴ * τ).trace).re} := by
    intro u hu v hv a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hu hv ⊢
    rw [mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, Complex.add_re, Complex.real_smul, Complex.real_smul,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    calc
      (((σ - ρ)ᴴ * ψ).trace).re = (a + b) * (((σ - ρ)ᴴ * ψ).trace).re := by rw [hab, one_mul]
      _ = a * (((σ - ρ)ᴴ * ψ).trace).re + b * (((σ - ρ)ᴴ * ψ).trace).re := add_mul a b _
      _ ≤ a * (((σ - ρ)ᴴ * u).trace).re + b * (((σ - ρ)ᴴ * v).trace).re := by gcongr
  intro τ hτ
  exact convexHull_min (fun φ hφ ↦ hpure φ hφ) hconv (mem_kSeparableStates_iff.mp hτ)

/-- Existence of a pure `k`-separable state achieving the LMO on `kSeparableStates α k`. -/
theorem exists_pure_isSeparableLMO (α : ι → Type*) [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    {k : ℕ} (hk : k ≤ Fintype.card ι) (ρ σ : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    ∃ ψ ∈ kSeparablePureStates α k, IsSeparableLMO α k ρ σ ψ := by
  have hcont : ContinuousOn (fun φ : Matrix (∀ i, α i) (∀ i, α i) ℂ ↦
      (((σ - ρ)ᴴ * φ).trace).re) (kSeparablePureStates α k) :=
    (by fun_prop : Continuous fun φ : Matrix (∀ i, α i) (∀ i, α i) ℂ ↦
      (((σ - ρ)ᴴ * φ).trace).re).continuousOn
  obtain ⟨ψ, hψ_pure, hψ_min⟩ :=
    (isCompact_kSeparablePureStates α k).exists_isMinOn (nonempty_kSeparablePureStates α hk) hcont
  refine ⟨ψ, hψ_pure, isSeparableLMO_iff_forall_pure.mpr
    ⟨kSeparablePureStates_subset_kSeparableStates α k hψ_pure, fun φ hφ ↦ hψ_min hφ⟩⟩

/-- Equality of mixed-state and pure-state LMO optimal values: the infimum of
`τ ↦ Re Tr((σ - ρ)ᴴ τ)` over `kSeparableStates α k` equals its infimum over
`kSeparablePureStates α k`. -/
theorem sInf_re_trace_kSeparableStates_eq_pure (α : ι → Type*) [∀ i, Fintype (α i)]
    [∀ i, Nonempty (α i)] {k : ℕ} (hk : k ≤ Fintype.card ι)
    (ρ σ : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    sInf ((fun τ ↦ (((σ - ρ)ᴴ * τ).trace).re) '' kSeparableStates α k) =
      sInf ((fun τ ↦ (((σ - ρ)ᴴ * τ).trace).re) '' kSeparablePureStates α k) := by
  obtain ⟨ψ, hψ_pure, hLMO⟩ := exists_pure_isSeparableLMO α hk ρ σ
  set ℓ : Matrix (∀ i, α i) (∀ i, α i) ℂ → ℝ := fun τ ↦ (((σ - ρ)ᴴ * τ).trace).re
  have hmin_mixed : sInf (ℓ '' kSeparableStates α k) = ℓ ψ := by
    refine le_antisymm
      (csInf_le ⟨ℓ ψ, fun _ ⟨τ, hτ, h⟩ ↦ h ▸ hLMO.le hτ⟩ ⟨ψ, hLMO.mem, rfl⟩)
      (le_csInf ⟨ℓ ψ, ψ, hLMO.mem, rfl⟩ fun _ ⟨τ, hτ, h⟩ ↦ h ▸ hLMO.le hτ)
  have hmin_pure : sInf (ℓ '' kSeparablePureStates α k) = ℓ ψ := by
    refine le_antisymm
      (csInf_le ⟨ℓ ψ, fun _ ⟨τ, hτ, h⟩ ↦
          h ▸ hLMO.le (kSeparablePureStates_subset_kSeparableStates α k hτ)⟩
        ⟨ψ, hψ_pure, rfl⟩)
      (le_csInf ⟨ℓ ψ, ψ, hψ_pure, rfl⟩ fun _ ⟨τ, hτ, h⟩ ↦
        h ▸ hLMO.le (kSeparablePureStates_subset_kSeparableStates α k hτ))
  rw [hmin_mixed, hmin_pure]

/-- Full-separability product-ket LMO attainment: for `k = Fintype.card ι`, there exist normalized
local state vectors `φ i` whose tensor-product projector
`Matrix.piKronecker (fun i ↦ pureProjector (φ i))` solves `IsSeparableLMO α (Fintype.card ι) ρ σ`.
-/
theorem exists_piKronecker_isSeparableLMO (α : ι → Type*) [∀ i, Fintype (α i)]
    [∀ i, Nonempty (α i)] (ρ σ : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    ∃ φ : ∀ i, α i → ℂ,
      (∀ i, ∑ a, ‖φ i a‖ ^ 2 = 1) ∧
        IsSeparableLMO α (Fintype.card ι) ρ σ
          (Matrix.piKronecker (fun i ↦ pureProjector (φ i))) := by
  obtain ⟨ψ, hψ_pure, hLMO⟩ := exists_pure_isSeparableLMO α le_rfl ρ σ
  rw [mem_kSeparablePureStates_iff, isKSeparablePure_card_iff] at hψ_pure
  obtain ⟨φ, hφ_norm, rfl⟩ := hψ_pure
  exact ⟨φ, hφ_norm, hLMO⟩

/-- Optimal Frank-Wolfe dual gap `g(σ) = sup_{τ ∈ 𝒮_k} Re Tr((σ - ρ)ᴴ (σ - τ))` on `𝒮_k`. -/
def fwDualGap (α : ι → Type*) [∀ i, Fintype (α i)] (k : ℕ)
    (ρ σ : Matrix (∀ i, α i) (∀ i, α i) ℂ) : ℝ :=
  sSup (fwDualGapPair ρ σ '' kSeparableStates α k)

/-- Definitional equation for `fwDualGap`. -/
theorem fwDualGap_def (α : ι → Type*) [∀ i, Fintype (α i)] (k : ℕ)
    (ρ σ : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    fwDualGap α k ρ σ = sSup (fwDualGapPair ρ σ '' kSeparableStates α k) := by rfl

/-- Bridge from `fwDualGap` to `TauCeti.frankWolfeGap` on `kSeparableStates α k`. -/
theorem fwDualGap_eq_frankWolfeGap (α : ι → Type*) [∀ i, Fintype (α i)] (k : ℕ)
    (ρ σ : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    fwDualGap α k ρ σ =
      TauCeti.frankWolfeGap (kSeparableStates α k)
        (fun x ↦
          { toFun := fun y ↦ ⟪x - ρ, y⟫_ℝ
            map_add' := fun y z ↦ inner_add_right _ _ _
            map_smul' := fun r y ↦ by
              change ⟪x - ρ, r • y⟫_ℝ = r * ⟪x - ρ, y⟫_ℝ
              rw [frobenius_real_inner_eq_re_trace_conjTranspose_mul,
                frobenius_real_inner_eq_re_trace_conjTranspose_mul, Matrix.mul_smul,
                Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul] })
        σ := by
  rw [fwDualGap_def, TauCeti.frankWolfeGap_def]
  congr 1; ext r; simp only [Set.mem_image, LinearMap.coe_mk, AddHom.coe_mk,
    fwDualGapPair_eq_inner]

/-- Whenever `IsSeparableLMO α k ρ σ ψ`, the supremum `fwDualGap α k ρ σ` equals
`fwDualGapPair ρ σ ψ`. -/
theorem IsSeparableLMO.fwDualGap_eq {α : ι → Type*} [∀ i, Fintype (α i)] {k : ℕ}
    {ρ σ ψ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (h : IsSeparableLMO α k ρ σ ψ) :
    fwDualGap α k ρ σ = fwDualGapPair ρ σ ψ := by
  rw [fwDualGap_def]
  refine le_antisymm
    (csSup_le ⟨fwDualGapPair ρ σ ψ, ψ, h.mem, rfl⟩ fun _ ⟨τ, hτ, hEq⟩ ↦
      hEq ▸ h.fwDualGapPair_le hτ)
    (le_csSup ⟨fwDualGapPair ρ σ ψ, fun _ ⟨τ, hτ, hEq⟩ ↦ hEq ▸ h.fwDualGapPair_le hτ⟩
      ⟨ψ, h.mem, rfl⟩)

/-- Nonnegativity of `fwDualGap α k ρ σ` for any `σ ∈ kSeparableStates α k`
(`k ≤ Fintype.card ι`). -/
theorem fwDualGap_nonneg_of_mem {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    {k : ℕ} (hk : k ≤ Fintype.card ι) (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ)
    {σ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hσ : σ ∈ kSeparableStates α k) :
    0 ≤ fwDualGap α k ρ σ := by
  obtain ⟨ψ, -, hLMO⟩ := exists_pure_isSeparableLMO α hk ρ σ
  rw [hLMO.fwDualGap_eq]
  exact hLMO.fwDualGapPair_nonneg hσ

/-- The Frank-Wolfe dual gap vanishes at the closest `k`-separable state `closestSeparableState`. -/
theorem fwDualGap_closestSeparableState_eq_zero (α : ι → Type*) [∀ i, Fintype (α i)]
    [∀ i, Nonempty (α i)] {k : ℕ} (hk : k ≤ Fintype.card ι)
    (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    fwDualGap α k ρ (closestSeparableState α k ρ) = 0 := by
  obtain ⟨ψ, -, hLMO⟩ := exists_pure_isSeparableLMO α hk ρ (closestSeparableState α k ρ)
  rw [hLMO.fwDualGap_eq]
  refine le_antisymm ?_ (hLMO.fwDualGapPair_nonneg (closestSeparableState_mem α hk ρ))
  rw [fwDualGapPair_def]
  exact re_trace_conjTranspose_closestSeparableState_sub_mul_le_zero α hk ρ hLMO.mem

end SeparableLMO

/-! ### 2. Vanilla Frank-Wolfe algorithm with exact line search and `O(1 / (t + 2))` convergence -/

section VanillaFW

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Vanilla Frank-Wolfe sequence on `kSeparableStates α k` with pure-state LMO iterates `ψ t` and
exact line-search step sizes `γ t ∈ [0, 1]`. -/
def IsVanillaFWSeq (α : ι → Type*) [∀ i, Fintype (α i)] (k : ℕ)
    (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ)
    (σ ψ : ℕ → Matrix (∀ i, α i) (∀ i, α i) ℂ) (γ : ℕ → ℝ) : Prop :=
  σ 0 ∈ kSeparableStates α k ∧
    ∀ t : ℕ, ψ t ∈ kSeparablePureStates α k ∧
      IsSeparableLMO α k ρ (σ t) (ψ t) ∧
      γ t ∈ Set.Icc 0 1 ∧
      IsMinOn (fun η : ℝ ↦ stateDistSq ρ (σ t + η • (ψ t - σ t))) (Set.Icc 0 1) (γ t) ∧
      σ (t + 1) = σ t + γ t • (ψ t - σ t)

/-- Definitional equation for `IsVanillaFWSeq`. -/
theorem isVanillaFWSeq_def (α : ι → Type*) [∀ i, Fintype (α i)] (k : ℕ)
    (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ)
    (σ ψ : ℕ → Matrix (∀ i, α i) (∀ i, α i) ℂ) (γ : ℕ → ℝ) :
    IsVanillaFWSeq α k ρ σ ψ γ =
      (σ 0 ∈ kSeparableStates α k ∧
        ∀ t : ℕ, ψ t ∈ kSeparablePureStates α k ∧
          IsSeparableLMO α k ρ (σ t) (ψ t) ∧
          γ t ∈ Set.Icc 0 1 ∧
          IsMinOn (fun η : ℝ ↦ stateDistSq ρ (σ t + η • (ψ t - σ t))) (Set.Icc 0 1) (γ t) ∧
          σ (t + 1) = σ t + γ t • (ψ t - σ t)) := by rfl

/-- Characterization of `IsVanillaFWSeq`. -/
theorem isVanillaFWSeq_iff {α : ι → Type*} [∀ i, Fintype (α i)] {k : ℕ}
    {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ}
    {σ ψ : ℕ → Matrix (∀ i, α i) (∀ i, α i) ℂ} {γ : ℕ → ℝ} :
    IsVanillaFWSeq α k ρ σ ψ γ ↔
      σ 0 ∈ kSeparableStates α k ∧
        ∀ t : ℕ, ψ t ∈ kSeparablePureStates α k ∧
          IsSeparableLMO α k ρ (σ t) (ψ t) ∧
          γ t ∈ Set.Icc 0 1 ∧
          IsMinOn (fun η : ℝ ↦ stateDistSq ρ (σ t + η • (ψ t - σ t))) (Set.Icc 0 1) (γ t) ∧
          σ (t + 1) = σ t + γ t • (ψ t - σ t) := by rfl

private lemma frobenius_smul_eq {m : Type*} [Fintype m] (r : ℝ) (A : Matrix m m ℂ) :
    @HSMul.hSMul ℝ (Matrix m m ℂ) (Matrix m m ℂ)
      (@instHSMul ℝ (Matrix m m ℂ)
        (@SMulZeroClass.toSMul _ _ _ (@DistribSMul.toSMulZeroClass _ _ _
          (@DistribMulAction.toDistribSMul _ _ _ _ (@Module.toDistribMulAction _ _ _ _
            (@NormedSpace.toModule ℝ (Matrix m m ℂ) _ _
              (@InnerProductSpace.toNormedSpace ℝ (Matrix m m ℂ) _ _
                Matrix.frobeniusInnerProductSpace))))))) r A = r • A := by
  set L := @HSMul.hSMul ℝ (Matrix m m ℂ) (Matrix m m ℂ)
    (@instHSMul ℝ (Matrix m m ℂ)
      (@SMulZeroClass.toSMul _ _ _ (@DistribSMul.toSMulZeroClass _ _ _
        (@DistribMulAction.toDistribSMul _ _ _ _ (@Module.toDistribMulAction _ _ _ _
          (@NormedSpace.toModule ℝ (Matrix m m ℂ) _ _
            (@InnerProductSpace.toNormedSpace ℝ (Matrix m m ℂ) _ _
              Matrix.frobeniusInnerProductSpace))))))) r A
  refine sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ?_))
  rw [norm_sq_eq_re_inner (𝕜 := ℝ)]
  have hL : ∀ B, ⟪L, B⟫_ℝ = r * ⟪A, B⟫_ℝ := fun B ↦ real_inner_smul_left A B r
  have hR : ∀ B, ⟪r • A, B⟫_ℝ = r * ⟪A, B⟫_ℝ := fun B ↦ by
    rw [frobenius_real_inner_eq_re_trace_conjTranspose_mul,
      frobenius_real_inner_eq_re_trace_conjTranspose_mul, Matrix.conjTranspose_smul,
      RCLike.star_def, starRingEnd_apply, star_trivial, Matrix.smul_mul, Matrix.trace_smul,
      Complex.real_smul, Complex.re_ofReal_mul]
  rw [RCLike.re_to_real, inner_sub_left, hL, hR, sub_self]

/-- Bridge from `IsVanillaFWSeq` to `Optimization.IsFrankWolfeSeq`. -/
theorem IsVanillaFWSeq.isFrankWolfeSeq {α : ι → Type*} [∀ i, Fintype (α i)] {k : ℕ}
    {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ}
    {σ ψ : ℕ → Matrix (∀ i, α i) (∀ i, α i) ℂ} {γ : ℕ → ℝ}
    (h : IsVanillaFWSeq α k ρ σ ψ γ) :
    Optimization.IsFrankWolfeSeq (kSeparableStates α k) (fun x ↦ x - ρ) σ ψ γ := by
  refine ⟨h.1, fun t ↦ ?_⟩
  obtain ⟨-, hLMO, hγ, -, hstep⟩ := h.2 t
  refine ⟨isSeparableLMO_iff_isLinearMinOracle.mp hLMO, hγ, ?_⟩
  rw [hstep, frobenius_smul_eq, frobenius_smul_eq, sub_smul, one_smul, smul_sub]; abel

/-- Bridge from `IsVanillaFWSeq` to `Optimization.IsExactLineSearchFW`. -/
theorem IsVanillaFWSeq.isExactLineSearchFW {α : ι → Type*} [∀ i, Fintype (α i)] {k : ℕ}
    {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ}
    {σ ψ : ℕ → Matrix (∀ i, α i) (∀ i, α i) ℂ} {γ : ℕ → ℝ}
    (h : IsVanillaFWSeq α k ρ σ ψ γ) :
    Optimization.IsExactLineSearchFW (kSeparableStates α k) (stateDistSq ρ)
      (fun x ↦ x - ρ) σ := by
  refine ⟨ψ, γ, h.isFrankWolfeSeq, fun t ↦ ?_⟩
  simp_rw [frobenius_smul_eq]
  have hconv : (fun η : ℝ ↦ stateDistSq ρ ((1 - η) • σ t + η • ψ t)) =
      (fun η : ℝ ↦ stateDistSq ρ (σ t + η • (ψ t - σ t))) := by
    funext η; congr 1; rw [sub_smul, one_smul, smul_sub]; abel
  rw [hconv]
  exact (h.2 t).2.2.2.1

/-- Feasibility of every vanilla Frank-Wolfe iterate `σ t ∈ kSeparableStates α k`. -/
theorem IsVanillaFWSeq.mem_kSeparableStates {α : ι → Type*} [∀ i, Fintype (α i)] {k : ℕ}
    {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ}
    {σ ψ : ℕ → Matrix (∀ i, α i) (∀ i, α i) ℂ} {γ : ℕ → ℝ}
    (h : IsVanillaFWSeq α k ρ σ ψ γ) (t : ℕ) :
    σ t ∈ kSeparableStates α k := by
  induction t with
  | zero => exact h.1
  | succ t ih =>
    obtain ⟨hψ, -, hγ, -, hstep⟩ := h.2 t
    rw [hstep, show σ t + γ t • (ψ t - σ t) = (1 - γ t) • σ t + γ t • ψ t by
      rw [sub_smul, one_smul, smul_sub]; abel]
    exact convex_kSeparableStates α k ih (kSeparablePureStates_subset_kSeparableStates α k hψ)
      (sub_nonneg.mpr hγ.2) hγ.1 (sub_add_cancel 1 (γ t))

/-- Monotone single-step decrease `f(ρ, σ_{t+1}) ≤ f(ρ, σ_t)` along `IsVanillaFWSeq`. -/
theorem IsVanillaFWSeq.stateDistSq_succ_le {α : ι → Type*} [∀ i, Fintype (α i)] {k : ℕ}
    {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ}
    {σ ψ : ℕ → Matrix (∀ i, α i) (∀ i, α i) ℂ} {γ : ℕ → ℝ}
    (h : IsVanillaFWSeq α k ρ σ ψ γ) (t : ℕ) :
    stateDistSq ρ (σ (t + 1)) ≤ stateDistSq ρ (σ t) :=
  h.isExactLineSearchFW.apply_succ_le t

/-- Antitonicity of `t ↦ stateDistSq ρ (σ t)` along `IsVanillaFWSeq`. -/
theorem IsVanillaFWSeq.antitone_stateDistSq {α : ι → Type*} [∀ i, Fintype (α i)] {k : ℕ}
    {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ}
    {σ ψ : ℕ → Matrix (∀ i, α i) (∀ i, α i) ℂ} {γ : ℕ → ℝ}
    (h : IsVanillaFWSeq α k ρ σ ψ γ) :
    Antitone (fun t ↦ stateDistSq ρ (σ t)) :=
  h.isExactLineSearchFW.antitone

/-- Existence of an infinite vanilla Frank-Wolfe trajectory starting from any feasible
`σ₀ ∈ kSeparableStates α k` (`k ≤ Fintype.card ι`). -/
theorem exists_isVanillaFWSeq (α : ι → Type*) [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    {k : ℕ} (hk : k ≤ Fintype.card ι) (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ)
    {σ₀ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hσ₀ : σ₀ ∈ kSeparableStates α k) :
    ∃ (σ ψ : ℕ → Matrix (∀ i, α i) (∀ i, α i) ℂ) (γ : ℕ → ℝ),
      σ 0 = σ₀ ∧ IsVanillaFWSeq α k ρ σ ψ γ := by
  choose ψFn hψFn_pure hψFn_lmo using fun s ↦ exists_pure_isSeparableLMO α hk ρ s
  let σ : ℕ → Matrix (∀ i, α i) (∀ i, α i) ℂ :=
    Nat.rec σ₀ fun _ st ↦ st + vanillaFWStep ρ st (ψFn st) • (ψFn st - st)
  let ψ : ℕ → Matrix (∀ i, α i) (∀ i, α i) ℂ := fun t ↦ ψFn (σ t)
  let γ : ℕ → ℝ := fun t ↦ vanillaFWStep ρ (σ t) (ψ t)
  refine ⟨σ, ψ, γ, rfl, hσ₀, fun t ↦ ⟨hψFn_pure (σ t), hψFn_lmo (σ t),
    vanillaFWStep_mem_Icc ρ (σ t) (ψ t), isMinOn_vanillaFWStep ρ (σ t) (ψ t), rfl⟩⟩

private lemma norm_sub_le_two_of_isDensityMatrix {m : Type*} [Fintype m]
    {A B : Matrix m m ℂ} (hA : A.IsDensityMatrix) (hB : B.IsDensityMatrix) :
    ‖A - B‖ ≤ 2 := by
  calc
    ‖A - B‖ ≤ ‖A‖ + ‖B‖ := norm_sub_le A B
    _ ≤ 1 + 1 := add_le_add (frobenius_norm_le_one_of_isDensityMatrix hA)
        (frobenius_norm_le_one_of_isDensityMatrix hB)
    _ = 2 := by norm_num

/-- Primal suboptimality bound `f(ρ, σ_t) - f(ρ, τ) ≤ g_t` against any `τ ∈ 𝒮_k`. -/
theorem IsSeparableLMO.stateDistSq_sub_le_fwDualGapPair {α : ι → Type*} [∀ i, Fintype (α i)]
    {k : ℕ} {ρ σ ψ τ : Matrix (∀ i, α i) (∀ i, α i) ℂ}
    (hLMO : IsSeparableLMO α k ρ σ ψ) (hτ : τ ∈ kSeparableStates α k) :
    stateDistSq ρ σ - stateDistSq ρ τ ≤ fwDualGapPair ρ σ ψ := by
  have hpol := fwDualGapPair_eq_stateDistSq ρ σ τ
  have hnn : 0 ≤ stateDistSq σ τ := stateDistSq_nonneg σ τ
  have hle := hLMO.fwDualGapPair_le hτ
  linarith

/-- One-step sufficient decrease of `IsVanillaFWSeq` in terms of
`g_t = fwDualGapPair ρ (σ t) (ψ t)`. -/
theorem IsVanillaFWSeq.sufficient_decrease {α : ι → Type*} [∀ i, Fintype (α i)] {k : ℕ}
    {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ}
    {σ ψ : ℕ → Matrix (∀ i, α i) (∀ i, α i) ℂ} {γ : ℕ → ℝ}
    (h : IsVanillaFWSeq α k ρ σ ψ γ) (t : ℕ) :
    min (fwDualGapPair ρ (σ t) (ψ t) / 2) (fwDualGapPair ρ (σ t) (ψ t) ^ 2 / 8) ≤
      stateDistSq ρ (σ t) - stateDistSq ρ (σ (t + 1)) := by
  obtain ⟨hψ_pure, hLMO, -, hmin, hstep⟩ := h.2 t
  set g : ℝ := fwDualGapPair ρ (σ t) (ψ t)
  have hg_nn : 0 ≤ g := hLMO.fwDualGapPair_nonneg (h.mem_kSeparableStates t)
  set η : ℝ := min 1 (g / 4)
  have hη_mem : η ∈ Set.Icc 0 1 := ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩
  have hle_η : stateDistSq ρ (σ (t + 1)) ≤ stateDistSq ρ (σ t + η • (ψ t - σ t)) := by
    rw [hstep]; exact hmin hη_mem
  have hd_le : ‖ψ t - σ t‖ ^ 2 ≤ 4 := by
    have h2 := norm_sub_le_two_of_isDensityMatrix
      (isDensityMatrix_of_mem_kSeparablePureStates hψ_pure)
      (isDensityMatrix_of_mem_kSeparableStates (h.mem_kSeparableStates t))
    nlinarith [norm_nonneg (ψ t - σ t)]
  have hexp := stateDistSq_lineSearch_eq ρ (σ t) (ψ t) η
  have hquad : η * g - 2 * η ^ 2 ≤ stateDistSq ρ (σ t) - stateDistSq ρ (σ (t + 1)) := by
    have hmul : (1 / 2 : ℝ) * ‖ψ t - σ t‖ ^ 2 * η ^ 2 ≤ 2 * η ^ 2 := by
      nlinarith [sq_nonneg η]
    linarith
  by_cases hg4 : g ≤ 4
  · have hη_eq : η = g / 4 := min_eq_right (by linarith)
    rw [hη_eq] at hquad
    exact (min_le_right _ _).trans (by linarith)
  · push Not at hg4
    have hη_eq : η = 1 := min_eq_left (by linarith)
    rw [hη_eq] at hquad
    exact (min_le_left _ _).trans (by linarith)

/-- Sublinear `O(1 / (t + 2))` primal convergence of `IsVanillaFWSeq` for any target matrix `ρ`
and any iteration `t ≥ 1`. -/
theorem IsVanillaFWSeq.stateDistSq_sub_sepDistSq_le_of_one_le {α : ι → Type*} [∀ i, Fintype (α i)]
    [∀ i, Nonempty (α i)] {k : ℕ} (hk : k ≤ Fintype.card ι)
    {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ}
    {σ ψ : ℕ → Matrix (∀ i, α i) (∀ i, α i) ℂ} {γ : ℕ → ℝ}
    (h : IsVanillaFWSeq α k ρ σ ψ γ) {t : ℕ} (ht : 1 ≤ t) :
    stateDistSq ρ (σ t) - sepDistSq α k ρ ≤ 8 / ((t : ℝ) + 2) := by
  have hrec : ∀ n : ℕ, stateDistSq ρ (σ (n + 1)) - sepDistSq α k ρ ≤
      (1 - TauCeti.frankWolfeStepSize n) * (stateDistSq ρ (σ n) - sepDistSq α k ρ) +
        2 * TauCeti.frankWolfeStepSize n ^ 2 := by
    intro n
    obtain ⟨hψ_pure, hLMO, -, hmin, hstep⟩ := h.2 n
    set η := TauCeti.frankWolfeStepSize n
    have hη_mem := TauCeti.frankWolfeStepSize_mem_Icc n
    have hle_η : stateDistSq ρ (σ (n + 1)) ≤ stateDistSq ρ (σ n + η • (ψ n - σ n)) := by
      rw [hstep]; exact hmin hη_mem
    have hexp := stateDistSq_lineSearch_eq ρ (σ n) (ψ n) η
    have hgap : stateDistSq ρ (σ n) - sepDistSq α k ρ ≤ fwDualGapPair ρ (σ n) (ψ n) := by
      rw [← stateDistSq_closestSeparableState_eq_sepDistSq α hk ρ]
      exact hLMO.stateDistSq_sub_le_fwDualGapPair (closestSeparableState_mem α hk ρ)
    have hd_le : ‖ψ n - σ n‖ ^ 2 ≤ 4 := by
      have h2 := norm_sub_le_two_of_isDensityMatrix
        (isDensityMatrix_of_mem_kSeparablePureStates hψ_pure)
        (isDensityMatrix_of_mem_kSeparableStates (h.mem_kSeparableStates n))
      nlinarith [norm_nonneg (ψ n - σ n)]
    have hmul_gap := mul_le_mul_of_nonneg_left hgap hη_mem.1
    have hmul_d : (1 / 2 : ℝ) * ‖ψ n - σ n‖ ^ 2 * η ^ 2 ≤ 2 * η ^ 2 := by
      nlinarith [sq_nonneg η]
    linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  induction m with
  | zero =>
    have h0 := hrec 0
    rw [TauCeti.frankWolfeStepSize_zero] at h0
    norm_num at h0 ⊢; linarith
  | succ m ihm =>
    have hprev := ihm (Nat.succ_le_succ (Nat.zero_le m))
    have hstep := hrec (m + 1)
    set d : ℝ := (m + 1 : ℕ) + 2
    have hd_pos : 0 < d := by positivity
    have hη_eq : TauCeti.frankWolfeStepSize (m + 1) = 2 / d :=
      TauCeti.frankWolfeStepSize_def (m + 1)
    have h1mη : 0 ≤ 1 - TauCeti.frankWolfeStepSize (m + 1) :=
      sub_nonneg.mpr (TauCeti.frankWolfeStepSize_le_one (m + 1))
    have hm_step := mul_le_mul_of_nonneg_left hprev h1mη
    have halg : (1 - 2 / d) * (8 / d) + 2 * (2 / d) ^ 2 = 8 * (d - 1) / d ^ 2 := by
      field_simp; ring
    have hcomb : stateDistSq ρ (σ (m + 1 + 1)) - sepDistSq α k ρ ≤ 8 * (d - 1) / d ^ 2 := by
      rw [hη_eq] at hstep hm_step; linarith
    refine hcomb.trans ?_
    have hd_next : ((m + 1 + 1 : ℕ) : ℝ) + 2 = d + 1 := by simp only [d]; push_cast; ring
    rw [hd_next, div_le_div_iff₀ (sq_pos_of_pos hd_pos) (by positivity)]
    nlinarith

/-- Sublinear `O(1 / (t + 2))` primal convergence of `IsVanillaFWSeq` for any density matrix `ρ`
across all iterations `t : ℕ`. -/
theorem IsVanillaFWSeq.stateDistSq_sub_sepDistSq_le {α : ι → Type*} [∀ i, Fintype (α i)]
    {k : ℕ} {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hρ : ρ.IsDensityMatrix)
    (hk : k ≤ Fintype.card ι) {σ ψ : ℕ → Matrix (∀ i, α i) (∀ i, α i) ℂ} {γ : ℕ → ℝ}
    (h : IsVanillaFWSeq α k ρ σ ψ γ) (t : ℕ) :
    stateDistSq ρ (σ t) - sepDistSq α k ρ ≤ 8 / ((t : ℝ) + 2) := by
  obtain ⟨x₀⟩ := hρ.nonempty
  have : ∀ i, Nonempty (α i) := fun i ↦ ⟨x₀ i⟩
  rcases t with _ | t
  · have h2 := norm_sub_le_two_of_isDensityMatrix hρ
      (isDensityMatrix_of_mem_kSeparableStates (h.mem_kSeparableStates 0))
    have hf0 : stateDistSq ρ (σ 0) ≤ 2 := by
      rw [stateDistSq_def]; nlinarith [norm_nonneg (ρ - σ 0)]
    have hsep : 0 ≤ sepDistSq α k ρ := sepDistSq_nonneg α k ρ
    norm_num; linarith
  · exact h.stateDistSq_sub_sepDistSq_le_of_one_le hk (Nat.succ_le_succ (Nat.zero_le t))

/-- Vanishing minimum Frank-Wolfe dual gap (`inf_t g_t = 0`): for every `ε > 0`, some iterate `t`
satisfies `fwDualGapPair ρ (σ t) (ψ t) < ε`. -/
theorem IsVanillaFWSeq.exists_fwDualGapPair_lt {α : ι → Type*} [∀ i, Fintype (α i)] {k : ℕ}
    {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ}
    {σ ψ : ℕ → Matrix (∀ i, α i) (∀ i, α i) ℂ} {γ : ℕ → ℝ}
    (h : IsVanillaFWSeq α k ρ σ ψ γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℕ, fwDualGapPair ρ (σ t) (ψ t) < ε := by
  by_contra hall
  push Not at hall
  set δ : ℝ := min (ε / 2) (ε ^ 2 / 8)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hstep_δ : ∀ t : ℕ, δ ≤ stateDistSq ρ (σ t) - stateDistSq ρ (σ (t + 1)) := by
    intro t
    have hgt := hall t
    have h1 : ε / 2 ≤ fwDualGapPair ρ (σ t) (ψ t) / 2 := by linarith
    have h2 : ε ^ 2 / 8 ≤ fwDualGapPair ρ (σ t) (ψ t) ^ 2 / 8 := by nlinarith
    exact (min_le_min h1 h2).trans (h.sufficient_decrease t)
  have htele : ∀ N : ℕ, (N : ℝ) * δ ≤ stateDistSq ρ (σ 0) - stateDistSq ρ (σ N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hN := hstep_δ N
      push_cast; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (stateDistSq ρ (σ 0) / δ)
  have hmul : stateDistSq ρ (σ 0) < (N : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN
  linarith [htele N, stateDistSq_nonneg ρ (σ N)]

end VanillaFW

/-! ### 3. Geometric characterization and dual-gap entanglement criteria -/

section EntanglementCriteria

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Proposition 1: for `k ≤ Fintype.card ι`, a quantum state `ρ` is
`k`-entangled if and only if there exists a `k`-separable state `σ ∈ 𝒮_k` strictly closer to every
`τ ∈ 𝒮_k` in Frobenius norm than `ρ` is. -/
theorem isKEntangled_iff_exists_forall_norm_sub_lt {α : ι → Type*} [∀ i, Fintype (α i)]
    {k : ℕ} {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hρ : ρ.IsDensityMatrix)
    (hk : k ≤ Fintype.card ι) :
    IsKEntangled α k ρ ↔
      ∃ σ ∈ kSeparableStates α k, ∀ τ ∈ kSeparableStates α k, ‖σ - τ‖ < ‖ρ - τ‖ := by
  refine ⟨fun hEnt ↦ ?_, fun ⟨σ, _, hlt⟩ ↦ ?_⟩
  · obtain ⟨x₀⟩ := hρ.nonempty
    have : ∀ i, Nonempty (α i) := fun i ↦ ⟨x₀ i⟩
    set σ := closestSeparableState α k ρ
    refine ⟨σ, closestSeparableState_mem α hk ρ, fun τ hτ ↦ ?_⟩
    have hne : ρ - σ ≠ 0 :=
      sub_ne_zero.mpr fun hEq ↦
        hEnt.not_mem_kSeparableStates (hEq ▸ closestSeparableState_mem α hk ρ)
    have hpos : 0 < ‖ρ - σ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hpyth := norm_sub_closestSeparableState_sq_add_le α hk ρ hτ
    have hsq : ‖σ - τ‖ ^ 2 < ‖ρ - τ‖ ^ 2 := by linarith
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  · rw [isKEntangled_iff]
    refine ⟨hρ, fun hmem ↦ ?_⟩
    have hbad := hlt ρ hmem
    rw [sub_self, norm_zero] at hbad
    exact (norm_nonneg (σ - ρ)).not_gt hbad

/-- Sharp single-iterate LMO entanglement test: if `σ ∈ 𝒮_k`, `IsSeparableLMO α k ρ σ ψ`, and
`fwDualGapPair ρ σ ψ < 2 * stateDistSq ρ σ`, then `ρ` is `k`-entangled. -/
theorem isKEntangled_of_fwDualGapPair_lt_two_mul_stateDistSq {α : ι → Type*} [∀ i, Fintype (α i)]
    {k : ℕ} {ρ σ ψ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hρ : ρ.IsDensityMatrix)
    (hLMO : IsSeparableLMO α k ρ σ ψ)
    (hlt : fwDualGapPair ρ σ ψ < 2 * stateDistSq ρ σ) :
    IsKEntangled α k ρ := by
  rw [isKEntangled_iff]
  refine ⟨hρ, fun hmem ↦ ?_⟩
  have hle := hLMO.fwDualGapPair_le hmem
  rw [fwDualGapPair_eq_stateDistSq, stateDistSq_self, stateDistSq_comm σ ρ] at hle
  linarith

/-- Single-iterate dual-gap entanglement criterion (Corollary 2 sufficiency): if `IsSeparableLMO
α k ρ σ ψ` and `g_t < f(ρ, σ_t)`, then `ρ` is
`k`-entangled. -/
theorem isKEntangled_of_fwDualGapPair_lt_stateDistSq {α : ι → Type*} [∀ i, Fintype (α i)]
    {k : ℕ} {ρ σ ψ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hρ : ρ.IsDensityMatrix)
    (hLMO : IsSeparableLMO α k ρ σ ψ)
    (hlt : fwDualGapPair ρ σ ψ < stateDistSq ρ σ) :
    IsKEntangled α k ρ :=
  isKEntangled_of_fwDualGapPair_lt_two_mul_stateDistSq hρ hLMO
    (by linarith [stateDistSq_nonneg ρ σ])

/-- Dual-gap efficiency criterion (`r_t < 1`): if `σ ≠ ρ`, `IsSeparableLMO α k ρ σ ψ`, and
`dualGapEfficiency ρ σ ψ < 1`, then `ρ` is `k`-entangled. -/
theorem isKEntangled_of_dualGapEfficiency_lt_one {α : ι → Type*} [∀ i, Fintype (α i)]
    {k : ℕ} {ρ σ ψ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hρ : ρ.IsDensityMatrix)
    (hne : σ ≠ ρ) (hLMO : IsSeparableLMO α k ρ σ ψ)
    (hr : dualGapEfficiency ρ σ ψ < 1) :
    IsKEntangled α k ρ :=
  isKEntangled_of_fwDualGapPair_lt_stateDistSq hρ hLMO
    ((dualGapEfficiency_lt_one_iff hne).mp hr)

/-- Existential state characterization of Corollary 2: for
`k ≤ Fintype.card ι`, a quantum state `ρ` is `k`-entangled if and only if there exists `σ ∈ 𝒮_k`
with `fwDualGap α k ρ σ < stateDistSq ρ σ`. -/
theorem isKEntangled_iff_exists_fwDualGap_lt_stateDistSq {α : ι → Type*} [∀ i, Fintype (α i)]
    {k : ℕ} {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hρ : ρ.IsDensityMatrix)
    (hk : k ≤ Fintype.card ι) :
    IsKEntangled α k ρ ↔
      ∃ σ ∈ kSeparableStates α k, fwDualGap α k ρ σ < stateDistSq ρ σ := by
  obtain ⟨x₀⟩ := hρ.nonempty
  have : ∀ i, Nonempty (α i) := fun i ↦ ⟨x₀ i⟩
  refine ⟨fun hEnt ↦ ?_, fun ⟨σ, _, hlt⟩ ↦ ?_⟩
  · refine ⟨closestSeparableState α k ρ, closestSeparableState_mem α hk ρ, ?_⟩
    rw [fwDualGap_closestSeparableState_eq_zero α hk ρ,
      stateDistSq_closestSeparableState_eq_sepDistSq α hk ρ]
    exact (sepDistSq_pos_iff_isKEntangled hk hρ).mpr hEnt
  · obtain ⟨ψ, -, hLMO⟩ := exists_pure_isSeparableLMO α hk ρ σ
    rw [hLMO.fwDualGap_eq] at hlt
    exact isKEntangled_of_fwDualGapPair_lt_stateDistSq hρ hLMO hlt

/-- Trajectory-level characterization of Corollary 2: along any vanilla
Frank-Wolfe trajectory `IsVanillaFWSeq α k ρ σ ψ γ` (`k ≤ Fintype.card ι`), `ρ` is `k`-entangled
if and only if `fwDualGapPair ρ (σ t) (ψ t) < stateDistSq ρ (σ t)` holds at some iteration `t`. -/
theorem isKEntangled_iff_exists_iterate_fwDualGapPair_lt {α : ι → Type*} [∀ i, Fintype (α i)]
    {k : ℕ} {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hρ : ρ.IsDensityMatrix)
    (hk : k ≤ Fintype.card ι) {σ ψ : ℕ → Matrix (∀ i, α i) (∀ i, α i) ℂ} {γ : ℕ → ℝ}
    (hseq : IsVanillaFWSeq α k ρ σ ψ γ) :
    IsKEntangled α k ρ ↔
      ∃ t : ℕ, fwDualGapPair ρ (σ t) (ψ t) < stateDistSq ρ (σ t) := by
  obtain ⟨x₀⟩ := hρ.nonempty
  have : ∀ i, Nonempty (α i) := fun i ↦ ⟨x₀ i⟩
  refine ⟨fun hEnt ↦ ?_, fun ⟨t, hlt⟩ ↦
    isKEntangled_of_fwDualGapPair_lt_stateDistSq hρ (hseq.2 t).2.1 hlt⟩
  have hpos : 0 < sepDistSq α k ρ := (sepDistSq_pos_iff_isKEntangled hk hρ).mpr hEnt
  obtain ⟨t, ht⟩ := hseq.exists_fwDualGapPair_lt hpos
  exact ⟨t, ht.trans_le (sepDistSq_le_of_mem ρ (hseq.mem_kSeparableStates t))⟩

/-- Trajectory-level dual-gap efficiency characterization (`r_t < 1`): along any
`IsVanillaFWSeq α k ρ σ ψ γ` (`k ≤ Fintype.card ι`), `ρ` is `k`-entangled if and only if
`σ t ≠ ρ ∧ dualGapEfficiency ρ (σ t) (ψ t) < 1` holds at some iteration `t`. -/
theorem isKEntangled_iff_exists_iterate_dualGapEfficiency_lt_one {α : ι → Type*}
    [∀ i, Fintype (α i)] {k : ℕ} {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hρ : ρ.IsDensityMatrix)
    (hk : k ≤ Fintype.card ι) {σ ψ : ℕ → Matrix (∀ i, α i) (∀ i, α i) ℂ} {γ : ℕ → ℝ}
    (hseq : IsVanillaFWSeq α k ρ σ ψ γ) :
    IsKEntangled α k ρ ↔
      ∃ t : ℕ, σ t ≠ ρ ∧ dualGapEfficiency ρ (σ t) (ψ t) < 1 := by
  rw [isKEntangled_iff_exists_iterate_fwDualGapPair_lt hρ hk hseq]
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun ⟨t, hne, hr⟩ ↦ ⟨t, (dualGapEfficiency_lt_one_iff hne).mp hr⟩⟩
  have hσ_nn : 0 ≤ fwDualGapPair ρ (σ t) (ψ t) :=
    (hseq.2 t).2.1.fwDualGapPair_nonneg (hseq.mem_kSeparableStates t)
  have hne : σ t ≠ ρ := (stateDistSq_pos_iff.mp (hσ_nn.trans_lt ht)).symm
  exact ⟨t, hne, (dualGapEfficiency_lt_one_iff hne).mpr ht⟩

end EntanglementCriteria

/-! ### 4. Two-qubit counterexample to unquantified single-iterate necessity in Corollary 2 -/

section SingleIterateCounterexample

private abbrev TwoQubitIdx := Fin 2 → Fin 2

private def twoQubitBellVec : TwoQubitIdx → ℂ :=
  fun x ↦ if x 0 = x 1 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0

private lemma sum_norm_sq_twoQubitBellVec :
    ∑ x : TwoQubitIdx, ‖twoQubitBellVec x‖ ^ 2 = 1 := by
  have hsum : (∑ x : TwoQubitIdx, ‖twoQubitBellVec x‖ ^ 2) =
      ∑ a : Fin 2, ∑ b : Fin 2, ‖twoQubitBellVec ![a, b]‖ ^ 2 := by
    refine (Equiv.sum_comp (finTwoArrowEquiv (Fin 2)).symm _).symm.trans ?_
    rw [Fintype.sum_prod_type]; rfl
  rw [hsum, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, twoQubitBellVec, Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_ne_one, one_ne_zero, ↓reduceIte, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.sqrt_pos.mpr zero_lt_two), inv_pow, Real.sq_sqrt zero_le_two, norm_zero]
  norm_num

private lemma re_trace_bellProjector_mul_le_half
    {τ : Matrix TwoQubitIdx TwoQubitIdx ℂ}
    (hτ : τ ∈ kSeparableStates (fun _ : Fin 2 ↦ Fin 2) 2) :
    (((pureProjector twoQubitBellVec) * τ).trace).re ≤ 1 / 2 := by
  have hpure : ∀ ω ∈ kSeparablePureStates (fun _ : Fin 2 ↦ Fin 2) 2,
      (((pureProjector twoQubitBellVec) * ω).trace).re ≤ 1 / 2 := by
    intro ω hω
    have hω' : IsKSeparablePure (fun _ : Fin 2 ↦ Fin 2) (Fintype.card (Fin 2)) ω := by
      simpa only [Fintype.card_fin] using mem_kSeparablePureStates_iff.mp hω
    obtain ⟨φ, hφ, rfl⟩ := (isKSeparablePure_card_iff (fun _ : Fin 2 ↦ Fin 2) ω).mp hω'
    rw [← pureProjector_prod_eq_piKronecker, re_trace_mul_pureProjector]
    set ψ : TwoQubitIdx → ℂ := fun x ↦ ∏ i : Fin 2, φ i (x i)
    have hprod : star ψ ⬝ᵥ (pureProjector twoQubitBellVec).mulVec ψ =
        (star twoQubitBellVec ⬝ᵥ ψ) * star (star twoQubitBellVec ⬝ᵥ ψ) := by
      simp only [dotProduct, Matrix.mulVec, pureProjector_apply, Pi.star_apply, Finset.mul_sum,
        Finset.sum_mul, star_sum, star_mul', star_star]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      ring
    have hre : (star ψ ⬝ᵥ (pureProjector twoQubitBellVec).mulVec ψ).re =
        ‖star twoQubitBellVec ⬝ᵥ ψ‖ ^ 2 := by
      rw [hprod, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hre]
    have hdot_eq : star twoQubitBellVec ⬝ᵥ ψ =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (φ 0 0 * φ 1 0 + φ 0 1 * φ 1 1) := by
      have hsum : star twoQubitBellVec ⬝ᵥ ψ =
          ∑ a : Fin 2, ∑ b : Fin 2, star (twoQubitBellVec ![a, b]) * ψ ![a, b] := by
        simp only [dotProduct, Pi.star_apply]
        refine (Equiv.sum_comp (finTwoArrowEquiv (Fin 2)).symm _).symm.trans ?_
        rw [Fintype.sum_prod_type]; rfl
      rw [hsum, Fin.sum_univ_two]
      simp only [Fin.sum_univ_two, twoQubitBellVec, ψ, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, zero_ne_one, one_ne_zero, ↓reduceIte, RCLike.star_def, map_inv₀,
        Complex.conj_ofReal, map_zero, zero_mul, add_zero, zero_add]
      ring
    have hφ0 := hφ 0; rw [Fin.sum_univ_two] at hφ0
    have hφ1 := hφ 1; rw [Fin.sum_univ_two] at hφ1
    have htri : ‖φ 0 0 * φ 1 0 + φ 0 1 * φ 1 1‖ ≤
        ‖φ 0 0‖ * ‖φ 1 0‖ + ‖φ 0 1‖ * ‖φ 1 1‖ :=
      (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
    have hcs : (‖φ 0 0‖ * ‖φ 1 0‖ + ‖φ 0 1‖ * ‖φ 1 1‖) ^ 2 ≤ 1 := by
      have hdiff : 0 ≤ (‖φ 0 0‖ * ‖φ 1 1‖ - ‖φ 0 1‖ * ‖φ 1 0‖) ^ 2 := sq_nonneg _
      nlinarith [hφ0, hφ1, hdiff]
    have hnorm_le : ‖φ 0 0 * φ 1 0 + φ 0 1 * φ 1 1‖ ^ 2 ≤ 1 := by
      nlinarith [htri, norm_nonneg (φ 0 0 * φ 1 0 + φ 0 1 * φ 1 1)]
    rw [hdot_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.mpr zero_lt_two), mul_pow, inv_pow, Real.sq_sqrt zero_le_two]
    linarith
  have hconv : Convex ℝ {ω : Matrix TwoQubitIdx TwoQubitIdx ℂ |
      (((pureProjector twoQubitBellVec) * ω).trace).re ≤ 1 / 2} := by
    intro u hu v hv a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hu hv ⊢
    rw [mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, Complex.add_re, Complex.real_smul, Complex.real_smul,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    nlinarith
  exact convexHull_min (fun ω hω ↦ hpure ω hω) hconv (mem_kSeparableStates_iff.mp hτ)

/-- Single-iterate necessity counterexample on two qubits: there exist a `2`-entangled Werner
state `ρ`, a feasible state `σ ∈ 𝒮_2`, and a pure LMO output `ψ ∈ kSeparablePureStates α 2`
satisfying `IsSeparableLMO α 2 ρ σ ψ` yet `stateDistSq ρ σ ≤ fwDualGapPair ρ σ ψ`. -/
theorem exists_isKEntangled_stateDistSq_le_fwDualGapPair_fin_two :
    ∃ (ρ σ ψ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ),
      IsKEntangled (fun _ : Fin 2 ↦ Fin 2) 2 ρ ∧
        σ ∈ kSeparableStates (fun _ : Fin 2 ↦ Fin 2) 2 ∧
        ψ ∈ kSeparablePureStates (fun _ : Fin 2 ↦ Fin 2) 2 ∧
        IsSeparableLMO (fun _ : Fin 2 ↦ Fin 2) 2 ρ σ ψ ∧
        stateDistSq ρ σ ≤ fwDualGapPair ρ σ ψ := by
  let α : Fin 2 → Type := fun _ ↦ Fin 2
  set Φ : Matrix TwoQubitIdx TwoQubitIdx ℂ := pureProjector twoQubitBellVec
  set M : Matrix TwoQubitIdx TwoQubitIdx ℂ := maximallyMixedState α
  set ρ : Matrix TwoQubitIdx TwoQubitIdx ℂ := (1 / 2 : ℝ) • Φ + (1 / 2 : ℝ) • M
  set σ : Matrix TwoQubitIdx TwoQubitIdx ℂ := pureProjector (Pi.single ![0, 1] (1 : ℂ))
  set ψ : Matrix TwoQubitIdx TwoQubitIdx ℂ := pureProjector (Pi.single ![0, 0] (1 : ℂ))
  have hΦ_dm : Φ.IsDensityMatrix := isDensityMatrix_pureProjector sum_norm_sq_twoQubitBellVec
  have hM_dm : M.IsDensityMatrix := isDensityMatrix_maximallyMixedState α
  have hρ_dm : ρ.IsDensityMatrix :=
    Matrix.convex_setOf_isDensityMatrix hΦ_dm hM_dm (by norm_num) (by norm_num) (by norm_num)
  have hcard_Q : Fintype.card TwoQubitIdx = 4 := by simp [TwoQubitIdx]
  have hM_eq : M = (1 / 4 : ℝ) • (1 : Matrix TwoQubitIdx TwoQubitIdx ℂ) := by
    rw [show M = maximallyMixedState α from rfl, maximallyMixedState_def, hcard_Q]; norm_num
  have hΦ_sq : ((Φ * Φ).trace).re = 1 := by
    have hnsq := norm_sq_eq_re_inner (𝕜 := ℂ) Φ
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, isHermitian_pureProjector,
      RCLike.re_to_complex, frobenius_norm_sq_pureProjector, sum_norm_sq_twoQubitBellVec,
      one_pow] at hnsq
    exact hnsq.symm
  have hEnt : IsKEntangled α 2 ρ := by
    set W : Matrix TwoQubitIdx TwoQubitIdx ℂ := (1 / 2 : ℝ) • 1 - Φ
    have hW_herm : W.IsHermitian := by
      ext x y
      by_cases hxy : x = y <;> simp [W, Φ, hxy, eq_comm, mul_comm]
    have hcert : CertifiesKEntanglement α 2 W ρ := by
      refine certifiesKEntanglement_iff.mpr ⟨hW_herm, fun τ hτ ↦ ?_, ?_⟩
      · have hτ_tr := (isDensityMatrix_of_mem_kSeparableStates hτ).trace
        have hexp : ((W * τ).trace).re = 1 / 2 - ((Φ * τ).trace).re := by
          simp only [W, sub_mul, smul_mul_assoc, one_mul, Matrix.trace_sub, Matrix.trace_smul,
            hτ_tr, Complex.sub_re, Complex.real_smul, mul_one, Complex.ofReal_re]
        linarith [re_trace_bellProjector_mul_le_half hτ]
      · have hΦM : ((Φ * M).trace).re = 1 / 4 := by
          rw [hM_eq, Matrix.mul_smul, mul_one, Matrix.trace_smul, hΦ_dm.trace,
            Complex.real_smul, mul_one, Complex.ofReal_re]
        have hWρ : ((W * ρ).trace).re = -1 / 8 := by
          have h1 : ((W * ρ).trace).re =
              1 / 2 - (1 / 2 : ℝ) * ((Φ * Φ).trace).re - (1 / 2 : ℝ) * ((Φ * M).trace).re := by
            simp only [W, sub_mul, smul_mul_assoc, one_mul, Matrix.trace_sub, Matrix.trace_smul,
              hρ_dm.trace, Complex.sub_re, Complex.real_smul, mul_one, Complex.ofReal_re]
            simp only [ρ, mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
              Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
            ring
          rw [h1, hΦ_sq, hΦM]; norm_num
        linarith
    exact hcert.isKEntangled hρ_dm
  have hk2 : 2 ≤ Fintype.card (Fin 2) := by simp
  have hσ_mem : σ ∈ kSeparableStates α 2 :=
    pureProjector_piSingle_mem_kSeparableStates α hk2 ![0, 1]
  have hψ_pure : ψ ∈ kSeparablePureStates α 2 :=
    pureProjector_piSingle_mem_kSeparablePureStates α hk2 ![0, 0]
  have hΦψ : ((Φ * ψ).trace).re = 1 / 2 := by
    rw [show ψ = pureProjector (Pi.single ![(0 : Fin 2), (0 : Fin 2)] (1 : ℂ)) from rfl,
      re_trace_mul_pureProjector]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    rw [Fintype.sum_eq_single ![(0 : Fin 2), (0 : Fin 2)]]
    · simp only [Pi.single_eq_same, star_one, one_mul]
      rw [Fintype.sum_eq_single ![(0 : Fin 2), (0 : Fin 2)]]
      · simp [Φ, twoQubitBellVec, ← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]
        norm_num
      · intro y hy; simp [Pi.single_eq_of_ne hy]
    · intro x hx; simp [Pi.single_eq_of_ne hx]
  have hσψ : ((σ * ψ).trace).re = 0 := by
    rw [show ψ = pureProjector (Pi.single ![(0 : Fin 2), (0 : Fin 2)] (1 : ℂ)) from rfl,
      re_trace_mul_pureProjector]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    rw [Fintype.sum_eq_single ![(0 : Fin 2), (0 : Fin 2)]]
    · simp only [Pi.single_eq_same, star_one, one_mul]
      rw [Fintype.sum_eq_single ![(0 : Fin 2), (0 : Fin 2)]]
      · simp [σ, pureProjector_apply]
      · intro y hy; simp [Pi.single_eq_of_ne hy]
    · intro x hx; simp [Pi.single_eq_of_ne hx]
  have hLMO : IsSeparableLMO α 2 ρ σ ψ := by
    rw [isSeparableLMO_iff_forall_pure]
    refine ⟨kSeparablePureStates_subset_kSeparableStates α 2 hψ_pure, fun ω hω ↦ ?_⟩
    have hσ_dm := isDensityMatrix_of_mem_kSeparableStates hσ_mem
    have hherm : (σ - ρ).IsHermitian := hσ_dm.isHermitian.sub hρ_dm.isHermitian
    rw [hherm.eq]
    have hω_dm := isDensityMatrix_of_mem_kSeparablePureStates hω
    have hψ_dm := isDensityMatrix_of_mem_kSeparablePureStates hψ_pure
    have hexp_τ : ∀ τ : Matrix TwoQubitIdx TwoQubitIdx ℂ, τ.IsDensityMatrix →
        (((σ - ρ) * τ).trace).re =
          ((σ * τ).trace).re - (1 / 2 : ℝ) * ((Φ * τ).trace).re - 1 / 8 := by
      intro τ hτ_dm
      simp only [ρ, hM_eq, sub_mul, add_mul, smul_mul_assoc, one_mul, Matrix.trace_sub,
        Matrix.trace_add, Matrix.trace_smul, hτ_dm.trace, Complex.sub_re, Complex.add_re,
        Complex.real_smul, Complex.re_ofReal_mul, mul_one, Complex.ofReal_re]
      ring
    rw [hexp_τ ψ hψ_dm, hexp_τ ω hω_dm, hσψ, hΦψ]
    have hσω_nn : 0 ≤ ((σ * ω).trace).re := by
      rw [mem_kSeparablePureStates_iff, isKSeparablePure_iff] at hω
      obtain ⟨_, v, -, -, rfl⟩ := hω
      rw [re_trace_mul_pureProjector]
      have hsq_v : (star v ⬝ᵥ σ.mulVec v).re = ‖v ![0, 1]‖ ^ 2 := by
        let e01 : TwoQubitIdx → ℂ := Pi.single ![(0 : Fin 2), (1 : Fin 2)] (1 : ℂ)
        change (star v ⬝ᵥ (pureProjector e01).mulVec v).re = ‖v ![0, 1]‖ ^ 2
        simp only [Matrix.mulVec, dotProduct, pureProjector_apply, Pi.star_apply]
        have hv1 : ∀ x : TwoQubitIdx,
            (∑ y : TwoQubitIdx, e01 x * star (e01 y) * v y) =
              e01 x * v ![(0 : Fin 2), (1 : Fin 2)] := by
          intro x; rw [Fintype.sum_eq_single ![(0 : Fin 2), (1 : Fin 2)]]
          · simp [e01]
          · intro y hy; simp [e01, Pi.single_eq_of_ne hy]
        simp_rw [hv1]
        rw [Fintype.sum_eq_single ![(0 : Fin 2), (1 : Fin 2)]]
        · simp only [e01, Pi.single_eq_same, one_mul, RCLike.star_def, Complex.mul_re,
            Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        · intro x hx; simp [e01, Pi.single_eq_of_ne hx]
      rw [hsq_v]; positivity
    have hΦω_le := re_trace_bellProjector_mul_le_half
      (kSeparablePureStates_subset_kSeparableStates α 2 hω)
    linarith
  have hgap_ge : stateDistSq ρ σ ≤ fwDualGapPair ρ σ ψ := by
    rw [fwDualGapPair_eq_stateDistSq]
    have hσ_dm := isDensityMatrix_of_mem_kSeparableStates hσ_mem
    have hψ_dm := isDensityMatrix_of_mem_kSeparablePureStates hψ_pure
    have hσψ_dist : stateDistSq σ ψ = 1 := by
      have hpol := re_trace_sub_mul_sub_eq_stateDistSq hσ_dm.isHermitian hσ_dm.isHermitian ψ
      simp only [sub_self, zero_mul, Matrix.trace_zero, Complex.zero_re, stateDistSq_self] at hpol
      have hnsq : stateDistSq ψ ψ = 0 := stateDistSq_self ψ
      have hpol2 := re_trace_sub_mul_sub_eq_stateDistSq hψ_dm.isHermitian hσ_dm.isHermitian σ
      rw [sub_self, mul_zero, Matrix.trace_zero, Complex.zero_re, stateDistSq_self,
        stateDistSq_comm ψ σ] at hpol2
      have hnorm_σ : ‖σ‖ ^ 2 = 1 := by
        have hle := frobenius_norm_le_one_of_isDensityMatrix hσ_dm
        rw [frobenius_norm_sq_pureProjector]
        rw [Fintype.sum_eq_single ![(0 : Fin 2), (1 : Fin 2)]]
        · simp
        · intro x hx; simp [Pi.single_eq_of_ne hx]
      have hnorm_ψ : ‖ψ‖ ^ 2 = 1 := by
        rw [frobenius_norm_sq_pureProjector, Fintype.sum_eq_single ![(0 : Fin 2), (0 : Fin 2)]]
        · simp
        · intro x hx; simp [Pi.single_eq_of_ne hx]
      have hdiff := norm_sub_sq (𝕜 := ℂ) σ ψ
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hσ_dm.isHermitian.eq,
        RCLike.re_to_complex, hσψ, hnorm_σ, hnorm_ψ] at hdiff
      rw [stateDistSq_def]; linarith
    have hρψ_dist : stateDistSq ρ ψ ≤ 1 := by
      have hnorm_ρ : ‖ρ‖ ^ 2 ≤ 1 := by
        have hle := frobenius_norm_le_one_of_isDensityMatrix hρ_dm
        nlinarith [norm_nonneg ρ]
      have hnorm_ψ : ‖ψ‖ ^ 2 = 1 := by
        rw [frobenius_norm_sq_pureProjector, Fintype.sum_eq_single ![(0 : Fin 2), (0 : Fin 2)]]
        · simp
        · intro x hx; simp [Pi.single_eq_of_ne hx]
      have hρψ_pos : 0 ≤ ((ρ * ψ).trace).re := by
        simp only [ρ, hM_eq, add_mul, smul_mul_assoc, one_mul, Matrix.trace_add, Matrix.trace_smul,
          hψ_dm.trace, hΦψ, Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul, mul_one,
          Complex.ofReal_re]
        norm_num
      have hdiff := norm_sub_sq (𝕜 := ℂ) ρ ψ
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hρ_dm.isHermitian.eq,
        RCLike.re_to_complex, hnorm_ψ] at hdiff
      rw [stateDistSq_def]; linarith
    linarith
  exact ⟨ρ, σ, ψ, hEnt, hσ_mem, hψ_pure, hLMO, hgap_ge⟩

end SingleIterateCounterexample

end Papers.arxiv_2507_17435
