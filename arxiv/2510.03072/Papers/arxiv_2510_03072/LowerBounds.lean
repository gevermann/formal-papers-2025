module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martijn Gösgens, Bart P. G. Van Parys,
   "Subgradient Methods for Nonsmooth Convex Functions with Adversarial Errors",
   arXiv:2510.03072, https://arxiv.org/abs/2510.03072v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Martijn Gösgens and Bart P. G. Van Parys,
"Subgradient Methods for Nonsmooth Convex Functions with Adversarial Errors",
arXiv:2510.03072 (v1), https://arxiv.org/abs/2510.03072v1.
Original paper copyright (c) 2025 Martijn Gösgens, Bart P. G. Van Parys, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2510_03072/README.md for full attribution details.
-/
public import Papers.arxiv_2510_03072.LowerGram
import Mathlib.Analysis.Matrix.PosDef

/-!
# Explicit Adversarial Lower Bound `ℓ_N(σ)` and Dimension Counterexample

Closed-form lower-bound factor `ellBound N σ = √(1 + N ν)` via the block-Gram Schur complement
construction, appendix matrix identities, and a one-dimensional counterexample establishing the
necessity of an ambient dimension lower bound.

## Main declarations

- `Papers.arxiv_2510_03072.posDef_max_sq_matrix`,
  `Papers.arxiv_2510_03072.existsUnique_nuParam`,
  `Papers.arxiv_2510_03072.nuParam`,
  `Papers.arxiv_2510_03072.gammaSqSeq`,
  `Papers.arxiv_2510_03072.ellBound`,
  `Papers.arxiv_2510_03072.gammaSqSeq_step_identity`,
  `Papers.arxiv_2510_03072.gammaSqSeq_diag_identity`,
  `Papers.arxiv_2510_03072.candidateBlockC`,
  `Papers.arxiv_2510_03072.candidateBlockB`,
  `Papers.arxiv_2510_03072.candidateBtInvBC`,
  `Papers.arxiv_2510_03072.candidateBlockB_transpose_mul_inv_mul_eq`,
  `Papers.arxiv_2510_03072.ellBound_le_lowerMatrixBound`,
  `Papers.arxiv_2510_03072.exists_instance_ge_ellBound`,
  `Papers.arxiv_2510_03072.exists_coneConditionAlg_real_lt_ellBound`.

## Source correspondence

Read against `nonsmooth.tex` (`arXiv:2510.03072v1`):
- Section 2.2;
- Appendix proofs.

## Formalization Notes

In Section 2.2 (`\label{thm:lower-matrix}` and `\label{cor:lower}`, `arXiv:2510.03072v1`), the
compiled theorem statements omit an ambient dimension lower bound on `X` (`N + 1 ≤ Module.rank ℝ X`
for the explicit block construction). On `X = ℝ` with `N = 1`, `R = L = 1`, and `γ = 1 / 2`, a
deterministic normalized-step algorithm satisfying `\label{eq:cone_condition}` guarantees
`f(x_2) - f_⋆ ≤ 5 / 6 < √3 / 2`, as witnessed by `exists_coneConditionAlg_real_lt_ellBound`.
-/

@[expose] public section

open Set BigOperators Matrix Cardinal
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2510_03072

/-! ### 3. Explicit block-Gram lower bound `ellBound` and appendix matrix lemmas -/

section ExplicitLowerBound

private noncomputable def maxSqStep {N : ℕ} (c : Fin N → ℝ) (m : Fin N) : ℝ :=
  if h : m.val + 1 < N then c m ^ 2 - c ⟨m.val + 1, h⟩ ^ 2 else c m ^ 2

private lemma maxSqStep_pos {N : ℕ} {c : Fin N → ℝ} (hc_pos : ∀ i : Fin N, 0 < c i)
    (hc_anti : StrictAnti c) (m : Fin N) : 0 < maxSqStep c m := by
  dsimp [maxSqStep]; split_ifs with h
  · have hlt := hc_anti (show m < ⟨m.val + 1, h⟩ from Nat.lt_succ_self _)
    nlinarith [hc_pos ⟨m.val + 1, h⟩]
  · exact sq_pos_of_pos (hc_pos m)

private noncomputable def maxSqCholesky {N : ℕ} (c : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun m i ↦ if i ≤ m then Real.sqrt (maxSqStep c m) else 0

private lemma maxSqCholesky_transpose_mul_self {N : ℕ} {c : Fin N → ℝ}
    (hc_pos : ∀ i : Fin N, 0 < c i) (hc_anti : StrictAnti c) :
    (maxSqCholesky c)ᵀ * maxSqCholesky c = Matrix.of fun i j : Fin N ↦ c (max i j) ^ 2 := by
  have htel : ∀ r : ℕ, ∀ k : Fin N, N - 1 - k.val = r →
      (∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ k ≤ m), maxSqStep c m) = c k ^ 2 := by
    intro r; induction r with
    | zero =>
      intro k hk
      have hfilt : Finset.univ.filter (fun m : Fin N ↦ k ≤ m) = {k} := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.le_def, Fin.ext_iff]; omega
      rw [hfilt, Finset.sum_singleton]; dsimp [maxSqStep]; split_ifs <;> [omega; rfl]
    | succ q ih =>
      intro k hk; have hlt : k.val + 1 < N := by omega
      let k' : Fin N := ⟨k.val + 1, hlt⟩
      have hsplit : Finset.univ.filter (fun m : Fin N ↦ k ≤ m) =
          insert k (Finset.univ.filter (fun m : Fin N ↦ k' ≤ m)) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.le_def, Fin.ext_iff, k']; omega
      rw [hsplit, Finset.sum_insert (by simp [Fin.le_def, k']), ih k' (by dsimp [k']; omega)]
      dsimp [maxSqStep]; split_ifs; ring
  ext i j; rw [Matrix.mul_apply, Matrix.of_apply]
  have hterm : ∀ m : Fin N, (maxSqCholesky c)ᵀ i m * maxSqCholesky c m j =
      if max i j ≤ m then maxSqStep c m else 0 := fun m ↦ by
    simp only [maxSqCholesky, transpose_apply, of_apply, max_le_iff]
    by_cases him : i ≤ m <;> by_cases hjm : j ≤ m <;>
      simp [him, hjm, Real.mul_self_sqrt (maxSqStep_pos hc_pos hc_anti m).le]
  simp_rw [hterm, ← Finset.sum_filter]; exact htel (N - 1 - (max i j).val) (max i j) rfl

private lemma posSemidef_transpose_mul_self {m n : Type*} [Fintype m] [Finite n]
    (M : Matrix m n ℝ) : (Mᵀ * M).PosSemidef := by
  classical have := Fintype.ofFinite n
  refine posSemidef_iff_dotProduct_mulVec.mpr
    ⟨by simpa only [conjTranspose_eq_transpose_of_trivial] using
      isHermitian_conjTranspose_mul_self M, fun x ↦ ?_⟩
  rw [← mulVec_mulVec, dotProduct_mulVec, star_trivial, vecMul_transpose]
  exact Finset.sum_nonneg fun r _ ↦ mul_self_nonneg _

/-- **Positive Definiteness of Decreasing Max-Index Matrices**: if `c : Fin N → ℝ` satisfies
`0 < c i` for all `i` and `StrictAnti c` (`c_0 > c_1 > ... > c_{N-1} > 0`), then the symmetric
matrix `M_{i, j} = c_{\max(i, j)}^2` is positive definite. -/
theorem posDef_max_sq_matrix {N : ℕ} {c : Fin N → ℝ} (hc_pos : ∀ i : Fin N, 0 < c i)
    (hc_anti : StrictAnti c) :
    (Matrix.of fun i j : Fin N ↦ c (max i j) ^ 2).PosDef := by
  rw [← maxSqCholesky_transpose_mul_self hc_pos hc_anti]
  have hinj : Function.Injective (maxSqCholesky c).mulVec := by
    intro x y hxy
    suffices ∀ z : Fin N → ℝ, maxSqCholesky c *ᵥ z = 0 → ∀ n : ℕ, (hn : n < N) → z ⟨n, hn⟩ = 0 by
      have hsub : maxSqCholesky c *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
      ext m; exact sub_eq_zero.mp (this (x - y) hsub m.val m.isLt)
    intro z hz n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn; let m : Fin N := ⟨n, hn⟩
      have hrow := congr_fun hz m
      simp only [mulVec, dotProduct, Pi.zero_apply, maxSqCholesky, of_apply] at hrow
      rw [Finset.sum_eq_single m] at hrow
      · simp only [le_refl, ↓reduceIte, mul_eq_zero] at hrow
        exact hrow.resolve_left (Real.sqrt_pos.mpr (maxSqStep_pos hc_pos hc_anti m)).ne'
      · intro i _ him; split_ifs with hle
        · rw [ih i.val (lt_of_le_of_ne hle (Fin.val_ne_of_ne him)) i.isLt, mul_zero]
        · exact zero_mul _
      · intro hm; exact False.elim (hm (Finset.mem_univ m))
  refine PosDef.of_dotProduct_mulVec_pos (posSemidef_transpose_mul_self _).1 fun x hx ↦ ?_
  have hUx_ne : maxSqCholesky c *ᵥ x ≠ 0 := fun h0 ↦ hx (hinj (by rw [h0, mulVec_zero]))
  obtain ⟨m, hm⟩ := Function.ne_iff.mp hUx_ne
  rw [← mulVec_mulVec, dotProduct_mulVec, star_trivial, vecMul_transpose]
  exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg _)
    ⟨m, Finset.mem_univ m, mul_self_pos.mpr hm⟩

/-- Existence and uniqueness of `ν ∈ [0, 1]` solving
`∑_{k=0}^{N-1} ((N - k) ν^2) / (1 + (N - (k + 1)) ν) = σ^2` for `1 ≤ N` and `0 ≤ σ ≤ √N`. -/
theorem existsUnique_nuParam {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} (hσ : σ ∈ Set.Icc 0 (Real.sqrt N)) :
    ∃! ν : ℝ, ν ∈ Set.Icc 0 1 ∧
      (∑ k : Fin N, ((N - k.val : ℝ) * ν ^ 2) / (1 + (N - (k.val + 1 : ℕ) : ℝ) * ν)) = σ ^ 2 := by
  let term : Fin N → ℝ → ℝ := fun k ν ↦
    ((N - k.val : ℝ) * ν ^ 2) / (1 + (N - (k.val + 1 : ℕ) : ℝ) * ν)
  let Φ : ℝ → ℝ := fun ν ↦ ∑ k : Fin N, term k ν
  have hcoeff : ∀ k : Fin N, 0 < (N - k.val : ℝ) ∧ 0 ≤ (N - (k.val + 1 : ℕ) : ℝ) ∧
      (N - k.val : ℝ) = 1 + (N - (k.val + 1 : ℕ) : ℝ) := fun k ↦ by
    have hk : (k.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast k.isLt
    exact ⟨by linarith, by push_cast; linarith, by push_cast; ring⟩
  have hden_pos : ∀ k : Fin N, ∀ {ν : ℝ}, 0 ≤ ν → 0 < 1 + (N - (k.val + 1 : ℕ) : ℝ) * ν :=
    fun k _ hν ↦ add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (hcoeff k).2.1 hν)
  have hstrict : StrictMonoOn Φ (Set.Icc 0 1) := by
    intro ν₁ h₁ ν₂ h₂ hlt
    have hν₂_pos : 0 < ν₂ := h₁.1.trans_lt hlt
    refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun k _ ↦ ?_
    dsimp [term]
    set a : ℝ := (N - k.val : ℝ); set b : ℝ := (N - (k.val + 1 : ℕ) : ℝ)
    rw [div_lt_div_iff₀ (hden_pos k h₁.1) (hden_pos k h₂.1)]
    have hdiff : a * ν₂ ^ 2 * (1 + b * ν₁) - a * ν₁ ^ 2 * (1 + b * ν₂) =
        a * (ν₂ - ν₁) * (ν₂ + ν₁ + b * ν₁ * ν₂) := by ring
    have hpos_fac : 0 < ν₂ + ν₁ + b * ν₁ * ν₂ := by
      linarith [mul_nonneg (mul_nonneg (hcoeff k).2.1 h₁.1) h₂.1, h₁.1]
    linarith [mul_pos (mul_pos (hcoeff k).1 (sub_pos.mpr hlt)) hpos_fac]
  have hcont : ContinuousOn Φ (Set.Icc 0 1) := by
    suffices ∀ s : Finset (Fin N), ContinuousOn (fun ν ↦ ∑ k ∈ s, term k ν) (Set.Icc 0 1) from
      this Finset.univ
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert k s hks ih =>
      simp_rw [Finset.sum_insert hks]
      exact (((continuous_const.mul (continuous_pow 2)).continuousOn).div
        (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        (fun ν (hν : ν ∈ Set.Icc 0 1) ↦ (hden_pos k hν.1).ne')).add ih
  have hΦ1 : Φ 1 = (N : ℝ) := by
    have h1 : ∀ k : Fin N, term k 1 = 1 := fun k ↦ by
      dsimp [term]; rw [one_pow, mul_one, mul_one, ← (hcoeff k).2.2, div_self (hcoeff k).1.ne']
    simp [Φ, h1]
  have htarget : σ ^ 2 ∈ Set.Icc (Φ 0) (Φ 1) := by
    rw [show Φ 0 = 0 by simp [Φ, term], hΦ1]; refine ⟨sq_nonneg σ, ?_⟩
    have hsq := sq_le_sq' (by linarith [hσ.1, Real.sqrt_nonneg N]) hσ.2
    rwa [Real.sq_sqrt (Nat.cast_nonneg N)] at hsq
  obtain ⟨ν, hν_mem, hΦν⟩ := intermediate_value_Icc zero_le_one hcont htarget
  refine ⟨ν, ⟨hν_mem, hΦν⟩, fun ν' ⟨hν'_mem, hΦν'⟩ ↦ ?_⟩
  rcases lt_trichotomy ν' ν with hlt | rfl | hgt
  · linarith [hstrict hν'_mem hν_mem hlt]
  · rfl
  · linarith [hstrict hν_mem hν'_mem hgt]

/-- Unique implicit parameter `ν(N, σ) ∈ [0, 1]` solving
`∑_{k=0}^{N-1} ((N - k) ν^2) / (1 + (N - (k + 1)) ν) = σ^2` for `1 ≤ N` and `0 ≤ σ ≤ √N`. -/
noncomputable def nuParam (N : ℕ) (σ : ℝ) : ℝ :=
  if h : 1 ≤ N ∧ σ ∈ Set.Icc 0 (Real.sqrt N) then (existsUnique_nuParam h.1 h.2).choose else 0

/-- Definitional unfolding of `nuParam`. -/
theorem nuParam_def (N : ℕ) (σ : ℝ) :
    nuParam N σ = if h : 1 ≤ N ∧ σ ∈ Set.Icc 0 (Real.sqrt N) then
      (existsUnique_nuParam h.1 h.2).choose else 0 := rfl

/-- Specification of `nuParam N σ` on its domain `1 ≤ N` and `σ ∈ [0, √N]`. -/
theorem nuParam_spec {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} (hσ : σ ∈ Set.Icc 0 (Real.sqrt N)) :
    nuParam N σ ∈ Set.Icc 0 1 ∧
      (∑ k : Fin N,
        ((N - k.val : ℝ) * (nuParam N σ) ^ 2) / (1 + (N - (k.val + 1 : ℕ) : ℝ) * nuParam N σ)) =
        σ ^ 2 := by
  rw [nuParam_def]; split_ifs with hcond
  · exact (existsUnique_nuParam hN hσ).choose_spec.1
  · exact False.elim (hcond ⟨hN, hσ⟩)

/-- Uniqueness characterization of `nuParam N σ` on `1 ≤ N` and `σ ∈ [0, √N]`. -/
theorem eq_nuParam_of_mem_Icc {N : ℕ} (hN : 1 ≤ N) {σ ν : ℝ}
    (hσ : σ ∈ Set.Icc 0 (Real.sqrt N)) (hν : ν ∈ Set.Icc 0 1)
    (hsum : (∑ k : Fin N, ((N - k.val : ℝ) * ν ^ 2) / (1 + (N - (k.val + 1 : ℕ) : ℝ) * ν)) =
      σ ^ 2) : ν = nuParam N σ := by
  rw [nuParam_def]; split_ifs with hcond
  · exact (existsUnique_nuParam hN hσ).choose_spec.2 ν ⟨hν, hsum⟩
  · exact False.elim (hcond ⟨hN, hσ⟩)

@[simp, grind =]
theorem nuParam_zero (N : ℕ) : nuParam N 0 = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [nuParam_def]
  · exact (eq_nuParam_of_mem_Icc hN ⟨le_rfl, Real.sqrt_nonneg N⟩ ⟨le_rfl, zero_le_one⟩
      (by simp)).symm

/-- Evaluation `nuParam N √N = 1` at the maximal corruption ratio `σ = √N` for `1 ≤ N`. -/
@[simp, grind =]
theorem nuParam_sqrt_nat {N : ℕ} (hN : 1 ≤ N) : nuParam N (Real.sqrt N) = 1 := by
  symm; refine eq_nuParam_of_mem_Icc hN ⟨Real.sqrt_nonneg N, le_rfl⟩ ⟨zero_le_one, le_rfl⟩ ?_
  have h1 : ∀ k : Fin N,
      ((N - k.val : ℝ) * (1 : ℝ) ^ 2) / (1 + (N - (k.val + 1 : ℕ) : ℝ) * 1) = 1 := fun k ↦ by
    have hk : (k.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast k.isLt
    have hd : (N - k.val : ℝ) ≠ 0 := by linarith
    rw [one_pow, mul_one, show 1 + (N - (k.val + 1 : ℕ) : ℝ) * 1 = (N - k.val : ℝ) by
      push_cast; ring, div_self hd]
  simp_rw [h1]; simp [Real.sq_sqrt (Nat.cast_nonneg N)]

/-- Stage-wise adversarial error allocation `γ_k^2 = L^2 ((N - k) ν^2) / (1 + (N - (k + 1)) ν)`. -/
noncomputable def gammaSqSeq (L : ℝ) (N : ℕ) (ν : ℝ) (k : Fin N) : ℝ :=
  L ^ 2 * ((N - k.val : ℝ) * ν ^ 2) / (1 + (N - (k.val + 1 : ℕ) : ℝ) * ν)

/-- Definitional unfolding of `gammaSqSeq`. -/
theorem gammaSqSeq_def (L : ℝ) (N : ℕ) (ν : ℝ) (k : Fin N) :
    gammaSqSeq L N ν k =
      L ^ 2 * ((N - k.val : ℝ) * ν ^ 2) / (1 + (N - (k.val + 1 : ℕ) : ℝ) * ν) := rfl

@[simp, grind =]
theorem gammaSqSeq_apply (L : ℝ) (N : ℕ) (ν : ℝ) (k : Fin N) :
    gammaSqSeq L N ν k =
      L ^ 2 * ((N - k.val : ℝ) * ν ^ 2) / (1 + (N - (k.val + 1 : ℕ) : ℝ) * ν) := rfl

/-- Universal lower-bound factor `ℓ_N(σ) = √(1 + N ν(N, σ))`. -/
noncomputable def ellBound (N : ℕ) (σ : ℝ) : ℝ := Real.sqrt (1 + (N : ℝ) * nuParam N σ)

/-- Definitional unfolding of `ellBound`. -/
theorem ellBound_def (N : ℕ) (σ : ℝ) : ellBound N σ = Real.sqrt (1 + (N : ℝ) * nuParam N σ) := rfl

@[simp, grind =]
theorem ellBound_zero (N : ℕ) : ellBound N 0 = 1 := by simp [ellBound_def]

/-- Evaluation `ellBound N √N = √(N + 1)` for `1 ≤ N`. -/
theorem ellBound_sqrt_nat {N : ℕ} (hN : 1 ≤ N) :
    ellBound N (Real.sqrt N) = Real.sqrt (N + 1) := by
  rw [ellBound_def, nuParam_sqrt_nat hN]; ring_nf

/-- **Step-Difference Identity for `gammaSqSeq`**: for `0 < ν` and `k ∈ Fin N` with `1 ≤ k`,
`γ_{k-1}^2 (-1/ν - (N - k)) + γ_k^2 (1/ν + (N - (k + 1))) = -ν L^2`. -/
theorem gammaSqSeq_step_identity {L ν : ℝ} (hν : 0 < ν) {N : ℕ} (k : Fin N) (hk : 1 ≤ k.val) :
    gammaSqSeq L N ν ⟨k.val - 1, by omega⟩ * (-1 / ν - (N - k.val : ℝ)) +
      gammaSqSeq L N ν k * (1 / ν + (N - (k.val + 1 : ℕ) : ℝ)) = -ν * L ^ 2 := by
  rw [gammaSqSeq_apply, gammaSqSeq_apply]
  have hk_lt : (k.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast k.isLt
  rw [show (⟨k.val - 1, by omega⟩ : Fin N).val + 1 = k.val by simp; omega,
    show ((⟨k.val - 1, by omega⟩ : Fin N).val : ℝ) = (k.val : ℝ) - 1 by simp [Nat.cast_sub hk]]
  set d₁ : ℝ := 1 + (N - k.val : ℝ) * ν
  set d₂ : ℝ := 1 + (N - (k.val + 1 : ℕ) : ℝ) * ν
  have hd₁ : 0 < d₁ := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by linarith) hν.le)
  have hd₂ : 0 < d₂ := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (by push_cast; linarith) hν.le)
  rw [show (-1 / ν - (N - k.val : ℝ)) = -d₁ / ν by dsimp [d₁]; field_simp [hν.ne']; ring,
    show (1 / ν + (N - (k.val + 1 : ℕ) : ℝ)) = d₂ / ν by dsimp [d₂]; field_simp [hν.ne']]
  field_simp [hν.ne', hd₁.ne', hd₂.ne']; ring

/-- **Diagonal Identity for `gammaSqSeq`**: for `0 < ν` and `k ∈ Fin N`,
`-ν L^2 (-1/ν - (N - k)) - γ_k^2 (1/ν + (N - (k + 1))) = L^2`. -/
theorem gammaSqSeq_diag_identity {L ν : ℝ} (hν : 0 < ν) {N : ℕ} (k : Fin N) :
    -ν * L ^ 2 * (-1 / ν - (N - k.val : ℝ)) -
      gammaSqSeq L N ν k * (1 / ν + (N - (k.val + 1 : ℕ) : ℝ)) = L ^ 2 := by
  rw [gammaSqSeq_apply]
  have hk_lt : (k.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast k.isLt
  set d₂ : ℝ := 1 + (N - (k.val + 1 : ℕ) : ℝ) * ν
  have hd₂ : 0 < d₂ := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (by push_cast; linarith) hν.le)
  rw [show (1 / ν + (N - (k.val + 1 : ℕ) : ℝ)) = d₂ / ν by dsimp [d₂]; field_simp [hν.ne']]
  field_simp [hν.ne', hd₂.ne']; ring

/-- Error covariance block `C_{i, j} = γ_{\max(i, j)}^2` of the candidate Gram matrix. -/
noncomputable def candidateBlockC (L : ℝ) (N : ℕ) (ν : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j : Fin N ↦ gammaSqSeq L N ν (max i j)

/-- Definitional unfolding of `candidateBlockC`. -/
theorem candidateBlockC_def (L : ℝ) (N : ℕ) (ν : ℝ) :
    candidateBlockC L N ν = Matrix.of fun i j : Fin N ↦ gammaSqSeq L N ν (max i j) := rfl

/-- Cross-covariance block `B` (`N × (N + 3)`) of the candidate Gram matrix. -/
noncomputable def candidateBlockB (L : ℝ) (N : ℕ) (ν F : ℝ) :
    Matrix (Fin N) (LowerHeadIdx N) ℝ :=
  Matrix.of fun (i : Fin N) (p : LowerHeadIdx N) ↦ match p with
    | .inl () => -F * gammaSqSeq L N ν i
    | .inr m => if i.val < m.val then -ν * L ^ 2 else -gammaSqSeq L N ν i

/-- Definitional unfolding of `candidateBlockB`. -/
theorem candidateBlockB_def (L : ℝ) (N : ℕ) (ν F : ℝ) :
    candidateBlockB L N ν F = Matrix.of fun (i : Fin N) (p : LowerHeadIdx N) ↦ match p with
      | .inl () => -F * gammaSqSeq L N ν i
      | .inr m => if i.val < m.val then -ν * L ^ 2 else -gammaSqSeq L N ν i := rfl

private noncomputable def candidateInvMulB (N : ℕ) (ν F : ℝ) : Matrix (Fin N) (LowerHeadIdx N) ℝ :=
  Matrix.of fun (r : Fin N) (p : LowerHeadIdx N) ↦ match p with
    | .inl () => if r.val = 0 then -F else 0
    | .inr m => if m.val = 0 then (if r.val = 0 then -1 else 0) else
        let k := min m.val N
        (if r.val + 1 = k then -1 / ν - (N - k : ℝ) else 0) +
          (if r.val = k then 1 / ν + (N - (k + 1 : ℕ) : ℝ) else 0)

/-- Explicit closed-form `(N + 3) × (N + 3)` matrix `Bᵀ * C⁻¹ * B` on `LowerHeadIdx N`. -/
noncomputable def candidateBtInvBC (L : ℝ) (N : ℕ) (ν F : ℝ) (hN : 1 ≤ N) :
    Matrix (LowerHeadIdx N) (LowerHeadIdx N) ℝ :=
  let γ₀ := gammaSqSeq L N ν ⟨0, hN⟩
  Matrix.of fun p q ↦ match p, q with
    | .inl (), .inl () => F ^ 2 * γ₀
    | .inl (), .inr m => if m.val = 0 then F * γ₀ else F * ν * L ^ 2
    | .inr m, .inl () => if m.val = 0 then F * γ₀ else F * ν * L ^ 2
    | .inr a, .inr b => if a.val = 0 ∧ b.val = 0 then γ₀
        else if a = b ∨ (N ≤ a.val ∧ N ≤ b.val) then L ^ 2 else ν * L ^ 2

/-- Definitional unfolding of `candidateBtInvBC`. -/
theorem candidateBtInvBC_def (L : ℝ) (N : ℕ) (ν F : ℝ) (hN : 1 ≤ N) :
    candidateBtInvBC L N ν F hN = let γ₀ := gammaSqSeq L N ν ⟨0, hN⟩
      Matrix.of fun p q ↦ match p, q with
        | .inl (), .inl () => F ^ 2 * γ₀
        | .inl (), .inr m => if m.val = 0 then F * γ₀ else F * ν * L ^ 2
        | .inr m, .inl () => if m.val = 0 then F * γ₀ else F * ν * L ^ 2
        | .inr a, .inr b => if a.val = 0 ∧ b.val = 0 then γ₀
            else if a = b ∨ (N ≤ a.val ∧ N ≤ b.val) then L ^ 2 else ν * L ^ 2 := rfl

private lemma gammaSqSeq_pos_and_strictAnti {L ν : ℝ} (hL : 0 < L) (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (N : ℕ) : (∀ k : Fin N, 0 < gammaSqSeq L N ν k) ∧ StrictAnti (gammaSqSeq L N ν) := by
  refine ⟨fun k ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [gammaSqSeq_apply]; have hk : (k.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast k.isLt
    exact div_pos (mul_pos (sq_pos_of_pos hL) (mul_pos (by linarith) (sq_pos_of_pos hν₀)))
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by push_cast; linarith) hν₀.le))
  · rw [gammaSqSeq_apply, gammaSqSeq_apply]
    have hi_lt_j : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
    have hj_lt_N : (j.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast j.isLt
    set d : ℝ := (j.val : ℝ) - (i.val : ℝ)
    set b : ℝ := (N - (j.val + 1 : ℕ) : ℝ)
    have hden_j : 0 < 1 + b * ν := add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (by dsimp [b]; push_cast; linarith) hν₀.le)
    have hden_i : 0 < 1 + (N - (i.val + 1 : ℕ) : ℝ) * ν := add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (by push_cast; linarith) hν₀.le)
    rw [div_lt_div_iff₀ hden_j hden_i]
    have hident : L ^ 2 * ((N - i.val : ℝ) * ν ^ 2) * (1 + b * ν) -
        L ^ 2 * ((N - j.val : ℝ) * ν ^ 2) * (1 + (N - (i.val + 1 : ℕ) : ℝ) * ν) =
        L ^ 2 * ν ^ 2 * d * (1 - ν) := by dsimp [d, b]; push_cast; ring
    have hpos_rhs : 0 < L ^ 2 * ν ^ 2 * d * (1 - ν) := mul_pos
      (mul_pos (mul_pos (sq_pos_of_pos hL) (sq_pos_of_pos hν₀)) (sub_pos.mpr hi_lt_j))
      (sub_pos.mpr hν₁)
    linarith

private lemma mul_candidateInvMulB_apply {ι : Type*} {N : ℕ} (M : Matrix ι (Fin N) ℝ) {ν F : ℝ}
    (hN : 1 ≤ N) (i : ι) :
    (M * candidateInvMulB N ν F) i (.inl ()) = -F * M i ⟨0, hN⟩ ∧
      ∀ m : Fin (N + 2),
        (M * candidateInvMulB N ν F) i (.inr m) =
          if hm0 : m.val = 0 then -M i ⟨0, hN⟩
          else if hmN : m.val < N then
            M i ⟨m.val - 1, by omega⟩ * (-1 / ν - (N - m.val : ℝ)) +
              M i ⟨m.val, hmN⟩ * (1 / ν + (N - (m.val + 1 : ℕ) : ℝ))
          else M i ⟨N - 1, by omega⟩ * (-1 / ν) := by
  refine ⟨?_, fun m ↦ ?_⟩
  · rw [Matrix.mul_apply, Finset.sum_eq_single ⟨0, hN⟩]
    · dsimp only [candidateInvMulB, of_apply]; simp; ring
    · intro r _ hr0; have hne : r.val ≠ 0 := fun h ↦ hr0 (Fin.ext h)
      dsimp only [candidateInvMulB, of_apply]; simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · split_ifs with hm0 hmN
    · rw [Matrix.mul_apply, Finset.sum_eq_single ⟨0, hN⟩]
      · dsimp only [candidateInvMulB, of_apply]; simp [hm0]
      · intro r _ hr0; have hne : r.val ≠ 0 := fun h ↦ hr0 (Fin.ext h)
        dsimp only [candidateInvMulB, of_apply]; simp [hm0, hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · let r₁ : Fin N := ⟨m.val - 1, by omega⟩
      let r₂ : Fin N := ⟨m.val, hmN⟩
      have hr₁₂ : r₁ ≠ r₂ := fun h ↦ by have := congr_arg Fin.val h; dsimp [r₁, r₂] at this; omega
      have hmin : min m.val N = m.val := Nat.min_eq_left hmN.le
      rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ ({r₁, r₂} : Finset (Fin N))),
        Finset.sum_pair hr₁₂]
      · dsimp only [candidateInvMulB, of_apply]
        have h11 : r₁.val + 1 = m.val := by dsimp [r₁]; omega
        have h12 : r₁.val ≠ m.val := by dsimp [r₁]; omega
        simp [hm0, hmin, h11, h12, r₁, r₂]
      · intro r _ hr; rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        have h1 : r.val + 1 ≠ m.val := fun h ↦ hr.1 (Fin.ext (by dsimp [r₁]; omega))
        have h2 : r.val ≠ m.val := fun h ↦ hr.2 (Fin.ext h)
        dsimp only [candidateInvMulB, of_apply]; simp [hm0, hmin, h1, h2]
    · have hmin : min m.val N = N := Nat.min_eq_right (Nat.le_of_not_lt hmN)
      let rN : Fin N := ⟨N - 1, by omega⟩
      rw [Matrix.mul_apply, Finset.sum_eq_single rN]
      · dsimp only [candidateInvMulB, of_apply]
        have h1 : rN.val + 1 = N := by dsimp [rN]; omega
        have h2 : rN.val ≠ N := by dsimp [rN]; omega
        simp [hm0, hmin, h1, h2, rN]
      · intro r _ hrN
        have h1 : r.val + 1 ≠ N := fun h ↦ hrN (Fin.ext (by dsimp [rN]; omega))
        have h2 : r.val ≠ N := by have := r.isLt; omega
        dsimp only [candidateInvMulB, of_apply]; simp [hm0, hmin, h1, h2]
      · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma gammaSqSeq_last_eq {L ν : ℝ} {N : ℕ} (hN : 1 ≤ N) :
    gammaSqSeq L N ν ⟨N - 1, by omega⟩ = ν ^ 2 * L ^ 2 := by
  rw [gammaSqSeq_apply]
  have h1 : ((⟨N - 1, by omega⟩ : Fin N).val : ℝ) = (N : ℝ) - 1 := by simp [Nat.cast_sub hN]
  have h2 : ((⟨N - 1, by omega⟩ : Fin N).val + 1 : ℕ) = N := by simp; omega
  rw [h1, h2]; ring

private lemma fin_max_eq_right {N : ℕ} (a b : Fin N) (hab : a.val ≤ b.val) : max a b = b :=
  max_eq_right (Fin.le_def.mpr hab)

private lemma fin_max_eq_left {N : ℕ} (a b : Fin N) (hba : b.val ≤ a.val) : max a b = a :=
  max_eq_left (Fin.le_def.mpr hba)

private lemma candidateBlockC_mul_invMulB {L ν F : ℝ} (hν : 0 < ν) {N : ℕ} (hN : 1 ≤ N) :
    candidateBlockC L N ν * candidateInvMulB N ν F = candidateBlockB L N ν F := by
  ext i p
  obtain ⟨hstar, hinr⟩ := mul_candidateInvMulB_apply (candidateBlockC L N ν) (ν := ν) (F := F) hN i
  rcases p with ⟨⟨⟩⟩ | m
  · rw [hstar]; dsimp only [candidateBlockC_def, candidateBlockB_def, of_apply]
    rw [fin_max_eq_left i ⟨0, hN⟩ (Nat.zero_le i.val)]
  · rw [hinr m]; dsimp only [candidateBlockC_def, candidateBlockB_def, of_apply]
    by_cases hm0 : m.val = 0
    · simp only [hm0, not_lt_zero, ↓reduceDIte, ↓reduceIte]
      rw [fin_max_eq_left i ⟨0, hN⟩ (Nat.zero_le i.val)]
    · by_cases hmN : m.val < N
      · simp only [hm0, hmN, ↓reduceDIte]
        rcases lt_or_ge i.val m.val with hik | hki
        · simp only [hik, ↓reduceIte]
          rw [fin_max_eq_right i ⟨m.val - 1, by omega⟩ (by dsimp; omega),
            fin_max_eq_right i ⟨m.val, hmN⟩ hik.le]
          exact gammaSqSeq_step_identity (L := L) hν ⟨m.val, hmN⟩ (by dsimp; omega)
        · simp only [Nat.not_lt.mpr hki, ↓reduceIte]
          rw [fin_max_eq_left i ⟨m.val - 1, by omega⟩ (by dsimp; omega),
            fin_max_eq_left i ⟨m.val, hmN⟩ hki]
          push_cast; ring
      · have him : i.val < m.val := by have := i.isLt; omega
        simp only [hm0, hmN, him, ↓reduceDIte, ↓reduceIte]
        rw [fin_max_eq_right i ⟨N - 1, by omega⟩ (by dsimp; have := i.isLt; omega),
          gammaSqSeq_last_eq hN]
        field_simp [hν.ne']

private lemma candidateBlockB_transpose_mul_invMulB {L ν F : ℝ} (hν : 0 < ν) {N : ℕ}
    (hN : 1 ≤ N) :
    (candidateBlockB L N ν F)ᵀ * candidateInvMulB N ν F = candidateBtInvBC L N ν F hN := by
  have hBtX_sym : ((candidateBlockB L N ν F)ᵀ * candidateInvMulB N ν F)ᵀ =
      (candidateBlockB L N ν F)ᵀ * candidateInvMulB N ν F := by
    have hCX := candidateBlockC_mul_invMulB (L := L) (F := F) hν hN
    have hCsym : (candidateBlockC L N ν)ᵀ = candidateBlockC L N ν := by
      ext i j; simp [candidateBlockC_def, max_comm]
    calc ((candidateBlockB L N ν F)ᵀ * candidateInvMulB N ν F)ᵀ
        = (candidateInvMulB N ν F)ᵀ * candidateBlockB L N ν F := by
          rw [transpose_mul, transpose_transpose]
      _ = (candidateInvMulB N ν F)ᵀ * (candidateBlockC L N ν * candidateInvMulB N ν F) := by
          rw [hCX]
      _ = (candidateBlockC L N ν * candidateInvMulB N ν F)ᵀ * candidateInvMulB N ν F := by
          rw [transpose_mul, hCsym, Matrix.mul_assoc]
      _ = (candidateBlockB L N ν F)ᵀ * candidateInvMulB N ν F := by rw [hCX]
  have hcol_star : ∀ p : LowerHeadIdx N,
      ((candidateBlockB L N ν F)ᵀ * candidateInvMulB N ν F) p (.inl ()) =
        candidateBtInvBC L N ν F hN p (.inl ()) := fun p ↦ by
    rw [(mul_candidateInvMulB_apply (candidateBlockB L N ν F)ᵀ hN p).1]
    rcases p with ⟨⟨⟩⟩ | m
    · dsimp only [transpose_apply, candidateBlockB_def, candidateBtInvBC_def, of_apply]; ring
    · dsimp only [transpose_apply, candidateBlockB_def, candidateBtInvBC_def, of_apply, Fin.val_mk]
      rcases Nat.eq_zero_or_pos m.val with hm0 | hm_pos
      · simp only [hm0, lt_irrefl, ↓reduceIte]; ring
      · simp only [hm_pos, hm_pos.ne', ↓reduceIte]; ring
  ext p q
  rcases q with ⟨⟨⟩⟩ | b
  · exact hcol_star p
  · rcases p with ⟨⟨⟩⟩ | a
    · have hsym_rhs : candidateBtInvBC L N ν F hN (.inl ()) (.inr b) =
          candidateBtInvBC L N ν F hN (.inr b) (.inl ()) := by
        dsimp only [candidateBtInvBC_def, of_apply]
      rw [← congr_fun (congr_fun hBtX_sym (.inl ())) (.inr b), transpose_apply, hsym_rhs,
        hcol_star (Sum.inr b)]
    · rw [(mul_candidateInvMulB_apply (candidateBlockB L N ν F)ᵀ hN (Sum.inr a)).2 b]
      dsimp only [transpose_apply, candidateBlockB_def, candidateBtInvBC_def, of_apply]
      by_cases hb0 : b.val = 0
      · simp only [hb0, ↓reduceDIte]
        change -(if 0 < a.val then -ν * L ^ 2 else -gammaSqSeq L N ν ⟨0, hN⟩) = _
        rcases Nat.eq_zero_or_pos a.val with ha0 | ha_pos
        · simp only [ha0, lt_irrefl, and_self, ↓reduceIte]; ring
        · have hab : a ≠ b := fun h ↦ by have := congr_arg Fin.val h; omega
          have hor : ¬(a = b ∨ N ≤ a.val ∧ N ≤ 0) := by
            rintro (h | ⟨_, _⟩) <;> [exact hab h; omega]
          simp only [ha_pos, ha_pos.ne', false_and, hor, ↓reduceIte]; ring
      · by_cases hbN : b.val < N
        · simp only [hb0, hbN, and_false, ↓reduceDIte, ↓reduceIte]
          change (if b.val - 1 < a.val then -ν * L ^ 2 else -gammaSqSeq L N ν ⟨b.val - 1, _⟩) * _ +
              (if b.val < a.val then -ν * L ^ 2 else -gammaSqSeq L N ν ⟨b.val, hbN⟩) * _ = _
          rcases lt_trichotomy a.val b.val with hlt | heq | hgt
          · have hab : a ≠ b := fun h ↦ by have := congr_arg Fin.val h; omega
            have h1 : ¬(b.val - 1 < a.val) := by omega
            have h2 : ¬(b.val < a.val) := by omega
            have h4 : ¬(a = b ∨ N ≤ a.val ∧ N ≤ b.val) := by
              rintro (h | ⟨_, _⟩) <;> [exact hab h; omega]
            simp only [h1, h2, h4, ↓reduceIte]
            have hid := gammaSqSeq_step_identity (L := L) hν ⟨b.val, hbN⟩ (by dsimp; omega)
            dsimp only [Fin.val_mk] at hid; linarith
          · have hab : a = b := Fin.ext heq
            have h1 : b.val - 1 < a.val := by omega
            have h2 : ¬(b.val < a.val) := by omega
            simp only [h1, h2, show a = b ∨ N ≤ a.val ∧ N ≤ b.val from Or.inl hab, ↓reduceIte]
            have hid := gammaSqSeq_diag_identity (L := L) hν ⟨b.val, hbN⟩
            dsimp only [Fin.val_mk] at hid; linarith
          · have hab : a ≠ b := fun h ↦ by have := congr_arg Fin.val h; omega
            have h1 : b.val - 1 < a.val := by omega
            have h4 : ¬(a = b ∨ N ≤ a.val ∧ N ≤ b.val) := by
              rintro (h | ⟨_, _⟩) <;> [exact hab h; omega]
            simp only [h1, hgt, h4, ↓reduceIte]; push_cast; ring
        · simp only [hb0, hbN, and_false, ↓reduceDIte, ↓reduceIte]
          change (if N - 1 < a.val then -ν * L ^ 2 else -gammaSqSeq L N ν ⟨N - 1, _⟩) * _ = _
          have hb_ge : N ≤ b.val := Nat.le_of_not_lt hbN
          rcases lt_or_ge a.val N with ha_lt | ha_ge
          · have hab : a ≠ b := fun h ↦ by have := congr_arg Fin.val h; omega
            have h1 : ¬(N - 1 < a.val) := by omega
            have h4 : ¬(a = b ∨ N ≤ a.val ∧ N ≤ b.val) := by
              rintro (h | ⟨_, _⟩) <;> [exact hab h; omega]
            simp only [h1, h4, ↓reduceIte, gammaSqSeq_last_eq hN]; field_simp [hν.ne']
          · have h1 : N - 1 < a.val := by omega
            simp only [h1, show a = b ∨ N ≤ a.val ∧ N ≤ b.val from Or.inr ⟨ha_ge, hb_ge⟩,
              ↓reduceIte]; field_simp [hν.ne']

/-- **Block-Inverse Quadratic Form Identity**: for `1 ≤ N`, `0 < L`, `0 < ν < 1`, and any `F : ℝ`,
`candidateBlockC L N ν` is positive definite and
`(candidateBlockB L N ν F)ᵀ * (candidateBlockC L N ν)⁻¹ * candidateBlockB L N ν F =
  candidateBtInvBC L N ν F hN`. -/
theorem candidateBlockB_transpose_mul_inv_mul_eq {L ν : ℝ} (hL : 0 < L) (hν₀ : 0 < ν)
    (hν₁ : ν < 1) {N : ℕ} (hN : 1 ≤ N) (F : ℝ) :
    (candidateBlockC L N ν).PosDef ∧
      (candidateBlockB L N ν F)ᵀ * (candidateBlockC L N ν)⁻¹ * candidateBlockB L N ν F =
        candidateBtInvBC L N ν F hN := by
  obtain ⟨hpos, hanti⟩ := gammaSqSeq_pos_and_strictAnti hL hν₀ hν₁ N
  let c : Fin N → ℝ := fun k ↦ Real.sqrt (gammaSqSeq L N ν k)
  have hc_pos : ∀ k : Fin N, 0 < c k := fun k ↦ Real.sqrt_pos.mpr (hpos k)
  have hc_anti : StrictAnti c := fun i j hij ↦ Real.sqrt_lt_sqrt (hpos j).le (hanti hij)
  have hC_eq : candidateBlockC L N ν = Matrix.of fun i j : Fin N ↦ c (max i j) ^ 2 := by
    ext i j; dsimp only [candidateBlockC_def, of_apply, c]; rw [Real.sq_sqrt (hpos (max i j)).le]
  have hC_pd : (candidateBlockC L N ν).PosDef := hC_eq ▸ posDef_max_sq_matrix hc_pos hc_anti
  refine ⟨hC_pd, ?_⟩
  have hunit : IsUnit (candidateBlockC L N ν).det := isUnit_iff_ne_zero.mpr hC_pd.det_pos.ne'
  conv_lhs =>
    rw [Matrix.mul_assoc, ← candidateBlockC_mul_invMulB (L := L) (F := F) hν₀ hN,
      nonsing_inv_mul_cancel_left _ _ hunit]
  rw [candidateBlockC_mul_invMulB (L := L) (F := F) hν₀ hN]
  exact candidateBlockB_transpose_mul_invMulB hν₀ hN

private lemma exists_gram_factor_ellBound {N : ℕ} (hN : 1 ≤ N) {R L γ : ℝ} (hR : 0 ≤ R)
    (hL : 0 < L) (hγ₀ : 0 ≤ γ) (hγN : γ ≤ L * Real.sqrt N) :
    ∃ M : Matrix (Fin (N + 1)) (LowerIdx N) ℝ,
      IsFeasibleLowerGram R L γ (Mᵀ * M)
        ((R * L / Real.sqrt (N + 1)) * ellBound N (γ / L)) := by
  let σ : ℝ := γ / L
  let ν : ℝ := nuParam N σ
  let Δ : ℝ := (R * L / Real.sqrt (N + 1)) * ellBound N σ
  change ∃ M : Matrix (Fin (N + 1)) (LowerIdx N) ℝ, IsFeasibleLowerGram R L γ (Mᵀ * M) Δ
  have hσ : σ ∈ Set.Icc 0 (Real.sqrt N) :=
    ⟨div_nonneg hγ₀ hL.le, (div_le_iff₀ hL).mpr (by linarith)⟩
  obtain ⟨hν_mem, hν_sum⟩ := nuParam_spec hN hσ
  have hγ_sum : (∑ k : Fin N, gammaSqSeq L N ν k) = γ ^ 2 := by
    have hmul := congr_arg (L ^ 2 * ·) hν_sum
    rw [Finset.mul_sum] at hmul
    convert hmul using 1
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [gammaSqSeq_apply, mul_div_assoc]
    · dsimp [σ]; field_simp [hL.ne']
  have hNp1_pos : 0 < (N : ℝ) + 1 := by positivity
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · refine ⟨0, ?_⟩
    change IsFeasibleLowerGram 0 L γ (0ᵀ * 0) ((0 * L / Real.sqrt (N + 1)) * ellBound N σ)
    simpa using isFeasibleLowerGram_zero 0 L γ N
  rcases eq_or_lt_of_le hν_mem.1 with hν0 | hν_pos
  · let M : Matrix (Fin (N + 1)) (LowerIdx N) ℝ := Matrix.of fun r p ↦ match p with
      | .inl (.inl ()) => R / Real.sqrt (N + 1)
      | .inl (.inr i) => if r.val = min i.val N then L else 0
      | .inr _ => 0
    have hΔ_eq : Δ = R * L / Real.sqrt (N + 1) := by
      dsimp [Δ]; rw [ellBound_def, show nuParam N σ = 0 from hν0.symm]; simp
    refine ⟨M, posSemidef_transpose_mul_self M, by rw [hΔ_eq]; positivity, fun i j hji ↦ ?_,
      fun i j _ ↦ ?_, fun i ↦ ?_, ?_, fun i ↦ ?_, ?_⟩
    · simp only [Matrix.mul_apply, transpose_apply, M, of_apply, zero_mul, Finset.sum_const_zero,
        add_zero, Nat.min_eq_left j.isLt.le]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hrj : r.val = j.val
      · have hne : j.val ≠ min i.val N := by have := j.isLt; omega
        simp [hrj, hne]
      · simp [hrj]
    · simp only [Matrix.mul_apply, transpose_apply, M, of_apply, zero_mul, Finset.sum_const_zero,
        add_zero]
      exact Finset.sum_nonneg fun r _ ↦
        mul_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith)
    · rw [hΔ_eq, Matrix.mul_apply, Finset.sum_eq_single ⟨min i.val N, by omega⟩]
      · simp [M]; ring
      · intro r _ hr; have hne : r.val ≠ min i.val N := fun h ↦ hr (Fin.ext h)
        simp [M, hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · have hsum_R : ((Mᵀ * M) (.inl (.inl ())) (.inl (.inl ()))) = R ^ 2 := by
        simp only [Matrix.mul_apply, transpose_apply, M, of_apply, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [div_mul_div_comm, ← sq (Real.sqrt _), Real.sq_sqrt hNp1_pos.le]
        push_cast; field_simp [hNp1_pos.ne']
      exact hsum_R.le
    · rw [Matrix.mul_apply, Finset.sum_eq_single ⟨min i.val N, by omega⟩]
      · simp [M, sq]
      · intro r _ hr; have hne : r.val ≠ min i.val N := fun h ↦ hr (Fin.ext h)
        simp [M, hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · simp only [Matrix.mul_apply, transpose_apply, M, of_apply, zero_mul, Finset.sum_const_zero]
      exact sq_nonneg γ
  rcases eq_or_lt_of_le hν_mem.2 with hν1 | hν_lt
  · let M : Matrix (Fin (N + 1)) (LowerIdx N) ℝ := Matrix.of fun r p ↦ if r.val = 0 then
      (match p with | .inl (.inl ()) => R | .inl (.inr _) => L | .inr _ => -L) else 0
    have hΔ_eq : Δ = R * L := by
      dsimp [Δ]; rw [ellBound_def, hν1, mul_one, add_comm 1 (N : ℝ)]
      exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr hNp1_pos).ne'
    have hmul0 : ∀ p q : LowerIdx N, (Mᵀ * M) p q = M 0 p * M 0 q := fun p q ↦ by
      rw [Matrix.mul_apply, Finset.sum_eq_single 0]
      · rfl
      · intro r _ hr0; have hne : r.val ≠ 0 := fun h ↦ hr0 (Fin.ext h)
        dsimp only [transpose_apply, M, of_apply]; simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    refine ⟨M, posSemidef_transpose_mul_self M, by rw [hΔ_eq]; positivity, fun i j _ ↦ ?_,
      fun i j _ ↦ ?_, fun i ↦ ?_, ?_, fun i ↦ ?_, ?_⟩
    · rw [hmul0, hmul0]; simp [M]
    · rw [hmul0, hmul0]; simp [M]
    · rw [hmul0, hΔ_eq]; simp [M]
    · rw [hmul0]; simp [M, sq]
    · rw [hmul0]; simp [M, sq]
    · rw [← hγ_sum]
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).le
      rw [hmul0, gammaSqSeq_apply, show ν = 1 from hν1]
      have hj : (j.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast j.isLt
      have hd : (N - j.val : ℝ) ≠ 0 := by linarith
      have heq : 1 + (N - (j.val + 1 : ℕ) : ℝ) * 1 = (N - j.val : ℝ) := by push_cast; ring
      rw [heq, one_pow, mul_one, mul_div_assoc, div_self hd, mul_one]; simp [M, sq]
  · obtain ⟨hγ_pos_seq, hγ_anti⟩ := gammaSqSeq_pos_and_strictAnti hL hν_pos hν_lt N
    let c : Fin N → ℝ := fun k ↦ Real.sqrt (gammaSqSeq L N ν k)
    have hc_pos : ∀ k : Fin N, 0 < c k := fun k ↦ Real.sqrt_pos.mpr (hγ_pos_seq k)
    have hc_anti : StrictAnti c := fun i j hij ↦ Real.sqrt_lt_sqrt (hγ_pos_seq j).le (hγ_anti hij)
    let U : Matrix (Fin N) (Fin N) ℝ := maxSqCholesky c
    have hUtU : Uᵀ * U = candidateBlockC L N ν := by
      rw [maxSqCholesky_transpose_mul_self hc_pos hc_anti]
      ext i j; dsimp only [candidateBlockC_def, of_apply, c]
      rw [Real.sq_sqrt (hγ_pos_seq (max i j)).le]
    let F : ℝ := R * Real.sqrt (1 + (N : ℝ) * ν) / (L * ν * Real.sqrt (N + 1))
    have hF_pos : 0 < F := div_pos (mul_pos hR_pos (Real.sqrt_pos.mpr (by positivity)))
      (mul_pos (mul_pos hL hν_pos) (Real.sqrt_pos.mpr hNp1_pos))
    have hν_ne : ν ≠ 0 := hν_pos.ne'
    have hF_Δ : F * ν * L ^ 2 = Δ := by
      change (R * Real.sqrt (1 + (N : ℝ) * ν) / (L * ν * Real.sqrt (N + 1))) * ν * L ^ 2 =
        (R * L / Real.sqrt (N + 1)) * Real.sqrt (1 + (N : ℝ) * ν)
      field_simp [hL.ne', hν_ne, (Real.sqrt_pos.mpr hNp1_pos).ne']
    let X : Matrix (Fin N) (LowerHeadIdx N) ℝ := candidateInvMulB N ν F
    have hCX : candidateBlockC L N ν * X = candidateBlockB L N ν F :=
      candidateBlockC_mul_invMulB hν_pos hN
    have hUX_gram : (U * X)ᵀ * (U * X) = candidateBtInvBC L N ν F hN := by
      have hBtX := candidateBlockB_transpose_mul_invMulB (L := L) (F := F) hν_pos hN
      have hBtX_sym : (candidateBtInvBC L N ν F hN)ᵀ = candidateBtInvBC L N ν F hN := by
        ext p q; rcases p with ⟨⟨⟩⟩ | a <;> rcases q with ⟨⟨⟩⟩ | b <;>
          simp [candidateBtInvBC_def, and_comm, eq_comm]
      calc (U * X)ᵀ * (U * X) = Xᵀ * ((Uᵀ * U) * X) := by simp [transpose_mul, Matrix.mul_assoc]
        _ = ((candidateBlockB L N ν F)ᵀ * X)ᵀ := by rw [hUtU, hCX]; simp [transpose_mul]
        _ = candidateBtInvBC L N ν F hN := by rw [hBtX, hBtX_sym]
    let γ₀ : ℝ := gammaSqSeq L N ν ⟨0, hN⟩
    have hνL_sub_γ : ∀ k : Fin N, 0 < ν * L ^ 2 - gammaSqSeq L N ν k := fun k ↦ by
      rw [gammaSqSeq_apply]
      have hk : (k.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast k.isLt
      set bk : ℝ := (N - (k.val + 1 : ℕ) : ℝ)
      have hden : 0 < 1 + bk * ν := add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg (by dsimp [bk]; push_cast; linarith) hν_pos.le)
      rw [sub_div' hden.ne']
      have hnum : ν * L ^ 2 * (1 + bk * ν) - L ^ 2 * ((N - k.val : ℝ) * ν ^ 2) =
          L ^ 2 * ν * (1 - ν) := by dsimp [bk]; push_cast; ring
      rw [hnum]
      exact div_pos (mul_pos (mul_pos (sq_pos_of_pos hL) hν_pos) (sub_pos.mpr hν_lt)) hden
    have hL2_sub_γ0 : 0 < L ^ 2 - γ₀ := by
      have := hνL_sub_γ ⟨0, hN⟩; have : ν * L ^ 2 < L ^ 2 := by nlinarith [sq_pos_of_pos hL]
      linarith
    let w : LowerHeadIdx N → ℝ := fun hp ↦ match hp with
      | .inl () => F * (ν * L ^ 2 - γ₀) / Real.sqrt (L ^ 2 - γ₀)
      | .inr m => if m.val = 0 then Real.sqrt (L ^ 2 - γ₀) else 0
    let M : Matrix (Fin (N + 1)) (LowerIdx N) ℝ := Matrix.of fun r p ↦ Fin.cases
      (match p with | .inl hp => w hp | .inr _ => 0)
      (fun k : Fin N ↦ match p with | .inl hp => (U * X) k hp | .inr j => U k j) r
    have hG_ii : ∀ hp hq : LowerHeadIdx N,
        (Mᵀ * M) (.inl hp) (.inl hq) = w hp * w hq + candidateBtInvBC L N ν F hN hp hq := by
      intro hp hq; rw [Matrix.mul_apply, Fin.sum_univ_succ]
      simp only [transpose_apply, M, of_apply, Fin.cases_zero, Fin.cases_succ]
      rw [← hUX_gram, Matrix.mul_apply]; rfl
    have hG_ri : ∀ (j : Fin N) (hp : LowerHeadIdx N),
        (Mᵀ * M) (.inr j) (.inl hp) = candidateBlockB L N ν F j hp := by
      intro j hp; rw [Matrix.mul_apply, Fin.sum_univ_succ]
      simp only [transpose_apply, M, of_apply, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
      rw [← hCX, ← hUtU, Matrix.mul_assoc, Matrix.mul_apply]; rfl
    have hG_rr : ∀ i j : Fin N, (Mᵀ * M) (.inr i) (.inr j) = candidateBlockC L N ν i j := by
      intro i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
      simp only [transpose_apply, M, of_apply, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
      rw [← hUtU, Matrix.mul_apply]; rfl
    refine ⟨M, posSemidef_transpose_mul_self M, by rw [← hF_Δ]; positivity, fun i j hji ↦ ?_,
      fun i j hij ↦ ?_, fun i ↦ ?_, ?_, fun i ↦ ?_, ?_⟩
    · rw [hG_ii, hG_ri]
      have hi0 : i.val ≠ 0 := by omega
      have hj_ne_i : (⟨j.val, by omega⟩ : Fin (N + 2)) ≠ i :=
        fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega
      have hnotN : ¬(N ≤ j.val ∧ N ≤ i.val) := by have := j.isLt; omega
      dsimp only [w, candidateBtInvBC_def, candidateBlockB_def, of_apply, Fin.val_mk]
      simp only [hi0, and_false, hj_ne_i, hnotN, or_self, hji, ↓reduceIte, mul_zero, zero_add]; ring
    · rw [hG_ii, hG_ri]
      dsimp only [w, candidateBtInvBC_def, candidateBlockB_def, of_apply, Fin.val_mk]
      simp only [Nat.not_lt.mpr hij, ↓reduceIte]
      rcases eq_or_lt_of_le hij with heq | hlt
      · rcases Nat.eq_zero_or_pos j.val with hj0 | hj_pos
        · have hi0 : i.val = 0 := by omega
          have hγj : gammaSqSeq L N ν j = γ₀ := congr_arg (gammaSqSeq L N ν) (Fin.ext hj0)
          simp only [hj0, hi0, and_self, ↓reduceIte, Real.mul_self_sqrt hL2_sub_γ0.le, hγj]
          linarith [hL2_sub_γ0]
        · have hj_eq_i : (⟨j.val, by omega⟩ : Fin (N + 2)) = i := Fin.ext heq.symm
          simp only [hj_pos.ne', false_and, hj_eq_i, true_or, ↓reduceIte, zero_mul, zero_add]
          have : ν * L ^ 2 < L ^ 2 := by nlinarith [sq_pos_of_pos hL]
          linarith [hνL_sub_γ j]
      · have hj0 : j.val ≠ 0 := by omega
        have hj_ne_i : (⟨j.val, by omega⟩ : Fin (N + 2)) ≠ i :=
          fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega
        have hnotN : ¬(N ≤ j.val ∧ N ≤ i.val) := by have := j.isLt; omega
        simp only [hj0, false_and, hj_ne_i, hnotN, or_self, ↓reduceIte, zero_mul, zero_add]
        linarith [hνL_sub_γ j]
    · rw [hG_ii, ← hF_Δ]; dsimp only [w, candidateBtInvBC_def, of_apply]
      rcases Nat.eq_zero_or_pos i.val with hi0 | hi_pos
      · simp only [hi0, ↓reduceIte]
        rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hL2_sub_γ0).ne']; ring
      · simp only [hi_pos.ne', ↓reduceIte, mul_zero, zero_add]
    · rw [hG_ii]; dsimp only [w, candidateBtInvBC_def, of_apply]
      have hR_eq : F * (ν * L ^ 2 - γ₀) / Real.sqrt (L ^ 2 - γ₀) *
          (F * (ν * L ^ 2 - γ₀) / Real.sqrt (L ^ 2 - γ₀)) + F ^ 2 * γ₀ = R ^ 2 := by
        rw [div_mul_div_comm, ← sq (Real.sqrt _), Real.sq_sqrt hL2_sub_γ0.le,
          div_add' _ _ _ hL2_sub_γ0.ne', div_eq_iff hL2_sub_γ0.ne']
        have hF_sq : F ^ 2 = R ^ 2 * (1 + (N : ℝ) * ν) / (L ^ 2 * ν ^ 2 * (N + 1)) := by
          dsimp only [F]; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow,
            Real.sq_sqrt hNp1_pos.le]
        have hmul : F * (ν * L ^ 2 - γ₀) * (F * (ν * L ^ 2 - γ₀)) + F ^ 2 * γ₀ * (L ^ 2 - γ₀) =
            F ^ 2 * ((ν * L ^ 2 - γ₀) ^ 2 + γ₀ * (L ^ 2 - γ₀)) := by ring
        rw [hmul, hF_sq]
        set d : ℝ := 1 + ((N : ℝ) - 1) * ν
        have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
        have hd0 : 0 < d :=
          add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by linarith) hν_pos.le)
        have hγ0_eq : γ₀ = L ^ 2 * ((N : ℝ) * ν ^ 2) / d := by
          change gammaSqSeq L N ν ⟨0, hN⟩ = _; rw [gammaSqSeq_apply]; dsimp [d]; push_cast; ring_nf
        rw [hγ0_eq, sub_div' hd0.ne', sub_div' hd0.ne']
        field_simp [hL.ne', hν_ne, hNp1_pos.ne', hd0.ne']
        dsimp only [d]; ring
      exact hR_eq.le
    · rw [hG_ii]; dsimp only [w, candidateBtInvBC_def, of_apply]
      rcases Nat.eq_zero_or_pos i.val with hi0 | hi_pos
      · simp only [hi0, and_self, ↓reduceIte, Real.mul_self_sqrt hL2_sub_γ0.le]; linarith
      · simp only [hi_pos.ne', false_and, true_or, ↓reduceIte, mul_zero, zero_add, le_rfl]
    · simp_rw [hG_rr, candidateBlockC_def, of_apply, max_self]; exact hγ_sum.le

/-- Lower bound `(R L / √(N + 1)) ℓ_N(γ / L) ≤ lowerMatrixBound R L γ N` for `1 ≤ N`, `0 ≤ R`,
`0 < L`, and `0 ≤ γ ≤ L √N`. -/
theorem ellBound_le_lowerMatrixBound {N : ℕ} (hN : 1 ≤ N) {R L γ : ℝ} (hR : 0 ≤ R) (hL : 0 < L)
    (hγ₀ : 0 ≤ γ) (hγN : γ ≤ L * Real.sqrt N) :
    (R * L / Real.sqrt (N + 1)) * ellBound N (γ / L) ≤ lowerMatrixBound R L γ N := by
  obtain ⟨M, hM⟩ := exists_gram_factor_ellBound hN hR hL hγ₀ hγN
  exact le_lowerMatrixBound_of_isFeasibleLowerGram hM

/-- **Explicit Closed-Form Adversarial Lower Bound**: if `N + 1 ≤ Module.rank ℝ E`, `1 ≤ N`,
`0 ≤ R`, `0 < L`, `0 ≤ γ ≤ L √N`, and `alg : FirstOrderAlg E N` satisfies the cone condition, then
for every `x₀ : E` there exist `f ∈ problemClass R L x₀` and an adversarial trajectory `(x, g, e)`
within budget `∑ ‖e_j‖^2 ≤ γ^2` achieving
`(R L / √(N + 1)) ℓ_N(γ / L) ≤ f(x_{N+1}) - minVal f`. -/
theorem exists_instance_ge_ellBound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (hN : 1 ≤ N) {R L γ : ℝ} (hR : 0 ≤ R) (hL : 0 < L) (hγ₀ : 0 ≤ γ)
    (hγN : γ ≤ L * Real.sqrt N) (hrank : ((N + 1 : ℕ) : Cardinal) ≤ Module.rank ℝ E)
    {alg : FirstOrderAlg E N} (halg : alg.IsConeCondition) (x₀ : E) :
    ∃ (f : E → ℝ) (x g : Fin (N + 2) → E) (e : Fin N → E),
      f ∈ problemClass R L x₀ ∧ IsFirstOrderAlgTraj f alg x₀ x g e ∧
        (∑ j : Fin N, ‖e j‖ ^ 2 ≤ γ ^ 2) ∧
        (R * L / Real.sqrt (N + 1)) * ellBound N (γ / L) ≤
          f (x (Fin.last (N + 1))) - minVal f := by
  obtain ⟨M, hM⟩ := exists_gram_factor_ellBound hN hR hL hγ₀ hγN
  obtain ⟨f, x, g, e, hf, htraj, hbud, _, _, hle⟩ :=
    exists_instance_ge_of_gram_factor hR hL.le hrank halg hM rfl x₀
  exact ⟨f, x, g, e, hf, htraj, hbud, hle⟩

end ExplicitLowerBound

/-! ### 4. One-dimensional counterexample (necessity of rank lower bound) -/

section Counterexample1D

/-- **Necessity of the Ambient Dimension Lower Bound**: on `E = ℝ` with `N = 1`, `R = L = 1`,
`γ = 1 / 2`, and `x₀ = 0`, there exists a deterministic first-order algorithm satisfying the cone
condition whose worst-case suboptimality is at most `5 / 6`, strictly beating both
`(1 / √2) ℓ_1(1 / 2) = √3 / 2` and `lowerMatrixBound 1 1 (1 / 2) 1`. -/
theorem exists_coneConditionAlg_real_lt_ellBound :
    ∃ alg : FirstOrderAlg ℝ 1, alg.IsConeCondition ∧
      (∀ (f : ℝ → ℝ) (x g : Fin 3 → ℝ) (e : Fin 1 → ℝ),
        f ∈ problemClass 1 1 (0 : ℝ) → IsFirstOrderAlgTraj f alg 0 x g e →
          (∑ j : Fin 1, ‖e j‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2) → f (x (Fin.last 2)) - minVal f ≤ 5 / 6) ∧
      (5 / 6 : ℝ) < (1 * 1 / Real.sqrt (1 + 1)) * ellBound 1 ((1 / 2 : ℝ) / 1) ∧
      (5 / 6 : ℝ) < lowerMatrixBound 1 1 (1 / 2) 1 := by
  let step1d : ℝ → ℝ := fun v ↦ if v = 0 then 0 else ((1 / 3 : ℝ) / |v|) * v
  let alg : FirstOrderAlg ℝ 1 :=
    ⟨fun _ x₀ gHist ↦ x₀ - step1d (gHist 0), fun x₀ gTilde ↦ x₀ - step1d (gTilde 0)⟩
  have hstep_abs : ∀ v : ℝ, |step1d v| ≤ 1 / 3 := fun v ↦ by
    dsimp [step1d]; split_ifs with hv
    · norm_num
    · rw [abs_mul, abs_of_pos (div_pos (by norm_num) (abs_pos.mpr hv)),
        div_mul_cancel₀ _ (abs_ne_zero.mpr hv)]
  have hcone : alg.IsConeCondition := by
    rw [FirstOrderAlg.isConeCondition_iff]; intro x₀ gTilde
    let α : ℝ≥0 := ⟨(1 / 3 : ℝ) / |gTilde 0|, by positivity⟩
    have hsmul : (α : ℝ) • gTilde 0 = step1d (gTilde 0) := by
      change ((1 / 3 : ℝ) / |gTilde 0|) * gTilde 0 =
        if gTilde 0 = 0 then 0 else ((1 / 3 : ℝ) / |gTilde 0|) * gTilde 0
      split_ifs with h0 <;> [simp [h0]; rfl]
    refine ⟨fun k ↦ ?_, ?_⟩
    · rw [FirstOrderAlg.iterates_castSucc_succ]; dsimp [alg]; rw [sub_sub_cancel, ← hsmul]
      exact Submodule.smul_mem _ α (Submodule.subset_span ⟨0, rfl⟩)
    · rw [FirstOrderAlg.iterates_last]; dsimp [alg]; rw [sub_sub_cancel, ← hsmul]
      exact Submodule.smul_mem _ α (Submodule.subset_span ⟨0, rfl⟩)
  have hub : ∀ (f : ℝ → ℝ) (x g : Fin 3 → ℝ) (e : Fin 1 → ℝ),
      f ∈ problemClass 1 1 (0 : ℝ) → IsFirstOrderAlgTraj f alg 0 x g e →
        (∑ j : Fin 1, ‖e j‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2) → f (x (Fin.last 2)) - minVal f ≤ 5 / 6 := by
    intro f x g e hf htraj hbud
    obtain ⟨_, _, _, xStar, hmin, hxStar_norm⟩ := mem_problemClass_iff.mp hf
    have hmin_eq : minVal f = f xStar := minVal_eq_of_isMinOn hmin
    have hxStar : |xStar| ≤ 1 := by simpa [Real.norm_eq_abs] using hxStar_norm
    have he0 : |e 0| ≤ 1 / 2 := by
      rw [Fin.sum_univ_one, Real.norm_eq_abs] at hbud
      exact abs_le.mpr (abs_le_of_sq_le_sq' (by simpa [sq] using hbud) (by norm_num))
    have hx0 : x 0 = 0 := by rw [htraj.1, FirstOrderAlg.iterates_zero]
    have hx2 : x (Fin.last 2) = -step1d (g 0 + e 0) := by
      rw [htraj.1, FirstOrderAlg.iterates_last]; dsimp [alg]; ring
    have hg0_sub : f 0 + g 0 * xStar ≤ f xStar := by
      have hg0 := htraj.2 0; rw [hx0, Optimization.mem_hilbertSubdiff_iff] at hg0
      have h := hg0 xStar
      rwa [sub_zero, real_inner_eq_re_inner ℝ, RCLike.inner_apply, conj_trivial,
        RCLike.re_to_real, mul_comm] at h
    have hlip : ∀ u v : ℝ, f u - f v ≤ |u - v| := fun u v ↦ by
      simpa [Real.norm_eq_abs] using
        (le_abs_self _).trans (abs_sub_le_of_mem_problemClass hf u v)
    rw [hmin_eq]
    rcases le_or_gt |g 0| (1 / 2) with hg_le | hg_gt
    · have h1 : f (x (Fin.last 2)) - f 0 ≤ 1 / 3 :=
        (hlip (x (Fin.last 2)) 0).trans (by rw [sub_zero, hx2, abs_neg]; exact hstep_abs _)
      have h2 : f 0 - f xStar ≤ 1 / 2 := by
        have hmul : |(-g 0) * xStar| ≤ (1 / 2) * 1 := by
          rw [abs_mul, abs_neg]; exact mul_le_mul hg_le hxStar (abs_nonneg _) (by norm_num)
        linarith [(le_abs_self ((-g 0) * xStar)).trans hmul]
      linarith
    · have hf0 : f xStar ≤ f 0 := hmin (Set.mem_univ 0)
      have hgx_nonpos : g 0 * xStar ≤ 0 := by linarith
      obtain ⟨he_lo, he_hi⟩ := abs_le.mp he0
      obtain ⟨hx_lo, hx_hi⟩ := abs_le.mp hxStar
      rcases lt_abs.mp hg_gt with hg_pos | hg_neg
      · have hgt : 0 < g 0 + e 0 := by linarith
        have hstep_pos : step1d (g 0 + e 0) = 1 / 3 := by
          dsimp [step1d]; rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hgt.ne' h)),
            abs_of_pos hgt, div_mul_cancel₀ _ hgt.ne']
        have hx_le0 : xStar ≤ 0 := nonpos_of_mul_nonpos_right hgx_nonpos (by linarith)
        have hdist : |x (Fin.last 2) - xStar| ≤ 2 / 3 := by
          rw [hx2, hstep_pos, abs_le]; constructor <;> linarith
        linarith [hlip (x (Fin.last 2)) xStar]
      · have hlt : g 0 + e 0 < 0 := by linarith
        have hstep_neg : step1d (g 0 + e 0) = -1 / 3 := by
          dsimp [step1d]; rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hlt.ne h)),
            abs_of_neg hlt]; field_simp [hlt.ne]
        have hx_ge0 : 0 ≤ xStar := nonneg_of_mul_nonpos_right hgx_nonpos (by linarith)
        have hdist : |x (Fin.last 2) - xStar| ≤ 2 / 3 := by
          rw [hx2, hstep_neg, abs_le]; constructor <;> linarith
        linarith [hlip (x (Fin.last 2)) xStar]
  have hnu1 : nuParam 1 (1 / 2) = 1 / 2 :=
    (eq_nuParam_of_mem_Icc le_rfl ⟨by norm_num, by rw [Nat.cast_one, Real.sqrt_one]; norm_num⟩
      ⟨by norm_num, by norm_num⟩ (by simp)).symm
  have hgap : (5 / 6 : ℝ) < (1 * 1 / Real.sqrt (1 + 1)) * ellBound 1 ((1 / 2 : ℝ) / 1) := by
    rw [div_one, ellBound_def, hnu1]; push_cast
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, div_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have hmat : (5 / 6 : ℝ) < lowerMatrixBound 1 1 (1 / 2) 1 := by
    have hle := ellBound_le_lowerMatrixBound (N := 1) le_rfl (R := 1) zero_le_one (L := 1)
      zero_lt_one (γ := 1 / 2) (by norm_num) (by rw [Nat.cast_one, Real.sqrt_one]; norm_num)
    rw [Nat.cast_one] at hle
    exact hgap.trans_le hle
  exact ⟨alg, hcone, hub, hgap, hmat⟩

end Counterexample1D


end Papers.arxiv_2510_03072
