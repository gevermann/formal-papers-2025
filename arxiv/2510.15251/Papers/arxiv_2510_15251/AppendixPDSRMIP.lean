module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingrui Zhuang, Lin Cheng, Ning Qi, Mads R.
   Almassalkhi, Feng Liu, "An Iterative Problem-Driven Scenario Reduction Framework for
   Stochastic Optimization with Conditional Value-at-Risk", arXiv:2510.15251,
   https://arxiv.org/abs/2510.15251. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15251.AppendixPDSR

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Appendix A (Part 2): PDSR MIP Formulation and Clustering Algorithm

Formalizes Appendix A-B (the PDSR mixed-integer program `\eqref{eq:full_model}`, Eqs. (20a)--(20o),
its feasibility equivalence and soundness, and counterexamples to the literal printed VaR
constraints (20g), (20k)--(20n)) and Appendix A-C (Algorithm 2 `\label{algo:PDSR}`: PDSR projection
and clustering) of Zhuang, Cheng, Qi, Almassalkhi, and Liu (arXiv:2510.15251), all proved under
standard Lean axioms.

## Main declarations

- **PDSR MIP formulation**: `pdsrMipObj`, `RepairedPDSRMIPFeasible`,
  `pdsrPddBound_le_pdsrMipObj_of_feasible_for`, `pdsrPddBound_le_pdsrMipObj_of_feasible`,
  `exists_repairedPDSRMIPFeasible_of_partition`, `repairedPDSRMIPFeasible_iff_partition`,
  `pdsrMip_optimal_bound`, `pdsrMip_soundness`.
- **Printed MIP errata witnesses**: `PrintedPDSRMIPFeasible`,
  `printedPDSRMIPFeasible_infeasible_witness`, `printedPDSRMIPFeasible_wrong_var_witness`.
- **Algorithm 2 (PDSR)**: `pdsrMatrix`, `pdsrSymPDDMatrix`, `pdsrSymPDDMatrix_eq_pdd`,
  `IsPDSRSolution`, `IsPDSRSolution.optimalityGap_le`,
  `IsPDSRSolution.optimalityGap_le_pdd_of_partition`, `exists_isPDSRSolution_fin4_witness`.

## Source correspondence & errata

Corresponds to compiled sections of `pscc2026.tex`: Appendix A-B
(Eqs. (20a)--(20o)) and Appendix A-C (Algorithm 2 `\label{algo:PDSR}`, referenced as "Algorithm 1"
on line 1418).
- **MIP (20g), (20k)--(20n)**: literal printed constraints lack prefix ordering on `g_i, h_j`,
  include `m_j \le g_j` inside `\sum g_i \gamma_i \le \alpha`, and multiply by `(u_k - h_k)` in
  `(20n)` (`printedPDSRMIPFeasible_infeasible_witness`, `printedPDSRMIPFeasible_wrong_var_witness`).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2510_15251

section PDSRMipAndAlgorithm

/-- Linear objective function of the PDSR mixed-integer program:
`∑ j, la j + ∑ j, lb j + ∑ j, lc j + t`. -/
def pdsrMipObj {N : ℕ} (la lb lc : Fin N → ℝ) (t : ℝ) : ℝ :=
  ∑ j : Fin N, la j + ∑ j : Fin N, lb j + ∑ j : Fin N, lc j + t

/-- Unfolding formula for `pdsrMipObj`. -/
lemma pdsrMipObj_def {N : ℕ} (la lb lc : Fin N → ℝ) (t : ℝ) :
    pdsrMipObj la lb lc t = ∑ j : Fin N, la j + ∑ j : Fin N, lb j + ∑ j : Fin N, lc j + t := rfl

/-- Evaluation formula for `pdsrMipObj`. -/
@[simp, grind =]
lemma pdsrMipObj_apply {N : ℕ} (la lb lc : Fin N → ℝ) (t : ℝ) :
    pdsrMipObj la lb lc t = ∑ j : Fin N, la j + ∑ j : Fin N, lb j + ∑ j : Fin N, lc j + t := rfl

/-- Repaired PDSR mixed-integer programming feasibility predicate. Defines `g` and `h` as prefix
indicators `g_i = ∑_{p ≥ i} m_p` and `h_j = u_j * ∑_{p ≥ j} n_p` and repairs the VaR crossing
constraints to strict-prefix mass `< α` with `≥ α * m_k` and `≥ α * n_k` at the crossing atom. -/
noncomputable def RepairedPDSRMIPFeasible {N : ℕ} (γ : Fin N → ℝ) (pddMat : Fin N → Fin N → ℝ)
    (α lam : ℝ) (K : ℕ) (v : Fin N → Fin N → ℝ) (u m n g h la lb lc : Fin N → ℝ) (t : ℝ) : Prop :=
  (∀ j, ∑ i, v i j * γ i * (h j + (1 + lam * (1 - α)⁻¹) * (1 - h j)) * pddMat i j ≤ la j) ∧
  (∀ j, ∑ i, v i j * γ i * (lam * (1 - α)⁻¹ * (1 - h j)) *
    ∑ p, ∑ q, m p * n q * pddMat p q ≤ lb j) ∧
  (∀ j, ∑ i, v i j * γ i * (lam * (1 - α)⁻¹ * |h j - g i|) * ∑ p, m p * pddMat i p ≤ lc j) ∧
  lam * ∑ p, ∑ q, m p * n q * pddMat p q ≤ t ∧
  (∀ i j, v i j ≤ u j) ∧ (∀ j, v j j = u j) ∧ (∀ j, n j ≤ u j) ∧
  (∀ i, g i = ∑ p, if i ≤ p then m p else 0) ∧ (∀ j, h j = u j * ∑ p, if j ≤ p then n p else 0) ∧
  (∀ i, ∑ j, v i j = 1) ∧ ∑ j, u j = (K : ℝ) ∧ ∑ j, m j = 1 ∧ ∑ j, n j = 1 ∧
  (∑ i, (g i - m i) * γ i) < α ∧ (∀ k, (∑ i, (g i - m i) * γ i) + γ k * m k ≥ α * m k) ∧
  (∑ j, (h j - n j) * ∑ i, v i j * γ i) < α ∧
  (∀ k, (∑ j, (h j - n j) * ∑ i, v i j * γ i) + n k * (∑ i, v i k * γ i) ≥ α * n k) ∧
  (∀ i j, Optimization.IsBinary (v i j)) ∧ (∀ j, Optimization.IsBinary (u j)) ∧
  (∀ j, Optimization.IsBinary (m j)) ∧ (∀ j, Optimization.IsBinary (n j)) ∧
  (∀ j, Optimization.IsBinary (h j)) ∧ (∀ i, Optimization.IsBinary (g i))

/-- Unfolding formula for `RepairedPDSRMIPFeasible`. -/
lemma repairedPDSRMIPFeasible_def {N : ℕ} (γ : Fin N → ℝ) (pddMat : Fin N → Fin N → ℝ)
    (α lam : ℝ) (K : ℕ) (v : Fin N → Fin N → ℝ) (u m n g h la lb lc : Fin N → ℝ) (t : ℝ) :
    RepairedPDSRMIPFeasible γ pddMat α lam K v u m n g h la lb lc t =
      ((∀ j, ∑ i, v i j * γ i * (h j + (1 + lam * (1 - α)⁻¹) * (1 - h j)) * pddMat i j ≤ la j) ∧
      (∀ j, ∑ i, v i j * γ i * (lam * (1 - α)⁻¹ * (1 - h j)) *
        ∑ p, ∑ q, m p * n q * pddMat p q ≤ lb j) ∧
      (∀ j, ∑ i, v i j * γ i * (lam * (1 - α)⁻¹ * |h j - g i|) * ∑ p, m p * pddMat i p ≤ lc j) ∧
      lam * ∑ p, ∑ q, m p * n q * pddMat p q ≤ t ∧
      (∀ i j, v i j ≤ u j) ∧ (∀ j, v j j = u j) ∧ (∀ j, n j ≤ u j) ∧
      (∀ i, g i = ∑ p, if i ≤ p then m p else 0) ∧
      (∀ j, h j = u j * ∑ p, if j ≤ p then n p else 0) ∧
      (∀ i, ∑ j, v i j = 1) ∧ ∑ j, u j = (K : ℝ) ∧ ∑ j, m j = 1 ∧ ∑ j, n j = 1 ∧
      (∑ i, (g i - m i) * γ i) < α ∧ (∀ k, (∑ i, (g i - m i) * γ i) + γ k * m k ≥ α * m k) ∧
      (∑ j, (h j - n j) * ∑ i, v i j * γ i) < α ∧
      (∀ k, (∑ j, (h j - n j) * ∑ i, v i j * γ i) + n k * (∑ i, v i k * γ i) ≥ α * n k) ∧
      (∀ i j, Optimization.IsBinary (v i j)) ∧ (∀ j, Optimization.IsBinary (u j)) ∧
      (∀ j, Optimization.IsBinary (m j)) ∧ (∀ j, Optimization.IsBinary (n j)) ∧
      (∀ j, Optimization.IsBinary (h j)) ∧ (∀ i, Optimization.IsBinary (g i))) := rfl

/-- Characterization of `RepairedPDSRMIPFeasible`. -/
@[grind =]
lemma repairedPDSRMIPFeasible_iff {N : ℕ} {γ : Fin N → ℝ} {pddMat : Fin N → Fin N → ℝ}
    {α lam : ℝ} {K : ℕ} {v : Fin N → Fin N → ℝ} {u m n g h la lb lc : Fin N → ℝ} {t : ℝ} :
    RepairedPDSRMIPFeasible γ pddMat α lam K v u m n g h la lb lc t ↔
      (∀ j, ∑ i, v i j * γ i * (h j + (1 + lam * (1 - α)⁻¹) * (1 - h j)) * pddMat i j ≤ la j) ∧
      (∀ j, ∑ i, v i j * γ i * (lam * (1 - α)⁻¹ * (1 - h j)) *
        ∑ p, ∑ q, m p * n q * pddMat p q ≤ lb j) ∧
      (∀ j, ∑ i, v i j * γ i * (lam * (1 - α)⁻¹ * |h j - g i|) * ∑ p, m p * pddMat i p ≤ lc j) ∧
      lam * ∑ p, ∑ q, m p * n q * pddMat p q ≤ t ∧
      (∀ i j, v i j ≤ u j) ∧ (∀ j, v j j = u j) ∧ (∀ j, n j ≤ u j) ∧
      (∀ i, g i = ∑ p, if i ≤ p then m p else 0) ∧
      (∀ j, h j = u j * ∑ p, if j ≤ p then n p else 0) ∧
      (∀ i, ∑ j, v i j = 1) ∧ ∑ j, u j = (K : ℝ) ∧ ∑ j, m j = 1 ∧ ∑ j, n j = 1 ∧
      (∑ i, (g i - m i) * γ i) < α ∧ (∀ k, (∑ i, (g i - m i) * γ i) + γ k * m k ≥ α * m k) ∧
      (∑ j, (h j - n j) * ∑ i, v i j * γ i) < α ∧
      (∀ k, (∑ j, (h j - n j) * ∑ i, v i j * γ i) + n k * (∑ i, v i k * γ i) ≥ α * n k) ∧
      (∀ i j, Optimization.IsBinary (v i j)) ∧ (∀ j, Optimization.IsBinary (u j)) ∧
      (∀ j, Optimization.IsBinary (m j)) ∧ (∀ j, Optimization.IsBinary (n j)) ∧
      (∀ j, Optimization.IsBinary (h j)) ∧ (∀ i, Optimization.IsBinary (g i)) := Iff.rfl

/-- Automatic `h j ≤ u j` inequality implied by `RepairedPDSRMIPFeasible`. -/
lemma RepairedPDSRMIPFeasible.h_le_u {N : ℕ} {γ : Fin N → ℝ} {pddMat : Fin N → Fin N → ℝ}
    {α lam : ℝ} {K : ℕ} {v : Fin N → Fin N → ℝ} {u m n g h la lb lc : Fin N → ℝ} {t : ℝ}
    (hFeas : RepairedPDSRMIPFeasible γ pddMat α lam K v u m n g h la lb lc t) (j : Fin N) :
    h j ≤ u j := by
  rcases hFeas with ⟨_, _, _, _, _, _, _, _, hh, _, _, _, hnsum, _, _, _, _, _, hu, _, hn, _, _⟩
  rw [hh j]
  have hs : ∑ p : Fin N, (if j ≤ p then n p else 0) ≤ 1 := hnsum ▸
    Finset.sum_le_sum fun p _ ↦ by split_ifs <;> [exact le_rfl; exact (hn p).nonneg]
  simpa using mul_le_mul_of_nonneg_left hs (hu j).nonneg

/-- Automatic `m j ≤ g j` inequality implied by `RepairedPDSRMIPFeasible`. -/
lemma RepairedPDSRMIPFeasible.m_le_g {N : ℕ} {γ : Fin N → ℝ} {pddMat : Fin N → Fin N → ℝ}
    {α lam : ℝ} {K : ℕ} {v : Fin N → Fin N → ℝ} {u m n g h la lb lc : Fin N → ℝ} {t : ℝ}
    (hFeas : RepairedPDSRMIPFeasible γ pddMat α lam K v u m n g h la lb lc t) (j : Fin N) :
    m j ≤ g j := by
  rcases hFeas with ⟨_, _, _, _, _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _, hm, _, _, _⟩
  simpa [hg j] using Finset.single_le_sum (f := fun p : Fin N ↦ if j ≤ p then m p else 0)
    (fun p _ ↦ by split_ifs <;> [exact (hm p).nonneg; exact le_rfl]) (Finset.mem_univ j)

/-- Automatic `n j ≤ h j` inequality implied by `RepairedPDSRMIPFeasible`. -/
lemma RepairedPDSRMIPFeasible.n_le_h {N : ℕ} {γ : Fin N → ℝ} {pddMat : Fin N → Fin N → ℝ}
    {α lam : ℝ} {K : ℕ} {v : Fin N → Fin N → ℝ} {u m n g h la lb lc : Fin N → ℝ} {t : ℝ}
    (hFeas : RepairedPDSRMIPFeasible γ pddMat α lam K v u m n g h la lb lc t) (j : Fin N) :
    n j ≤ h j := by
  rcases hFeas with ⟨_, _, _, _, _, _, hnu, _, hh, _, _, _, _, _, _, _, _, _, hu, _, hn, _, _⟩
  rw [hh j]
  rcases (Optimization.isBinary_iff (n j)).mp (hn j) with hn0 | hn1
  · rw [hn0]; exact mul_nonneg (hu j).nonneg (Finset.sum_nonneg fun p _ ↦ by
      split_ifs <;> [exact (hn p).nonneg; exact le_rfl])
  · rw [le_antisymm (hu j).le_one (hn1 ▸ hnu j), one_mul]
    simpa [hn1] using Finset.single_le_sum (f := fun p : Fin N ↦ if j ≤ p then n p else 0)
      (fun p _ ↦ by split_ifs <;> [exact (hn p).nonneg; exact le_rfl]) (Finset.mem_univ j)

private lemma binary_sum_eq_one_existsUnique {M : ℕ} {x : Fin M → ℝ}
    (hx_bin : ∀ j : Fin M, Optimization.IsBinary (x j)) (hx_sum : ∑ j : Fin M, x j = 1) :
    ∃! j₀ : Fin M, x j₀ = 1 := by
  by_contra hnone
  have hex : ∃ j₀ : Fin M, x j₀ = 1 := by
    by_contra h0; linarith [Finset.sum_eq_zero (s := Finset.univ) fun j _ ↦
      (hx_bin j).eq_zero_of_ne_one fun h1 ↦ h0 ⟨j, h1⟩]
  obtain ⟨j₀, hj₀⟩ := hex; refine hnone ⟨j₀, hj₀, fun j hj ↦ ?_⟩; by_contra hne
  have hsplit := Finset.add_sum_erase Finset.univ x (Finset.mem_univ j₀)
  have h2 := Finset.single_le_sum (fun k _ ↦ (hx_bin k).nonneg)
    (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩); linarith

private lemma binary_sum_eq_card_filter {M : ℕ} (x : Fin M → ℝ)
    (hx_bin : ∀ j : Fin M, Optimization.IsBinary (x j)) :
    ∑ j : Fin M, x j = ((Finset.univ.filter (fun j : Fin M ↦ x j = 1)).card : ℝ) := by
  classical
  have hpt : ∀ j : Fin M, x j = if x j = 1 then 1 else 0 := fun j ↦
    (Optimization.isBinary_iff (x j)).mp (hx_bin j) |>.elim (fun h0 ↦ by simp [h0])
      (fun h1 ↦ by simp [h1])
  rw [Finset.sum_congr rfl fun j _ ↦ hpt j, Finset.sum_boole]

private lemma sum_le_eq_sum_lt_add {M : ℕ} (w : Fin M → ℝ) (idx : Fin M) :
    ∑ k : Fin M, (if k ≤ idx then w k else 0) =
      (∑ k : Fin M, if k < idx then w k else 0) + w idx := by
  have hpt : ∀ k : Fin M, (if k ≤ idx then w k else 0) =
      (if k < idx then w k else 0) + (if k = idx then w idx else 0) := fun k ↦ by
    rcases lt_trichotomy k idx with hlt | rfl | hgt
    · simp [hlt, hlt.le, hlt.ne]
    · simp
    · simp [hgt.not_ge, hgt.not_gt, hgt.ne']
  rw [Finset.sum_congr rfl fun k _ ↦ hpt k, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp [Finset.mem_univ]

private lemma mip_prefix_eq {N : ℕ} {m g : Fin N → ℝ} {jStar : Fin N}
    (hm : ∀ p : Fin N, m p = if p = jStar then 1 else 0)
    (hg : ∀ i : Fin N, g i = ∑ p : Fin N, if i ≤ p then m p else 0) (i : Fin N) :
    g i = if i ≤ jStar then 1 else 0 := by
  rw [hg i]
  have hpt : ∀ p : Fin N, (if i ≤ p then m p else 0) =
      if p = jStar then (if i ≤ jStar then 1 else 0) else 0 := fun p ↦ by
    rw [hm p]; by_cases hp : p = jStar <;> simp [hp]
  rw [Finset.sum_congr rfl fun p _ ↦ hpt p, Finset.sum_ite_eq']; simp [Finset.mem_univ]

private lemma mip_h_prefix_eq {N K : ℕ} {u n h : Fin N → ℝ} {rep : Fin K → Fin N} {kStar : Fin K}
    (hrep : StrictMono rep) (hu : ∀ j : Fin N, u j = if j ∈ Set.range rep then 1 else 0)
    (hn : ∀ q : Fin N, n q = if q = rep kStar then 1 else 0)
    (hh : ∀ j : Fin N, h j = u j * ∑ p : Fin N, if j ≤ p then n p else 0) :
    (∀ j : Fin N, h j = if ∃ k ≤ kStar, rep k = j then 1 else 0) ∧
      (∀ k : Fin K, h (rep k) = if k ≤ kStar then 1 else 0) := by
  have h1 : ∀ j : Fin N, h j = if ∃ k ≤ kStar, rep k = j then 1 else 0 := fun j ↦ by
    rw [hh j, hu j, mip_prefix_eq hn (fun _ ↦ rfl) j]
    by_cases hj : j ∈ Set.range rep
    · obtain ⟨k, rfl⟩ := hj; rw [ite_eq_left_iff.mpr fun hn ↦ absurd ⟨k, rfl⟩ hn, one_mul]
      exact if_congr ⟨fun hle ↦ ⟨k, hrep.le_iff_le.mp hle, rfl⟩,
        fun ⟨k', hk', heq⟩ ↦ hrep.monotone (hrep.injective heq ▸ hk')⟩ rfl rfl
    · have hnex : ¬ ∃ k ≤ kStar, rep k = j := by rintro ⟨k, _, rfl⟩; exact hj ⟨k, rfl⟩
      simp [hj, hnex]
  exact ⟨h1, fun k ↦ (h1 (rep k)).trans (if_congr
    ⟨fun ⟨k', hk', heq⟩ ↦ hrep.injective heq ▸ hk', fun hk ↦ ⟨k, hk, rfl⟩⟩ rfl rfl)⟩

private lemma mip_sum_range_eq {N K : ℕ} {rep : Fin K → Fin N} (hrep : StrictMono rep)
    (F : Fin N → ℝ) (hF0 : ∀ j, j ∉ Set.range rep → F j = 0) :
    ∑ j : Fin N, F j = ∑ k : Fin K, F (rep k) := by
  classical
  have hfilt : ∑ j : Fin N, F j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ∈ Set.range rep), F j := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j ∈ Set.range rep <;> simp [hj, hF0]
  have himg : Finset.univ.filter (fun j : Fin N ↦ j ∈ Set.range rep) = Finset.univ.image rep := by
    ext j; simp
  rw [hfilt, himg, Finset.sum_image fun a _ b _ hab ↦ hrep.injective hab]

private lemma mip_sum_Ck {N K : ℕ} {v : Fin N → Fin N → ℝ} {C : Fin K → Finset (Fin N)}
    {rep : Fin K → Fin N} (hrep : StrictMono rep)
    (hv : ∀ i j : Fin N, v i j = if ∃ k, i ∈ C k ∧ rep k = j then 1 else 0)
    (k : Fin K) (Φ : Fin N → ℝ) :
    ∑ i : Fin N, v i (rep k) * Φ i = ∑ i ∈ C k, Φ i := by
  classical
  have hpt : ∀ i : Fin N, v i (rep k) * Φ i = if i ∈ C k then Φ i else 0 := fun i ↦ by
    rw [hv i (rep k)]; by_cases hik : i ∈ C k
    · simp [hik, show ∃ k', i ∈ C k' ∧ rep k' = rep k from ⟨k, hik, rfl⟩]
    · simp [hik, show ¬ ∃ k', i ∈ C k' ∧ rep k' = rep k from
        fun ⟨k', h1, he⟩ ↦ hik (hrep.injective he ▸ h1)]
  simp_rw [hpt, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma mip_double_sum_Ck {N K : ℕ} {v : Fin N → Fin N → ℝ} {C : Fin K → Finset (Fin N)}
    {rep : Fin K → Fin N} (hrep : StrictMono rep)
    (hv : ∀ i j : Fin N, v i j = if ∃ k, i ∈ C k ∧ rep k = j then 1 else 0)
    (Φ : Fin N → Fin N → ℝ) :
    ∑ j : Fin N, ∑ i : Fin N, v i j * Φ i j = ∑ k : Fin K, ∑ i ∈ C k, Φ i (rep k) := by
  rw [mip_sum_range_eq hrep _ fun j hj ↦ Finset.sum_eq_zero fun i _ ↦ by
    rw [hv i j, ite_eq_right_iff.mpr fun ⟨k, _, he⟩ ↦ absurd ⟨k, he⟩ hj, zero_mul]]
  exact Finset.sum_congr rfl fun k _ ↦ mip_sum_Ck hrep hv k fun i ↦ Φ i (rep k)

private lemma mip_prefix_var_iff {M : ℕ} {w : Fin M → ℝ} (hw : ∀ k, 0 ≤ w k) {α : ℝ}
    {m g : Fin M → ℝ} {idx : Fin M}
    (hm : ∀ k, m k = if k = idx then 1 else 0) (hg : ∀ k, g k = if k ≤ idx then 1 else 0) :
    (∑ k, (g k - m k) * w k < α ∧
      ∀ k, (∑ q, (g q - m q) * w q) + w k * m k ≥ α * m k) ↔ IsVaRIndex w α idx := by
  have hgm : ∀ k : Fin M, (g k - m k) * w k = if k < idx then w k else 0 := fun k ↦ by
    rw [hg k, hm k]
    rcases lt_trichotomy k idx with hlt | rfl | hgt
    · simp [hlt, hlt.le, hlt.ne]
    · simp
    · simp [hgt.not_ge, hgt.not_gt, hgt.ne']
  have hsum : ∑ k, (g k - m k) * w k = ∑ k, if k < idx then w k else 0 :=
    Finset.sum_congr rfl fun k _ ↦ hgm k
  constructor
  · rintro ⟨hlt, hge⟩; have h1 := hge idx
    rw [hsum, hm idx, ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn), mul_one, mul_one] at h1
    exact ⟨hsum ▸ hlt, by rw [sum_le_eq_sum_lt_add w idx]; linarith⟩
  · rintro ⟨hlt, hge⟩; refine ⟨hsum ▸ hlt, fun k ↦ ?_⟩; rw [hsum, hm k]
    by_cases hk : k = idx
    · subst hk; simp only [↓reduceIte, mul_one]; linarith [sum_le_eq_sum_lt_add w k]
    · simp only [hk, ↓reduceIte, mul_zero, add_zero]
      exact Finset.sum_nonneg fun q _ ↦ by split_ifs <;> [exact hw q; exact le_rfl]

private lemma mip_var_cluster_iff {N K : ℕ} {γ : Fin N → ℝ} (hγ : ∀ i, 0 ≤ γ i) {α : ℝ}
    {C : Fin K → Finset (Fin N)} {rep : Fin K → Fin N} (hrep : StrictMono rep)
    {v : Fin N → Fin N → ℝ} (hv : ∀ i j, v i j = if ∃ k, i ∈ C k ∧ rep k = j then 1 else 0)
    {n h : Fin N → ℝ} {kStar : Fin K} (hn : ∀ q, n q = if q = rep kStar then 1 else 0)
    (hh_eq : ∀ j, h j = if ∃ k ≤ kStar, rep k = j then 1 else 0)
    (hh_rep : ∀ k, h (rep k) = if k ≤ kStar then 1 else 0) :
    (∑ j, (h j - n j) * ∑ i, v i j * γ i < α ∧
      ∀ k, (∑ j, (h j - n j) * ∑ i, v i j * γ i) + n k * (∑ i, v i k * γ i) ≥ α * n k) ↔
      IsVaRIndex (reducedWeight γ C) α kStar := by
  let g' : Fin K → ℝ := fun k ↦ if k ≤ kStar then 1 else 0
  let m' : Fin K → ℝ := fun k ↦ if k = kStar then 1 else 0
  have hw_nn : ∀ k : Fin K, 0 ≤ reducedWeight γ C k := fun k ↦
    by rw [reducedWeight_apply]; exact Finset.sum_nonneg fun i _ ↦ hγ i
  have hnn : 0 ≤ ∑ q : Fin K, (g' q - m' q) * reducedWeight γ C q := Finset.sum_nonneg fun q _ ↦ by
    rcases lt_trichotomy q kStar with hq | rfl | hq
    · have hg' : g' q = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hq.le h
      have hm' : m' q = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hq.ne
      rw [hg', hm', sub_zero, one_mul]; exact hw_nn q
    · simp only [g', m', le_refl, ↓reduceIte, sub_self, zero_mul, le_refl]
    · simp only [g', m', hq.not_ge, ↓reduceIte, hq.ne', sub_self, zero_mul, le_refl]
  have hhn : ∑ j, (h j - n j) * ∑ i, v i j * γ i = ∑ k, (g' k - m' k) * reducedWeight γ C k := by
    have hzero : ∀ j, j ∉ Set.range rep → (h j - n j) * ∑ i, v i j * γ i = 0 := fun j hj ↦ by
      have h0 : h j = 0 := (hh_eq j).trans (ite_eq_right_iff.mpr fun ⟨k, _, he⟩ ↦ absurd ⟨k, he⟩ hj)
      have n0 : n j = 0 := (hn j).trans (ite_eq_right_iff.mpr fun he ↦ absurd ⟨kStar, he.symm⟩ hj)
      simp [h0, n0]
    rw [mip_sum_range_eq hrep _ hzero]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [hh_rep k, hn (rep k), mip_sum_Ck hrep hv k γ, ← reducedWeight_apply,
        if_congr hrep.injective.eq_iff rfl rfl]
  have hiff := mip_prefix_var_iff hw_nn (α := α) (m := m') (g := g') (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [hhn]; constructor
  · rintro ⟨hlt, hge⟩; have h1 := hge (rep kStar)
    rw [hn (rep kStar), ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn), one_mul, mul_one,
      mip_sum_Ck hrep hv kStar γ, ← reducedWeight_apply] at h1
    refine hiff.mp ⟨hlt, fun k ↦ ?_⟩
    by_cases hk : k = kStar
    · subst hk; simpa [m'] using h1
    · simpa [m', hk] using hnn
  · intro hkVar; obtain ⟨hlt, hge⟩ := hiff.mpr hkVar; refine ⟨hlt, fun k ↦ ?_⟩; rw [hn k]
    by_cases hk : k = rep kStar
    · subst hk; rw [ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn), one_mul, mul_one,
        mip_sum_Ck hrep hv kStar γ, ← reducedWeight_apply]; simpa [m'] using hge kStar
    · simpa [hk] using hnn

private lemma mip_pdd_sums_eq {N K : ℕ} (γ : Fin N → ℝ) (pddMat : Fin N → Fin N → ℝ) (α lam : ℝ)
    {C : Fin K → Finset (Fin N)} {rep : Fin K → Fin N} (hrep : StrictMono rep)
    {v : Fin N → Fin N → ℝ} (hv : ∀ i j, v i j = if ∃ k, i ∈ C k ∧ rep k = j then 1 else 0)
    {m g n h : Fin N → ℝ} {jStar : Fin N} {kStar : Fin K}
    (hm : ∀ p, m p = if p = jStar then 1 else 0) (hg : ∀ i, g i = if i ≤ jStar then 1 else 0)
    (hn : ∀ q, n q = if q = rep kStar then 1 else 0)
    (hh_rep : ∀ k, h (rep k) = if k ≤ kStar then 1 else 0) :
    pdsrPddBound γ C rep pddMat α lam jStar kStar =
      (∑ j, ∑ i, v i j * γ i * (h j + (1 + lam * (1 - α)⁻¹) * (1 - h j)) * pddMat i j) +
      (∑ j, ∑ i, v i j * γ i * (lam * (1 - α)⁻¹ * (1 - h j)) *
        ∑ p, ∑ q, m p * n q * pddMat p q) +
      (∑ j, ∑ i, v i j * γ i * (lam * (1 - α)⁻¹ * |h j - g i|) * ∑ p, m p * pddMat i p) +
      lam * ∑ p, ∑ q, m p * n q * pddMat p q := by
  have hmn : ∑ p, ∑ q, m p * n q * pddMat p q = pddMat jStar (rep kStar) := by
    have hq1 : ∀ p q : Fin N, m p * n q * pddMat p q =
        if q = rep kStar then m p * pddMat p (rep kStar) else 0 := fun p q ↦ by
      rw [hn q]; by_cases hq : q = rep kStar <;> simp [hq]
    have hp1 : ∀ p : Fin N, (∑ q, m p * n q * pddMat p q) =
        if p = jStar then pddMat jStar (rep kStar) else 0 := fun p ↦ by
      rw [Finset.sum_congr rfl fun q _ ↦ hq1 p q, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr fun h0 ↦ absurd (Finset.mem_univ _) h0, hm p]
      by_cases hp : p = jStar <;> simp [hp]
    rw [Finset.sum_congr rfl fun p _ ↦ hp1 p, Finset.sum_ite_eq']; simp [Finset.mem_univ]
  have hm_pdd : ∀ i, ∑ p, m p * pddMat i p = pddMat i jStar := fun i ↦ by
    have hpt : ∀ p : Fin N, m p * pddMat i p = if p = jStar then pddMat i jStar else 0 := fun p ↦ by
      rw [hm p]; by_cases hp : p = jStar <;> simp [hp]
    rw [Finset.sum_congr rfl fun p _ ↦ hpt p, Finset.sum_ite_eq']; simp [Finset.mem_univ]
  have hA : (∑ j, ∑ i, v i j * γ i * (h j + (1 + lam * (1 - α)⁻¹) * (1 - h j)) * pddMat i j) =
      ∑ k, ∑ i ∈ C k, γ i * (h (rep k) + (1 + lam * (1 - α)⁻¹) * (1 - h (rep k))) *
        pddMat i (rep k) := by
    simpa only [mul_assoc] using mip_double_sum_Ck hrep hv fun i j ↦
      γ i * (h j + (1 + lam * (1 - α)⁻¹) * (1 - h j)) * pddMat i j
  have hB : (∑ j, ∑ i, v i j * γ i * (lam * (1 - α)⁻¹ * (1 - h j)) *
        ∑ p, ∑ q, m p * n q * pddMat p q) =
      ∑ k, ∑ i ∈ C k, γ i * (lam * (1 - α)⁻¹ * (1 - h (rep k))) * pddMat jStar (rep kStar) := by
    rw [hmn]; simpa only [mul_assoc] using mip_double_sum_Ck hrep hv fun i j ↦
      γ i * (lam * (1 - α)⁻¹ * (1 - h j)) * pddMat jStar (rep kStar)
  have hC : (∑ j, ∑ i, v i j * γ i * (lam * (1 - α)⁻¹ * |h j - g i|) * ∑ p, m p * pddMat i p) =
      ∑ k, ∑ i ∈ C k, γ i * (lam * (1 - α)⁻¹ * |h (rep k) - g i|) * pddMat i jStar := by
    simp_rw [hm_pdd]; simpa only [mul_assoc] using mip_double_sum_Ck hrep hv fun i j ↦
      γ i * (lam * (1 - α)⁻¹ * |h j - g i|) * pddMat i jStar
  rw [hA, hB, hC, hmn, pdsrPddBound_apply]; simp_rw [← Finset.sum_add_distrib]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by
    rw [hh_rep k, hg i]; ring

/-- Given a repaired PDSR MIP feasible point whose `(u, v)` match a partition `(C, rep)`, extracts
the original and reduced VaR indices `(jStar, kStar)` and proves
`pdsrPddBound γ C rep pddMat α lam jStar kStar ≤ pdsrMipObj la lb lc t`. -/
theorem pdsrPddBound_le_pdsrMipObj_of_feasible_for {N K : ℕ} {γ : Fin N → ℝ}
    (hγ : ∀ i : Fin N, 0 ≤ γ i) {pddMat : Fin N → Fin N → ℝ} {α lam : ℝ}
    {v : Fin N → Fin N → ℝ} {u m n g h la lb lc : Fin N → ℝ} {t : ℝ}
    (hFeas : RepairedPDSRMIPFeasible γ pddMat α lam K v u m n g h la lb lc t)
    {C : Fin K → Finset (Fin N)} {rep : Fin K → Fin N} (hrep : StrictMono rep)
    (hu_eq : ∀ j : Fin N, u j = if j ∈ Set.range rep then 1 else 0)
    (hv_eq : ∀ i j : Fin N, v i j = if ∃ k, i ∈ C k ∧ rep k = j then 1 else 0) :
    ∃ (jStar : Fin N) (kStar : Fin K),
      IsVaRIndex γ α jStar ∧ IsVaRIndex (reducedWeight γ C) α kStar ∧
      pdsrPddBound γ C rep pddMat α lam jStar kStar ≤ pdsrMipObj la lb lc t := by
  classical
  rcases hFeas with ⟨hla, hlb, hlc, ht, _, _, hnu, hg, hh, _, _, hmsum, hnsum,
    hglt, hgge, hhlt, hnge, _, hubin, hmbin, hnbin, _, _⟩
  obtain ⟨jStar, hjStar, hjStar_uniq⟩ := binary_sum_eq_one_existsUnique hmbin hmsum
  have hm_eq : ∀ p : Fin N, m p = if p = jStar then 1 else 0 := fun p ↦ by
    by_cases hp : p = jStar
    · simp [hp, hjStar]
    · simp [hp, (hmbin p).eq_zero_of_ne_one fun h1 ↦ hp (hjStar_uniq p h1)]
  obtain ⟨jN, hjN, hjN_uniq⟩ := binary_sum_eq_one_existsUnique hnbin hnsum
  have huN : u jN = 1 := le_antisymm (hubin jN).le_one (hjN ▸ hnu jN)
  obtain ⟨kStar, rfl⟩ : jN ∈ Set.range rep := by
    have := hu_eq jN; rw [huN] at this; by_contra hnot; simp [hnot] at this
  have hn_eq : ∀ q : Fin N, n q = if q = rep kStar then 1 else 0 := fun q ↦ by
    by_cases hq : q = rep kStar
    · simp [hq, hjN]
    · simp [hq, (hnbin q).eq_zero_of_ne_one fun h1 ↦ hq (hjN_uniq q h1)]
  have hg_eq := mip_prefix_eq hm_eq hg
  obtain ⟨hh_eq, hh_rep⟩ := mip_h_prefix_eq hrep hu_eq hn_eq hh
  refine ⟨jStar, kStar, (mip_prefix_var_iff hγ hm_eq hg_eq).mp ⟨hglt, hgge⟩,
    (mip_var_cluster_iff hγ hrep hv_eq hn_eq hh_eq hh_rep).mp ⟨hhlt, hnge⟩, ?_⟩
  rw [mip_pdd_sums_eq γ pddMat α lam hrep hv_eq hm_eq hg_eq hn_eq hh_rep, pdsrMipObj_apply]
  linarith [Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hla j,
    Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hlb j,
    Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hlc j]

private lemma mip_extract_uv_partition {N K : ℕ} {v : Fin N → Fin N → ℝ} {u : Fin N → ℝ}
    (hvu : ∀ i j : Fin N, v i j ≤ u j) (hvjj : ∀ j : Fin N, v j j = u j)
    (hvsum : ∀ i : Fin N, ∑ j : Fin N, v i j = 1) (husum : ∑ j : Fin N, u j = (K : ℝ))
    (hvbin : ∀ i j : Fin N, Optimization.IsBinary (v i j))
    (hubin : ∀ j : Fin N, Optimization.IsBinary (u j)) :
    ∃ (C : Fin K → Finset (Fin N)) (rep : Fin K → Fin N),
      Optimization.IsScenarioPartition C ∧ StrictMono rep ∧ (∀ k : Fin K, rep k ∈ C k) ∧
      (∀ j : Fin N, u j = if j ∈ Set.range rep then 1 else 0) ∧
      (∀ i j : Fin N, v i j = if ∃ k, i ∈ C k ∧ rep k = j then 1 else 0) := by
  classical
  let S : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ u j = 1)
  have hcard_eq : S.card = K := Nat.cast_injective
    (by rw [← binary_sum_eq_card_filter u hubin]; exact husum)
  let rep : Fin K → Fin N := S.orderEmbOfFin hcard_eq
  have hrep_mono : StrictMono rep := (S.orderEmbOfFin hcard_eq).strictMono
  have hrep_range : Set.range rep = (S : Set (Fin N)) := Finset.range_orderEmbOfFin S hcard_eq
  have hu_eq : ∀ j : Fin N, u j = if j ∈ Set.range rep then 1 else 0 := fun j ↦ by
    by_cases hj : j ∈ Set.range rep
    · have hjS : j ∈ S := Finset.mem_coe.mp (hrep_range ▸ hj)
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hj hn]; exact (Finset.mem_filter.mp hjS).2
    · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy hj]
      exact (hubin j).eq_zero_of_ne_one fun h1 ↦
        hj (hrep_range ▸ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩))
  let C : Fin K → Finset (Fin N) := fun k ↦ Finset.univ.filter (fun i : Fin N ↦ v i (rep k) = 1)
  have hrep_mem : ∀ k : Fin K, rep k ∈ C k := fun k ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by rw [hvjj (rep k), hu_eq (rep k), ite_eq_left_iff.mpr fun hn ↦ absurd ⟨k, rfl⟩ hn]⟩
  have hC : Optimization.IsScenarioPartition C := by
    refine ⟨fun k ↦ ⟨rep k, hrep_mem k⟩, fun k₁ k₂ hne ↦ ?_, fun i ↦ ?_⟩
    · dsimp only; rw [Finset.disjoint_left]; intro i hi₁ hi₂
      obtain ⟨j₀, _, hj₀_uniq⟩ := binary_sum_eq_one_existsUnique (hvbin i) (hvsum i)
      exact hne (hrep_mono.injective ((hj₀_uniq (rep k₁) (Finset.mem_filter.mp hi₁).2).trans
        (hj₀_uniq (rep k₂) (Finset.mem_filter.mp hi₂).2).symm))
    · obtain ⟨j₀, hj₀, _⟩ := binary_sum_eq_one_existsUnique (hvbin i) (hvsum i)
      obtain ⟨k, hk⟩ : j₀ ∈ Set.range rep := hrep_range ▸ Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, le_antisymm (hubin j₀).le_one (hj₀ ▸ hvu i j₀)⟩)
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hk ▸ hj₀⟩⟩
  have hv_eq : ∀ i j : Fin N, v i j = if ∃ k, i ∈ C k ∧ rep k = j then 1 else 0 := fun i j ↦ by
    by_cases hex : ∃ k, i ∈ C k ∧ rep k = j
    · obtain ⟨k, hik, rfl⟩ := hex; rw [ite_eq_left_iff.mpr fun hn ↦ absurd ⟨k, hik, rfl⟩ hn]
      exact (Finset.mem_filter.mp hik).2
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hex]
      refine (hvbin i j).eq_zero_of_ne_one fun hv1 ↦ hex ?_
      obtain ⟨k, rfl⟩ : j ∈ Set.range rep := hrep_range ▸ Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_antisymm (hubin j).le_one (hv1 ▸ hvu i j)⟩)
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hv1⟩, rfl⟩
  exact ⟨C, rep, hC, hrep_mono, hrep_mem, hu_eq, hv_eq⟩

/-- Forward MIP extraction theorem: every feasible point of `RepairedPDSRMIPFeasible` induces a
canonical `K`-partition `(C, rep)` with sorted representatives and VaR indices `(jStar, kStar)`
satisfying `pdsrPddBound γ C rep pddMat α lam jStar kStar ≤ pdsrMipObj la lb lc t`. -/
theorem pdsrPddBound_le_pdsrMipObj_of_feasible {N K : ℕ} {γ : Fin N → ℝ}
    (hγ : ∀ i : Fin N, 0 ≤ γ i) {pddMat : Fin N → Fin N → ℝ} {α lam : ℝ}
    {v : Fin N → Fin N → ℝ} {u m n g h la lb lc : Fin N → ℝ} {t : ℝ}
    (hFeas : RepairedPDSRMIPFeasible γ pddMat α lam K v u m n g h la lb lc t) :
    ∃ (C : Fin K → Finset (Fin N)) (rep : Fin K → Fin N) (jStar : Fin N) (kStar : Fin K),
      Optimization.IsScenarioPartition C ∧ StrictMono rep ∧ (∀ k : Fin K, rep k ∈ C k) ∧
      (∀ j : Fin N, u j = if j ∈ Set.range rep then 1 else 0) ∧
      (∀ i j : Fin N, v i j = if ∃ k, i ∈ C k ∧ rep k = j then 1 else 0) ∧
      IsVaRIndex γ α jStar ∧ IsVaRIndex (reducedWeight γ C) α kStar ∧
      pdsrPddBound γ C rep pddMat α lam jStar kStar ≤ pdsrMipObj la lb lc t := by
  have hFeas' := hFeas
  rcases hFeas' with ⟨_, _, _, _, hvu, hvjj, _, _, _, hvsum, husum, _, _, _, _, _, _,
    hvbin, hubin, _, _, _, _⟩
  obtain ⟨C, rep, hC, hrep, hrep_mem, hu_eq, hv_eq⟩ :=
    mip_extract_uv_partition hvu hvjj hvsum husum hvbin hubin
  obtain ⟨jStar, kStar, hjStar, hkStar, hbound⟩ :=
    pdsrPddBound_le_pdsrMipObj_of_feasible_for hγ hFeas hrep hu_eq hv_eq
  exact ⟨C, rep, jStar, kStar, hC, hrep, hrep_mem, hu_eq, hv_eq, hjStar, hkStar, hbound⟩

/-- Tight backward MIP construction: any `K`-partition `(C, rep)` with strictly increasing
representatives and VaR indices `(jStar, kStar)` lifts to a feasible point of
`RepairedPDSRMIPFeasible` whose `u`, `v` encode `(C, rep)` and whose objective equals
`pdsrPddBound γ C rep pddMat α lam jStar kStar`. -/
theorem exists_repairedPDSRMIPFeasible_of_partition {N K : ℕ} {γ : Fin N → ℝ}
    (hγ : ProbabilityTheory.IsProbDist γ) (pddMat : Fin N → Fin N → ℝ) {α lam : ℝ}
    {C : Fin K → Finset (Fin N)} (hC : Optimization.IsScenarioPartition C)
    {rep : Fin K → Fin N} (hrep : StrictMono rep) (hrep_mem : ∀ k : Fin K, rep k ∈ C k)
    {jStar : Fin N} {kStar : Fin K}
    (hjStar : IsVaRIndex γ α jStar) (hkStar : IsVaRIndex (reducedWeight γ C) α kStar) :
    ∃ v u m n g h la lb lc t,
      RepairedPDSRMIPFeasible γ pddMat α lam K v u m n g h la lb lc t ∧
      (∀ j : Fin N, u j = if j ∈ Set.range rep then 1 else 0) ∧
      (∀ i j : Fin N, v i j = if ∃ k, i ∈ C k ∧ rep k = j then 1 else 0) ∧
      pdsrMipObj la lb lc t = pdsrPddBound γ C rep pddMat α lam jStar kStar := by
  classical
  let u : Fin N → ℝ := fun j ↦ if j ∈ Set.range rep then 1 else 0
  let v : Fin N → Fin N → ℝ := fun i j ↦ if ∃ k, i ∈ C k ∧ rep k = j then 1 else 0
  let m : Fin N → ℝ := fun j ↦ if j = jStar then 1 else 0
  let n : Fin N → ℝ := fun j ↦ if j = rep kStar then 1 else 0
  let g : Fin N → ℝ := fun i ↦ ∑ p : Fin N, if i ≤ p then m p else 0
  let h : Fin N → ℝ := fun j ↦ u j * ∑ p : Fin N, if j ≤ p then n p else 0
  let la : Fin N → ℝ := fun j ↦ ∑ i : Fin N, v i j * γ i *
    (h j + (1 + lam * (1 - α)⁻¹) * (1 - h j)) * pddMat i j
  let lb : Fin N → ℝ := fun j ↦ ∑ i : Fin N, v i j * γ i * (lam * (1 - α)⁻¹ * (1 - h j)) *
    (∑ p : Fin N, ∑ q : Fin N, m p * n q * pddMat p q)
  let lc : Fin N → ℝ := fun j ↦ ∑ i : Fin N, v i j * γ i * (lam * (1 - α)⁻¹ * |h j - g i|) *
    (∑ p : Fin N, m p * pddMat i p)
  let t : ℝ := lam * ∑ p : Fin N, ∑ q : Fin N, m p * n q * pddMat p q
  have hg_eq := mip_prefix_eq (m := m) (g := g) (fun _ ↦ rfl) (fun _ ↦ rfl)
  obtain ⟨hh_eq, hh_rep⟩ := mip_h_prefix_eq hrep (u := u) (n := n) (h := h)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hvXi := (mip_prefix_var_iff hγ.nonneg (m := m) (g := g) (fun _ ↦ rfl) hg_eq).mpr hjStar
  have hvZeta := (mip_var_cluster_iff hγ.nonneg hrep (v := v) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    hh_eq hh_rep).mpr hkStar
  have hvu : ∀ i j : Fin N, v i j ≤ u j := fun i j ↦ by
    dsimp only [v, u]; split_ifs with h1 h2
    · exact le_rfl
    · rcases h1 with ⟨k, _, rfl⟩; exact absurd ⟨k, rfl⟩ h2
    · exact zero_le_one
    · exact le_rfl
  have hvjj : ∀ j : Fin N, v j j = u j := fun j ↦ by
    dsimp only [v, u]; by_cases hj : j ∈ Set.range rep
    · obtain ⟨k, rfl⟩ := hj
      simp [show rep k ∈ Set.range rep from ⟨k, rfl⟩,
        show ∃ k', rep k ∈ C k' ∧ rep k' = rep k from ⟨k, hrep_mem k, rfl⟩]
    · have hnex : ¬ ∃ k, j ∈ C k ∧ rep k = j := by rintro ⟨k, _, rfl⟩; exact hj ⟨k, rfl⟩
      simp [hj, hnex]
  have hnu : ∀ j : Fin N, n j ≤ u j := fun j ↦ by
    dsimp only [n, u]; split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ⟨kStar, h1.symm⟩ h2
    · exact zero_le_one
    · exact le_rfl
  have hvsum : ∀ i : Fin N, ∑ j : Fin N, v i j = 1 := fun i ↦ by
    obtain ⟨k₀, hk₀⟩ := hC.exists_mem i
    have hpt : ∀ j : Fin N, v i j = if j = rep k₀ then 1 else 0 := fun j ↦ by
      dsimp only [v]; by_cases heq : j = rep k₀
      · simp [heq, show ∃ k, i ∈ C k ∧ rep k = rep k₀ from ⟨k₀, hk₀, rfl⟩]
      · have hnex : ¬ ∃ k, i ∈ C k ∧ rep k = j := by
          rintro ⟨k, hik, rfl⟩
          exact heq (congrArg rep (Classical.byContradiction fun hne ↦
            Finset.disjoint_left.mp (hC.disjoint hne) hik hk₀))
        simp [heq, hnex]
    rw [Finset.sum_congr rfl fun j _ ↦ hpt j, Finset.sum_ite_eq']; simp [Finset.mem_univ]
  have husum : ∑ j : Fin N, u j = (K : ℝ) := by
    have himg : Finset.univ.filter (fun j : Fin N ↦ j ∈ Set.range rep) = Finset.univ.image rep := by
      ext j; simp
    rw [show (∑ j : Fin N, u j) = (Finset.univ.filter (fun j : Fin N ↦ j ∈ Set.range rep)).card by
      simp [u, Finset.sum_boole], himg, Finset.card_image_of_injective _ hrep.injective,
      Finset.card_fin]
  refine ⟨v, u, m, n, g, h, la, lb, lc, t,
    ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, le_rfl, hvu, hvjj, hnu,
      fun _ ↦ rfl, fun _ ↦ rfl, hvsum, husum, by simp [m], by simp [n],
      hvXi.1, hvXi.2, hvZeta.1, hvZeta.2,
      fun _ _ ↦ Optimization.isBinary_ite _, fun _ ↦ Optimization.isBinary_ite _,
      fun _ ↦ Optimization.isBinary_ite _, fun _ ↦ Optimization.isBinary_ite _,
      fun j ↦ by rw [hh_eq j]; exact Optimization.isBinary_ite _,
      fun i ↦ by rw [hg_eq i]; exact Optimization.isBinary_ite _⟩, fun _ ↦ rfl, fun _ _ ↦ rfl, ?_⟩
  rw [pdsrMipObj_apply, mip_pdd_sums_eq γ pddMat α lam hrep (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) hg_eq (fun _ ↦ rfl) hh_rep]

/-- Exact feasibility equivalence between the repaired PDSR MIP and valid sorted `K`-partitions
`(C, rep)` equipped with original and reduced VaR crossing indices `(jStar, kStar)`. -/
theorem repairedPDSRMIPFeasible_iff_partition {N K : ℕ} {γ : Fin N → ℝ}
    (hγ : ProbabilityTheory.IsProbDist γ) (pddMat : Fin N → Fin N → ℝ) {α lam : ℝ} :
    (∃ v u m n g h la lb lc t,
      RepairedPDSRMIPFeasible γ pddMat α lam K v u m n g h la lb lc t) ↔
      ∃ (C : Fin K → Finset (Fin N)) (rep : Fin K → Fin N) (jStar : Fin N) (kStar : Fin K),
        Optimization.IsScenarioPartition C ∧ StrictMono rep ∧ (∀ k : Fin K, rep k ∈ C k) ∧
        IsVaRIndex γ α jStar ∧ IsVaRIndex (reducedWeight γ C) α kStar :=
  ⟨fun ⟨_, _, _, _, _, _, _, _, _, _, hFeas⟩ ↦
      let ⟨C, rep, jStar, kStar, hC, hrep, hmem, _, _, hj, hk, _⟩ :=
        pdsrPddBound_le_pdsrMipObj_of_feasible hγ.nonneg hFeas
      ⟨C, rep, jStar, kStar, hC, hrep, hmem, hj, hk⟩,
    fun ⟨_, _, _, _, hC, hrep, hmem, hj, hk⟩ ↦
      let ⟨v, u, m, n, g, h, la, lb, lc, t, hFeas, _, _, _⟩ :=
        exists_repairedPDSRMIPFeasible_of_partition hγ pddMat hC hrep hmem hj hk
      ⟨v, u, m, n, g, h, la, lb, lc, t, hFeas⟩⟩

/-- Global MIP optimality over sorted `K`-partitions: any feasible point of
`RepairedPDSRMIPFeasible` minimizing `pdsrMipObj` over all `RepairedPDSRMIPFeasible` points achieves
exact equality `pdsrMipObj la lb lc t = pdsrPddBound γ C rep pddMat α lam jStar kStar` on its
induced `K`-partition `(C, rep)` and minimizes `pdsrPddBound` across every valid sorted
`K`-partition `(C', rep')` with VaR crossing indices `(jStar', kStar')`. -/
theorem pdsrMip_optimal_bound {N K : ℕ} {γ : Fin N → ℝ}
    (hγ : ProbabilityTheory.IsProbDist γ) {pddMat : Fin N → Fin N → ℝ} {α lam : ℝ}
    {v : Fin N → Fin N → ℝ} {u m n g h la lb lc : Fin N → ℝ} {t : ℝ}
    (hFeas : RepairedPDSRMIPFeasible γ pddMat α lam K v u m n g h la lb lc t)
    (hMinMip : ∀ v' u' m' n' g' h' la' lb' lc' t',
      RepairedPDSRMIPFeasible γ pddMat α lam K v' u' m' n' g' h' la' lb' lc' t' →
        pdsrMipObj la lb lc t ≤ pdsrMipObj la' lb' lc' t') :
    ∃ (C : Fin K → Finset (Fin N)) (rep : Fin K → Fin N) (jStar : Fin N) (kStar : Fin K),
      Optimization.IsScenarioPartition C ∧ StrictMono rep ∧ (∀ k : Fin K, rep k ∈ C k) ∧
      (∀ j : Fin N, u j = if j ∈ Set.range rep then 1 else 0) ∧
      (∀ i j : Fin N, v i j = if ∃ k, i ∈ C k ∧ rep k = j then 1 else 0) ∧
      IsVaRIndex γ α jStar ∧ IsVaRIndex (reducedWeight γ C) α kStar ∧
      pdsrMipObj la lb lc t = pdsrPddBound γ C rep pddMat α lam jStar kStar ∧
      ∀ (C' : Fin K → Finset (Fin N)) (rep' : Fin K → Fin N) (jStar' : Fin N) (kStar' : Fin K),
        Optimization.IsScenarioPartition C' → StrictMono rep' → (∀ k : Fin K, rep' k ∈ C' k) →
        IsVaRIndex γ α jStar' → IsVaRIndex (reducedWeight γ C') α kStar' →
        pdsrMipObj la lb lc t ≤ pdsrPddBound γ C' rep' pddMat α lam jStar' kStar' := by
  obtain ⟨C, rep, jStar, kStar, hC, hrep, hmem, hu_eq, hv_eq, hj, hk, hbound⟩ :=
    pdsrPddBound_le_pdsrMipObj_of_feasible hγ.nonneg hFeas
  have hle_any : ∀ (C' : Fin K → Finset (Fin N)) (rep' : Fin K → Fin N)
      (jStar' : Fin N) (kStar' : Fin K),
      Optimization.IsScenarioPartition C' → StrictMono rep' → (∀ k : Fin K, rep' k ∈ C' k) →
      IsVaRIndex γ α jStar' → IsVaRIndex (reducedWeight γ C') α kStar' →
      pdsrMipObj la lb lc t ≤ pdsrPddBound γ C' rep' pddMat α lam jStar' kStar' := by
    intro C' rep' jStar' kStar' hC' hrep' hmem' hj' hk'
    obtain ⟨v', u', m', n', g', h', la', lb', lc', t', hFeas', _, _, hobj'⟩ :=
      exists_repairedPDSRMIPFeasible_of_partition hγ pddMat hC' hrep' hmem' hj' hk'
    exact hobj' ▸ hMinMip v' u' m' n' g' h' la' lb' lc' t' hFeas'
  exact ⟨C, rep, jStar, kStar, hC, hrep, hmem, hu_eq, hv_eq, hj, hk,
    le_antisymm (hle_any C rep jStar kStar hC hrep hmem hj hk) hbound, hle_any⟩

/-- End-to-end soundness of the repaired PDSR MIP: any feasible point produces a valid
`K`-partition `(C, rep)` whose optimality gap is bounded by `2 * hBound M * pdsrMipObj la lb lc t`
under bounded `Zset`, monotone `hBound` on `[0, ∞)` with `0 ≤ hBound M`, PDD linearization, and
comonotone sorted scenario costs. -/
theorem pdsrMip_soundness {N K : ℕ} {Z : Type*} [SeminormedAddGroup Z]
    {γ : Fin N → ℝ} (hγ : ProbabilityTheory.IsProbDist γ)
    {f : Z → Fin N → ℝ} {zStar : Fin N → Z} (hBound : ℝ → ℝ) {M α lam : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hlam : 0 ≤ lam) {Zset : Set Z}
    (hOpt : ∀ i : Fin N, zStar i ∈ Zset ∧ IsMinOn (fun z ↦ f z i) Zset (zStar i))
    (hBdd : ∀ z ∈ Zset, ‖z‖ ≤ M) (hMonoH : MonotoneOn hBound (Set.Ici 0)) (hhM : 0 ≤ hBound M)
    (hLin : ∀ z ∈ Zset, ∀ i j : Fin N, |f z i - f z j| ≤ hBound ‖z‖ * pdd f zStar i j)
    {v : Fin N → Fin N → ℝ} {u m n g h la lb lc : Fin N → ℝ} {t : ℝ}
    (hFeas : RepairedPDSRMIPFeasible γ (pdd f zStar) α lam K v u m n g h la lb lc t) :
    ∃ (C : Fin K → Finset (Fin N)) (rep : Fin K → Fin N) (jStar : Fin N) (kStar : Fin K),
      Optimization.IsScenarioPartition C ∧ StrictMono rep ∧ (∀ k : Fin K, rep k ∈ C k) ∧
      (∀ j : Fin N, u j = if j ∈ Set.range rep then 1 else 0) ∧
      (∀ i j : Fin N, v i j = if ∃ k, i ∈ C k ∧ rep k = j then 1 else 0) ∧
      IsVaRIndex γ α jStar ∧ IsVaRIndex (reducedWeight γ C) α kStar ∧
      pdsrPddBound γ C rep (pdd f zStar) α lam jStar kStar ≤ pdsrMipObj la lb lc t ∧
      (∀ zStarZeta zStarXi : Z, zStarZeta ∈ Zset → zStarXi ∈ Zset →
        IsMinOn (sbsoCVaRReduced γ C rep f α lam) Zset zStarZeta →
        Monotone (f zStarZeta) → Monotone (fun k ↦ f zStarZeta (rep k)) →
        Monotone (f zStarXi) → Monotone (fun k ↦ f zStarXi (rep k)) →
        optimalityGap γ f α lam zStarZeta zStarXi ≤ 2 * hBound M * pdsrMipObj la lb lc t) := by
  obtain ⟨C, rep, jStar, kStar, hC, hrep, hmem, hu_eq, hv_eq, hj, hk, hbound⟩ :=
    pdsrPddBound_le_pdsrMipObj_of_feasible hγ.nonneg hFeas
  exact ⟨C, rep, jStar, kStar, hC, hrep, hmem, hu_eq, hv_eq, hj, hk, hbound,
    fun zStarZeta zStarXi hZeta hXi hMinRed hmZ1 hmZ2 hmX1 hmX2 ↦
      (optimalityGap_le_pdsrPdd hγ hC rep f zStar hBound hα hlam hZeta hXi hMinRed hOpt hBdd
        hMonoH hLin hj hk hmZ1 hmZ2 hmX1 hmX2).trans
        (mul_le_mul_of_nonneg_left hbound (by linarith))⟩

/-- Literal printed PDSR MIP feasibility predicate with `h_j ≤ u_j`, `m_j ≤ g_j`, and `n_j ≤ h_j`
without prefix ordering on `g_i, h_j`, non-strict prefix mass bounds `≤ α`, and `(u_k - h_k)` in
the cluster VaR lower bound. -/
noncomputable def PrintedPDSRMIPFeasible {N : ℕ} (γ : Fin N → ℝ) (pddMat : Fin N → Fin N → ℝ)
    (α lam : ℝ) (K : ℕ) (v : Fin N → Fin N → ℝ) (u m n g h la lb lc : Fin N → ℝ) (t : ℝ) : Prop :=
  (∀ j, ∑ i, v i j * γ i * (h j + (1 + lam * (1 - α)⁻¹) * (1 - h j)) * pddMat i j ≤ la j) ∧
  (∀ j, ∑ i, v i j * γ i * (lam * (1 - α)⁻¹ * (1 - h j)) *
    ∑ p, ∑ q, m p * n q * pddMat p q ≤ lb j) ∧
  (∀ j, ∑ i, v i j * γ i * (lam * (1 - α)⁻¹ * |h j - g i|) * ∑ p, m p * pddMat i p ≤ lc j) ∧
  lam * ∑ p, ∑ q, m p * n q * pddMat p q ≤ t ∧
  (∀ i j, v i j ≤ u j) ∧ (∀ j, v j j = u j) ∧ (∀ j, n j ≤ u j) ∧
  (∀ j, h j ≤ u j) ∧ (∀ j, m j ≤ g j) ∧ (∀ j, n j ≤ h j) ∧
  (∀ i, ∑ j, v i j = 1) ∧ ∑ j, u j = (K : ℝ) ∧ ∑ j, m j = 1 ∧ ∑ j, n j = 1 ∧
  ∑ i, g i * γ i ≤ α ∧ (∀ k, (∑ i, g i * γ i) + γ k * (1 - g k) ≥ α * (1 - g k)) ∧
  ∑ j, h j * ∑ i, v i j * γ i ≤ α ∧
  (∀ k, (∑ j, h j * ∑ i, v i j * γ i) + (u k - h k) * ∑ i, v i k * γ i > α * (u k - h k)) ∧
  (∀ i j, Optimization.IsBinary (v i j)) ∧ (∀ j, Optimization.IsBinary (u j)) ∧
  (∀ j, Optimization.IsBinary (m j)) ∧ (∀ j, Optimization.IsBinary (n j)) ∧
  (∀ j, Optimization.IsBinary (h j)) ∧ (∀ i, Optimization.IsBinary (g i))

/-- Unfolding formula for `PrintedPDSRMIPFeasible`. -/
lemma printedPDSRMIPFeasible_def {N : ℕ} (γ : Fin N → ℝ) (pddMat : Fin N → Fin N → ℝ)
    (α lam : ℝ) (K : ℕ) (v : Fin N → Fin N → ℝ) (u m n g h la lb lc : Fin N → ℝ) (t : ℝ) :
    PrintedPDSRMIPFeasible γ pddMat α lam K v u m n g h la lb lc t =
      ((∀ j, ∑ i, v i j * γ i * (h j + (1 + lam * (1 - α)⁻¹) * (1 - h j)) * pddMat i j ≤ la j) ∧
      (∀ j, ∑ i, v i j * γ i * (lam * (1 - α)⁻¹ * (1 - h j)) *
        ∑ p, ∑ q, m p * n q * pddMat p q ≤ lb j) ∧
      (∀ j, ∑ i, v i j * γ i * (lam * (1 - α)⁻¹ * |h j - g i|) * ∑ p, m p * pddMat i p ≤ lc j) ∧
      lam * ∑ p, ∑ q, m p * n q * pddMat p q ≤ t ∧
      (∀ i j, v i j ≤ u j) ∧ (∀ j, v j j = u j) ∧ (∀ j, n j ≤ u j) ∧
      (∀ j, h j ≤ u j) ∧ (∀ j, m j ≤ g j) ∧ (∀ j, n j ≤ h j) ∧
      (∀ i, ∑ j, v i j = 1) ∧ ∑ j, u j = (K : ℝ) ∧ ∑ j, m j = 1 ∧ ∑ j, n j = 1 ∧
      ∑ i, g i * γ i ≤ α ∧ (∀ k, (∑ i, g i * γ i) + γ k * (1 - g k) ≥ α * (1 - g k)) ∧
      ∑ j, h j * ∑ i, v i j * γ i ≤ α ∧
      (∀ k, (∑ j, h j * ∑ i, v i j * γ i) + (u k - h k) * ∑ i, v i k * γ i > α * (u k - h k)) ∧
      (∀ i j, Optimization.IsBinary (v i j)) ∧ (∀ j, Optimization.IsBinary (u j)) ∧
      (∀ j, Optimization.IsBinary (m j)) ∧ (∀ j, Optimization.IsBinary (n j)) ∧
      (∀ j, Optimization.IsBinary (h j)) ∧ (∀ i, Optimization.IsBinary (g i))) := rfl

/-- Characterization of `PrintedPDSRMIPFeasible`. -/
@[grind =]
lemma printedPDSRMIPFeasible_iff {N : ℕ} {γ : Fin N → ℝ} {pddMat : Fin N → Fin N → ℝ}
    {α lam : ℝ} {K : ℕ} {v : Fin N → Fin N → ℝ} {u m n g h la lb lc : Fin N → ℝ} {t : ℝ} :
    PrintedPDSRMIPFeasible γ pddMat α lam K v u m n g h la lb lc t ↔
      (∀ j, ∑ i, v i j * γ i * (h j + (1 + lam * (1 - α)⁻¹) * (1 - h j)) * pddMat i j ≤ la j) ∧
      (∀ j, ∑ i, v i j * γ i * (lam * (1 - α)⁻¹ * (1 - h j)) *
        ∑ p, ∑ q, m p * n q * pddMat p q ≤ lb j) ∧
      (∀ j, ∑ i, v i j * γ i * (lam * (1 - α)⁻¹ * |h j - g i|) * ∑ p, m p * pddMat i p ≤ lc j) ∧
      lam * ∑ p, ∑ q, m p * n q * pddMat p q ≤ t ∧
      (∀ i j, v i j ≤ u j) ∧ (∀ j, v j j = u j) ∧ (∀ j, n j ≤ u j) ∧
      (∀ j, h j ≤ u j) ∧ (∀ j, m j ≤ g j) ∧ (∀ j, n j ≤ h j) ∧
      (∀ i, ∑ j, v i j = 1) ∧ ∑ j, u j = (K : ℝ) ∧ ∑ j, m j = 1 ∧ ∑ j, n j = 1 ∧
      ∑ i, g i * γ i ≤ α ∧ (∀ k, (∑ i, g i * γ i) + γ k * (1 - g k) ≥ α * (1 - g k)) ∧
      ∑ j, h j * ∑ i, v i j * γ i ≤ α ∧
      (∀ k, (∑ j, h j * ∑ i, v i j * γ i) + (u k - h k) * ∑ i, v i k * γ i > α * (u k - h k)) ∧
      (∀ i j, Optimization.IsBinary (v i j)) ∧ (∀ j, Optimization.IsBinary (u j)) ∧
      (∀ j, Optimization.IsBinary (m j)) ∧ (∀ j, Optimization.IsBinary (n j)) ∧
      (∀ j, Optimization.IsBinary (h j)) ∧ (∀ i, Optimization.IsBinary (g i)) := Iff.rfl

/-- Counterexample 1 for the literal printed MIP: for `N = 3, K = 2, γ = 1/3, α = 1/4, lam = 1`,
`PrintedPDSRMIPFeasible` is empty because `m_j ≤ g_j` forces `∑ g_i γ_i ≥ 1/3 > 1/4`, violating the
prefix mass upper bound, whereas `RepairedPDSRMIPFeasible` is inhabited. -/
theorem printedPDSRMIPFeasible_infeasible_witness :
    let γ : Fin 3 → ℝ := fun _ ↦ 1 / 3; let pddMat : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 0
    (∀ v u m n g h la lb lc t,
      ¬ PrintedPDSRMIPFeasible γ pddMat (1 / 4) 1 2 v u m n g h la lb lc t) ∧
    (∃ v u m n g h la lb lc t,
      RepairedPDSRMIPFeasible γ pddMat (1 / 4) 1 2 v u m n g h la lb lc t) := by
  intro γ pddMat
  have hγ : ProbabilityTheory.IsProbDist γ := ProbabilityTheory.isProbDist_iff.mpr
    ⟨fun _ ↦ by norm_num, by rw [Fin.sum_univ_three]; norm_num⟩
  refine ⟨fun v u m n g h la lb lc t hp ↦ ?_, ?_⟩
  · rcases hp with ⟨_, _, _, _, _, _, _, _, hmg, _, _, _, hmsum, _, hgle, _, _, _,
      _, _, hmbin, _, _, hgbin⟩
    obtain ⟨j₀, hj₀, _⟩ := binary_sum_eq_one_existsUnique hmbin hmsum
    have hg1 : g j₀ = 1 := le_antisymm (hgbin j₀).le_one (hj₀ ▸ hmg j₀)
    have hterm : g j₀ * γ j₀ ≤ ∑ i : Fin 3, g i * γ i := Finset.single_le_sum
      (fun i _ ↦ mul_nonneg (hgbin i).nonneg (by norm_num [γ])) (Finset.mem_univ j₀)
    rw [hg1] at hterm; norm_num [γ] at hterm; linarith
  · let C : Fin 2 → Finset (Fin 3) := fun k ↦ if k = 0 then {0} else {1, 2}
    let rep : Fin 2 → Fin 3 := fun k ↦ if k = 0 then 0 else 1
    have hC : Optimization.IsScenarioPartition C := by
      rw [Optimization.isScenarioPartition_iff]
      refine ⟨fun k ↦ by fin_cases k <;> simp [C],
        fun k₁ k₂ hne ↦ by fin_cases k₁ <;> fin_cases k₂ <;> simp [C] at hne ⊢,
        fun i ↦ by fin_cases i <;> [exact ⟨0, by simp [C]⟩; exact ⟨1, by simp [C]⟩;
          exact ⟨1, by simp [C]⟩]⟩
    have hw0 : reducedWeight γ C 0 = 1 / 3 := by rw [reducedWeight_apply]; simp [C, γ]
    have hw1 : reducedWeight γ C 1 = 2 / 3 := by rw [reducedWeight_apply]; simp [C, γ]; norm_num
    obtain ⟨v, u, m, n, g, h, la, lb, lc, t, hf, _, _, _⟩ :=
      exists_repairedPDSRMIPFeasible_of_partition hγ pddMat hC (rep := rep)
        (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [rep])
        (fun k ↦ by fin_cases k <;> simp [C, rep])
        (show IsVaRIndex γ (1 / 4) 0 by rw [isVaRIndex_iff, Fin.sum_univ_three]; norm_num [γ])
        (show IsVaRIndex (reducedWeight γ C) (1 / 4) 0 by
          rw [isVaRIndex_iff, Fin.sum_univ_two, Fin.sum_univ_two, hw0, hw1]; norm_num)
    exact ⟨v, u, m, n, g, h, la, lb, lc, t, hf⟩

/-- Counterexample 2 for the literal printed MIP: for `N = 3, K = 2, γ = 1/3, α = 3/4, lam = 1`,
`PrintedPDSRMIPFeasible` admits a feasible point with non-monotone `g = (1, 0, 1)` and cluster
selection `C_0 = {0, 2}` (weight `2/3`), `C_1 = {1}` (weight `1/3`) where `h = (1, 0, 0)` selects
cluster `0` (`¬ IsVaRIndex (reducedWeight γ C) (3/4) 0`, whereas `IsVaRIndex ... 1`). -/
theorem printedPDSRMIPFeasible_wrong_var_witness :
    let γ : Fin 3 → ℝ := fun _ ↦ 1 / 3; let pddMat : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 0
    let u : Fin 3 → ℝ := fun j ↦ if j = 2 then 0 else 1
    let v : Fin 3 → Fin 3 → ℝ := fun i j ↦
      if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 0) then 1 else 0
    let m : Fin 3 → ℝ := fun j ↦ if j = 0 then 1 else 0
    let g : Fin 3 → ℝ := fun i ↦ if i = 1 then 0 else 1
    let n : Fin 3 → ℝ := fun j ↦ if j = 0 then 1 else 0
    let h : Fin 3 → ℝ := fun j ↦ if j = 0 then 1 else 0
    let C : Fin 2 → Finset (Fin 3) := fun k ↦ if k = 0 then {0, 2} else {1}
    let rep : Fin 2 → Fin 3 := ![0, 1]
    PrintedPDSRMIPFeasible γ pddMat (3 / 4) 1 2 v u m n g h (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ 0) 0 ∧ g 1 < g 2 ∧ Optimization.IsScenarioPartition C ∧ StrictMono rep ∧
      (∀ k : Fin 2, rep k ∈ C k) ∧ n (rep 0) = 1 ∧ h (rep 0) = 1 ∧
      ¬ IsVaRIndex (reducedWeight γ C) (3 / 4) 0 ∧ IsVaRIndex (reducedWeight γ C) (3 / 4) 1 := by
  intro γ pddMat u v m g n h C rep
  have hC : Optimization.IsScenarioPartition C := by
    rw [Optimization.isScenarioPartition_iff]
    refine ⟨fun k ↦ by fin_cases k <;> simp [C],
      fun k₁ k₂ hne ↦ by fin_cases k₁ <;> fin_cases k₂ <;> simp [C] at hne ⊢,
      fun i ↦ by fin_cases i <;> [exact ⟨0, by simp [C]⟩; exact ⟨1, by simp [C]⟩;
        exact ⟨0, by simp [C]⟩]⟩
  have hw0 : reducedWeight γ C 0 = 2 / 3 := by rw [reducedWeight_apply]; simp [C, γ]; norm_num
  have hw1 : reducedWeight γ C 1 = 1 / 3 := by rw [reducedWeight_apply]; simp [C, γ]
  have hprint : PrintedPDSRMIPFeasible γ pddMat (3 / 4) 1 2 v u m n g h
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) 0 := by
    refine ⟨fun _ ↦ by simp [pddMat], fun _ ↦ by simp [pddMat], fun _ ↦ by simp [pddMat],
      by simp [pddMat], fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [v, u],
      fun j ↦ by fin_cases j <;> simp [v, u], fun j ↦ by fin_cases j <;> simp [n, u],
      fun j ↦ by fin_cases j <;> simp [h, u], fun j ↦ by fin_cases j <;> simp [m, g],
      fun j ↦ by fin_cases j <;> simp [n, h],
      fun i ↦ by rw [Fin.sum_univ_three]; fin_cases i <;> simp [v],
      by rw [Fin.sum_univ_three]; simp [u]; norm_num, by rw [Fin.sum_univ_three]; simp [m],
      by rw [Fin.sum_univ_three]; simp [n], by rw [Fin.sum_univ_three]; simp [g, γ]; norm_num,
      fun k ↦ by rw [Fin.sum_univ_three]; (fin_cases k <;> simp [g, γ]); norm_num,
      by rw [Fin.sum_univ_three]; simp only [Fin.sum_univ_three, h, v, γ]; norm_num,
      fun k ↦ by rw [Fin.sum_univ_three]; simp only [Fin.sum_univ_three]
                 (fin_cases k <;> simp [h, u, v, γ]); norm_num,
      fun _ _ ↦ by dsimp only [v]; split_ifs <;> simp [Optimization.isBinary_iff],
      fun _ ↦ by dsimp only [u]; split_ifs <;> simp [Optimization.isBinary_iff],
      fun _ ↦ by dsimp only [m]; split_ifs <;> simp [Optimization.isBinary_iff],
      fun _ ↦ by dsimp only [n]; split_ifs <;> simp [Optimization.isBinary_iff],
      fun _ ↦ by dsimp only [h]; split_ifs <;> simp [Optimization.isBinary_iff],
      fun _ ↦ by dsimp only [g]; split_ifs <;> simp [Optimization.isBinary_iff]⟩
  refine ⟨hprint, by simp [g], hC, fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [rep],
    fun k ↦ by fin_cases k <;> simp [rep, C], by simp [n, rep], by simp [h, rep], fun h0 ↦ ?_,
    by rw [isVaRIndex_iff, Fin.sum_univ_two, Fin.sum_univ_two, hw0, hw1]; norm_num⟩
  have hge := h0.2; rw [Fin.sum_univ_two, hw0] at hge; simp at hge; norm_num at hge

/-- Projected problem-space matrix `f(z*_i, ξ_j)` computed from scenario-optimal decisions. -/
def pdsrMatrix {N : ℕ} {Z : Type*} (f : Z → Fin N → ℝ) (zStar : Fin N → Z) (i j : Fin N) : ℝ :=
  f (zStar i) j

/-- Unfolding formula for `pdsrMatrix`. -/
lemma pdsrMatrix_def {N : ℕ} {Z : Type*} (f : Z → Fin N → ℝ) (zStar : Fin N → Z)
    (i j : Fin N) : pdsrMatrix f zStar i j = f (zStar i) j := rfl

/-- Evaluation formula for `pdsrMatrix`. -/
@[simp, grind =]
lemma pdsrMatrix_apply {N : ℕ} {Z : Type*} (f : Z → Fin N → ℝ) (zStar : Fin N → Z)
    (i j : Fin N) : pdsrMatrix f zStar i j = f (zStar i) j := rfl

/-- Symmetrized PDD matrix `F̃_{ij} = f_{ij} - f_{jj} + f_{ji} - f_{ii}` constructed from
`pdsrMatrix`. -/
def pdsrSymPDDMatrix {N : ℕ} {Z : Type*} (f : Z → Fin N → ℝ) (zStar : Fin N → Z)
    (i j : Fin N) : ℝ :=
  pdsrMatrix f zStar i j - pdsrMatrix f zStar j j +
    pdsrMatrix f zStar j i - pdsrMatrix f zStar i i

/-- Unfolding formula for `pdsrSymPDDMatrix`. -/
lemma pdsrSymPDDMatrix_def {N : ℕ} {Z : Type*} (f : Z → Fin N → ℝ) (zStar : Fin N → Z)
    (i j : Fin N) : pdsrSymPDDMatrix f zStar i j =
      pdsrMatrix f zStar i j - pdsrMatrix f zStar j j +
        pdsrMatrix f zStar j i - pdsrMatrix f zStar i i := rfl

/-- Evaluation formula for `pdsrSymPDDMatrix`. -/
@[simp, grind =]
lemma pdsrSymPDDMatrix_apply {N : ℕ} {Z : Type*} (f : Z → Fin N → ℝ) (zStar : Fin N → Z)
    (i j : Fin N) : pdsrSymPDDMatrix f zStar i j =
      pdsrMatrix f zStar i j - pdsrMatrix f zStar j j +
        pdsrMatrix f zStar j i - pdsrMatrix f zStar i i := rfl

/-- Exact identification between `pdsrSymPDDMatrix f zStar i j` and `pdd f zStar i j`. -/
theorem pdsrSymPDDMatrix_eq_pdd {N : ℕ} {Z : Type*} (f : Z → Fin N → ℝ) (zStar : Fin N → Z)
    (i j : Fin N) : pdsrSymPDDMatrix f zStar i j = pdd f zStar i j := by
  rw [pdsrSymPDDMatrix_apply, pdd_apply]; simp only [pdsrMatrix_apply]; ring

/-- End-to-end solution predicate for the Problem-Driven Scenario Reduction (PDSR) procedure:
computes scenario-optimal decisions `zStar i`, solves the repaired PDSR MIP to global optimality on
`pdsrSymPDDMatrix f zStar` yielding an optimal partition `(C, rep)`, and solves the reduced and full
SBSO-CVaR problems to `zStarZeta` and `zStarXi`. -/
noncomputable def IsPDSRSolution {N K : ℕ} {Z : Type*} (γ : Fin N → ℝ) (f : Z → Fin N → ℝ)
    (α lam : ℝ) (Zset : Set Z) (zStar : Fin N → Z) (v : Fin N → Fin N → ℝ)
    (u m n g h la lb lc : Fin N → ℝ) (t : ℝ) (C : Fin K → Finset (Fin N))
    (rep : Fin K → Fin N) (zStarZeta zStarXi : Z) : Prop :=
  (∀ i : Fin N, zStar i ∈ Zset ∧ IsMinOn (fun z ↦ f z i) Zset (zStar i)) ∧
  RepairedPDSRMIPFeasible γ (pdsrSymPDDMatrix f zStar) α lam K v u m n g h la lb lc t ∧
  (∀ v' u' m' n' g' h' la' lb' lc' t',
    RepairedPDSRMIPFeasible γ (pdsrSymPDDMatrix f zStar) α lam K v' u' m' n' g' h' la' lb' lc' t' →
      pdsrMipObj la lb lc t ≤ pdsrMipObj la' lb' lc' t') ∧
  Optimization.IsScenarioPartition C ∧ StrictMono rep ∧ (∀ k : Fin K, rep k ∈ C k) ∧
  (∀ j, u j = if j ∈ Set.range rep then 1 else 0) ∧
  (∀ i j, v i j = if ∃ k, i ∈ C k ∧ rep k = j then 1 else 0) ∧
  zStarZeta ∈ Zset ∧ IsMinOn (sbsoCVaRReduced γ C rep f α lam) Zset zStarZeta ∧
  zStarXi ∈ Zset ∧ IsMinOn (sbsoCVaR γ f α lam) Zset zStarXi

/-- Unfolding formula for `IsPDSRSolution`. -/
lemma isPDSRSolution_def {N K : ℕ} {Z : Type*} (γ : Fin N → ℝ) (f : Z → Fin N → ℝ)
    (α lam : ℝ) (Zset : Set Z) (zStar : Fin N → Z) (v : Fin N → Fin N → ℝ)
    (u m n g h la lb lc : Fin N → ℝ) (t : ℝ) (C : Fin K → Finset (Fin N))
    (rep : Fin K → Fin N) (zStarZeta zStarXi : Z) :
    IsPDSRSolution γ f α lam Zset zStar v u m n g h la lb lc t C rep zStarZeta zStarXi =
      ((∀ i : Fin N, zStar i ∈ Zset ∧ IsMinOn (fun z ↦ f z i) Zset (zStar i)) ∧
      RepairedPDSRMIPFeasible γ (pdsrSymPDDMatrix f zStar) α lam K v u m n g h la lb lc t ∧
      (∀ v' u' m' n' g' h' la' lb' lc' t',
        RepairedPDSRMIPFeasible γ (pdsrSymPDDMatrix f zStar) α lam K
            v' u' m' n' g' h' la' lb' lc' t' →
          pdsrMipObj la lb lc t ≤ pdsrMipObj la' lb' lc' t') ∧
      Optimization.IsScenarioPartition C ∧ StrictMono rep ∧ (∀ k : Fin K, rep k ∈ C k) ∧
      (∀ j, u j = if j ∈ Set.range rep then 1 else 0) ∧
      (∀ i j, v i j = if ∃ k, i ∈ C k ∧ rep k = j then 1 else 0) ∧
      zStarZeta ∈ Zset ∧ IsMinOn (sbsoCVaRReduced γ C rep f α lam) Zset zStarZeta ∧
      zStarXi ∈ Zset ∧ IsMinOn (sbsoCVaR γ f α lam) Zset zStarXi) := rfl

/-- Characterization of `IsPDSRSolution`. -/
@[grind =]
lemma isPDSRSolution_iff {N K : ℕ} {Z : Type*} {γ : Fin N → ℝ} {f : Z → Fin N → ℝ}
    {α lam : ℝ} {Zset : Set Z} {zStar : Fin N → Z} {v : Fin N → Fin N → ℝ}
    {u m n g h la lb lc : Fin N → ℝ} {t : ℝ} {C : Fin K → Finset (Fin N)}
    {rep : Fin K → Fin N} {zStarZeta zStarXi : Z} :
    IsPDSRSolution γ f α lam Zset zStar v u m n g h la lb lc t C rep zStarZeta zStarXi ↔
      (∀ i : Fin N, zStar i ∈ Zset ∧ IsMinOn (fun z ↦ f z i) Zset (zStar i)) ∧
      RepairedPDSRMIPFeasible γ (pdsrSymPDDMatrix f zStar) α lam K v u m n g h la lb lc t ∧
      (∀ v' u' m' n' g' h' la' lb' lc' t',
        RepairedPDSRMIPFeasible γ (pdsrSymPDDMatrix f zStar) α lam K
            v' u' m' n' g' h' la' lb' lc' t' →
          pdsrMipObj la lb lc t ≤ pdsrMipObj la' lb' lc' t') ∧
      Optimization.IsScenarioPartition C ∧ StrictMono rep ∧ (∀ k : Fin K, rep k ∈ C k) ∧
      (∀ j, u j = if j ∈ Set.range rep then 1 else 0) ∧
      (∀ i j, v i j = if ∃ k, i ∈ C k ∧ rep k = j then 1 else 0) ∧
      zStarZeta ∈ Zset ∧ IsMinOn (sbsoCVaRReduced γ C rep f α lam) Zset zStarZeta ∧
      zStarXi ∈ Zset ∧ IsMinOn (sbsoCVaR γ f α lam) Zset zStarXi := Iff.rfl

/-- Optimality gap upper bound for any PDSR algorithm output `IsPDSRSolution` under bounded `Zset`,
monotone `hBound` on `[0, ∞)` with `0 ≤ hBound M`, PDD linearization, and comonotone sorted
scenario costs. -/
theorem IsPDSRSolution.optimalityGap_le {N K : ℕ} {Z : Type*} [SeminormedAddGroup Z]
    {γ : Fin N → ℝ} (hγ : ProbabilityTheory.IsProbDist γ)
    {f : Z → Fin N → ℝ} {α lam : ℝ} {Zset : Set Z} {zStar : Fin N → Z}
    {v : Fin N → Fin N → ℝ} {u m n g h la lb lc : Fin N → ℝ} {t : ℝ}
    {C : Fin K → Finset (Fin N)} {rep : Fin K → Fin N} {zStarZeta zStarXi : Z}
    (hSol : IsPDSRSolution γ f α lam Zset zStar v u m n g h la lb lc t C rep zStarZeta zStarXi)
    (hBound : ℝ → ℝ) {M : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hlam : 0 ≤ lam)
    (hBdd : ∀ z ∈ Zset, ‖z‖ ≤ M) (hMonoH : MonotoneOn hBound (Set.Ici 0)) (hhM : 0 ≤ hBound M)
    (hLin : ∀ z ∈ Zset, ∀ i j : Fin N, |f z i - f z j| ≤ hBound ‖z‖ * pdd f zStar i j)
    (hmonoZeta1 : Monotone (f zStarZeta)) (hmonoZeta2 : Monotone (fun k ↦ f zStarZeta (rep k)))
    (hmonoXi1 : Monotone (f zStarXi)) (hmonoXi2 : Monotone (fun k ↦ f zStarXi (rep k))) :
    optimalityGap γ f α lam zStarZeta zStarXi ≤ 2 * hBound M * pdsrMipObj la lb lc t := by
  rcases hSol with ⟨hOpt, hFeas, _, hC, hrep, _, hu_eq, hv_eq, hZeta, hMinRed, hXi, _⟩
  have hmat : pdsrSymPDDMatrix f zStar = pdd f zStar := by
    ext i j; exact pdsrSymPDDMatrix_eq_pdd f zStar i j
  rw [hmat] at hFeas
  obtain ⟨jStar, kStar, hj, hk, hbound⟩ :=
    pdsrPddBound_le_pdsrMipObj_of_feasible_for hγ.nonneg hFeas hrep hu_eq hv_eq
  exact (optimalityGap_le_pdsrPdd hγ hC rep f zStar hBound hα hlam hZeta hXi hMinRed hOpt hBdd
    hMonoH hLin hj hk hmonoZeta1 hmonoZeta2 hmonoXi1 hmonoXi2).trans
    (mul_le_mul_of_nonneg_left hbound (by linarith))

/-- Partition-universal optimality gap bound for `IsPDSRSolution`: because Step 2 minimizes the
repaired PDSR MIP globally, the resulting optimality gap is bounded by
`2 * hBound M * pdsrPddBound γ C' rep' (pdd f zStar) α lam jStar' kStar'` for every valid sorted
`K`-partition `(C', rep')` and VaR crossing indices `(jStar', kStar')`. -/
theorem IsPDSRSolution.optimalityGap_le_pdd_of_partition {N K : ℕ} {Z : Type*}
    [SeminormedAddGroup Z] {γ : Fin N → ℝ} (hγ : ProbabilityTheory.IsProbDist γ)
    {f : Z → Fin N → ℝ} {α lam : ℝ} {Zset : Set Z} {zStar : Fin N → Z}
    {v : Fin N → Fin N → ℝ} {u m n g h la lb lc : Fin N → ℝ} {t : ℝ}
    {C : Fin K → Finset (Fin N)} {rep : Fin K → Fin N} {zStarZeta zStarXi : Z}
    (hSol : IsPDSRSolution γ f α lam Zset zStar v u m n g h la lb lc t C rep zStarZeta zStarXi)
    (hBound : ℝ → ℝ) {M : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hlam : 0 ≤ lam)
    (hBdd : ∀ z ∈ Zset, ‖z‖ ≤ M) (hMonoH : MonotoneOn hBound (Set.Ici 0)) (hhM : 0 ≤ hBound M)
    (hLin : ∀ z ∈ Zset, ∀ i j : Fin N, |f z i - f z j| ≤ hBound ‖z‖ * pdd f zStar i j)
    (hmonoZeta1 : Monotone (f zStarZeta)) (hmonoZeta2 : Monotone (fun k ↦ f zStarZeta (rep k)))
    (hmonoXi1 : Monotone (f zStarXi)) (hmonoXi2 : Monotone (fun k ↦ f zStarXi (rep k)))
    {C' : Fin K → Finset (Fin N)} {rep' : Fin K → Fin N} {jStar' : Fin N} {kStar' : Fin K}
    (hC' : Optimization.IsScenarioPartition C') (hrep' : StrictMono rep')
    (hmem' : ∀ k : Fin K, rep' k ∈ C' k) (hj' : IsVaRIndex γ α jStar')
    (hk' : IsVaRIndex (reducedWeight γ C') α kStar') :
    optimalityGap γ f α lam zStarZeta zStarXi ≤
      2 * hBound M * pdsrPddBound γ C' rep' (pdd f zStar) α lam jStar' kStar' := by
  have hog := hSol.optimalityGap_le hγ hBound hα hlam hBdd hMonoH hhM hLin
    hmonoZeta1 hmonoZeta2 hmonoXi1 hmonoXi2
  rcases hSol with ⟨_, hFeas, hMinMip, _, _, _, _, _, _, _, _, _⟩
  have hmat : pdsrSymPDDMatrix f zStar = pdd f zStar := by
    ext i j; exact pdsrSymPDDMatrix_eq_pdd f zStar i j
  rw [hmat] at hFeas hMinMip
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hle_any⟩ := pdsrMip_optimal_bound hγ hFeas hMinMip
  exact hog.trans (mul_le_mul_of_nonneg_left (hle_any C' rep' jStar' kStar' hC' hrep' hmem' hj' hk')
    (by linarith))

private lemma fin4_pdsrPddBound_ge {C' : Fin 2 → Finset (Fin 4)} {rep' : Fin 2 → Fin 4}
    {jStar' : Fin 4} {kStar' : Fin 2}
    (hC' : Optimization.IsScenarioPartition C') (hrep' : StrictMono rep')
    (hmem' : ∀ k : Fin 2, rep' k ∈ C' k)
    (hj' : IsVaRIndex (fun _ : Fin 4 ↦ (1 : ℝ) / 4) (1 / 2) jStar')
    (hk' : IsVaRIndex (reducedWeight (fun _ : Fin 4 ↦ (1 : ℝ) / 4) C') (1 / 2) kStar') :
    (2 : ℝ) / 9 ≤ pdsrPddBound (fun _ : Fin 4 ↦ (1 : ℝ) / 4) C' rep'
      (fun i j : Fin 4 ↦ 2 * ((i : ℝ) / 3 - (j : ℝ) / 3) ^ 2) (1 / 2) 1 jStar' kStar' := by
  let γ : Fin 4 → ℝ := fun _ ↦ 1 / 4
  let D : Fin 4 → Fin 4 → ℝ := fun i j ↦ 2 * ((i : ℝ) / 3 - (j : ℝ) / 3) ^ 2
  have hγ : ProbabilityTheory.IsProbDist γ := ProbabilityTheory.isProbDist_iff.mpr
    ⟨fun _ ↦ by norm_num, by rw [Fin.sum_univ_four]; norm_num⟩
  have hj1 : IsVaRIndex γ (1 / 2) 1 := by
    rw [isVaRIndex_iff, Fin.sum_univ_four, Fin.sum_univ_four]; norm_num [γ]
  have hj_eq : jStar' = 1 := (existsUnique_isVaRIndex hγ ⟨by norm_num, by norm_num⟩).unique hj' hj1
  subst hj_eq
  have hD_nn : ∀ i j : Fin 4, 0 ≤ D i j := fun i j ↦ by dsimp only [D]; positivity
  have hD_ge : ∀ i j : Fin 4, i ≠ j → (2 : ℝ) / 9 ≤ D i j := fun i j hij ↦ by
    have h1 : (1 : ℝ) ≤ ((i : ℝ) - (j : ℝ)) ^ 2 := by
      rcases lt_or_gt_of_ne (fun h ↦ hij (Fin.ext h)) with hlt | hgt
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
        nlinarith
      · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hgt
        nlinarith
    have heq : D i j = 2 * ((i : ℝ) - j) ^ 2 / 9 := by dsimp only [D]; ring
    linarith
  let term : Fin 2 → Fin 4 → ℝ := fun k i ↦
    let g : ℝ := if i ≤ (1 : Fin 4) then 1 else 0
    let h : ℝ := if k ≤ kStar' then 1 else 0
    γ i * ((h + (1 + 1 * (1 - (1 / 2 : ℝ))⁻¹) * (1 - h)) * D i (rep' k) +
      1 * (1 - (1 / 2 : ℝ))⁻¹ * (1 - h) * D 1 (rep' kStar') +
      1 * (1 - (1 / 2 : ℝ))⁻¹ * |h - g| * D i 1)
  have hterm_nn : ∀ k i, 0 ≤ term k i := fun k i ↦ by
    dsimp only [term, γ]
    refine mul_nonneg (by norm_num) (add_nonneg (add_nonneg ?_ ?_) ?_)
    · exact mul_nonneg (by split_ifs <;> norm_num) (hD_nn _ _)
    · exact mul_nonneg (by split_ifs <;> norm_num) (hD_nn _ _)
    · exact mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (hD_nn _ _)
  have hsum_eq : pdsrPddBound γ C' rep' D (1 / 2) 1 1 kStar' =
      (∑ i : Fin 4, ∑ k : Fin 2, if i ∈ C' k then term k i else 0) + D 1 (rep' kStar') := by
    rw [pdsrPddBound_apply]
    have h1 : (∑ k : Fin 2, ∑ i ∈ C' k, term k i) =
        ∑ i : Fin 4, ∑ k : Fin 2, if i ∈ C' k then term k i else 0 := by
      have hk : ∀ k : Fin 2, (∑ i ∈ C' k, term k i) =
          ∑ i : Fin 4, if i ∈ C' k then term k i else 0 := fun k ↦ by
        rw [Finset.sum_ite_mem Finset.univ (C' k) (term k), Finset.univ_inter]
      simp_rw [hk]
      exact Finset.sum_comm
    have h0 : (∑ k : Fin 2, ∑ i ∈ C' k,
        γ i * (let g : ℝ := if i ≤ (1 : Fin 4) then 1 else 0
               let h : ℝ := if k ≤ kStar' then 1 else 0
               (h + (1 + 1 * (1 - (1 / 2 : ℝ))⁻¹) * (1 - h)) * D i (rep' k) +
               1 * (1 - (1 / 2 : ℝ))⁻¹ * (1 - h) * D 1 (rep' kStar') +
               1 * (1 - (1 / 2 : ℝ))⁻¹ * |h - g| * D i 1)) =
        ∑ k : Fin 2, ∑ i ∈ C' k, term k i := rfl
    rw [h0, h1, one_mul]
  let pt : Fin 4 → ℝ := fun i ↦ ∑ k : Fin 2, if i ∈ C' k then term k i else 0
  have hpt_nn : ∀ i : Fin 4, 0 ≤ pt i := fun i ↦
    Finset.sum_nonneg fun k _ ↦ by split_ifs <;> [exact hterm_nn k i; exact le_rfl]
  by_cases hne : rep' kStar' ≠ 1
  · have hD1 := hD_ge 1 (rep' kStar') hne.symm
    have hsum_nn : 0 ≤ ∑ i : Fin 4, pt i := Finset.sum_nonneg fun i _ ↦ hpt_nn i
    change (2 : ℝ) / 9 ≤ pdsrPddBound γ C' rep' D (1 / 2) 1 1 kStar'
    rw [hsum_eq]; exact le_trans hD1 (le_add_of_nonneg_left hsum_nn)
  · push Not at hne
    rcases Fin.eq_zero_or_eq_succ kStar' with hk0 | ⟨j, rfl⟩
    · subst hk0
      have hr0_1 : rep' 0 = 1 := hne
      have hD11 : D 1 (rep' 0) = 0 := by rw [hr0_1]; dsimp only [D]; ring
      obtain ⟨k0, hk0_mem⟩ := hC'.exists_mem 0
      have ht0 : (1 : ℝ) / 18 ≤ pt 0 := by
        refine le_trans ?_ (Finset.single_le_sum
          (f := fun k : Fin 2 ↦ if (0 : Fin 4) ∈ C' k then term k 0 else 0)
          (fun k _ ↦ by split_ifs <;> [exact hterm_nn k 0; exact le_rfl]) (Finset.mem_univ k0))
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hk0_mem h]
        rcases Fin.eq_zero_or_eq_succ k0 with rfl | ⟨j, rfl⟩
        · change (1 : ℝ) / 18 ≤ term 0 0
          have h01 : D 0 1 = 2 / 9 := by dsimp only [D]; norm_num
          dsimp only [term, γ]; rw [hr0_1, h01]; norm_num
        · have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0
          change (1 : ℝ) / 18 ≤ term 1 0
          have hgt1 : (1 : Fin 4) < rep' 1 := hr0_1 ▸ hrep' (by decide)
          have hd0 : (2 : ℝ) / 9 ≤ D 0 (rep' 1) := hD_ge 0 (rep' 1) (by omega)
          have h01 : D 0 1 = 2 / 9 := by dsimp only [D]; norm_num
          have hnot10 : ¬ ((1 : Fin 2) ≤ 0) := by decide
          have h0le1 : (0 : Fin 4) ≤ 1 := by decide
          dsimp only [term, γ]
          simp only [hnot10, h0le1, ↓reduceIte, hD11, h01]
          linarith
      have hr1_ge : rep' 1 = 2 ∨ rep' 1 = 3 := by
        have hlt : rep' 0 < rep' 1 := hrep' (by decide)
        rw [hr0_1] at hlt; omega
      obtain ⟨i_other, hi_gt1, hi_ne_r1, hDi1⟩ :
          ∃ i : Fin 4, ¬ (i ≤ (1 : Fin 4)) ∧ i ≠ rep' 1 ∧ (2 : ℝ) / 9 ≤ D i 1 := by
        rcases hr1_ge with hr2 | hr3
        · refine ⟨3, by decide, by omega, hD_ge 3 1 (by decide)⟩
        · refine ⟨2, by decide, by omega, hD_ge 2 1 (by decide)⟩
      obtain ⟨ki, hki_mem⟩ := hC'.exists_mem i_other
      have hti : (1 : ℝ) / 6 ≤ pt i_other := by
        refine le_trans ?_ (Finset.single_le_sum
          (f := fun k : Fin 2 ↦ if i_other ∈ C' k then term k i_other else 0)
          (fun k _ ↦ by split_ifs <;> [exact hterm_nn k i_other; exact le_rfl])
          (Finset.mem_univ ki))
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hki_mem h]
        rcases Fin.eq_zero_or_eq_succ ki with rfl | ⟨j, rfl⟩
        · change (1 : ℝ) / 6 ≤ term 0 i_other
          have h0le0 : (0 : Fin 2) ≤ 0 := le_rfl
          have hDir0 : D i_other (rep' 0) = D i_other 1 := by rw [hr0_1]
          dsimp only [term, γ]
          simp only [h0le0, hi_gt1, ↓reduceIte, hDir0, hD11]
          norm_num; linarith [hDi1]
        · have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0
          change (1 : ℝ) / 6 ≤ term 1 i_other
          have hDi_r1 : (2 : ℝ) / 9 ≤ D i_other (rep' 1) := hD_ge i_other (rep' 1) hi_ne_r1
          have hnot10 : ¬ ((1 : Fin 2) ≤ 0) := by decide
          dsimp only [term, γ]
          simp only [hnot10, hi_gt1, ↓reduceIte, hD11]
          norm_num; linarith [hDi_r1]
      have hi_ne_0 : (0 : Fin 4) ≠ i_other := by intro h0; subst h0; exact hi_gt1 (by decide)
      have hpair_le : pt 0 + pt i_other ≤ ∑ i : Fin 4, pt i := by
        rw [← Finset.sum_pair hi_ne_0]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ hpt_nn i
      change (2 : ℝ) / 9 ≤ pdsrPddBound γ C' rep' D (1 / 2) 1 1 0
      rw [hsum_eq, hD11]
      change (2 : ℝ) / 9 ≤ (∑ i : Fin 4, pt i) + 0
      linarith
    · have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0
      have h1 : Fin.succ (0 : Fin 1) = (1 : Fin 2) := rfl
      have hr1_1 : rep' 1 = 1 := h1 ▸ hne
      have hD11 : D 1 (rep' (Fin.succ 0)) = 0 := by
        rw [h1, hr1_1]; dsimp only [D]; ring
      have hnot_mem0 : ∀ x : Fin 4, rep' 0 ≠ x → x ∉ C' 0 := fun x hxne hx0 ↦ by
        have hcard : 2 ≤ (C' 0).card := Finset.one_lt_card.mpr ⟨rep' 0, hmem' 0, x, hx0, hxne⟩
        have hw0 : (1 : ℝ) / 2 ≤ reducedWeight γ C' 0 := by
          rw [reducedWeight_apply]; dsimp only [γ]; rw [Finset.sum_const, nsmul_eq_mul]
          have hc2 : (2 : ℝ) ≤ ((C' 0).card : ℝ) := by exact_mod_cast hcard
          linarith
        have hk_lt : (∑ i : Fin 2, if i < (1 : Fin 2) then reducedWeight γ C' i else 0) < 1 / 2 :=
          (h1 ▸ hk').1
        have h01 : (0 : Fin 2) < 1 := by decide
        have h11 : ¬ ((1 : Fin 2) < 1) := by decide
        rw [Fin.sum_univ_two] at hk_lt
        simp only [h01, h11, ↓reduceIte, add_zero] at hk_lt
        linarith
      have h2_mem : (2 : Fin 4) ∈ C' 1 := by
        obtain ⟨k2, hk2⟩ := hC'.exists_mem 2
        rcases Fin.eq_zero_or_eq_succ k2 with rfl | ⟨j2, rfl⟩
        · exact absurd hk2 (hnot_mem0 2 (by have := hrep' (show (0 : Fin 2) < 1 by decide); omega))
        · have hj20 : j2 = 0 := Subsingleton.elim j2 0; subst hj20; exact hk2
      have h3_mem : (3 : Fin 4) ∈ C' 1 := by
        obtain ⟨k3, hk3⟩ := hC'.exists_mem 3
        rcases Fin.eq_zero_or_eq_succ k3 with rfl | ⟨j3, rfl⟩
        · exact absurd hk3 (hnot_mem0 3 (by have := hrep' (show (0 : Fin 2) < 1 by decide); omega))
        · have hj30 : j3 = 0 := Subsingleton.elim j3 0; subst hj30; exact hk3
      have ht2 : (1 : ℝ) / 6 ≤ pt 2 := by
        refine le_trans ?_ (Finset.single_le_sum
          (f := fun k : Fin 2 ↦ if (2 : Fin 4) ∈ C' k then term k 2 else 0)
          (fun k _ ↦ by split_ifs <;> [exact hterm_nn k 2; exact le_rfl]) (Finset.mem_univ 1))
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h2_mem h]
        change (1 : ℝ) / 6 ≤ term 1 2
        have h1le : (1 : Fin 2) ≤ Fin.succ 0 := le_rfl
        have h2not : ¬ ((2 : Fin 4) ≤ 1) := by decide
        have hD21 : D 2 1 = 2 / 9 := by dsimp only [D]; norm_num
        dsimp only [term, γ]
        simp only [h1le, h2not, ↓reduceIte, hr1_1, hD21, hD11]
        norm_num
      have ht3 : (1 : ℝ) / 6 ≤ pt 3 := by
        refine le_trans ?_ (Finset.single_le_sum
          (f := fun k : Fin 2 ↦ if (3 : Fin 4) ∈ C' k then term k 3 else 0)
          (fun k _ ↦ by split_ifs <;> [exact hterm_nn k 3; exact le_rfl]) (Finset.mem_univ 1))
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h3_mem h]
        change (1 : ℝ) / 6 ≤ term 1 3
        have h1le : (1 : Fin 2) ≤ Fin.succ 0 := le_rfl
        have h3not : ¬ ((3 : Fin 4) ≤ 1) := by decide
        have hD31 : D 3 1 = 8 / 9 := by dsimp only [D]; norm_num
        dsimp only [term, γ]
        simp only [h1le, h3not, ↓reduceIte, hr1_1, hD31, hD11]
        norm_num
      have hpair_le : pt 2 + pt 3 ≤ ∑ i : Fin 4, pt i := by
        rw [← Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ hpt_nn i
      change (2 : ℝ) / 9 ≤ pdsrPddBound γ C' rep' D (1 / 2) 1 1 (Fin.succ 0)
      rw [hsum_eq, hD11]
      change (2 : ℝ) / 9 ≤ (∑ i : Fin 4, pt i) + 0
      linarith

/-- Concrete non-vacuous `Fin 4` witness instantiating `IsPDSRSolution` (including global MIP
minimization over all `RepairedPDSRMIPFeasible` points) and every hypothesis of
`IsPDSRSolution.optimalityGap_le` simultaneously on `C = ({0, 1}, {2, 3})` with MIP-optimal
representatives `rep = ![1, 2]` (`pdsrMipObj = 2 / 9`), `zStarZeta = 7 / 12`, `zStarXi = 2 / 3`,
and `0 < optimalityGap`. -/
theorem exists_isPDSRSolution_fin4_witness :
    let γ : Fin 4 → ℝ := fun _ ↦ 1 / 4; let a : Fin 4 → ℝ := fun i ↦ (i : ℝ) / 3
    let b : Fin 4 → ℝ := fun i ↦ (i : ℝ); let f : ℝ → Fin 4 → ℝ := fun z i ↦ (z - a i) ^ 2 + b i
    let zStar : Fin 4 → ℝ := a; let rep : Fin 2 → Fin 4 := ![1, 2]
    let C : Fin 2 → Finset (Fin 4) := fun k ↦ if k = 0 then {0, 1} else {2, 3}
    let Zset : Set ℝ := Set.Icc 0 1; let hBound : ℝ → ℝ := fun r ↦ 50 * (r + 1)
    let M : ℝ := 1; let zStarZeta : ℝ := 7 / 12; let zStarXi : ℝ := 2 / 3
    ∃ v u m n g h la lb lc t,
      ProbabilityTheory.IsProbDist γ ∧
      IsPDSRSolution γ f (1 / 2) 1 Zset zStar v u m n g h la lb lc t C rep zStarZeta
        zStarXi ∧
      (∀ z ∈ Zset, ‖z‖ ≤ M) ∧ MonotoneOn hBound (Set.Ici 0) ∧ 0 ≤ hBound M ∧
      (∀ z ∈ Zset, ∀ i j : Fin 4, |f z i - f z j| ≤ hBound ‖z‖ * pdd f zStar i j) ∧
      Monotone (f zStarZeta) ∧ Monotone (fun k ↦ f zStarZeta (rep k)) ∧
      Monotone (f zStarXi) ∧ Monotone (fun k ↦ f zStarXi (rep k)) ∧
      0 < optimalityGap γ f (1 / 2) 1 zStarZeta zStarXi ∧
      pdsrMipObj la lb lc t = 2 / 9 ∧
      pdsrMipObj la lb lc t = pdsrPddBound γ C rep (pdd f zStar) (1 / 2) 1 1 0 ∧
      optimalityGap γ f (1 / 2) 1 zStarZeta zStarXi ≤ 2 * hBound M * pdsrMipObj la lb lc t := by
  intro γ a b f zStar rep C Zset hBound M zStarZeta zStarXi
  obtain ⟨hγ, hC, _, hOpt, _, hBdd, hMonoH, hLin, hComono0, hidxXi, hidxZeta, _,
    hXiMem, _, hMinXi, _, _⟩ := exists_pdd_bound_fin4_witness
  have hrep_mono : StrictMono rep := fun x y hxy ↦ by
    fin_cases x <;> fin_cases y <;> first | exact absurd hxy (by decide) | decide
  have hrep_mem : ∀ k : Fin 2, rep k ∈ C k := fun k ↦ by fin_cases k <;> simp [rep, C]
  obtain ⟨v, u, m, n, g, h, la, lb, lc, t, hFeas, hu_eq, hv_eq, hobj⟩ :=
    exists_repairedPDSRMIPFeasible_of_partition hγ (pdsrSymPDDMatrix f zStar) hC hrep_mono
      hrep_mem hidxXi hidxZeta
  have hmat_D : pdsrSymPDDMatrix f zStar =
      fun i j : Fin 4 ↦ 2 * ((i : ℝ) / 3 - (j : ℝ) / 3) ^ 2 := by
    ext i j; rw [pdsrSymPDDMatrix_eq_pdd, pdd_apply]; dsimp only [f, zStar, a]; ring
  have hmat : pdsrSymPDDMatrix f zStar = pdd f zStar := by
    ext i j; exact pdsrSymPDDMatrix_eq_pdd f zStar i j
  have hpdd_val : pdsrPddBound γ C rep (pdsrSymPDDMatrix f zStar) (1 / 2) 1 1 0 = 2 / 9 := by
    rw [hmat_D, pdsrPddBound_apply, Fin.sum_univ_two]
    have hw0 : C 0 = {0, 1} := rfl
    have hw1 : C 1 = {2, 3} := rfl
    rw [hw0, hw1, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    dsimp only [γ, rep]; norm_num
  have hobj_29 : pdsrMipObj la lb lc t = 2 / 9 := hobj.trans hpdd_val
  have hMinMip : ∀ v' u' m' n' g' h' la' lb' lc' t',
      RepairedPDSRMIPFeasible γ (pdsrSymPDDMatrix f zStar) (1 / 2) 1 2
        v' u' m' n' g' h' la' lb' lc' t' →
      pdsrMipObj la lb lc t ≤ pdsrMipObj la' lb' lc' t' := by
    intro v' u' m' n' g' h' la' lb' lc' t' hFeas'
    obtain ⟨C', rep', jStar', kStar', hC', hrep', hmem', _, _, hj', hk', hbound'⟩ :=
      pdsrPddBound_le_pdsrMipObj_of_feasible hγ.nonneg hFeas'
    rw [hobj_29]
    rw [hmat_D] at hbound'
    exact (fin4_pdsrPddBound_ge hC' hrep' hmem' hj' hk').trans hbound'
  have hMono_z : ∀ z ∈ Zset, Monotone (f z) ∧ Monotone (fun k ↦ f z (rep k)) := fun z hz ↦
    ⟨(hComono0 z hz).1, fun k₁ k₂ hk ↦ (hComono0 z hz).1 (hrep_mono.monotone hk)⟩
  have hprobZeta : ProbabilityTheory.IsProbDist (reducedWeight γ C) :=
    isProbDist_reducedWeight hγ hC
  have hw_half : ∀ k : Fin 2, reducedWeight γ C k = 1 / 2 := fun k ↦ by
    fin_cases k <;> (rw [reducedWeight_apply]; dsimp only [C, γ]; norm_num)
  have hFred_formula : ∀ z ∈ Zset,
      sbsoCVaRReduced γ C rep f (1 / 2) 1 z = 2 * (z - 7 / 12) ^ 2 + 85 / 24 := fun z hz ↦ by
    rw [sbsoCVaRReduced_apply, ← eq_finVaR_of_isVaRIndex hprobZeta ⟨by norm_num, by norm_num⟩
        (hMono_z z hz).2 hidxZeta, Fin.sum_univ_two, Fin.sum_univ_two,
      hw_half 0, hw_half 1, sub_self, max_self,
      max_eq_left (sub_nonneg.mpr ((hMono_z z hz).2 (by decide)))]
    dsimp only [f, a, b, rep]; norm_num; ring
  have hZetaMem : zStarZeta ∈ Zset := ⟨by norm_num, by norm_num⟩
  have hMinRed : IsMinOn (sbsoCVaRReduced γ C rep f (1 / 2) 1) Zset zStarZeta :=
    isMinOn_iff.mpr fun z hz ↦ by
      rw [hFred_formula z hz, hFred_formula zStarZeta hZetaMem]
      dsimp only [zStarZeta]; nlinarith [sq_nonneg (z - 7 / 12)]
  have hF_eval : ∀ z ∈ Zset,
      sbsoCVaR γ f (1 / 2) 1 z = 2 * (z - 2 / 3) ^ 2 + 38 / 9 := fun z hz ↦ by
    have hm := (hMono_z z hz).1
    rw [sbsoCVaR_apply, ← eq_finVaR_of_isVaRIndex hγ ⟨by norm_num, by norm_num⟩ hm hidxXi,
      Fin.sum_univ_four, Fin.sum_univ_four,
      max_eq_right (sub_nonpos.mpr (hm (by decide))), sub_self, max_self,
      max_eq_left (sub_nonneg.mpr (hm (by decide))), max_eq_left (sub_nonneg.mpr (hm (by decide)))]
    dsimp only [γ, f, a, b]; norm_num; ring
  have hOG_pos : 0 < optimalityGap γ f (1 / 2) 1 zStarZeta zStarXi := by
    rw [optimalityGap_apply, hF_eval zStarZeta hZetaMem, hF_eval zStarXi hXiMem]
    dsimp only [zStarZeta, zStarXi]; norm_num
  have hSol : IsPDSRSolution γ f (1 / 2) 1 Zset zStar v u m n g h la lb lc t C rep zStarZeta
      zStarXi :=
    (isPDSRSolution_iff).mpr ⟨hOpt, hFeas, hMinMip, hC, hrep_mono, hrep_mem, hu_eq, hv_eq,
      hZetaMem, hMinRed, hXiMem, hMinXi⟩
  have hhM : 0 ≤ hBound M := by dsimp only [hBound, M]; norm_num
  refine ⟨v, u, m, n, g, h, la, lb, lc, t, hγ, hSol, hBdd, hMonoH, hhM, hLin,
    (hMono_z zStarZeta hZetaMem).1, (hMono_z zStarZeta hZetaMem).2,
    (hMono_z zStarXi hXiMem).1, (hMono_z zStarXi hXiMem).2, hOG_pos, hobj_29, hmat ▸ hobj, ?_⟩
  exact hSol.optimalityGap_le hγ hBound ⟨by norm_num, by norm_num⟩ zero_le_one hBdd hMonoH hhM hLin
    (hMono_z zStarZeta hZetaMem).1 (hMono_z zStarZeta hZetaMem).2
    (hMono_z zStarXi hXiMem).1 (hMono_z zStarXi hXiMem).2

end PDSRMipAndAlgorithm

end Papers.arxiv_2510_15251
