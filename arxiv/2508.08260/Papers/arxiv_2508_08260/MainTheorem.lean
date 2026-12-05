module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Babu G. V. R., Alemayehu Negash, Meaza
   Bogale, "Common Fixed Points for Weakly Compatible Mappings via Bivariate Auxiliary
   Functions", arXiv:2508.08260, https://arxiv.org/abs/2508.08260. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_08260.Defs

import Mathlib.Topology.Order.OrderClosedExtr

/-!
# Main Common Fixed Point Theorem (`arXiv:2508.08260`, Theorem 2.1)

This module formalizes and proves Theorem 2.1 of Babu,
Negash, and Bogale (`arXiv:2508.08260`):

1. **Cauchy property of the interlaced Jungck sequence** (`jungckIterSeq_cauchySeq`): splits
   into Case (i) where $y_n = y_{n+1}$ for some $n$ (forcing eventual constancy) and Case (ii)
   where consecutive iterates are distinct (proving $d(y_n, y_{n+1})$ is nonincreasing and
   converges to $0$, then deriving Cauchyness via five-limit subsequence extraction).
2. **Coincidence extraction, weak-compatibility promotion, and common fixed-point existence**
   (`existsUnique_commonFixedPt_of_range_subset`, `main_theorem`): deduces
   $Su = Au = z = Tv = Bv$, promotes to $Az = Sz$ and $Bz = Tz$ via weak compatibility on $K$,
   establishes $Az = Bz = Sz = Tz = z$, and proves uniqueness.

## Main declarations

- `Papers.arxiv_2508_08260.jungckIterSeq_cauchySeq`.
- `Papers.arxiv_2508_08260.existsUnique_commonFixedPt_of_range_subset`.
- `Papers.arxiv_2508_08260.main_theorem`.

## Source correspondence

- `main.tex`, `\label{thm:main}` and `\label{eq:2.1}`
  (lines 201–462): `main_theorem`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2508_08260

@[expose] public section

open Filter Set
open scoped NNReal Topology

section Helpers

private lemma tendsto_two_mul : Tendsto (fun n ↦ 2 * n) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩

private lemma tendsto_two_mul_add_one : Tendsto (fun n ↦ 2 * n + 1) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩

private lemma tendsto_of_cauchySeq_subseq {X : Type*} [MetricSpace X] {y : ℕ → X}
    (hcauchy : CauchySeq y) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {z : X}
    (hz : Tendsto (fun k ↦ y (φ k)) atTop (nhds z)) : Tendsto y atTop (nhds z) := by
  rw [Metric.tendsto_atTop] at hz ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hcauchy (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hz (ε / 2) (half_pos hε)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hφ.eventually (eventually_ge_atTop N₁))
  let M := max K N₂
  refine ⟨N₁, fun n hn ↦ ?_⟩
  have h1 : dist (y n) (y (φ M)) < ε / 2 := hN₁ n hn (φ M) (hK M (le_max_left K N₂))
  have h2 : dist (y (φ M)) z < ε / 2 := hN₂ M (le_max_right K N₂)
  linarith [dist_triangle (y n) (y (φ M)) z]

private lemma nndist_zero_of_contractive_le {X : Type*} [MetricSpace X]
    {ψ : ℝ≥0 × ℝ≥0 → ℝ≥0} (hψ : IsBivariateAuxiliary ψ)
    {φ : ℝ≥0 → ℝ≥0} (hφ : IsContractiveGauge φ)
    {A B S T : X → X} {x y a b : X}
    (hle : ψ (nndist a b, nndist a b) ≤ φ (bivariateMaxTerm ψ A B S T x y))
    (hmax : bivariateMaxTerm ψ A B S T x y ≤ ψ (nndist a b, nndist a b)) :
    a = b := by
  have hle' : ψ (nndist a b, nndist a b) ≤ φ (ψ (nndist a b, nndist a b)) :=
    hle.trans (hφ.monotone hmax)
  have hzero : ψ (nndist a b, nndist a b) = 0 := hφ.eq_zero_of_le_apply hle'
  exact nndist_eq_zero.mp (hψ.fst_eq_zero_of_eq_zero hzero)

private lemma jungckIterSeq_eventually_const {X : Type*} [MetricSpace X] {K : Set X}
    {A B S T : X → X} {ψ : ℝ≥0 × ℝ≥0 → ℝ≥0} (hψ : IsBivariateAuxiliary ψ)
    {φ : ℝ≥0 → ℝ≥0} (hφ : IsContractiveGauge φ)
    (hcontr : ∀ x ∈ K, ∀ y ∈ K,
      ψ (nndist (S x) (T y), nndist (S x) (T y)) ≤ φ (bivariateMaxTerm ψ A B S T x y))
    {x y : ℕ → X} (hx_mem : ∀ n, x n ∈ K)
    (hy_even : ∀ n, y (2 * n) = T (x (2 * n)))
    (hy_even_A : ∀ n, y (2 * n) = A (x (2 * n + 1)))
    (hy_odd : ∀ n, y (2 * n + 1) = S (x (2 * n + 1)))
    (hy_odd_B : ∀ n, y (2 * n + 1) = B (x (2 * n + 2))) :
    ∀ n, y n = y (n + 1) → y (n + 1) = y (n + 2) := by
  intro n hEq
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul] at hEq ⊢
    have hAx : A (x (2 * m + 1)) = y (2 * m) := (hy_even_A m).symm
    have hSx : S (x (2 * m + 1)) = y (2 * m + 1) := (hy_odd m).symm
    have hBy : B (x (2 * m + 2)) = y (2 * m + 1) := (hy_odd_B m).symm
    have hTy : T (x (2 * m + 2)) = y (2 * m + 2) := by
      have h := (hy_even (m + 1)).symm
      rwa [show 2 * (m + 1) = 2 * m + 2 by ring] at h
    have hle := hcontr (x (2 * m + 1)) (hx_mem _) (x (2 * m + 2)) (hx_mem _)
    rw [hSx, hTy] at hle
    refine nndist_zero_of_contractive_le hψ hφ hle
      (bivariateMaxTerm_le_diag_of_le (A := A) (B := B) (S := S) (T := T) hψ ?_ ?_ ?_ ?_)
    · rw [hAx, hBy, hEq, nndist_self]; exact zero_le
    · rw [hAx, hSx, hEq, nndist_self]; exact zero_le
    · rw [hBy, hTy]
    · left; rw [hBy, hSx, nndist_self]; exact zero_le
  · have hAx : A (x (2 * m + 3)) = y (2 * m + 2) := by
      have h := (hy_even_A (m + 1)).symm
      rw [show 2 * (m + 1) = 2 * m + 2 by ring,
        show 2 * m + 2 + 1 = 2 * m + 3 by ring] at h
      exact h
    have hSx : S (x (2 * m + 3)) = y (2 * m + 3) := by
      have h := (hy_odd (m + 1)).symm
      rwa [show 2 * (m + 1) + 1 = 2 * m + 3 by ring] at h
    have hBy : B (x (2 * m + 2)) = y (2 * m + 1) := (hy_odd_B m).symm
    have hTy : T (x (2 * m + 2)) = y (2 * m + 2) := by
      have h := (hy_even (m + 1)).symm
      rwa [show 2 * (m + 1) = 2 * m + 2 by ring] at h
    have hle := hcontr (x (2 * m + 3)) (hx_mem _) (x (2 * m + 2)) (hx_mem _)
    rw [hSx, hTy] at hle
    rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring, show 2 * m + 1 + 2 = 2 * m + 3 by ring]
    refine (nndist_zero_of_contractive_le hψ hφ hle
      (bivariateMaxTerm_le_diag_of_le (A := A) (B := B) (S := S) (T := T) hψ ?_ ?_ ?_ ?_)).symm
    · rw [hAx, hBy, hEq, nndist_self]; exact zero_le
    · rw [hAx, hSx, nndist_comm]
    · rw [hBy, hTy, hEq, nndist_self]; exact zero_le
    · right; rw [hAx, hTy, nndist_self]; exact zero_le

private lemma jungckIterSeq_step_antitone {X : Type*} [MetricSpace X] {K : Set X}
    {A B S T : X → X} {ψ : ℝ≥0 × ℝ≥0 → ℝ≥0} (hψ : IsBivariateAuxiliary ψ)
    {φ : ℝ≥0 → ℝ≥0} (hφ : IsContractiveGauge φ)
    (hcontr : ∀ x ∈ K, ∀ y ∈ K,
      ψ (nndist (S x) (T y), nndist (S x) (T y)) ≤ φ (bivariateMaxTerm ψ A B S T x y))
    {x y : ℕ → X} (hx_mem : ∀ n, x n ∈ K)
    (hy_even : ∀ n, y (2 * n) = T (x (2 * n)))
    (hy_even_A : ∀ n, y (2 * n) = A (x (2 * n + 1)))
    (hy_odd : ∀ n, y (2 * n + 1) = S (x (2 * n + 1)))
    (hy_odd_B : ∀ n, y (2 * n + 1) = B (x (2 * n + 2)))
    (hne : ∀ n, y n ≠ y (n + 1)) :
    Antitone (fun n ↦ nndist (y n) (y (n + 1))) ∧
      ∀ n, ψ (nndist (y (n + 1)) (y (n + 2)), nndist (y (n + 1)) (y (n + 2))) ≤
        φ (ψ (nndist (y n) (y (n + 1)), nndist (y n) (y (n + 1)))) := by
  have hstep_all : ∀ n, nndist (y (n + 1)) (y (n + 2)) ≤ nndist (y n) (y (n + 1)) ∧
      ψ (nndist (y (n + 1)) (y (n + 2)), nndist (y (n + 1)) (y (n + 2))) ≤
        φ (ψ (nndist (y n) (y (n + 1)), nndist (y n) (y (n + 1)))) := by
    intro n
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [← two_mul]
      have hAx : A (x (2 * m + 1)) = y (2 * m) := (hy_even_A m).symm
      have hSx : S (x (2 * m + 1)) = y (2 * m + 1) := (hy_odd m).symm
      have hBy : B (x (2 * m + 2)) = y (2 * m + 1) := (hy_odd_B m).symm
      have hTy : T (x (2 * m + 2)) = y (2 * m + 2) := by
        have h := (hy_even (m + 1)).symm
        rwa [show 2 * (m + 1) = 2 * m + 2 by ring] at h
      have hle := hcontr (x (2 * m + 1)) (hx_mem _) (x (2 * m + 2)) (hx_mem _)
      rw [hSx, hTy] at hle
      have hle_step : nndist (y (2 * m + 1)) (y (2 * m + 2)) ≤
          nndist (y (2 * m)) (y (2 * m + 1)) := by
        refine le_of_not_gt fun hgt ↦ ?_
        refine hne (2 * m + 1) (nndist_zero_of_contractive_le hψ hφ hle
          (bivariateMaxTerm_le_diag_of_le (A := A) (B := B) (S := S) (T := T) hψ ?_ ?_ ?_ ?_))
        · rw [hAx, hBy]; exact hgt.le
        · rw [hAx, hSx]; exact hgt.le
        · rw [hBy, hTy]
        · left; rw [hBy, hSx, nndist_self]; exact zero_le
      have hmax0 := bivariateMaxTerm_le_diag_of_le (A := A) (B := B) (S := S) (T := T) hψ
        (δ := nndist (y (2 * m)) (y (2 * m + 1)))
        (by rw [hAx, hBy]) (by rw [hAx, hSx]) (by rw [hBy, hTy]; exact hle_step)
        (Or.inl (by rw [hBy, hSx, nndist_self]; exact zero_le))
      exact ⟨hle_step, hle.trans (hφ.monotone hmax0)⟩
    · have hAx' : A (x (2 * m + 3)) = y (2 * m + 2) := by
        have h := (hy_even_A (m + 1)).symm
        rw [show 2 * (m + 1) = 2 * m + 2 by ring,
          show 2 * m + 2 + 1 = 2 * m + 3 by ring] at h
        exact h
      have hSx' : S (x (2 * m + 3)) = y (2 * m + 3) := by
        have h := (hy_odd (m + 1)).symm
        rwa [show 2 * (m + 1) + 1 = 2 * m + 3 by ring] at h
      have hBy' : B (x (2 * m + 2)) = y (2 * m + 1) := (hy_odd_B m).symm
      have hTy' : T (x (2 * m + 2)) = y (2 * m + 2) := by
        have h := (hy_even (m + 1)).symm
        rwa [show 2 * (m + 1) = 2 * m + 2 by ring] at h
      have hle' := hcontr (x (2 * m + 3)) (hx_mem _) (x (2 * m + 2)) (hx_mem _)
      rw [hSx', hTy', nndist_comm (y (2 * m + 3)) (y (2 * m + 2))] at hle'
      rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring, show 2 * m + 1 + 2 = 2 * m + 3 by ring]
      have hle_step : nndist (y (2 * m + 2)) (y (2 * m + 3)) ≤
          nndist (y (2 * m + 1)) (y (2 * m + 2)) := by
        refine le_of_not_gt fun hgt ↦ ?_
        refine hne (2 * m + 2) (nndist_zero_of_contractive_le hψ hφ hle'
          (bivariateMaxTerm_le_diag_of_le (A := A) (B := B) (S := S) (T := T) hψ ?_ ?_ ?_ ?_))
        · rw [hAx', hBy', nndist_comm]; exact hgt.le
        · rw [hAx', hSx']
        · rw [hBy', hTy']; exact hgt.le
        · right; rw [hAx', hTy', nndist_self]; exact zero_le
      have hmax0 := bivariateMaxTerm_le_diag_of_le (A := A) (B := B) (S := S) (T := T) hψ
        (δ := nndist (y (2 * m + 1)) (y (2 * m + 2)))
        (by rw [hAx', hBy', nndist_comm]) (by rw [hAx', hSx']; exact hle_step)
        (by rw [hBy', hTy']) (Or.inr (by rw [hAx', hTy', nndist_self]; exact zero_le))
      exact ⟨hle_step, hle'.trans (hφ.monotone hmax0)⟩
  exact ⟨antitone_nat_of_succ_le fun n ↦ (hstep_all n).1, fun n ↦ (hstep_all n).2⟩

private lemma tendsto_nndist_shift {X : Type*} [PseudoMetricSpace X]
    {z : ℕ → X} {p p' q q' : ℕ → ℕ} {ε : ℝ≥0}
    (hpq : Tendsto (fun k ↦ nndist (z (p k)) (z (q k))) atTop (nhds ε))
    (hp : Tendsto (fun k ↦ nndist (z (p' k)) (z (p k))) atTop (nhds 0))
    (hq : Tendsto (fun k ↦ nndist (z (q' k)) (z (q k))) atTop (nhds 0)) :
    Tendsto (fun k ↦ nndist (z (p' k)) (z (q' k))) atTop (nhds ε) := by
  rw [← NNReal.tendsto_coe] at hpq hp hq ⊢
  simp only [coe_nndist, NNReal.coe_zero] at hpq hp hq ⊢
  have hlow : Tendsto (fun k ↦ dist (z (p k)) (z (q k)) - dist (z (p' k)) (z (p k)) -
      dist (z (q' k)) (z (q k))) atTop (nhds (ε : ℝ)) := by
    simpa using (hpq.sub hp).sub hq
  have hup : Tendsto (fun k ↦ dist (z (p k)) (z (q k)) + dist (z (p' k)) (z (p k)) +
      dist (z (q' k)) (z (q k))) atTop (nhds (ε : ℝ)) := by
    simpa using (hpq.add hp).add hq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup (fun k ↦ ?_) (fun k ↦ ?_)
  · have h1 := dist_triangle (z (p k)) (z (p' k)) (z (q' k))
    have h2 := dist_triangle (z (p k)) (z (q' k)) (z (q k))
    rw [dist_comm (z (p k)) (z (p' k))] at h1
    linarith
  · have h1 := dist_triangle (z (p' k)) (z (p k)) (z (q' k))
    have h2 := dist_triangle (z (p k)) (z (q k)) (z (q' k))
    rw [dist_comm (z (q k)) (z (q' k))] at h2
    linarith

/-- Every interlaced Jungck sequence `(y_n)` generated under the bivariate contraction
condition is Cauchy and satisfies `nndist (y n) (y (n + 1)) → 0`. -/
theorem jungckIterSeq_cauchySeq {X : Type*} [MetricSpace X] {K : Set X}
    {A B S T : X → X} {ψ : ℝ≥0 × ℝ≥0 → ℝ≥0} (hψ : IsBivariateAuxiliary ψ)
    {φ : ℝ≥0 → ℝ≥0} (hφ : IsContractiveGauge φ)
    (hcontr : ∀ x ∈ K, ∀ y ∈ K,
      ψ (nndist (S x) (T y), nndist (S x) (T y)) ≤ φ (bivariateMaxTerm ψ A B S T x y))
    {x y : ℕ → X} (hx_mem : ∀ n, x n ∈ K)
    (hy_even : ∀ n, y (2 * n) = T (x (2 * n)))
    (hy_even_A : ∀ n, y (2 * n) = A (x (2 * n + 1)))
    (hy_odd : ∀ n, y (2 * n + 1) = S (x (2 * n + 1)))
    (hy_odd_B : ∀ n, y (2 * n + 1) = B (x (2 * n + 2))) :
    CauchySeq y ∧ Tendsto (fun n ↦ nndist (y n) (y (n + 1))) atTop (nhds 0) := by
  by_cases hcoinc : ∃ n, y n = y (n + 1)
  · obtain ⟨N, hN⟩ := hcoinc
    have hstep := jungckIterSeq_eventually_const hψ hφ hcontr hx_mem hy_even hy_even_A
      hy_odd hy_odd_B
    have hconst : ∀ k, y (N + k) = y N := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        have hstepk : ∀ j, y (N + j) = y (N + j + 1) := by
          intro j
          induction j with
          | zero => exact hN
          | succ j ihj => exact hstep (N + j) ihj
        exact (hstepk k).symm.trans ih
    have hcauchy : CauchySeq y := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      obtain ⟨km, rfl⟩ := Nat.exists_eq_add_of_le hm
      obtain ⟨kn, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [hconst km, hconst kn, dist_self]
      exact hε
    have ht0 : Tendsto (fun n ↦ nndist (y n) (y (n + 1))) atTop (nhds 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      have h1 := hconst k
      have h2 := hconst (k + 1)
      rw [show N + k + 1 = N + (k + 1) by ring, h1, h2, nndist_self]
    exact ⟨hcauchy, ht0⟩
  · push Not at hcoinc
    obtain ⟨hant, hdec⟩ := jungckIterSeq_step_antitone hψ hφ hcontr hx_mem hy_even hy_even_A
      hy_odd hy_odd_B hcoinc
    let α : ℕ → ℝ≥0 := fun n ↦ nndist (y n) (y (n + 1))
    have hα_lim : Tendsto α atTop (nhds (⨅ n, α n)) :=
      tendsto_atTop_ciInf hant (OrderBot.bddBelow _)
    set α₀ : ℝ≥0 := ⨅ n, α n
    have hψ_lim : Tendsto (fun n ↦ ψ (α n, α n)) atTop (nhds (ψ (α₀, α₀))) :=
      (hψ.continuous.tendsto (α₀, α₀)).comp (hα_lim.prodMk_nhds hα_lim)
    have hφ_lim : Tendsto (fun n ↦ φ (ψ (α n, α n))) atTop (nhds (φ (ψ (α₀, α₀)))) :=
      (hφ.continuous.tendsto _).comp hψ_lim
    have hα₀_le : ψ (α₀, α₀) ≤ φ (ψ (α₀, α₀)) :=
      le_of_tendsto_of_tendsto (hψ_lim.comp (tendsto_add_atTop_nat 1)) hφ_lim
        (Eventually.of_forall hdec)
    have hα₀_zero : α₀ = 0 :=
      hψ.fst_eq_zero_of_eq_zero (hφ.eq_zero_of_le_apply hα₀_le)
    have hstep_zero : Tendsto α atTop (nhds 0) := hα₀_zero ▸ hα_lim
    have hstep_real : Tendsto (fun n ↦ dist (y n) (y (n + 1))) atTop (nhds 0) := by
      simpa [α, coe_nndist] using NNReal.tendsto_coe.mpr hstep_zero
    have heven_step : Tendsto (fun n ↦ dist (y (2 * n)) (y (2 * (n + 1)))) atTop (nhds 0) := by
      refine squeeze_zero
        (g := fun n ↦ dist (y (2 * n)) (y (2 * n + 1)) + dist (y (2 * n + 1)) (y (2 * n + 2)))
        (fun _ ↦ dist_nonneg) (fun n ↦ ?_) ?_
      · rw [show 2 * (n + 1) = 2 * n + 2 by ring]
        exact dist_triangle (y (2 * n)) (y (2 * n + 1)) (y (2 * n + 2))
      · simpa using (hstep_real.comp tendsto_two_mul).add
          (hstep_real.comp tendsto_two_mul_add_one)
    have heven_cauchy : CauchySeq (fun n ↦ y (2 * n)) := by
      by_contra hnot
      obtain ⟨ε, hε, m, n, _, hn_mono, hbounds, h_mn, _, _, _, _⟩ :=
        exists_subseq_five_dist_tendsto_of_not_cauchySeq heven_step hnot
      have hε_nn : 0 < Real.toNNReal ε := Real.toNNReal_pos.mpr hε
      have h_mn' : Tendsto (fun k ↦ nndist (y (2 * m k)) (y (2 * n k))) atTop
          (nhds (Real.toNNReal ε)) := by
        rw [← NNReal.tendsto_coe]; simpa [coe_nndist, Real.coe_toNNReal _ hε.le] using h_mn
      have hn_pos : ∀ᶠ k in atTop, 1 ≤ n k := by
        filter_upwards [hn_mono.tendsto_atTop.eventually (eventually_ge_atTop 1)] with k hk using hk
      have hm_top : Tendsto m atTop atTop :=
        tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by have := (hbounds k).1; omega⟩
      have h_m1_m : Tendsto (fun k ↦ nndist (y (2 * m k + 1)) (y (2 * m k))) atTop (nhds 0) := by
        have hcomp := hstep_zero.comp (tendsto_two_mul.comp hm_top)
        dsimp only [Function.comp_def, α] at hcomp
        simpa only [nndist_comm] using hcomp
      have h_n1_n' : Tendsto (fun k ↦ nndist (y (2 * n k - 1)) (y (2 * n k))) atTop (nhds 0) := by
        have hsub : Tendsto (fun k ↦ α (2 * n k - 1)) atTop (nhds 0) :=
          hstep_zero.comp
            ((tendsto_sub_atTop_nat 1).comp (tendsto_two_mul.comp hn_mono.tendsto_atTop))
        refine hsub.congr' ?_
        filter_upwards [hn_pos] with k hk
        dsimp only [α]
        rw [show 2 * n k - 1 + 1 = 2 * n k by omega]
      have h_m1_n : Tendsto (fun k ↦ nndist (y (2 * m k + 1)) (y (2 * n k))) atTop
          (nhds (Real.toNNReal ε)) :=
        tendsto_nndist_shift h_mn' h_m1_m (by simp)
      have h_m_n1 : Tendsto (fun k ↦ nndist (y (2 * m k)) (y (2 * n k - 1))) atTop
          (nhds (Real.toNNReal ε)) :=
        tendsto_nndist_shift h_mn' (by simp) h_n1_n'
      have h_m1_n1 : Tendsto (fun k ↦ nndist (y (2 * m k + 1)) (y (2 * n k - 1))) atTop
          (nhds (Real.toNNReal ε)) :=
        tendsto_nndist_shift h_mn' h_m1_m h_n1_n'
      have h_n1_m1 : Tendsto (fun k ↦ nndist (y (2 * n k - 1)) (y (2 * m k + 1))) atTop
          (nhds (Real.toNNReal ε)) := by
        simpa only [nndist_comm] using h_m1_n1
      have hAB_ev : (fun k ↦ nndist (A (x (2 * m k + 1))) (B (x (2 * n k)))) =ᶠ[atTop]
          fun k ↦ nndist (y (2 * m k)) (y (2 * n k - 1)) := by
        filter_upwards [hn_pos] with k hk
        rw [← hy_even_A (m k)]
        have hB : B (x (2 * n k)) = y (2 * n k - 1) := by
          obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk
          have h := (hy_odd_B j).symm
          rwa [show 2 * j + 1 = 2 * n k - 1 by omega, show 2 * j + 2 = 2 * n k by omega] at h
        rw [hB]
      have hBT_ev : (fun k ↦ nndist (B (x (2 * n k))) (T (x (2 * n k)))) =ᶠ[atTop]
          fun k ↦ nndist (y (2 * n k - 1)) (y (2 * n k)) := by
        filter_upwards [hn_pos] with k hk
        rw [← hy_even (n k)]
        have hB : B (x (2 * n k)) = y (2 * n k - 1) := by
          obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk
          have h := (hy_odd_B j).symm
          rwa [show 2 * j + 1 = 2 * n k - 1 by omega, show 2 * j + 2 = 2 * n k by omega] at h
        rw [hB]
      have hBS_ev : (fun k ↦ nndist (B (x (2 * n k))) (S (x (2 * m k + 1)))) =ᶠ[atTop]
          fun k ↦ nndist (y (2 * n k - 1)) (y (2 * m k + 1)) := by
        filter_upwards [hn_pos] with k hk
        rw [← hy_odd (m k)]
        have hB : B (x (2 * n k)) = y (2 * n k - 1) := by
          obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk
          have h := (hy_odd_B j).symm
          rwa [show 2 * j + 1 = 2 * n k - 1 by omega, show 2 * j + 2 = 2 * n k by omega] at h
        rw [hB]
      have hAS_eq : ∀ k, nndist (A (x (2 * m k + 1))) (S (x (2 * m k + 1))) =
          nndist (y (2 * m k + 1)) (y (2 * m k)) := fun k ↦ by
        rw [← hy_even_A (m k), ← hy_odd (m k), nndist_comm]
      have hAT_eq : ∀ k, nndist (A (x (2 * m k + 1))) (T (x (2 * n k))) =
          nndist (y (2 * m k)) (y (2 * n k)) := fun k ↦ by
        rw [← hy_even_A (m k), ← hy_even (n k)]
      have hmax_lim := tendsto_bivariateMaxTerm_of_tendsto hψ
        (u := fun k ↦ x (2 * m k + 1)) (v := fun k ↦ x (2 * n k))
        (h_m_n1.congr' hAB_ev.symm)
        (by simpa only [hAS_eq] using h_m1_m)
        (h_n1_n'.congr' hBT_ev.symm)
        (h_n1_m1.congr' hBS_ev.symm)
        (by simpa only [hAT_eq] using h_mn')
      have hlhs_lim : Tendsto (fun k ↦ ψ (nndist (S (x (2 * m k + 1))) (T (x (2 * n k))),
          nndist (S (x (2 * m k + 1))) (T (x (2 * n k))))) atTop
          (nhds (ψ (Real.toNNReal ε, Real.toNNReal ε))) := by
        have hST : Tendsto (fun k ↦ nndist (S (x (2 * m k + 1))) (T (x (2 * n k)))) atTop
            (nhds (Real.toNNReal ε)) := by
          simpa only [← hy_odd, ← hy_even] using h_m1_n
        exact (hψ.continuous.tendsto _).comp (hST.prodMk_nhds hST)
      have hcontra_le : ψ (Real.toNNReal ε, Real.toNNReal ε) ≤ φ (ψ (Real.toNNReal ε, 0)) :=
        le_of_tendsto_of_tendsto hlhs_lim ((hφ.continuous.tendsto _).comp hmax_lim)
          (Eventually.of_forall fun k ↦ hcontr _ (hx_mem _) _ (hx_mem _))
      have hcontra_le' : ψ (Real.toNNReal ε, Real.toNNReal ε) ≤
          φ (ψ (Real.toNNReal ε, Real.toNNReal ε)) :=
        hcontra_le.trans (hφ.monotone (hψ.monotone_right _ zero_le))
      exact hε_nn.ne' (hψ.fst_eq_zero_of_eq_zero (hφ.eq_zero_of_le_apply hcontra_le'))
    have hall_cauchy : CauchySeq y := by
      rw [Metric.cauchySeq_iff] at heven_cauchy ⊢
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := heven_cauchy (ε / 3) (by positivity)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hstep_real (ε / 3) (by positivity)
      refine ⟨2 * max N₁ N₂, fun p hp q hq ↦ ?_⟩
      have hp_half : max N₁ N₂ ≤ p / 2 := by omega
      have hq_half : max N₁ N₂ ≤ q / 2 := by omega
      have h_even_pq : dist (y (2 * (p / 2))) (y (2 * (q / 2))) < ε / 3 :=
        hN₁ (p / 2) ((le_max_left _ _).trans hp_half) (q / 2) ((le_max_left _ _).trans hq_half)
      have h_step_p : dist (y p) (y (2 * (p / 2))) < ε / 3 := by
        rcases Nat.even_or_odd' p with ⟨k, rfl | rfl⟩
        · have hdiv : 2 * ((2 * k) / 2) = 2 * k := by omega
          rw [hdiv, dist_self]; positivity
        · have hk : N₂ ≤ 2 * k := (le_max_right N₁ N₂).trans (by omega)
          have h0 := hN₂ (2 * k) hk
          rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm] at h0
          have hdiv : 2 * ((2 * k + 1) / 2) = 2 * k := by omega
          rwa [hdiv]
      have h_step_q : dist (y (2 * (q / 2))) (y q) < ε / 3 := by
        rcases Nat.even_or_odd' q with ⟨k, rfl | rfl⟩
        · have hdiv : 2 * ((2 * k) / 2) = 2 * k := by omega
          rw [hdiv, dist_self]; positivity
        · have hk : N₂ ≤ 2 * k := (le_max_right N₁ N₂).trans (by omega)
          have h0 := hN₂ (2 * k) hk
          rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h0
          have hdiv : 2 * ((2 * k + 1) / 2) = 2 * k := by omega
          rwa [hdiv]
      linarith [dist_triangle (y p) (y (2 * (p / 2))) (y q),
        dist_triangle (y (2 * (p / 2))) (y (2 * (q / 2))) (y q)]
    exact ⟨hall_cauchy, hstep_zero⟩

private lemma coincidence_left_of_image_eq {X : Type*} [MetricSpace X] {K : Set X}
    {A B S T : X → X} {ψ : ℝ≥0 × ℝ≥0 → ℝ≥0} (hψ : IsBivariateAuxiliary ψ)
    {φ : ℝ≥0 → ℝ≥0} (hφ : IsContractiveGauge φ)
    (hcontr : ∀ x ∈ K, ∀ y ∈ K,
      ψ (nndist (S x) (T y), nndist (S x) (T y)) ≤ φ (bivariateMaxTerm ψ A B S T x y))
    {x y : ℕ → X} (hx_mem : ∀ n, x n ∈ K)
    (hy_even : ∀ n, y (2 * n) = T (x (2 * n)))
    (hy_odd_B : ∀ n, y (2 * n + 1) = B (x (2 * n + 2)))
    {z : X} (hz_lim : Tendsto y atTop (nhds z)) {u : X} (hu : u ∈ K) (hAu : A u = z) :
    S u = z := by
  have hz_even1 : Tendsto (fun n ↦ y (2 * (n + 1))) atTop (nhds z) :=
    hz_lim.comp (tendsto_two_mul.comp (tendsto_add_atTop_nat 1))
  have hz_odd : Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds z) :=
    hz_lim.comp tendsto_two_mul_add_one
  set δ : ℝ≥0 := nndist (S u) z
  have hT_lim : Tendsto (fun n ↦ T (x (2 * (n + 1)))) atTop (nhds z) := by
    simpa only [← hy_even] using hz_even1
  have hB_lim : Tendsto (fun n ↦ B (x (2 * (n + 1)))) atTop (nhds z) := by
    have hidx : (fun n ↦ B (x (2 * (n + 1)))) = fun n ↦ y (2 * n + 1) := by
      ext n; rw [hy_odd_B]; congr 2
    rwa [hidx]
  have hAB : Tendsto (fun n ↦ nndist (A u) (B (x (2 * (n + 1))))) atTop (nhds 0) := by
    simpa only [hAu, nndist_self] using ((tendsto_const_nhds (x := z)).nndist hB_lim)
  have hBT : Tendsto (fun n ↦ nndist (B (x (2 * (n + 1)))) (T (x (2 * (n + 1))))) atTop
      (nhds 0) := by
    simpa only [nndist_self] using (hB_lim.nndist hT_lim)
  have hBS : Tendsto (fun n ↦ nndist (B (x (2 * (n + 1)))) (S u)) atTop (nhds δ) := by
    simpa only [nndist_comm, δ] using (hB_lim.nndist (tendsto_const_nhds (x := S u)))
  have hAT : Tendsto (fun n ↦ nndist (A u) (T (x (2 * (n + 1))))) atTop (nhds 0) := by
    simpa only [hAu, nndist_self] using ((tendsto_const_nhds (x := z)).nndist hT_lim)
  have hc := hψ.continuous
  have t1 := (hc.tendsto (0, δ)).comp (hAB.prodMk_nhds tendsto_const_nhds)
  have t2 := (hc.tendsto (0, 0)).comp (hAB.prodMk_nhds hBT)
  have t3 := (hc.tendsto (δ, 0)).comp (tendsto_const_nhds.prodMk_nhds hBT)
  have t4 := (hc.tendsto (0, δ)).comp (hBT.prodMk_nhds tendsto_const_nhds)
  have t5a := (hc.tendsto (δ, δ)).comp (hBS.prodMk_nhds tendsto_const_nhds)
  have t5b := (hc.tendsto (0, 0)).comp (hAT.prodMk_nhds hBT)
  have t6a := (hc.tendsto (δ, 0)).comp (hBS.prodMk_nhds hBT)
  have t6b := (hc.tendsto (0, δ)).comp (hAT.prodMk_nhds tendsto_const_nhds)
  have hmax_lim : Tendsto (fun n ↦ bivariateMaxTerm ψ A B S T u (x (2 * (n + 1)))) atTop
      (nhds (max (ψ (0, δ)) (max (ψ (0, 0)) (max (ψ (δ, 0)) (max (ψ (0, δ))
        (max (min (ψ (δ, δ)) (ψ (0, 0))) (min (ψ (δ, 0)) (ψ (0, δ))))))))) := by
    have hAS_eq : nndist (A u) (S u) = δ := by rw [hAu, nndist_comm]
    simpa only [bivariateMaxTerm_def, Function.comp_def, hAS_eq] using
      t1.max (t2.max (t3.max (t4.max ((t5a.min t5b).max (t6a.min t6b)))))
  have hlhs_lim : Tendsto (fun n ↦ ψ (nndist (S u) (T (x (2 * (n + 1)))),
      nndist (S u) (T (x (2 * (n + 1)))))) atTop (nhds (ψ (δ, δ))) := by
    have hST : Tendsto (fun n ↦ nndist (S u) (T (x (2 * (n + 1))))) atTop (nhds δ) :=
      (tendsto_const_nhds (x := S u)).nndist hT_lim
    exact (hc.tendsto (δ, δ)).comp (hST.prodMk_nhds hST)
  have hle_lim : ψ (δ, δ) ≤ φ (max (ψ (0, δ)) (max (ψ (0, 0)) (max (ψ (δ, 0)) (max (ψ (0, δ))
      (max (min (ψ (δ, δ)) (ψ (0, 0))) (min (ψ (δ, 0)) (ψ (0, δ)))))))) :=
    le_of_tendsto_of_tendsto hlhs_lim ((hφ.continuous.tendsto _).comp hmax_lim)
      (Eventually.of_forall fun n ↦ hcontr u hu (x (2 * (n + 1))) (hx_mem _))
  have hmax_le : max (ψ (0, δ)) (max (ψ (0, 0)) (max (ψ (δ, 0)) (max (ψ (0, δ))
      (max (min (ψ (δ, δ)) (ψ (0, 0))) (min (ψ (δ, 0)) (ψ (0, δ))))))) ≤ ψ (δ, δ) :=
    max_le (hψ.monotone ⟨zero_le, le_rfl⟩)
      (max_le (hψ.monotone ⟨zero_le, zero_le⟩)
        (max_le (hψ.monotone ⟨le_rfl, zero_le⟩)
          (max_le (hψ.monotone ⟨zero_le, le_rfl⟩)
            (max_le ((min_le_left _ _).trans le_rfl)
              ((min_le_left _ _).trans (hψ.monotone ⟨le_rfl, zero_le⟩))))))
  exact nndist_eq_zero.mp (hψ.fst_eq_zero_of_eq_zero
    (hφ.eq_zero_of_le_apply (hle_lim.trans (hφ.monotone hmax_le))))

private lemma coincidence_right_of_image_eq {X : Type*} [MetricSpace X] {K : Set X}
    {A B S T : X → X} {ψ : ℝ≥0 × ℝ≥0 → ℝ≥0} (hψ : IsBivariateAuxiliary ψ)
    {φ : ℝ≥0 → ℝ≥0} (hφ : IsContractiveGauge φ)
    (hcontr : ∀ x ∈ K, ∀ y ∈ K,
      ψ (nndist (S x) (T y), nndist (S x) (T y)) ≤ φ (bivariateMaxTerm ψ A B S T x y))
    {x y : ℕ → X} (hx_mem : ∀ n, x n ∈ K)
    (hy_even_A : ∀ n, y (2 * n) = A (x (2 * n + 1)))
    (hy_odd : ∀ n, y (2 * n + 1) = S (x (2 * n + 1)))
    {z : X} (hz_lim : Tendsto y atTop (nhds z)) {v : X} (hv : v ∈ K) (hBv : B v = z) :
    T v = z := by
  have hz_even : Tendsto (fun n ↦ y (2 * n)) atTop (nhds z) := hz_lim.comp tendsto_two_mul
  have hz_odd : Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds z) :=
    hz_lim.comp tendsto_two_mul_add_one
  set δ : ℝ≥0 := nndist z (T v)
  have hS_lim : Tendsto (fun n ↦ S (x (2 * n + 1))) atTop (nhds z) := by
    simpa only [← hy_odd] using hz_odd
  have hA_lim : Tendsto (fun n ↦ A (x (2 * n + 1))) atTop (nhds z) := by
    simpa only [← hy_even_A] using hz_even
  have hAB : Tendsto (fun n ↦ nndist (A (x (2 * n + 1))) (B v)) atTop (nhds 0) := by
    simpa only [hBv, nndist_self] using (hA_lim.nndist (tendsto_const_nhds (x := z)))
  have hAS : Tendsto (fun n ↦ nndist (A (x (2 * n + 1))) (S (x (2 * n + 1)))) atTop (nhds 0) := by
    simpa only [nndist_self] using (hA_lim.nndist hS_lim)
  have hBS : Tendsto (fun n ↦ nndist (B v) (S (x (2 * n + 1)))) atTop (nhds 0) := by
    simpa only [hBv, nndist_self] using ((tendsto_const_nhds (x := z)).nndist hS_lim)
  have hAT : Tendsto (fun n ↦ nndist (A (x (2 * n + 1))) (T v)) atTop (nhds δ) :=
    hA_lim.nndist (tendsto_const_nhds (x := T v))
  have hc := hψ.continuous
  have t1 := (hc.tendsto (0, 0)).comp (hAB.prodMk_nhds hAS)
  have t2 := (hc.tendsto (0, δ)).comp (hAB.prodMk_nhds tendsto_const_nhds)
  have t3 := (hc.tendsto (0, δ)).comp (hAS.prodMk_nhds tendsto_const_nhds)
  have t4 := (hc.tendsto (δ, 0)).comp (tendsto_const_nhds.prodMk_nhds hAS)
  have t5a := (hc.tendsto (0, 0)).comp (hBS.prodMk_nhds hAS)
  have t5b := (hc.tendsto (δ, δ)).comp (hAT.prodMk_nhds tendsto_const_nhds)
  have t6a := (hc.tendsto (0, δ)).comp (hBS.prodMk_nhds tendsto_const_nhds)
  have t6b := (hc.tendsto (δ, 0)).comp (hAT.prodMk_nhds hAS)
  have hmax_lim : Tendsto (fun n ↦ bivariateMaxTerm ψ A B S T (x (2 * n + 1)) v) atTop
      (nhds (max (ψ (0, 0)) (max (ψ (0, δ)) (max (ψ (0, δ)) (max (ψ (δ, 0))
        (max (min (ψ (0, 0)) (ψ (δ, δ))) (min (ψ (0, δ)) (ψ (δ, 0))))))))) := by
    have hBT_eq : nndist (B v) (T v) = δ := by rw [hBv]
    simpa only [bivariateMaxTerm_def, Function.comp_def, hBT_eq] using
      t1.max (t2.max (t3.max (t4.max ((t5a.min t5b).max (t6a.min t6b)))))
  have hlhs_lim : Tendsto (fun n ↦ ψ (nndist (S (x (2 * n + 1))) (T v),
      nndist (S (x (2 * n + 1))) (T v))) atTop (nhds (ψ (δ, δ))) := by
    have hST : Tendsto (fun n ↦ nndist (S (x (2 * n + 1))) (T v)) atTop (nhds δ) :=
      hS_lim.nndist (tendsto_const_nhds (x := T v))
    exact (hc.tendsto (δ, δ)).comp (hST.prodMk_nhds hST)
  have hle_lim : ψ (δ, δ) ≤ φ (max (ψ (0, 0)) (max (ψ (0, δ)) (max (ψ (0, δ)) (max (ψ (δ, 0))
      (max (min (ψ (0, 0)) (ψ (δ, δ))) (min (ψ (0, δ)) (ψ (δ, 0)))))))) :=
    le_of_tendsto_of_tendsto hlhs_lim ((hφ.continuous.tendsto _).comp hmax_lim)
      (Eventually.of_forall fun n ↦ hcontr (x (2 * n + 1)) (hx_mem _) v hv)
  have hmax_le : max (ψ (0, 0)) (max (ψ (0, δ)) (max (ψ (0, δ)) (max (ψ (δ, 0))
      (max (min (ψ (0, 0)) (ψ (δ, δ))) (min (ψ (0, δ)) (ψ (δ, 0))))))) ≤ ψ (δ, δ) :=
    max_le (hψ.monotone ⟨zero_le, zero_le⟩)
      (max_le (hψ.monotone ⟨zero_le, le_rfl⟩)
        (max_le (hψ.monotone ⟨zero_le, le_rfl⟩)
          (max_le (hψ.monotone ⟨le_rfl, zero_le⟩)
            (max_le ((min_le_right _ _).trans le_rfl)
              ((min_le_left _ _).trans (hψ.monotone ⟨zero_le, le_rfl⟩))))))
  exact (nndist_eq_zero.mp (hψ.fst_eq_zero_of_eq_zero
    (hφ.eq_zero_of_le_apply (hle_lim.trans (hφ.monotone hmax_le))))).symm

end Helpers

section MainTheorem

/-- General common fixed-point existence and uniqueness parameterized by sequential limit
extraction into `A '' K ∨ B '' K`. -/
theorem existsUnique_commonFixedPt_of_lim {X : Type*} [MetricSpace X] {K : Set X}
    (hKne : K.Nonempty) {A B S T : X → X}
    (hAK : MapsTo A K K) (hBK : MapsTo B K K) (hSK : MapsTo S K K) (hTK : MapsTo T K K)
    {ψ : ℝ≥0 × ℝ≥0 → ℝ≥0} (hψ : IsBivariateAuxiliary ψ)
    {φ : ℝ≥0 → ℝ≥0} (hφ : IsContractiveGauge φ)
    (hcontr : ∀ x ∈ K, ∀ y ∈ K,
      ψ (nndist (S x) (T y), nndist (S x) (T y)) ≤ φ (bivariateMaxTerm ψ A B S T x y))
    (hwAS : Function.WeaklyCompatible (hAK.restrict A K K) (hSK.restrict S K K))
    (hwBT : Function.WeaklyCompatible (hBK.restrict B K K) (hTK.restrict T K K))
    (hTA_sub : T '' K ⊆ A '' K) (hSB_sub : S '' K ⊆ B '' K)
    (hlim : ∀ {y : ℕ → X}, (∀ n, y (2 * n) ∈ T '' K) → (∀ n, y (2 * n + 1) ∈ S '' K) →
      CauchySeq y → ∃ z, Tendsto y atTop (nhds z) ∧ (z ∈ A '' K ∨ z ∈ B '' K)) :
    ∃! z, z ∈ K ∧ A z = z ∧ B z = z ∧ S z = z ∧ T z = z := by
  obtain ⟨x₀, hx₀⟩ := hKne
  obtain ⟨x, y, _, hx_mem, hy_even, hy_even_A, hy_odd, hy_odd_B⟩ :=
    exists_jungckIterSeq hTA_sub hSB_sub hx₀
  obtain ⟨hcauchy, _⟩ :=
    jungckIterSeq_cauchySeq hψ hφ hcontr hx_mem hy_even hy_even_A hy_odd hy_odd_B
  obtain ⟨z, hz_lim, hz_mem⟩ := hlim
    (fun n ↦ by rw [hy_even]; exact ⟨x (2 * n), hx_mem _, rfl⟩)
    (fun n ↦ by rw [hy_odd]; exact ⟨x (2 * n + 1), hx_mem _, rfl⟩)
    hcauchy
  have hcoinc : ∃ u ∈ K, ∃ v ∈ K, A u = z ∧ S u = z ∧ B v = z ∧ T v = z := by
    rcases hz_mem with ⟨u, hu, hAu⟩ | ⟨v, hv, hBv⟩
    · have hSu : S u = z :=
        coincidence_left_of_image_eq hψ hφ hcontr hx_mem hy_even hy_odd_B hz_lim hu hAu
      obtain ⟨v, hv, hBv⟩ : z ∈ B '' K := hSB_sub ⟨u, hu, hSu⟩
      have hTv : T v = z :=
        coincidence_right_of_image_eq hψ hφ hcontr hx_mem hy_even_A hy_odd hz_lim hv hBv
      exact ⟨u, hu, v, hv, hAu, hSu, hBv, hTv⟩
    · have hTv : T v = z :=
        coincidence_right_of_image_eq hψ hφ hcontr hx_mem hy_even_A hy_odd hz_lim hv hBv
      obtain ⟨u, hu, hAu⟩ : z ∈ A '' K := hTA_sub ⟨v, hv, hTv⟩
      have hSu : S u = z :=
        coincidence_left_of_image_eq hψ hφ hcontr hx_mem hy_even hy_odd_B hz_lim hu hAu
      exact ⟨u, hu, v, hv, hAu, hSu, hBv, hTv⟩
  obtain ⟨u, hu, v, hv, hAu, hSu, hBv, hTv⟩ := hcoinc
  have hzK : z ∈ K := hAu ▸ hAK hu
  have hAzSz : A z = S z := by
    have hc := hwAS ⟨u, hu⟩ (Subtype.ext (hAu.trans hSu.symm))
    have hc' := congrArg Subtype.val hc
    change A (S u) = S (A u) at hc'
    rwa [hSu, hAu] at hc'
  have hBzTz : B z = T z := by
    have hc := hwBT ⟨v, hv⟩ (Subtype.ext (hBv.trans hTv.symm))
    have hc' := congrArg Subtype.val hc
    change B (T v) = T (B v) at hc'
    rwa [hTv, hBv] at hc'
  have hSz : S z = z := by
    have hle := hcontr z hzK v hv
    rw [hTv] at hle
    refine nndist_zero_of_contractive_le hψ hφ hle
      (bivariateMaxTerm_le_diag_of_le (A := A) (B := B) (S := S) (T := T) hψ ?_ ?_ ?_ ?_)
    · rw [hAzSz, hBv]
    · rw [hAzSz, nndist_self]; exact zero_le
    · rw [hBv, hTv, nndist_self]; exact zero_le
    · left; rw [hBv, nndist_comm]
  have hAz : A z = z := hAzSz.trans hSz
  have hTz : T z = z := by
    have hle := hcontr u hu z hzK
    rw [hSu] at hle
    refine (nndist_zero_of_contractive_le hψ hφ hle
      (bivariateMaxTerm_le_diag_of_le (A := A) (B := B) (S := S) (T := T) hψ ?_ ?_ ?_ ?_)).symm
    · rw [hAu, hBzTz]
    · rw [hAu, hSu, nndist_self]; exact zero_le
    · rw [hBzTz, nndist_self]; exact zero_le
    · right; rw [hAu]
  have hBz : B z = z := hBzTz.trans hTz
  refine ⟨z, ⟨hzK, hAz, hBz, hSz, hTz⟩, fun w ⟨hwK, hAw, hBw, _, hTw⟩ ↦ ?_⟩
  have hle := hcontr z hzK w hwK
  rw [hSz, hTw] at hle
  refine (nndist_zero_of_contractive_le hψ hφ hle
    (bivariateMaxTerm_le_diag_of_le (A := A) (B := B) (S := S) (T := T) hψ ?_ ?_ ?_ ?_)).symm
  · rw [hAz, hBw]
  · rw [hAz, hSz, nndist_self]; exact zero_le
  · rw [hBw, hTw, nndist_self]; exact zero_le
  · left; rw [hBw, hSz, nndist_comm]

/-- Core common fixed-point existence and uniqueness under range inclusions `T '' K ⊆ A '' K` and
`S '' K ⊆ B '' K` when at least one of `T '' K`, `S '' K`, `A '' K`, or `B '' K` is complete. -/
theorem existsUnique_commonFixedPt_of_range_subset {X : Type*} [MetricSpace X] {K : Set X}
    (hKne : K.Nonempty) {A B S T : X → X}
    (hAK : MapsTo A K K) (hBK : MapsTo B K K) (hSK : MapsTo S K K) (hTK : MapsTo T K K)
    {ψ : ℝ≥0 × ℝ≥0 → ℝ≥0} (hψ : IsBivariateAuxiliary ψ)
    {φ : ℝ≥0 → ℝ≥0} (hφ : IsContractiveGauge φ)
    (hcontr : ∀ x ∈ K, ∀ y ∈ K,
      ψ (nndist (S x) (T y), nndist (S x) (T y)) ≤ φ (bivariateMaxTerm ψ A B S T x y))
    (hwAS : Function.WeaklyCompatible (hAK.restrict A K K) (hSK.restrict S K K))
    (hwBT : Function.WeaklyCompatible (hBK.restrict B K K) (hTK.restrict T K K))
    (hTA_sub : T '' K ⊆ A '' K) (hSB_sub : S '' K ⊆ B '' K)
    (hcomp : IsComplete (T '' K) ∨ IsComplete (S '' K) ∨
      IsComplete (A '' K) ∨ IsComplete (B '' K)) :
    ∃! z, z ∈ K ∧ A z = z ∧ B z = z ∧ S z = z ∧ T z = z := by
  refine existsUnique_commonFixedPt_of_lim hKne hAK hBK hSK hTK hψ hφ hcontr hwAS hwBT
    hTA_sub hSB_sub fun {y} hy_even hy_odd hcauchy ↦ ?_
  rcases hcomp with hTc | hSc | hAc | hBc
  · obtain ⟨z, hzT, hz_lim⟩ := cauchySeq_tendsto_of_isComplete hTc hy_even
      (hcauchy.comp_tendsto tendsto_two_mul)
    exact ⟨z, tendsto_of_cauchySeq_subseq hcauchy tendsto_two_mul hz_lim, Or.inl (hTA_sub hzT)⟩
  · obtain ⟨z, hzS, hz_lim⟩ := cauchySeq_tendsto_of_isComplete hSc hy_odd
      (hcauchy.comp_tendsto tendsto_two_mul_add_one)
    exact ⟨z, tendsto_of_cauchySeq_subseq hcauchy tendsto_two_mul_add_one hz_lim,
      Or.inr (hSB_sub hzS)⟩
  · obtain ⟨z, hzA, hz_lim⟩ := cauchySeq_tendsto_of_isComplete hAc
      (fun n ↦ hTA_sub (hy_even n)) (hcauchy.comp_tendsto tendsto_two_mul)
    exact ⟨z, tendsto_of_cauchySeq_subseq hcauchy tendsto_two_mul hz_lim, Or.inl hzA⟩
  · obtain ⟨z, hzB, hz_lim⟩ := cauchySeq_tendsto_of_isComplete hBc
      (fun n ↦ hSB_sub (hy_odd n)) (hcauchy.comp_tendsto tendsto_two_mul_add_one)
    exact ⟨z, tendsto_of_cauchySeq_subseq hcauchy tendsto_two_mul_add_one hz_lim, Or.inr hzB⟩

/-- **Main Theorem (`arXiv:2508.08260`, Theorem 2.1)**: let `(X, d)` be a metric space, `K ⊆ X`
a nonempty subset, and `A, B, S, T` self-maps on `K` satisfying the bivariate contractive
inequality for some `ψ ∈ Ψ` (`IsBivariateAuxiliary ψ`) and `φ ∈ Φ`
(`IsContractiveGauge φ`). If `(A, S)` and `(B, T)` are weakly compatible on `K`,
`closure (T '' K) ⊆ A '' K`, `closure (S '' K) ⊆ B '' K`, and at least one of `closure (T '' K)`,
`closure (S '' K)`, `A '' K`, or `B '' K` is complete, then `A`, `B`, `S`, and `T` possess a
unique common fixed point in `K`. -/
theorem main_theorem {X : Type*} [MetricSpace X] {K : Set X}
    (hKne : K.Nonempty) {A B S T : X → X}
    (hAK : MapsTo A K K) (hBK : MapsTo B K K) (hSK : MapsTo S K K) (hTK : MapsTo T K K)
    {ψ : ℝ≥0 × ℝ≥0 → ℝ≥0} (hψ : IsBivariateAuxiliary ψ)
    {φ : ℝ≥0 → ℝ≥0} (hφ : IsContractiveGauge φ)
    (hcontr : ∀ x ∈ K, ∀ y ∈ K,
      ψ (nndist (S x) (T y), nndist (S x) (T y)) ≤ φ (bivariateMaxTerm ψ A B S T x y))
    (hwAS : Function.WeaklyCompatible (hAK.restrict A K K) (hSK.restrict S K K))
    (hwBT : Function.WeaklyCompatible (hBK.restrict B K K) (hTK.restrict T K K))
    (hTA_cl : closure (T '' K) ⊆ A '' K) (hSB_cl : closure (S '' K) ⊆ B '' K)
    (hcomp : IsComplete (closure (T '' K)) ∨ IsComplete (closure (S '' K)) ∨
      IsComplete (A '' K) ∨ IsComplete (B '' K)) :
    ∃! z, z ∈ K ∧ A z = z ∧ B z = z ∧ S z = z ∧ T z = z := by
  have hTA_sub : T '' K ⊆ A '' K := subset_closure.trans hTA_cl
  have hSB_sub : S '' K ⊆ B '' K := subset_closure.trans hSB_cl
  refine existsUnique_commonFixedPt_of_lim hKne hAK hBK hSK hTK hψ hφ hcontr hwAS hwBT
    hTA_sub hSB_sub fun {y} hy_even hy_odd hcauchy ↦ ?_
  rcases hcomp with hTc | hSc | hAc | hBc
  · obtain ⟨z, hzT, hz_lim⟩ := cauchySeq_tendsto_of_isComplete hTc
      (fun n ↦ subset_closure (hy_even n)) (hcauchy.comp_tendsto tendsto_two_mul)
    exact ⟨z, tendsto_of_cauchySeq_subseq hcauchy tendsto_two_mul hz_lim, Or.inl (hTA_cl hzT)⟩
  · obtain ⟨z, hzS, hz_lim⟩ := cauchySeq_tendsto_of_isComplete hSc
      (fun n ↦ subset_closure (hy_odd n)) (hcauchy.comp_tendsto tendsto_two_mul_add_one)
    exact ⟨z, tendsto_of_cauchySeq_subseq hcauchy tendsto_two_mul_add_one hz_lim,
      Or.inr (hSB_cl hzS)⟩
  · obtain ⟨z, hzA, hz_lim⟩ := cauchySeq_tendsto_of_isComplete hAc
      (fun n ↦ hTA_sub (hy_even n)) (hcauchy.comp_tendsto tendsto_two_mul)
    exact ⟨z, tendsto_of_cauchySeq_subseq hcauchy tendsto_two_mul hz_lim, Or.inl hzA⟩
  · obtain ⟨z, hzB, hz_lim⟩ := cauchySeq_tendsto_of_isComplete hBc
      (fun n ↦ hSB_sub (hy_odd n)) (hcauchy.comp_tendsto tendsto_two_mul_add_one)
    exact ⟨z, tendsto_of_cauchySeq_subseq hcauchy tendsto_two_mul_add_one hz_lim, Or.inr hzB⟩

end MainTheorem

end

end Papers.arxiv_2508_08260
