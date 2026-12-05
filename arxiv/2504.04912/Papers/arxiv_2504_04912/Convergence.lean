module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yair Censor and Alexander J. Zaslavski, "An iterative process for the feasibility-seeking problem
with sets that are unions of convex sets", arXiv:2504.04912 (v1),
https://arxiv.org/abs/2504.04912v1.
Original paper copyright (c) 2025 Yair Censor and Alexander J. Zaslavski (and supplied notice
"(c) 2022 Communications in Optimization Theory"), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors or copyright
holders is implied. See Papers/arxiv_2504_04912/README.md.
-/

public import Papers.arxiv_2504_04912.Algorithm

/-!
# Asymptotic Regularity, Distance Convergence, and Strong Convergence of the PUCS Algorithm

This module formalizes under standard Lean axioms the convergence analysis of the Projections onto
Unions of Convex Sets (PUCS) algorithm from Yair Censor and Alexander J. Zaslavski,
*An iterative process for the feasibility-seeking problem with sets that are unions of convex sets*,
`arXiv:2504.04912v1`.

Working over an arbitrary complete real Hilbert space `H` (without any finite-dimensionality
assumption), we establish:

1. **Stepwise Fejér decrease and square-summable displacements**: for every feasible anchor
   `z ∈ ucsIntersection C ∩ C ⟨0, hC.pos⟩ r` and every PUCS orbit `y`, the obtuse-angle projection
   inequality yields `‖z - y (k + 1)‖ ^ 2 + ‖y k - y (k + 1)‖ ^ 2 ≤ ‖z - y k‖ ^ 2`, telescoping
   finite partial-sum bounds, summability of `‖y k - y (k + 1)‖ ^ 2`, and the infinite series bound
   `∑' k, ‖y k - y (k + 1)‖ ^ 2 ≤ ‖z - y 0‖ ^ 2`.
2. **Asymptotic regularity and vanishing distances to every UCS set**: whenever the branch
   `ucsIntersection C ∩ C ⟨0, hC.pos⟩ r` is nonempty, consecutive displacements `‖y k - y (k + 1)‖`
   and fixed-horizon displacements `‖y k - y (k + d)‖` converge to `0`, and `Metric.infDist (y k)`
   to both the active cycle piece `C i (pucsCyclePiece hC hcond r i)` and the full union set
   `ucsLargeSet C i` converges to `0` for every `i : Fin m`, together with explicit specializations
   to `pucsIter`, Step (3)'s post-sweep sequence `fun k ↦ y (k + m)`, and existence of a retained
   convergent branch whenever `ucsIntersection C` is nonempty.
3. **Fejér monotonicity and strong convergence under bounded regularity**: norm Fejér monotonicity
   (`IsFejerMonotone`), boundedness of orbits, strong convergence to a point of a
   nonempty closed target set when infimum distances vanish, Bauschke–Borwein bounded regularity of
   finite set families (`IsBoundedlyRegular`) and its automatic validity in proper
   metric spaces, and norm convergence of PUCS orbits to a point in
   `ucsIntersection C ∩ C ⟨0, hC.pos⟩ r` under bounded regularity (and unconditionally in proper
   real Hilbert spaces).

## Main declarations

* `Papers.arxiv_2504_04912.norm_sub_add_le_sum_range`: multi-step telescoping norm bound
  `‖y k - y (k + d)‖ ≤ ∑ j ∈ Finset.range d, ‖y (k + j) - y (k + j + 1)‖`.
* `IsFejerMonotone`, `IsFejerMonotone.antitone_norm_sub`,
  `IsFejerMonotone.norm_sub_le_zero`, `IsFejerMonotone.isBounded_range`,
  `IsFejerMonotone.exists_mem_and_tendsto_of_tendsto_infDist`: Fejér monotonicity with
  respect to a subset, orbit boundedness, and strong convergence from vanishing infimum distance.
* `IsBoundedlyRegular`, `IsBoundedlyRegular.tendsto_infDist_iInter`,
  `isBoundedlyRegular_of_properSpace`: bounded regularity of finite set families,
  transfer of vanishing individual distances to the intersection on bounded sequences, and automatic
  bounded regularity of closed families with nonempty intersection in proper spaces.
* `Papers.arxiv_2504_04912.norm_sub_sq_add_norm_sub_succ_sq_le_of_isPUCSOrbit`,
  `Papers.arxiv_2504_04912.norm_sub_succ_le_of_isPUCSOrbit`,
  `Papers.arxiv_2504_04912.sum_range_norm_sub_succ_sq_le_of_isPUCSOrbit`,
  `Papers.arxiv_2504_04912.summable_norm_sub_succ_sq_of_isPUCSOrbit`,
  `tsum_norm_sub_succ_sq_le_of_isPUCSOrbit`: stepwise Pythagorean inequality, finite
  telescoping bound, summability, and infinite-series bound for PUCS orbits.
* `Papers.arxiv_2504_04912.tendsto_norm_sub_succ_of_isPUCSOrbit`,
  `Papers.arxiv_2504_04912.tendsto_norm_sub_add_of_isPUCSOrbit`,
  `Papers.arxiv_2504_04912.tendsto_infDist_pucsCyclePiece_of_isPUCSOrbit`,
  `Papers.arxiv_2504_04912.tendsto_infDist_ucsLargeSet_of_isPUCSOrbit`,
  `Papers.arxiv_2504_04912.pucs_tendsto_norm_sub_succ_and_infDist`,
  `Papers.arxiv_2504_04912.pucsIter_tendsto_norm_sub_succ_and_infDist`,
  `Papers.arxiv_2504_04912.pucsPostSweep_tendsto_norm_sub_succ_and_infDist`,
  `exists_retained_and_pucs_tendsto_of_feasible`: asymptotic regularity and vanishing
  infimum distances for PUCS orbits, explicit iterates, post-sweep iterates, and feasible families.
* `IsPUCSOrbit.isFejerMonotone`, `IsPUCSOrbit.isBounded_range`,
  `Papers.arxiv_2504_04912.exists_mem_and_tendsto_of_isPUCSOrbit_of_isBoundedlyRegular`,
  `exists_mem_and_tendsto_of_isPUCSOrbit_of_properSpace`: Fejér monotonicity, orbit
  boundedness, and strong convergence of PUCS orbits under bounded regularity or properness.

## Source correspondence

* Section 4, Theorem 4.2 (`\label{theorem:converge}`, `\eqref{eq:22}`, `\eqref{eq:lim-0}`,
  `\eqref{eq:(24)}`, `\eqref{eq:eq (26)}`, lines 405–469):
  - Stepwise projection decrease (`\eqref{eq:eq (26)}`, lines 433–436):
    `Papers.arxiv_2504_04912.norm_sub_sq_add_norm_sub_succ_sq_le_of_isPUCSOrbit`,
    `Papers.arxiv_2504_04912.norm_sub_succ_le_of_isPUCSOrbit`.
  - Finite and infinite squared-step bounds (lines 440–449):
    `Papers.arxiv_2504_04912.sum_range_norm_sub_succ_sq_le_of_isPUCSOrbit`,
    `Papers.arxiv_2504_04912.summable_norm_sub_succ_sq_of_isPUCSOrbit`,
    `Papers.arxiv_2504_04912.tsum_norm_sub_succ_sq_le_of_isPUCSOrbit`.
  - Asymptotic regularity and multi-step bounds (`\eqref{eq:lim-0}`, lines 415–416, 451–463):
    `Papers.arxiv_2504_04912.tendsto_norm_sub_succ_of_isPUCSOrbit`,
    `Papers.arxiv_2504_04912.norm_sub_add_le_sum_range`,
    `Papers.arxiv_2504_04912.tendsto_norm_sub_add_of_isPUCSOrbit`.
  - Distance convergence to every large UCS set (`\eqref{eq:(24)}`, lines 417–420, 464–468):
    `Papers.arxiv_2504_04912.tendsto_infDist_pucsCyclePiece_of_isPUCSOrbit`,
    `Papers.arxiv_2504_04912.tendsto_infDist_ucsLargeSet_of_isPUCSOrbit`,
    `Papers.arxiv_2504_04912.pucs_tendsto_norm_sub_succ_and_infDist`,
    `Papers.arxiv_2504_04912.pucsIter_tendsto_norm_sub_succ_and_infDist`,
    `Papers.arxiv_2504_04912.pucsPostSweep_tendsto_norm_sub_succ_and_infDist`,
    `Papers.arxiv_2504_04912.exists_retained_and_pucs_tendsto_of_feasible`.
* Section 4, bounded-regularity strong convergence remark (lines 471–479, citing Bauschke and
  Borwein 1996, Definition 5.1):
  `IsFejerMonotone`, `IsFejerMonotone.isBounded_range`,
  `Papers.arxiv_2504_04912.IsFejerMonotone.exists_mem_and_tendsto_of_tendsto_infDist`,
  `IsBoundedlyRegular`, `IsBoundedlyRegular.tendsto_infDist_iInter`,
  `Papers.arxiv_2504_04912.isBoundedlyRegular_of_properSpace`,
  `IsPUCSOrbit.isFejerMonotone`, `IsPUCSOrbit.isBounded_range`,
  `Papers.arxiv_2504_04912.exists_mem_and_tendsto_of_isPUCSOrbit_of_isBoundedlyRegular`,
  `Papers.arxiv_2504_04912.exists_mem_and_tendsto_of_isPUCSOrbit_of_properSpace`.
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace Papers.arxiv_2504_04912

/-! ### Multi-step displacement bounds, Fejér monotonicity, and bounded regularity -/

section NormedAddCommGroup

variable {H : Type*} [NormedAddCommGroup H]

/-- Triangle-inequality bound for the `d`-step displacement `‖y k - y (k + d)‖` in terms of
consecutive step norms `‖y (k + j) - y (k + j + 1)‖` over `j ∈ Finset.range d`. -/
theorem norm_sub_add_le_sum_range (y : ℕ → H) (k d : ℕ) :
    ‖y k - y (k + d)‖ ≤ ∑ j ∈ Finset.range d, ‖y (k + j) - y (k + j + 1)‖ := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ← Nat.add_assoc k d 1]
    calc ‖y k - y (k + d + 1)‖
        ≤ ‖y k - y (k + d)‖ + ‖y (k + d) - y (k + d + 1)‖ :=
          norm_sub_le_norm_sub_add_norm_sub (y k) (y (k + d)) (y (k + d + 1))
      _ ≤ (∑ j ∈ Finset.range d, ‖y (k + j) - y (k + j + 1)‖) +
            ‖y (k + d) - y (k + d + 1)‖ := by gcongr

private lemma tendsto_sum_range_norm_sub_succ {y : ℕ → H}
    (hlim : Tendsto (fun k ↦ ‖y k - y (k + 1)‖) atTop (𝓝 0)) (d : ℕ) :
    Tendsto (fun k ↦ ∑ j ∈ Finset.range d, ‖y (k + j) - y (k + j + 1)‖) atTop (𝓝 0) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hd : Tendsto (fun k ↦ ‖y (k + d) - y (k + d + 1)‖) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat (f := fun n ↦ ‖y n - y (n + 1)‖) d).mpr hlim
    simpa only [Finset.sum_range_succ, add_zero] using ih.add hd

/-- A sequence `y : ℕ → H` is **Fejér monotone** with respect to a target subset `S : Set H` if
`‖y (k + 1) - z‖ ≤ ‖y k - z‖` for every `z ∈ S` and every `k : ℕ`. -/
def IsFejerMonotone (S : Set H) (y : ℕ → H) : Prop :=
  ∀ z ∈ S, ∀ k : ℕ, ‖y (k + 1) - z‖ ≤ ‖y k - z‖

/-- Defining formula for `Papers.arxiv_2504_04912.IsFejerMonotone`. -/
theorem isFejerMonotone_def (S : Set H) (y : ℕ → H) :
    IsFejerMonotone S y = ∀ z ∈ S, ∀ k : ℕ, ‖y (k + 1) - z‖ ≤ ‖y k - z‖ := rfl

@[simp, grind =]
theorem isFejerMonotone_iff {S : Set H} {y : ℕ → H} :
    IsFejerMonotone S y ↔ ∀ z ∈ S, ∀ k : ℕ, ‖y (k + 1) - z‖ ≤ ‖y k - z‖ := Iff.rfl

/-- For every anchor `z ∈ S`, the distance sequence `fun k ↦ ‖y k - z‖` of a Fejér monotone
sequence `y` is antitone. -/
theorem IsFejerMonotone.antitone_norm_sub {S : Set H} {y : ℕ → H}
    (hy : IsFejerMonotone S y) {z : H} (hz : z ∈ S) :
    Antitone (fun k ↦ ‖y k - z‖) :=
  antitone_nat_of_succ_le (hy z hz)

/-- Every iterate of a Fejér monotone sequence satisfies `‖y k - z‖ ≤ ‖y 0 - z‖` for all
`z ∈ S`. -/
theorem IsFejerMonotone.norm_sub_le_zero {S : Set H} {y : ℕ → H}
    (hy : IsFejerMonotone S y) {z : H} (hz : z ∈ S) (k : ℕ) :
    ‖y k - z‖ ≤ ‖y 0 - z‖ :=
  (hy.antitone_norm_sub hz) (Nat.zero_le k)

/-- Any sequence `y` that is Fejér monotone with respect to a nonempty set `S` has bounded range. -/
theorem IsFejerMonotone.isBounded_range {S : Set H} {y : ℕ → H}
    (hy : IsFejerMonotone S y) (hS : S.Nonempty) :
    Bornology.IsBounded (Set.range y) := by
  obtain ⟨z, hz⟩ := hS
  rw [Metric.isBounded_iff]
  refine ⟨2 * ‖y 0 - z‖, ?_⟩
  rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩
  have hj : ‖y j - z‖ ≤ ‖y 0 - z‖ := hy.norm_sub_le_zero hz j
  have hk : ‖y k - z‖ ≤ ‖y 0 - z‖ := hy.norm_sub_le_zero hz k
  rw [dist_eq_norm]
  calc ‖y j - y k‖
      ≤ ‖y j - z‖ + ‖z - y k‖ := norm_sub_le_norm_sub_add_norm_sub (y j) z (y k)
    _ = ‖y j - z‖ + ‖y k - z‖ := by rw [norm_sub_rev z (y k)]
    _ ≤ 2 * ‖y 0 - z‖ := by linarith

/-- A finite family of subsets `S : Fin m → Set H` is **boundedly regular** if on every bounded set
`B : Set H`, smallness of the individual infimum distances `Metric.infDist x (S i)` uniformly
implies smallness of `Metric.infDist x (⋂ i, S i)`. -/
def IsBoundedlyRegular {m : ℕ} (S : Fin m → Set H) : Prop :=
  ∀ B : Set H, Bornology.IsBounded B →
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ B,
      (∀ i : Fin m, Metric.infDist x (S i) ≤ δ) → Metric.infDist x (⋂ i : Fin m, S i) ≤ ε

/-- Defining formula for `Papers.arxiv_2504_04912.IsBoundedlyRegular`. -/
theorem isBoundedlyRegular_def {m : ℕ} (S : Fin m → Set H) :
    IsBoundedlyRegular S =
      (∀ B : Set H, Bornology.IsBounded B →
        ∀ ε > 0, ∃ δ > 0, ∀ x ∈ B,
          (∀ i : Fin m, Metric.infDist x (S i) ≤ δ) →
            Metric.infDist x (⋂ i : Fin m, S i) ≤ ε) := rfl

@[simp, grind =]
theorem isBoundedlyRegular_iff {m : ℕ} {S : Fin m → Set H} :
    IsBoundedlyRegular S ↔
      ∀ B : Set H, Bornology.IsBounded B →
        ∀ ε > 0, ∃ δ > 0, ∀ x ∈ B,
          (∀ i : Fin m, Metric.infDist x (S i) ≤ δ) →
            Metric.infDist x (⋂ i : Fin m, S i) ≤ ε := Iff.rfl

/-- Under `IsBoundedlyRegular S`, any bounded sequence `y` whose infimum distances to each `S i`
tend to `0` also satisfies `Metric.infDist (y k) (⋂ i, S i) → 0`. -/
theorem IsBoundedlyRegular.tendsto_infDist_iInter {m : ℕ} {S : Fin m → Set H}
    (hreg : IsBoundedlyRegular S) {y : ℕ → H} (hbdd : Bornology.IsBounded (Set.range y))
    (hlim : ∀ i : Fin m, Tendsto (fun k ↦ Metric.infDist (y k) (S i)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ Metric.infDist (y k) (⋂ i : Fin m, S i)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hreg (Set.range y) hbdd (ε / 2) (half_pos hε)
  have hev : ∀ᶠ k in atTop, ∀ i : Fin m, Metric.infDist (y k) (S i) ≤ δ := by
    rw [Filter.eventually_all]
    intro i
    exact ((tendsto_order.mp (hlim i)).2 δ hδ_pos).mono fun _ hk ↦ hk.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun k hk ↦ ?_⟩
  have hle : Metric.infDist (y k) (⋂ i : Fin m, S i) ≤ ε / 2 :=
    hδ (y k) (Set.mem_range_self k) (hN k hk)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  linarith

end NormedAddCommGroup

/-! ### Strong convergence of Fejér monotone sequences and proper-space bounded regularity -/

section CompleteNormedAddCommGroup

variable {H : Type*} [NormedAddCommGroup H] [CompleteSpace H]

/-- In a complete normed additive group, if `y` is Fejér monotone with respect to a nonempty closed
set `S` and `Metric.infDist (y k) S → 0`, then `y` converges in norm to some `xStar ∈ S`. -/
theorem IsFejerMonotone.exists_mem_and_tendsto_of_tendsto_infDist {S : Set H} {y : ℕ → H}
    (hS_ne : S.Nonempty) (hS_cl : IsClosed S) (hy : IsFejerMonotone S y)
    (hlim : Tendsto (fun k ↦ Metric.infDist (y k) S) atTop (𝓝 0)) :
    ∃ xStar ∈ S, Tendsto y atTop (𝓝 xStar) := by
  have hcauchy : CauchySeq y := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hev : ∀ᶠ k in atTop, Metric.infDist (y k) S < ε / 2 :=
      (tendsto_order.mp hlim).2 (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := hev.exists
    obtain ⟨z, hzS, hyz⟩ := (Metric.infDist_lt_iff hS_ne).mp hN
    rw [dist_eq_norm] at hyz
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    have hj_le : ‖y j - z‖ ≤ ‖y N - z‖ := (hy.antitone_norm_sub hzS) hj
    have hk_le : ‖y k - z‖ ≤ ‖y N - z‖ := (hy.antitone_norm_sub hzS) hk
    rw [dist_eq_norm]
    calc ‖y j - y k‖
        ≤ ‖y j - z‖ + ‖z - y k‖ := norm_sub_le_norm_sub_add_norm_sub (y j) z (y k)
      _ = ‖y j - z‖ + ‖y k - z‖ := by rw [norm_sub_rev z (y k)]
      _ < ε := by linarith
  obtain ⟨xStar, hx_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hcont : Tendsto (fun k ↦ Metric.infDist (y k) S) atTop (𝓝 (Metric.infDist xStar S)) :=
    ((Metric.continuous_infDist_pt S).tendsto xStar).comp hx_lim
  have hzero : Metric.infDist xStar S = 0 := tendsto_nhds_unique hcont hlim
  exact ⟨xStar, (hS_cl.mem_iff_infDist_zero hS_ne).mpr hzero, hx_lim⟩

end CompleteNormedAddCommGroup

section ProperNormedAddCommGroup

variable {H : Type*} [NormedAddCommGroup H] [ProperSpace H]

/-- In a proper normed additive group, every finite family `S : Fin m → Set H` of closed subsets
with nonempty intersection `(⋂ i, S i).Nonempty` is boundedly regular. -/
theorem isBoundedlyRegular_of_properSpace {m : ℕ} {S : Fin m → Set H}
    (hcl : ∀ i : Fin m, IsClosed (S i)) (hne : (⋂ i : Fin m, S i).Nonempty) :
    IsBoundedlyRegular S := by
  intro B hbdd ε hε
  rcases B.eq_empty_or_nonempty with rfl | _
  · exact ⟨1, zero_lt_one, by simp⟩
  by_contra hnot
  push Not at hnot
  choose x hx_mem hx_le hx_gt using fun n : ℕ ↦
    hnot (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨z, -, φ, hφ_mono, hφ_lim⟩ :=
    hbdd.isCompact_closure.tendsto_subseq fun n ↦ subset_closure (hx_mem n)
  have h1_lim : Tendsto (fun n : ℕ ↦ 1 / (((φ n : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
  have hz_inter : z ∈ ⋂ i : Fin m, S i := by
    refine Set.mem_iInter.mpr fun i ↦ ?_
    have hSi_ne : (S i).Nonempty := hne.mono (Set.iInter_subset S i)
    have hinf_lim : Tendsto (fun n ↦ Metric.infDist (x (φ n)) (S i)) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun n ↦ hx_le (φ n) i) h1_lim
    have hinf_cont : Tendsto (fun n ↦ Metric.infDist (x (φ n)) (S i)) atTop
        (𝓝 (Metric.infDist z (S i))) :=
      ((Metric.continuous_infDist_pt (S i)).tendsto z).comp hφ_lim
    exact ((hcl i).mem_iff_infDist_zero hSi_ne).mpr (tendsto_nhds_unique hinf_cont hinf_lim)
  have hinter_cont : Tendsto (fun n ↦ Metric.infDist (x (φ n)) (⋂ i : Fin m, S i)) atTop
      (𝓝 (Metric.infDist z (⋂ i : Fin m, S i))) :=
    ((Metric.continuous_infDist_pt (⋂ i : Fin m, S i)).tendsto z).comp hφ_lim
  rw [Metric.infDist_zero_of_mem hz_inter] at hinter_cont
  have hε_le : ε ≤ 0 := ge_of_tendsto' hinter_cont fun n ↦ (hx_gt (φ n)).le
  linarith

end ProperNormedAddCommGroup

/-! ### PUCS asymptotic regularity, distance convergence, and bounded-regularity convergence -/

section CompleteSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Stepwise Fejér / Pythagorean decrease along a PUCS orbit: for every feasible anchor
`z ∈ ucsIntersection C ∩ C ⟨0, hC.pos⟩ r` and every step `k : ℕ`,
`‖z - y (k + 1)‖ ^ 2 + ‖y k - y (k + 1)‖ ^ 2 ≤ ‖z - y k‖ ^ 2`. -/
theorem norm_sub_sq_add_norm_sub_succ_sq_le_of_isPUCSOrbit {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hcond : IsPieceSelective C) {r : Fin (numPieces ⟨0, hC.pos⟩)} {z : H}
    (hz : z ∈ ucsIntersection C ∩ C ⟨0, hC.pos⟩ r) {y : ℕ → H}
    (hy : IsPUCSOrbit hC.pos C r y) (k : ℕ) :
    ‖z - y (k + 1)‖ ^ 2 + ‖y k - y (k + 1)‖ ^ 2 ≤ ‖z - y k‖ ^ 2 := by
  have hz_mem : z ∈ C (cyclicControl hC.pos (k + 1)) (pucsPieceIndex hC hcond r (k + 1)) :=
    mem_piece_pucsPieceIndex_of_mem_ucsIntersection_inter hC hcond hz (k + 1)
  rw [hy.succ_eq_ucsPieceProj hC hcond k]
  exact norm_sub_ucsPieceProj_sq_add_le (hC.decomp (cyclicControl hC.pos (k + 1)))
    (pucsPieceIndex hC hcond r (k + 1)) (y k) hz_mem

/-- Monotone non-increase of the anchor distance `‖z - y k‖` along a PUCS orbit for every
`z ∈ ucsIntersection C ∩ C ⟨0, hC.pos⟩ r`. -/
theorem norm_sub_succ_le_of_isPUCSOrbit {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hcond : IsPieceSelective C) {r : Fin (numPieces ⟨0, hC.pos⟩)} {z : H}
    (hz : z ∈ ucsIntersection C ∩ C ⟨0, hC.pos⟩ r) {y : ℕ → H}
    (hy : IsPUCSOrbit hC.pos C r y) (k : ℕ) :
    ‖z - y (k + 1)‖ ≤ ‖z - y k‖ := by
  have hsq := norm_sub_sq_add_norm_sub_succ_sq_le_of_isPUCSOrbit hC hcond hz hy k
  have hle_sq : ‖z - y (k + 1)‖ ^ 2 ≤ ‖z - y k‖ ^ 2 := by
    linarith [sq_nonneg ‖y k - y (k + 1)‖]
  by_contra! hlt
  nlinarith [norm_nonneg (z - y (k + 1)), norm_nonneg (z - y k)]

private lemma norm_sub_sq_add_sum_range_le {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hcond : IsPieceSelective C) {r : Fin (numPieces ⟨0, hC.pos⟩)} {z : H}
    (hz : z ∈ ucsIntersection C ∩ C ⟨0, hC.pos⟩ r) {y : ℕ → H}
    (hy : IsPUCSOrbit hC.pos C r y) (N : ℕ) :
    ‖z - y N‖ ^ 2 + ∑ k ∈ Finset.range N, ‖y k - y (k + 1)‖ ^ 2 ≤ ‖z - y 0‖ ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    linarith [norm_sub_sq_add_norm_sub_succ_sq_le_of_isPUCSOrbit hC hcond hz hy N]

/-- Finite telescoping bound on squared consecutive step norms along a PUCS orbit: for every
`z ∈ ucsIntersection C ∩ C ⟨0, hC.pos⟩ r` and `N : ℕ`,
`∑ k ∈ Finset.range N, ‖y k - y (k + 1)‖ ^ 2 ≤ ‖z - y 0‖ ^ 2`. -/
theorem sum_range_norm_sub_succ_sq_le_of_isPUCSOrbit {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hcond : IsPieceSelective C) {r : Fin (numPieces ⟨0, hC.pos⟩)} {z : H}
    (hz : z ∈ ucsIntersection C ∩ C ⟨0, hC.pos⟩ r) {y : ℕ → H}
    (hy : IsPUCSOrbit hC.pos C r y) (N : ℕ) :
    ∑ k ∈ Finset.range N, ‖y k - y (k + 1)‖ ^ 2 ≤ ‖z - y 0‖ ^ 2 := by
  linarith [norm_sub_sq_add_sum_range_le hC hcond hz hy N, sq_nonneg ‖z - y N‖]

/-- Square-summability of consecutive displacements `‖y k - y (k + 1)‖ ^ 2` along any PUCS orbit
admitting a feasible point `z ∈ ucsIntersection C ∩ C ⟨0, hC.pos⟩ r`. -/
theorem summable_norm_sub_succ_sq_of_isPUCSOrbit {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hcond : IsPieceSelective C) {r : Fin (numPieces ⟨0, hC.pos⟩)} {z : H}
    (hz : z ∈ ucsIntersection C ∩ C ⟨0, hC.pos⟩ r) {y : ℕ → H}
    (hy : IsPUCSOrbit hC.pos C r y) :
    Summable (fun k ↦ ‖y k - y (k + 1)‖ ^ 2) :=
  summable_of_sum_range_le (fun _ ↦ sq_nonneg _)
    (sum_range_norm_sub_succ_sq_le_of_isPUCSOrbit hC hcond hz hy)

/-- Infinite-series bound `∑' k, ‖y k - y (k + 1)‖ ^ 2 ≤ ‖z - y 0‖ ^ 2` along any PUCS orbit with
feasible anchor `z ∈ ucsIntersection C ∩ C ⟨0, hC.pos⟩ r`. -/
theorem tsum_norm_sub_succ_sq_le_of_isPUCSOrbit {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hcond : IsPieceSelective C) {r : Fin (numPieces ⟨0, hC.pos⟩)} {z : H}
    (hz : z ∈ ucsIntersection C ∩ C ⟨0, hC.pos⟩ r) {y : ℕ → H}
    (hy : IsPUCSOrbit hC.pos C r y) :
    (∑' k : ℕ, ‖y k - y (k + 1)‖ ^ 2) ≤ ‖z - y 0‖ ^ 2 :=
  le_of_tendsto' (summable_norm_sub_succ_sq_of_isPUCSOrbit hC hcond hz hy).hasSum.tendsto_sum_nat
    (sum_range_norm_sub_succ_sq_le_of_isPUCSOrbit hC hcond hz hy)

/-- Asymptotic regularity of PUCS orbits: when `ucsIntersection C ∩ C ⟨0, hC.pos⟩ r` is nonempty,
`‖y k - y (k + 1)‖ → 0` as `k → ∞`. -/
theorem tendsto_norm_sub_succ_of_isPUCSOrbit {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hcond : IsPieceSelective C) {r : Fin (numPieces ⟨0, hC.pos⟩)}
    (hr : (ucsIntersection C ∩ C ⟨0, hC.pos⟩ r).Nonempty) {y : ℕ → H}
    (hy : IsPUCSOrbit hC.pos C r y) :
    Tendsto (fun k ↦ ‖y k - y (k + 1)‖) atTop (𝓝 0) := by
  obtain ⟨z, hz⟩ := hr
  have hsq : Tendsto (fun k ↦ ‖y k - y (k + 1)‖ ^ 2) atTop (𝓝 0) :=
    (summable_norm_sub_succ_sq_of_isPUCSOrbit hC hcond hz hy).tendsto_atTop_zero
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- Fixed-horizon asymptotic regularity of PUCS orbits: for every `d : ℕ`, `‖y k - y (k + d)‖ → 0`
as `k → ∞` whenever `ucsIntersection C ∩ C ⟨0, hC.pos⟩ r` is nonempty. -/
theorem tendsto_norm_sub_add_of_isPUCSOrbit {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hcond : IsPieceSelective C) {r : Fin (numPieces ⟨0, hC.pos⟩)}
    (hr : (ucsIntersection C ∩ C ⟨0, hC.pos⟩ r).Nonempty) {y : ℕ → H}
    (hy : IsPUCSOrbit hC.pos C r y) (d : ℕ) :
    Tendsto (fun k ↦ ‖y k - y (k + d)‖) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ norm_sub_add_le_sum_range y k d)
    (tendsto_sum_range_norm_sub_succ (tendsto_norm_sub_succ_of_isPUCSOrbit hC hcond hr hy) d)

/-- Along any PUCS orbit with `(ucsIntersection C ∩ C ⟨0, hC.pos⟩ r).Nonempty`, the infimum
distance `Metric.infDist (y k) (C i (pucsCyclePiece hC hcond r i))` to each active cycle piece
converges to `0`. -/
theorem tendsto_infDist_pucsCyclePiece_of_isPUCSOrbit {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hcond : IsPieceSelective C) {r : Fin (numPieces ⟨0, hC.pos⟩)}
    (hr : (ucsIntersection C ∩ C ⟨0, hC.pos⟩ r).Nonempty) {y : ℕ → H}
    (hy : IsPUCSOrbit hC.pos C r y) (i : Fin m) :
    Tendsto (fun k ↦ Metric.infDist (y k) (C i (pucsCyclePiece hC hcond r i))) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun k ↦ ?_)
    (tendsto_sum_range_norm_sub_succ (tendsto_norm_sub_succ_of_isPUCSOrbit hC hcond hr hy) m)
  let t : ℕ := (i.val + m - k % m) % m
  have ht_lt : t < m := Nat.mod_lt _ hC.pos
  have hk_mod_lt : k % m < m := Nat.mod_lt k hC.pos
  have hmod : (k + t) % m = i.val := by
    have hsum : (i.val + m - k % m) + k % m = i.val + m := by omega
    calc (k + t) % m
        = (k % m + t % m) % m := Nat.add_mod k t m
      _ = (t % m + k % m) % m := by rw [Nat.add_comm (k % m)]
      _ = (t + k % m) % m := Nat.mod_add_mod t m (k % m)
      _ = ((i.val + m - k % m) + k % m) % m := Nat.mod_add_mod _ m (k % m)
      _ = (i.val + m) % m := by rw [hsum]
      _ = i.val % m := Nat.add_mod_right i.val m
      _ = i.val := Nat.mod_eq_of_lt i.isLt
  have hdiv : (k + t) / m * m + i.val = k + t := by
    have hdm := Nat.div_add_mod (k + t) m
    rw [Nat.mul_comm, hmod] at hdm
    exact hdm
  have hmem : y (k + t) ∈ C i (pucsCyclePiece hC hcond r i) := by
    rw [← hdiv]
    exact hy.mem_pucsCyclePiece_of_inter_nonempty hr ((k + t) / m) i
  calc Metric.infDist (y k) (C i (pucsCyclePiece hC hcond r i))
      ≤ dist (y k) (y (k + t)) := Metric.infDist_le_dist_of_mem hmem
    _ = ‖y k - y (k + t)‖ := dist_eq_norm (y k) (y (k + t))
    _ ≤ ∑ j ∈ Finset.range t, ‖y (k + j) - y (k + j + 1)‖ := norm_sub_add_le_sum_range y k t
    _ ≤ ∑ j ∈ Finset.range m, ‖y (k + j) - y (k + j + 1)‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht_lt.le) fun _ _ _ ↦
          norm_nonneg _

/-- Along any PUCS orbit with `(ucsIntersection C ∩ C ⟨0, hC.pos⟩ r).Nonempty`, the infimum
distance `Metric.infDist (y k) (ucsLargeSet C i)` to every large UCS set `i : Fin m` converges to
`0`. -/
theorem tendsto_infDist_ucsLargeSet_of_isPUCSOrbit {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hcond : IsPieceSelective C) {r : Fin (numPieces ⟨0, hC.pos⟩)}
    (hr : (ucsIntersection C ∩ C ⟨0, hC.pos⟩ r).Nonempty) {y : ℕ → H}
    (hy : IsPUCSOrbit hC.pos C r y) (i : Fin m) :
    Tendsto (fun k ↦ Metric.infDist (y k) (ucsLargeSet C i)) atTop (𝓝 0) := by
  have hsub : C i (pucsCyclePiece hC hcond r i) ⊆ ucsLargeSet C i := fun _ hx ↦
    mem_ucsLargeSet_iff.mpr ⟨pucsCyclePiece hC hcond r i, hx⟩
  have hne : (C i (pucsCyclePiece hC hcond r i)).Nonempty :=
    (hC.decomp i).nonempty (pucsCyclePiece hC hcond r i)
  exact squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
    (fun k ↦ Metric.infDist_le_infDist_of_subset hsub hne)
    (tendsto_infDist_pucsCyclePiece_of_isPUCSOrbit hC hcond hr hy i)

/-- **PUCS asymptotic regularity and UCS distance convergence**: under `IsUCSFamily C`,
`IsPieceSelective C`, and `(ucsIntersection C ∩ C ⟨0, hC.pos⟩ r).Nonempty`, every PUCS orbit `y`
satisfies both `‖y k - y (k + 1)‖ → 0` and `Metric.infDist (y k) (ucsLargeSet C i) → 0` for all
`i : Fin m`. -/
theorem pucs_tendsto_norm_sub_succ_and_infDist {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hcond : IsPieceSelective C) {r : Fin (numPieces ⟨0, hC.pos⟩)}
    (hr : (ucsIntersection C ∩ C ⟨0, hC.pos⟩ r).Nonempty) {y : ℕ → H}
    (hy : IsPUCSOrbit hC.pos C r y) :
    Tendsto (fun k ↦ ‖y k - y (k + 1)‖) atTop (𝓝 0) ∧
      ∀ i : Fin m, Tendsto (fun k ↦ Metric.infDist (y k) (ucsLargeSet C i)) atTop (𝓝 0) :=
  ⟨tendsto_norm_sub_succ_of_isPUCSOrbit hC hcond hr hy,
    tendsto_infDist_ucsLargeSet_of_isPUCSOrbit hC hcond hr hy⟩

/-- Specialization of PUCS convergence to the explicit iterate sequence `pucsIter hC hcond r y₀`
for any initial point `y₀ ∈ C ⟨0, hC.pos⟩ r` when
`(ucsIntersection C ∩ C ⟨0, hC.pos⟩ r).Nonempty`. -/
theorem pucsIter_tendsto_norm_sub_succ_and_infDist {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hcond : IsPieceSelective C) {r : Fin (numPieces ⟨0, hC.pos⟩)}
    (hr : (ucsIntersection C ∩ C ⟨0, hC.pos⟩ r).Nonempty) {y₀ : H}
    (hy₀ : y₀ ∈ C ⟨0, hC.pos⟩ r) :
    Tendsto (fun k ↦ ‖pucsIter hC hcond r y₀ k - pucsIter hC hcond r y₀ (k + 1)‖) atTop (𝓝 0) ∧
      ∀ i : Fin m,
        Tendsto (fun k ↦ Metric.infDist (pucsIter hC hcond r y₀ k) (ucsLargeSet C i))
          atTop (𝓝 0) :=
  pucs_tendsto_norm_sub_succ_and_infDist hC hcond hr (isPUCSOrbit_pucsIter hC hcond hy₀)

/-- Post-first-sweep convergence: when `(ucsIntersection C ∩ C ⟨0, hC.pos⟩ r).Nonempty`, `r` lies
in `pucsRetainedSet hC hcond` and the reset sequence `fun k ↦ y (k + m)` satisfies both asymptotic
regularity and vanishing distance to every `ucsLargeSet C i`. -/
theorem pucsPostSweep_tendsto_norm_sub_succ_and_infDist {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hcond : IsPieceSelective C) {r : Fin (numPieces ⟨0, hC.pos⟩)}
    (hr : (ucsIntersection C ∩ C ⟨0, hC.pos⟩ r).Nonempty) {y : ℕ → H}
    (hy : IsPUCSOrbit hC.pos C r y) :
    r ∈ pucsRetainedSet hC hcond ∧
      Tendsto (fun k ↦ ‖y (k + m) - y (k + 1 + m)‖) atTop (𝓝 0) ∧
      ∀ i : Fin m,
        Tendsto (fun k ↦ Metric.infDist (y (k + m)) (ucsLargeSet C i)) atTop (𝓝 0) := by
  have hret : r ∈ pucsRetainedSet hC hcond := mem_pucsRetainedSet_of_inter_nonempty hC hcond hr
  exact ⟨hret, pucs_tendsto_norm_sub_succ_and_infDist hC hcond hr
    (hy.shift_of_mem_pucsRetainedSet hret)⟩

/-- Whenever the UCS feasibility problem is feasible (`(ucsIntersection C).Nonempty`) and
`IsPieceSelective C` holds, there exists a retained initial piece `r ∈ pucsRetainedSet hC hcond`
with `(ucsIntersection C ∩ C ⟨0, hC.pos⟩ r).Nonempty` along which every PUCS orbit satisfies
`‖y k - y (k + 1)‖ → 0` and `Metric.infDist (y k) (ucsLargeSet C i) → 0` for all `i : Fin m`. -/
theorem exists_retained_and_pucs_tendsto_of_feasible {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hcond : IsPieceSelective C) (hfeas : (ucsIntersection C).Nonempty) :
    ∃ r ∈ pucsRetainedSet hC hcond,
      (ucsIntersection C ∩ C ⟨0, hC.pos⟩ r).Nonempty ∧
      ∀ {y : ℕ → H}, IsPUCSOrbit hC.pos C r y →
        Tendsto (fun k ↦ ‖y k - y (k + 1)‖) atTop (𝓝 0) ∧
          ∀ i : Fin m, Tendsto (fun k ↦ Metric.infDist (y k) (ucsLargeSet C i)) atTop (𝓝 0) := by
  obtain ⟨z, hz⟩ := hfeas
  obtain ⟨r, hzr⟩ := mem_ucsLargeSet_iff.mp (mem_ucsIntersection_iff.mp hz ⟨0, hC.pos⟩)
  have hr : (ucsIntersection C ∩ C ⟨0, hC.pos⟩ r).Nonempty := ⟨z, hz, hzr⟩
  exact ⟨r, mem_pucsRetainedSet_of_inter_nonempty hC hcond hr, hr,
    fun hy ↦ pucs_tendsto_norm_sub_succ_and_infDist hC hcond hr hy⟩

/-- Every PUCS orbit is Fejér monotone with respect to the feasible branch
`ucsIntersection C ∩ C ⟨0, hC.pos⟩ r`. -/
theorem IsPUCSOrbit.isFejerMonotone {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hcond : IsPieceSelective C) {r : Fin (numPieces ⟨0, hC.pos⟩)} {y : ℕ → H}
    (hy : IsPUCSOrbit hC.pos C r y) :
    IsFejerMonotone (ucsIntersection C ∩ C ⟨0, hC.pos⟩ r) y := by
  intro z hz k
  rw [norm_sub_rev (y (k + 1)) z, norm_sub_rev (y k) z]
  exact norm_sub_succ_le_of_isPUCSOrbit hC hcond hz hy k

/-- When `(ucsIntersection C ∩ C ⟨0, hC.pos⟩ r).Nonempty`, every PUCS orbit starting in piece `r`
has bounded range. -/
theorem IsPUCSOrbit.isBounded_range {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hcond : IsPieceSelective C) {r : Fin (numPieces ⟨0, hC.pos⟩)}
    (hr : (ucsIntersection C ∩ C ⟨0, hC.pos⟩ r).Nonempty) {y : ℕ → H}
    (hy : IsPUCSOrbit hC.pos C r y) :
    Bornology.IsBounded (Set.range y) :=
  (hy.isFejerMonotone hC hcond).isBounded_range hr

/-- **Strong convergence of PUCS orbits under bounded regularity**: if the active cycle pieces
`fun i ↦ C i (pucsCyclePiece hC hcond r i)` form a boundedly regular family and
`ucsIntersection C ∩ C ⟨0, hC.pos⟩ r` is nonempty, then every PUCS orbit `y` converges in norm to
some feasible point `xStar ∈ ucsIntersection C ∩ C ⟨0, hC.pos⟩ r`. -/
theorem exists_mem_and_tendsto_of_isPUCSOrbit_of_isBoundedlyRegular {m : ℕ}
    {numPieces : Fin m → ℕ} {C : ∀ i : Fin m, Fin (numPieces i) → Set H}
    (hC : IsUCSFamily C) (hcond : IsPieceSelective C) {r : Fin (numPieces ⟨0, hC.pos⟩)}
    (hr : (ucsIntersection C ∩ C ⟨0, hC.pos⟩ r).Nonempty)
    (hreg : IsBoundedlyRegular (fun i : Fin m ↦ C i (pucsCyclePiece hC hcond r i)))
    {y : ℕ → H} (hy : IsPUCSOrbit hC.pos C r y) :
    ∃ xStar ∈ ucsIntersection C ∩ C ⟨0, hC.pos⟩ r, Tendsto y atTop (𝓝 xStar) := by
  have hlim_inter :
      Tendsto (fun k ↦ Metric.infDist (y k) (ucsIntersection C ∩ C ⟨0, hC.pos⟩ r))
        atTop (𝓝 0) := by
    rw [ucsIntersection_inter_piece_eq_iInter hC hcond r]
    exact hreg.tendsto_infDist_iInter (hy.isBounded_range hC hcond hr)
      (tendsto_infDist_pucsCyclePiece_of_isPUCSOrbit hC hcond hr hy)
  exact (hy.isFejerMonotone hC hcond).exists_mem_and_tendsto_of_tendsto_infDist hr
    (isClosed_ucsIntersection_inter_piece hC r) hlim_inter

end CompleteSpace

/-! ### Unconditional strong convergence of PUCS orbits in proper real Hilbert spaces -/

section ProperSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H]

/-- In any proper real Hilbert space, whenever `ucsIntersection C ∩ C ⟨0, hC.pos⟩ r` is nonempty,
every PUCS orbit `y` converges in norm to a point `xStar ∈ ucsIntersection C ∩ C ⟨0, hC.pos⟩ r`. -/
theorem exists_mem_and_tendsto_of_isPUCSOrbit_of_properSpace {m : ℕ}
    {numPieces : Fin m → ℕ} {C : ∀ i : Fin m, Fin (numPieces i) → Set H}
    (hC : IsUCSFamily C) (hcond : IsPieceSelective C) {r : Fin (numPieces ⟨0, hC.pos⟩)}
    (hr : (ucsIntersection C ∩ C ⟨0, hC.pos⟩ r).Nonempty)
    {y : ℕ → H} (hy : IsPUCSOrbit hC.pos C r y) :
    ∃ xStar ∈ ucsIntersection C ∩ C ⟨0, hC.pos⟩ r, Tendsto y atTop (𝓝 xStar) := by
  have hreg : IsBoundedlyRegular (fun i : Fin m ↦ C i (pucsCyclePiece hC hcond r i)) :=
    isBoundedlyRegular_of_properSpace
      (fun i ↦ (hC.decomp i).isClosed (pucsCyclePiece hC hcond r i))
      (nonempty_iInter_pucsCyclePiece_of_inter_nonempty hC hcond hr)
  exact exists_mem_and_tendsto_of_isPUCSOrbit_of_isBoundedlyRegular hC hcond hr hreg hy

end ProperSpace

end Papers.arxiv_2504_04912
