module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saber Jafarizadeh, "Fastest mixing
   reversible Markov chain on friendship graph: Trade-off between transition probabilities among
   friends and convergence rate", arXiv:2501.02117 (v1), https://arxiv.org/abs/2501.02117, DOI:
   https://doi.org/10.1016/j.sysconle.2019.07.001. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02117.ThreeOrMoreBlades
public import Papers.arxiv_2501_02117.StarSdpKkt

/-!
# General-$\pi$ Spanning-Star Counterexamples and Odd-$m$ Rank-1 Dual Infeasibility

This module proves, under strictly standard Lean axioms, three remaining counterexamples for the
$m \ge 3$ analysis of Section 3 and Section 4.1 of Saber Jafarizadeh, *"Fastest mixing reversible
Markov chain on friendship graph: Trade-off between transition probabilities among friends and
convergence rate"* (arXiv:2501.02117v1):
* `erratum_m3_unbalanced_qf_zero_interior`, `erratum_m3_unbalanced_qf_zero_non_interior`: even on
  the spanning star ($q_F = 0$), unbalanced spoke weights strictly improve upon the paper's
  `starThreePlusSlem` formulas when blade leaf weights are asymmetric ($\pi_{2i-1} \ne \pi_{2i}$).
* `erratum_m3_rank1_dual_infeasible`: even under `HasEqualBladeSums π` ($\pi = (6,1,1,1,1,1,1)$)
  in the interior regime $\Pi < 2\pi_0$ with $0 < q_{F, i} < L_i(\pi)$, the primal star SDP is
  feasible at $s^* = 1/3$ while the rank-1 dual `StarDualVar 3` has no zero-gap dual witness.
-/

public section

open Matrix Finset

namespace Papers.arxiv_2501_02117

/-! ### Helper Matrix and Rayleigh Criterion for $m = 3$ Spanning Stars -/

private theorem bL0_e2 : bladeLeft (m := 3) 0 = 1 := rfl
private theorem bR0_e2 : bladeRight (m := 3) 0 = 2 := rfl
private theorem bL1_e2 : bladeLeft (m := 3) 1 = 3 := rfl
private theorem bR1_e2 : bladeRight (m := 3) 1 = 4 := rfl
private theorem bL2_e2 : bladeLeft (m := 3) 2 = 5 := rfl
private theorem bR2_e2 : bladeRight (m := 3) 2 = 6 := rfl

private theorem blade_sum_fin3_e2 (π : Fin (2 * 3 + 1) → ℝ) :
    (∑ i : Fin 3, (π (bladeLeft i) + π (bladeRight i))) =
      π 1 + π 2 + π 3 + π 4 + π 5 + π 6 := by
  rw [Fin.sum_univ_three, bL0_e2, bR0_e2, bL1_e2, bR1_e2, bL2_e2, bR2_e2]; ring

private theorem sum_fin7 (f : Fin (2 * 3 + 1) → ℝ) :
    (∑ v : Fin (2 * 3 + 1), f v) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  rw [sum_fin_two_mul_add_one, Fin.sum_univ_three, centerVertex_eq_zero,
    bL0_e2, bR0_e2, bL1_e2, bR1_e2, bL2_e2, bR2_e2]
  ring

private def fin7StarSpoke (w : Fin (2 * 3 + 1) → ℝ) :
    Matrix (Fin (2 * 3 + 1)) (Fin (2 * 3 + 1)) ℝ :=
  Matrix.of fun u v ↦
    if u = 0 ∧ v ≠ 0 then w v else if v = 0 ∧ u ≠ 0 then w u else 0

private theorem fin7StarSpoke_isSymm (w : Fin (2 * 3 + 1) → ℝ) : (fin7StarSpoke w).IsSymm := by
  ext u v; simp only [transpose_apply, fin7StarSpoke, of_apply]
  by_cases hu : u = 0 <;> by_cases hv : v = 0 <;> simp [hu, hv]

private theorem fin7StarSpoke_zero_apply (w : Fin (2 * 3 + 1) → ℝ) (v : Fin (2 * 3 + 1)) :
    fin7StarSpoke w 0 v = if v = 0 then 0 else w v := by
  dsimp [fin7StarSpoke]; by_cases hv : v = 0 <;> simp [hv]

private theorem fin7StarSpoke_nz_apply (w : Fin (2 * 3 + 1) → ℝ) {u : Fin (2 * 3 + 1)}
    (hu : u ≠ 0) (v : Fin (2 * 3 + 1)) :
    fin7StarSpoke w u v = if v = 0 then w u else 0 := by
  dsimp [fin7StarSpoke]; by_cases hv : v = 0 <;> simp [hu, hv]

private theorem fin7StarSpoke_feasible {π w : Fin (2 * 3 + 1) → ℝ}
    (hw : ∀ v : Fin (2 * 3 + 1), 0 ≤ w v)
    (h0 : w 1 + w 2 + w 3 + w 4 + w 5 + w 6 ≤ π 0)
    (hleaf : ∀ v : Fin (2 * 3 + 1), v ≠ 0 → w v ≤ π v) :
    IsFeasibleGivenFriends π 0 (fin7StarSpoke w) := by
  rw [isFeasibleGivenFriends_def]
  refine ⟨⟨fin7StarSpoke_isSymm w, fun u v ↦ ?_, fun u v hnadj ↦ ?_, fun u ↦ ?_⟩, fun i ↦ ?_⟩
  · dsimp [fin7StarSpoke]; split_ifs <;> [exact hw _; exact hw _; exact le_rfl]
  · dsimp [fin7StarSpoke]; split_ifs with h1 h2
    · have h1a : u = centerVertex 3 := h1.1.trans (centerVertex_eq_zero 3).symm
      have h1b : v ≠ centerVertex 3 := fun h ↦ h1.2 (h.trans (centerVertex_eq_zero 3))
      exact absurd ((friendshipGraph_adj_center v).mpr h1b) (h1a ▸ hnadj)
    · have h2a : v = centerVertex 3 := h2.1.trans (centerVertex_eq_zero 3).symm
      have h2b : u ≠ centerVertex 3 := fun h ↦ h2.2 (h.trans (centerVertex_eq_zero 3))
      exact absurd ((friendshipGraph_adj_center_right u).mpr h2b) (h2a ▸ hnadj)
    · rfl
  · by_cases hu : u = 0
    · subst hu; rw [Finset.sum_filter, sum_fin7]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, fin7StarSpoke_zero_apply]
      have hne : ∀ v : Fin (2 * 3 + 1), v ≠ 0 →
          (if v ≠ 0 then if v = 0 then 0 else w v else 0) = w v := fun v hv ↦ by simp [hv]
      rw [hne 1 (by decide), hne 2 (by decide), hne 3 (by decide), hne 4 (by decide),
        hne 5 (by decide), hne 6 (by decide), zero_add]
      exact h0
    · rw [Finset.sum_filter, Finset.sum_eq_single 0]
      · simp only [ne_eq, Ne.symm hu, ↓reduceIte, fin7StarSpoke_nz_apply w hu 0]
        exact hleaf u hu
      · intro k _ hk; simp only [fin7StarSpoke_nz_apply w hu k, hk, ↓reduceIte, ite_self]
      · intro h; exact absurd (Finset.mem_univ 0) h
  · simp [fin7StarSpoke]

private theorem dotProduct_symmLaplacian_fin7StarSpoke (w x : Fin (2 * 3 + 1) → ℝ) :
    dotProduct x (symmLaplacian (fin7StarSpoke w) *ᵥ x) =
      w 1 * (x 0 - x 1) ^ 2 + w 2 * (x 0 - x 2) ^ 2 + w 3 * (x 0 - x 3) ^ 2 +
        w 4 * (x 0 - x 4) ^ 2 + w 5 * (x 0 - x 5) ^ 2 + w 6 * (x 0 - x 6) ^ 2 := by
  rw [dotProduct_symmLaplacian_mulVec (fin7StarSpoke_isSymm w) x, sum_fin7]
  have h0 : (∑ v : Fin (2 * 3 + 1), fin7StarSpoke w 0 v * (x 0 - x v) ^ 2) =
      w 1 * (x 0 - x 1) ^ 2 + w 2 * (x 0 - x 2) ^ 2 + w 3 * (x 0 - x 3) ^ 2 +
        w 4 * (x 0 - x 4) ^ 2 + w 5 * (x 0 - x 5) ^ 2 + w 6 * (x 0 - x 6) ^ 2 := by
    rw [sum_fin7]; simp [fin7StarSpoke_zero_apply]
  have hnz : ∀ u : Fin (2 * 3 + 1), u ≠ 0 →
      (∑ v : Fin (2 * 3 + 1), fin7StarSpoke w u v * (x u - x v) ^ 2) =
        w u * (x 0 - x u) ^ 2 := fun u hu ↦ by
    rw [Finset.sum_eq_single 0]
    · rw [fin7StarSpoke_nz_apply w hu 0]; simp only [↓reduceIte]; ring
    · intro v _ hv; simp [fin7StarSpoke_nz_apply w hu v, hv]
    · intro h; exact absurd (Finset.mem_univ 0) h
  rw [h0, hnz 1 (by decide), hnz 2 (by decide), hnz 3 (by decide), hnz 4 (by decide),
    hnz 5 (by decide), hnz 6 (by decide)]
  ring

private theorem fin7_slem_le {π w : Fin (2 * 3 + 1) → ℝ} (hπ : IsPositiveDist π) {s : ℝ}
    (hs : 0 ≤ s)
    (hle : ∀ x : Fin (2 * 3 + 1) → ℝ,
      π 0 * x 0 + π 1 * x 1 + π 2 * x 2 + π 3 * x 3 + π 4 * x 4 + π 5 * x 5 + π 6 * x 6 = 0 →
      (1 - s) * (π 0 * x 0 ^ 2 + π 1 * x 1 ^ 2 + π 2 * x 2 ^ 2 + π 3 * x 3 ^ 2 +
          π 4 * x 4 ^ 2 + π 5 * x 5 ^ 2 + π 6 * x 6 ^ 2) ≤
        w 1 * (x 0 - x 1) ^ 2 + w 2 * (x 0 - x 2) ^ 2 + w 3 * (x 0 - x 3) ^ 2 +
          w 4 * (x 0 - x 4) ^ 2 + w 5 * (x 0 - x 5) ^ 2 + w 6 * (x 0 - x 6) ^ 2 ∧
      w 1 * (x 0 - x 1) ^ 2 + w 2 * (x 0 - x 2) ^ 2 + w 3 * (x 0 - x 3) ^ 2 +
          w 4 * (x 0 - x 4) ^ 2 + w 5 * (x 0 - x 5) ^ 2 + w 6 * (x 0 - x 6) ^ 2 ≤
        (1 + s) * (π 0 * x 0 ^ 2 + π 1 * x 1 ^ 2 + π 2 * x 2 ^ 2 + π 3 * x 3 ^ 2 +
          π 4 * x 4 ^ 2 + π 5 * x 5 ^ 2 + π 6 * x 6 ^ 2)) :
    slem π (fin7StarSpoke w) ≤ s := by
  rw [slem_le_iff_rayleigh hπ (fin7StarSpoke_isSymm w) hs]
  intro x hx
  rw [sum_fin7 (fun v ↦ π v * x v)] at hx
  rw [sum_fin7 (fun v ↦ π v * x v ^ 2), dotProduct_symmLaplacian_fin7StarSpoke]
  exact hle x hx

/-! ### Counterexamples 3 & 4: Unbalanced Spanning Stars Beat `starThreePlusSlem` -/

/-- Counterexample 3 (spanning star $q_F = 0$, interior regime $\Pi = 96 \le 160 = 2\pi_0$): for
$\pi = (80, 72, 8, 4, 4, 4, 4)$, the unbalanced spoke weight vector $(40, 6, 3, 3, 3, 3)$ achieves
$\mathrm{slem}\,\pi\,q \le 9/25 < 3/8 = \mathrm{starThreePlusSlem}\,\pi$, refuting the paper's
interior spanning-star formulas even at $q_F = 0$. -/
theorem erratum_m3_unbalanced_qf_zero_interior :
    ∃ (π : Fin (2 * 3 + 1) → ℝ) (q : Matrix (Fin 7) (Fin 7) ℝ),
      IsPositiveDist π ∧ (∑ i : Fin 3, (π (bladeLeft i) + π (bladeRight i))) ≤ 2 * π 0 ∧
      IsFeasibleGivenFriends π 0 q ∧ slem π q ≤ 9 / 25 ∧ 9 / 25 < starThreePlusSlem π := by
  let π : Fin (2 * 3 + 1) → ℝ := ![80, 72, 8, 4, 4, 4, 4]
  let w : Fin (2 * 3 + 1) → ℝ := ![0, 40, 6, 3, 3, 3, 3]
  have hπ : IsPositiveDist π := (isPositiveDist_def π).mpr fun v ↦ by fin_cases v <;> norm_num [π]
  have hleaf : (∑ i : Fin 3, (π (bladeLeft i) + π (bladeRight i))) = 96 := by
    rw [blade_sum_fin3_e2]; norm_num [π]
  refine ⟨π, fin7StarSpoke w, hπ, by rw [hleaf]; norm_num [π], ?_, ?_, ?_⟩
  · refine fin7StarSpoke_feasible (fun v ↦ by fin_cases v <;> norm_num [w])
      (by norm_num [w, π]) fun v hv ↦ ?_
    fin_cases v <;> first | exact absurd rfl hv | norm_num [w, π]
  · refine fin7_slem_le hπ (by norm_num) fun x hx ↦ ?_
    let y : ℝ := (x 3 + x 4 + x 5 + x 6) / 4
    let V : ℝ := (x 3 - y) ^ 2 + (x 4 - y) ^ 2 + (x 5 - y) ^ 2 + (x 6 - y) ^ 2
    let x0 : ℝ := -(9 / 10 * x 1 + 1 / 10 * x 2 + 1 / 5 * y)
    have hx0 : x 0 = x0 := by dsimp [x0, y]; norm_num [π] at hx; linarith
    have hV_sq : x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 = V + 4 * y ^ 2 := by
      dsimp [y, V]; ring
    have hV_lap : (x0 - x 3) ^ 2 + (x0 - x 4) ^ 2 + (x0 - x 5) ^ 2 + (x0 - x 6) ^ 2 =
        V + 4 * (x0 - y) ^ 2 := by
      dsimp [y, V]; ring
    have hpi : π 0 = 80 ∧ π 1 = 72 ∧ π 2 = 8 ∧ π 3 = 4 ∧ π 4 = 4 ∧ π 5 = 4 ∧ π 6 = 4 := by
      norm_num [π]
    have hw : w 1 = 40 ∧ w 2 = 6 ∧ w 3 = 3 ∧ w 4 = 3 ∧ w 5 = 3 ∧ w 6 = 3 := by norm_num [w]
    rw [hpi.1, hpi.2.1, hpi.2.2.1, hpi.2.2.2.1, hpi.2.2.2.2.1, hpi.2.2.2.2.2.1, hpi.2.2.2.2.2.2,
      hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2, hx0]
    have hsum_pi_sq : 80 * x0 ^ 2 + 72 * x 1 ^ 2 + 8 * x 2 ^ 2 + 4 * x 3 ^ 2 + 4 * x 4 ^ 2 +
        4 * x 5 ^ 2 + 4 * x 6 ^ 2 =
        80 * x0 ^ 2 + 72 * x 1 ^ 2 + 8 * x 2 ^ 2 + 4 * V + 16 * y ^ 2 := by
      linarith [hV_sq]
    have hsum_lap : 40 * (x0 - x 1) ^ 2 + 6 * (x0 - x 2) ^ 2 + 3 * (x0 - x 3) ^ 2 +
        3 * (x0 - x 4) ^ 2 + 3 * (x0 - x 5) ^ 2 + 3 * (x0 - x 6) ^ 2 =
        40 * (x0 - x 1) ^ 2 + 6 * (x0 - x 2) ^ 2 + 3 * V + 12 * (x0 - y) ^ 2 := by
      linarith [hV_lap]
    have hlo : 11 / 25 * V +
        17857 / 250 * (x 1 + 2503 / 17857 * x 2 + 5006 / 17857 * y) ^ 2 +
        66484 / 89285 * (x 2 - 2747 / 7555 * y) ^ 2 + 211552 / 188875 * y ^ 2 ≥ 0 := by
      positivity
    have hhi : 61 / 25 * V +
        6767 / 250 * (x 1 - 1207 / 6767 * x 2 - 2414 / 6767 * y) ^ 2 +
        112564 / 33835 * (x 2 - 131377 / 140705 * y) ^ 2 + 2276032 / 3517625 * y ^ 2 ≥ 0 := by
      positivity
    have heq_lo : 40 * (x0 - x 1) ^ 2 + 6 * (x0 - x 2) ^ 2 + 3 * V + 12 * (x0 - y) ^ 2 -
        (1 - 9 / 25) * (80 * x0 ^ 2 + 72 * x 1 ^ 2 + 8 * x 2 ^ 2 + 4 * V + 16 * y ^ 2) =
        11 / 25 * V + 17857 / 250 * (x 1 + 2503 / 17857 * x 2 + 5006 / 17857 * y) ^ 2 +
          66484 / 89285 * (x 2 - 2747 / 7555 * y) ^ 2 + 211552 / 188875 * y ^ 2 := by
      dsimp [x0]; ring
    have heq_hi : (1 + 9 / 25) * (80 * x0 ^ 2 + 72 * x 1 ^ 2 + 8 * x 2 ^ 2 + 4 * V + 16 * y ^ 2) -
        (40 * (x0 - x 1) ^ 2 + 6 * (x0 - x 2) ^ 2 + 3 * V + 12 * (x0 - y) ^ 2) =
        61 / 25 * V + 6767 / 250 * (x 1 - 1207 / 6767 * x 2 - 2414 / 6767 * y) ^ 2 +
          112564 / 33835 * (x 2 - 131377 / 140705 * y) ^ 2 + 2276032 / 3517625 * y ^ 2 := by
      dsimp [x0]; ring
    exact ⟨by linarith, by linarith⟩
  · rw [starThreePlusSlem_of_le (by rw [hleaf]; norm_num [π]), hleaf]; norm_num [π]

/-- Counterexample 4 (spanning star $q_F = 0$, non-interior regime $\Pi = 72 > 60 = 2\pi_0$): for
$\pi = (30, 3, 57, 3, 3, 3, 3)$, the unbalanced spoke weight vector $(2, 18, 2, 2, 2, 2)$ achieves
$\mathrm{slem}\,\pi\,q \le 1/2 < 7/12 = \mathrm{starThreePlusSlem}\,\pi$, refuting the paper's
non-interior spanning-star formulas even at $q_F = 0$. -/
theorem erratum_m3_unbalanced_qf_zero_non_interior :
    ∃ (π : Fin (2 * 3 + 1) → ℝ) (q : Matrix (Fin 7) (Fin 7) ℝ),
      IsPositiveDist π ∧ 2 * π 0 < (∑ i : Fin 3, (π (bladeLeft i) + π (bladeRight i))) ∧
      IsFeasibleGivenFriends π 0 q ∧ slem π q ≤ 1 / 2 ∧ 1 / 2 < starThreePlusSlem π := by
  let π : Fin (2 * 3 + 1) → ℝ := ![30, 3, 57, 3, 3, 3, 3]
  let w : Fin (2 * 3 + 1) → ℝ := ![0, 2, 18, 2, 2, 2, 2]
  have hπ : IsPositiveDist π := (isPositiveDist_def π).mpr fun v ↦ by fin_cases v <;> norm_num [π]
  have hleaf : (∑ i : Fin 3, (π (bladeLeft i) + π (bladeRight i))) = 72 := by
    rw [blade_sum_fin3_e2]; norm_num [π]
  refine ⟨π, fin7StarSpoke w, hπ, by rw [hleaf]; norm_num [π], ?_, ?_, ?_⟩
  · refine fin7StarSpoke_feasible (fun v ↦ by fin_cases v <;> norm_num [w])
      (by norm_num [w, π]) fun v hv ↦ ?_
    fin_cases v <;> first | exact absurd rfl hv | norm_num [w, π]
  · refine fin7_slem_le hπ (by norm_num) fun x hx ↦ ?_
    let y : ℝ := (x 3 + x 4 + x 5 + x 6) / 4
    let V : ℝ := (x 3 - y) ^ 2 + (x 4 - y) ^ 2 + (x 5 - y) ^ 2 + (x 6 - y) ^ 2
    let x0 : ℝ := -(1 / 10 * x 1 + 19 / 10 * x 2 + 2 / 5 * y)
    have hx0 : x 0 = x0 := by dsimp [x0, y]; norm_num [π] at hx; linarith
    have hV_sq : x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 = V + 4 * y ^ 2 := by
      dsimp [y, V]; ring
    have hV_lap : (x0 - x 3) ^ 2 + (x0 - x 4) ^ 2 + (x0 - x 5) ^ 2 + (x0 - x 6) ^ 2 =
        V + 4 * (x0 - y) ^ 2 := by
      dsimp [y, V]; ring
    have hpi : π 0 = 30 ∧ π 1 = 3 ∧ π 2 = 57 ∧ π 3 = 3 ∧ π 4 = 3 ∧ π 5 = 3 ∧ π 6 = 3 := by
      norm_num [π]
    have hw : w 1 = 2 ∧ w 2 = 18 ∧ w 3 = 2 ∧ w 4 = 2 ∧ w 5 = 2 ∧ w 6 = 2 := by norm_num [w]
    rw [hpi.1, hpi.2.1, hpi.2.2.1, hpi.2.2.2.1, hpi.2.2.2.2.1, hpi.2.2.2.2.2.1, hpi.2.2.2.2.2.2,
      hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2, hx0]
    have hsum_pi_sq : 30 * x0 ^ 2 + 3 * x 1 ^ 2 + 57 * x 2 ^ 2 + 3 * x 3 ^ 2 + 3 * x 4 ^ 2 +
        3 * x 5 ^ 2 + 3 * x 6 ^ 2 =
        30 * x0 ^ 2 + 3 * x 1 ^ 2 + 57 * x 2 ^ 2 + 3 * V + 12 * y ^ 2 := by
      linarith [hV_sq]
    have hsum_lap : 2 * (x0 - x 1) ^ 2 + 18 * (x0 - x 2) ^ 2 + 2 * (x0 - x 3) ^ 2 +
        2 * (x0 - x 4) ^ 2 + 2 * (x0 - x 5) ^ 2 + 2 * (x0 - x 6) ^ 2 =
        2 * (x0 - x 1) ^ 2 + 18 * (x0 - x 2) ^ 2 + 2 * V + 8 * (x0 - y) ^ 2 := by
      linarith [hV_lap]
    have hlo : 1 / 2 * V + 103 / 100 * (x 1 + 807 / 103 * x 2 + 212 / 103 * y) ^ 2 +
        4285 / 103 * (x 2 + 1614 / 4285 * y) ^ 2 + 918 / 4285 * y ^ 2 ≥ 0 := by positivity
    have hhi : 5 / 2 * V + 227 / 100 * (x 1 - 237 / 227 * x 2 - 92 / 227 * y) ^ 2 +
        13165 / 227 * (x 2 - 474 / 2633 * y) ^ 2 + 10710 / 2633 * y ^ 2 ≥ 0 := by positivity
    have heq_lo : 2 * (x0 - x 1) ^ 2 + 18 * (x0 - x 2) ^ 2 + 2 * V + 8 * (x0 - y) ^ 2 -
        (1 - 1 / 2) * (30 * x0 ^ 2 + 3 * x 1 ^ 2 + 57 * x 2 ^ 2 + 3 * V + 12 * y ^ 2) =
        1 / 2 * V + 103 / 100 * (x 1 + 807 / 103 * x 2 + 212 / 103 * y) ^ 2 +
          4285 / 103 * (x 2 + 1614 / 4285 * y) ^ 2 + 918 / 4285 * y ^ 2 := by
      dsimp [x0]; ring
    have heq_hi : (1 + 1 / 2) * (30 * x0 ^ 2 + 3 * x 1 ^ 2 + 57 * x 2 ^ 2 + 3 * V + 12 * y ^ 2) -
        (2 * (x0 - x 1) ^ 2 + 18 * (x0 - x 2) ^ 2 + 2 * V + 8 * (x0 - y) ^ 2) =
        5 / 2 * V + 227 / 100 * (x 1 - 237 / 227 * x 2 - 92 / 227 * y) ^ 2 +
          13165 / 227 * (x 2 - 474 / 2633 * y) ^ 2 + 10710 / 2633 * y ^ 2 := by
      dsimp [x0]; ring
    exact ⟨by linarith, by linarith⟩
  · rw [starThreePlusSlem_of_gt (by rw [hleaf]; norm_num [π]), hleaf]; norm_num [π]

/-! ### Odd-$m$ Equal-Blade-Sum Rank-1 Dual SDP Infeasibility -/

/-- Even under `HasEqualBladeSums π` for $m = 3$ in the interior regime ($\Pi < 2\pi_0$) with
strictly interior friend weights $0 < q_{F, i} < L_i(\pi)$, the primal reduced star SDP is feasible
at the true optimal SLEM $s^* = 1/3$, yet the rank-1 dual formulation `StarDualVar 3` has no
zero-duality-gap dual witness. -/
theorem erratum_m3_rank1_dual_infeasible :
    let π : Fin (2 * 3 + 1) → ℝ := ![6, 1, 1, 1, 1, 1, 1]
    let qF : Fin 3 → ℝ := fun _ ↦ 1 / 6
    let μ : Fin 3 → ℝ := fun _ ↦ starThreePlusMu π
    let s : ℝ := starThreePlusSlem π
    IsPositiveDist π ∧ HasEqualBladeSums π ∧
      (∑ i : Fin 3, (π (bladeLeft i) + π (bladeRight i))) < 2 * π 0 ∧
      (∀ i : Fin 3, 0 < qF i ∧ qF i < starThreePlusLimit π i) ∧
      IsStarSdpFeasible π qF μ s ∧
      ¬ ∃ Z : StarDualVar 3, IsStarDualFeasible π Z ∧ starDualObj π qF Z = s := by
  intro π qF μ s
  have hπ : IsPositiveDist π := (isPositiveDist_def π).mpr fun v ↦ by fin_cases v <;> norm_num [π]
  have heq : HasEqualBladeSums π := (hasEqualBladeSums_def π).mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [π, bL0_e2, bR0_e2, bL1_e2, bR1_e2, bL2_e2, bR2_e2]
  have hleaf : (∑ i : Fin 3, (π (bladeLeft i) + π (bladeRight i))) = 6 := by
    rw [blade_sum_fin3_e2]; norm_num [π]
  have hs_val : s = 1 / 3 := by
    dsimp [s]; rw [starThreePlusSlem_of_le (by rw [hleaf]; norm_num [π]), hleaf]; norm_num [π]
  have hμ_val : ∀ i : Fin 3, μ i = 2 / 3 := fun _ ↦ by
    dsimp [μ]; rw [starThreePlusMu_def]; change 1 - s = 2 / 3; rw [hs_val]; norm_num
  have hpi_leaf : ∀ i : Fin 3, π (bladeLeft i) = 1 ∧ π (bladeRight i) = 1 := fun i ↦ by
    fin_cases i <;> norm_num [π, bL0_e2, bR0_e2, bL1_e2, bR1_e2, bL2_e2, bR2_e2]
  have hlim : ∀ i : Fin 3, 0 < qF i ∧ qF i < starThreePlusLimit π i := fun i ↦ by
    rw [starThreePlusLimit_def]
    change 0 < qF i ∧ qF i < s * min (π (bladeLeft i)) (π (bladeRight i))
    rw [hs_val, (hpi_leaf i).1, (hpi_leaf i).2]; dsimp [qF]; norm_num
  have hsum_ratio : (∑ i : Fin 3, μ i * (starSqrtRatio π i) ^ 2) = 2 / 3 := by
    rw [Fin.sum_univ_three, starSqrtRatio_sq hπ, starSqrtRatio_sq hπ, starSqrtRatio_sq hπ,
      hμ_val 0, (hpi_leaf 0).1, (hpi_leaf 0).2, (hpi_leaf 1).1, (hpi_leaf 1).2,
      (hpi_leaf 2).1, (hpi_leaf 2).2]
    norm_num [π]
  have hred : IsStarReducedFeasible π qF μ s := by
    rw [isStarReducedFeasible_def]
    refine ⟨fun i ↦ by rw [hμ_val i]; norm_num,
      fun i ↦ by rw [hμ_val i, (hpi_leaf i).1]; dsimp [qF]; norm_num,
      fun i ↦ by rw [hμ_val i, (hpi_leaf i).2]; dsimp [qF]; norm_num,
      by rw [hsum_ratio]; norm_num, slem_star_const_le_starThreePlusSlem (by omega : 1 ≤ 3) hπ heq,
      fun i ↦ by rw [hμ_val i, (hpi_leaf i).1, (hpi_leaf i).2, hs_val]; dsimp [qF]; norm_num⟩
  have hprim : IsStarSdpFeasible π qF μ s := hred.to_isStarSdpFeasible hπ
  refine ⟨hπ, heq, by rw [hleaf]; norm_num [π], hlim, hprim, ?_⟩
  rintro ⟨Z, hdual, hobj⟩
  have hkkt := (starSdp_eq_dualObj_iff_kkt hπ hprim hdual).mp hobj
  rcases (satisfiesStarKkt_def π qF μ s Z).mp hkkt with ⟨hk1, hk2, hkc, hkd, hke, hkf, hkg⟩
  have hc : ∀ i : Fin 3, Z.c i = 0 := fun i ↦ (mul_eq_zero.mp (hkc i)).resolve_right (by
    rw [hs_val, hμ_val i, (hpi_leaf i).1, (hpi_leaf i).2]; dsimp [qF]; norm_num)
  have hd : ∀ i : Fin 3, Z.d i = 0 := fun i ↦ (mul_eq_zero.mp (hkd i)).resolve_right (by
    rw [hs_val, hμ_val i, (hpi_leaf i).1, (hpi_leaf i).2]; dsimp [qF]; norm_num)
  have he : ∀ i : Fin 3, Z.e i = 0 := fun i ↦ (mul_eq_zero.mp (hke i)).resolve_right (by
    rw [hμ_val i, (hpi_leaf i).1]; dsimp [qF]; norm_num)
  have hf : ∀ i : Fin 3, Z.f i = 0 := fun i ↦ (mul_eq_zero.mp (hkf i)).resolve_right (by
    rw [hμ_val i, (hpi_leaf i).2]; dsimp [qF]; norm_num)
  have hg : Z.g = 0 := (mul_eq_zero.mp hkg).resolve_right (by rw [hsum_ratio]; norm_num)
  have hθ : ∀ i : Fin 3, starSqrtRatio π i = starSqrtRatio π 0 := fun i ↦ by
    rw [starSqrtRatio_def, starSqrtRatio_def, (hpi_leaf i).1, (hpi_leaf i).2,
      (hpi_leaf 0).1, (hpi_leaf 0).2]
  have hb : ∀ i : Fin 3, Z.b i = Z.b 0 := fun i ↦ by
    have hrm := kkt_lower_ratio_mul_eq π μ s Z hk2 i 0
    rw [hs_val, hμ_val i, hθ i] at hrm
    have hnz : starSqrtRatio π 0 ≠ 0 := starSqrtRatio_ne_zero hπ 0
    have hmul : (-(2 / 3) * Z.b i) * ((2 / 3) * starSqrtRatio π 0) =
        (-(2 / 3) * Z.b 0) * ((2 / 3) * starSqrtRatio π 0) := by linarith
    have hEq := mul_right_cancel₀ (mul_ne_zero (by norm_num) hnz) hmul
    linarith
  have ha_sq : ∀ i : Fin 3, Z.a i = 2 * Z.b 0 ∨ Z.a i = -(2 * Z.b 0) := fun i ↦ by
    have htr := dual_trace_kkt_reduced hdual hkkt (i := i)
      (show μ i ≠ 0 by rw [hμ_val i]; norm_num)
    rw [hs_val, hμ_val i, hc i, hd i, he i, hf i, hg, hb i] at htr
    have h0g : (0 * starSqrtRatio π i) ^ 2 = 0 := by ring
    have hz : (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [h0g, hz] at htr
    have hsq : Z.a i ^ 2 = (2 * Z.b 0) ^ 2 := by
      linarith [show ((1 / 3 - 1) * Z.a i / (2 / 3)) ^ 2 = Z.a i ^ 2 by ring,
        show ((1 / 3 + 1) * Z.b 0 / (2 / 3)) ^ 2 = (2 * Z.b 0) ^ 2 by ring]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  have ha_sum : Z.a 0 + Z.a 1 + Z.a 2 = 0 := by
    have hco := kkt_upper_coeff_eq π μ s Z hk1 0
    rw [hs_val, hμ_val 0, Fin.sum_univ_three, hθ 1, hθ 2] at hco
    have hθsq : (starSqrtRatio π 0) ^ 2 = 1 / 3 := by
      rw [starSqrtRatio_sq hπ, (hpi_leaf 0).1, (hpi_leaf 0).2]; norm_num [π]
    have hmul : (2 / 3) * (starSqrtRatio π 0) ^ 2 * (Z.a 0 + Z.a 1 + Z.a 2) = 0 := by
      linarith [show (2 / 3) * starSqrtRatio π 0 * (starSqrtRatio π 0 * Z.a 0 +
        starSqrtRatio π 0 * Z.a 1 + starSqrtRatio π 0 * Z.a 2) =
        (2 / 3) * (starSqrtRatio π 0) ^ 2 * (Z.a 0 + Z.a 1 + Z.a 2) by ring]
    rw [hθsq] at hmul; linarith
  have hb0 : Z.b 0 = 0 := by
    rcases ha_sq 0 with h0 | h0 <;> rcases ha_sq 1 with h1 | h1 <;>
      rcases ha_sq 2 with h2 | h2 <;> linarith
  have ha0 : ∀ i : Fin 3, Z.a i = 0 := fun i ↦ by
    rcases ha_sq i with h | h <;> linarith [hb0]
  have hbZ : ∀ i : Fin 3, Z.b i = 0 := fun i ↦ by rw [hb i, hb0]
  have hZ1 : dualZ1 π Z = 0 := by
    rw [dualZ1_def]; exact Finset.sum_eq_zero fun i _ ↦ by rw [ha0 i, zero_smul]
  have hZ2 : dualZ2 π Z = 0 := by
    rw [dualZ2_def]; exact Finset.sum_eq_zero fun i _ ↦ by rw [hbZ i, zero_smul]
  have hnorm := ((isStarDualFeasible_def π Z).mp hdual).1
  rw [hZ1, hZ2, dotProduct_zero,
    Finset.sum_eq_zero (fun i _ ↦ by rw [hc i, sq, mul_zero]),
    Finset.sum_eq_zero (fun i _ ↦ by rw [hd i, sq, mul_zero])] at hnorm
  norm_num at hnorm

/-- Non-vacuity of the standing hypotheses on $\mathcal{F}_m$ for every $m \ge 1$: the uniform
equilibrium $\pi \equiv 1$ satisfies `IsPositiveDist` and `HasEqualBladeSums`, and
`starThreePlusWeights π 0` yields a genuine non-degenerate feasible weight matrix and reversible
Markov transition matrix with strictly positive spoke transition probabilities. -/
theorem standing_hypotheses_nonvacuous {m : ℕ} (hm : 1 ≤ m) :
    ∃ (π : Fin (2 * m + 1) → ℝ) (q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ),
      IsPositiveDist π ∧ HasEqualBladeSums π ∧
        IsFeasibleFriendshipWeights π q ∧
        IsFeasibleTransitionMatrix π (transitionMatrix π q) ∧
        0 < starThreePlusSlem π ∧
        ∀ i : Fin m, 0 < transitionMatrix π q (bladeLeft i) 0 := by
  let π : Fin (2 * m + 1) → ℝ := fun _ ↦ 1
  have hπ : IsPositiveDist π := (isPositiveDist_def π).mpr fun _ ↦ zero_lt_one
  have heq : HasEqualBladeSums π := (hasEqualBladeSums_def π).mpr fun _ _ ↦ rfl
  have hfeas : IsFeasibleGivenFriends π 0 (starThreePlusWeights π 0) :=
    starThreePlusWeights_feasible hπ (fun _ ↦ le_rfl) (fun i ↦ starThreePlusLimit_nonneg hπ i)
  have hfw : IsFeasibleFriendshipWeights π (starThreePlusWeights π 0) :=
    ((isFeasibleGivenFriends_def _ _ _).mp hfeas).1
  refine ⟨π, starThreePlusWeights π 0, hπ, heq, hfw, hfw.transitionMatrix_feasible hπ,
    starThreePlusSlem_pos hm hπ, fun i ↦ ?_⟩
  rw [(starThreePlus_spokeTransition_eq hπ i).1]
  exact starThreePlusMu_pos hπ

end arxiv_2501_02117

end Papers

