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

public import Papers.arxiv_2501_02117.TwoBladesExamples

/-! # Two-Blade Friendship Graph ($m = 2$): Formal Errata Counterexamples

Formalizes concrete counterexamples under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) for seven literal discrepancies in Sections 3.1 and 4.2 of Saber Jafarizadeh
(arXiv:2501.02117v1):
* `erratum_m2_regimeI_upper_literal` and `erratum_m2_regimeI_lower_literal`: missing
  friend-eigenvalue upper/lower bounds $B_i (A_i \pm s_{\mathrm{I}})$ in Regime I.
* `erratum_m2_regimeIII_counterexample` and `erratum_m2_regimeII_mu_gt_one`: the Regime II/III
  boundary condition $4 S_1 S_2 < 2\pi_0^2 + \pi_0(S_1 + S_2)$ neither forces $\mu_i \ge 1$ nor
  is necessary for $\mu_i < 1$, and Regime II fails to attain `twoBladeSlemII` there.
* `erratum_m2_regimeII_upper_literal` and `erratum_m2_regimeII_lower_literal`: missing
  friend-eigenvalue upper/lower bounds $B_i (1 - \mu_i \pm s_{\mathrm{II}})$ in Regime II.
* `erratum_m2_ex1_rounding_and_q12`: rounding of $4\sqrt{3} \approx 6.9282$ and the omitted
  $q_{1,2}$ upper bound in Example 1.
-/

public section

open Matrix Finset

namespace Papers.arxiv_2501_02117

private lemma bL0 : bladeLeft (0 : Fin 2) = 1 := Fin.ext (by norm_num [bladeLeft_val])
private lemma bR0 : bladeRight (0 : Fin 2) = 2 := Fin.ext (by norm_num [bladeRight_val])
private lemma bL1 : bladeLeft (1 : Fin 2) = 3 := Fin.ext (by norm_num [bladeLeft_val])
private lemma bR1 : bladeRight (1 : Fin 2) = 4 := Fin.ext (by norm_num [bladeRight_val])

private lemma balanced_slem_ge_of_friend_symm {π : Fin 5 → ℝ} (hπ : IsPositiveDist π)
    (h12 : π 1 = π 2) (qF μ : Fin 2 → ℝ) {s : ℝ}
    (hs : friendEigenvalue π (balancedFriendshipWeights π qF μ) 0 = -s ∨
      friendEigenvalue π (balancedFriendshipWeights π qF μ) 0 = s) :
    s ≤ slem π (balancedFriendshipWeights π qF μ) := by
  let q := balancedFriendshipWeights π qF μ
  let v : Fin 5 → ℝ := ![0, 1, -1, 0, 0]
  have horth : ∑ k : Fin 5, π k * v k = 0 := by rw [Fin.sum_univ_five]; norm_num [v, h12]
  have hpos : 0 < ∑ k : Fin 5, π k * v k ^ 2 := by
    rw [Fin.sum_univ_five]; norm_num [v]; linarith [hπ.pos 1, hπ.pos 2]
  have hq01 : q 0 1 = μ 0 * π 1 := by
    simpa only [bL0] using balancedFriendshipWeights_zero_bladeLeft π qF μ 0
  have hq02 : q 0 2 = μ 0 * π 2 := by
    simpa only [bR0] using balancedFriendshipWeights_zero_bladeRight π qF μ 0
  have hq12 : q 1 2 = qF 0 := by
    simpa only [bL0, bR0] using balancedFriendshipWeights_bladeLeft_bladeRight π qF μ 0
  have hquad : v ⬝ᵥ symmLaplacian q *ᵥ v = μ 0 * (π 1 + π 2) + 4 * qF 0 := by
    dsimp only [q] at hq01 hq02 hq12
    rw [quad_symmLaplacian_twoBlade (isSymm_balancedFriendshipWeights (m := 2) π qF μ)
      (fun _ _ h ↦ balancedFriendshipWeights_zero_of_not_adj (m := 2) π qF μ h),
      hq01, hq02, hq12]
    norm_num [v]; ring
  have hf : friendEigenvalue π q 0 = 1 - μ 0 - 2 * qF 0 / π 1 := by
    rw [friendEigenvalue_balancedFriendshipWeights hπ, bL0, bR0, ← h12]
    field_simp [(hπ.pos 1).ne']; ring
  have hsum : ∑ k : Fin 5, π k * v k ^ 2 = 2 * π 1 := by
    rw [Fin.sum_univ_five]; norm_num [v, h12]; ring
  have hqeq : v ⬝ᵥ symmLaplacian q *ᵥ v =
      (1 - friendEigenvalue π q 0) * ∑ k : Fin 5, π k * v k ^ 2 := by
    rw [hquad, hf, hsum, ← h12]; field_simp [(hπ.pos 1).ne']; ring
  rcases hs with h | h
  · exact le_slem_of_test_vector_upper hπ (isSymm_balancedFriendshipWeights (m := 2) π qF μ) v
      horth hpos (le_of_eq (by rw [hqeq, h]; ring))
  · exact le_slem_of_test_vector_lower hπ (isSymm_balancedFriendshipWeights (m := 2) π qF μ) v
      horth hpos (le_of_eq (by rw [hqeq, h]))

/-- **Erratum (`sec:m2` / Regime I upper bound)**: the paper's literal Regime I inequalities
(`eq:201810142672`) $A_i - s_{\mathrm{I}} < q_{2i-1, 2i} < A_i \min\{\pi_{2i-1}, \pi_{2i}\}$
omit $q_{2i-1, 2i} \le B_i (A_i + s_{\mathrm{I}})$. On $\pi = [1/3, 2/9, 2/9, 1/9, 1/9]$ with
$q_F = [3/25, 1/45]$, all literal inequalities hold and give a feasible matrix, yet
`twoBladeRegimeIUpperBound π 0 < qF 0`,
`slem π (twoBladeRegimeIWeights π qF) = 89/175 > twoBladeSlemI π`, and every feasible matrix
with $q_{1,2} = 3/25$ has SLEM strictly greater than $s_{\mathrm{I}}$. -/
theorem erratum_m2_regimeI_upper_literal :
    let π : Fin 5 → ℝ := ![1 / 3, 2 / 9, 2 / 9, 1 / 9, 1 / 9]
    let qF : Fin 2 → ℝ := ![3 / 25, 1 / 45]
    let q := twoBladeRegimeIWeights π qF
    IsPositiveDist π ∧ twoBladeS π 0 * twoBladeS π 1 ≤ π 0 ^ 2 ∧
      (∀ i : Fin 2, 0 ≤ qF i ∧ twoBladeA π i - twoBladeSlemI π < qF i ∧
        qF i < twoBladeA π i * min (π (bladeLeft i)) (π (bladeRight i))) ∧
      IsFeasibleGivenFriends π qF q ∧ twoBladeRegimeIUpperBound π 0 < qF 0 ∧
      |friendEigenvalue (m := 2) π q 0| = 89 / 175 ∧ twoBladeSlemI π < 89 / 175 ∧
      slem π q = 89 / 175 ∧
      ∀ q' : Matrix (Fin 5) (Fin 5) ℝ, IsFeasibleFriendshipWeights (m := 2) π q' →
        q' 1 2 = 3 / 25 → twoBladeSlemI π < slem π q' := by
  intro π qF q
  have hπ : IsPositiveDist π := (isPositiveDist_def π).mpr fun i ↦ by fin_cases i <;> norm_num [π]
  have hS0 : twoBladeS π 0 = 4 / 9 := by norm_num [twoBladeS_zero, π]
  have hS1 : twoBladeS π 1 = 2 / 9 := by norm_num [twoBladeS_one, π]
  have hreg : twoBladeS π 0 * twoBladeS π 1 ≤ π 0 ^ 2 := by rw [hS0, hS1]; norm_num [π]
  have hsI : twoBladeSlemI π = Real.sqrt (8 / 35) := by
    rw [twoBladeSlemI_def, twoBladeA_def, twoBladeA_def, hS0, hS1]; norm_num [π]
  have hsI_lt : twoBladeSlemI π < 89 / 175 := by
    rw [hsI]; exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsI_gt : (79 / 175 : ℝ) < twoBladeSlemI π := by
    rw [hsI]; exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hlit : ∀ i : Fin 2, 0 ≤ qF i ∧ twoBladeA π i - twoBladeSlemI π < qF i ∧
      qF i < twoBladeA π i * min (π (bladeLeft i)) (π (bladeRight i)) := by
    refine Fin.forall_fin_two.mpr ⟨⟨by norm_num [qF], ?_, ?_⟩, ⟨by norm_num [qF], ?_, ?_⟩⟩
    · rw [twoBladeA_def, hS0]; norm_num [π, qF]; linarith
    · rw [twoBladeA_def, hS0, bL0, bR0]; norm_num [π, qF]
    · rw [twoBladeA_def, hS1]; norm_num [π, qF]; linarith
    · rw [twoBladeA_def, hS1, bL1, bR1]; norm_num [π, qF]
  have hfeas : IsFeasibleGivenFriends π qF q :=
    (twoBladeRegimeI_feasible_iff hπ hreg qF).mpr fun i ↦ ⟨(hlit i).1, (hlit i).2.2.le⟩
  have hbox0 : twoBladeRegimeIUpperBound π 0 < qF 0 := by
    have hle : twoBladeRegimeIUpperBound π 0 ≤
        twoBladeB π 0 * (twoBladeA π 0 + twoBladeSlemI π) := by
      rw [twoBladeRegimeIUpperBound_def]; exact min_le_left _ _
    have hB0 : twoBladeB π 0 = 1 / 9 := by rw [twoBladeB_def, bL0, bR0]; norm_num [π]
    have hA0 : twoBladeA π 0 = 4 / 7 := by rw [twoBladeA_def, hS0]; norm_num [π]
    have hqF0 : qF 0 = 3 / 25 := by norm_num [qF]
    rw [hB0, hA0] at hle; linarith
  have hfe0 : friendEigenvalue (m := 2) π q 0 = -(89 / 175) := by
    rw [show q = balancedFriendshipWeights π qF (twoBladeRegimeIMu π) from
        twoBladeRegimeIWeights_def π qF, friendEigenvalue_balancedFriendshipWeights hπ,
      twoBladeRegimeIMu_def, hS0, bL0, bR0]; norm_num [π, qF]
  have hfe1 : friendEigenvalue (m := 2) π q 1 = 0 := by
    rw [show q = balancedFriendshipWeights π qF (twoBladeRegimeIMu π) from
        twoBladeRegimeIWeights_def π qF, friendEigenvalue_balancedFriendshipWeights hπ,
      twoBladeRegimeIMu_def, hS1, bL1, bR1]; norm_num [π, qF]
  have habs0 : |friendEigenvalue (m := 2) π q 0| = 89 / 175 := by rw [hfe0]; norm_num
  have hslem : slem π q = 89 / 175 := by
    refine le_antisymm ?_ ?_
    · rw [show q = balancedFriendshipWeights π qF (twoBladeRegimeIMu π) from
          twoBladeRegimeIWeights_def π qF,
        slem_balancedFriendshipWeights_le_iff (m := 2) hπ _ _ (89 / 175)]
      refine ⟨(twoBladeRegimeI_starSlem_eq hπ).le.trans hsI_lt.le, Fin.forall_fin_two.mpr
        ⟨by rw [← twoBladeRegimeIWeights_def, habs0],
         by rw [← twoBladeRegimeIWeights_def, hfe1]; norm_num⟩⟩
    · dsimp only [q] at hfe0 ⊢; rw [twoBladeRegimeIWeights_def] at hfe0 ⊢
      exact balanced_slem_ge_of_friend_symm hπ (by norm_num [π]) qF (twoBladeRegimeIMu π)
        (Or.inl hfe0)
  refine ⟨hπ, hreg, hlit, hfeas, hbox0, habs0, hsI_lt, hslem, fun q' hq' h12 ↦ ?_⟩
  exact twoBladeRegimeI_outside_box_strictly_gt hπ hq' ⟨0, Or.inr (by
    rw [bL0, bR0, h12]; linarith [hbox0, show qF 0 = 3 / 25 by norm_num [qF]])⟩

/-- **Erratum (`sec:m2` / Regime I lower bound)**: the paper's literal Regime I inequalities
(`eq:201810142672`) $A_i - s_{\mathrm{I}} < q_{2i-1, 2i} < A_i \min\{\pi_{2i-1}, \pi_{2i}\}$
omit the harmonic-mean factor $B_i$ on $A_i - s_{\mathrm{I}}$. On $\pi = [12, 6, 6, 4, 4]$ with
$q_F = [1/10, 1/2]$, all literal inequalities hold and `twoBladeRegimeIWeights π qF` is feasible,
yet `qF 0 < twoBladeRegimeILowerBound π 0`, `friendEigenvalue π q 0 = 7/15`,
`slem π q = 7/15 > twoBladeSlemI π`, and every feasible matrix with $q_{1,2} = 1/10$ has SLEM
strictly greater than $s_{\mathrm{I}}$. -/
theorem erratum_m2_regimeI_lower_literal :
    let π : Fin 5 → ℝ := ![12, 6, 6, 4, 4]
    let qF : Fin 2 → ℝ := ![1 / 10, 1 / 2]
    let q := twoBladeRegimeIWeights π qF
    IsPositiveDist π ∧ twoBladeS π 0 * twoBladeS π 1 ≤ π 0 ^ 2 ∧
      (∀ i : Fin 2, 0 ≤ qF i ∧ twoBladeA π i - twoBladeSlemI π < qF i ∧
        qF i < twoBladeA π i * min (π (bladeLeft i)) (π (bladeRight i))) ∧
      IsFeasibleGivenFriends π qF q ∧ qF 0 < twoBladeRegimeILowerBound π 0 ∧
      friendEigenvalue (m := 2) π q 0 = 7 / 15 ∧ twoBladeSlemI π < 7 / 15 ∧
      slem π q = 7 / 15 ∧
      ∀ q' : Matrix (Fin 5) (Fin 5) ℝ, IsFeasibleFriendshipWeights (m := 2) π q' →
        q' 1 2 = 1 / 10 → twoBladeSlemI π < slem π q' := by
  intro π qF q
  have hπ : IsPositiveDist π := (isPositiveDist_def π).mpr fun i ↦ by fin_cases i <;> norm_num [π]
  have hS0 : twoBladeS π 0 = 12 := by norm_num [twoBladeS_zero, π]
  have hS1 : twoBladeS π 1 = 8 := by norm_num [twoBladeS_one, π]
  have hreg : twoBladeS π 0 * twoBladeS π 1 ≤ π 0 ^ 2 := by rw [hS0, hS1]; norm_num [π]
  have hsI : twoBladeSlemI π = Real.sqrt (1 / 5) := by
    rw [twoBladeSlemI_def, twoBladeA_def, twoBladeA_def, hS0, hS1]; norm_num [π]
  have hsI_lt : twoBladeSlemI π < 7 / 15 := by
    rw [hsI]; exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsI_gt : (2 / 5 : ℝ) < twoBladeSlemI π := by
    rw [hsI]; exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hlit : ∀ i : Fin 2, 0 ≤ qF i ∧ twoBladeA π i - twoBladeSlemI π < qF i ∧
      qF i < twoBladeA π i * min (π (bladeLeft i)) (π (bladeRight i)) := by
    refine Fin.forall_fin_two.mpr ⟨⟨by norm_num [qF], ?_, ?_⟩, ⟨by norm_num [qF], ?_, ?_⟩⟩
    · rw [twoBladeA_def, hS0]; norm_num [π, qF]; linarith
    · rw [twoBladeA_def, hS0, bL0, bR0]; norm_num [π, qF]
    · rw [twoBladeA_def, hS1]; norm_num [π, qF]; linarith
    · rw [twoBladeA_def, hS1, bL1, bR1]; norm_num [π, qF]
  have hfeas : IsFeasibleGivenFriends π qF q :=
    (twoBladeRegimeI_feasible_iff hπ hreg qF).mpr fun i ↦ ⟨(hlit i).1, (hlit i).2.2.le⟩
  have hbox0 : qF 0 < twoBladeRegimeILowerBound π 0 := by
    have hge : twoBladeB π 0 * (twoBladeA π 0 - twoBladeSlemI π) ≤
        twoBladeRegimeILowerBound π 0 := by
      rw [twoBladeRegimeILowerBound_def]; exact le_max_right _ _
    have hB0 : twoBladeB π 0 = 3 := by rw [twoBladeB_def, bL0, bR0]; norm_num [π]
    have hA0 : twoBladeA π 0 = 1 / 2 := by rw [twoBladeA_def, hS0]; norm_num [π]
    have hqF0 : qF 0 = 1 / 10 := by norm_num [qF]
    rw [hB0, hA0] at hge; linarith
  have hfe0 : friendEigenvalue (m := 2) π q 0 = 7 / 15 := by
    rw [show q = balancedFriendshipWeights π qF (twoBladeRegimeIMu π) from
        twoBladeRegimeIWeights_def π qF, friendEigenvalue_balancedFriendshipWeights hπ,
      twoBladeRegimeIMu_def, hS0, bL0, bR0]; norm_num [π, qF]
  have hfe1 : friendEigenvalue (m := 2) π q 1 = 3 / 20 := by
    rw [show q = balancedFriendshipWeights π qF (twoBladeRegimeIMu π) from
        twoBladeRegimeIWeights_def π qF, friendEigenvalue_balancedFriendshipWeights hπ,
      twoBladeRegimeIMu_def, hS1, bL1, bR1]; norm_num [π, qF]
  have hslem : slem π q = 7 / 15 := by
    refine le_antisymm ?_ ?_
    · rw [show q = balancedFriendshipWeights π qF (twoBladeRegimeIMu π) from
          twoBladeRegimeIWeights_def π qF,
        slem_balancedFriendshipWeights_le_iff (m := 2) hπ _ _ (7 / 15)]
      refine ⟨(twoBladeRegimeI_starSlem_eq hπ).le.trans hsI_lt.le, Fin.forall_fin_two.mpr
        ⟨by rw [← twoBladeRegimeIWeights_def, hfe0]; norm_num,
         by rw [← twoBladeRegimeIWeights_def, hfe1]; norm_num⟩⟩
    · dsimp only [q] at hfe0 ⊢; rw [twoBladeRegimeIWeights_def] at hfe0 ⊢
      exact balanced_slem_ge_of_friend_symm hπ (by norm_num [π]) qF (twoBladeRegimeIMu π)
        (Or.inr hfe0)
  refine ⟨hπ, hreg, hlit, hfeas, hbox0, hfe0, hsI_lt, hslem, fun q' hq' h12 ↦ ?_⟩
  exact twoBladeRegimeI_outside_box_strictly_gt hπ hq' ⟨0, Or.inl (by
    rw [bL0, bR0, h12]; linarith [hbox0, show qF 0 = 1 / 10 by norm_num [qF]])⟩

private lemma regimeIII_rayleigh_upper (qF : Fin 2 → ℝ) :
    let π : Fin 5 → ℝ := ![5 / 24, 1 / 24, 1 / 24, 8 / 24, 9 / 24]
    40 / 77 ≤ slem π (twoBladeRegimeIIWeights π qF) := by
  intro π
  let v : Fin 5 → ℝ := ![68, -85, -85, -10, -10]
  have hπ : IsPositiveDist π := (isPositiveDist_def π).mpr fun i ↦ by fin_cases i <;> norm_num [π]
  have hS0 : twoBladeS π 0 = 2 / 24 := by norm_num [twoBladeS_zero, π]
  have hS1 : twoBladeS π 1 = 17 / 24 := by norm_num [twoBladeS_one, π]
  have hm0 : twoBladeRegimeIIMu π 0 = 65 / 77 := by
    rw [twoBladeRegimeIIMu_zero, twoBladeA0_def, hS0, hS1]; norm_num [π]
  have hm1 : twoBladeRegimeIIMu π 1 = 15 / 77 := by
    rw [twoBladeRegimeIIMu_one, twoBladeA0_def, hS0, hS1]; norm_num [π]
  have hq01 : twoBladeRegimeIIWeights π qF 0 1 = 65 / 77 * (1 / 24) := by
    rw [twoBladeRegimeIIWeights_def, ← bL0, balancedFriendshipWeights_zero_bladeLeft, bL0, hm0]
    norm_num [π]
  have hq02 : twoBladeRegimeIIWeights π qF 0 2 = 65 / 77 * (1 / 24) := by
    rw [twoBladeRegimeIIWeights_def, ← bR0, balancedFriendshipWeights_zero_bladeRight, bR0, hm0]
    norm_num [π]
  have hq03 : twoBladeRegimeIIWeights π qF 0 3 = 15 / 77 * (8 / 24) := by
    rw [twoBladeRegimeIIWeights_def, ← bL1, balancedFriendshipWeights_zero_bladeLeft, bL1, hm1]
    norm_num [π]
  have hq04 : twoBladeRegimeIIWeights π qF 0 4 = 15 / 77 * (9 / 24) := by
    rw [twoBladeRegimeIIWeights_def, ← bR1, balancedFriendshipWeights_zero_bladeRight, bR1, hm1]
    norm_num [π]
  refine le_slem_of_test_vector_upper hπ (twoBladeRegimeIIWeights_def π qF ▸
      isSymm_balancedFriendshipWeights (m := 2) π qF (twoBladeRegimeIIMu π)) v
    (by rw [Fin.sum_univ_five]; norm_num [π, v])
    (by rw [Fin.sum_univ_five]; norm_num [π, v]) ?_
  rw [quad_symmLaplacian_twoBlade (twoBladeRegimeIIWeights_def π qF ▸
      isSymm_balancedFriendshipWeights (m := 2) π qF (twoBladeRegimeIIMu π))
      (fun _ _ h ↦ twoBladeRegimeIIWeights_def π qF ▸
        balancedFriendshipWeights_zero_of_not_adj (m := 2) π qF (twoBladeRegimeIIMu π) h),
    hq01, hq02, hq03, hq04, Fin.sum_univ_five]
  norm_num [π, v]

/-- **Erratum (`sec:m2` / Regime III vs. Regime II boundary)**: the condition
$\pi_0^2 < S_1 S_2$ and $4 S_1 S_2 < 2\pi_0^2 + \pi_0(S_1 + S_2)$ neither forces $\mu_1 \ge 1$ or
$\mu_2 \ge 1$, nor allows Regime II to attain `twoBladeSlemII π`. On
$\pi = [5/24, 1/24, 1/24, 8/24, 9/24]$ with $q_F = [1/480, 1/12]$, `mII = (65/77, 15/77) < 1`,
`qF` lies inside the repaired Regime II box with `twoBladeRegimeIIWeights π qF` feasible and
`twoBladeSlemII π = 37/77`, yet `slem π q = 40/77` and every feasible matrix satisfies
$37/77 < \mu(\pi, q)$. -/
theorem erratum_m2_regimeIII_counterexample :
    let π : Fin 5 → ℝ := ![5 / 24, 1 / 24, 1 / 24, 8 / 24, 9 / 24]
    let qF : Fin 2 → ℝ := ![1 / 480, 1 / 12]
    let q := twoBladeRegimeIIWeights π qF
    IsPositiveDist π ∧ π 0 ^ 2 < twoBladeS π 0 * twoBladeS π 1 ∧
      4 * twoBladeS π 0 * twoBladeS π 1 < 2 * π 0 ^ 2 + π 0 * (twoBladeS π 0 + twoBladeS π 1) ∧
      twoBladeRegimeIIMu π 0 = 65 / 77 ∧ twoBladeRegimeIIMu π 1 = 15 / 77 ∧
      twoBladeSlemII π = 37 / 77 ∧
      (∀ i : Fin 2, twoBladeRegimeIILowerBound π i ≤ qF i ∧
        qF i ≤ twoBladeRegimeIIUpperBound π i) ∧
      IsFeasibleGivenFriends π qF q ∧ slem π q = 40 / 77 ∧
      ∀ q' : Matrix (Fin 5) (Fin 5) ℝ, IsFeasibleFriendshipWeights (m := 2) π q' →
        37 / 77 < slem π q' := by
  intro π qF q
  have hπ : IsPositiveDist π := (isPositiveDist_def π).mpr fun i ↦ by fin_cases i <;> norm_num [π]
  have hS0 : twoBladeS π 0 = 2 / 24 := by norm_num [twoBladeS_zero, π]
  have hS1 : twoBladeS π 1 = 17 / 24 := by norm_num [twoBladeS_one, π]
  have hm0 : twoBladeRegimeIIMu π 0 = 65 / 77 := by
    rw [twoBladeRegimeIIMu_zero, twoBladeA0_def, hS0, hS1]; norm_num [π]
  have hm1 : twoBladeRegimeIIMu π 1 = 15 / 77 := by
    rw [twoBladeRegimeIIMu_one, twoBladeA0_def, hS0, hS1]; norm_num [π]
  have hsII : twoBladeSlemII π = 37 / 77 := by
    rw [twoBladeSlemII_def, twoBladeA0_def, hS0, hS1]; norm_num [π]
  have hB0 : twoBladeB π 0 = 1 / 48 := by rw [twoBladeB_def, bL0, bR0]; norm_num [π]
  have hB1 : twoBladeB π 1 = 3 / 17 := by rw [twoBladeB_def, bL1, bR1]; norm_num [π]
  have hbox : ∀ i : Fin 2, twoBladeRegimeIILowerBound π i ≤ qF i ∧
      qF i ≤ twoBladeRegimeIIUpperBound π i := Fin.forall_fin_two.mpr ⟨by
    rw [twoBladeRegimeIILowerBound_def, twoBladeRegimeIIUpperBound_def, hm0, hsII, hB0, bL0, bR0]
    norm_num [π, qF], by
    rw [twoBladeRegimeIILowerBound_def, twoBladeRegimeIIUpperBound_def, hm1, hsII, hB1, bL1, bR1]
    norm_num [π, qF]⟩
  have hfeas : IsFeasibleGivenFriends π qF q := (twoBladeRegimeII_feasible_iff hπ qF).mpr <|
    Fin.forall_fin_two.mpr ⟨by rw [hm0, bL0, bR0]; norm_num [π, qF],
      by rw [hm1, bL1, bR1]; norm_num [π, qF]⟩
  have hslem : slem π q = 40 / 77 := by
    refine le_antisymm ?_ (regimeIII_rayleigh_upper qF)
    rw [show q = balancedFriendshipWeights π qF (twoBladeRegimeIIMu π) from
        twoBladeRegimeIIWeights_def π qF,
      slem_balancedFriendshipWeights_le_iff (m := 2) hπ _ _ (40 / 77)]
    refine ⟨?_, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · rw [twoBlade_starSlem_le_iff hπ _ (by norm_num), hm0, hm1, hS0, hS1]
      intro d₁ d₂
      have hlo := twoBlade_quadForm2_nonneg_of_disc (1492 / (77 * 576)) (2516 / (77 * 576))
        (1717 / (77 * 576)) (by norm_num) (by norm_num) (by norm_num) d₁ d₂
      have hhi : 0 ≤ 3 / (77 * 576) * (26 * d₁ - 51 * d₂) ^ 2 := by positivity
      norm_num [π] at *; exact ⟨by linarith, by linarith⟩
    · rw [twoBlade_balanced_friendEigenvalue_abs_le_iff hπ, hm0, hB0]; norm_num [qF]
    · rw [twoBlade_balanced_friendEigenvalue_abs_le_iff hπ, hm1, hB1]; norm_num [qF]
  refine ⟨hπ, by rw [hS0, hS1]; norm_num [π], by rw [hS0, hS1]; norm_num [π], hm0, hm1, hsII,
    hbox, hfeas, hslem, fun q' hq' ↦ ?_⟩
  by_contra hle
  obtain ⟨hq'_eq, _⟩ := twoBladeRegimeII_rigidity hπ hq' (hsII ▸ not_lt.mp hle)
  have h40 := regimeIII_rayleigh_upper (fun i ↦ q' (bladeLeft i) (bladeRight i))
  dsimp only at h40; change 40 / 77 ≤ slem π _ at h40; rw [← hq'_eq] at h40; linarith

/-- **Erratum (`sec:m2` / Regime II $\mu_i < 1$ condition)**: $\pi_0^2 < S_1 S_2$ alone does not
ensure $\mu_1 < 1$ or feasibility of the Regime II formula. On
$\pi = [20/422, 1/422, 1/422, 200/422, 200/422]$, $\pi_0^2 < S_1 S_2$ and
$4 S_1 S_2 < 2\pi_0^2 + \pi_0(S_1 + S_2)$ hold, `twoBladeRegimeIIMu π 0 = 410/281 > 1`, and
`twoBladeRegimeIIWeights π qF` is infeasible for every `qF`. -/
theorem erratum_m2_regimeII_mu_gt_one :
    let π : Fin 5 → ℝ := ![20 / 422, 1 / 422, 1 / 422, 200 / 422, 200 / 422]
    IsPositiveDist π ∧ π 0 ^ 2 < twoBladeS π 0 * twoBladeS π 1 ∧
      4 * twoBladeS π 0 * twoBladeS π 1 < 2 * π 0 ^ 2 + π 0 * (twoBladeS π 0 + twoBladeS π 1) ∧
      twoBladeRegimeIIMu π 0 = 410 / 281 ∧ 1 < twoBladeRegimeIIMu π 0 ∧ ∀ qF : Fin 2 → ℝ,
        ¬ IsFeasibleFriendshipWeights (m := 2) π (twoBladeRegimeIIWeights π qF) := by
  intro π
  have hπ : IsPositiveDist π := (isPositiveDist_def π).mpr fun i ↦ by fin_cases i <;> norm_num [π]
  have hS0 : twoBladeS π 0 = 2 / 422 := by norm_num [twoBladeS_zero, π]
  have hS1 : twoBladeS π 1 = 400 / 422 := by norm_num [twoBladeS_one, π]
  have hm0 : twoBladeRegimeIIMu π 0 = 410 / 281 := by
    rw [twoBladeRegimeIIMu_zero, twoBladeA0_def, hS0, hS1]; norm_num [π]
  refine ⟨hπ, by rw [hS0, hS1]; norm_num [π], by rw [hS0, hS1]; norm_num [π], hm0,
    by rw [hm0]; norm_num, fun qF hq ↦ ?_⟩
  have hf := (twoBladeRegimeII_feasible_iff hπ qF).mp ((isFeasibleGivenFriends_def _ _ _).mpr
    ⟨hq, fun i ↦ twoBladeRegimeIIWeights_def π qF ▸
      balancedFriendshipWeights_bladeLeft_bladeRight π qF _ i⟩) 0
  rw [hm0, bL0, bR0] at hf; norm_num [π] at hf; linarith

/-- **Erratum (`sec:m2` / Regime II upper bound)**: the paper's literal Regime II upper bound
(`eq:201810163031`) $q_{2i-1, 2i} \le (1 - \mu_i) \min\{\pi_{2i-1}, \pi_{2i}\}$ omits
$q_{2i-1, 2i} \le B_i (1 - \mu_i + s_{\mathrm{II}})$. On
$\pi = [2/40, 18/40, 18/40, 1/40, 1/40]$ with $q_F = [41/100, 1/100]$, Regime II applies with
`twoBladeSlemII π = 71/91`, all literal Regime II lower and upper bounds hold and give a feasible
matrix, yet `twoBladeRegimeIIUpperBound π 0 < qF 0`, `slem π q = 3502/4095 > 71/91`, and every
feasible matrix with $q_{1,2} = 41/100$ has SLEM strictly greater than $71/91$. -/
theorem erratum_m2_regimeII_upper_literal :
    let π : Fin 5 → ℝ := ![2 / 40, 18 / 40, 18 / 40, 1 / 40, 1 / 40]
    let qF : Fin 2 → ℝ := ![41 / 100, 1 / 100]
    let q := twoBladeRegimeIIWeights π qF
    IsPositiveDist π ∧ π 0 ^ 2 < twoBladeS π 0 * twoBladeS π 1 ∧
      2 * π 0 ^ 2 + π 0 * (twoBladeS π 0 + twoBladeS π 1) ≤
        4 * twoBladeS π 0 * twoBladeS π 1 ∧
      twoBladeSlemII π = 71 / 91 ∧
      π 0 * (twoBladeS π 0 - twoBladeS π 1) / twoBladeA0 π ≤ qF 0 ∧
      π 0 * (twoBladeS π 1 - twoBladeS π 0) / twoBladeA0 π ≤ qF 1 ∧
      (∀ i : Fin 2, 0 ≤ qF i ∧ qF i ≤ (1 - twoBladeRegimeIIMu π i) *
        min (π (bladeLeft i)) (π (bladeRight i))) ∧
      IsFeasibleGivenFriends π qF q ∧ twoBladeRegimeIIUpperBound π 0 < qF 0 ∧
      friendEigenvalue (m := 2) π q 0 = -(3502 / 4095) ∧ 71 / 91 < (3502 : ℝ) / 4095 ∧
      slem π q = 3502 / 4095 ∧
      ∀ q' : Matrix (Fin 5) (Fin 5) ℝ, IsFeasibleFriendshipWeights (m := 2) π q' →
        q' 1 2 = 41 / 100 → 71 / 91 < slem π q' := by
  intro π qF q
  have hπ : IsPositiveDist π := (isPositiveDist_def π).mpr fun i ↦ by fin_cases i <;> norm_num [π]
  have hS0 : twoBladeS π 0 = 36 / 40 := by norm_num [twoBladeS_zero, π]
  have hS1 : twoBladeS π 1 = 2 / 40 := by norm_num [twoBladeS_one, π]
  have hreg : 2 * π 0 ^ 2 + π 0 * (twoBladeS π 0 + twoBladeS π 1) ≤
      4 * twoBladeS π 0 * twoBladeS π 1 := by rw [hS0, hS1]; norm_num [π]
  have hsII : twoBladeSlemII π = 71 / 91 := by
    rw [twoBladeSlemII_def, twoBladeA0_def, hS0, hS1]; norm_num [π]
  have hm0 : twoBladeRegimeIIMu π 0 = 3 / 91 := by
    rw [twoBladeRegimeIIMu_zero, twoBladeA0_def, hS0, hS1]; norm_num [π]
  have hm1 : twoBladeRegimeIIMu π 1 = 37 / 91 := by
    rw [twoBladeRegimeIIMu_one, twoBladeA0_def, hS0, hS1]; norm_num [π]
  have hB0 : twoBladeB π 0 = 9 / 40 := by rw [twoBladeB_def, bL0, bR0]; norm_num [π]
  have hB1 : twoBladeB π 1 = 1 / 80 := by rw [twoBladeB_def, bL1, bR1]; norm_num [π]
  have hlo0 : π 0 * (twoBladeS π 0 - twoBladeS π 1) / twoBladeA0 π ≤ qF 0 := by
    rw [twoBladeA0_def, hS0, hS1]; norm_num [π, qF]
  have hlo1 : π 0 * (twoBladeS π 1 - twoBladeS π 0) / twoBladeA0 π ≤ qF 1 := by
    rw [twoBladeA0_def, hS0, hS1]; norm_num [π, qF]
  have hlit : ∀ i : Fin 2, 0 ≤ qF i ∧ qF i ≤ (1 - twoBladeRegimeIIMu π i) *
      min (π (bladeLeft i)) (π (bladeRight i)) := Fin.forall_fin_two.mpr
    ⟨by rw [hm0, bL0, bR0]; norm_num [π, qF], by rw [hm1, bL1, bR1]; norm_num [π, qF]⟩
  have hfeas : IsFeasibleGivenFriends π qF q := (twoBladeRegimeII_feasible_iff hπ qF).mpr hlit
  have hbox0 : twoBladeRegimeIIUpperBound π 0 < qF 0 := by
    rw [twoBladeRegimeIIUpperBound_def, hm0, hsII, hB0, bL0, bR0]; norm_num [π, qF]
  have hfe0 : friendEigenvalue (m := 2) π q 0 = -(3502 / 4095) := by
    rw [show q = balancedFriendshipWeights π qF (twoBladeRegimeIIMu π) from
        twoBladeRegimeIIWeights_def π qF, friendEigenvalue_balancedFriendshipWeights hπ,
      hm0, bL0, bR0]; norm_num [π, qF]
  have hfe1 : friendEigenvalue (m := 2) π q 1 = -(94 / 455) := by
    rw [show q = balancedFriendshipWeights π qF (twoBladeRegimeIIMu π) from
        twoBladeRegimeIIWeights_def π qF, friendEigenvalue_balancedFriendshipWeights hπ,
      hm1, bL1, bR1]; norm_num [π, qF]
  have hslem : slem π q = 3502 / 4095 := by
    refine le_antisymm ?_ ?_
    · rw [show q = balancedFriendshipWeights π qF (twoBladeRegimeIIMu π) from
          twoBladeRegimeIIWeights_def π qF,
        slem_balancedFriendshipWeights_le_iff (m := 2) hπ _ _ (3502 / 4095)]
      refine ⟨(twoBladeRegimeII_starSlem_eq hπ hreg).le.trans (by rw [hsII]; norm_num),
        Fin.forall_fin_two.mpr ⟨by rw [← twoBladeRegimeIIWeights_def, hfe0]; norm_num,
          by rw [← twoBladeRegimeIIWeights_def, hfe1]; norm_num⟩⟩
    · dsimp only [q] at hfe0 ⊢; rw [twoBladeRegimeIIWeights_def] at hfe0 ⊢
      exact balanced_slem_ge_of_friend_symm hπ (by norm_num [π]) qF (twoBladeRegimeIIMu π)
        (Or.inl hfe0)
  refine ⟨hπ, by rw [hS0, hS1]; norm_num [π], hreg, hsII, hlo0, hlo1, hlit, hfeas, hbox0, hfe0,
    by norm_num, hslem, fun q' hq' h12 ↦ ?_⟩
  rw [← hsII]
  exact twoBladeRegimeII_outside_box_strictly_gt hπ hq' ⟨0, Or.inr (by
    rw [bL0, bR0, h12]; linarith [hbox0, show qF 0 = 41 / 100 by norm_num [qF]])⟩

/-- **Erratum (`sec:m2` / Regime II lower bound)**: the paper's literal Regime II lower bounds
(`eq:201810163031`) $\pi_0 (S_1 - S_2) / A_0 \le q_{1,2}$ and
$\pi_0 (S_2 - S_1) / A_0 \le q_{3,4}$ omit the harmonic-mean factor $B_i$ on
$1 - \mu_i - s_{\mathrm{II}}$. On $\pi = [4, 8, 8, 2, 2]$ with $q_F = [1/4, 0]$, Regime II
applies with `twoBladeSlemII π = 5/7`, all literal Regime II lower and upper bounds hold and give
a feasible matrix, yet `qF 0 < twoBladeRegimeIILowerBound π 0`,
`friendEigenvalue π q 0 = 89/112`, `slem π q = 89/112 > 5/7`, and every feasible matrix with
$q_{1,2} = 1/4$ has SLEM strictly greater than $5/7$. -/
theorem erratum_m2_regimeII_lower_literal :
    let π : Fin 5 → ℝ := ![4, 8, 8, 2, 2]
    let qF : Fin 2 → ℝ := ![1 / 4, 0]
    let q := twoBladeRegimeIIWeights π qF
    IsPositiveDist π ∧ π 0 ^ 2 < twoBladeS π 0 * twoBladeS π 1 ∧
      2 * π 0 ^ 2 + π 0 * (twoBladeS π 0 + twoBladeS π 1) ≤
        4 * twoBladeS π 0 * twoBladeS π 1 ∧
      twoBladeSlemII π = 5 / 7 ∧
      π 0 * (twoBladeS π 0 - twoBladeS π 1) / twoBladeA0 π ≤ qF 0 ∧
      π 0 * (twoBladeS π 1 - twoBladeS π 0) / twoBladeA0 π ≤ qF 1 ∧
      (∀ i : Fin 2, 0 ≤ qF i ∧ qF i ≤ (1 - twoBladeRegimeIIMu π i) *
        min (π (bladeLeft i)) (π (bladeRight i))) ∧
      IsFeasibleGivenFriends π qF q ∧ qF 0 < twoBladeRegimeIILowerBound π 0 ∧
      friendEigenvalue (m := 2) π q 0 = 89 / 112 ∧ (5 / 7 : ℝ) < 89 / 112 ∧
      slem π q = 89 / 112 ∧
      ∀ q' : Matrix (Fin 5) (Fin 5) ℝ, IsFeasibleFriendshipWeights (m := 2) π q' →
        q' 1 2 = 1 / 4 → 5 / 7 < slem π q' := by
  intro π qF q
  have hπ : IsPositiveDist π := (isPositiveDist_def π).mpr fun i ↦ by fin_cases i <;> norm_num [π]
  have hS0 : twoBladeS π 0 = 16 := by norm_num [twoBladeS_zero, π]
  have hS1 : twoBladeS π 1 = 4 := by norm_num [twoBladeS_one, π]
  have hreg : 2 * π 0 ^ 2 + π 0 * (twoBladeS π 0 + twoBladeS π 1) ≤
      4 * twoBladeS π 0 * twoBladeS π 1 := by rw [hS0, hS1]; norm_num [π]
  have hsII : twoBladeSlemII π = 5 / 7 := by
    rw [twoBladeSlemII_def, twoBladeA0_def, hS0, hS1]; norm_num [π]
  have hm0 : twoBladeRegimeIIMu π 0 = 1 / 7 := by
    rw [twoBladeRegimeIIMu_zero, twoBladeA0_def, hS0, hS1]; norm_num [π]
  have hm1 : twoBladeRegimeIIMu π 1 = 3 / 7 := by
    rw [twoBladeRegimeIIMu_one, twoBladeA0_def, hS0, hS1]; norm_num [π]
  have hB0 : twoBladeB π 0 = 4 := by rw [twoBladeB_def, bL0, bR0]; norm_num [π]
  have hlo0 : π 0 * (twoBladeS π 0 - twoBladeS π 1) / twoBladeA0 π ≤ qF 0 := by
    rw [twoBladeA0_def, hS0, hS1]; norm_num [π, qF]
  have hlo1 : π 0 * (twoBladeS π 1 - twoBladeS π 0) / twoBladeA0 π ≤ qF 1 := by
    rw [twoBladeA0_def, hS0, hS1]; norm_num [π, qF]
  have hlit : ∀ i : Fin 2, 0 ≤ qF i ∧ qF i ≤ (1 - twoBladeRegimeIIMu π i) *
      min (π (bladeLeft i)) (π (bladeRight i)) := Fin.forall_fin_two.mpr
    ⟨by rw [hm0, bL0, bR0]; norm_num [π, qF], by rw [hm1, bL1, bR1]; norm_num [π, qF]⟩
  have hfeas : IsFeasibleGivenFriends π qF q := (twoBladeRegimeII_feasible_iff hπ qF).mpr hlit
  have hbox0 : qF 0 < twoBladeRegimeIILowerBound π 0 := by
    rw [twoBladeRegimeIILowerBound_def, hm0, hsII, hB0]; norm_num [qF]
  have hfe0 : friendEigenvalue (m := 2) π q 0 = 89 / 112 := by
    rw [show q = balancedFriendshipWeights π qF (twoBladeRegimeIIMu π) from
        twoBladeRegimeIIWeights_def π qF, friendEigenvalue_balancedFriendshipWeights hπ,
      hm0, bL0, bR0]; norm_num [π, qF]
  have hfe1 : friendEigenvalue (m := 2) π q 1 = 4 / 7 := by
    rw [show q = balancedFriendshipWeights π qF (twoBladeRegimeIIMu π) from
        twoBladeRegimeIIWeights_def π qF, friendEigenvalue_balancedFriendshipWeights hπ,
      hm1, bL1, bR1]; norm_num [π, qF]
  have hslem : slem π q = 89 / 112 := by
    refine le_antisymm ?_ ?_
    · rw [show q = balancedFriendshipWeights π qF (twoBladeRegimeIIMu π) from
          twoBladeRegimeIIWeights_def π qF,
        slem_balancedFriendshipWeights_le_iff (m := 2) hπ _ _ (89 / 112)]
      refine ⟨(twoBladeRegimeII_starSlem_eq hπ hreg).le.trans (by rw [hsII]; norm_num),
        Fin.forall_fin_two.mpr ⟨by rw [← twoBladeRegimeIIWeights_def, hfe0]; norm_num,
          by rw [← twoBladeRegimeIIWeights_def, hfe1]; norm_num⟩⟩
    · dsimp only [q] at hfe0 ⊢; rw [twoBladeRegimeIIWeights_def] at hfe0 ⊢
      exact balanced_slem_ge_of_friend_symm hπ (by norm_num [π]) qF (twoBladeRegimeIIMu π)
        (Or.inr hfe0)
  refine ⟨hπ, by rw [hS0, hS1]; norm_num [π], hreg, hsII, hlo0, hlo1, hlit, hfeas, hbox0, hfe0,
    by norm_num, hslem, fun q' hq' h12 ↦ ?_⟩
  rw [← hsII]
  exact twoBladeRegimeII_outside_box_strictly_gt hπ hq' ⟨0, Or.inl (by
    rw [bL0, bR0, h12]; linarith [hbox0, show qF 0 = 1 / 4 by norm_num [qF]])⟩

/-- **Erratum (`sec:m2` / Example 1 rounding and $q_{1,2}$ boundary)**: in Example 1
($\pi = [3, 1, 1, 1, 3]$), $6.9282$ is only a decimal approximation to $4\sqrt{3}$, and
$q_{1,2}$ cannot be raised arbitrarily up to $\min\{\pi_1, \pi_2\} = 1$ without increasing SLEM:
at $q_{1,2} = 1/2$ and $q_{3,4} = 1/20 \le t_*$, `balancedFriendshipWeights ex1Pi ![1/2, 1/20]
![1/2, 1/2]` is feasible with SLEM `1/2 > ex1Slem (1/20)`, and every feasible matrix on `ex1Pi`
with $q_{1,2} = 1/2$ satisfies $1/2 \le \mu(\pi, q)$. -/
theorem erratum_m2_ex1_rounding_and_q12 :
    let q0 := balancedFriendshipWeights ex1Pi ![1 / 2, 1 / 20] ![1 / 2, 1 / 2]
    |(4 * Real.sqrt 3 : ℝ) - 6.9282| < 1e-5 ∧ (4 * Real.sqrt 3 : ℝ) ≠ 6.9282 ∧
      (1 / 20 : ℝ) ≤ ex1Threshold ∧ IsFeasibleGivenFriends ex1Pi ![1 / 2, 1 / 20] q0 ∧
      slem ex1Pi q0 = 1 / 2 ∧ ex1Slem (1 / 20) < 1 / 2 ∧
      ∀ q : Matrix (Fin 5) (Fin 5) ℝ, IsFeasibleFriendshipWeights (m := 2) ex1Pi q →
        q 1 2 = 1 / 2 → 1 / 2 ≤ slem ex1Pi q := by
  intro q0
  have hlo : (6.9282 : ℝ) < 4 * Real.sqrt 3 := lt_of_pow_lt_pow_left₀ 2 (by positivity)
    (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
  have hhi : (4 * Real.sqrt 3 : ℝ) < 6.9282 + 1e-5 := lt_of_pow_lt_pow_left₀ 2 (by positivity)
    (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
  have ht20 : (1 / 20 : ℝ) ≤ ex1Threshold := by
    rw [ex1Threshold_def]
    have h70 : (420 / 53 : ℝ) ≤ Real.sqrt 70 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3) (by positivity) h70]
  have hfeas : IsFeasibleGivenFriends ex1Pi ![1 / 2, 1 / 20] q0 := by
    rw [twoBlade_balanced_isFeasibleGivenFriends_iff isPositiveDist_ex1Pi]
    refine ⟨Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩,
      Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩,
      Fin.forall_fin_two.mpr ⟨by rw [bL0, bR0, ex1Pi_def]; norm_num,
        by rw [bL1, bR1, ex1Pi_def]; norm_num⟩,
      by rw [twoBladeS_ex1Pi_zero, twoBladeS_ex1Pi_one, ex1Pi_def]; norm_num⟩
  have hlb : ∀ q : Matrix (Fin 5) (Fin 5) ℝ, IsFeasibleFriendshipWeights (m := 2) ex1Pi q →
      q 1 2 = 1 / 2 → 1 / 2 ≤ slem ex1Pi q := by
    intro q hq h12
    let x : Fin 5 → ℝ := ![0, -2, -2, 1, 1]
    have horth : ∑ k : Fin 5, ex1Pi k * x k = 0 := by
      rw [Fin.sum_univ_five, ex1Pi_def]; norm_num [x]
    have hpos : 0 < ∑ k : Fin 5, ex1Pi k * x k ^ 2 := by
      rw [Fin.sum_univ_five, ex1Pi_def]; norm_num [x]
    obtain ⟨_, _, _, _, _, _, h0, h1, h2, _, _⟩ := isFeasibleFriendshipWeights_twoBlade_bounds hq
    rw [ex1Pi_def] at h0 h1 h2; norm_num at h0 h1 h2
    refine le_slem_of_test_vector_lower isPositiveDist_ex1Pi hq.isSymm x horth hpos ?_
    rw [quad_symmLaplacian_twoBlade hq.isSymm hq.zero_of_not_adj, Fin.sum_univ_five, ex1Pi_def]
    norm_num [x]; linarith
  have hslem : slem ex1Pi q0 = 1 / 2 := by
    refine le_antisymm ?_ (hlb q0 ((isFeasibleGivenFriends_def _ _ _).mp hfeas).1 (by
      have h := balancedFriendshipWeights_bladeLeft_bladeRight ex1Pi ![1 / 2, 1 / 20]
        ![1 / 2, 1 / 2] 0
      rw [bL0, bR0] at h; dsimp only [q0]; simpa only [Matrix.cons_val_zero] using h))
    rw [slem_balancedFriendshipWeights_le_iff (m := 2) isPositiveDist_ex1Pi]
    refine ⟨?_, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · rw [twoBlade_starSlem_le_iff isPositiveDist_ex1Pi _ (by norm_num),
        twoBladeS_ex1Pi_zero, twoBladeS_ex1Pi_one, ex1Pi_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      intro d₁ d₂; constructor <;>
        [nlinarith [sq_nonneg (d₁ + 2 * d₂)]; nlinarith [sq_nonneg (d₁ - d₂)]]
    · rw [twoBlade_balanced_friendEigenvalue_abs_le_iff isPositiveDist_ex1Pi,
        twoBladeB_ex1Pi_zero]; norm_num
    · rw [twoBlade_balanced_friendEigenvalue_abs_le_iff isPositiveDist_ex1Pi,
        twoBladeB_ex1Pi_one]; norm_num
  have hex1_lt : ex1Slem (1 / 20) < 1 / 2 := by
    have h0 : ex1Slem 0 = 1 / 2 := by
      rw [ex1Slem_def]; norm_num
      field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']; ring
    exact h0 ▸ ex1Slem_strictAntiOn ⟨le_rfl, ex1Threshold_pos.le⟩ ⟨by norm_num, ht20⟩
      (by norm_num)
  exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, hlo.ne', ht20, hfeas, hslem, hex1_lt, hlb⟩

end arxiv_2501_02117
end Papers
