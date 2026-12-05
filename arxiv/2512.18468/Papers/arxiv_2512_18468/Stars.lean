module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Berend, Michael D. Boshernitzan, "A
   cop-robber game on metric graphs", arXiv:2512.18468, https://arxiv.org/abs/2512.18468v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniel Berend and Michael D. Boshernitzan,
"A cop-robber game on metric graphs", arXiv:2512.18468 (v1), https://arxiv.org/abs/2512.18468v1.
Original paper copyright (c) 2025 Daniel Berend and Michael D. Boshernitzan, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See Papers/arxiv_2512_18468/README.md.
-/

public import Papers.arxiv_2512_18468.StarBasic

/-!
# Critical Cop Speed Upper Bound on Star Metric Graphs

This module builds on `Papers.arxiv_2512_18468.StarBasic` to formalize the cyclic excursion
schedule and critical-speed upper bound on $k$-star metric graphs $S_k(\ell)$ ($k \ge 3$) from
Daniel Berend and Michael D. Boshernitzan (`arXiv:2512.18468v1`, Sections 2 and 4):

1. **Cyclic active-arm selection and one-iteration expansion**: `starActiveArm` and
   `starGraph_one_iteration_expansion`, showing that a single speed-$s$ excursion along arm `0`
   either captures a $1$-Lipschitz robber or expands the cleared zones on arms `0` and
   `2 ≤ j < k - 1` by the growth factor $\lambda = \mathrm{starGrowthRoot}\ k\ s > 1$.
2. **Bi-infinite geometric excursion schedule and critical speed bound**: `starScheduleTime`,
   `starGeometricSchedule`, `starGeometricSchedule_expansion_or_capture`, `starThreeClearSchedule`,
   `starThreeClearSchedule_clear_arm`, `hasWinningSpeed_starGraph_of_gt`, and
   $s^*(S_k(\ell)) \le (2k - 3)^+$ (`criticalSpeed_starGraph_le`) for all $k \ge 3$.

## Main declarations

- `starActiveArm`, `starGraph_one_iteration_expansion`: cyclic active-arm selector and
  one-iteration free-zone expansion on `starGraph k ℓ hℓ`.
- `starScheduleTime`, `starGeometricSchedule`, `starGeometricSchedule_expansion_or_capture`:
  bi-infinite geometric partition and cumulative expansion guarantee.
- `starThreeClearSchedule`, `starThreeClearSchedule_clear_arm`: $3$-star clearing specialization
  for degree-$3$ vertices on comb metric graphs.
- `hasWinningSpeed_starGraph_of_gt`, `criticalSpeed_starGraph_le`: every speed $s > 2k - 3$ is
  winning on $S_k(\ell)$ ($k \ge 3$), giving $s^*(S_k(\ell)) \le (2k - 3)^+$.

## Source correspondence

- `arXiv:2512.18468v1`, Section 2:
  `criticalSpeed_starGraph_le`.
- `arXiv:2512.18468v1`, Section 4:
  `starActiveArm`, `starGraph_one_iteration_expansion`, `starScheduleTime`,
  `starGeometricSchedule`, `starGeometricSchedule_expansion_or_capture`,
  `starThreeClearSchedule`, `starThreeClearSchedule_clear_arm`, `hasWinningSpeed_starGraph_of_gt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_18468

open MetricGraph
open scoped Papers.arxiv_2512_18468

/-! ### 1. Cyclic Active-Arm Selection and One-Iteration Expansion -/

section CyclicStepAndExpansion

/-- Cyclic active-arm selector on the first `k - 1` arms `{0, ..., k - 2}` of `starGraph k ℓ hℓ`
for `k ≥ 3`, sending `n : ℤ` to `(n % (k - 1)).toNat`. -/
def starActiveArm (k : ℕ) (hk : 3 ≤ k) (n : ℤ) : Fin k :=
  ⟨(n % ((k - 1 : ℕ) : ℤ)).toNat, by
    have h0 := Int.emod_nonneg n (by omega : ((k - 1 : ℕ) : ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos n (by omega : (0 : ℤ) < ((k - 1 : ℕ) : ℤ)); omega⟩
lemma starActiveArm_def (k : ℕ) (hk : 3 ≤ k) (n : ℤ) :
    (starActiveArm k hk n).1 = (n % ((k - 1 : ℕ) : ℤ)).toNat := rfl
lemma starActiveArm_lt {k : ℕ} (hk : 3 ≤ k) (n : ℤ) : (starActiveArm k hk n).1 < k - 1 := by
  rw [starActiveArm_def]
  have h0 := Int.emod_nonneg n (by omega : ((k - 1 : ℕ) : ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos n (by omega : (0 : ℤ) < ((k - 1 : ℕ) : ℤ)); omega
@[simp] lemma starActiveArm_of_lt {k : ℕ} (hk : 3 ≤ k) {j : ℕ} (hj : j < k - 1) :
    starActiveArm k hk (j : ℤ) = ⟨j, by omega⟩ := by
  ext; rw [starActiveArm_def, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
lemma starActiveArm_add_period {k : ℕ} (hk : 3 ≤ k) (n : ℤ) :
    starActiveArm k hk (n + ((k - 1 : ℕ) : ℤ)) = starActiveArm k hk n := by
  ext; simp only [starActiveArm_def, Int.add_emod_right]

private lemma starActiveArm_inj_offset {k : ℕ} (hk : 3 ≤ k) (n : ℤ) {j₁ j₂ : ℕ}
    (hj₁ : j₁ < k - 1) (hj₂ : j₂ < k - 1)
    (heq : starActiveArm k hk (n + (j₁ : ℤ)) = starActiveArm k hk (n + (j₂ : ℤ))) :
    j₁ = j₂ := by
  have hval : (((n + (j₁ : ℤ)) % ((k - 1 : ℕ) : ℤ)).toNat : ℤ) =
      (((n + (j₂ : ℤ)) % ((k - 1 : ℕ) : ℤ)).toNat : ℤ) :=
    congrArg (fun i : Fin k ↦ (i.1 : ℤ)) heq
  have h0₁ := Int.emod_nonneg (n + (j₁ : ℤ)) (by omega : ((k - 1 : ℕ) : ℤ) ≠ 0)
  have h0₂ := Int.emod_nonneg (n + (j₂ : ℤ)) (by omega : ((k - 1 : ℕ) : ℤ) ≠ 0)
  rw [Int.toNat_of_nonneg h0₁, Int.toNat_of_nonneg h0₂] at hval
  have hdiv : ((k - 1 : ℕ) : ℤ) ∣ (n + (j₁ : ℤ)) - (n + (j₂ : ℤ)) :=
    Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hval)
  rw [show (n + (j₁ : ℤ)) - (n + (j₂ : ℤ)) = (j₁ : ℤ) - (j₂ : ℤ) by ring] at hdiv
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · have hdiv' : ((k - 1 : ℕ) : ℤ) ∣ (j₂ : ℤ) - (j₁ : ℤ) := by simpa using hdiv.neg_right
    have := Int.le_of_dvd (by omega) hdiv'; omega
  · rfl
  · have := Int.le_of_dvd (by omega) hdiv; omega

lemma exists_offset_starActiveArm {k : ℕ} (hk : 3 ≤ k) (n : ℤ) {i : Fin k} (hi : i.1 < k - 1) :
    ∃ j : ℕ, j < k - 1 ∧ starActiveArm k hk (n + (j : ℤ)) = i := by
  let M : ℤ := ((k - 1 : ℕ) : ℤ)
  have hM_pos : 0 < M := by omega
  let r : ℤ := ((i.1 : ℤ) - n) % M
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hM_pos.ne'
  have hrM : r < M := Int.emod_lt_of_pos _ hM_pos
  refine ⟨r.toNat, by omega, ?_⟩
  ext; rw [starActiveArm_def, Int.toNat_of_nonneg hr0]
  have hmod : (n + r) % M = (i.1 : ℤ) := by
    calc (n + (((i.1 : ℤ) - n) % M)) % M
        = (n + ((i.1 : ℤ) - n)) % M := by rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
      _ = (i.1 : ℤ) % M := by ring_nf
      _ = (i.1 : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod, Int.toNat_natCast]

private theorem starGraph_cyclic_step_expansion {k : ℕ} (hk : 3 ≤ k)
    (ℓ : Fin k → ℝ) (hℓ : ∀ i, 0 < ℓ i) {s t₀ d : ℝ}
    (hs : 2 * (k : ℝ) - 3 < s) (hd : 0 < d) (n : ℤ)
    {f g : ℝ → (starGraph k ℓ hℓ).Point}
    (hf : Set.EqOn f (starExcursion ℓ hℓ (starActiveArm k hk n) s t₀ d) (Set.Icc t₀ (t₀ + d)))
    (hg : LipschitzOnWith 1 g (Set.Icc t₀ (t₀ + d)))
    (hg_ne : g t₀ ≠ .vertex none)
    (hg_last : starArmCoord ℓ hℓ ⟨k - 1, by omega⟩ (g t₀) = 0)
    (hg_clear : ∀ (j : ℕ), 1 ≤ j → j < k - 1 →
      0 < starArmCoord ℓ hℓ (starActiveArm k hk (n + (j : ℤ))) (g t₀) →
      (∑ r ∈ Finset.range j, (starGrowthRoot k s) ^ r) * d <
        starArmCoord ℓ hℓ (starActiveArm k hk (n + (j : ℤ))) (g t₀)) :
    (∃ t ∈ Set.Icc t₀ (t₀ + d), f t = g t) ∨
      (∃! i_rob : Fin k, i_rob.1 < k - 1 ∧
        ∀ t ∈ Set.Icc t₀ (t₀ + d), 0 < starArmCoord ℓ hℓ i_rob (g t)) ∧
      starArmCoord ℓ hℓ ⟨k - 1, by omega⟩ (g (t₀ + d)) = 0 ∧
      (0 < starArmCoord ℓ hℓ (starActiveArm k hk n) (g (t₀ + d)) →
        (starGrowthRoot k s * ∑ r ∈ Finset.range (k - 2), (starGrowthRoot k s) ^ r) * d <
          starArmCoord ℓ hℓ (starActiveArm k hk n) (g (t₀ + d))) ∧
      (∀ (j : ℕ), 2 ≤ j → j < k - 1 →
        0 < starArmCoord ℓ hℓ (starActiveArm k hk (n + (j : ℤ))) (g (t₀ + d)) →
        starGrowthRoot k s * ((∑ r ∈ Finset.range (j - 1), (starGrowthRoot k s) ^ r) * d) <
          starArmCoord ℓ hℓ (starActiveArm k hk (n + (j : ℤ))) (g (t₀ + d))) := by
  by_cases hcap : ∃ t ∈ Set.Icc t₀ (t₀ + d), f t = g t
  · exact Or.inl hcap
  right
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hs1 : 1 < s := by linarith
  have hq_pos : 0 < starGrowthRoot k s := starGrowthRoot_pos hk hs
  obtain ⟨i_rob, hi_pos₀, hi_uniq₀⟩ := existsUnique_starArmCoord_pos_of_ne_center ℓ hℓ hg_ne
  have hi_lt : i_rob.1 < k - 1 := by
    have hne : i_rob ≠ ⟨k - 1, by omega⟩ := fun heq ↦ by rw [heq] at hi_pos₀; linarith
    have := i_rob.2; have hval : i_rob.1 ≠ k - 1 := fun hv ↦ hne (Fin.ext hv); omega
  obtain ⟨j₀, hj₀_lt, hj₀_eq⟩ := exists_offset_starActiveArm hk n hi_lt
  have hstay_and_end :
      (∀ t ∈ Set.Icc t₀ (t₀ + d), 0 < starArmCoord ℓ hℓ i_rob (g t)) ∧
      (j₀ = 0 →
        (starGrowthRoot k s * ∑ r ∈ Finset.range (k - 2), (starGrowthRoot k s) ^ r) * d <
          starArmCoord ℓ hℓ i_rob (g (t₀ + d))) ∧
      (∀ j : ℕ, 1 ≤ j → j < k - 1 → i_rob = starActiveArm k hk (n + (j : ℤ)) →
        starGrowthRoot k s * ((∑ r ∈ Finset.range (j - 1), (starGrowthRoot k s) ^ r) * d) <
          starArmCoord ℓ hℓ i_rob (g (t₀ + d))) := by
    rcases Nat.eq_zero_or_pos j₀ with rfl | hj₀_pos
    · have hj₀_eq' : starActiveArm k hk n = i_rob := by simpa using hj₀_eq
      subst hj₀_eq'
      obtain ⟨hstay, _, hbound⟩ :=
        excursion_outward_stay_and_bound ℓ hℓ (starActiveArm k hk n) hs1 hd hf hg hi_pos₀ hcap
      rw [← starGrowthRoot_geom_mul hk hs] at hbound
      refine ⟨hstay, fun _ ↦ hbound, fun j hj1 hj2 heq ↦ ?_⟩
      have h0j := starActiveArm_inj_offset hk n (by omega : 0 < k - 1) hj2 (by simpa using heq)
      omega
    · have hj₀_ge : 1 ≤ j₀ := hj₀_pos
      have hinit := hg_clear j₀ hj₀_ge hj₀_lt (hj₀_eq.symm ▸ hi_pos₀)
      rw [hj₀_eq] at hinit
      have htele := starGrowthRoot_one_add_geom_mul k s (j₀ - 1)
      rw [Nat.sub_add_cancel hj₀_ge] at htele
      rw [← htele, add_mul, one_mul] at hinit
      have hstay_bound : ∀ t ∈ Set.Icc t₀ (t₀ + d),
          starGrowthRoot k s * ((∑ r ∈ Finset.range (j₀ - 1), (starGrowthRoot k s) ^ r) * d) <
            starArmCoord ℓ hℓ i_rob (g t) := fun t ht ↦ by
        have hstep := starArmCoord_sub_le_of_lipschitzOnWith ℓ hℓ hg i_rob ⟨le_rfl, by linarith⟩ ht
          ht.1
        linarith [ht.2]
      have hnn_base : 0 ≤
          starGrowthRoot k s * ((∑ r ∈ Finset.range (j₀ - 1), (starGrowthRoot k s) ^ r) * d) :=
        mul_nonneg hq_pos.le (mul_nonneg (Finset.sum_nonneg fun _ _ ↦
          pow_nonneg hq_pos.le _) hd.le)
      refine ⟨fun t ht ↦ lt_of_le_of_lt hnn_base (hstay_bound t ht),
        fun h0 ↦ absurd h0 (by omega), fun j _ hj2 heq ↦ ?_⟩
      obtain rfl : j₀ = j := starActiveArm_inj_offset hk n hj₀_lt hj2 (hj₀_eq.trans heq)
      exact hstay_bound (t₀ + d) ⟨by linarith, le_rfl⟩
  obtain ⟨hstay, hbound0, hbound_pos⟩ := hstay_and_end
  have hother_end : ∀ i : Fin k, i ≠ i_rob → starArmCoord ℓ hℓ i (g (t₀ + d)) = 0 :=
    (eq_edgeMap_starArmCoord_of_pos ℓ hℓ (hstay (t₀ + d) ⟨by linarith, le_rfl⟩)).2
  have hlast_ne : (⟨k - 1, by omega⟩ : Fin k) ≠ i_rob := fun h ↦ by
    have hv : k - 1 = i_rob.1 := congrArg Fin.val h; omega
  refine ⟨⟨i_rob, ⟨hi_lt, hstay⟩, fun i' ⟨_, hi'⟩ ↦ hi_uniq₀ i' (hi' t₀ ⟨le_rfl, by linarith⟩)⟩,
    hother_end ⟨k - 1, by omega⟩ hlast_ne, ?_, ?_⟩
  · intro hpos0
    have heq0 : starActiveArm k hk n = i_rob := by
      by_contra hne; exact hpos0.ne' (hother_end _ hne)
    have hj₀0 : j₀ = 0 :=
      starActiveArm_inj_offset hk n hj₀_lt (by omega) (hj₀_eq.trans (by simpa using heq0.symm))
    rw [heq0]; exact hbound0 hj₀0
  · intro j hj2 hj_lt hposj
    have heqj : starActiveArm k hk (n + (j : ℤ)) = i_rob := by
      by_contra hne; exact hposj.ne' (hother_end _ hne)
    rw [heqj]; exact hbound_pos j (by omega) hj_lt heqj.symm

/-- One-iteration free-zone expansion on `starGraph k ℓ hℓ` ($k \ge 3$, $s > 2k - 3$, $d > 0$):
if arm `k - 1` is cleared at `t₀`, each arm `1 ≤ j < k - 1` is cleared up to distance
`(∑_{r=0}^{j-1} λ^r) * d`, and the cop `f` performs `starExcursion` along arm `0` on
`[t₀, t₀ + d]`, then either `f` intercepts `g` on `[t₀, t₀ + d]` or `g` stays strictly on a single
arm `i_rob` (`i_rob.1 < k - 1`) throughout `[t₀, t₀ + d]`, keeping arm `k - 1` cleared and
expanding the cleared zones on arm `0` and arms `2 ≤ j < k - 1` by the factor `λ`. -/
theorem starGraph_one_iteration_expansion {k : ℕ} (hk : 3 ≤ k)
    (ℓ : Fin k → ℝ) (hℓ : ∀ i, 0 < ℓ i) {s t₀ d : ℝ}
    (hs : 2 * (k : ℝ) - 3 < s) (hd : 0 < d)
    {f g : ℝ → (starGraph k ℓ hℓ).Point}
    (hf : Set.EqOn f (starExcursion ℓ hℓ ⟨0, by omega⟩ s t₀ d) (Set.Icc t₀ (t₀ + d)))
    (hg : LipschitzOnWith 1 g (Set.Icc t₀ (t₀ + d)))
    (hg_ne : g t₀ ≠ .vertex none)
    (hg_last : starArmCoord ℓ hℓ ⟨k - 1, by omega⟩ (g t₀) = 0)
    (hg_clear : ∀ (j : ℕ), 1 ≤ j → (hj : j < k - 1) →
      0 < starArmCoord ℓ hℓ ⟨j, by omega⟩ (g t₀) →
      (∑ r ∈ Finset.range j, (starGrowthRoot k s) ^ r) * d <
        starArmCoord ℓ hℓ ⟨j, by omega⟩ (g t₀)) :
    (∃ t ∈ Set.Icc t₀ (t₀ + d), f t = g t) ∨
      (∃! i_rob : Fin k, i_rob.1 < k - 1 ∧
        ∀ t ∈ Set.Icc t₀ (t₀ + d), 0 < starArmCoord ℓ hℓ i_rob (g t)) ∧
      starArmCoord ℓ hℓ ⟨k - 1, by omega⟩ (g (t₀ + d)) = 0 ∧
      (starArmCoord ℓ hℓ ⟨0, by omega⟩ (g (t₀ + d)) = 0 ∨
        (starGrowthRoot k s * ∑ r ∈ Finset.range (k - 2), (starGrowthRoot k s) ^ r) * d <
          starArmCoord ℓ hℓ ⟨0, by omega⟩ (g (t₀ + d))) ∧
      (∀ r ∈ Set.Icc 0
          (min ((starGrowthRoot k s * ∑ m ∈ Finset.range (k - 2), (starGrowthRoot k s) ^ m) * d)
            (ℓ ⟨0, by omega⟩)),
        g (t₀ + d) ≠ (starGraph k ℓ hℓ).edgeMap ⟨0, by omega⟩ r) ∧
      (∀ (j : ℕ), 2 ≤ j → (hj : j < k - 1) →
        0 < starArmCoord ℓ hℓ ⟨j, by omega⟩ (g (t₀ + d)) →
        starGrowthRoot k s * ((∑ r ∈ Finset.range (j - 1), (starGrowthRoot k s) ^ r) * d) <
          starArmCoord ℓ hℓ ⟨j, by omega⟩ (g (t₀ + d))) := by
  have harm0 : starActiveArm k hk 0 = ⟨0, by omega⟩ := by
    simpa using starActiveArm_of_lt hk (j := 0) (by omega)
  have hf' : Set.EqOn f (starExcursion ℓ hℓ (starActiveArm k hk 0) s t₀ d)
      (Set.Icc t₀ (t₀ + d)) := by rwa [harm0]
  have hclear' : ∀ (j : ℕ), 1 ≤ j → j < k - 1 →
      0 < starArmCoord ℓ hℓ (starActiveArm k hk (0 + (j : ℤ))) (g t₀) →
      (∑ r ∈ Finset.range j, (starGrowthRoot k s) ^ r) * d <
        starArmCoord ℓ hℓ (starActiveArm k hk (0 + (j : ℤ))) (g t₀) := by
    intro j hj1 hj2; rw [zero_add, starActiveArm_of_lt hk hj2]; exact hg_clear j hj1 hj2
  rcases starGraph_cyclic_step_expansion hk ℓ hℓ hs hd 0 hf' hg hg_ne hg_last hclear' with
    hcap | ⟨huniq, hlast, h0_imp, hj_imp⟩
  · exact Or.inl hcap
  rw [harm0] at h0_imp
  have h0_or : starArmCoord ℓ hℓ ⟨0, by omega⟩ (g (t₀ + d)) = 0 ∨
      (starGrowthRoot k s * ∑ r ∈ Finset.range (k - 2), (starGrowthRoot k s) ^ r) * d <
        starArmCoord ℓ hℓ ⟨0, by omega⟩ (g (t₀ + d)) := by
    rcases eq_or_lt_of_le (starArmCoord_nonneg ℓ hℓ ⟨0, by omega⟩ (g (t₀ + d))) with heq | hpos
    · exact Or.inl heq.symm
    · exact Or.inr (h0_imp hpos)
  refine Or.inr ⟨huniq, hlast, h0_or, fun r hr hge ↦ ?_, fun j hj2 hj_lt ↦ ?_⟩
  · have hr_Icc : r ∈ Set.Icc 0 (ℓ ⟨0, by omega⟩) := ⟨hr.1, hr.2.trans (min_le_right _ _)⟩
    have hcoord_eq : starArmCoord ℓ hℓ ⟨0, by omega⟩ (g (t₀ + d)) = r := by
      rw [hge, starArmCoord_edgeMap_self ℓ hℓ ⟨0, by omega⟩ hr_Icc]
    rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
    · rw [(starGraph k ℓ hℓ).edgeMap_zero, starGraph_src] at hge
      obtain ⟨i_rob, ⟨_, hstay⟩, _⟩ := huniq
      have hpos_rob := hstay (t₀ + d) ⟨by linarith, le_rfl⟩
      rw [hge, starArmCoord_center] at hpos_rob
      exact lt_irrefl 0 hpos_rob
    · linarith [h0_imp (hcoord_eq ▸ hr_pos), hr.2.trans (min_le_left _ _)]
  · have := hj_imp j hj2 hj_lt
    rwa [zero_add, starActiveArm_of_lt hk hj_lt] at this

end CyclicStepAndExpansion

/-! ### 2. Bi-Infinite Geometric Schedule and Critical Speed Bound on Stars -/

section GeometricScheduleAndMainTheorem

/-- Geometric partition timestamp $a_n = q^n / (q - 1)$ for $n \in \mathbb{Z}$. -/
noncomputable def starScheduleTime (q : ℝ) (n : ℤ) : ℝ := q ^ n / (q - 1)
lemma starScheduleTime_def (q : ℝ) (n : ℤ) : starScheduleTime q n = q ^ n / (q - 1) := rfl
lemma starScheduleTime_pos {q : ℝ} (hq : 1 < q) (n : ℤ) : 0 < starScheduleTime q n :=
  div_pos (zpow_pos (by linarith) n) (by linarith)
lemma starScheduleTime_add_one {q : ℝ} (hq : 1 < q) (n : ℤ) :
    starScheduleTime q (n + 1) = starScheduleTime q n + q ^ n := by
  have hpos : 0 < q := by linarith
  have hne : q - 1 ≠ 0 := by linarith
  calc q ^ (n + 1) / (q - 1)
      = (q ^ n + q ^ n * (q - 1)) / (q - 1) := by rw [zpow_add_one₀ hpos.ne']; congr 1; ring
    _ = q ^ n / (q - 1) + q ^ n := by rw [add_div, mul_div_cancel_right₀ _ hne]
lemma strictMono_starScheduleTime {q : ℝ} (hq : 1 < q) : StrictMono (starScheduleTime q) :=
  strictMono_int_of_lt_succ fun n ↦ by
    rw [starScheduleTime_add_one hq n]; linarith [zpow_pos (by linarith : 0 < q) n]

private lemma exists_nat_pow_gt {q : ℝ} (hq : 1 < q) (x : ℝ) : ∃ n : ℕ, x < q ^ n := by
  have hbern : ∀ n : ℕ, 1 + (n : ℝ) * (q - 1) ≤ q ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih =>
      have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ q)
      have hsq : 0 ≤ (m : ℝ) * (q - 1) * (q - 1) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (by linarith)) (by linarith)
      rw [pow_succ, Nat.cast_add, Nat.cast_one]; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (x / (q - 1))
  have hlt : x < (n : ℝ) * (q - 1) := (div_lt_iff₀ (by linarith : 0 < q - 1)).mp hn
  exact ⟨n, by linarith [hbern n]⟩

lemma existsUnique_mem_Ioc_starScheduleTime {q u : ℝ} (hq : 1 < q) (hu : 0 < u) :
    ∃! n : ℤ, u ∈ Set.Ioc (starScheduleTime q n) (starScheduleTime q (n + 1)) := by
  have hq_pos : 0 < q := by linarith
  have hsub_pos : 0 < q - 1 := by linarith
  obtain ⟨M, hM⟩ := exists_nat_pow_gt hq (u * (q - 1))
  have hu_lt_M : u < starScheduleTime q (M : ℤ) := by
    rw [starScheduleTime_def, zpow_natCast, lt_div_iff₀ hsub_pos]; exact hM
  obtain ⟨K, hK⟩ := exists_nat_pow_gt hq ((u * (q - 1))⁻¹)
  have hK_lt_u : starScheduleTime q (-(K : ℤ)) < u := by
    rw [starScheduleTime_def, zpow_neg, zpow_natCast, div_lt_iff₀ hsub_pos,
      inv_lt_comm₀ (pow_pos hq_pos K) (mul_pos hu hsub_pos)]; exact hK
  have hstep : ∀ m : ℕ, starScheduleTime q (-(K : ℤ)) < u →
      u ≤ starScheduleTime q (-(K : ℤ) + (m : ℤ)) →
      ∃ n : ℤ, starScheduleTime q n < u ∧ u ≤ starScheduleTime q (n + 1) := by
    intro m hlow; induction m with
    | zero => intro hle; rw [Nat.cast_zero, add_zero] at hle; linarith
    | succ j ih =>
      intro hle; by_cases hj : u ≤ starScheduleTime q (-(K : ℤ) + (j : ℤ))
      · exact ih hj
      · exact ⟨-(K : ℤ) + (j : ℤ), not_le.mp hj,
          by simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hle⟩
  obtain ⟨n, hn⟩ := hstep (M + K) hK_lt_u
    (by rw [show -(K : ℤ) + ((M + K : ℕ) : ℤ) = (M : ℤ) by omega]; exact hu_lt_M.le)
  refine ⟨n, hn, fun m hm ↦ ?_⟩
  have hmono := (strictMono_starScheduleTime hq).monotone
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · linarith [hmono (show m + 1 ≤ n by omega), hm.2, hn.1]
  · rfl
  · linarith [hmono (show n + 1 ≤ m by omega), hn.2, hm.1]

/-- Bi-infinite periodic geometric excursion schedule on `starGraph k ℓ hℓ` ($k \ge 3$,
$s > 2k - 3$): equal to `.vertex none` for `u ≤ 0`, and performing `starExcursion` along
`starActiveArm k hk n` on `[a_n, a_{n+1}]` of duration `λ^n` for every `n : ℤ`. -/
noncomputable def starGeometricSchedule {k : ℕ} (hk : 3 ≤ k) (ℓ : Fin k → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    {s : ℝ} (hs : 2 * (k : ℝ) - 3 < s) (u : ℝ) : (starGraph k ℓ hℓ).Point := by
  classical
  exact if hu : 0 < u then
    let q := starGrowthRoot k s
    let n := (existsUnique_mem_Ioc_starScheduleTime (one_lt_starGrowthRoot hk hs) hu).choose
    starExcursion ℓ hℓ (starActiveArm k hk n) s (starScheduleTime q n) (q ^ n) u
  else .vertex none
lemma starGeometricSchedule_def {k : ℕ} (hk : 3 ≤ k) (ℓ : Fin k → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    {s u : ℝ} (hs : 2 * (k : ℝ) - 3 < s) [Decidable (0 < u)] :
    starGeometricSchedule hk ℓ hℓ hs u = if hu : 0 < u then
      let q := starGrowthRoot k s
      let n := (existsUnique_mem_Ioc_starScheduleTime (one_lt_starGrowthRoot hk hs) hu).choose
      starExcursion ℓ hℓ (starActiveArm k hk n) s (starScheduleTime q n) (q ^ n) u
    else .vertex none := by dsimp only [starGeometricSchedule]; split_ifs <;> rfl
lemma starGeometricSchedule_of_nonpos {k : ℕ} (hk : 3 ≤ k) (ℓ : Fin k → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    {s u : ℝ} (hs : 2 * (k : ℝ) - 3 < s) (hu : u ≤ 0) :
    starGeometricSchedule hk ℓ hℓ hs u = .vertex none := by
  dsimp only [starGeometricSchedule]; split_ifs with h
  · exact absurd h (not_lt.mpr hu)
  · rfl
lemma starGeometricSchedule_of_pos {k : ℕ} (hk : 3 ≤ k) (ℓ : Fin k → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    {s u : ℝ} (hs : 2 * (k : ℝ) - 3 < s) (hu : 0 < u) :
    starGeometricSchedule hk ℓ hℓ hs u =
      starExcursion ℓ hℓ
        (starActiveArm k hk
          (existsUnique_mem_Ioc_starScheduleTime (one_lt_starGrowthRoot hk hs) hu).choose) s
        (starScheduleTime (starGrowthRoot k s)
          (existsUnique_mem_Ioc_starScheduleTime (one_lt_starGrowthRoot hk hs) hu).choose)
        ((starGrowthRoot k s) ^
          (existsUnique_mem_Ioc_starScheduleTime (one_lt_starGrowthRoot hk hs) hu).choose) u := by
  dsimp only [starGeometricSchedule]; split_ifs; rfl

/-- At every geometric partition timestamp `a_n`, `starGeometricSchedule` visits `.vertex none`. -/
@[simp] theorem starGeometricSchedule_scheduleTime {k : ℕ} (hk : 3 ≤ k)
    (ℓ : Fin k → ℝ) (hℓ : ∀ i, 0 < ℓ i) {s : ℝ} (hs : 2 * (k : ℝ) - 3 < s) (n : ℤ) :
    starGeometricSchedule hk ℓ hℓ hs (starScheduleTime (starGrowthRoot k s) n) = .vertex none := by
  have hq : 1 < starGrowthRoot k s := one_lt_starGrowthRoot hk hs
  have hu : 0 < starScheduleTime (starGrowthRoot k s) n := starScheduleTime_pos hq n
  have hmem : starScheduleTime (starGrowthRoot k s) n ∈
      Set.Ioc (starScheduleTime (starGrowthRoot k s) (n - 1))
        (starScheduleTime (starGrowthRoot k s) (n - 1 + 1)) := by
    rw [sub_add_cancel]; exact ⟨strictMono_starScheduleTime hq (by omega), le_rfl⟩
  have hchoose : (existsUnique_mem_Ioc_starScheduleTime hq hu).choose = n - 1 :=
    ((existsUnique_mem_Ioc_starScheduleTime hq hu).choose_spec.2 (n - 1) hmem).symm
  rw [starGeometricSchedule_of_pos hk ℓ hℓ hs hu, hchoose,
    show starScheduleTime (starGrowthRoot k s) n =
      starScheduleTime (starGrowthRoot k s) (n - 1) + (starGrowthRoot k s) ^ (n - 1) by
      simpa [sub_add_cancel] using starScheduleTime_add_one hq (n - 1)]
  exact starExcursion_right_of_nonneg ℓ hℓ _ (zpow_pos (by linarith) (n - 1)).le

/-- On every closed interval `[a_n, a_{n+1}]`, `starGeometricSchedule` agrees with `starExcursion`
along `starActiveArm k hk n` of duration `λ^n`. -/
theorem starGeometricSchedule_eq_starExcursion {k : ℕ} (hk : 3 ≤ k)
    (ℓ : Fin k → ℝ) (hℓ : ∀ i, 0 < ℓ i) {s : ℝ} (hs : 2 * (k : ℝ) - 3 < s) (n : ℤ)
    {u : ℝ} (hu : u ∈ Set.Icc (starScheduleTime (starGrowthRoot k s) n)
      (starScheduleTime (starGrowthRoot k s) (n + 1))) :
    starGeometricSchedule hk ℓ hℓ hs u =
      starExcursion ℓ hℓ (starActiveArm k hk n) s
        (starScheduleTime (starGrowthRoot k s) n) ((starGrowthRoot k s) ^ n) u := by
  have hq : 1 < starGrowthRoot k s := one_lt_starGrowthRoot hk hs
  rcases eq_or_lt_of_le hu.1 with rfl | hgt
  · rw [starGeometricSchedule_scheduleTime,
      starExcursion_left_of_nonneg ℓ hℓ _ (zpow_pos (by linarith) n).le]
  · have hu_pos : 0 < u := (starScheduleTime_pos hq n).trans hgt
    have hchoose : (existsUnique_mem_Ioc_starScheduleTime hq hu_pos).choose = n :=
      ((existsUnique_mem_Ioc_starScheduleTime hq hu_pos).choose_spec.2 n ⟨hgt, hu.2⟩).symm
    rw [starGeometricSchedule_of_pos hk ℓ hℓ hs hu_pos, hchoose]

/-- `starGeometricSchedule` is globally `s.toNNReal`-Lipschitz on all of `ℝ`. -/
theorem lipschitzWith_starGeometricSchedule {k : ℕ} (hk : 3 ≤ k)
    (ℓ : Fin k → ℝ) (hℓ : ∀ i, 0 < ℓ i) {s : ℝ} (hs : 2 * (k : ℝ) - 3 < s) :
    LipschitzWith s.toNNReal (starGeometricSchedule hk ℓ hℓ hs) := by
  let q := starGrowthRoot k s
  have hq : 1 < q := one_lt_starGrowthRoot hk hs
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hs_nn : 0 ≤ s := by linarith
  have hdist_ord : ∀ {u₁ u₂ : ℝ}, u₁ ≤ u₂ →
      dist (starGeometricSchedule hk ℓ hℓ hs u₁) (starGeometricSchedule hk ℓ hℓ hs u₂) ≤
        s * (u₂ - u₁) := by
    intro u₁ u₂ hle
    by_cases hu₂ : u₂ ≤ 0
    · rw [starGeometricSchedule_of_nonpos hk ℓ hℓ hs (hle.trans hu₂),
        starGeometricSchedule_of_nonpos hk ℓ hℓ hs hu₂, dist_self]
      exact mul_nonneg hs_nn (sub_nonneg.mpr hle)
    have hu₂_pos : 0 < u₂ := not_le.mp hu₂
    let n₂ := (existsUnique_mem_Ioc_starScheduleTime hq hu₂_pos).choose
    have hn₂ : u₂ ∈ Set.Ioc (starScheduleTime q n₂) (starScheduleTime q (n₂ + 1)) :=
      (existsUnique_mem_Ioc_starScheduleTime hq hu₂_pos).choose_spec.1
    have hn₂_Icc : u₂ ∈ Set.Icc (starScheduleTime q n₂) (starScheduleTime q (n₂ + 1)) :=
      ⟨hn₂.1.le, hn₂.2⟩
    have hn₂_end : starScheduleTime q n₂ + q ^ n₂ = starScheduleTime q (n₂ + 1) :=
      (starScheduleTime_add_one hq n₂).symm
    have hn₂_Icc' : u₂ ∈ Set.Icc (starScheduleTime q n₂) (starScheduleTime q n₂ + q ^ n₂) := by
      rwa [hn₂_end]
    by_cases hu₁ : u₁ ≤ 0
    · rw [starGeometricSchedule_of_nonpos hk ℓ hℓ hs hu₁,
        starGeometricSchedule_eq_starExcursion hk ℓ hℓ hs n₂ hn₂_Icc]
      exact (dist_center_starExcursion_le ℓ hℓ (starActiveArm k hk n₂) hs_nn hn₂_Icc').trans
        (mul_le_mul_of_nonneg_left
          ((min_le_left _ _).trans (by linarith [starScheduleTime_pos hq n₂])) hs_nn)
    · have hu₁_pos : 0 < u₁ := not_le.mp hu₁
      let n₁ := (existsUnique_mem_Ioc_starScheduleTime hq hu₁_pos).choose
      have hn₁ : u₁ ∈ Set.Ioc (starScheduleTime q n₁) (starScheduleTime q (n₁ + 1)) :=
        (existsUnique_mem_Ioc_starScheduleTime hq hu₁_pos).choose_spec.1
      have hn₁_Icc : u₁ ∈ Set.Icc (starScheduleTime q n₁) (starScheduleTime q (n₁ + 1)) :=
        ⟨hn₁.1.le, hn₁.2⟩
      have hn₁_end : starScheduleTime q n₁ + q ^ n₁ = starScheduleTime q (n₁ + 1) :=
        (starScheduleTime_add_one hq n₁).symm
      have hn₁_Icc' : u₁ ∈ Set.Icc (starScheduleTime q n₁) (starScheduleTime q n₁ + q ^ n₁) := by
        rwa [hn₁_end]
      have hn_le : n₁ ≤ n₂ := by
        by_contra! hgt
        linarith [(strictMono_starScheduleTime hq).monotone (show n₂ + 1 ≤ n₁ by omega),
          hn₂.2, hn₁.1]
      rcases eq_or_lt_of_le hn_le with heq | hlt
      · rw [← heq] at hn₂_Icc
        rw [starGeometricSchedule_eq_starExcursion hk ℓ hℓ hs n₁ hn₁_Icc,
          starGeometricSchedule_eq_starExcursion hk ℓ hℓ hs n₁ hn₂_Icc]
        simpa [abs_sub_comm u₁ u₂, abs_of_nonneg (sub_nonneg.mpr hle)] using
          dist_starExcursion_le ℓ hℓ (starActiveArm k hk n₁) hs_nn
            (starScheduleTime q n₁) (q ^ n₁) u₁ u₂
      · have han_le : starScheduleTime q (n₁ + 1) ≤ starScheduleTime q n₂ :=
          (strictMono_starScheduleTime hq).monotone (by omega)
        rw [starGeometricSchedule_eq_starExcursion hk ℓ hℓ hs n₁ hn₁_Icc,
          starGeometricSchedule_eq_starExcursion hk ℓ hℓ hs n₂ hn₂_Icc]
        have hd₁ := dist_center_starExcursion_le ℓ hℓ (starActiveArm k hk n₁) hs_nn hn₁_Icc'
        rw [dist_comm] at hd₁
        have hd₂ := dist_center_starExcursion_le ℓ hℓ (starActiveArm k hk n₂) hs_nn hn₂_Icc'
        calc dist (starExcursion ℓ hℓ (starActiveArm k hk n₁) s (starScheduleTime q n₁) (q ^ n₁) u₁)
                  (starExcursion ℓ hℓ (starActiveArm k hk n₂) s (starScheduleTime q n₂) (q ^ n₂) u₂)
            ≤ dist _ (Point.vertex none : (starGraph k ℓ hℓ).Point) +
                dist (Point.vertex none : (starGraph k ℓ hℓ).Point) _ := dist_triangle _ _ _
          _ ≤ s * min (u₁ - starScheduleTime q n₁) (starScheduleTime q n₁ + q ^ n₁ - u₁) +
              s * min (u₂ - starScheduleTime q n₂) (starScheduleTime q n₂ + q ^ n₂ - u₂) :=
                add_le_add hd₁ hd₂
          _ ≤ s * (starScheduleTime q (n₁ + 1) - u₁) + s * (u₂ - starScheduleTime q n₂) := by
              rw [hn₁_end]
              exact add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) hs_nn)
                (mul_le_mul_of_nonneg_left (min_le_left _ _) hs_nn)
          _ = s * ((u₂ - u₁) - (starScheduleTime q n₂ - starScheduleTime q (n₁ + 1))) := by ring
          _ ≤ s * (u₂ - u₁) := mul_le_mul_of_nonneg_left (by linarith) hs_nn
  refine LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_
  rw [Real.coe_toNNReal s hs_nn, Real.dist_eq]
  rcases le_total u₁ u₂ with hle | hle
  · simpa [abs_sub_comm u₁ u₂, abs_of_nonneg (sub_nonneg.mpr hle)] using hdist_ord hle
  · rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr hle)]; exact hdist_ord hle

/-- Cumulative expansion guarantee of `starGeometricSchedule` up to timestamp `a_N` ($N \in
\mathbb{Z}$): against any `1`-Lipschitz trajectory `g` on `[0, a_N]` starting off the center and
with arm `k - 1` cleared at time `0`, either `starGeometricSchedule` intercepts `g` on `[0, a_N]`,
or `g` remains strictly on a single active arm `i_rob` (`i_rob.1 < k - 1`) throughout `[0, a_N]`
and satisfies the $\lambda^N$-scaled cleared-zone lower bounds at time `a_N`. -/
theorem starGeometricSchedule_expansion_or_capture {k : ℕ} (hk : 3 ≤ k)
    (ℓ : Fin k → ℝ) (hℓ : ∀ i, 0 < ℓ i) {s : ℝ} (hs : 2 * (k : ℝ) - 3 < s) (N : ℤ)
    {g : ℝ → (starGraph k ℓ hℓ).Point}
    (hg : LipschitzOnWith 1 g (Set.Icc 0 (starScheduleTime (starGrowthRoot k s) N)))
    (hg_ne : g 0 ≠ .vertex none)
    (hg_last : starArmCoord ℓ hℓ ⟨k - 1, by omega⟩ (g 0) = 0) :
    (∃ u ∈ Set.Icc 0 (starScheduleTime (starGrowthRoot k s) N),
        starGeometricSchedule hk ℓ hℓ hs u = g u) ∨
      (∃! i_rob : Fin k, i_rob.1 < k - 1 ∧
        ∀ u ∈ Set.Icc 0 (starScheduleTime (starGrowthRoot k s) N),
          0 < starArmCoord ℓ hℓ i_rob (g u)) ∧
      (∀ (j : ℕ), 1 ≤ j → j < k - 1 →
        0 < starArmCoord ℓ hℓ (starActiveArm k hk (N + (j : ℤ)))
          (g (starScheduleTime (starGrowthRoot k s) N)) →
        (∑ r ∈ Finset.range j, (starGrowthRoot k s) ^ r) * (starGrowthRoot k s) ^ N <
          starArmCoord ℓ hℓ (starActiveArm k hk (N + (j : ℤ)))
            (g (starScheduleTime (starGrowthRoot k s) N))) := by
  by_cases hcap : ∃ u ∈ Set.Icc 0 (starScheduleTime (starGrowthRoot k s) N),
      starGeometricSchedule hk ℓ hℓ hs u = g u
  · exact Or.inl hcap
  right
  let q := starGrowthRoot k s
  have hq : 1 < q := one_lt_starGrowthRoot hk hs
  have hq_pos : 0 < q := by linarith
  obtain ⟨i_init, hi_pos₀, hi_uniq₀⟩ := existsUnique_starArmCoord_pos_of_ne_center ℓ hℓ hg_ne
  have hi_lt : i_init.1 < k - 1 := by
    have hne : i_init ≠ ⟨k - 1, by omega⟩ := fun heq ↦ by rw [heq] at hi_pos₀; linarith
    have := i_init.2; have hval : i_init.1 ≠ k - 1 := fun hv ↦ hne (Fin.ext hv); omega
  let δ : ℝ := starArmCoord ℓ hℓ i_init (g 0)
  have hδ_pos : 0 < δ := hi_pos₀
  let S_sum : ℝ := ∑ r ∈ Finset.range (k - 1), q ^ r
  obtain ⟨M₁, hM₁⟩ := exists_nat_pow_gt hq ((δ / 2 * (q - 1))⁻¹)
  obtain ⟨M₂, hM₂⟩ := exists_nat_pow_gt hq (S_sum / (δ / 2))
  let m : ℕ := max (max M₁ M₂) N.natAbs
  let n₀ : ℤ := -(m : ℤ)
  have hn₀_le_N : n₀ ≤ N := by
    have : (N.natAbs : ℤ) ≤ (m : ℤ) := by exact_mod_cast le_max_right (max M₁ M₂) N.natAbs
    omega
  have ha_n₀_lt : starScheduleTime q n₀ < δ / 2 := by
    have hgt : (δ / 2 * (q - 1))⁻¹ < q ^ m :=
      hM₁.trans_le (pow_le_pow_right₀ hq.le ((le_max_left M₁ M₂).trans (le_max_left _ _)))
    rw [starScheduleTime_def, show n₀ = -(m : ℤ) from rfl, zpow_neg, zpow_natCast,
      div_lt_iff₀ (by linarith : 0 < q - 1),
      inv_lt_comm₀ (pow_pos hq_pos m) (mul_pos (by linarith) (by linarith))]
    exact hgt
  have hS_n₀_lt : S_sum * q ^ n₀ < δ / 2 := by
    have hgt : S_sum / (δ / 2) < q ^ m :=
      hM₂.trans_le (pow_le_pow_right₀ hq.le ((le_max_right M₁ M₂).trans (le_max_left _ _)))
    have hmul : S_sum < q ^ m * (δ / 2) := (div_lt_iff₀ (by linarith : 0 < δ / 2)).mp hgt
    rw [show n₀ = -(m : ℤ) from rfl, zpow_neg, zpow_natCast, ← div_eq_mul_inv,
      div_lt_iff₀ (pow_pos hq_pos m), mul_comm (δ / 2)]
    exact hmul
  have ha_n₀_le_N : starScheduleTime q n₀ ≤ starScheduleTime q N :=
    (strictMono_starScheduleTime hq).monotone hn₀_le_N
  have hstay_prefix : ∀ u ∈ Set.Icc 0 (starScheduleTime q n₀),
      δ / 2 < starArmCoord ℓ hℓ i_init (g u) := fun u hu ↦ by
    have hstep := starArmCoord_sub_le_of_lipschitzOnWith ℓ hℓ hg i_init
      ⟨le_rfl, (starScheduleTime_pos hq N).le⟩ ⟨hu.1, hu.2.trans ha_n₀_le_N⟩ hu.1
    linarith [hu.2]
  have hind : ∀ steps : ℕ, n₀ + (steps : ℤ) ≤ N →
      (∀ u ∈ Set.Icc 0 (starScheduleTime q (n₀ + (steps : ℤ))),
        0 < starArmCoord ℓ hℓ i_init (g u)) ∧
      (∀ (j : ℕ), 1 ≤ j → j < k - 1 →
        0 < starArmCoord ℓ hℓ (starActiveArm k hk (n₀ + (steps : ℤ) + (j : ℤ)))
          (g (starScheduleTime q (n₀ + (steps : ℤ)))) →
        (∑ r ∈ Finset.range j, q ^ r) * q ^ (n₀ + (steps : ℤ)) <
          starArmCoord ℓ hℓ (starActiveArm k hk (n₀ + (steps : ℤ) + (j : ℤ)))
            (g (starScheduleTime q (n₀ + (steps : ℤ))))) := by
    intro steps
    induction steps with
    | zero =>
      intro _; rw [Nat.cast_zero, add_zero]
      refine ⟨fun u hu ↦ by linarith [hstay_prefix u hu], fun j hj1 hj2 hpos_j ↦ ?_⟩
      have hn₀_pos : 0 < starArmCoord ℓ hℓ i_init (g (starScheduleTime q n₀)) := by
        linarith [hstay_prefix (starScheduleTime q n₀) ⟨(starScheduleTime_pos hq n₀).le, le_rfl⟩]
      have heq_arm : starActiveArm k hk (n₀ + (j : ℤ)) = i_init := by
        by_contra hne; exact hpos_j.ne' ((eq_edgeMap_starArmCoord_of_pos ℓ hℓ hn₀_pos).2 _ hne)
      rw [heq_arm]
      have hsum_le : ∑ r ∈ Finset.range j, q ^ r ≤ S_sum :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by omega)) (fun r _ _ ↦ pow_nonneg hq_pos.le r)
      calc (∑ r ∈ Finset.range j, q ^ r) * q ^ n₀
          ≤ S_sum * q ^ n₀ := mul_le_mul_of_nonneg_right hsum_le (zpow_pos hq_pos n₀).le
        _ < δ / 2 := hS_n₀_lt
        _ < starArmCoord ℓ hℓ i_init (g (starScheduleTime q n₀)) :=
            hstay_prefix (starScheduleTime q n₀) ⟨(starScheduleTime_pos hq n₀).le, le_rfl⟩
    | succ st ih =>
      intro hst_le
      let n := n₀ + (st : ℤ)
      obtain ⟨hstay_n, hclear_n⟩ := ih (by omega)
      rw [show n₀ + ((st + 1 : ℕ) : ℤ) = n + 1 by push_cast; ring]
      have ha_end : starScheduleTime q n + q ^ n = starScheduleTime q (n + 1) :=
        (starScheduleTime_add_one hq n).symm
      have hsub_Icc : Set.Icc (starScheduleTime q n) (starScheduleTime q n + q ^ n) ⊆
          Set.Icc 0 (starScheduleTime q N) := by
        rw [ha_end]
        exact fun u hu ↦ ⟨(starScheduleTime_pos hq n).le.trans hu.1,
          hu.2.trans ((strictMono_starScheduleTime hq).monotone (by omega))⟩
      have hf_eq : Set.EqOn (starGeometricSchedule hk ℓ hℓ hs)
          (starExcursion ℓ hℓ (starActiveArm k hk n) s (starScheduleTime q n) (q ^ n))
          (Set.Icc (starScheduleTime q n) (starScheduleTime q n + q ^ n)) := by
        intro u hu; rw [ha_end] at hu
        exact starGeometricSchedule_eq_starExcursion hk ℓ hℓ hs n hu
      have hg_pos_an : 0 < starArmCoord ℓ hℓ i_init (g (starScheduleTime q n)) :=
        hstay_n (starScheduleTime q n) ⟨(starScheduleTime_pos hq n).le, le_rfl⟩
      have hg_ne_an : g (starScheduleTime q n) ≠ .vertex none := fun heq ↦ by
        rw [heq, starArmCoord_center] at hg_pos_an; exact lt_irrefl 0 hg_pos_an
      have hg_last_an : starArmCoord ℓ hℓ ⟨k - 1, by omega⟩ (g (starScheduleTime q n)) = 0 :=
        (eq_edgeMap_starArmCoord_of_pos ℓ hℓ hg_pos_an).2 ⟨k - 1, by omega⟩
          (fun h ↦ by have hv : k - 1 = i_init.1 := congrArg Fin.val h; omega)
      rcases starGraph_cyclic_step_expansion hk ℓ hℓ hs (zpow_pos hq_pos n) n hf_eq
          (hg.mono hsub_Icc) hg_ne_an hg_last_an hclear_n with
        ⟨u, hu, hcap_u⟩ | ⟨⟨i_step, ⟨_, hstay_step⟩, _⟩, _, h0_end, hj_end⟩
      · exact absurd ⟨u, hsub_Icc hu, hcap_u⟩ hcap
      have hi_step_an := hstay_step (starScheduleTime q n) ⟨le_rfl, by linarith [zpow_pos hq_pos n]⟩
      have hi_eq : i_step = i_init := by
        by_contra hne
        exact hi_step_an.ne' ((eq_edgeMap_starArmCoord_of_pos ℓ hℓ hg_pos_an).2 _ hne)
      subst hi_eq
      rw [ha_end] at hstay_step h0_end hj_end
      refine ⟨fun u hu ↦ ?_, fun j hj1 hj2 hpos_j ↦ ?_⟩
      · rcases le_total u (starScheduleTime q n) with hle | hge
        · exact hstay_n u ⟨hu.1, hle⟩
        · exact hstay_step u ⟨hge, hu.2⟩
      · have hzpow : q ^ (n + 1) = q * q ^ n := by rw [zpow_add_one₀ hq_pos.ne', mul_comm]
        by_cases hjk : j = k - 2
        · subst hjk
          have harm_eq : starActiveArm k hk (n + 1 + ((k - 2 : ℕ) : ℤ)) =
              starActiveArm k hk n := by
            rw [show n + 1 + ((k - 2 : ℕ) : ℤ) = n + ((k - 1 : ℕ) : ℤ) by omega]
            exact starActiveArm_add_period hk n
          rw [harm_eq] at hpos_j ⊢
          have hb := h0_end hpos_j; rw [hzpow]; linarith
        · have harm_eq : n + 1 + (j : ℤ) = n + ((j + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [harm_eq] at hpos_j ⊢
          have hb := hj_end (j + 1) (by omega) (by omega) hpos_j
          rw [Nat.add_sub_cancel] at hb; rw [hzpow]; linarith
  have hsteps_eq : n₀ + ((N - n₀).toNat : ℤ) = N := by omega
  obtain ⟨hstay_N, hclear_N⟩ := hind (N - n₀).toNat (by omega)
  rw [hsteps_eq] at hstay_N hclear_N
  exact ⟨⟨i_init, ⟨hi_lt, hstay_N⟩, fun i' ⟨_, hi'⟩ ↦
    hi_uniq₀ i' (hi' 0 ⟨le_rfl, (starScheduleTime_pos hq N).le⟩)⟩, hclear_N⟩

/-- Specialization of `starGeometricSchedule` to $3$-stars (`s > 3`, growth factor
$\lambda = (s - 1) / 2 > 1$), used for degree-$3$ vertex clearing on comb metric graphs. -/
noncomputable def starThreeClearSchedule (ℓ : Fin 3 → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    {s : ℝ} (hs : 3 < s) (u : ℝ) : (starGraph 3 ℓ hℓ).Point :=
  starGeometricSchedule (s := s) le_rfl ℓ hℓ (by norm_num; exact hs) u

lemma starThreeClearSchedule_def (ℓ : Fin 3 → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    {s : ℝ} (hs : 3 < s) (u : ℝ) :
    starThreeClearSchedule ℓ hℓ hs u =
      starGeometricSchedule (s := s) le_rfl ℓ hℓ (by norm_num; exact hs) u := rfl

/-- Clearing guarantee for `starThreeClearSchedule` on `starGraph 3 ℓ hℓ` ($s > 3$): against any
`1`-Lipschitz trajectory `g` on `[0, a_N]` with `g 0 ≠ .vertex none` and arm `2` cleared at `0`,
either `starThreeClearSchedule` intercepts `g`, or `g` stays strictly off the center and off arm
`2` throughout `[0, a_N]` and satisfies `((s - 1) / 2) ^ N < starArmCoord (starActiveArm (N + 1))`
whenever `g (a_N)` lies on `starActiveArm 3 le_rfl (N + 1)`. -/
theorem starThreeClearSchedule_clear_arm (ℓ : Fin 3 → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    {s : ℝ} (hs : 3 < s) (N : ℤ) {g : ℝ → (starGraph 3 ℓ hℓ).Point}
    (hg : LipschitzOnWith 1 g (Set.Icc 0 (starScheduleTime ((s - 1) / 2) N)))
    (hg_ne : g 0 ≠ .vertex none)
    (hg_last : starArmCoord ℓ hℓ 2 (g 0) = 0) :
    (∃ u ∈ Set.Icc 0 (starScheduleTime ((s - 1) / 2) N),
        starThreeClearSchedule ℓ hℓ hs u = g u) ∨
      (∃! i_rob : Fin 3, i_rob.1 < 2 ∧
        ∀ u ∈ Set.Icc 0 (starScheduleTime ((s - 1) / 2) N),
          0 < starArmCoord ℓ hℓ i_rob (g u)) ∧
      (0 < starArmCoord ℓ hℓ (starActiveArm 3 le_rfl (N + 1))
          (g (starScheduleTime ((s - 1) / 2) N)) →
        ((s - 1) / 2) ^ N <
          starArmCoord ℓ hℓ (starActiveArm 3 le_rfl (N + 1))
            (g (starScheduleTime ((s - 1) / 2) N))) := by
  have hs' : 2 * ((3 : ℕ) : ℝ) - 3 < s := by norm_num; exact hs
  have hroot : starGrowthRoot 3 s = (s - 1) / 2 := starGrowthRoot_three hs
  have hg' : LipschitzOnWith 1 g (Set.Icc 0 (starScheduleTime (starGrowthRoot 3 s) N)) := by
    rwa [hroot]
  rcases starGeometricSchedule_expansion_or_capture le_rfl ℓ hℓ hs' N hg' hg_ne hg_last with
    hcap | ⟨huniq, hclear⟩
  · rw [hroot] at hcap; exact Or.inl hcap
  · rw [hroot] at huniq hclear
    refine Or.inr ⟨huniq, fun hpos ↦ ?_⟩
    simpa using hclear 1 le_rfl (by omega) (by simpa using hpos)

private lemma isCopStrategy_phase1_phase2 {k : ℕ} (hk : 3 ≤ k)
    (ℓ : Fin k → ℝ) (hℓ : ∀ i, 0 < ℓ i) {s T₂ : ℝ}
    (hs : 2 * (k : ℝ) - 3 < s) (hT₂ : 0 ≤ T₂) (i_last : Fin k) :
    let T₁ := 2 * ℓ i_last / s
    IsCopStrategy (starGraph k ℓ hℓ) s (T₁ + T₂)
      (fun t ↦ if t ≤ T₁ then starExcursion ℓ hℓ i_last s 0 T₁ t
        else starGeometricSchedule hk ℓ hℓ hs (t - T₁)) := by
  intro T₁
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hs_pos : 0 < s := by linarith
  have hT₁_pos : 0 < T₁ := div_pos (by linarith [hℓ i_last]) hs_pos
  have hf_T₁_ex : starExcursion ℓ hℓ i_last s 0 T₁ T₁ = .vertex none := by
    have h := starExcursion_right_of_nonneg ℓ hℓ i_last (s := s) (t₀ := 0) hT₁_pos.le
    rwa [zero_add] at h
  let f : ℝ → (starGraph k ℓ hℓ).Point := fun t ↦
    if t ≤ T₁ then starExcursion ℓ hℓ i_last s 0 T₁ t
    else starGeometricSchedule hk ℓ hℓ hs (t - T₁)
  have hdist_ord : ∀ {t₁ t₂ : ℝ}, t₁ ≤ t₂ → dist (f t₁) (f t₂) ≤ s * (t₂ - t₁) := by
    intro t₁ t₂ hle
    by_cases ht₂ : t₂ ≤ T₁
    · simp only [f, hle.trans ht₂, ht₂, ↓reduceIte]
      simpa [abs_sub_comm t₁ t₂, abs_of_nonneg (sub_nonneg.mpr hle)] using
        dist_starExcursion_le ℓ hℓ i_last hs_pos.le 0 T₁ t₁ t₂
    by_cases ht₁ : t₁ ≤ T₁
    · simp only [f, ht₁, ht₂, ↓reduceIte]
      have hd₁ : dist (starExcursion ℓ hℓ i_last s 0 T₁ t₁) (.vertex none) ≤ s * (T₁ - t₁) := by
        rw [← hf_T₁_ex]
        simpa [abs_sub_comm t₁ T₁, abs_of_nonneg (sub_nonneg.mpr ht₁)] using
          dist_starExcursion_le ℓ hℓ i_last hs_pos.le 0 T₁ t₁ T₁
      have hd₂ : dist (Point.vertex none : (starGraph k ℓ hℓ).Point)
          (starGeometricSchedule hk ℓ hℓ hs (t₂ - T₁)) ≤ s * (t₂ - T₁) := by
        rw [← starGeometricSchedule_of_nonpos hk ℓ hℓ hs le_rfl]
        have hlip := (lipschitzWith_starGeometricSchedule hk ℓ hℓ hs).dist_le_mul 0 (t₂ - T₁)
        rwa [Real.coe_toNNReal s hs_pos.le, Real.dist_eq, zero_sub, abs_neg,
          abs_of_pos (sub_pos.mpr (not_le.mp ht₂))] at hlip
      calc dist (starExcursion ℓ hℓ i_last s 0 T₁ t₁)
                (starGeometricSchedule hk ℓ hℓ hs (t₂ - T₁))
          ≤ dist _ (Point.vertex none : (starGraph k ℓ hℓ).Point) +
              dist (Point.vertex none : (starGraph k ℓ hℓ).Point) _ := dist_triangle _ _ _
        _ ≤ s * (T₁ - t₁) + s * (t₂ - T₁) := add_le_add hd₁ hd₂
        _ = s * (t₂ - t₁) := by ring
    · simp only [f, ht₁, ht₂, ↓reduceIte]
      have hlip := (lipschitzWith_starGeometricSchedule hk ℓ hℓ hs).dist_le_mul (t₁ - T₁) (t₂ - T₁)
      rwa [Real.coe_toNNReal s hs_pos.le, Real.dist_eq,
        show (t₁ - T₁) - (t₂ - T₁) = -(t₂ - t₁) by ring, abs_neg,
        abs_of_nonneg (sub_nonneg.mpr hle)] at hlip
  refine isCopStrategy_iff_dist.mpr ⟨hs_pos.le, add_nonneg hT₁_pos.le hT₂, fun t₁ _ t₂ _ ↦ ?_⟩
  rcases le_total t₁ t₂ with hle | hle
  · simpa [abs_sub_comm t₁ t₂, abs_of_nonneg (sub_nonneg.mpr hle)] using hdist_ord hle
  · rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr hle)]; exact hdist_ord hle

/-- Every speed `s > 2k - 3` is a winning cop speed on the $k$-star metric graph `starGraph k ℓ hℓ`
for all `k ≥ 3`. -/
theorem hasWinningSpeed_starGraph_of_gt {k : ℕ} (hk : 3 ≤ k)
    (ℓ : Fin k → ℝ) (hℓ : ∀ i, 0 < ℓ i) {s : ℝ} (hs : 2 * (k : ℝ) - 3 < s) :
    HasWinningSpeed (starGraph k ℓ hℓ) s := by
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hs_pos : 0 < s := by linarith
  let q := starGrowthRoot k s
  have hq : 1 < q := one_lt_starGrowthRoot hk hs
  have hq_pos : 0 < q := by linarith
  let i_last : Fin k := ⟨k - 1, by omega⟩
  let T₁ : ℝ := 2 * ℓ i_last / s
  have hT₁_pos : 0 < T₁ := div_pos (by linarith [hℓ i_last]) hs_pos
  let L_sum : ℝ := ∑ i : Fin k, ℓ i
  obtain ⟨N_nat, hN_nat⟩ := exists_nat_pow_gt hq L_sum
  let N : ℤ := (N_nat : ℤ)
  have hL_lt_N : L_sum < q ^ N := by rw [zpow_natCast]; exact hN_nat
  let T₂ : ℝ := starScheduleTime q (N + 1)
  have hT₂_pos : 0 < T₂ := starScheduleTime_pos hq (N + 1)
  let T : ℝ := T₁ + T₂
  let f : ℝ → (starGraph k ℓ hℓ).Point := fun t ↦
    if t ≤ T₁ then starExcursion ℓ hℓ i_last s 0 T₁ t
    else starGeometricSchedule hk ℓ hℓ hs (t - T₁)
  have hf_T₁_ex : starExcursion ℓ hℓ i_last s 0 T₁ T₁ = .vertex none := by
    have h := starExcursion_right_of_nonneg ℓ hℓ i_last (s := s) (t₀ := 0) hT₁_pos.le
    rwa [zero_add] at h
  refine hasWinningSpeed_iff.mpr ⟨T, isWinningTime_iff.mpr ⟨f, isWinningStrategy_iff.mpr
    ⟨isCopStrategy_phase1_phase2 hk ℓ hℓ hs hT₂_pos.le i_last, fun g hg ↦ ?_⟩⟩⟩
  by_contra hno_cap
  rw [captures_iff] at hno_cap
  have hsub₁ : Set.Icc 0 T₁ ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right (by linarith)
  have hf_eq₁ : Set.EqOn f (starExcursion ℓ hℓ i_last s 0 T₁) (Set.Icc 0 T₁) := fun t ht ↦ by
    simp only [f, ht.2, ↓reduceIte]
  obtain ⟨hgT₁_ne, hgT₁_last⟩ :=
    excursion_full_arm_clear_or_capture ℓ hℓ i_last hs_pos hf_eq₁ (hg.continuousOn.mono hsub₁)
      (fun ⟨t, ht, heq⟩ ↦ hno_cap ⟨t, hsub₁ ht, heq⟩)
  let g' : ℝ → (starGraph k ℓ hℓ).Point := fun u ↦ g (T₁ + u)
  have hg'_lip : LipschitzOnWith 1 g' (Set.Icc 0 T₂) :=
    LipschitzOnWith.mk_one fun u₁ hu₁ u₂ hu₂ ↦ by
      have hd := hg.dist_le (t₁ := T₁ + u₁) (t₂ := T₁ + u₂)
        ⟨by linarith [hu₁.1], by linarith [hu₁.2]⟩ ⟨by linarith [hu₂.1], by linarith [hu₂.2]⟩
      rw [Real.dist_eq]
      exact hd.trans_eq (congrArg abs (add_sub_add_left_eq_sub u₁ u₂ T₁))
  have hf_shift : ∀ u ≥ 0, f (T₁ + u) = starGeometricSchedule hk ℓ hℓ hs u := by
    intro u hu
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · rw [add_zero, starGeometricSchedule_of_nonpos hk ℓ hℓ hs le_rfl]
      simp only [f, le_rfl, ↓reduceIte, hf_T₁_ex]
    · have hnot : ¬ (T₁ + u ≤ T₁) := by linarith
      simp only [f, hnot, ↓reduceIte, add_sub_cancel_left]
  have hmiss₂ : ∀ {M : ℤ}, M ≤ N + 1 →
      ¬ ∃ u ∈ Set.Icc 0 (starScheduleTime q M), starGeometricSchedule hk ℓ hℓ hs u = g' u :=
    fun hM ⟨u, hu, heq⟩ ↦ hno_cap ⟨T₁ + u,
      ⟨by linarith [hu.1], by
        have := hu.2.trans ((strictMono_starScheduleTime hq).monotone hM); linarith⟩,
      (hf_shift u hu.1).trans heq⟩
  have hg'0_ne : g' 0 ≠ .vertex none := by simpa [g'] using hgT₁_ne
  have hg'0_last : starArmCoord ℓ hℓ ⟨k - 1, by omega⟩ (g' 0) = 0 := by
    simpa [g', i_last] using hgT₁_last
  have hsub_N : Set.Icc 0 (starScheduleTime q N) ⊆ Set.Icc 0 T₂ :=
    Set.Icc_subset_Icc_right ((strictMono_starScheduleTime hq).monotone (by omega))
  rcases starGeometricSchedule_expansion_or_capture hk ℓ hℓ hs N (hg'_lip.mono hsub_N)
      hg'0_ne hg'0_last with hcapN | ⟨⟨i_N, ⟨hi_N_lt, hstay_N⟩, _⟩, hclear_N⟩
  · exact hmiss₂ (by omega) hcapN
  rcases starGeometricSchedule_expansion_or_capture hk ℓ hℓ hs (N + 1) hg'_lip
      hg'0_ne hg'0_last with hcapN1 | ⟨⟨i_N1, ⟨_, hstay_N1⟩, _⟩, hclear_N1⟩
  · exact hmiss₂ le_rfl hcapN1
  have hi_eq : i_N1 = i_N := by
    have hp1 := hstay_N 0 ⟨le_rfl, (starScheduleTime_pos hq N).le⟩
    have hp2 := hstay_N1 0 ⟨le_rfl, hT₂_pos.le⟩
    by_contra hne; exact hp2.ne' ((eq_edgeMap_starArmCoord_of_pos ℓ hℓ hp1).2 _ hne)
  rw [hi_eq] at hstay_N1
  have hlen_le_sum : ∀ i : Fin k, ℓ i ≤ L_sum := fun i ↦
    Finset.single_le_sum (fun j _ ↦ (hℓ j).le) (Finset.mem_univ i)
  have h1_le : ∀ {r_ub : ℕ}, 0 < r_ub → 1 ≤ ∑ r ∈ Finset.range r_ub, q ^ r := fun hm ↦ by
    simpa using Finset.single_le_sum (f := fun r ↦ q ^ r)
      (fun r _ ↦ pow_nonneg hq_pos.le r) (Finset.mem_range.mpr hm)
  obtain ⟨j_N, hj_N_lt, hj_N_eq⟩ := exists_offset_starActiveArm hk N hi_N_lt
  have hj_N_zero : j_N = 0 := by
    rcases Nat.eq_zero_or_pos j_N with h0 | hpos
    · exact h0
    · exfalso
      have hpos_aN := hstay_N (starScheduleTime q N) ⟨(starScheduleTime_pos hq N).le, le_rfl⟩
      have hb := hclear_N j_N hpos hj_N_lt (hj_N_eq.symm ▸ hpos_aN)
      rw [hj_N_eq] at hb
      have hgt_L : L_sum < (∑ r ∈ Finset.range j_N, q ^ r) * q ^ N :=
        hL_lt_N.trans_le
          (by simpa using mul_le_mul_of_nonneg_right (h1_le hpos) (zpow_pos hq_pos N).le)
      linarith [hlen_le_sum i_N, starArmCoord_le_edgeLen ℓ hℓ i_N (g' (starScheduleTime q N))]
  subst hj_N_zero
  simp only [Nat.cast_zero, add_zero] at hj_N_eq
  have harm_N1 : starActiveArm k hk (N + 1 + ((k - 2 : ℕ) : ℤ)) = i_N := by
    rw [show N + 1 + ((k - 2 : ℕ) : ℤ) = N + ((k - 1 : ℕ) : ℤ) by omega,
      starActiveArm_add_period hk N, hj_N_eq]
  have hb_final := hclear_N1 (k - 2) (by omega) (by omega)
    (harm_N1.symm ▸ hstay_N1 T₂ ⟨hT₂_pos.le, le_rfl⟩)
  rw [harm_N1] at hb_final
  have hN_lt_N1 : q ^ N < q ^ (N + 1) := by
    rw [zpow_add_one₀ hq_pos.ne']; nlinarith [zpow_pos hq_pos N]
  have hgt_L : L_sum < (∑ r ∈ Finset.range (k - 2), q ^ r) * q ^ (N + 1) :=
    (hL_lt_N.trans hN_lt_N1).trans_le (by
      simpa using mul_le_mul_of_nonneg_right (h1_le (by omega)) (zpow_pos hq_pos (N + 1)).le)
  linarith [hlen_le_sum i_N, starArmCoord_le_edgeLen ℓ hℓ i_N (g' T₂)]

/-- Upper bound on the critical cop speed of a $k$-star metric graph ($k \ge 3$): for all positive
arm lengths $\ell$, $s^*(S_k(\ell)) \le (2k - 3)^+$. -/
theorem criticalSpeed_starGraph_le {k : ℕ} (hk : 3 ≤ k) (ℓ : Fin k → ℝ) (hℓ : ∀ i, 0 < ℓ i) :
    criticalSpeed (starGraph k ℓ hℓ) ≤ ↑(CriticalSpeed.plus (2 * (k : ℝ) - 3)) :=
  criticalSpeed_le_plus_iff.mpr fun _ hs ↦ hasWinningSpeed_starGraph_of_gt hk ℓ hℓ hs

end GeometricScheduleAndMainTheorem
end Papers.arxiv_2512_18468
