module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Bardina, Salim Boukfal, "Weak
   convergence of stochastic integrals", arXiv:2504.00733, https://arxiv.org/abs/2504.00733v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00733.Defs

/-!
# Bickel–Wichura Discrete Maximal Inequalities

Formalization of the one-dimensional normed-space and $d$-dimensional grid Bickel–Wichura
maximal tail inequalities supporting Theorem 2.1 from
Section 2 of `arXiv:2504.00733`, proved under standard Lean axioms:

1. **Explicit Bickel–Wichura constants**: $C_1(\beta, \gamma) \ge 1$ (`bickelWichuraConst1D`)
   and $K(d, \beta, \gamma) = C_1(\beta, \gamma)^d$ (`bickelWichuraConst`).
2. **1D Bickel–Wichura maximal inequality in a seminormed space**:
   `bickelWichura_max_ineq_1d`.
3. **Multidimensional Bickel–Wichura discrete maximal inequality**:
   `bickelWichura_max_ineq`.

## Main declarations

* `Papers.arxiv_2504_00733.bickelWichuraConst1D`,
  `Papers.arxiv_2504_00733.bickelWichuraConst`,
  `Papers.arxiv_2504_00733.bickelWichura_max_ineq_1d`,
  `Papers.arxiv_2504_00733.bickelWichura_max_ineq`.

## Source correspondence

* `weak_convergence_integrals.tex` (`arXiv:2504.00733`):
  * Section 2, Theorem 2.1 (, lines 177–183):
    `bickelWichuraConst1D`, `bickelWichuraConst`, `bickelWichura_max_ineq_1d`,
    `bickelWichura_max_ineq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_00733

/-! ### 2. Bickel–Wichura Discrete Maximal Inequalities -/

section BickelWichuraMaximal

/-- Explicit 1D Bickel–Wichura constant $C_1(\beta, \gamma) \ge 1$ for $\beta > 1$ and
$\gamma > 0$, defined with splitting parameter $\theta = (2^{\beta - 1})^{-1/\gamma}$. -/
def bickelWichuraConst1D (β γ : ℝ) : ℝ :=
  max 1 ((1 - ((2 : ℝ) ^ (β - 1)) ^ (-1 / γ)) ^ (-γ) / (1 / 2 - (2 : ℝ) ^ (-β)))

/-- Explicit $d$-dimensional Bickel–Wichura constant
$K(d, \beta, \gamma) = C_1(\beta, \gamma)^d$. -/
def bickelWichuraConst (d : ℕ) (β γ : ℝ) : ℝ :=
  (bickelWichuraConst1D β γ) ^ d

/-- Definitional expansion of `bickelWichuraConst`. -/
theorem bickelWichuraConst_def (d : ℕ) (β γ : ℝ) :
    bickelWichuraConst d β γ = (bickelWichuraConst1D β γ) ^ d := rfl

/-- `1 ≤ bickelWichuraConst1D β γ`. -/
theorem one_le_bickelWichuraConst1D (β γ : ℝ) : 1 ≤ bickelWichuraConst1D β γ :=
  le_max_left 1 _

/-- `1 ≤ bickelWichuraConst d β γ`. -/
theorem one_le_bickelWichuraConst (d : ℕ) (β γ : ℝ) : 1 ≤ bickelWichuraConst d β γ :=
  one_le_pow₀ (one_le_bickelWichuraConst1D β γ)

private lemma bickelWichuraConst1D_rec {β γ : ℝ} (hβ : 1 < β) (hγ : 0 < γ) :
    let θ := ((2 : ℝ) ^ (β - 1)) ^ (-1 / γ)
    bickelWichuraConst1D β γ * (2 : ℝ) ^ (-β) * (1 + θ ^ (-γ)) + (1 - θ) ^ (-γ) ≤
      bickelWichuraConst1D β γ := by
  intro θ
  set C₁ := bickelWichuraConst1D β γ
  have hθ_pow : θ ^ (-γ) = (2 : ℝ) ^ (β - 1) := by
    dsimp only [θ]; rw [← Real.rpow_mul (Real.rpow_nonneg zero_le_two _)]
    have hexp : (-1 / γ) * -γ = 1 := by field_simp
    rw [hexp, Real.rpow_one]
  have hhalf_lt : (2 : ℝ) ^ (-β) < 1 / 2 := by
    have h1 : (2 : ℝ) ^ (-β) < (2 : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_neg hβ)
    rwa [Real.rpow_neg_one, ← one_div] at h1
  have hhalf_pos : 0 < 1 / 2 - (2 : ℝ) ^ (-β) := sub_pos.mpr hhalf_lt
  have h_term1 : (2 : ℝ) ^ (-β) * (1 + θ ^ (-γ)) = (2 : ℝ) ^ (-β) + 1 / 2 := by
    rw [hθ_pow, mul_add, mul_one, ← Real.rpow_add zero_lt_two]
    have hexp : -β + (β - 1) = (-1 : ℝ) := by ring
    rw [hexp, Real.rpow_neg_one, one_div, add_comm]
  have h_term2 : (1 - θ) ^ (-γ) ≤ C₁ * (1 / 2 - (2 : ℝ) ^ (-β)) :=
    (div_le_iff₀ hhalf_pos).mp (le_max_right 1 _)
  calc C₁ * (2 : ℝ) ^ (-β) * (1 + θ ^ (-γ)) + (1 - θ) ^ (-γ)
      = C₁ * ((2 : ℝ) ^ (-β) + 1 / 2) + (1 - θ) ^ (-γ) := by
        rw [mul_assoc, h_term1]
    _ ≤ C₁ := by linarith [h_term2]

/-- **1D Bickel–Wichura maximal inequality in a seminormed space**: if $S_0 = 0, S_1, \dots, S_m$
take values in a seminormed space $E$ and satisfy the increment tail bound
$P(\|S_j - S_i\| \ge \lambda) \le (\sum_{i \le k < j} w_k)^\beta \lambda^{-\gamma}$ for
$0 \le i \le j \le m$, then
$P(\max_{0 \le k \le m} \|S_k\| \ge \lambda) \le C_1(\beta, \gamma) \lambda^{-\gamma}
(\sum_{k=0}^{m-1} w_k)^\beta$. -/
theorem bickelWichura_max_ineq_1d
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    [SeminormedAddCommGroup E] {β γ : ℝ} (hβ : 1 < β) (hγ : 0 < γ)
    (m : ℕ) (S : Fin (m + 1) → Ω → E) (w : Fin m → ℝ)
    (hS0 : ∀ ω, S 0 ω = 0) (hw : ∀ k, 0 ≤ w k)
    (htail : ∀ (i j : Fin (m + 1)), i ≤ j → ∀ lam : ℝ, 0 < lam →
      (P {ω | lam ≤ ‖S j ω - S i ω‖}).toReal ≤
        (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ i.1 ≤ k.1 ∧ k.1 < j.1), w k) ^ β *
          lam ^ (-γ))
    (lam : ℝ) (hlam : 0 < lam) :
    (P {ω | lam ≤ Finset.univ.sup' Finset.univ_nonempty fun k : Fin (m + 1) ↦ ‖S k ω‖}).toReal ≤
      bickelWichuraConst1D β γ * lam ^ (-γ) * (∑ k : Fin m, w k) ^ β := by
  revert lam
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro lam hlam
    set C₁ := bickelWichuraConst1D β γ
    set W : ℝ := ∑ k : Fin m, w k
    have hW_nonneg : 0 ≤ W := Finset.sum_nonneg fun k _ ↦ hw k
    have hC₁_ge_one : 1 ≤ C₁ := one_le_bickelWichuraConst1D β γ
    have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one hC₁_ge_one
    have hβ_pos : 0 < β := zero_lt_one.trans hβ
    cases m with
    | zero =>
      have hemp : {ω | lam ≤ Finset.univ.sup' Finset.univ_nonempty
          fun k : Fin 1 ↦ ‖S k ω‖} = ∅ := by
        ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        have hsup : (Finset.univ.sup' Finset.univ_nonempty fun k : Fin 1 ↦ ‖S k ω‖) = 0 :=
          le_antisymm (Finset.sup'_le _ _ fun k _ ↦ by rw [Fin.eq_zero k, hS0 ω, norm_zero])
            (Finset.le_sup'_of_le _ (Finset.mem_univ 0) (norm_nonneg _))
        rw [hsup]; exact hlam
      rw [hemp, measure_empty, ENNReal.toReal_zero]
      exact mul_nonneg (mul_nonneg hC₁_pos.le (Real.rpow_nonneg hlam.le _))
        (Real.rpow_nonneg hW_nonneg _)
    | succ m' =>
      cases m' with
      | zero =>
        have hsub : {ω | lam ≤ Finset.univ.sup' Finset.univ_nonempty
            fun k : Fin 2 ↦ ‖S k ω‖} ⊆ {ω | lam ≤ ‖S 1 ω - S 0 ω‖} := by
          intro ω hω; change lam ≤ _ at hω
          refine hω.trans (Finset.sup'_le _ _ fun k _ ↦ ?_)
          fin_cases k
          · dsimp; rw [hS0 ω, norm_zero]; exact norm_nonneg _
          · dsimp; rw [hS0 ω, sub_zero]
        have hmono : (P {ω | lam ≤ Finset.univ.sup' Finset.univ_nonempty
            fun k : Fin 2 ↦ ‖S k ω‖}).toReal ≤
            (P {ω | lam ≤ ‖S 1 ω - S 0 ω‖}).toReal :=
          ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub)
        have ht1 := htail 0 1 (Fin.zero_le 1) lam hlam
        have hsum_eq :
            (∑ k ∈ Finset.univ.filter (fun k : Fin 1 ↦ (0 : Fin 2).1 ≤ k.1 ∧ k.1 < (1 : Fin 2).1),
              w k) = W := by dsimp only [W]; congr 1
        rw [hsum_eq] at ht1
        calc (P {ω | lam ≤ Finset.univ.sup' Finset.univ_nonempty
                fun k : Fin 2 ↦ ‖S k ω‖}).toReal
            ≤ 1 * (lam ^ (-γ) * W ^ β) := by linarith [hmono.trans ht1]
          _ ≤ C₁ * (lam ^ (-γ) * W ^ β) :=
              mul_le_mul_of_nonneg_right hC₁_ge_one
                (mul_nonneg (Real.rpow_nonneg hlam.le _) (Real.rpow_nonneg hW_nonneg _))
          _ = C₁ * lam ^ (-γ) * W ^ β := by ring
      | succ m'' =>
        let n := m'' + 2
        by_cases hW0 : W = 0
        · have hw0 : ∀ k : Fin n, w k = 0 := fun k ↦
            (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hw j).mp hW0 k (Finset.mem_univ k)
          have hnull_k (k : Fin (n + 1)) : P {ω | lam ≤ ‖S k ω‖} = 0 := by
            have ht := htail 0 k (Fin.zero_le k) lam hlam
            have hsum0 : (∑ j ∈ Finset.univ.filter
                (fun j : Fin n ↦ (0 : Fin (n + 1)).1 ≤ j.1 ∧ j.1 < k.1), w j) = 0 :=
              Finset.sum_eq_zero fun j _ ↦ hw0 j
            simp only [hS0, sub_zero] at ht
            rw [hsum0, Real.zero_rpow hβ_pos.ne', zero_mul] at ht
            have hzero : (P {ω | lam ≤ ‖S k ω‖}).toReal = 0 :=
              le_antisymm ht ENNReal.toReal_nonneg
            exact ((ENNReal.toReal_eq_zero_iff (x := P {ω | lam ≤ ‖S k ω‖})).mp hzero).resolve_right
              (measure_ne_top P _)
          have hsub : {ω | lam ≤ Finset.univ.sup' Finset.univ_nonempty
              fun k : Fin (n + 1) ↦ ‖S k ω‖} ⊆ ⋃ k : Fin (n + 1), {ω | lam ≤ ‖S k ω‖} := by
            intro ω hω
            obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
              (fun k : Fin (n + 1) ↦ ‖S k ω‖)
            change lam ≤ _ at hω; rw [hk] at hω; exact mem_iUnion.mpr ⟨k, hω⟩
          have hP0 : P {ω | lam ≤ Finset.univ.sup' Finset.univ_nonempty
              fun k : Fin (n + 1) ↦ ‖S k ω‖} = 0 :=
            measure_mono_null hsub (measure_iUnion_null hnull_k)
          rw [hP0, ENNReal.toReal_zero, hW0, Real.zero_rpow hβ_pos.ne', mul_zero]
        · have hW_pos : 0 < W := lt_of_le_of_ne hW_nonneg (Ne.symm hW0)
          let prefSum (r : ℕ) : ℝ :=
            ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 < r), w k
          let P_half (r : ℕ) : Prop := r ≤ n ∧ prefSum r ≤ W / 2
          have hP0 : P_half 0 := ⟨Nat.zero_le n, by simp [prefSum]; linarith⟩
          have hPn : ¬ P_half n := fun h ↦ by
            have heq : prefSum n = W := by dsimp only [prefSum, W]; congr 1; ext k; simp
            linarith [h.2]
          let r := Nat.findGreatest P_half n
          have hr_prop : P_half r := Nat.findGreatest_spec (Nat.zero_le n) hP0
          have hr_lt : r < n := lt_of_le_of_ne hr_prop.1 (fun h ↦ hPn (h ▸ hr_prop))
          have hr_succ_not : ¬ P_half (r + 1) :=
            Nat.findGreatest_is_greatest (Nat.lt_succ_self r) hr_lt
          have hW_gt_half : W / 2 < prefSum (r + 1) := by
            by_contra hle; push Not at hle; exact hr_succ_not ⟨hr_lt, hle⟩
          let θ := ((2 : ℝ) ^ (β - 1)) ^ (-1 / γ)
          have hθ_pos : 0 < θ := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos zero_lt_two _) _
          have hθ_lt : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg
            (Real.one_lt_rpow one_lt_two (sub_pos.mpr hβ))
            (div_neg_of_neg_of_pos (neg_lt_zero.mpr zero_lt_one) hγ)
          have h1mθ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt
          let rIdx : Fin (n + 1) := ⟨r + 1, Nat.succ_lt_succ hr_lt⟩
          let S₁ : Fin (r + 1) → Ω → E := fun k ω ↦
            S ⟨k.1, by omega⟩ ω
          let w₁ : Fin r → ℝ := fun k ↦ w ⟨k.1, lt_trans k.2 hr_lt⟩
          let m₂ := n - (r + 1)
          have hm₂_lt : m₂ < n := by dsimp only [m₂]; omega
          let S₂ : Fin (m₂ + 1) → Ω → E := fun k ω ↦
            S ⟨r + 1 + k.1, by dsimp only [m₂] at k; omega⟩ ω - S rIdx ω
          let w₂ : Fin m₂ → ℝ := fun k ↦ w ⟨r + 1 + k.1, by dsimp only [m₂] at k; omega⟩
          let E₁ : Set Ω := {ω | lam ≤ Finset.univ.sup' Finset.univ_nonempty
            fun k : Fin (r + 1) ↦ ‖S₁ k ω‖}
          let E₂ : Set Ω := {ω | (1 - θ) * lam ≤ ‖S rIdx ω - S 0 ω‖}
          let E₃ : Set Ω := {ω | θ * lam ≤ Finset.univ.sup' Finset.univ_nonempty
            fun k : Fin (m₂ + 1) ↦ ‖S₂ k ω‖}
          have hcover : {ω | lam ≤ Finset.univ.sup' Finset.univ_nonempty
              fun k : Fin (n + 1) ↦ ‖S k ω‖} ⊆ E₁ ∪ (E₂ ∪ E₃) := by
            intro ω hω
            obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
              (fun k : Fin (n + 1) ↦ ‖S k ω‖)
            change lam ≤ _ at hω; rw [hk] at hω
            by_cases hkr : k.1 ≤ r
            · left; change lam ≤ _
              have hk_le : ‖S k ω‖ ≤ Finset.univ.sup' Finset.univ_nonempty
                  fun j : Fin (r + 1) ↦ ‖S₁ j ω‖ :=
                Finset.le_sup'_of_le (fun j : Fin (r + 1) ↦ ‖S₁ j ω‖)
                  (Finset.mem_univ (⟨k.1, Nat.lt_succ_of_le hkr⟩ : Fin (r + 1))) le_rfl
              exact hω.trans hk_le
            · right; push Not at hkr
              have htri : ‖S k ω‖ ≤ ‖S rIdx ω - S 0 ω‖ + ‖S k ω - S rIdx ω‖ := by
                rw [hS0 ω, sub_zero]
                simpa [sub_add_cancel] using norm_add_le (S rIdx ω) (S k ω - S rIdx ω)
              by_cases hE2 : (1 - θ) * lam ≤ ‖S rIdx ω - S 0 ω‖
              · exact Or.inl hE2
              · right; push Not at hE2; change θ * lam ≤ _
                have hge_θ : θ * lam ≤ ‖S k ω - S rIdx ω‖ := by nlinarith
                have hidx : k.1 - (r + 1) < m₂ + 1 := by dsimp only [m₂]; omega
                have hlt_n : r + 1 + (k.1 - (r + 1)) < n + 1 := by omega
                have hk_le : ‖S k ω - S rIdx ω‖ ≤ Finset.univ.sup' Finset.univ_nonempty
                    fun j : Fin (m₂ + 1) ↦ ‖S₂ j ω‖ := by
                  have hsup := Finset.le_sup'_of_le (fun j : Fin (m₂ + 1) ↦ ‖S₂ j ω‖)
                    (Finset.mem_univ (⟨k.1 - (r + 1), hidx⟩ : Fin (m₂ + 1))) le_rfl
                  have heq_idx : (⟨r + 1 + (k.1 - (r + 1)), hlt_n⟩ : Fin (n + 1)) = k := by
                    ext; dsimp; omega
                  have heq_val : S₂ ⟨k.1 - (r + 1), hidx⟩ ω = S k ω - S rIdx ω := by
                    dsimp only [S₂]; rw [heq_idx]
                  rwa [heq_val] at hsup
                exact hge_θ.trans hk_le
          have hP_union : (P {ω | lam ≤ Finset.univ.sup' Finset.univ_nonempty
              fun k : Fin (n + 1) ↦ ‖S k ω‖}).toReal ≤
              (P E₁).toReal + (P E₂).toReal + (P E₃).toReal := by
            have hm1 : P {ω | lam ≤ Finset.univ.sup' Finset.univ_nonempty
                fun k : Fin (n + 1) ↦ ‖S k ω‖} ≤ P E₁ + (P E₂ + P E₃) := by
              refine (measure_mono hcover).trans ((measure_union_le E₁ (E₂ ∪ E₃)).trans ?_)
              gcongr
              exact measure_union_le E₂ E₃
            have hm2 := ENNReal.toReal_mono
              (ENNReal.add_ne_top.mpr ⟨measure_ne_top P E₁,
                ENNReal.add_ne_top.mpr ⟨measure_ne_top P E₂, measure_ne_top P E₃⟩⟩) hm1
            rw [ENNReal.toReal_add (measure_ne_top P E₁)
              (ENNReal.add_ne_top.mpr ⟨measure_ne_top P E₂, measure_ne_top P E₃⟩),
              ENNReal.toReal_add (measure_ne_top P E₂) (measure_ne_top P E₃)] at hm2
            linarith
          have hW₁_eq : (∑ k : Fin r, w₁ k) = prefSum r := by
            simp only [w₁, prefSum]
            refine Finset.sum_bij (fun (k : Fin r) _ ↦ (⟨k.1, lt_trans k.2 hr_lt⟩ : Fin n))
              (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
              (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
              (fun b hb ↦ ⟨⟨b.1, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, by ext; rfl⟩)
              (fun _ _ ↦ rfl)
          have hW₁_le : (∑ k : Fin r, w₁ k) ≤ W / 2 := hW₁_eq ▸ hr_prop.2
          have hW₂_eq : (∑ k : Fin m₂, w₂ k) = W - prefSum (r + 1) := by
            have hpart : W = prefSum (r + 1) +
                ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ k.1 < r + 1), w k := by
              simpa [W, prefSum] using
                (Finset.sum_filter_add_sum_filter_not Finset.univ
                  (fun k : Fin n ↦ k.1 < r + 1) w).symm
            have htail_sum : (∑ k : Fin m₂, w₂ k) =
                ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ k.1 < r + 1), w k := by
              refine Finset.sum_bij
                (fun (k : Fin m₂) _ ↦ (⟨r + 1 + k.1, by dsimp only [m₂] at k; omega⟩ : Fin n))
                (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
                (fun _ _ _ _ h ↦ by ext; have := Fin.mk.inj h; omega)
                (fun b hb ↦ by
                  have hge : r + 1 ≤ b.1 := Nat.not_lt.mp (Finset.mem_filter.mp hb).2
                  exact ⟨⟨b.1 - (r + 1), by dsimp only [m₂]; omega⟩, Finset.mem_univ _,
                    by ext; dsimp; omega⟩)
                (fun _ _ ↦ rfl)
            linarith
          have hW₂_le : (∑ k : Fin m₂, w₂ k) ≤ W / 2 := by linarith
          have hE₁ : (P E₁).toReal ≤ C₁ * lam ^ (-γ) * (W / 2) ^ β := by
            have hih1 := ih r hr_lt S₁ w₁ (fun ω ↦ hS0 ω) (fun k ↦ hw _)
              (fun i j hij lam' hlam' ↦ ?_) lam hlam
            · refine hih1.trans ?_; gcongr; exact Finset.sum_nonneg fun k _ ↦ hw _
            · have ht := htail ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hij lam' hlam'
              have hsum_eq :
                  (∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ i.1 ≤ k.1 ∧ k.1 < j.1), w₁ k) =
                    ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i.1 ≤ k.1 ∧ k.1 < j.1), w k := by
                refine Finset.sum_bij (fun (k : Fin r) _ ↦ (⟨k.1, lt_trans k.2 hr_lt⟩ : Fin n))
                  (fun _ hk ↦
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
                  (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
                  (fun b hb ↦ by
                    have h := (Finset.mem_filter.mp hb).2
                    exact ⟨⟨b.1, by omega⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, by ext; rfl⟩)
                  (fun _ _ ↦ rfl)
              rwa [hsum_eq]
          have hE₂ : (P E₂).toReal ≤ ((1 - θ) * lam) ^ (-γ) * W ^ β := by
            have ht := htail 0 rIdx (Fin.zero_le rIdx) ((1 - θ) * lam) (mul_pos h1mθ_pos hlam)
            have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.univ.filter
                (fun k : Fin n ↦ (0 : Fin (n + 1)).1 ≤ k.1 ∧ k.1 < rIdx.1), w k :=
              Finset.sum_nonneg fun k _ ↦ hw k
            have hsum_le :
                (∑ k ∈ Finset.univ.filter
                  (fun k : Fin n ↦ (0 : Fin (n + 1)).1 ≤ k.1 ∧ k.1 < rIdx.1), w k) ≤ W := by
              simp only [W]; exact Finset.sum_le_univ_sum_of_nonneg hw
            refine ht.trans ?_
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hsum_nonneg hsum_le hβ_pos.le)
              (Real.rpow_nonneg (mul_pos h1mθ_pos hlam).le _)
          have hE₃ : (P E₃).toReal ≤ C₁ * (θ * lam) ^ (-γ) * (W / 2) ^ β := by
            have hih2 := ih m₂ hm₂_lt S₂ w₂ (fun ω ↦ sub_self (S rIdx ω)) (fun k ↦ hw _)
              (fun i j hij lam' hlam' ↦ ?_) (θ * lam) (mul_pos hθ_pos hlam)
            · refine hih2.trans ?_; gcongr; exact Finset.sum_nonneg fun k _ ↦ hw _
            · have hsub_eq (ω : Ω) : S₂ j ω - S₂ i ω =
                  S ⟨r + 1 + j.1, by dsimp only [m₂] at j; omega⟩ ω -
                    S ⟨r + 1 + i.1, by dsimp only [m₂] at i; omega⟩ ω := by simp only [S₂]; abel
              simp_rw [hsub_eq]
              have ht := htail ⟨r + 1 + i.1, by dsimp only [m₂] at i; omega⟩
                ⟨r + 1 + j.1, by dsimp only [m₂] at j; omega⟩
                (Nat.add_le_add_left hij _) lam' hlam'
              have hsum_eq :
                  (∑ k ∈ Finset.univ.filter (fun k : Fin m₂ ↦ i.1 ≤ k.1 ∧ k.1 < j.1), w₂ k) =
                    ∑ k ∈ Finset.univ.filter
                      (fun k : Fin n ↦ r + 1 + i.1 ≤ k.1 ∧ k.1 < r + 1 + j.1), w k := by
                refine Finset.sum_bij
                  (fun (k : Fin m₂) _ ↦ (⟨r + 1 + k.1, by dsimp only [m₂] at k; omega⟩ : Fin n))
                  (fun _ hk ↦ by
                    have h := (Finset.mem_filter.mp hk).2
                    exact Finset.mem_filter.mpr
                      ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩)
                  (fun _ _ _ _ h ↦ by ext; have := Fin.mk.inj h; omega)
                  (fun b hb ↦ by
                    have h := (Finset.mem_filter.mp hb).2
                    exact ⟨⟨b.1 - (r + 1), by dsimp only [m₂]; omega⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩,
                      by ext; dsimp; omega⟩)
                  (fun _ _ ↦ rfl)
              rwa [hsum_eq]
          have h_half_pow : (W / 2) ^ β = (2 : ℝ) ^ (-β) * W ^ β := by
            rw [div_eq_mul_inv, Real.mul_rpow hW_nonneg (by positivity), mul_comm,
              Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
          calc (P {ω | lam ≤ Finset.univ.sup' Finset.univ_nonempty
                  fun k : Fin (n + 1) ↦ ‖S k ω‖}).toReal
              ≤ (P E₁).toReal + (P E₂).toReal + (P E₃).toReal := hP_union
            _ ≤ C₁ * lam ^ (-γ) * (W / 2) ^ β + ((1 - θ) * lam) ^ (-γ) * W ^ β +
                  C₁ * (θ * lam) ^ (-γ) * (W / 2) ^ β := by linarith
            _ = (C₁ * (2 : ℝ) ^ (-β) * (1 + θ ^ (-γ)) + (1 - θ) ^ (-γ)) *
                  (lam ^ (-γ) * W ^ β) := by
                rw [h_half_pow, Real.mul_rpow h1mθ_pos.le hlam.le,
                  Real.mul_rpow hθ_pos.le hlam.le]; ring
            _ ≤ C₁ * (lam ^ (-γ) * W ^ β) :=
                mul_le_mul_of_nonneg_right (bickelWichuraConst1D_rec hβ hγ)
                  (mul_nonneg (Real.rpow_nonneg hlam.le _) (Real.rpow_nonneg hW_nonneg _))
            _ = C₁ * lam ^ (-γ) * W ^ β := by ring

private lemma rectIncrement_cons_eq_sub {d : ℕ} (X : (Fin (d + 1) → ℝ) → ℝ)
    (s₀ t₀ : ℝ) (s' t' : Fin d → ℝ) :
    rectIncrement (fun x' ↦ X (Fin.cons t₀ x') - X (Fin.cons s₀ x')) s' t' =
      rectIncrement X (Fin.cons s₀ s') (Fin.cons t₀ t') := by
  rw [rectIncrement_def, rectIncrement_def]
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun J : Finset (Fin (d + 1)) ↦ (0 : Fin (d + 1)) ∈ J)
    (fun J ↦ (-1 : ℝ) ^ J.card *
      X (rectCorner (Fin.cons s₀ s') (Fin.cons t₀ t') J))
  have h1 :
      (∑ J : Finset (Fin d), (-1 : ℝ) ^ J.card * X (Fin.cons t₀ (rectCorner s' t' J))) =
        ∑ x ∈ Finset.univ.filter (fun J : Finset (Fin (d + 1)) ↦ (0 : Fin (d + 1)) ∉ J),
          (-1 : ℝ) ^ x.card * X (rectCorner (Fin.cons s₀ s') (Fin.cons t₀ t') x) := by
    refine Finset.sum_bij (fun (J' : Finset (Fin d)) _ ↦ J'.map ⟨Fin.succ, Fin.succ_injective d⟩)
      (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Fin.succ_ne_zero, and_false,
          exists_false, not_false_eq_true]⟩)
      (fun _ _ _ _ h ↦ Finset.map_injective ⟨Fin.succ, Fin.succ_injective d⟩ h)
      (fun J hJ ↦ by
        have h0 : (0 : Fin (d + 1)) ∉ J := (Finset.mem_filter.mp hJ).2
        refine ⟨J.preimage Fin.succ (Fin.succ_injective d).injOn, Finset.mem_univ _, ?_⟩
        ext i; refine Fin.cases ?_ ?_ i
        · simp [h0]
        · intro j; simp)
      (fun J' _ ↦ by
        have hcorner : rectCorner (Fin.cons s₀ s') (Fin.cons t₀ t')
            (J'.map ⟨Fin.succ, Fin.succ_injective d⟩) = Fin.cons t₀ (rectCorner s' t' J') := by
          ext i; refine Fin.cases (by simp) (fun j ↦ by simp) i
        rw [Finset.card_map, hcorner])
  have h2 :
      -(∑ J : Finset (Fin d), (-1 : ℝ) ^ J.card * X (Fin.cons s₀ (rectCorner s' t' J))) =
        ∑ x ∈ Finset.univ.filter (fun J : Finset (Fin (d + 1)) ↦ (0 : Fin (d + 1)) ∈ J),
          (-1 : ℝ) ^ x.card * X (rectCorner (Fin.cons s₀ s') (Fin.cons t₀ t') x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij
      (fun (J' : Finset (Fin d)) _ ↦ insert 0 (J'.map ⟨Fin.succ, Fin.succ_injective d⟩))
      (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self 0 _⟩)
      (fun a _ b _ h ↦ by
        have ha : (0 : Fin (d + 1)) ∉ a.map ⟨Fin.succ, Fin.succ_injective d⟩ := by simp
        have hb : (0 : Fin (d + 1)) ∉ b.map ⟨Fin.succ, Fin.succ_injective d⟩ := by simp
        have h' := congrArg (fun S : Finset (Fin (d + 1)) ↦ S.erase 0) h
        simp only [Finset.erase_insert ha, Finset.erase_insert hb] at h'
        exact Finset.map_injective ⟨Fin.succ, Fin.succ_injective d⟩ h')
      (fun J hJ ↦ by
        have h0 : (0 : Fin (d + 1)) ∈ J := (Finset.mem_filter.mp hJ).2
        refine ⟨(J.erase 0).preimage Fin.succ (Fin.succ_injective d).injOn, Finset.mem_univ _, ?_⟩
        ext i; refine Fin.cases (by simp [h0]) (fun j ↦ by simp) i)
      (fun J' _ ↦ ?_)
    have ha : (0 : Fin (d + 1)) ∉ J'.map ⟨Fin.succ, Fin.succ_injective d⟩ := by simp
    have hcorner : rectCorner (Fin.cons s₀ s') (Fin.cons t₀ t')
        (insert 0 (J'.map ⟨Fin.succ, Fin.succ_injective d⟩)) =
        Fin.cons s₀ (rectCorner s' t' J') := by
      ext i; refine Fin.cases (by simp) (fun j ↦ by simp) i
    rw [Finset.card_insert_of_notMem ha, Finset.card_map, hcorner, pow_succ]; ring
  calc ∑ J : Finset (Fin d),
        (-1 : ℝ) ^ J.card * (X (Fin.cons t₀ (rectCorner s' t' J)) -
          X (Fin.cons s₀ (rectCorner s' t' J)))
      = (∑ J : Finset (Fin d), (-1 : ℝ) ^ J.card * X (Fin.cons t₀ (rectCorner s' t' J))) +
          -(∑ J : Finset (Fin d), (-1 : ℝ) ^ J.card * X (Fin.cons s₀ (rectCorner s' t' J))) := by
        simp only [sub_eq_add_neg, mul_add, Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib]
    _ = (∑ x ∈ Finset.univ.filter (fun J : Finset (Fin (d + 1)) ↦ (0 : Fin (d + 1)) ∈ J),
          (-1 : ℝ) ^ x.card * X (rectCorner (Fin.cons s₀ s') (Fin.cons t₀ t') x)) +
        (∑ x ∈ Finset.univ.filter (fun J : Finset (Fin (d + 1)) ↦ (0 : Fin (d + 1)) ∉ J),
          (-1 : ℝ) ^ x.card * X (rectCorner (Fin.cons s₀ s') (Fin.cons t₀ t') x)) := by
        rw [h1, h2, add_comm]
    _ = ∑ x : Finset (Fin (d + 1)),
          (-1 : ℝ) ^ x.card * X (rectCorner (Fin.cons s₀ s') (Fin.cons t₀ t') x) := hsplit

/-- **Bickel–Wichura $d$-dimensional discrete maximal inequality**: for a process $X$ on
$\mathbb{R}^d$ vanishing on the lower faces of a monotone grid $g$ and satisfying
$\mathbb{E}[|\Delta_p X(q)|^\gamma] \le \nu((p, q])^\beta$ ($\beta > 1$, $\gamma > 0$) for all
grid points $p \le q$, we have
$P(\max_a |X(g(a))| \ge \lambda) \le K(d, \beta, \gamma) \lambda^{-\gamma}
\nu((g(0), g(m)])^\beta$. -/
theorem bickelWichura_max_ineq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {β γ : ℝ} (hβ : 1 < β) (hγ : 0 < γ) :
    ∀ (d : ℕ) (m : Fin d → ℕ) (g : (i : Fin d) → Fin (m i + 1) → ℝ)
      (X : (Fin d → ℝ) → Ω → ℝ) (ν : Measure (Fin d → ℝ)) [IsFiniteMeasure ν],
      (∀ i, Monotone (g i)) →
      (∀ (x : Fin d → ℝ) (ω : Ω), (∃ i : Fin d, x i = g i 0) → X x ω = 0) →
      (∀ (a b : (i : Fin d) → Fin (m i + 1)), a ≤ b →
        Integrable (fun ω ↦
          |rectIncrement (fun x ↦ X x ω) (fun i ↦ g i (a i)) (fun i ↦ g i (b i))| ^ γ) P) →
      (∀ (a b : (i : Fin d) → Fin (m i + 1)), a ≤ b →
        ∫ ω, |rectIncrement (fun x ↦ X x ω) (fun i ↦ g i (a i)) (fun i ↦ g i (b i))| ^ γ ∂P ≤
          (ν.real (openClosedRect (fun i ↦ g i (a i)) (fun i ↦ g i (b i)))) ^ β) →
      ∀ lam : ℝ, 0 < lam →
        (P {ω | lam ≤ Finset.univ.sup' Finset.univ_nonempty
          fun a : (i : Fin d) → Fin (m i + 1) ↦ |X (fun i ↦ g i (a i)) ω|}).toReal ≤
          bickelWichuraConst d β γ * lam ^ (-γ) *
            (ν.real (openClosedRect (fun i ↦ g i 0) (fun i ↦ g i (Fin.last (m i))))) ^ β := by
  intro d
  induction d with
  | zero =>
    intro m g X ν _ _ _ hX_int hX_mom lam hlam
    have hsup_eq (ω : Ω) :
        (Finset.univ.sup' Finset.univ_nonempty
          fun a : (i : Fin 0) → Fin (m i + 1) ↦ |X (fun i ↦ g i (a i)) ω|) =
          |rectIncrement (fun x ↦ X x ω) (fun i ↦ g i 0) (fun i ↦ g i (Fin.last (m i)))| := by
      have ha_eq (a : (i : Fin 0) → Fin (m i + 1)) : a = 0 := by ext i; exact Fin.elim0 i
      have hsup : (Finset.univ.sup' Finset.univ_nonempty
          fun a : (i : Fin 0) → Fin (m i + 1) ↦ |X (fun i ↦ g i (a i)) ω|) =
          |X (fun i ↦ g i 0) ω| :=
        le_antisymm (Finset.sup'_le _ _ fun a _ ↦ by rw [ha_eq a]; rfl)
          (Finset.le_sup'_of_le _ (Finset.mem_univ 0) le_rfl)
      rw [hsup, rectIncrement_def]
      have huniv0 : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := Finset.univ_unique
      rw [huniv0, Finset.sum_singleton, Finset.card_empty, pow_zero, one_mul,
        Subsingleton.elim (rectCorner _ _ ∅) _]
    simp_rw [hsup_eq]
    have hmarkov : lam ^ γ * (P {ω | lam ≤
        |rectIncrement (fun x ↦ X x ω) (fun i ↦ g i 0) (fun i ↦ g i (Fin.last (m i)))|}).toReal ≤
        ∫ ω, |rectIncrement (fun x ↦ X x ω) (fun i ↦ g i 0)
          (fun i ↦ g i (Fin.last (m i)))| ^ γ ∂P := by
      have hsub : {ω | lam ≤ |rectIncrement (fun x ↦ X x ω) (fun i ↦ g i 0)
          (fun i ↦ g i (Fin.last (m i)))|} ⊆
          {ω | lam ^ γ ≤ |rectIncrement (fun x ↦ X x ω) (fun i ↦ g i 0)
            (fun i ↦ g i (Fin.last (m i)))| ^ γ} := fun _ hω ↦
        Real.rpow_le_rpow hlam.le hω hγ.le
      calc lam ^ γ * (P {ω | lam ≤ |rectIncrement (fun x ↦ X x ω) (fun i ↦ g i 0)
              (fun i ↦ g i (Fin.last (m i)))|}).toReal
          ≤ lam ^ γ * (P {ω | lam ^ γ ≤ |rectIncrement (fun x ↦ X x ω) (fun i ↦ g i 0)
              (fun i ↦ g i (Fin.last (m i)))| ^ γ}).toReal :=
            mul_le_mul_of_nonneg_left
              (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub))
              (Real.rpow_nonneg hlam.le _)
        _ ≤ ∫ ω, |rectIncrement (fun x ↦ X x ω) (fun i ↦ g i 0)
              (fun i ↦ g i (Fin.last (m i)))| ^ γ ∂P :=
            mul_meas_ge_le_integral_of_nonneg
              (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
              (hX_int 0 (fun i ↦ Fin.last (m i)) (fun i ↦ Fin.zero_le _)) (lam ^ γ)
    have hpos : 0 < lam ^ γ := Real.rpow_pos_of_pos hlam γ
    have hdiv : (P {ω | lam ≤ |rectIncrement (fun x ↦ X x ω) (fun i ↦ g i 0)
        (fun i ↦ g i (Fin.last (m i)))|}).toReal ≤
        lam ^ (-γ) * (ν.real (openClosedRect (fun i ↦ g i 0)
          (fun i ↦ g i (Fin.last (m i))))) ^ β := by
      rw [Real.rpow_neg hlam.le, inv_mul_eq_div, le_div_iff₀' hpos]
      exact hmarkov.trans (hX_mom 0 (fun i ↦ Fin.last (m i)) (fun i ↦ Fin.zero_le _))
    simpa [bickelWichuraConst] using hdiv
  | succ d ih =>
    intro m g X ν _ hg_mono hX_face hX_int hX_mom lam hlam
    let m' : Fin d → ℕ := fun i ↦ m i.succ
    let g' : (i : Fin d) → Fin (m' i + 1) → ℝ := fun i ↦ g i.succ
    let Grid' := (i : Fin d) → Fin (m' i + 1)
    let S : Fin (m 0 + 1) → Ω → (Grid' → ℝ) := fun k ω a' ↦
      X (Fin.cons (g 0 k) (fun i ↦ g' i (a' i))) ω
    have hS0 (ω : Ω) : S 0 ω = 0 := by ext a'; exact hX_face _ ω ⟨0, by simp⟩
    let top' : Grid' := fun i ↦ Fin.last (m' i)
    let box' : Set (Fin d → ℝ) := openClosedRect (fun i ↦ g' i 0) (fun i ↦ g' i (top' i))
    have hbox'_meas : MeasurableSet box' := measurableSet_openClosedRect _ _
    let C_d : ℝ := bickelWichuraConst d β γ
    have hC_d_pos : 0 < C_d := lt_of_lt_of_le zero_lt_one (one_le_bickelWichuraConst d β γ)
    let w : Fin (m 0) → ℝ := fun k ↦
      C_d ^ (1 / β) * ν.real {x : Fin (d + 1) → ℝ |
        x 0 ∈ Set.Ioc (g 0 k.castSucc) (g 0 k.succ) ∧ (fun i : Fin d ↦ x i.succ) ∈ box'}
    have hw_nonneg (k : Fin (m 0)) : 0 ≤ w k :=
      mul_nonneg (Real.rpow_nonneg hC_d_pos.le _) ENNReal.toReal_nonneg
    have heq_cons (k : Fin (m 0 + 1)) (c' : Grid') :
        (fun i : Fin (d + 1) ↦ g i (Fin.cons (α := fun j ↦ Fin (m j + 1)) k c' i)) =
          Fin.cons (g 0 k) (fun r ↦ g' r (c' r)) := by
      ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
    have hsum_strip (i j : Fin (m 0 + 1)) (hij : i ≤ j) :
        (∑ k ∈ Finset.univ.filter (fun k : Fin (m 0) ↦ i.1 ≤ k.1 ∧ k.1 < j.1), w k) ^ β =
          C_d * (ν.real {x : Fin (d + 1) → ℝ |
            x 0 ∈ Set.Ioc (g 0 i) (g 0 j) ∧ (fun i : Fin d ↦ x i.succ) ∈ box'}) ^ β := by
      have hdisj : Set.PairwiseDisjoint (↑(Finset.Ico i.1 j.1) : Set ℕ) fun k ↦
          {x : Fin (d + 1) → ℝ | ∃ hk : k < m 0,
            x 0 ∈ Set.Ioc (g 0 ⟨k, Nat.lt_succ_of_lt hk⟩) (g 0 ⟨k + 1, Nat.succ_lt_succ hk⟩) ∧
              (fun r : Fin d ↦ x r.succ) ∈ box'} := by
        intro k₁ _ k₂ _ hne
        change Disjoint _ _
        rw [Set.disjoint_left]; rintro x ⟨hk₁', hx₁, _⟩ ⟨hk₂', hx₂, _⟩
        rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
        · have hle12 : (⟨k₁ + 1, Nat.succ_lt_succ hk₁'⟩ : Fin (m 0 + 1)) ≤
              ⟨k₂, Nat.lt_succ_of_lt hk₂'⟩ := Nat.succ_le_of_lt hlt
          linarith [hx₁.2, hx₂.1, hg_mono 0 hle12]
        · exact hne rfl
        · have hle21 : (⟨k₂ + 1, Nat.succ_lt_succ hk₂'⟩ : Fin (m 0 + 1)) ≤
              ⟨k₁, Nat.lt_succ_of_lt hk₁'⟩ := Nat.succ_le_of_lt hgt
          linarith [hx₁.1, hx₂.2, hg_mono 0 hle21]
      have hunion : {x : Fin (d + 1) → ℝ |
          x 0 ∈ Set.Ioc (g 0 i) (g 0 j) ∧ (fun r : Fin d ↦ x r.succ) ∈ box'} =
          ⋃ k ∈ Finset.Ico i.1 j.1,
            {x : Fin (d + 1) → ℝ | ∃ hk : k < m 0,
              x 0 ∈ Set.Ioc (g 0 ⟨k, Nat.lt_succ_of_lt hk⟩) (g 0 ⟨k + 1, Nat.succ_lt_succ hk⟩) ∧
                (fun r : Fin d ↦ x r.succ) ∈ box'} := by
        ext x; simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_Ico]
        refine ⟨fun ⟨⟨hgt, hle⟩, hbox⟩ ↦ ?_, fun ⟨k, ⟨hik, hkj⟩, hk, hmem, hbox⟩ ↦ ?_⟩
        · have hlt_ij : i.1 < j.1 := by
            by_contra hle_ij; push Not at hle_ij; linarith [hg_mono 0 hle_ij]
          let S_gt := (Finset.Ico i.1 j.1).filter fun k ↦
            g 0 ⟨min k (m 0), Nat.lt_succ_of_le (min_le_right _ _)⟩ < x 0
          have hi_m0 : i.1 ≤ m 0 := Nat.le_of_lt_succ i.2
          have hS_ne : S_gt.Nonempty := ⟨i.1, Finset.mem_filter.mpr
            ⟨Finset.mem_Ico.mpr ⟨le_rfl, hlt_ij⟩, by
              have hidx : (⟨min i.1 (m 0), Nat.lt_succ_of_le (min_le_right _ _)⟩ :
                  Fin (m 0 + 1)) = i := Fin.ext (min_eq_left hi_m0)
              rwa [hidx]⟩⟩
          let k := S_gt.max' hS_ne
          have hk_mem := Finset.max'_mem S_gt hS_ne
          have hk_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hk_mem).1
          have hk_ge_i : i.1 ≤ k := hk_ico.1
          have hk_lt_j : k < j.1 := hk_ico.2
          have hk_m0 : k < m 0 := lt_of_lt_of_le hk_lt_j (Nat.lt_succ_iff.mp j.2)
          have hk_lt_final : g 0 ⟨k, Nat.lt_succ_of_lt hk_m0⟩ < x 0 := by
            have hraw := (Finset.mem_filter.mp hk_mem).2
            have hidx : (⟨min k (m 0), Nat.lt_succ_of_le (min_le_right _ _)⟩ :
                Fin (m 0 + 1)) = ⟨k, Nat.lt_succ_of_lt hk_m0⟩ :=
              Fin.ext (min_eq_left hk_m0.le)
            rwa [hidx] at hraw
          refine ⟨k, hk_ico, hk_m0, ⟨hk_lt_final, ?_⟩, hbox⟩
          by_cases hk1 : k + 1 = j.1
          · have : (⟨k + 1, Nat.succ_lt_succ hk_m0⟩ : Fin (m 0 + 1)) = j := Fin.ext hk1
            rwa [this]
          · by_contra hgt1; push Not at hgt1
            have hk1_le_m0 : k + 1 ≤ m 0 := Nat.succ_le_of_lt hk_m0
            have hidx1 : (⟨min (k + 1) (m 0), Nat.lt_succ_of_le (min_le_right _ _)⟩ :
                Fin (m 0 + 1)) = ⟨k + 1, Nat.succ_lt_succ hk_m0⟩ :=
              Fin.ext (min_eq_left hk1_le_m0)
            have := Finset.le_max' S_gt (k + 1)
              (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
                by rwa [hidx1]⟩)
            omega
        · have hle_ik : i ≤ ⟨k, Nat.lt_succ_of_lt hk⟩ := hik
          have hle_kj : (⟨k + 1, Nat.succ_lt_succ hk⟩ : Fin (m 0 + 1)) ≤ j :=
            Nat.succ_le_of_lt hkj
          exact ⟨⟨lt_of_le_of_lt (hg_mono 0 hle_ik) hmem.1,
            hmem.2.trans (hg_mono 0 hle_kj)⟩, hbox⟩
      have hmeas_piece (k : ℕ) : MeasurableSet {x : Fin (d + 1) → ℝ | ∃ hk : k < m 0,
          x 0 ∈ Set.Ioc (g 0 ⟨k, Nat.lt_succ_of_lt hk⟩) (g 0 ⟨k + 1, Nat.succ_lt_succ hk⟩) ∧
            (fun r : Fin d ↦ x r.succ) ∈ box'} := by
        by_cases hk : k < m 0
        · have heq : {x : Fin (d + 1) → ℝ | ∃ hk : k < m 0,
              x 0 ∈ Set.Ioc (g 0 ⟨k, Nat.lt_succ_of_lt hk⟩) (g 0 ⟨k + 1, Nat.succ_lt_succ hk⟩) ∧
                (fun r : Fin d ↦ x r.succ) ∈ box'} =
              {x : Fin (d + 1) → ℝ |
                x 0 ∈ Set.Ioc (g 0 ⟨k, Nat.lt_succ_of_lt hk⟩) (g 0 ⟨k + 1, Nat.succ_lt_succ hk⟩) ∧
                  (fun r : Fin d ↦ x r.succ) ∈ box'} := by ext x; simp [hk]
          rw [heq]
          have htail_m : Measurable (fun x : Fin (d + 1) → ℝ ↦ fun r : Fin d ↦ x r.succ) :=
            measurable_pi_iff.mpr fun r : Fin d ↦ measurable_pi_apply r.succ
          exact ((measurable_pi_apply 0) measurableSet_Ioc).inter (htail_m hbox'_meas)
        · have hemp : {x : Fin (d + 1) → ℝ | ∃ hk : k < m 0,
              x 0 ∈ Set.Ioc (g 0 ⟨k, Nat.lt_succ_of_lt hk⟩) (g 0 ⟨k + 1, Nat.succ_lt_succ hk⟩) ∧
                (fun r : Fin d ↦ x r.succ) ∈ box'} = ∅ := by ext x; simp [hk]
          rw [hemp]; exact MeasurableSet.empty
      have hreal_union : ν.real {x : Fin (d + 1) → ℝ |
          x 0 ∈ Set.Ioc (g 0 i) (g 0 j) ∧ (fun r : Fin d ↦ x r.succ) ∈ box'} =
          ∑ k ∈ Finset.Ico i.1 j.1, ν.real {x : Fin (d + 1) → ℝ |
            ∃ hk : k < m 0,
              x 0 ∈ Set.Ioc (g 0 ⟨k, Nat.lt_succ_of_lt hk⟩) (g 0 ⟨k + 1, Nat.succ_lt_succ hk⟩) ∧
                (fun r : Fin d ↦ x r.succ) ∈ box'} := by
        rw [hunion, measureReal_biUnion_finset hdisj (fun k _ ↦ hmeas_piece k)]
      have hsum_w :
          (∑ k ∈ Finset.univ.filter (fun k : Fin (m 0) ↦ i.1 ≤ k.1 ∧ k.1 < j.1), w k) =
            C_d ^ (1 / β) * ν.real {x : Fin (d + 1) → ℝ |
              x 0 ∈ Set.Ioc (g 0 i) (g 0 j) ∧ (fun r : Fin d ↦ x r.succ) ∈ box'} := by
        rw [hreal_union, Finset.mul_sum]
        refine Finset.sum_bij (fun (k : Fin (m 0)) _ ↦ k.1)
          (fun _ hk ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hk).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 (Nat.lt_succ_iff.mp j.2)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hk⟩, rfl⟩)
          (fun k _ ↦ by
            have heq_set : {x : Fin (d + 1) → ℝ | ∃ hk' : k.1 < m 0,
                x 0 ∈ Set.Ioc (g 0 ⟨k.1, Nat.lt_succ_of_lt hk'⟩)
                  (g 0 ⟨k.1 + 1, Nat.succ_lt_succ hk'⟩) ∧
                  (fun r : Fin d ↦ x r.succ) ∈ box'} =
                {x : Fin (d + 1) → ℝ |
                  x 0 ∈ Set.Ioc (g 0 k.castSucc) (g 0 k.succ) ∧
                    (fun r : Fin d ↦ x r.succ) ∈ box'} := by
              ext x; simp only [mem_ofPred_eq]; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨k.2, h⟩⟩
            rw [heq_set])
      set v_ij : ℝ := ν.real {x : Fin (d + 1) → ℝ |
        x 0 ∈ Set.Ioc (g 0 i) (g 0 j) ∧ (fun r : Fin d ↦ x r.succ) ∈ box'}
      have hv_nonneg : 0 ≤ v_ij := ENNReal.toReal_nonneg
      refine (congrArg (· ^ β) hsum_w).trans ?_
      rw [Real.mul_rpow (Real.rpow_nonneg hC_d_pos.le _) hv_nonneg,
        ← Real.rpow_mul hC_d_pos.le, one_div_mul_cancel (zero_lt_one.trans hβ).ne', Real.rpow_one]
    have htail_1d (i j : Fin (m 0 + 1)) (hij : i ≤ j) (lam' : ℝ) (hlam' : 0 < lam') :
        (P {ω | lam' ≤ ‖S j ω - S i ω‖}).toReal ≤
          (∑ k ∈ Finset.univ.filter (fun k : Fin (m 0) ↦ i.1 ≤ k.1 ∧ k.1 < j.1), w k) ^ β *
            lam' ^ (-γ) := by
      let Y_ij : (Fin d → ℝ) → Ω → ℝ := fun x' ω ↦
        X (Fin.cons (g 0 j) x') ω - X (Fin.cons (g 0 i) x') ω
      let strip : Set (Fin (d + 1) → ℝ) := {x | x 0 ∈ Set.Ioc (g 0 i) (g 0 j)}
      let ν_ij : Measure (Fin d → ℝ) := (ν.restrict strip).map Fin.tail
      have htail_meas : Measurable (Fin.tail : (Fin (d + 1) → ℝ) → (Fin d → ℝ)) :=
        measurable_pi_iff.mpr fun r : Fin d ↦ measurable_pi_apply r.succ
      have hY_face (x' : Fin d → ℝ) (ω : Ω) (h : ∃ r : Fin d, x' r = g' r 0) : Y_ij x' ω = 0 := by
        obtain ⟨r, hr⟩ := h
        simp [Y_ij, hX_face (Fin.cons (g 0 j) x') ω ⟨r.succ, by simpa [g'] using hr⟩,
          hX_face (Fin.cons (g 0 i) x') ω ⟨r.succ, by simpa [g'] using hr⟩]
      have hY_inc (a' b' : Grid') (ω : Ω) :
          rectIncrement (fun x' ↦ Y_ij x' ω) (fun r ↦ g' r (a' r)) (fun r ↦ g' r (b' r)) =
            rectIncrement (fun x ↦ X x ω)
              (Fin.cons (g 0 i) (fun r ↦ g' r (a' r)))
              (Fin.cons (g 0 j) (fun r ↦ g' r (b' r))) :=
        rectIncrement_cons_eq_sub (fun x ↦ X x ω) (g 0 i) (g 0 j) _ _
      have hν_ij_rect (p' q' : Fin d → ℝ) :
          ν_ij.real (openClosedRect p' q') =
            ν.real (openClosedRect (Fin.cons (g 0 i) p') (Fin.cons (g 0 j) q')) := by
        simp only [Measure.real, ν_ij]
        rw [Measure.map_apply htail_meas (measurableSet_openClosedRect p' q'),
          Measure.restrict_apply (htail_meas (measurableSet_openClosedRect p' q'))]
        congr 2; ext x
        simp only [mem_inter_iff, mem_preimage, mem_openClosedRect_iff, strip, mem_ofPred_eq,
          Fin.tail]
        exact ⟨fun ⟨hx', hx0⟩ r ↦ Fin.cases hx0 hx' r, fun hx ↦ ⟨fun r ↦ hx r.succ, hx 0⟩⟩
      have hih := ih m' g' Y_ij ν_ij (fun r ↦ hg_mono r.succ) hY_face
        (fun a' b' hab' ↦ by
          simp_rw [hY_inc a' b', ← heq_cons]
          exact hX_int (Fin.cons i a') (Fin.cons j b') (fun r ↦ Fin.cases hij (fun s ↦ hab' s) r))
        (fun a' b' hab' ↦ by
          simp_rw [hY_inc a' b', ← heq_cons]
          rw [hν_ij_rect, ← heq_cons, ← heq_cons]
          exact hX_mom (Fin.cons i a') (Fin.cons j b') (fun r ↦ Fin.cases hij (fun s ↦ hab' s) r))
        lam' hlam'
      have hnorm_eq (ω : Ω) :
          ‖S j ω - S i ω‖ =
            Finset.univ.sup' Finset.univ_nonempty
              fun a' : Grid' ↦ |Y_ij (fun r ↦ g' r (a' r)) ω| := by
        have : Nonempty Grid' := ⟨0⟩
        refine le_antisymm ?_ (Finset.sup'_le _ _ fun a' _ ↦ by
          simpa [S, Y_ij, Real.norm_eq_abs] using norm_le_pi_norm (S j ω - S i ω) a')
        refine (pi_norm_le_iff_of_nonneg
          (le_trans (abs_nonneg _)
            (Finset.le_sup'_of_le (fun a' : Grid' ↦ |Y_ij (fun r ↦ g' r (a' r)) ω|)
              (Finset.mem_univ (0 : Grid')) le_rfl))).mpr ?_
        intro a'; simp only [Pi.sub_apply, Real.norm_eq_abs]
        exact Finset.le_sup'_of_le (fun b' : Grid' ↦ |Y_ij (fun r ↦ g' r (b' r)) ω|)
          (Finset.mem_univ a') le_rfl
      simp_rw [hnorm_eq]
      refine hih.trans ?_
      rw [hν_ij_rect, hsum_strip i j hij]
      have hrect_eq : openClosedRect (Fin.cons (g 0 i) (fun r ↦ g' r 0))
          (Fin.cons (g 0 j) (fun r ↦ g' r (top' r))) =
          {x : Fin (d + 1) → ℝ |
            x 0 ∈ Set.Ioc (g 0 i) (g 0 j) ∧ (fun r : Fin d ↦ x r.succ) ∈ box'} := by
        ext x; simp only [mem_openClosedRect_iff, mem_ofPred_eq, box']
        exact ⟨fun hx ↦ ⟨hx 0, fun r ↦ hx r.succ⟩, fun ⟨hx0, hbox⟩ r ↦ Fin.cases hx0 hbox r⟩
      rw [hrect_eq]; dsimp only [C_d]; ring_nf; exact le_rfl
    have h1d := bickelWichura_max_ineq_1d hβ hγ (m 0) S w hS0 hw_nonneg htail_1d lam hlam
    have hsup_all (ω : Ω) :
        (Finset.univ.sup' Finset.univ_nonempty
          fun a : (i : Fin (d + 1)) → Fin (m i + 1) ↦ |X (fun i ↦ g i (a i)) ω|) =
          Finset.univ.sup' Finset.univ_nonempty fun k : Fin (m 0 + 1) ↦ ‖S k ω‖ := by
      refine le_antisymm (Finset.sup'_le _ _ fun a _ ↦ ?_) (Finset.sup'_le _ _ fun k _ ↦ ?_)
      · have heq : (fun i ↦ g i (a i)) = Fin.cons (g 0 (a 0)) (fun r ↦ g' r (a r.succ)) := by
          ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        have h1 : |X (fun i ↦ g i (a i)) ω| ≤ ‖S (a 0) ω‖ := by
          rw [heq]; exact norm_le_pi_norm (S (a 0) ω) (fun r ↦ a r.succ)
        exact h1.trans (Finset.le_sup'_of_le _ (Finset.mem_univ (a 0)) le_rfl)
      · have : Nonempty Grid' := ⟨0⟩
        refine (pi_norm_le_iff_of_nonneg
          (le_trans (abs_nonneg _)
            (Finset.le_sup'_of_le
              (fun a : (i : Fin (d + 1)) → Fin (m i + 1) ↦ |X (fun i ↦ g i (a i)) ω|)
              (Finset.mem_univ 0) le_rfl))).mpr ?_
        intro a'; simp only [S, Real.norm_eq_abs, ← heq_cons]
        exact Finset.le_sup'_of_le _ (Finset.mem_univ (Fin.cons k a')) le_rfl
    simp_rw [hsup_all]
    refine h1d.trans ?_
    have hsum_full : (∑ k : Fin (m 0), w k) ^ β =
        C_d * (ν.real (openClosedRect (fun i ↦ g i 0) (fun i ↦ g i (Fin.last (m i))))) ^ β := by
      have hsum_filt : (∑ k : Fin (m 0), w k) =
          ∑ k ∈ Finset.univ.filter
            (fun k : Fin (m 0) ↦ (0 : Fin (m 0 + 1)).1 ≤ k.1 ∧ k.1 < (Fin.last (m 0)).1), w k := by
        congr 1; ext k; simp
      rw [hsum_filt, hsum_strip 0 (Fin.last (m 0)) (Fin.zero_le _)]
      congr 3; ext x; simp only [mem_ofPred_eq, mem_openClosedRect_iff, box']
      exact ⟨fun ⟨hx0, hbox⟩ r ↦ Fin.cases hx0 hbox r, fun hx ↦ ⟨hx 0, fun r ↦ hx r.succ⟩⟩
    rw [hsum_full, bickelWichuraConst_def, pow_succ']
    dsimp only [C_d, bickelWichuraConst]; ring_nf; exact le_rfl

end BickelWichuraMaximal

end Papers.arxiv_2504_00733
