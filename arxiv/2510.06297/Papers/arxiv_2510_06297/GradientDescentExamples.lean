module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifeng Chen, J. W. Sanders, "Consciousness
   As Entropy Reduction (Short Version)", arXiv:2510.06297 (v1),
   https://arxiv.org/abs/2510.06297. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06297.GradientDescent

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Entropic Gradient Descent Examples, Equilibria, and Non-Vacuity Witnesses

Two-state analytical convergence, the unstable balanced equilibrium at $a = 1 / 2$, interior
stationary counterexamples under constant linear perturbation, zero-support stalling
counterexamples for Definition 5 (`main.tex:205`), noise existence, and joint non-degenerate
termination witnesses for the CER model of Yifeng Chen and J. W. Sanders
(`arXiv:2510.06297v1`, Subsections 2.3–2.6, `main.tex:137, 185-218`).

## Main declarations

- `Papers.arxiv_2510_06297.def5_zero_support_stuck`,
  `Papers.arxiv_2510_06297.zeroSupport_barycenter_fin3_eq_empty`: counterexamples showing why
  active normalization must use `activeSupport x` rather than the zero-weight set.
- `Papers.arxiv_2510_06297.exists_zero_sum_nonzero_injective_noise`,
  `Papers.arxiv_2510_06297.exists_nondegenerate_s2c_termination_witness`: non-vacuity of the
  noise assumptions and joint non-degenerate termination witness for `s2cIter` and
  `s2cTiebreakIter`.
- `Papers.arxiv_2510_06297.s2cIter_fin2_converges_single_one`,
  `Papers.arxiv_2510_06297.s2cIter_fin2_converges_single_zero`,
  `Papers.arxiv_2510_06297.s2cIter_fin2_barycenter_stationary`,
  `Papers.arxiv_2510_06297.exists_stationary_nonDetermined_s2cIter`: two-state convergence away
  from $1 / 2$, the unstable balanced equilibrium at $a = 1 / 2$, and stationary interior
  equilibria under nonzero perturbation.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2510_06297

open Convexity

/-! ### 1. Zero-support normalization counterexamples -/

/-- Counterexample on the non-determined subconscious distribution `visionDist` showing that if
normalization in `modifyDist` were taken over the zero-weight set `{r | x.weights r = 0}` rather
than `activeSupport x`, all active coordinates would remain frozen and no positive step size `a > 0`
could preserve nonnegativity. -/
theorem def5_zero_support_stuck :
    let y : ExamplePattern → ℝ := fun
      | .void => 1
      | .small => -1
      | _ => 0
    let S₀ : Finset ExamplePattern :=
      Finset.univ.filter (fun r : ExamplePattern ↦ visionDist.weights r = 0)
    ¬ IsDetermined visionDist ∧
      normalizeOn y S₀ ≠ 0 ∧
      (∀ r ∈ activeSupport visionDist, normalizeOn y S₀ r = 0) ∧
      ∀ a : ℝ, (∀ r ∈ S₀, 0 ≤ visionDist.weights r + a * normalizeOn y S₀ r) → a ≤ 0 := by
  let y : ExamplePattern → ℝ := fun
    | .void => 1
    | .small => -1
    | _ => 0
  let S₀ : Finset ExamplePattern :=
    Finset.univ.filter (fun r : ExamplePattern ↦ visionDist.weights r = 0)
  change ¬ IsDetermined visionDist ∧
    normalizeOn y S₀ ≠ 0 ∧
    (∀ r ∈ activeSupport visionDist, normalizeOn y S₀ r = 0) ∧
    ∀ a : ℝ, (∀ r ∈ S₀, 0 ≤ visionDist.weights r + a * normalizeOn y S₀ r) → a ≤ 0
  have hnot_det : ¬ IsDetermined visionDist := by
    rw [isDetermined_iff]
    rintro ⟨r, hr1, _⟩
    cases r <;> norm_num at hr1
  have hS₀ : S₀ = {.void, .small, .big} := by
    ext r
    cases r <;> simp [S₀]
  have hsum : ∑ s ∈ S₀, y s = 0 := by
    rw [hS₀]
    simp [y]
  have hsmall : normalizeOn y S₀ .small = -1 := by
    rw [normalizeOn_of_mem y (by rw [hS₀]; simp), hsum]
    norm_num [y]
  refine ⟨hnot_det,
    fun h0 ↦ by linarith [show normalizeOn y S₀ .small = 0 from congr_fun h0 .small],
    fun r hr ↦ normalizeOn_of_notMem y
      (fun hr0 ↦ (mem_activeSupport.mp hr).ne' (Finset.mem_filter.mp hr0).2),
    fun a ha ↦ ?_⟩
  have hstep := ha .small (by rw [hS₀]; simp)
  have hxsmall : visionDist.weights .small = 0 := by simp
  rw [hxsmall, hsmall] at hstep
  linarith

/-- On any interior distribution such as the uniform barycenter on `Fin 3`, the zero-weight set
`{r | x.weights r = 0}` is empty. -/
theorem zeroSupport_barycenter_fin3_eq_empty :
    Finset.univ.filter
      (fun r : Fin 3 ↦ (StdSimplex.barycenter (K := ℝ) (M := Fin 3)).weights r = 0) = ∅ := by
  ext r
  simp [StdSimplex.weights_barycenter_apply]

/-! ### 2. Noise non-vacuity and joint termination witness -/

/-- Every finite scenario space with at least two scenarios admits a zero-sum, everywhere-nonzero,
injective perturbation vector `ε`. -/
theorem exists_zero_sum_nonzero_injective_noise {Ω : Type*} [Fintype Ω] [Nontrivial Ω] :
    ∃ ε : Ω → ℝ, (∑ r : Ω, ε r = 0) ∧ (∀ r : Ω, ε r ≠ 0) ∧ Function.Injective ε := by
  classical
  let e : Ω ≃ Fin (Fintype.card Ω) := Fintype.equivFin Ω
  obtain ⟨r₀, r₁, hr₀₁⟩ := exists_pair_ne Ω
  let posVal : Ω → ℝ := fun s ↦ ((e s : ℕ) : ℝ) + 1
  let ε : Ω → ℝ := fun r ↦
    if r = r₀ then -∑ s ∈ Finset.univ.erase r₀, posVal s else posVal r
  have hpos : ∀ s : Ω, 1 ≤ posVal s := fun s ↦ by
    dsimp [posVal]; linarith [Nat.cast_nonneg (α := ℝ) (e s : ℕ)]
  have hsum_ge : 1 ≤ ∑ s ∈ Finset.univ.erase r₀, posVal s :=
    (hpos r₁).trans (Finset.single_le_sum (fun s _ ↦ by linarith [hpos s])
      (Finset.mem_erase.mpr ⟨hr₀₁.symm, Finset.mem_univ r₁⟩))
  refine ⟨ε, ?_, fun r ↦ by dsimp [ε]; split_ifs <;> linarith [hpos r, hsum_ge], fun a b hab ↦ ?_⟩
  · have herase : ∑ s ∈ Finset.univ.erase r₀, ε s = ∑ s ∈ Finset.univ.erase r₀, posVal s :=
      Finset.sum_congr rfl fun s hs ↦ by simp [ε, Finset.ne_of_mem_erase hs]
    have hr₀_val : ε r₀ = -∑ s ∈ Finset.univ.erase r₀, posVal s := by simp [ε]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀), hr₀_val, herase, neg_add_cancel]
  · by_cases ha : a = r₀ <;> by_cases hb : b = r₀
    · rw [ha, hb]
    · simp only [ε, ha, hb, ↓reduceIte] at hab; linarith [hpos b, hsum_ge]
    · simp only [ε, ha, hb, ↓reduceIte] at hab; linarith [hpos a, hsum_ge]
    · simp only [ε, ha, hb, ↓reduceIte, posVal] at hab
      have hcast : ((e a : ℕ) : ℝ) = ((e b : ℕ) : ℝ) := by linarith
      exact e.injective (Fin.ext (Nat.cast_injective hcast))

/-- Joint non-degenerate witness on `Fin 2` simultaneously satisfying all standing hypotheses of
`s2cIter_terminates_of_nonstationary` and `s2cTiebreakIter_terminates` on a non-determined
distribution `x` with `shannonWeights`, `ρ = -1 < 0`, and zero-sum everywhere-nonzero injective
noise `ε`. -/
theorem exists_nondegenerate_s2c_termination_witness :
    ∃ (ε : Fin 2 → ℝ) (ρ : ℝ) (x : StdSimplex ℝ (Fin 2)),
      (∀ S : Finset (Fin 2), 0 ≤ shannonWeights S) ∧
      shannonWeights ({0} : Finset (Fin 2)) ≠ 0 ∧
      ρ < 0 ∧
      (∑ r : Fin 2, ε r = 0) ∧
      (∀ r : Fin 2, ε r ≠ 0) ∧
      Function.Injective ε ∧
      ¬ IsDetermined x ∧
      (∀ k : ℕ, ¬ IsDetermined (s2cIter shannonWeights ε ρ x k) →
        normalizeOn (s2cGrad shannonWeights ε (s2cIter shannonWeights ε ρ x k))
          (activeSupport (s2cIter shannonWeights ε ρ x k)) ≠ 0) ∧
      (∃ K : ℕ, ∃ r : Fin 2, ∀ k ≥ K,
        s2cIter shannonWeights ε ρ x k = StdSimplex.single r) ∧
      (∃ K : ℕ, ∃ r : Fin 2, ∀ k ≥ K,
        s2cTiebreakIter shannonWeights ε ρ x k = StdSimplex.single r) := by
  let ε : Fin 2 → ℝ := ![-(1 / 4 : ℝ), 1 / 4]
  let ρ : ℝ := -1
  let x : StdSimplex ℝ (Fin 2) := StdSimplex.barycenter (K := ℝ) (M := Fin 2)
  have hx_w : ∀ r : Fin 2, x.weights r = 1 / 2 := fun r ↦ by
    simp [x, StdSimplex.weights_barycenter_apply]
  have hx_not_det : ¬ IsDetermined x := by
    rw [isDetermined_iff]
    rintro ⟨r, hr1, _⟩
    linarith [hx_w r]
  have hε_sum : ∑ r : Fin 2, ε r = 0 := by rw [Fin.sum_univ_two]; simp [ε]
  have hε_ne : ∀ r : Fin 2, ε r ≠ 0 := fun r ↦ by fin_cases r <;> simp [ε]
  have hε_inj : Function.Injective ε := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [ε] at hab ⊢ <;> norm_num at hab
  have hx_supp : activeSupport x = Finset.univ := by
    ext r
    simp [mem_activeSupport, hx_w r]
  have hnorm_ε : normalizeOn ε Finset.univ = ε := by
    ext r
    rw [normalizeOn_of_mem ε (Finset.mem_univ r), hε_sum, zero_div, sub_zero]
  have hnorm_ε_ne : normalizeOn ε (activeSupport x) ≠ 0 := by
    rw [hx_supp, hnorm_ε]
    exact fun hz ↦ hε_ne 0 (congr_fun hz 0)
  have hx_keep :
      ∀ r ∈ activeSupport x, 0 ≤ x.weights r + 1 * normalizeOn ε (activeSupport x) r := by
    intro r _
    rw [hx_supp, hnorm_ε, one_mul, hx_w r]
    fin_cases r <;> simp [ε] <;> norm_num
  have hx_max : maxStepFraction x ε = 1 :=
    le_antisymm (maxStepFraction_le_one x ε)
      (le_maxStepFraction_of_step_nonneg hnorm_ε_ne le_rfl hx_keep)
  let x0 : StdSimplex ℝ (Fin 2) := s2cIter shannonWeights ε ρ x 0
  have hx0_eq : x0 = stepSimplex x ε 1 zero_le_one
      (step_nonneg_of_le_maxStepFraction ⟨zero_le_one, hx_max.symm.le⟩) :=
    modifyDist_of_maxStepFraction_eq_one hnorm_ε_ne hx_max
  have hx0_w0 : x0.weights 0 = 1 / 4 := by
    rw [hx0_eq, stepSimplex_weights_apply, hx_supp, hnorm_ε, one_mul, hx_w 0]
    simp [ε]; norm_num
  have hx0_w1 : x0.weights 1 = 3 / 4 := by
    rw [hx0_eq, stepSimplex_weights_apply, hx_supp, hnorm_ε, one_mul, hx_w 1]
    simp [ε]; norm_num
  have hx0_supp : activeSupport x0 = Finset.univ := by
    ext r; fin_cases r <;> simp [mem_activeSupport, hx0_w0, hx0_w1]
  have hnorm0_val :
      normalizeOn (s2cGrad shannonWeights ε x0) Finset.univ 0 =
        (1 / 2 : ℝ) * Real.logb 2 3 - 1 / 4 := by
    rw [normalizeOn_of_mem _ (Finset.mem_univ 0), Fin.sum_univ_two]
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, s2cGrad_apply,
      weightedEntropyGrad_shannonWeights, hx0_w0, hx0_w1]
    simp only [ε, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hlog3 : Real.logb 2 (1 / (1 / 4 : ℝ)) - Real.logb 2 (1 / (3 / 4 : ℝ)) =
        Real.logb 2 3 := by
      have h1 : (1 / (1 / 4 : ℝ)) = 4 := by norm_num
      have h2 : (1 / (3 / 4 : ℝ)) = 4 / 3 := by norm_num
      rw [h1, h2, ← Real.logb_div (by norm_num) (by norm_num)]
      norm_num
    linarith
  have hlog2_3_gt_one : 1 < Real.logb 2 3 := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_lt_logb one_lt_two zero_lt_two (by norm_num)
  have hnorm0_gt : 1 / 4 < normalizeOn (s2cGrad shannonWeights ε x0) Finset.univ 0 := by linarith
  have hnorm0_ne : normalizeOn (s2cGrad shannonWeights ε x0) (activeSupport x0) ≠ 0 := by
    rw [hx0_supp]
    intro hz
    have hz0 : normalizeOn (s2cGrad shannonWeights ε x0) Finset.univ 0 = 0 := congr_fun hz 0
    linarith
  let y0 : Fin 2 → ℝ := ρ • s2cGrad shannonWeights ε x0
  have hy0_0 : normalizeOn y0 Finset.univ 0 < -(1 / 4 : ℝ) := by
    dsimp [y0, ρ]; rw [normalizeOn_smul, Pi.smul_apply, smul_eq_mul]; linarith
  have hy0_sum : normalizeOn y0 Finset.univ 0 + normalizeOn y0 Finset.univ 1 = 0 := by
    have h0 := sum_univ_normalizeOn_eq_zero y0 Finset.univ; rwa [Fin.sum_univ_two] at h0
  have hy0_1 : 0 < normalizeOn y0 Finset.univ 1 := by linarith
  have hm0_lt : maxStepFraction x0 y0 < 1 := by
    have hle : maxStepFraction x0 y0 ≤ x0.weights 0 / (-normalizeOn y0 Finset.univ 0) := by
      have hm_keep := step_nonneg_of_le_maxStepFraction
        ⟨(maxStepFraction_pos x0 y0).le, le_rfl⟩ 0 (by simp [hx0_supp])
      rw [hx0_supp] at hm_keep
      rw [le_div_iff₀ (by linarith)]; linarith
    exact lt_of_le_of_lt hle (by rw [div_lt_one (by linarith), hx0_w0]; linarith)
  have hx1_eq : s2cIter shannonWeights ε ρ x 1 = StdSimplex.single 1 := by
    rw [s2cIter_succ]
    change modifyDist x0 y0 = StdSimplex.single 1
    rw [modifyDist_of_maxStepFraction_lt_one hm0_lt]
    let z' := stepSimplex x0 y0 (maxStepFraction x0 y0) (maxStepFraction_pos x0 y0).le
      (step_nonneg_of_le_maxStepFraction ⟨(maxStepFraction_pos x0 y0).le, le_rfl⟩)
    obtain ⟨r, _, hr0⟩ := exists_mem_activeSupport_step_eq_zero_of_lt_one hm0_lt
    rw [hx0_supp] at hr0
    have hr_eq_0 : r = 0 := by
      fin_cases r
      · rfl
      · dsimp at hr0; rw [hx0_w1] at hr0; have := maxStepFraction_pos x0 y0; nlinarith
    subst hr_eq_0
    have hz'0 : z'.weights 0 = 0 := by
      dsimp [z']; rw [stepSimplex_weights_apply, hx0_supp]; exact hr0
    have hz'1 : z'.weights 1 = 1 := by
      have htot := z'.total_of_fintype; rw [Fin.sum_univ_two, hz'0, zero_add] at htot; exact htot
    have hz'_single : z' = StdSimplex.single 1 := by
      ext s; fin_cases s <;> simp [hz'0, hz'1]
    change modifyDist z' _ = StdSimplex.single 1
    rw [hz'_single, modifyDist_single]
  have hk_ge_1 : ∀ k ≥ 1, s2cIter shannonWeights ε ρ x k = StdSimplex.single 1 := by
    intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk
    induction m with
    | zero => simpa using hx1_eq
    | succ m ihm => rw [Nat.add_succ, s2cIter_succ, ihm, modifyDist_single]
  have hnonstat : ∀ k : ℕ, ¬ IsDetermined (s2cIter shannonWeights ε ρ x k) →
      normalizeOn (s2cGrad shannonWeights ε (s2cIter shannonWeights ε ρ x k))
        (activeSupport (s2cIter shannonWeights ε ρ x k)) ≠ 0 := by
    intro k hndet
    cases k with
    | zero => exact hnorm0_ne
    | succ k => exact (hndet (by rw [hk_ge_1 (k + 1) (Nat.le_add_left 1 k)]; simp)).elim
  have hρ_neg : ρ < 0 := by dsimp [ρ]; norm_num
  refine ⟨ε, ρ, x, shannonWeights_nonneg, by simp, hρ_neg,
    hε_sum, hε_ne, hε_inj, hx_not_det, hnonstat,
    s2cIter_terminates_of_nonstationary shannonWeights_nonneg hρ_neg x hnonstat,
    s2cTiebreakIter_terminates shannonWeights_nonneg hε_inj hρ_neg x⟩

/-! ### 3. Two-state convergence, unstable balance point, and stationary equilibrium -/

private lemma fin2_weights_add_eq_one {i j : Fin 2} (hij : i ≠ j)
    (z : StdSimplex ℝ (Fin 2)) : z.weights i + z.weights j = 1 := by
  have htot := z.total_of_fintype
  rw [Fin.sum_univ_two] at htot
  fin_cases i <;> fin_cases j <;> simp_all [add_comm]

private lemma normalizeOn_shannonWeights_fin2_pair {i j : Fin 2} (hij : i ≠ j)
    (z : StdSimplex ℝ (Fin 2)) (hi : 0 < z.weights i) (hj : 0 < z.weights j) :
    normalizeOn (weightedEntropyGrad shannonWeights z) Finset.univ i =
      (1 / 2 : ℝ) * Real.logb 2 (z.weights j / z.weights i) := by
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact normalizeOn_shannonWeights_fin2_zero z hi hj
  · exact normalizeOn_shannonWeights_fin2_one z hj hi
  · exact (hij rfl).elim

private lemma s2cIter_fin2_converges_of_lt {i j : Fin 2} (hij : i ≠ j)
    {x : StdSimplex ℝ (Fin 2)} {ρ : ℝ} (hρ : ρ < 0) (hx : x.weights i < 1 / 2) :
    ∃ K : ℕ, ∀ k ≥ K, s2cIter shannonWeights 0 ρ x k = StdSimplex.single j := by
  let seq := s2cIter shannonWeights 0 ρ x
  have hg0 : ∀ z : StdSimplex ℝ (Fin 2),
      s2cGrad shannonWeights 0 z = weightedEntropyGrad shannonWeights z := by
    intro z; ext r; simp
  have hsingle_of_zero : ∀ z : StdSimplex ℝ (Fin 2),
      z.weights i = 0 → z = StdSimplex.single j := by
    intro z hzi
    have hzj : z.weights j = 1 := by linarith [fin2_weights_add_eq_one hij z]
    ext r
    fin_cases i <;> fin_cases j <;> fin_cases r <;> simp_all
  have hsupp_of_pos : ∀ z : StdSimplex ℝ (Fin 2),
      0 < z.weights i → 0 < z.weights j → activeSupport z = Finset.univ := fun z hi hj ↦ by
    ext r; simp only [mem_activeSupport, Finset.mem_univ, iff_true]
    fin_cases i <;> fin_cases j <;> fin_cases r <;> simp_all
  have hinv : ∀ k : ℕ, (seq k).weights i < 1 / 2 := by
    intro k
    induction k with
    | zero => simpa [seq] using hx
    | succ k ih =>
      change (modifyDist (seq k) (ρ • s2cGrad shannonWeights 0 (seq k))).weights i < 1 / 2
      rcases eq_or_lt_of_le ((seq k).weights_nonneg i) with hi0 | hi_pos
      · rw [hsingle_of_zero (seq k) hi0.symm, modifyDist_single, StdSimplex.weights_single,
          Finsupp.single_apply, ite_eq_right_iff.mpr fun hji ↦ (hij hji.symm).elim]
        norm_num
      · have hj_gt : 1 / 2 < (seq k).weights j := by linarith [fin2_weights_add_eq_one hij (seq k)]
        have hj_pos : 0 < (seq k).weights j := by linarith
        have hsupp_univ := hsupp_of_pos (seq k) hi_pos hj_pos
        let y := ρ • s2cGrad shannonWeights 0 (seq k)
        have hlog_pos : 0 < Real.logb 2 ((seq k).weights j / (seq k).weights i) :=
          Real.logb_pos one_lt_two ((one_lt_div hi_pos).mpr (by linarith))
        have hy_i : normalizeOn y Finset.univ i < 0 := by
          dsimp [y]
          rw [hg0, normalizeOn_smul, Pi.smul_apply, smul_eq_mul,
            normalizeOn_shannonWeights_fin2_pair hij (seq k) hi_pos hj_pos]
          nlinarith
        have hy_sum : normalizeOn y Finset.univ i + normalizeOn y Finset.univ j = 0 := by
          have h0 := sum_univ_normalizeOn_eq_zero y Finset.univ
          rw [Fin.sum_univ_two] at h0
          fin_cases i <;> fin_cases j <;> simp_all [add_comm]
        have hy_j : 0 < normalizeOn y Finset.univ j := by linarith
        have hy_ne : normalizeOn y (activeSupport (seq k)) ≠ 0 := by
          rw [hsupp_univ]; intro hz; linarith [show normalizeOn y Finset.univ i =
            0 from congr_fun hz i]
        rcases lt_or_eq_of_le (maxStepFraction_le_one (seq k) y) with hlt | heq
        · rw [modifyDist_of_maxStepFraction_lt_one hlt]
          let x' := stepSimplex (seq k) y (maxStepFraction (seq k) y)
            (maxStepFraction_pos (seq k) y).le
            (step_nonneg_of_le_maxStepFraction ⟨(maxStepFraction_pos (seq k) y).le, le_rfl⟩)
          obtain ⟨r, _, hr0⟩ := exists_mem_activeSupport_step_eq_zero_of_lt_one hlt
          rw [hsupp_univ] at hr0
          have hri : r = i := by
            by_contra hrne
            have hrj : r = j := by fin_cases i <;> fin_cases j <;> fin_cases r <;> simp_all
            subst hrj; have := maxStepFraction_pos (seq k) y; nlinarith
          subst hri
          have hx'_i : x'.weights r = 0 := by
            dsimp [x']; rw [stepSimplex_weights_apply, hsupp_univ]; exact hr0
          change (modifyDist x' _).weights r < 1 / 2
          rw [hsingle_of_zero x' hx'_i, modifyDist_single, StdSimplex.weights_single,
            Finsupp.single_apply, ite_eq_right_iff.mpr fun hjr ↦ (hij hjr.symm).elim]
          norm_num
        · rw [modifyDist_of_maxStepFraction_eq_one hy_ne heq, stepSimplex_weights_apply,
            one_mul, hsupp_univ]
          linarith
  have hnonstat : ∀ k, ¬ IsDetermined (seq k) →
      normalizeOn (s2cGrad shannonWeights 0 (seq k)) (activeSupport (seq k)) ≠ 0 := by
    intro k hndet
    have hi_ne : (seq k).weights i ≠ 0 := fun hi0 ↦
      hndet (by rw [hsingle_of_zero (seq k) hi0]; exact isDetermined_single j)
    have hi_pos : 0 < (seq k).weights i := lt_of_le_of_ne ((seq k).weights_nonneg i) hi_ne.symm
    have hj_gt : 1 / 2 < (seq k).weights j := by
      linarith [fin2_weights_add_eq_one hij (seq k), hinv k]
    have hj_pos : 0 < (seq k).weights j := by linarith
    rw [hg0, hsupp_of_pos (seq k) hi_pos hj_pos]
    intro hz
    have hzi : normalizeOn (weightedEntropyGrad shannonWeights (seq k)) Finset.univ i = 0 :=
      congr_fun hz i
    rw [normalizeOn_shannonWeights_fin2_pair hij (seq k) hi_pos hj_pos] at hzi
    have hlog_pos : 0 < Real.logb 2 ((seq k).weights j / (seq k).weights i) :=
      Real.logb_pos one_lt_two ((one_lt_div hi_pos).mpr (by linarith [hinv k]))
    linarith
  obtain ⟨K, r, hK⟩ := s2cIter_terminates_of_nonstationary shannonWeights_nonneg hρ x hnonstat
  have hrj : r = j := by
    by_contra hrne
    have hri : r = i := by fin_cases i <;> fin_cases j <;> fin_cases r <;> simp_all
    subst hri
    have hK_eq : (seq K).weights r = 1 := by dsimp [seq]; rw [hK K le_rfl]; simp
    linarith [hinv K]
  subst hrj
  exact ⟨K, hK⟩

/-- Two-state analytical convergence: when `x.weights 0 < 1 / 2` and `ρ < 0`, unperturbed Shannon
gradient descent terminates at `StdSimplex.single 1`. -/
theorem s2cIter_fin2_converges_single_one {x : StdSimplex ℝ (Fin 2)} {ρ : ℝ}
    (hρ : ρ < 0) (hx : x.weights 0 < 1 / 2) :
    ∃ K : ℕ, ∀ k ≥ K, s2cIter shannonWeights 0 ρ x k = StdSimplex.single 1 :=
  s2cIter_fin2_converges_of_lt (by decide) hρ hx

/-- Two-state analytical convergence: when `1 / 2 < x.weights 0` and `ρ < 0`, unperturbed Shannon
gradient descent terminates at `StdSimplex.single 0`. -/
theorem s2cIter_fin2_converges_single_zero {x : StdSimplex ℝ (Fin 2)} {ρ : ℝ}
    (hρ : ρ < 0) (hx : 1 / 2 < x.weights 0) :
    ∃ K : ℕ, ∀ k ≥ K, s2cIter shannonWeights 0 ρ x k = StdSimplex.single 0 := by
  have hx1 : x.weights 1 < 1 / 2 := by
    linarith [fin2_weights_add_eq_one (show (0 : Fin 2) ≠ 1 by decide) x]
  exact s2cIter_fin2_converges_of_lt (by decide) hρ hx1

/-- Unstable balanced equilibrium at $a = 1 / 2$ (`main.tex:137, 186`): without symmetry-breaking
noise ($\varepsilon = 0$), the uniform two-state barycenter $(1 / 2, 1 / 2)$ is a stationary fixed
point of `s2cIter` for every step speed `ρ` and iteration `k`, and is never determined. -/
theorem s2cIter_fin2_barycenter_stationary (ρ : ℝ) (k : ℕ) :
    s2cIter shannonWeights 0 ρ (StdSimplex.barycenter (K := ℝ) (M := Fin 2)) k =
      StdSimplex.barycenter ∧
      ¬ IsDetermined (StdSimplex.barycenter (K := ℝ) (M := Fin 2)) := by
  let b : StdSimplex ℝ (Fin 2) := StdSimplex.barycenter (K := ℝ) (M := Fin 2)
  have hb_w : ∀ r : Fin 2, b.weights r = 1 / 2 := fun r ↦ by
    simp [b, StdSimplex.weights_barycenter_apply]
  have hb0 : 0 < b.weights 0 := by linarith [hb_w 0]
  have hb1 : 0 < b.weights 1 := by linarith [hb_w 1]
  have hb_supp : activeSupport b = Finset.univ := by
    ext r
    simp [mem_activeSupport, hb_w r]
  have hnorm_b : normalizeOn (weightedEntropyGrad shannonWeights b) (activeSupport b) = 0 := by
    rw [hb_supp]
    ext r
    fin_cases r <;> dsimp
    · rw [normalizeOn_shannonWeights_fin2_zero b hb0 hb1, hb_w 0, hb_w 1]; simp
    · rw [normalizeOn_shannonWeights_fin2_one b hb0 hb1, hb_w 0, hb_w 1]; simp
  have hstep_b : modifyDist b (ρ • s2cGrad shannonWeights 0 b) = b := by
    apply modifyDist_of_normalizeOn_eq_zero
    have hg0 : s2cGrad shannonWeights 0 b = weightedEntropyGrad shannonWeights b := by ext r; simp
    rw [hg0, normalizeOn_smul, hnorm_b, smul_zero]
  have hiter_b : ∀ n : ℕ, s2cIter shannonWeights 0 ρ b n = b := fun n ↦ by
    induction n with
    | zero => simp [b]
    | succ n ih => rw [s2cIter_succ, ih, hstep_b]
  exact ⟨hiter_b k, fun hdet ↦ by obtain ⟨r, hr1, _⟩ := hdet; linarith [hb_w r]⟩

/-- Counterexample showing that for any fixed nonzero zero-sum linear noise vector `ε = ![δ, -δ]`
with `δ ∈ (0, 1 / 4)` on `Fin 2`, there exists a strictly positive initial distribution `x` from
which `s2cIter shannonWeights ε ρ x` stays forever at an interior stationary equilibrium and never
reaches a determined distribution for any `ρ < 0`. -/
theorem exists_stationary_nonDetermined_s2cIter {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    let ε : Fin 2 → ℝ := ![δ, -δ]
    (∑ r : Fin 2, ε r = 0) ∧ (∀ r : Fin 2, ε r ≠ 0) ∧ Function.Injective ε ∧
      (∃ S : Finset (Fin 2), 0 < shannonWeights S) ∧
      ∃ x : StdSimplex ℝ (Fin 2), 0 < x.weights 0 ∧ 0 < x.weights 1 ∧
        ∀ ρ < 0, ∀ k : ℕ, ¬ IsDetermined (s2cIter shannonWeights ε ρ x k) := by
  obtain ⟨hδ0, hδ1⟩ := hδ
  let ε : Fin 2 → ℝ := ![δ, -δ]
  change (∑ r : Fin 2, ε r = 0) ∧ (∀ r : Fin 2, ε r ≠ 0) ∧ Function.Injective ε ∧
    (∃ S : Finset (Fin 2), 0 < shannonWeights S) ∧
    ∃ x : StdSimplex ℝ (Fin 2), 0 < x.weights 0 ∧ 0 < x.weights 1 ∧
      ∀ ρ < 0, ∀ k : ℕ, ¬ IsDetermined (s2cIter shannonWeights ε ρ x k)
  have hε_sum : ∑ r : Fin 2, ε r = 0 := by rw [Fin.sum_univ_two]; simp [ε]
  have hε_ne : ∀ r : Fin 2, ε r ≠ 0 := fun r ↦ by fin_cases r <;> simp [ε] <;> linarith
  have hε_inj : Function.Injective ε := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [ε] at hab ⊢ <;> linarith
  let q : ℝ := (2 : ℝ) ^ (2 * δ)
  have hq_gt_one : 1 < q := Real.one_lt_rpow one_lt_two (by linarith)
  have hq_lt_two : q < 2 :=
    (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (show 2 * δ < 1 by linarith)).trans_eq
      (Real.rpow_one 2)
  have hq_pos : 0 < q := by linarith
  have h1pq_pos : 0 < 1 + q := by linarith
  let pstar : ℝ := q / (1 + q)
  have hpstar_gt_half : 1 / 2 < pstar := by
    dsimp [pstar]; rw [div_lt_div_iff₀ zero_lt_two h1pq_pos]; linarith
  have hpstar_lt_one : pstar < 1 := by dsimp [pstar]; rw [div_lt_one h1pq_pos]; linarith
  have h1mpstar_eq : 1 - pstar = 1 / (1 + q) := by
    dsimp [pstar]; field_simp [h1pq_pos.ne']; ring
  have h1mpstar_pos : 0 < 1 - pstar := by linarith
  let p0 : ℝ := pstar - δ
  let p1 : ℝ := (1 - pstar) + δ
  have hp0_pos : 0 < p0 := by linarith
  have hp1_pos : 0 < p1 := by linarith
  let x : StdSimplex ℝ (Fin 2) := mkSimplex ![p0, p1]
    (fun r ↦ by fin_cases r <;> simp <;> linarith)
    (by rw [Fin.sum_univ_two]; simp [p0, p1])
  let xstar : StdSimplex ℝ (Fin 2) := mkSimplex ![pstar, 1 - pstar]
    (fun r ↦ by fin_cases r <;> simp <;> linarith)
    (by rw [Fin.sum_univ_two]; simp)
  have hx_supp : activeSupport x = Finset.univ := by
    ext r; fin_cases r <;> simp [x, hp0_pos, hp1_pos]
  have hxstar_supp : activeSupport xstar = Finset.univ := by
    ext r; fin_cases r <;> simp [xstar, show 0 < pstar by linarith, h1mpstar_pos]
  have hnorm_ε : normalizeOn ε Finset.univ = ε := by
    ext r; rw [normalizeOn_of_mem ε (Finset.mem_univ r), hε_sum, zero_div, sub_zero]
  have hnorm_ε_ne : normalizeOn ε (activeSupport x) ≠ 0 := by
    rw [hx_supp, hnorm_ε]; exact fun hz ↦ hε_ne 0 (congr_fun hz 0)
  have hx_keep :
      ∀ r ∈ activeSupport x, 0 ≤ x.weights r + 1 * normalizeOn ε (activeSupport x) r := by
    intro r _; rw [hx_supp, hnorm_ε, one_mul]; fin_cases r <;> simp [x, ε, p0, p1] <;> linarith
  have hx_max : maxStepFraction x ε = 1 :=
    le_antisymm (maxStepFraction_le_one x ε)
      (le_maxStepFraction_of_step_nonneg hnorm_ε_ne le_rfl hx_keep)
  have hmod_x_ε : modifyDist x ε = xstar := by
    rw [modifyDist_of_maxStepFraction_eq_one hnorm_ε_ne hx_max]
    ext r; rw [stepSimplex_weights_apply, hx_supp, hnorm_ε, one_mul]
    fin_cases r <;> simp [x, xstar, ε, p0, p1]
  have hlogb_q : Real.logb 2 q = 2 * δ := by
    dsimp [q]
    rw [← Real.log_div_log, Real.log_rpow zero_lt_two,
      mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
  have hgrad_eq : s2cGrad shannonWeights ε xstar 0 = s2cGrad shannonWeights ε xstar 1 := by
    simp only [s2cGrad_apply, weightedEntropyGrad_shannonWeights]
    have hx0 : xstar.weights 0 = pstar := by simp [xstar]
    have hx1 : xstar.weights 1 = 1 - pstar := by simp [xstar]
    have hinv0 : 1 / pstar = (1 + q) / q := by
      dsimp [pstar]; field_simp [hq_pos.ne', h1pq_pos.ne']
    have hinv1 : 1 / (1 - pstar) = 1 + q := by rw [h1mpstar_eq, one_div_one_div]
    rw [hx0, hx1, hinv0, hinv1, Real.logb_div h1pq_pos.ne' hq_pos.ne', hlogb_q]
    simp [ε]; ring
  have hstat_xstar : normalizeOn (s2cGrad shannonWeights ε xstar) (activeSupport xstar) = 0 := by
    rw [hxstar_supp]
    ext r
    simp only [Pi.zero_apply]
    rw [normalizeOn_of_mem _ (Finset.mem_univ r), Fin.sum_univ_two]
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
    simp only [s2cGrad_apply] at hgrad_eq ⊢
    fin_cases r <;> dsimp <;> linarith [hgrad_eq]
  have hiter_eq : ∀ (ρ : ℝ) (k : ℕ), s2cIter shannonWeights ε ρ x k = xstar := by
    intro ρ k
    induction k with
    | zero => exact hmod_x_ε
    | succ k ih =>
      rw [s2cIter_succ, ih]
      apply modifyDist_of_normalizeOn_eq_zero
      rw [normalizeOn_smul, hstat_xstar, smul_zero]
  have hnot_det_xstar : ¬ IsDetermined xstar := by
    rw [isDetermined_iff]
    rintro ⟨r, hr1, _⟩
    fin_cases r
    · simp only [Fin.zero_eta, mkSimplex_weights_apply, Matrix.cons_val_zero, xstar] at hr1
      linarith
    · simp only [Fin.mk_one, mkSimplex_weights_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero, xstar] at hr1
      linarith
  refine ⟨hε_sum, hε_ne, hε_inj, ⟨{0}, by simp⟩, x, by simp [x, hp0_pos],
    by simp [x, hp1_pos], fun ρ _ k ↦ ?_⟩
  rw [hiter_eq ρ k]
  exact hnot_det_xstar

end Papers.arxiv_2510_06297
