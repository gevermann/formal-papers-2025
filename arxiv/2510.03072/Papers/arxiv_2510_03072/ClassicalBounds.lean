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
public import Papers.arxiv_2510_03072.Defs

/-!
# Classical Performance Estimates and Adversarial Quadratic Degradation

Classical noiseless performance bounds, optimality of the constant step-size vector
`h_k^⋆ = R / (L √(N + 1))`, equivalence of the classical constant-step averaging schedule and
Zamani–Glineur last-iterate schedule on the noiseless conic profile `α_k^⋆`, and the explicit
adversarial quadratic lower bound demonstrating that classical constant-step subgradient descent
degrades to `Ω(γ^2 R / (L √(N + 1)))` under `L2` error budget `γ`.

## Main declarations

- `Papers.arxiv_2510_03072.classicalEstimate`,
  `Papers.arxiv_2510_03072.classical_bound_of_relaxed_proj`,
  `Papers.arxiv_2510_03072.classical_subgrad_bound`,
  `Papers.arxiv_2510_03072.classicalStepVec`,
  `Papers.arxiv_2510_03072.classicalSchedule`,
  `Papers.arxiv_2510_03072.classicalEstimate_classicalStepVec`,
  `Papers.arxiv_2510_03072.classicalEstimate_ge`,
  `Papers.arxiv_2510_03072.alphaNoiseless`,
  `Papers.arxiv_2510_03072.zamaniSchedule`,
  `Papers.arxiv_2510_03072.conicComb_classicalSchedule_eq_alphaNoiseless`,
  `Papers.arxiv_2510_03072.conicComb_zamaniSchedule_eq_alphaNoiseless`,
  `Papers.arxiv_2510_03072.exists_adversarial_quadratic_lower_bound`,
  `Papers.arxiv_2510_03072.gt_mul_of_classical_adversarial`.

## Source correspondence

Read against `nonsmooth.tex` (`arXiv:2510.03072v1`):
- Section 1;
- Section 2.1;
- Section 4.

## Formalization Notes

None.
-/

@[expose] public section

open Set BigOperators
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2510_03072

/-- Classical noiseless suboptimality upper bound
`E(h) = (R^2 + L^2 ∑_{k=0}^N h_k^2) / (2 ∑_{k=0}^N h_k)` for finite schedule `h`. -/
noncomputable def classicalEstimate {N : ℕ} (R L : ℝ) (h : Fin (N + 1) → ℝ) : ℝ :=
  (R ^ 2 + L ^ 2 * ∑ k : Fin (N + 1), h k ^ 2) / (2 * ∑ k : Fin (N + 1), h k)

/-- Definitional unfolding of `classicalEstimate`. -/
theorem classicalEstimate_def {N : ℕ} (R L : ℝ) (h : Fin (N + 1) → ℝ) :
    classicalEstimate R L h =
      (R ^ 2 + L ^ 2 * ∑ k : Fin (N + 1), h k ^ 2) / (2 * ∑ k : Fin (N + 1), h k) := rfl

section ClassicalVector

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Classical subgradient performance guarantee under the relaxed projection contraction
`‖x_{k+1} - x_⋆‖^2 ≤ ‖x_k - h_k • g_k - x_⋆‖^2` for `k < N` and weighted iterate averaging
`x_{N+1} = ∑_{k=0}^N (h_k / ∑ h_i) • x_k`. -/
theorem classical_bound_of_relaxed_proj {N : ℕ} {R L : ℝ} {x₀ : E} {f : E → ℝ}
    (hf : f ∈ problemClass R L x₀) {h : Fin (N + 1) → ℝ} (hh : ∀ k : Fin (N + 1), 0 ≤ h k)
    (hsum : 0 < ∑ k : Fin (N + 1), h k) {x g : Fin (N + 2) → E} (hx0 : x 0 = x₀)
    (hg : ∀ k : Fin (N + 1), g k.castSucc ∈ Optimization.hilbertSubdiff f (x k.castSucc))
    (hlast : x (Fin.last (N + 1)) =
      ∑ k : Fin (N + 1), (StepSchedule.ofFin h).avgWeight k • x k.castSucc)
    (hrel : ∀ xStar : E, IsMinOn f Set.univ xStar → ‖xStar - x₀‖ ≤ R →
      ∀ k : Fin N,
        ‖x k.succ.castSucc - xStar‖ ^ 2 ≤
          ‖x k.castSucc.castSucc - h k.castSucc • g k.castSucc.castSucc - xStar‖ ^ 2) :
    f (x (Fin.last (N + 1))) - minVal f ≤ classicalEstimate R L h := by
  obtain ⟨hconv, _, hb, xStar, hmin, hdist⟩ := hf
  rw [minVal_eq_of_isMinOn hmin, classicalEstimate_def]
  have hstep_ineq : ∀ k : Fin (N + 1),
      2 * h k * (f (x k.castSucc) - f xStar) ≤
        ‖x k.castSucc - xStar‖ ^ 2 - ‖x k.castSucc - h k • g k.castSucc - xStar‖ ^ 2 +
          h k ^ 2 * L ^ 2 := by
    intro k
    have hsub := Optimization.mem_hilbertSubdiff_iff.mp (hg k) xStar
    have hgn_sq : ‖g k.castSucc‖ ^ 2 ≤ L ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (g k.castSucc), hb (x k.castSucc) (mem_univ _) _ (hg k)])
        (hb (x k.castSucc) (mem_univ _) _ (hg k))
    have hexp : ‖x k.castSucc - h k • g k.castSucc - xStar‖ ^ 2 =
        ‖x k.castSucc - xStar‖ ^ 2 - 2 * h k * ⟪g k.castSucc, x k.castSucc - xStar⟫_ℝ +
          h k ^ 2 * ‖g k.castSucc‖ ^ 2 := by
      rw [show x k.castSucc - h k • g k.castSucc - xStar =
          (x k.castSucc - xStar) - h k • g k.castSucc by abel,
        norm_sub_sq_real, real_inner_smul_right, real_inner_comm _ (g k.castSucc), norm_smul,
        Real.norm_of_nonneg (hh k), mul_pow]; ring
    have hflip : -⟪g k.castSucc, xStar - x k.castSucc⟫_ℝ =
        ⟪g k.castSucc, x k.castSucc - xStar⟫_ℝ := by rw [← inner_neg_right, neg_sub]
    have h2h : 0 ≤ 2 * h k := mul_nonneg (by norm_num) (hh k)
    have hmul := mul_le_mul_of_nonneg_left
      (show f (x k.castSucc) - f xStar ≤ ⟪g k.castSucc, x k.castSucc - xStar⟫_ℝ by linarith) h2h
    nlinarith [sq_nonneg (h k)]
  have htel : ∀ m : ℕ, ∀ u : Fin (m + 1) → ℝ,
      ∑ k : Fin m, (u k.castSucc - u k.succ) = u 0 - u (Fin.last m) := by
    intro m; induction m with
    | zero => simp
    | succ r ih =>
      intro u
      rw [Fin.sum_univ_castSucc]
      have hcongr : ∑ i : Fin r, (u i.castSucc.castSucc - u i.castSucc.succ) =
          ∑ i : Fin r, ((fun j : Fin (r + 1) ↦ u j.castSucc) i.castSucc -
            (fun j : Fin (r + 1) ↦ u j.castSucc) i.succ) :=
        Finset.sum_congr rfl fun i _ ↦ rfl
      rw [hcongr, ih (fun j ↦ u j.castSucc), Fin.castSucc_zero, Fin.succ_last]; ring
  have hsum_ineq : 2 * ∑ k : Fin (N + 1), h k * (f (x k.castSucc) - f xStar) ≤
      R ^ 2 + L ^ 2 * ∑ k : Fin (N + 1), h k ^ 2 := by
    rw [Finset.mul_sum, Fin.sum_univ_castSucc]
    have hprefix : ∑ k : Fin N, 2 * (h k.castSucc * (f (x k.castSucc.castSucc) - f xStar)) ≤
        (∑ k : Fin N, (‖x k.castSucc.castSucc - xStar‖ ^ 2 - ‖x k.succ.castSucc - xStar‖ ^ 2)) +
          ∑ k : Fin N, h k.castSucc ^ 2 * L ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ ↦ by linarith [hstep_ineq k.castSucc, hrel xStar hmin hdist k]
    rw [htel N (fun k : Fin (N + 1) ↦ ‖x k.castSucc - xStar‖ ^ 2)] at hprefix
    have hx0_sq : ‖x (0 : Fin (N + 1)).castSucc - xStar‖ ^ 2 ≤ R ^ 2 := by
      rw [Fin.castSucc_zero, hx0, norm_sub_rev]
      exact sq_le_sq' (by linarith [norm_nonneg (xStar - x₀)]) hdist
    have hsq_sum : (∑ k : Fin N, h k.castSucc ^ 2 * L ^ 2) + h (Fin.last N) ^ 2 * L ^ 2 =
        L ^ 2 * ∑ k : Fin (N + 1), h k ^ 2 := by
      rw [Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      · ring
    linarith [hstep_ineq (Fin.last N),
      sq_nonneg ‖x (Fin.last N).castSucc - h (Fin.last N) • g (Fin.last N).castSucc - xStar‖]
  have hvalid : (StepSchedule.ofFin h).IsValid := StepSchedule.isValid_ofFin_iff.mpr ⟨hh, hsum⟩
  have hjensen := hconv.map_sum_le (fun k _ ↦ StepSchedule.avgWeight_nonneg hvalid k)
    (StepSchedule.sum_avgWeight hvalid) (fun k _ ↦ mem_univ (x k.castSucc))
  rw [← hlast] at hjensen; simp only [StepSchedule.avgWeight_ofFin, smul_eq_mul] at hjensen
  have hmul_j := mul_le_mul_of_nonneg_left hjensen hsum.le
  rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ ↦
    show (∑ j, h j) * (h i / (∑ j, h j) * f (x i.castSucc)) = h i * f (x i.castSucc) by
      field_simp [hsum.ne']] at hmul_j
  have hgap : ∑ i : Fin (N + 1), h i * (f (x i.castSucc) - f xStar) =
      (∑ i : Fin (N + 1), h i * f (x i.castSucc)) - (∑ i : Fin (N + 1), h i) * f xStar := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [le_div_iff₀ (by positivity)]; linarith

/-- Classical noiseless suboptimality bound `f(x_{N+1}) - minVal f ≤ classicalEstimate R L h`
along any uncorrupted (`e = 0`) subgradient trajectory with finite schedule `h`. -/
theorem classical_subgrad_bound {N : ℕ} {R L : ℝ} {x₀ : E} {f : E → ℝ}
    (hf : f ∈ problemClass R L x₀) {h : Fin (N + 1) → ℝ} (hh : ∀ k : Fin (N + 1), 0 ≤ h k)
    (hsum : 0 < ∑ k : Fin (N + 1), h k) {x g : Fin (N + 2) → E}
    (htraj : IsAdversarialSubgradTraj f (StepSchedule.ofFin h) x₀ x g 0) :
    f (x (Fin.last (N + 1))) - minVal f ≤ classicalEstimate R L h := by
  refine classical_bound_of_relaxed_proj hf hh hsum htraj.1
    (fun k ↦ htraj.2.2.2 k.castSucc) htraj.2.2.1 (fun _ _ _ k ↦ ?_)
  have hstep := htraj.2.1 k
  simp only [StepSchedule.step_ofFin, Pi.zero_apply, add_zero] at hstep
  rw [hstep]

end ClassicalVector

/-- Optimal constant step-size vector `h_k^⋆ = R / (L √(N + 1))` for `k ∈ Fin (N + 1)`. -/
noncomputable def classicalStepVec (N : ℕ) (R L : ℝ) : Fin (N + 1) → ℝ :=
  fun _ ↦ R / (L * Real.sqrt (N + 1))

/-- Definitional unfolding of `classicalStepVec`. -/
theorem classicalStepVec_def (N : ℕ) (R L : ℝ) :
    classicalStepVec N R L = fun _ ↦ R / (L * Real.sqrt (N + 1)) := rfl

@[simp, grind =]
theorem classicalStepVec_apply (N : ℕ) (R L : ℝ) (k : Fin (N + 1)) :
    classicalStepVec N R L k = R / (L * Real.sqrt (N + 1)) := rfl

/-- Classical constant-step schedule with uniform averaging, defined as
`StepSchedule.ofFin (classicalStepVec N R L)`. -/
noncomputable def classicalSchedule (N : ℕ) (R L : ℝ) : StepSchedule N :=
  StepSchedule.ofFin (classicalStepVec N R L)

/-- Definitional unfolding of `classicalSchedule`. -/
theorem classicalSchedule_def (N : ℕ) (R L : ℝ) :
    classicalSchedule N R L = StepSchedule.ofFin (classicalStepVec N R L) := rfl

/-- Exact evaluation `classicalEstimate R L (classicalStepVec N R L) = R * L / √(N + 1)`
for `0 < R` and `0 < L`. -/
theorem classicalEstimate_classicalStepVec {N : ℕ} {R L : ℝ} (hR : 0 < R) (hL : 0 < L) :
    classicalEstimate R L (classicalStepVec N R L) = R * L / Real.sqrt (N + 1) := by
  rw [classicalEstimate_def]
  set M : ℝ := (N : ℝ) + 1
  have hM : 0 < M := by positivity
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have hcard : (Fintype.card (Fin (N + 1)) : ℝ) = M := by simp [M]
  simp only [classicalStepVec_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  field_simp [hR.ne', hL.ne', hM.ne', hsM.ne']
  rw [Real.sq_sqrt hM.le]; ring

/-- Global optimality of `R * L / √(N + 1)` as the minimum of `classicalEstimate R L h` over all
step-size vectors `h : Fin (N + 1) → ℝ` with `0 < ∑ k, h k`. -/
theorem classicalEstimate_ge {N : ℕ} {R L : ℝ} {h : Fin (N + 1) → ℝ}
    (hsum : 0 < ∑ k : Fin (N + 1), h k) :
    R * L / Real.sqrt (N + 1) ≤ classicalEstimate R L h := by
  rw [classicalEstimate_def]
  set M : ℝ := (N : ℝ) + 1
  have hM : 0 < M := by positivity
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  set S : ℝ := ∑ k : Fin (N + 1), h k
  have hcs : S ^ 2 ≤ M * ∑ k : Fin (N + 1), h k ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin (N + 1) ↦ (1 : ℝ)) h
    simpa [S, M, add_comm] using h
  rw [div_le_div_iff₀ hsM (by positivity)]
  have hdiff : 0 ≤ (R - L * S / Real.sqrt M) ^ 2 := sq_nonneg _
  have hexp : (R - L * S / Real.sqrt M) ^ 2 =
      R ^ 2 - 2 * R * L * S / Real.sqrt M + L ^ 2 * S ^ 2 / M := by
    have hsqM : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM.le
    rw [sub_sq, div_pow, hsqM]
    ring
  have hmul1 := mul_le_mul_of_nonneg_right (by linarith [hdiff, hexp] :
    2 * R * L * S / Real.sqrt M ≤ R ^ 2 + L ^ 2 * S ^ 2 / M) hsM.le
  have hlhs_eq : (2 * R * L * S / Real.sqrt M) * Real.sqrt M = R * L * (2 * S) := by
    field_simp [hsM.ne']
  have hrhs_le : (R ^ 2 + L ^ 2 * S ^ 2 / M) * Real.sqrt M ≤
      (R ^ 2 + L ^ 2 * ∑ k : Fin (N + 1), h k ^ 2) * Real.sqrt M := by
    refine mul_le_mul_of_nonneg_right ?_ hsM.le
    have h2 : L ^ 2 * S ^ 2 / M ≤ L ^ 2 * ∑ k : Fin (N + 1), h k ^ 2 := by
      rw [div_le_iff₀ hM]
      linarith [mul_le_mul_of_nonneg_left hcs (sq_nonneg L)]
    linarith
  linarith

/-- Noiseless optimal conic-combination profile
`α_k^⋆ = R (N - k) / (L √(N + 1)^3)` for `k ∈ Fin N`. -/
noncomputable def alphaNoiseless (R L : ℝ) (N : ℕ) (k : Fin N) : ℝ :=
  R * (N - k.val : ℝ) / (L * Real.sqrt (N + 1) ^ 3)

/-- Definitional unfolding of `alphaNoiseless`. -/
theorem alphaNoiseless_def (R L : ℝ) (N : ℕ) (k : Fin N) :
    alphaNoiseless R L N k = R * (N - k.val : ℝ) / (L * Real.sqrt (N + 1) ^ 3) := rfl

@[simp, grind =]
theorem alphaNoiseless_apply (R L : ℝ) (N : ℕ) (k : Fin N) :
    alphaNoiseless R L N k = R * (N - k.val : ℝ) / (L * Real.sqrt (N + 1) ^ 3) := rfl

/-- Zamani–Glineur last-iterate step-size schedule `h_k = α_k^⋆`, `h_N = ∞`. -/
noncomputable def zamaniSchedule (R L : ℝ) (N : ℕ) : StepSchedule N :=
  StepSchedule.lastIterate (alphaNoiseless R L N)

/-- Definitional unfolding of `zamaniSchedule`. -/
theorem zamaniSchedule_def (R L : ℝ) (N : ℕ) :
    zamaniSchedule R L N = StepSchedule.lastIterate (alphaNoiseless R L N) := rfl

/-- Cardinality of `{i : Fin (N + 1) | k.castSucc < i}` as a real number is `N - k.val`. -/
theorem card_filter_castSucc_lt {N : ℕ} (k : Fin N) :
    ((Finset.univ.filter (fun i : Fin (N + 1) ↦ k.castSucc < i)).card : ℝ) = (N - k.val : ℝ) := by
  have hbij : (Finset.univ.filter (fun i : Fin (N + 1) ↦ k.castSucc < i)).card =
      (Finset.Ioc k.val N).card := by
    refine Finset.card_bij (fun i _ ↦ i.val) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_castSucc] at hi
      exact Finset.mem_Ioc.mpr ⟨hi, Nat.le_of_lt_succ i.isLt⟩
    · intro m hm
      obtain ⟨hm1, hm2⟩ := Finset.mem_Ioc.mp hm
      exact ⟨⟨m, by omega⟩, by simp [Fin.lt_def, hm1], rfl⟩
  rw [hbij, Nat.card_Ioc, Nat.cast_sub k.isLt.le]

/-- Equivalence of `classicalSchedule` with `alphaNoiseless`: for `0 < L`,
`(classicalSchedule N R L).conicComb = alphaNoiseless R L N`. -/
theorem conicComb_classicalSchedule_eq_alphaNoiseless {N : ℕ} {R L : ℝ} (hL : 0 < L) :
    (classicalSchedule N R L).conicComb = alphaNoiseless R L N := by
  ext k
  rw [classicalSchedule_def, StepSchedule.conicComb_ofFin, alphaNoiseless_apply]
  set M : ℝ := (N : ℝ) + 1
  have hM : 0 < M := by positivity
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have hcard_all : (Fintype.card (Fin (N + 1)) : ℝ) = M := by simp [M]
  simp only [classicalStepVec_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    card_filter_castSucc_lt k, hcard_all]
  change (R / (L * Real.sqrt M)) * ((N - k.val : ℝ) * (R / (L * Real.sqrt M))) /
      (M * (R / (L * Real.sqrt M))) = R * (N - k.val : ℝ) / (L * Real.sqrt M ^ 3)
  have hpow3 : Real.sqrt M ^ 3 = M * Real.sqrt M := by rw [pow_succ, Real.sq_sqrt hM.le]
  rw [hpow3]
  rcases eq_or_ne R 0 with rfl | hR_ne
  · simp
  · field_simp [hR_ne, hL.ne', hM.ne', hsM.ne']

@[simp, grind =]
theorem conicComb_zamaniSchedule_eq_alphaNoiseless (R L : ℝ) (N : ℕ) :
    (zamaniSchedule R L N).conicComb = alphaNoiseless R L N := by
  ext k; simp [zamaniSchedule_def]

section AdversarialExample

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]

private lemma exists_unit_vector : ∃ u : E, ‖u‖ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨‖v‖⁻¹ • v, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

private lemma sum_fin_val_eq (M : ℕ) :
    (∑ k : Fin (M + 1), (k.val : ℝ)) = (M : ℝ) * ((M : ℝ) + 1) / 2 := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    simp only [Fin.val_castSucc]; rw [ih]; push_cast; ring

/-- **Adversarial quadratic lower bound for classical constant-step subgradient descent**:
for any nontrivial real inner product space `E`, `0 < R`, `0 < γ < L √N`, and initial point `x₀`,
there exist `f ∈ problemClass R L x₀`, an adversarial trajectory `(x, g, e)` along
`classicalSchedule N R L` within budget `∑_{k=0}^{N-1} ‖e_k‖^2 ≤ γ^2`, such that
`f(x_{N+1}) - minVal f = γ^2 * R / (8 * L * √(N + 1))` (hence `≥`). -/
theorem exists_adversarial_quadratic_lower_bound {N : ℕ} {R L γ : ℝ} (hR : 0 < R)
    (hγ₀ : 0 < γ) (hγN : γ < L * Real.sqrt N) (x₀ : E) :
    ∃ (f : E → ℝ) (x g : Fin (N + 2) → E) (e : Fin N → E),
      f ∈ problemClass R L x₀ ∧
        IsAdversarialSubgradTraj f (classicalSchedule N R L) x₀ x g e ∧
        (∑ k : Fin N, ‖e k‖ ^ 2 ≤ γ ^ 2) ∧
        f (x (Fin.last (N + 1))) - minVal f = γ ^ 2 * R / (8 * L * Real.sqrt (N + 1)) ∧
        γ ^ 2 * R / (8 * L * Real.sqrt (N + 1)) ≤ f (x (Fin.last (N + 1))) - minVal f := by
  have hN_pos_real : 0 < Real.sqrt (N : ℝ) := by
    by_contra hle
    have h0 : Real.sqrt (N : ℝ) = 0 := le_antisymm (not_lt.mp hle) (Real.sqrt_nonneg _)
    rw [h0, mul_zero] at hγN; linarith
  have hN_pos : 0 < (N : ℝ) := by
    by_contra hle
    have hN0 : N = 0 := by exact_mod_cast le_antisymm (not_lt.mp hle) (Nat.cast_nonneg N)
    rw [hN0, Nat.cast_zero, Real.sqrt_zero] at hN_pos_real; linarith
  have hL_pos : 0 < L := by
    by_contra hle
    linarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) hN_pos_real.le]
  obtain ⟨u, hu⟩ := exists_unit_vector (E := E)
  set c : ℝ := γ / (2 * Real.sqrt N)
  have hc_pos : 0 < c := by positivity
  have hc_le_L : c ≤ L := by dsimp [c]; rw [div_le_iff₀ (by positivity)]; linarith
  let f : E → ℝ := fun z ↦ c * |⟪u, z - x₀⟫_ℝ|
  have hconv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [f, smul_eq_mul]
    have hlin : a • x + b • y - x₀ = a • (x - x₀) + b • (y - x₀) := by
      calc a • x + b • y - x₀ = a • x + b • y - (a + b) • x₀ := by rw [hab, one_smul]
      _ = a • (x - x₀) + b • (y - x₀) := by module
    rw [hlin, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have habs : |a * ⟪u, x - x₀⟫_ℝ + b * ⟪u, y - x₀⟫_ℝ| ≤
        a * |⟪u, x - x₀⟫_ℝ| + b * |⟪u, y - x₀⟫_ℝ| :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    linarith [mul_le_mul_of_nonneg_left habs hc_pos.le]
  let gMap : E → E := fun z ↦ (if 0 ≤ ⟪u, z - x₀⟫_ℝ then c else -c) • u
  have hgMap_sub : ∀ z : E, gMap z ∈ Optimization.hilbertSubdiff f z := fun z ↦ by
    rw [Optimization.mem_hilbertSubdiff_iff]; intro y
    rw [show y - z = (y - x₀) - (z - x₀) by abel]
    dsimp [gMap, f]
    rw [real_inner_smul_left, inner_sub_right]
    rw [show ⟪u, z⟫_ℝ - ⟪u, x₀⟫_ℝ = ⟪u, z - x₀⟫_ℝ by rw [inner_sub_right]]
    rw [show ⟪u, y - x₀ - (z - x₀)⟫_ℝ = ⟪u, y - x₀⟫_ℝ - ⟪u, z - x₀⟫_ℝ by rw [inner_sub_right]]
    split_ifs with hz
    · rw [abs_of_nonneg hz]
      nlinarith [le_abs_self ⟪u, y - x₀⟫_ℝ]
    · rw [abs_of_neg (not_le.mp hz)]
      nlinarith [neg_le_abs ⟪u, y - x₀⟫_ℝ]
  set cNN : ℝ≥0 := ⟨c, hc_pos.le⟩
  have hlip : LipschitzWith cNN f := LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
    rw [Real.dist_eq, dist_eq_norm]
    dsimp [f, cNN]
    rw [← mul_sub, abs_mul, abs_of_nonneg hc_pos.le]
    refine mul_le_mul_of_nonneg_left ((abs_abs_sub_abs_le_abs_sub _ _).trans ?_) hc_pos.le
    rw [← inner_sub_right, show (z₁ - x₀) - (z₂ - x₀) = z₁ - z₂ by abel]
    simpa [hu] using abs_real_inner_le_norm u (z₁ - z₂)
  have hmin : IsMinOn f Set.univ x₀ := fun y _ ↦ by
    dsimp [f]
    simp only [sub_self, inner_zero_right, abs_zero, mul_zero]
    exact mul_nonneg hc_pos.le (abs_nonneg _)
  have hf_mem : f ∈ problemClass R L x₀ := ⟨hconv, fun z _ ↦ ⟨gMap z, hgMap_sub z⟩,
    fun z _ g hg ↦ (Optimization.hasBoundedSubgradOn_univ_of_lipschitzWith hlip z (mem_univ z) g
      hg).trans hc_le_L, x₀, hmin, by simp [hR.le]⟩
  set η : ℝ := R / (L * Real.sqrt (N + 1))
  have hη_pos : 0 < η := div_pos hR (by positivity)
  let xStage : Fin (N + 1) → E := fun k ↦ x₀ + ((k.val : ℝ) * η * c) • u
  let xLast : E := x₀ + (η * γ * Real.sqrt N / 4) • u
  let x : Fin (N + 2) → E := Fin.snoc xStage xLast
  let g : Fin (N + 2) → E := fun _ ↦ c • u
  let e : Fin N → E := fun k ↦ -g k.castSucc.castSucc - c • u
  have hx_nonneg : ∀ i : Fin (N + 2), 0 ≤ ⟪u, x i - x₀⟫_ℝ := by
    refine Fin.lastCases ?_ fun k ↦ ?_
    · simp only [x, Fin.snoc_last, xLast, add_sub_cancel_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hu, one_pow, mul_one]; positivity
    · simp only [x, Fin.snoc_castSucc, xStage, add_sub_cancel_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hu, one_pow, mul_one]; positivity
  have hg_mem : ∀ i : Fin (N + 2), g i ∈ Optimization.hilbertSubdiff f (x i) := fun i ↦ by
    rw [show g i = gMap (x i) by simp [g, gMap, hx_nonneg i]]; exact hgMap_sub (x i)
  have hlast_avg : x (Fin.last (N + 1)) =
      ∑ k : Fin (N + 1), (classicalSchedule N R L).avgWeight k • x k.castSucc := by
    set M : ℝ := (N : ℝ) + 1
    have hM_pos : 0 < M := by positivity
    have hcard : (Fintype.card (Fin (N + 1)) : ℝ) = M := by simp [M]
    have hw : ∀ k : Fin (N + 1), (classicalSchedule N R L).avgWeight k = 1 / M := fun k ↦ by
      rw [classicalSchedule_def, StepSchedule.avgWeight_ofFin]
      simp only [classicalStepVec_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      change η / (M * η) = 1 / M
      field_simp [hM_pos.ne', hη_pos.ne']
    simp_rw [hw, show ∀ k : Fin (N + 1), x k.castSucc = xStage k from fun k ↦ by simp [x]]
    simp only [x, Fin.snoc_last, xLast, xStage, smul_add, Finset.sum_add_distrib,
      ← Finset.sum_smul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    rw [mul_one_div_cancel hM_pos.ne', one_smul]
    congr 1
    have hsum_coeff :
        ∑ k : Fin (N + 1), (1 / M) * ((k.val : ℝ) * η * c) = η * γ * Real.sqrt N / 4 := by
      have hpull : ∑ k : Fin (N + 1), 1 / M * ((k.val : ℝ) * η * c) =
          (1 / M * η * c) * ∑ k : Fin (N + 1), (k.val : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hpull, sum_fin_val_eq N]
      dsimp [c, M]
      have hsqN : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg N)
      field_simp [hM_pos.ne', hN_pos_real.ne']
      nlinarith [hsqN]
    rw [← hsum_coeff, Finset.sum_smul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul]
  have htraj : IsAdversarialSubgradTraj f (classicalSchedule N R L) x₀ x g e := by
    refine ⟨?_, ?_, hlast_avg, hg_mem⟩
    · change x (0 : Fin (N + 1)).castSucc = x₀
      simp [x, xStage]
    · intro k
      have hcorr : g k.castSucc.castSucc + e k = -(c • u) := by simp only [e]; abel
      have hstep_val : (classicalSchedule N R L).step k = η := by
        simp [classicalSchedule_def, classicalStepVec_apply, η]
      simp only [x, Fin.snoc_castSucc, xStage, Fin.val_succ, Fin.val_castSucc, Nat.cast_add,
        Nat.cast_one, hcorr, hstep_val]
      module
  have hbudget : ∑ k : Fin N, ‖e k‖ ^ 2 ≤ γ ^ 2 := by
    have he_norm : ∀ k : Fin N, ‖e k‖ ^ 2 = γ ^ 2 / (N : ℝ) := fun k ↦ by
      have hek : e k = (-(2 * c)) • u := by simp only [e, g]; module
      rw [hek, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * c),
        hu, mul_one]
      dsimp [c]
      field_simp [hN_pos_real.ne']
      rw [Real.sq_sqrt (Nat.cast_nonneg N)]
    simp_rw [he_norm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hN_pos.ne']
  have hgap_eq : f (x (Fin.last (N + 1))) - minVal f =
      γ ^ 2 * R / (8 * L * Real.sqrt (N + 1)) := by
    rw [minVal_eq_of_isMinOn hmin]
    have hfx0 : f x₀ = 0 := by simp [f]
    rw [hfx0, sub_zero]
    simp only [f, x, Fin.snoc_last, xLast, add_sub_cancel_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
    rw [abs_of_nonneg (by positivity : 0 ≤ η * γ * Real.sqrt N / 4)]
    dsimp [c, η]
    have hsM : 0 < Real.sqrt ((N : ℝ) + 1) := by positivity
    field_simp [hN_pos_real.ne', hL_pos.ne', hsM.ne']
    ring
  exact ⟨f, x, g, e, hf_mem, htraj, hbudget, hgap_eq, hgap_eq.ge⟩

end AdversarialExample

/-- When `0 < R`, `0 < L`, and `2 √2 (N + 1)^(1/4) L < γ`, the adversarial suboptimality lower bound
`γ^2 R / (8 L √(N + 1))` strictly exceeds the trivial initial bound `R * L`. -/
theorem gt_mul_of_classical_adversarial {N : ℕ} {R L γ : ℝ} (hR : 0 < R) (hL : 0 < L)
    (hγ : 2 * Real.sqrt 2 * ((N : ℝ) + 1) ^ (1 / 4 : ℝ) * L < γ) :
    R * L < γ ^ 2 * R / (8 * L * Real.sqrt (N + 1)) := by
  set M : ℝ := (N : ℝ) + 1
  have hM : 0 < M := by positivity
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have hlhs_nonneg : 0 ≤ 2 * Real.sqrt 2 * M ^ (1 / 4 : ℝ) * L := by positivity
  have hsq : (2 * Real.sqrt 2 * M ^ (1 / 4 : ℝ) * L) ^ 2 < γ ^ 2 :=
    sq_lt_sq' (by linarith) hγ
  have hpow : (M ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt M := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM.le, show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num,
      Real.sqrt_eq_rpow]
  have hlhs_eval : (2 * Real.sqrt 2 * M ^ (1 / 4 : ℝ) * L) ^ 2 = 8 * L ^ 2 * Real.sqrt M := by
    calc (2 * Real.sqrt 2 * M ^ (1 / 4 : ℝ) * L) ^ 2
        = 4 * Real.sqrt 2 ^ 2 * (M ^ (1 / 4 : ℝ)) ^ 2 * L ^ 2 := by ring
      _ = 8 * L ^ 2 * Real.sqrt M := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hpow]; ring
  rw [hlhs_eval] at hsq
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [mul_lt_mul_of_pos_right hsq hR]

end Papers.arxiv_2510_03072
