module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wataru Nozawa, "Mean-Field Analysis and Optimal
   Control of a Dynamic Rating and Matchmaking System", arXiv:2512.22038v1,
   https://arxiv.org/abs/2512.22038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22038.EquilibriumDynamics
public import Papers.arxiv_2512_22038.KineticModel
public import Papers.arxiv_2512_22038.ValueAndPhase

/-!
# Optimal Control, Separation Principle, and Kinetic Benchmarks (`arxiv-2512.22038`)

Formalization of admissible policies, induced accuracy dynamics, discounted net welfare,
compiled-source boundary witnesses, the repaired separation principle (for both positive initial
accuracy and degenerate `r₀ = 0` initialization), kinetic trajectory equivalence, and Section 4.1
and 4.3 numerical benchmarks for Wataru Nozawa, *Mean-Field Analysis and Optimal Control of a
Dynamic Rating and Matchmaking System* (`arXiv:2512.22038v1`).

## Main declarations

* **Policies and induced accuracy dynamics (`Papers.arxiv_2512_22038.MeanFieldRating`)**:
  `IsAdmissibleLiteral`, `isAdmissibleLiteral_def`, `isAdmissibleLiteral_iff`,
  `IsPosScalePolicy`, `isPosScalePolicy_def`, `isPosScalePolicy_iff`, `inducedAccuracy`,
  `inducedAccuracy_zero`, `inducedAccuracy_succ`, `abs_inducedAccuracy_lt_one`,
  `abs_inducedAccuracy_le_iterate_invariantPhi`, `inducedAccuracy_negative_step_witness`.
* **Discounted net welfare**:
  `discountedTerm`, `discountedTerm_def`, `partialWelfare`, `partialWelfare_def`,
  `discountedWelfare`, `discountedWelfare_def`, `discountedValueSum`, `discountedValueSum_def`,
  `discountedTerm_le_delta_pow`, `summable_discountedValueEnvelope`, `discountedValueSum_le_inv`,
  `summable_discountedTerm_of_summable_cost`, `partialWelfare_le_discountedValueSum`.
* **Boundary witnesses and repaired separation principle**:
  `not_attained_benchmark_of_isAdmissibleLiteral`, `no_oneStep_maximizer_at_zero_of_pos_scale`,
  `optGainSeq`, `optScaleSeq`, `optMatchingPolicy`, `isPosScalePolicy_separated`,
  `inducedAccuracy_separated`, `partialWelfare_le_separated`, `discountedWelfare_le_separated`,
  `eq_separated_filtering_of_discountedWelfare_eq`, `tendsto_inducedAccuracy_separated`,
  `tendsto_optMatchingPolicy_barrierCost`, `hybridOptKSeq`, `hybridOptScaleSeq`,
  `isAdmissibleLiteral_hybridSeparated`, `inducedAccuracy_hybridSeparated`,
  `partialWelfare_le_hybridSeparated`, `discountedWelfare_le_hybridSeparated`.
* **Kinetic trajectory bridge and Section 4.1 / 4.3 benchmarks**:
  `boltzmannTrajectory_separated_eq`, `boltzmannTrajectory_hybridSeparated_eq`,
  `invariance_data_collapse_benchmark`, `suboptimal_fixed_scale_diverges_benchmark`,
  `section41_boltzmannTrajectory`.

## Source correspondence

* `main_1225.tex`:
  * Section 3.1 (Definition 3.1, Eqs. (11)–(12), Remark 3.2, lines 513–547):
    `IsAdmissibleLiteral`, `IsPosScalePolicy`, `inducedAccuracy`, `discountedWelfare`,
    `partialWelfare`, `discountedValueSum`, `discountedTerm_le_delta_pow`,
    `partialWelfare_le_discountedValueSum`.
  * Section 3.4 (Corollary 3.9, Remark 3.10, lines 755–839): `optGainSeq`,
    `optScaleSeq`, `optMatchingPolicy`, `partialWelfare_le_separated`,
    `discountedWelfare_le_separated`, `hybridOptKSeq`, `hybridOptScaleSeq`,
    `partialWelfare_le_hybridSeparated`, `discountedWelfare_le_hybridSeparated`.
  * Sections 4.1 and 4.3 (lines 911–970): `section41_boltzmannTrajectory`,
    `invariance_data_collapse_benchmark`, `suboptimal_fixed_scale_diverges_benchmark`.

## Formalization Notes

In `main_1225.tex`:
* Definition 3.1 (lines 513–518) requires `\sigma_0 = 0` alongside `r_0 \in [0, 1)`, whereas
  Theorem 3.3 and Corollary 3.9 (lines 761–818) evaluate `(K^*(r_0), \sigma^*(r_0))` with
  `\sigma^*(r_0) = r_0 > 0` at `t = 0`. When `r_0 \in (0, 1)`, no literal `IsAdmissibleLiteral`
  policy attains `\sigma^*(r_0)` at `t = 0` (`not_attained_benchmark_of_isAdmissibleLiteral`).
  Conversely, when `r_0 = 0`, no positive-scale pair `(K, \sigma) \in (0, \infty)^2` attains
  `\Phi(0)` or maximizes the one-step transition on `(0, \infty)^2`
  (`no_oneStep_maximizer_at_zero_of_pos_scale`). Both boundary cases are repaired via Formulation A
  (`r_0 \in (0, 1)` over positive-scale policies) and Formulation B (`r_0 = 0` over literal
  policies with `\sigma_0 = 0`).
* In the proof of Corollary 3.9 (lines 798–808), `r_{t+1} \le \Phi(r_t)` holds in absolute value
  `|r_{t+1}| \le \Phi(r_t)` (`r_t` can become negative, witnessed by
  `inducedAccuracy_negative_step_witness`), and the induction bound is
  `|r_t| \le \Phi^[t](r_0)` (`abs_inducedAccuracy_le_iterate_invariantPhi`).
* Remark 3.2 (lines 541–543) bounds `J(\pi)` above using `\eta_t r_t^2 \le 1` and
  `C(\eta_t) \ge 0`; if `\sum_t \delta^t C(\eta_t) = +\infty`, the infinite sum diverges to
  `-\infty` unless restricted to finite-cost policies or formulated via finite-horizon partial
  sums (`partialWelfare_le_discountedValueSum`).
-/

public section

namespace Papers.arxiv_2512_22038.MeanFieldRating

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### Admissible Policies and Induced Accuracy Dynamics -/

/-- Literal admissibility predicate from Definition 3.1: initial dispersion `σ 0 = 0`, positive
update gains `K t > 0`, positive subsequent dispersions `σ (t + 1) > 0`, and matching intensities
`η t ∈ [0, 1)`. -/
def IsAdmissibleLiteral (K σ η : ℕ → ℝ) : Prop :=
  σ 0 = 0 ∧ ∀ t, 0 < K t ∧ 0 < σ (t + 1) ∧ η t ∈ Ico (0 : ℝ) 1

/-- Definitional characterization of `IsAdmissibleLiteral`. -/
theorem isAdmissibleLiteral_def (K σ η : ℕ → ℝ) :
    IsAdmissibleLiteral K σ η ↔
      σ 0 = 0 ∧ ∀ t, 0 < K t ∧ 0 < σ (t + 1) ∧ η t ∈ Ico (0 : ℝ) 1 :=
  by exact Iff.rfl

/-- Equivalence characterization of `IsAdmissibleLiteral`. -/
@[simp, grind =]
theorem isAdmissibleLiteral_iff (K σ η : ℕ → ℝ) :
    IsAdmissibleLiteral K σ η ↔
      σ 0 = 0 ∧ ∀ t, 0 < K t ∧ 0 < σ (t + 1) ∧ η t ∈ Ico (0 : ℝ) 1 :=
  by exact Iff.rfl

/-- Under `IsAdmissibleLiteral`, initial dispersion vanishes: `σ 0 = 0`. -/
theorem IsAdmissibleLiteral.sigma_zero {K σ η : ℕ → ℝ} (h : IsAdmissibleLiteral K σ η) :
    σ 0 = 0 := h.1
/-- Under `IsAdmissibleLiteral`, update gains are strictly positive at every period `t`. -/
theorem IsAdmissibleLiteral.gain_pos {K σ η : ℕ → ℝ} (h : IsAdmissibleLiteral K σ η) (t : ℕ) :
    0 < K t := (h.2 t).1
/-- Under `IsAdmissibleLiteral`, rating dispersions are strictly positive at `t + 1`. -/
theorem IsAdmissibleLiteral.sigma_succ_pos {K σ η : ℕ → ℝ} (h : IsAdmissibleLiteral K σ η)
    (t : ℕ) : 0 < σ (t + 1) := (h.2 t).2.1
/-- Under `IsAdmissibleLiteral`, matching intensities lie in `[0, 1)` at every period `t`. -/
theorem IsAdmissibleLiteral.eta_mem {K σ η : ℕ → ℝ} (h : IsAdmissibleLiteral K σ η) (t : ℕ) :
    η t ∈ Ico (0 : ℝ) 1 := (h.2 t).2.2

/-- Non-degenerate positive-scale policy predicate requiring `0 < K t`, `0 < σ t`, and
`η t ∈ [0, 1)` for every period `t : ℕ`. -/
def IsPosScalePolicy (K σ η : ℕ → ℝ) : Prop :=
  ∀ t, 0 < K t ∧ 0 < σ t ∧ η t ∈ Ico (0 : ℝ) 1

/-- Definitional characterization of `IsPosScalePolicy`. -/
theorem isPosScalePolicy_def (K σ η : ℕ → ℝ) :
    IsPosScalePolicy K σ η ↔ ∀ t, 0 < K t ∧ 0 < σ t ∧ η t ∈ Ico (0 : ℝ) 1 := by exact Iff.rfl

/-- Equivalence characterization of `IsPosScalePolicy`. -/
@[simp, grind =]
theorem isPosScalePolicy_iff (K σ η : ℕ → ℝ) :
    IsPosScalePolicy K σ η ↔ ∀ t, 0 < K t ∧ 0 < σ t ∧ η t ∈ Ico (0 : ℝ) 1 := by exact Iff.rfl

/-- Under `IsPosScalePolicy`, update gains are strictly positive at every period `t`. -/
theorem IsPosScalePolicy.gain_pos {K σ η : ℕ → ℝ} (h : IsPosScalePolicy K σ η) (t : ℕ) :
    0 < K t := (h t).1
/-- Under `IsPosScalePolicy`, rating dispersions are strictly positive at every period `t`. -/
theorem IsPosScalePolicy.sigma_pos {K σ η : ℕ → ℝ} (h : IsPosScalePolicy K σ η) (t : ℕ) :
    0 < σ t := (h t).2.1
/-- Under `IsPosScalePolicy`, matching intensities lie in `[0, 1)` at every period `t`. -/
theorem IsPosScalePolicy.eta_mem {K σ η : ℕ → ℝ} (h : IsPosScalePolicy K σ η) (t : ℕ) :
    η t ∈ Ico (0 : ℝ) 1 := (h t).2.2

/-- Induced deterministic state sequence `r_t` starting from `r₀` under policy `(K, σ, η)` via
`r_{t+1} = transitionPsi lam β r_t (K t) (η t) (σ t)`. -/
noncomputable def inducedAccuracy (lam β : ℝ) (K σ η : ℕ → ℝ) (r₀ : ℝ) : ℕ → ℝ
  | 0 => r₀
  | t + 1 => transitionPsi lam β (inducedAccuracy lam β K σ η r₀ t) (K t) (η t) (σ t)

/-- Evaluation of `inducedAccuracy` at `t = 0`. -/
@[simp, grind =]
theorem inducedAccuracy_zero (lam β : ℝ) (K σ η : ℕ → ℝ) (r₀ : ℝ) :
    inducedAccuracy lam β K σ η r₀ 0 = r₀ := by rfl

/-- Recursive step of `inducedAccuracy` at `t + 1`. -/
@[simp, grind =]
theorem inducedAccuracy_succ (lam β : ℝ) (K σ η : ℕ → ℝ) (r₀ : ℝ) (t : ℕ) :
    inducedAccuracy lam β K σ η r₀ (t + 1) =
      transitionPsi lam β (inducedAccuracy lam β K σ η r₀ t) (K t) (η t) (σ t) := by rfl

/-- Forward invariance of `[0, 1)` along iterates of `invariantPhi lam β` for all `lam ∈ [0, 1]`
and `β : ℝ`. -/
theorem iterate_invariantPhi_mem_Ico {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (β : ℝ) {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ico (0 : ℝ) 1) (t : ℕ) :
    (invariantPhi lam β)^[t] r₀ ∈ Ico (0 : ℝ) 1 := by
  induction t with
  | zero => exact hr₀
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨invariantPhi_nonneg hlam.1 β _,
      invariantPhi_lt_one hlam.1 hlam.2 β ⟨by linarith [ih.1], ih.2⟩⟩

/-- Forward invariance of `(0, 1)` along iterates of `invariantPhi lam β` for `lam ∈ (0, 1]` and
`r₀ ∈ (0, 1)`. -/
theorem iterate_invariantPhi_mem_Ioo_of_pos {lam : ℝ} (hlam : lam ∈ Ioc (0 : ℝ) 1) (β : ℝ)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) (t : ℕ) :
    (invariantPhi lam β)^[t] r₀ ∈ Ioo (0 : ℝ) 1 := by
  induction t with
  | zero => exact hr₀
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hmem : (invariantPhi lam β)^[k] r₀ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ih.1], ih.2⟩
    exact ⟨invariantPhi_pos hlam.1 β (abs_lt.mpr hmem).le,
      invariantPhi_lt_one hlam.1.le hlam.2 β hmem⟩

/-- Strictly positive containment `(invariantPhi lam β)^[t + 1] r₀ ∈ (0, 1)` for `lam ∈ (0, 1]`
and `r₀ ∈ [0, 1)`. -/
theorem iterate_invariantPhi_succ_mem_Ioo {lam : ℝ} (hlam : lam ∈ Ioc (0 : ℝ) 1) (β : ℝ) {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ico (0 : ℝ) 1) (t : ℕ) :
    (invariantPhi lam β)^[t + 1] r₀ ∈ Ioo (0 : ℝ) 1 := by
  have h1 : invariantPhi lam β r₀ ∈ Ioo (0 : ℝ) 1 :=
    have hmem : r₀ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr₀.1], hr₀.2⟩
    ⟨invariantPhi_pos hlam.1 β (abs_lt.mpr hmem).le,
      invariantPhi_lt_one hlam.1.le hlam.2 β hmem⟩
  rw [Function.iterate_succ_apply]
  exact iterate_invariantPhi_mem_Ioo_of_pos hlam β h1 t

/-- Global bound `|inducedAccuracy lam β K σ η r₀ t| < 1` for all `t : ℕ`, `lam ∈ [0, 1]`,
`r₀ ∈ (-1, 1)`, and every `IsAdmissibleLiteral` or `IsPosScalePolicy` control sequence. -/
theorem abs_inducedAccuracy_lt_one {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (β : ℝ)
    {K σ η : ℕ → ℝ} {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (-1 : ℝ) 1)
    (hpol : IsAdmissibleLiteral K σ η ∨ IsPosScalePolicy K σ η) (t : ℕ) :
    |inducedAccuracy lam β K σ η r₀ t| < 1 := by
  induction t with
  | zero => exact abs_lt.mpr hr₀
  | succ k ih =>
    have hr_mem : inducedAccuracy lam β K σ η r₀ k ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp ih
    rw [inducedAccuracy_succ]
    rcases hpol with hadm | hpos
    · cases k with
      | zero =>
        rw [inducedAccuracy_zero, hadm.sigma_zero]
        exact (abs_transitionPsi_zero_sigma_le hlam.1 β hr₀ (hadm.eta_mem 0)
          (hadm.gain_pos 0)).trans_lt (invariantPhi_lt_one hlam.1 hlam.2 β
            (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1))
      | succ m =>
        exact (abs_transitionPsi_le_invariantPhi hlam.1 β hr_mem (hadm.eta_mem (m + 1))
          (hadm.sigma_succ_pos m) (K (m + 1))).trans_lt
            (invariantPhi_lt_one hlam.1 hlam.2 β hr_mem)
    · exact (abs_transitionPsi_le_invariantPhi hlam.1 β hr_mem (hpos.eta_mem k)
        (hpos.sigma_pos k) (K k)).trans_lt (invariantPhi_lt_one hlam.1 hlam.2 β hr_mem)

/-- Open-interval containment `inducedAccuracy lam β K σ η r₀ t ∈ (-1, 1)` under
`IsAdmissibleLiteral` or `IsPosScalePolicy`. -/
theorem inducedAccuracy_mem_Ioo {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (β : ℝ)
    {K σ η : ℕ → ℝ} {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (-1 : ℝ) 1)
    (hpol : IsAdmissibleLiteral K σ η ∨ IsPosScalePolicy K σ η) (t : ℕ) :
    inducedAccuracy lam β K σ η r₀ t ∈ Ioo (-1 : ℝ) 1 :=
  abs_lt.mp (abs_inducedAccuracy_lt_one hlam β hr₀ hpol t)

private lemma invariantPhi_abs_eq (lam β r : ℝ) :
    invariantPhi lam β |r| = invariantPhi lam β r := by
  rcases le_total 0 r with h | h <;> simp [abs_of_nonneg, abs_of_nonpos, h]

private lemma valueEnvelope_abs_eq (C : ℝ → ℝ) (r : ℝ) :
    valueEnvelope C |r| = valueEnvelope C r := by
  rcases le_total 0 r with h | h <;> simp [abs_of_nonneg, abs_of_nonpos, h]

/-- Pointwise dominance `|r_t| ≤ (invariantPhi lam β)^[t] r₀` for all `t : ℕ`, `lam ∈ [0, 1]`,
`r₀ ∈ [0, 1)`, and every `IsAdmissibleLiteral` or `IsPosScalePolicy` policy. -/
theorem abs_inducedAccuracy_le_iterate_invariantPhi {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (β : ℝ)
    {K σ η : ℕ → ℝ} {r₀ : ℝ} (hr₀ : r₀ ∈ Ico (0 : ℝ) 1)
    (hpol : IsAdmissibleLiteral K σ η ∨ IsPosScalePolicy K σ η) (t : ℕ) :
    |inducedAccuracy lam β K σ η r₀ t| ≤ (invariantPhi lam β)^[t] r₀ := by
  have hr₀_Ioo : r₀ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr₀.1], hr₀.2⟩
  induction t with
  | zero => simp [abs_of_nonneg hr₀.1]
  | succ k ih =>
    have hr_mem := inducedAccuracy_mem_Ioo hlam β hr₀_Ioo hpol k
    have hphi_mem := iterate_invariantPhi_mem_Ico hlam β hr₀ k
    have hmono := monotoneOn_invariantPhi_Ico hlam.1 β
    have habs_mem : |inducedAccuracy lam β K σ η r₀ k| ∈ Ico (0 : ℝ) 1 :=
      ⟨abs_nonneg _, abs_inducedAccuracy_lt_one hlam β hr₀_Ioo hpol k⟩
    rw [inducedAccuracy_succ, Function.iterate_succ_apply']
    rcases hpol with hadm | hpos
    · cases k with
      | zero =>
        rw [inducedAccuracy_zero, hadm.sigma_zero]
        exact (abs_transitionPsi_zero_sigma_le hlam.1 β hr₀_Ioo (hadm.eta_mem 0)
          (hadm.gain_pos 0)).trans (hmono ⟨le_rfl, one_pos⟩ hr₀ hr₀.1)
      | succ m =>
        have hstep := abs_transitionPsi_le_invariantPhi hlam.1 β hr_mem (hadm.eta_mem (m + 1))
          (hadm.sigma_succ_pos m) (K (m + 1))
        rw [← invariantPhi_abs_eq] at hstep
        exact hstep.trans (hmono habs_mem hphi_mem ih)
    · have hstep := abs_transitionPsi_le_invariantPhi hlam.1 β hr_mem (hpos.eta_mem k)
        (hpos.sigma_pos k) (K k)
      rw [← invariantPhi_abs_eq] at hstep
      exact hstep.trans (hmono habs_mem hphi_mem ih)

/-- Concrete witness showing that `transitionPsi` and `inducedAccuracy` can turn strictly negative
even from positive `r₀ = 1/2` and positive controls `(K₀, σ₀, η₀) = (2, 10, 0)` at
`lam = 99/100, β = 1`. -/
theorem inducedAccuracy_negative_step_witness :
    let K : ℕ → ℝ := fun _ ↦ 2
    let σ : ℕ → ℝ := fun _ ↦ 10
    let η : ℕ → ℝ := fun _ ↦ 0
    IsPosScalePolicy K σ η ∧ (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧
      transitionPsi (99 / 100) 1 (1 / 2) 2 0 10 < 0 ∧
      inducedAccuracy (99 / 100) 1 K σ η (1 / 2) 1 < 0 := by
  intro K σ η
  have hvar : 0 < preScalingVar 1 (1 / 2) 2 0 10 :=
    preScalingVar_pos 1 2 (by norm_num) (by norm_num) ⟨le_rfl, one_pos⟩
  have hnum : transitionNum (1 / 2) 2 0 10 < 0 := by rw [transitionNum_def]; norm_num
  have hpsi : transitionPsi (99 / 100) 1 (1 / 2) 2 0 10 < 0 := by
    rw [transitionPsi_def]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hnum) (Real.sqrt_pos.mpr hvar)
  exact ⟨fun _ ↦ ⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, hpsi,
    by simpa [inducedAccuracy_succ] using hpsi⟩

/-! ### Discounted Net Welfare and Value Envelope Bounds -/

/-- Period-`t` discounted instantaneous net welfare `δ^t (η_t r_t^2 - C(η_t))`. -/
noncomputable def discountedTerm (C : ℝ → ℝ) (δ : ℝ) (r η : ℕ → ℝ) (t : ℕ) : ℝ :=
  δ ^ t * instNetUtility C (r t) (η t)
theorem discountedTerm_def (C : ℝ → ℝ) (δ : ℝ) (r η : ℕ → ℝ) (t : ℕ) :
    discountedTerm C δ r η t = δ ^ t * instNetUtility C (r t) (η t) := by rfl

/-- Finite-horizon discounted net welfare partial sum up to horizon `T`. -/
noncomputable def partialWelfare (C : ℝ → ℝ) (δ : ℝ) (r η : ℕ → ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, discountedTerm C δ r η t
theorem partialWelfare_def (C : ℝ → ℝ) (δ : ℝ) (r η : ℕ → ℝ) (T : ℕ) :
    partialWelfare C δ r η T = ∑ t ∈ Finset.range T, discountedTerm C δ r η t := by rfl

@[simp, grind =] theorem partialWelfare_zero (C : ℝ → ℝ) (δ : ℝ) (r η : ℕ → ℝ) :
    partialWelfare C δ r η 0 = 0 := by
  rw [partialWelfare_def, Finset.range_zero, Finset.sum_empty]

@[simp, grind =] theorem partialWelfare_succ (C : ℝ → ℝ) (δ : ℝ) (r η : ℕ → ℝ) (T : ℕ) :
    partialWelfare C δ r η (T + 1) = partialWelfare C δ r η T + discountedTerm C δ r η T := by
  rw [partialWelfare_def, Finset.sum_range_succ, partialWelfare_def]

/-- Infinite-horizon discounted net welfare `∑' t, δ^t (η_t r_t^2 - C(η_t))`. -/
noncomputable def discountedWelfare (C : ℝ → ℝ) (δ : ℝ) (r η : ℕ → ℝ) : ℝ :=
  ∑' t : ℕ, discountedTerm C δ r η t
theorem discountedWelfare_def (C : ℝ → ℝ) (δ : ℝ) (r η : ℕ → ℝ) :
    discountedWelfare C δ r η = ∑' t : ℕ, discountedTerm C δ r η t := by rfl

/-- Infinite-horizon discounted value envelope sum `∑' t, δ^t V(r_t)`. -/
noncomputable def discountedValueSum (C : ℝ → ℝ) (δ : ℝ) (r : ℕ → ℝ) : ℝ :=
  ∑' t : ℕ, δ ^ t * valueEnvelope C (r t)
theorem discountedValueSum_def (C : ℝ → ℝ) (δ : ℝ) (r : ℕ → ℝ) :
    discountedValueSum C δ r = ∑' t : ℕ, δ ^ t * valueEnvelope C (r t) := by rfl

/-- Upper bound `valueEnvelope C r ≤ r ^ 2` under any admissible sorting cost. -/
theorem IsAdmissibleSortingCost.valueEnvelope_le_sq {C : ℝ → ℝ}
    (hC : IsAdmissibleSortingCost C) (r : ℝ) : valueEnvelope C r ≤ r ^ 2 := by
  obtain ⟨ηStar, hηStar, _, hV⟩ := hC.exists_isMaxOn_instNetUtility r
  rw [hV, instNetUtility_def]
  have hC_nonneg : 0 ≤ C ηStar := hC.nonneg ηStar hηStar
  have hmul : ηStar * r ^ 2 ≤ 1 * r ^ 2 := mul_le_mul_of_nonneg_right hηStar.2.le (sq_nonneg r)
  linarith

/-- Uniform upper bound `valueEnvelope C r ≤ 1` when `|r| ≤ 1` under an admissible sorting cost. -/
theorem IsAdmissibleSortingCost.valueEnvelope_le_one {C : ℝ → ℝ}
    (hC : IsAdmissibleSortingCost C) {r : ℝ} (hr : |r| ≤ 1) : valueEnvelope C r ≤ 1 := by
  have hrb := abs_le.mp hr
  exact (hC.valueEnvelope_le_sq r).trans (by nlinarith [hrb.1, hrb.2])

/-- Pointwise period-`t` dominance `δ^t U(r_t, η_t) ≤ δ^t V(r_t) ≤ δ^t` whenever `|r_t| ≤ 1`,
`η_t ∈ [0, 1)`, and `0 ≤ δ`. -/
theorem discountedTerm_le_delta_pow {C : ℝ → ℝ} (hC : IsAdmissibleSortingCost C) {δ : ℝ}
    (hδ : 0 ≤ δ) {r η : ℕ → ℝ} {t : ℕ} (hr : |r t| ≤ 1) (hη : η t ∈ Ico (0 : ℝ) 1) :
    discountedTerm C δ r η t ≤ δ ^ t * valueEnvelope C (r t) ∧
      δ ^ t * valueEnvelope C (r t) ≤ δ ^ t := by
  have hpow : 0 ≤ δ ^ t := pow_nonneg hδ t
  exact ⟨by rw [discountedTerm_def]
            exact mul_le_mul_of_nonneg_left (hC.instNetUtility_le_valueEnvelope (r t) hη) hpow,
    by simpa using mul_le_mul_of_nonneg_left (hC.valueEnvelope_le_one hr) hpow⟩

/-- Summability of the discounted value envelope series for any trajectory with `|r_t| ≤ 1` and
discount factor `δ ∈ [0, 1)`. -/
theorem summable_discountedValueEnvelope {C : ℝ → ℝ} (hC : IsAdmissibleSortingCost C) {δ : ℝ}
    (hδ : δ ∈ Ico (0 : ℝ) 1) {r : ℕ → ℝ} (hr : ∀ t, |r t| ≤ 1) :
    Summable (fun t : ℕ ↦ δ ^ t * valueEnvelope C (r t)) := by
  refine Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (pow_nonneg hδ.1 t)
    (hC.valueEnvelope_nonneg (r t))) (fun t ↦ ?_) (summable_geometric_of_lt_one hδ.1 hδ.2)
  simpa using mul_le_mul_of_nonneg_left (hC.valueEnvelope_le_one (hr t)) (pow_nonneg hδ.1 t)

/-- Geometric upper bound `discountedValueSum C δ r ≤ (1 - δ)⁻¹` for `|r_t| ≤ 1` and
`δ ∈ [0, 1)`. -/
theorem discountedValueSum_le_inv {C : ℝ → ℝ} (hC : IsAdmissibleSortingCost C) {δ : ℝ}
    (hδ : δ ∈ Ico (0 : ℝ) 1) {r : ℕ → ℝ} (hr : ∀ t, |r t| ≤ 1) :
    discountedValueSum C δ r ≤ (1 - δ)⁻¹ := by
  rw [discountedValueSum_def, ← tsum_geometric_of_lt_one hδ.1 hδ.2]
  exact (summable_discountedValueEnvelope hC hδ hr).tsum_le_tsum
    (fun t ↦ by
      simpa using mul_le_mul_of_nonneg_left (hC.valueEnvelope_le_one (hr t)) (pow_nonneg hδ.1 t))
    (summable_geometric_of_lt_one hδ.1 hδ.2)

/-- Summability of `discountedTerm C δ r η` whenever the discounted sorting cost series
`∑ δ^t C(η_t)` is summable and `|r_t| ≤ 1`, `η_t ∈ [0, 1)`, `δ ∈ [0, 1)`. -/
theorem summable_discountedTerm_of_summable_cost {C : ℝ → ℝ}
    {δ : ℝ} (hδ : δ ∈ Ico (0 : ℝ) 1) {r η : ℕ → ℝ} (hr : ∀ t, |r t| ≤ 1)
    (hη : ∀ t, η t ∈ Ico (0 : ℝ) 1) (hcost : Summable (fun t : ℕ ↦ δ ^ t * C (η t))) :
    Summable (discountedTerm C δ r η) := by
  have hrev_sum : Summable (fun t : ℕ ↦ δ ^ t * (η t * r t ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (pow_nonneg hδ.1 t)
      (mul_nonneg (hη t).1 (sq_nonneg (r t)))) (fun t ↦ ?_)
      (summable_geometric_of_lt_one hδ.1 hδ.2)
    have hrb := abs_le.mp (hr t)
    have hr2 : r t ^ 2 ≤ 1 := by nlinarith [hrb.1, hrb.2]
    have hmul : η t * r t ^ 2 ≤ 1 := by nlinarith [(hη t).1, (hη t).2, sq_nonneg (r t)]
    simpa using mul_le_mul_of_nonneg_left hmul (pow_nonneg hδ.1 t)
  have heq : discountedTerm C δ r η =
      fun t : ℕ ↦ δ ^ t * (η t * r t ^ 2) - δ ^ t * C (η t) := by
    ext t; rw [discountedTerm_def, instNetUtility_def]; ring
  rw [heq]
  exact hrev_sum.sub hcost

/-- Unconditional finite-horizon bound `partialWelfare C δ r η T ≤ discountedValueSum C δ r`
for every policy with `|r_t| ≤ 1`, `η_t ∈ [0, 1)`, and `δ ∈ [0, 1)` (requiring no summability of
sorting costs). -/
theorem partialWelfare_le_discountedValueSum {C : ℝ → ℝ} (hC : IsAdmissibleSortingCost C) {δ : ℝ}
    (hδ : δ ∈ Ico (0 : ℝ) 1) {r η : ℕ → ℝ} (hr : ∀ t, |r t| ≤ 1)
    (hη : ∀ t, η t ∈ Ico (0 : ℝ) 1) (T : ℕ) :
    partialWelfare C δ r η T ≤ discountedValueSum C δ r := by
  rw [partialWelfare_def, discountedValueSum_def]
  refine (Finset.sum_le_sum fun t _ ↦
    (discountedTerm_le_delta_pow hC hδ.1 (hr t) (hη t)).1).trans ?_
  exact (summable_discountedValueEnvelope hC hδ hr).sum_le_tsum (Finset.range T)
    fun t _ ↦ mul_nonneg (pow_nonneg hδ.1 t) (hC.valueEnvelope_nonneg (r t))

/-- Infinite-horizon welfare bound `discountedWelfare C δ r η ≤ discountedValueSum C δ r` when the
discounted sorting cost series is summable. -/
theorem discountedWelfare_le_discountedValueSum {C : ℝ → ℝ} (hC : IsAdmissibleSortingCost C) {δ : ℝ}
    (hδ : δ ∈ Ico (0 : ℝ) 1) {r η : ℕ → ℝ} (hr : ∀ t, |r t| ≤ 1)
    (hη : ∀ t, η t ∈ Ico (0 : ℝ) 1) (hcost : Summable (fun t : ℕ ↦ δ ^ t * C (η t))) :
    discountedWelfare C δ r η ≤ discountedValueSum C δ r := by
  rw [discountedWelfare_def, discountedValueSum_def]
  exact (summable_discountedTerm_of_summable_cost hδ hr hη hcost).tsum_le_tsum
    (fun t ↦ (discountedTerm_le_delta_pow hC hδ.1 (hr t) (hη t)).1)
    (summable_discountedValueEnvelope hC hδ hr)

/-! ### Boundary Witnesses and Repaired Separation Principle -/

/-- No `IsAdmissibleLiteral` policy can pick `optimalScaleStar r₀` at `t = 0` when `r₀ ≠ 0`, since
`IsAdmissibleLiteral` requires `σ 0 = 0` whereas `optimalScaleStar r₀ = r₀`. -/
theorem not_optimalScaleStar_of_isAdmissibleLiteral {K σ η : ℕ → ℝ}
    (hadm : IsAdmissibleLiteral K σ η) {r₀ : ℝ} (hr₀ : r₀ ≠ 0) :
    σ 0 ≠ optimalScaleStar r₀ := by
  rw [hadm.sigma_zero, optimalScaleStar_apply]; exact hr₀.symm

private lemma valueEnvelope_inducedAccuracy_le_iterate {C : ℝ → ℝ}
    (hC : IsAdmissibleSortingCost C) {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (β : ℝ)
    {K σ η : ℕ → ℝ} {r₀ : ℝ} (hr₀ : r₀ ∈ Ico (0 : ℝ) 1)
    (hpol : IsAdmissibleLiteral K σ η ∨ IsPosScalePolicy K σ η) (t : ℕ) :
    valueEnvelope C (inducedAccuracy lam β K σ η r₀ t) ≤
      valueEnvelope C ((invariantPhi lam β)^[t] r₀) := by
  have hr₀_Ioo : r₀ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr₀.1], hr₀.2⟩
  have hr_abs := (abs_inducedAccuracy_lt_one hlam β hr₀_Ioo hpol t).le
  have hphi_mem := iterate_invariantPhi_mem_Ico hlam β hr₀ t
  rw [← valueEnvelope_abs_eq]
  exact hC.monotoneOn_valueEnvelope_Icc ⟨abs_nonneg _, hr_abs⟩ ⟨hphi_mem.1, hphi_mem.2.le⟩
    (abs_inducedAccuracy_le_iterate_invariantPhi hlam β hr₀ hpol t)

/-- Concrete witness for the boundary discrepancy when `r₀ ∈ (0, 1)` under `IsAdmissibleLiteral`:
at `lam = 99/100, β = 1, δ = 9/10, κ = 4/10, C = barrierCost (4/10), r₀ = 1/2`, forcing `σ 0 = 0`
pushes `|r₁| ≤ Φ(0) < √(4/10) < Φ(1/2)`, so every `IsAdmissibleLiteral` policy strictly fails to
attain the `Φ^[t](1/2)` benchmark for every horizon `T ≥ 2` (and in infinite horizon whenever
summable). -/
theorem not_attained_benchmark_of_isAdmissibleLiteral {K σ η : ℕ → ℝ}
    (hadm : IsAdmissibleLiteral K σ η) :
    (∀ T, 2 ≤ T →
      partialWelfare (barrierCost (4 / 10)) (9 / 10)
        (inducedAccuracy (99 / 100) 1 K σ η (1 / 2)) η T <
        discountedValueSum (barrierCost (4 / 10)) (9 / 10)
          (fun t ↦ (invariantPhi (99 / 100) 1)^[t] (1 / 2))) ∧
    (Summable (fun t ↦ (9 / 10 : ℝ) ^ t * barrierCost (4 / 10) (η t)) →
      discountedWelfare (barrierCost (4 / 10)) (9 / 10)
        (inducedAccuracy (99 / 100) 1 K σ η (1 / 2)) η <
        discountedValueSum (barrierCost (4 / 10)) (9 / 10)
          (fun t ↦ (invariantPhi (99 / 100) 1)^[t] (1 / 2))) := by
  have hC := isAdmissibleSortingCost_barrierCost (by norm_num : (0 : ℝ) < 4 / 10)
  have hlam : (99 / 100 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hδ : (9 / 10 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hr₀ : (1 / 2 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hr₀_Ioo : (1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set r := inducedAccuracy (99 / 100) 1 K σ η (1 / 2)
  set rStar : ℕ → ℝ := fun t ↦ (invariantPhi (99 / 100) 1)^[t] (1 / 2)
  have hr_abs : ∀ t, |r t| ≤ 1 := fun t ↦
    (abs_inducedAccuracy_lt_one hlam 1 hr₀_Ioo (Or.inl hadm) t).le
  have hrStar_mem : ∀ t, rStar t ∈ Ico (0 : ℝ) 1 := iterate_invariantPhi_mem_Ico hlam 1 hr₀
  have hrStar_abs : ∀ t, |rStar t| ≤ 1 := fun t ↦ by
    rw [abs_of_nonneg (hrStar_mem t).1]; exact (hrStar_mem t).2.le
  have hr1_le_phi0 : |r 1| ≤ invariantPhi (99 / 100) 1 0 := by
    rw [show r 1 = transitionPsi (99 / 100) 1 (1 / 2) (K 0) (η 0) 0 by
      simp [r, inducedAccuracy_succ, inducedAccuracy_zero, hadm.sigma_zero]]
    exact abs_transitionPsi_zero_sigma_le hlam.1 1 hr₀_Ioo (hadm.eta_mem 0) (hadm.gain_pos 0)
  have hphi0_lt_sqrt : invariantPhi (99 / 100) 1 0 < Real.sqrt (4 / 10) := by
    rw [invariantPhi_zero_r]
    have hsq3 : Real.sqrt (1 ^ 2 + 2) ^ 2 = 3 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    exact (Real.lt_sqrt (div_nonneg (by norm_num) (Real.sqrt_pos.mpr (by norm_num)).le)).mpr
      (by rw [div_pow, hsq3]; norm_num)
  have hV1_zero : valueEnvelope (barrierCost (4 / 10)) (r 1) = 0 := by
    rw [valueEnvelope_barrierCost_eq_abs (by norm_num)]
    simp only [hr1_le_phi0.trans hphi0_lt_sqrt.le, ↓reduceIte]
  have hsqrt_lt_phi_half : Real.sqrt (4 / 10) < rStar 1 := by
    have hrad : rStar 1 = (99 / 100) * Real.sqrt ((1 / 2 : ℝ) ^ 2 +
        (1 - (1 / 2 : ℝ) ^ 2) ^ 2 / (1 ^ 2 + 2 * (1 - (1 / 2 : ℝ) ^ 2))) := by
      simp [rStar, invariantPhi_def]
    exact (Real.sqrt_lt' (iterate_invariantPhi_succ_mem_Ioo ⟨by norm_num, by norm_num⟩ 1 hr₀
      0).1).mpr (by
        change (4 / 10 : ℝ) < rStar 1 ^ 2
        rw [hrad, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
  have hVStar1_pos : 0 < valueEnvelope (barrierCost (4 / 10)) (rStar 1) := by
    rw [valueEnvelope_barrierCost_eq (by norm_num) (hrStar_mem 1).1]
    simp only [not_le.mpr hsqrt_lt_phi_half, ↓reduceIte]
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr hsqrt_lt_phi_half.ne')
  have hle_term : ∀ t : ℕ, discountedTerm (barrierCost (4 / 10)) (9 / 10) r η t ≤
      (9 / 10 : ℝ) ^ t * valueEnvelope (barrierCost (4 / 10)) (rStar t) := fun t ↦
    (discountedTerm_le_delta_pow hC hδ.1 (hr_abs t) (hadm.eta_mem t)).1.trans
      (mul_le_mul_of_nonneg_left
        (valueEnvelope_inducedAccuracy_le_iterate hC hlam 1 hr₀ (Or.inl hadm) t)
        (pow_nonneg hδ.1 t))
  have hlt_one : discountedTerm (barrierCost (4 / 10)) (9 / 10) r η 1 <
      (9 / 10 : ℝ) ^ 1 * valueEnvelope (barrierCost (4 / 10)) (rStar 1) := by
    have h1 := (discountedTerm_le_delta_pow hC hδ.1 (hr_abs 1) (hadm.eta_mem 1)).1
    rw [hV1_zero, mul_zero] at h1; exact h1.trans_lt (mul_pos (by norm_num) hVStar1_pos)
  refine ⟨fun T hT ↦ ?_, fun hcost ↦ ?_⟩
  · rw [partialWelfare_def, discountedValueSum_def]
    exact (Finset.sum_lt_sum (fun t _ ↦ hle_term t)
      ⟨1, Finset.mem_range.mpr (by omega), hlt_one⟩).trans_le
      ((summable_discountedValueEnvelope hC hδ hrStar_abs).sum_le_tsum (Finset.range T)
        fun t _ ↦ mul_nonneg (pow_nonneg hδ.1 t) (hC.valueEnvelope_nonneg (rStar t)))
  · rw [discountedWelfare_def, discountedValueSum_def]
    exact (summable_discountedTerm_of_summable_cost hδ hr_abs hadm.eta_mem hcost).tsum_lt_tsum
      hle_term hlt_one (summable_discountedValueEnvelope hC hδ hrStar_abs)

/-- Concrete witness for the boundary discrepancy at `r₀ = 0` over positive-scale policies:
for `0 < lam` and `η ∈ [0, 1)`, no `(K, σ) ∈ (0, ∞)²` attains `invariantPhi lam β 0`, and the
one-step transition `transitionPsi lam β 0 · η ·` has no maximizer on `(0, ∞)²`. -/
theorem no_oneStep_maximizer_at_zero_of_pos_scale {lam β η : ℝ} (hlam : 0 < lam)
    (hη : η ∈ Ico (0 : ℝ) 1) :
    (∀ K > 0, ∀ σ > 0, transitionPsi lam β 0 K η σ < invariantPhi lam β 0) ∧
      ¬ ∃ p ∈ {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2},
        IsMaxOn (fun q : ℝ × ℝ ↦ transitionPsi lam β 0 q.1 η q.2)
          {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2} p := by
  refine ⟨fun K _ σ hσ ↦ transitionPsi_zero_r_pos_sigma_lt hlam β hη hσ K, ?_⟩
  rintro ⟨⟨K, σ⟩, ⟨hK, hσ⟩, hmax⟩
  have hunit : ∀ σ' : ℝ, 0 < σ' →
      transitionPsi lam β 0 1 η σ' = lam / Real.sqrt (σ' ^ 2 + β ^ 2 + 2) := fun σ' _ ↦ by
    rw [transitionPsi_def, transitionNum_def, preScalingVar_def]; ring_nf
  set y := transitionPsi lam β 0 K η σ
  have hy_lt : y < lam / Real.sqrt (β ^ 2 + 2) := by
    simpa [invariantPhi_zero_r] using transitionPsi_zero_r_pos_sigma_lt hlam β hη hσ K
  by_cases hy0 : y ≤ 0
  · have hpos1 : 0 < transitionPsi lam β 0 1 η 1 := by
      rw [hunit 1 one_pos]; exact div_pos hlam (Real.sqrt_pos.mpr (by positivity))
    have hle := hmax (⟨one_pos, one_pos⟩ : ((1 : ℝ), (1 : ℝ)) ∈ {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2})
    change transitionPsi lam β 0 1 η 1 ≤ y at hle
    linarith
  · have hy_pos : 0 < y := lt_of_not_ge hy0
    have hden0_pos : 0 < Real.sqrt (β ^ 2 + 2) := Real.sqrt_pos.mpr (by positivity)
    have hsq_lt : (β ^ 2 + 2) * y ^ 2 < lam ^ 2 := by
      have hsq : (y * Real.sqrt (β ^ 2 + 2)) ^ 2 < lam ^ 2 :=
        by nlinarith [mul_pos hy_pos hden0_pos, (lt_div_iff₀ hden0_pos).mp hy_lt]
      rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq; linarith
    set d : ℝ := lam ^ 2 / y ^ 2 - (β ^ 2 + 2)
    have hd_pos : 0 < d := by
      dsimp [d]; rw [sub_pos, lt_div_iff₀ (sq_pos_of_pos hy_pos)]; exact hsq_lt
    set σ' : ℝ := Real.sqrt (d / 2)
    have hσ'_pos : 0 < σ' := Real.sqrt_pos.mpr (by positivity)
    have hrad_lt : σ' ^ 2 + β ^ 2 + 2 < (lam / y) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; dsimp [d]; field_simp [hy_pos.ne']; linarith
    have hsqrt_lt := (Real.sqrt_lt' (div_pos hlam hy_pos)).mpr hrad_lt
    have hgt : y < transitionPsi lam β 0 1 η σ' := by
      rw [hunit σ' hσ'_pos]
      exact (lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr
        (by linarith [(lt_div_iff₀ hy_pos).mp hsqrt_lt])
    have hle := hmax (⟨one_pos, hσ'_pos⟩ : (1, σ') ∈ {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2})
    change transitionPsi lam β 0 1 η σ' ≤ y at hle
    linarith

/-! #### Repaired Separation Principle — Formulation A (`r₀ ∈ (0, 1)`, Positive Scale) -/

/-- Optimal separated Kalman gain sequence `K_t^* = K^*(Φ^[t] r₀)`. -/
noncomputable def optGainSeq (lam β r₀ : ℝ) (t : ℕ) : ℝ :=
  kalmanGainStar β ((invariantPhi lam β)^[t] r₀)
theorem optGainSeq_def (lam β r₀ : ℝ) (t : ℕ) :
    optGainSeq lam β r₀ t = kalmanGainStar β ((invariantPhi lam β)^[t] r₀) := by rfl

/-- Optimal separated rating dispersion sequence `σ_t^* = σ^*(Φ^[t] r₀)`. -/
noncomputable def optScaleSeq (lam β r₀ : ℝ) (t : ℕ) : ℝ :=
  optimalScaleStar ((invariantPhi lam β)^[t] r₀)
theorem optScaleSeq_def (lam β r₀ : ℝ) (t : ℕ) :
    optScaleSeq lam β r₀ t = optimalScaleStar ((invariantPhi lam β)^[t] r₀) := by rfl

@[simp, grind =] theorem optScaleSeq_apply (lam β r₀ : ℝ) (t : ℕ) :
    optScaleSeq lam β r₀ t = (invariantPhi lam β)^[t] r₀ := by
  rw [optScaleSeq_def, optimalScaleStar_apply]

/-- Separated myopic optimal matchmaking policy `η_t^* ∈ argmax_{η ∈ [0, 1)} U(Φ^[t] r₀, η)`
selected period-by-period from `hC.exists_isMaxOn_instNetUtility`. -/
noncomputable def optMatchingPolicy (C : ℝ → ℝ) (hC : IsAdmissibleSortingCost C)
    (lam β r₀ : ℝ) (t : ℕ) : ℝ :=
  Classical.choose (hC.exists_isMaxOn_instNetUtility ((invariantPhi lam β)^[t] r₀))

/-- Admissibility `optMatchingPolicy C hC lam β r₀ t ∈ [0, 1)`. -/
theorem optMatchingPolicy_mem (C : ℝ → ℝ) (hC : IsAdmissibleSortingCost C) (lam β r₀ : ℝ) (t : ℕ) :
    optMatchingPolicy C hC lam β r₀ t ∈ Ico (0 : ℝ) 1 :=
  (Classical.choose_spec (hC.exists_isMaxOn_instNetUtility ((invariantPhi lam β)^[t] r₀))).1

/-- Myopic global optimality of `optMatchingPolicy C hC lam β r₀ t` on `[0, 1)`. -/
theorem optMatchingPolicy_isMaxOn (C : ℝ → ℝ) (hC : IsAdmissibleSortingCost C)
    (lam β r₀ : ℝ) (t : ℕ) :
    IsMaxOn (instNetUtility C ((invariantPhi lam β)^[t] r₀)) (Ico 0 1)
      (optMatchingPolicy C hC lam β r₀ t) :=
  (Classical.choose_spec (hC.exists_isMaxOn_instNetUtility ((invariantPhi lam β)^[t] r₀))).2.1

/-- Instantaneous utility attainment `U(Φ^[t] r₀, η_t^*) = V(Φ^[t] r₀)`. -/
theorem optMatchingPolicy_utility_eq (C : ℝ → ℝ) (hC : IsAdmissibleSortingCost C)
    (lam β r₀ : ℝ) (t : ℕ) :
    instNetUtility C ((invariantPhi lam β)^[t] r₀) (optMatchingPolicy C hC lam β r₀ t) =
      valueEnvelope C ((invariantPhi lam β)^[t] r₀) :=
  (Classical.choose_spec
    (hC.exists_isMaxOn_instNetUtility ((invariantPhi lam β)^[t] r₀))).2.2.symm

/-- For `lam ∈ (0, 1]`, `r₀ ∈ (0, 1)`, and any admissible sorting cost `C`, the separated triple
`(optGainSeq, optScaleSeq, optMatchingPolicy)` satisfies `IsPosScalePolicy`. -/
theorem isPosScalePolicy_separated {lam : ℝ} (hlam : lam ∈ Ioc (0 : ℝ) 1) (β : ℝ) {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) {C : ℝ → ℝ} (hC : IsAdmissibleSortingCost C) :
    IsPosScalePolicy (optGainSeq lam β r₀) (optScaleSeq lam β r₀)
      (optMatchingPolicy C hC lam β r₀) := fun t ↦ by
  have hm := iterate_invariantPhi_mem_Ioo_of_pos hlam β hr₀ t
  exact ⟨by rw [optGainSeq_def]; exact kalmanGainStar_pos β ⟨by linarith [hm.1], hm.2⟩,
    by rw [optScaleSeq_apply]; exact hm.1, optMatchingPolicy_mem C hC lam β r₀ t⟩

/-- Under optimal filtering `(optGainSeq, optScaleSeq)`, the induced accuracy sequence collapses to
`(invariantPhi lam β)^[t] r₀` independently of the entire matchmaking policy `η`. -/
theorem inducedAccuracy_separated {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (β : ℝ) {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo (-1 : ℝ) 1) (η : ℕ → ℝ) (t : ℕ) :
    inducedAccuracy lam β (optGainSeq lam β r₀) (optScaleSeq lam β r₀) η r₀ t =
      (invariantPhi lam β)^[t] r₀ := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [inducedAccuracy_succ, ih, Function.iterate_succ_apply', optGainSeq_def, optScaleSeq_def]
    have hmem : (invariantPhi lam β)^[k] r₀ ∈ Ioo (-1 : ℝ) 1 := by
      cases k with
      | zero => simpa using hr₀
      | succ m =>
        have h0 : invariantPhi lam β r₀ ∈ Ico (0 : ℝ) 1 :=
          ⟨invariantPhi_nonneg hlam.1 β r₀, invariantPhi_lt_one hlam.1 hlam.2 β hr₀⟩
        have hIco := iterate_invariantPhi_mem_Ico hlam β h0 m
        rw [← Function.iterate_succ_apply] at hIco
        exact ⟨by linarith [hIco.1], hIco.2⟩
    exact transitionPsi_kalmanGainStar_optimalScaleStar lam β hmem (η k)

/-- Summability of the discounted sorting cost series under `optMatchingPolicy`. -/
theorem summable_separated_cost {C : ℝ → ℝ} (hC : IsAdmissibleSortingCost C) {δ lam : ℝ}
    (hδ : δ ∈ Ico (0 : ℝ) 1) (hlam : lam ∈ Icc (0 : ℝ) 1) (β : ℝ) {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ico (0 : ℝ) 1) :
    Summable (fun t : ℕ ↦ δ ^ t * C (optMatchingPolicy C hC lam β r₀ t)) := by
  refine Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (pow_nonneg hδ.1 t)
    (hC.nonneg _ (optMatchingPolicy_mem C hC lam β r₀ t))) (fun t ↦ ?_)
    (summable_geometric_of_lt_one hδ.1 hδ.2)
  have hmem := iterate_invariantPhi_mem_Ico hlam β hr₀ t
  have hη := optMatchingPolicy_mem C hC lam β r₀ t
  have hutil : 0 ≤ instNetUtility C ((invariantPhi lam β)^[t] r₀)
      (optMatchingPolicy C hC lam β r₀ t) := by
    rw [optMatchingPolicy_utility_eq]; exact hC.valueEnvelope_nonneg _
  rw [instNetUtility_def] at hutil
  have hr2 : ((invariantPhi lam β)^[t] r₀) ^ 2 ≤ 1 := by nlinarith [hmem.1, hmem.2]
  have hmul : optMatchingPolicy C hC lam β r₀ t * ((invariantPhi lam β)^[t] r₀) ^ 2 ≤ 1 := by
    nlinarith [hη.1, hη.2, hr2]
  simpa using mul_le_mul_of_nonneg_left (show C _ ≤ 1 by linarith) (pow_nonneg hδ.1 t)

/-- Exact evaluation of `discountedWelfare` for the separated optimal policy as
`discountedValueSum C δ (fun t ↦ (invariantPhi lam β)^[t] r₀)`. -/
theorem discountedWelfare_separated_eq {C : ℝ → ℝ} (hC : IsAdmissibleSortingCost C) {δ lam : ℝ}
    (hlam : lam ∈ Icc (0 : ℝ) 1) (β : ℝ) {r₀ : ℝ} (hr₀ : r₀ ∈ Ico (0 : ℝ) 1) :
    discountedWelfare C δ
        (inducedAccuracy lam β (optGainSeq lam β r₀) (optScaleSeq lam β r₀)
          (optMatchingPolicy C hC lam β r₀) r₀)
        (optMatchingPolicy C hC lam β r₀) =
      discountedValueSum C δ (fun t ↦ (invariantPhi lam β)^[t] r₀) := by
  have hr₀_Ioo : r₀ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr₀.1], hr₀.2⟩
  rw [discountedWelfare_def, discountedValueSum_def]
  congr 1; ext t
  rw [discountedTerm_def, inducedAccuracy_separated hlam β hr₀_Ioo, optMatchingPolicy_utility_eq]

private lemma partialWelfare_le_partialValueSum_iterate {C : ℝ → ℝ}
    (hC : IsAdmissibleSortingCost C) {δ lam : ℝ} (hδ : 0 ≤ δ) (hlam : lam ∈ Icc (0 : ℝ) 1)
    (β : ℝ) {K σ η : ℕ → ℝ} {r₀ : ℝ} (hr₀ : r₀ ∈ Ico (0 : ℝ) 1)
    (hpol : IsAdmissibleLiteral K σ η ∨ IsPosScalePolicy K σ η)
    (hη : ∀ t, η t ∈ Ico (0 : ℝ) 1) (T : ℕ) :
    partialWelfare C δ (inducedAccuracy lam β K σ η r₀) η T ≤
      ∑ t ∈ Finset.range T, δ ^ t * valueEnvelope C ((invariantPhi lam β)^[t] r₀) := by
  rw [partialWelfare_def]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  rw [discountedTerm_def]
  exact mul_le_mul_of_nonneg_left ((hC.instNetUtility_le_valueEnvelope _ (hη t)).trans
    (valueEnvelope_inducedAccuracy_le_iterate hC hlam β hr₀ hpol t)) (pow_nonneg hδ t)

private lemma discountedWelfare_le_discountedValueSum_iterate {C : ℝ → ℝ}
    (hC : IsAdmissibleSortingCost C) {δ lam : ℝ} (hδ : δ ∈ Ico (0 : ℝ) 1)
    (hlam : lam ∈ Icc (0 : ℝ) 1) (β : ℝ) {K σ η : ℕ → ℝ} {r₀ : ℝ} (hr₀ : r₀ ∈ Ico (0 : ℝ) 1)
    (hpol : IsAdmissibleLiteral K σ η ∨ IsPosScalePolicy K σ η)
    (hη : ∀ t, η t ∈ Ico (0 : ℝ) 1) (hcost : Summable (fun t : ℕ ↦ δ ^ t * C (η t))) :
    discountedWelfare C δ (inducedAccuracy lam β K σ η r₀) η ≤
      discountedValueSum C δ (fun t ↦ (invariantPhi lam β)^[t] r₀) := by
  have hr₀_Ioo : r₀ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr₀.1], hr₀.2⟩
  have hr_abs : ∀ t, |inducedAccuracy lam β K σ η r₀ t| ≤ 1 := fun t ↦
    (abs_inducedAccuracy_lt_one hlam β hr₀_Ioo hpol t).le
  have hrStar_abs : ∀ t, |(invariantPhi lam β)^[t] r₀| ≤ 1 := fun t ↦ by
    have hm := iterate_invariantPhi_mem_Ico hlam β hr₀ t
    rw [abs_of_nonneg hm.1]; exact hm.2.le
  refine (discountedWelfare_le_discountedValueSum hC hδ hr_abs hη hcost).trans ?_
  rw [discountedValueSum_def, discountedValueSum_def]
  exact (summable_discountedValueEnvelope hC hδ hr_abs).tsum_le_tsum
    (fun t ↦ mul_le_mul_of_nonneg_left
      (valueEnvelope_inducedAccuracy_le_iterate hC hlam β hr₀ hpol t) (pow_nonneg hδ.1 t))
    (summable_discountedValueEnvelope hC hδ hrStar_abs)

/-- Finite-horizon optimality of `(optGainSeq, optScaleSeq, optMatchingPolicy)` over every
`IsPosScalePolicy` policy (without extra summability restrictions on `C(η_t)`). -/
theorem partialWelfare_le_separated {C : ℝ → ℝ} (hC : IsAdmissibleSortingCost C) {δ lam : ℝ}
    (hδ : 0 ≤ δ) (hlam : lam ∈ Ioc (0 : ℝ) 1) (β : ℝ) {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1)
    {K σ η : ℕ → ℝ} (hpol : IsPosScalePolicy K σ η) (T : ℕ) :
    partialWelfare C δ (inducedAccuracy lam β K σ η r₀) η T ≤
      partialWelfare C δ
        (inducedAccuracy lam β (optGainSeq lam β r₀) (optScaleSeq lam β r₀)
          (optMatchingPolicy C hC lam β r₀) r₀)
        (optMatchingPolicy C hC lam β r₀) T := by
  have hlam_Icc : lam ∈ Icc (0 : ℝ) 1 := ⟨hlam.1.le, hlam.2⟩
  refine (partialWelfare_le_partialValueSum_iterate hC hδ hlam_Icc β ⟨hr₀.1.le, hr₀.2⟩
    (Or.inr hpol) hpol.eta_mem T).trans_eq ?_
  rw [partialWelfare_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [discountedTerm_def, inducedAccuracy_separated hlam_Icc β ⟨by linarith [hr₀.1], hr₀.2⟩,
    optMatchingPolicy_utility_eq]

/-- Infinite-horizon optimality of `(optGainSeq, optScaleSeq, optMatchingPolicy)` over every
`IsPosScalePolicy` policy whose discounted sorting cost series is summable. -/
theorem discountedWelfare_le_separated {C : ℝ → ℝ} (hC : IsAdmissibleSortingCost C) {δ lam : ℝ}
    (hδ : δ ∈ Ico (0 : ℝ) 1) (hlam : lam ∈ Ioc (0 : ℝ) 1) (β : ℝ) {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) {K σ η : ℕ → ℝ} (hpol : IsPosScalePolicy K σ η)
    (hcost : Summable (fun t : ℕ ↦ δ ^ t * C (η t))) :
    discountedWelfare C δ (inducedAccuracy lam β K σ η r₀) η ≤
      discountedWelfare C δ
        (inducedAccuracy lam β (optGainSeq lam β r₀) (optScaleSeq lam β r₀)
          (optMatchingPolicy C hC lam β r₀) r₀)
        (optMatchingPolicy C hC lam β r₀) := by
  have hlam_Icc : lam ∈ Icc (0 : ℝ) 1 := ⟨hlam.1.le, hlam.2⟩
  have hr₀_Ico : r₀ ∈ Ico (0 : ℝ) 1 := ⟨hr₀.1.le, hr₀.2⟩
  rw [discountedWelfare_separated_eq hC hlam_Icc β hr₀_Ico]
  exact discountedWelfare_le_discountedValueSum_iterate hC hδ hlam_Icc β hr₀_Ico
    (Or.inr hpol) hpol.eta_mem hcost

/-- Equality `|transitionPsi lam β r K η σ| = invariantPhi lam β r` for `0 < lam`, `r ∈ (0, 1)`,
`η ∈ [0, 1)`, and `0 < σ` holds if and only if `(K, σ) = (kalmanGainStar β r, optimalScaleStar r)`
(forcing positive sign of `transitionPsi`). -/
theorem abs_transitionPsi_eq_invariantPhi_iff_of_pos {lam : ℝ} (hlam : 0 < lam) (β : ℝ)
    {r η K σ : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hη : η ∈ Ico (0 : ℝ) 1) (hσ : 0 < σ) :
    |transitionPsi lam β r K η σ| = invariantPhi lam β r ↔
      K = kalmanGainStar β r ∧ σ = optimalScaleStar r := by
  have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  refine ⟨fun heq ↦ ?_, fun ⟨hK, hσ_eq⟩ ↦ ?_⟩
  · have hσr : σ = r := by
      by_contra hne
      exact (abs_transitionPsi_lt_invariantPhi_of_ne hlam β hr' hη hσ hne K).ne heq
    rw [hσr] at heq hσ
    have hvar := preScalingVar_pos β K hσ (abs_lt.mpr hr').le hη
    have hD : 0 < β ^ 2 + 2 * (1 - r ^ 2) := by nlinarith [sq_nonneg r, hr.2, sq_nonneg β]
    have hrad : 0 ≤ r ^ 2 + (1 - r ^ 2) ^ 2 / (β ^ 2 + 2 * (1 - r ^ 2)) := by positivity
    have hratio : transitionNum r K η r ^ 2 / preScalingVar β r K η r = maxKVarRatio β r η r := by
      have hsq_eq : transitionPsi lam β r K η r ^ 2 = invariantPhi lam β r ^ 2 := by
        rw [← sq_abs, heq]
      rw [maxKVarRatio_self β η hr']
      rw [transitionPsi_def, invariantPhi_def, div_pow, mul_pow, Real.sq_sqrt hvar.le,
        mul_pow, Real.sq_sqrt hrad] at hsq_eq
      exact mul_left_cancel₀ (pow_ne_zero 2 hlam.ne') (by
        linarith [show lam ^ 2 * (transitionNum r K η r ^ 2 / preScalingVar β r K η r) =
          lam ^ 2 * transitionNum r K η r ^ 2 / preScalingVar β r K η r by ring])
    have hKeq := (sq_transitionNum_div_preScalingVar_eq_iff_optKForSigma β K hσ
      ⟨hr.1.le, hr.2⟩ hη).mp hratio
    rw [optKForSigma_self hr.1.ne'] at hKeq
    exact ⟨hKeq, hσr.trans (optimalScaleStar_apply r).symm⟩
  · rw [hK, hσ_eq, transitionPsi_kalmanGainStar_optimalScaleStar lam β hr' η,
      abs_of_nonneg (invariantPhi_nonneg hlam.le β r)]

/-- Uniqueness along greedy one-step maximization: if `K, σ, η` is `IsPosScalePolicy` and
`(K t, σ t)` maximizes `transitionPsi lam β (r t) (·) (η t) (·)` on `(0, ∞)²` at every step,
then `r t = (invariantPhi lam β)^[t] r₀`, `K t = optGainSeq lam β r₀ t`, and
`σ t = optScaleSeq lam β r₀ t` for all `t`. -/
theorem eq_separated_filtering_of_oneStep_max {lam : ℝ} (hlam : lam ∈ Ioc (0 : ℝ) 1) (β : ℝ)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) {K σ η : ℕ → ℝ} (hpol : IsPosScalePolicy K σ η)
    (hstep : ∀ t, IsMaxOn (fun q : ℝ × ℝ ↦ transitionPsi lam β
        (inducedAccuracy lam β K σ η r₀ t) q.1 (η t) q.2)
        {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2} (K t, σ t)) :
    ∀ t, inducedAccuracy lam β K σ η r₀ t = (invariantPhi lam β)^[t] r₀ ∧
      K t = optGainSeq lam β r₀ t ∧ σ t = optScaleSeq lam β r₀ t := by
  intro t
  have hstep_at : ∀ s, inducedAccuracy lam β K σ η r₀ s = (invariantPhi lam β)^[s] r₀ →
      K s = optGainSeq lam β r₀ s ∧ σ s = optScaleSeq lam β r₀ s := fun s hs ↦ by
    have hmem := iterate_invariantPhi_mem_Ioo_of_pos hlam β hr₀ s
    have heq := (transitionPsi_existsUnique_maximizer hlam.1 β hmem (hpol.eta_mem s)).unique
      ⟨⟨hpol.gain_pos s, hpol.sigma_pos s⟩, by simpa [hs] using hstep s⟩
      ⟨⟨kalmanGainStar_pos β ⟨by linarith [hmem.1], hmem.2⟩, optimalScaleStar_pos hmem.1⟩,
        transitionPsi_isMaxOn hlam.1.le β hmem (hpol.eta_mem s)⟩
    exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  have hr_eq : ∀ s, inducedAccuracy lam β K σ η r₀ s = (invariantPhi lam β)^[s] r₀ := fun s ↦ by
    induction s with
    | zero => simp
    | succ k ih =>
      obtain ⟨hK_eq, hσ_eq⟩ := hstep_at k ih
      have hmem := iterate_invariantPhi_mem_Ioo_of_pos hlam β hr₀ k
      rw [inducedAccuracy_succ, ih, hK_eq, hσ_eq, optGainSeq_def, optScaleSeq_def,
        Function.iterate_succ_apply']
      exact transitionPsi_kalmanGainStar_optimalScaleStar lam β ⟨by linarith [hmem.1], hmem.2⟩
        (η k)
  exact ⟨hr_eq t, (hstep_at t (hr_eq t)).1, (hstep_at t (hr_eq t)).2⟩

/-- Uniqueness of optimal filtering controls from global discounted welfare optimality whenever
`0 < δ < 1`, `0 < lam ≤ 1`, `r₀ ∈ (0, 1)`, and `valueEnvelope C` strictly separates
`[0, Φ^[t+1] r₀)` from `Φ^[t+1] r₀` at every period. -/
theorem eq_separated_filtering_of_discountedWelfare_eq {C : ℝ → ℝ} (hC : IsAdmissibleSortingCost C)
    {δ lam : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (hlam : lam ∈ Ioc (0 : ℝ) 1) (β : ℝ) {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1)
    (hV_sep : ∀ t, ∀ x ∈ Ico (0 : ℝ) ((invariantPhi lam β)^[t + 1] r₀),
      valueEnvelope C x < valueEnvelope C ((invariantPhi lam β)^[t + 1] r₀))
    {K σ η : ℕ → ℝ} (hpol : IsPosScalePolicy K σ η)
    (hcost : Summable (fun t : ℕ ↦ δ ^ t * C (η t)))
    (hopt : discountedWelfare C δ (inducedAccuracy lam β K σ η r₀) η =
      discountedValueSum C δ (fun t ↦ (invariantPhi lam β)^[t] r₀)) :
    ∀ t, inducedAccuracy lam β K σ η r₀ t = (invariantPhi lam β)^[t] r₀ ∧
      K t = optGainSeq lam β r₀ t ∧ σ t = optScaleSeq lam β r₀ t ∧
      IsMaxOn (instNetUtility C ((invariantPhi lam β)^[t] r₀)) (Ico 0 1) (η t) := by
  have hlam_Icc : lam ∈ Icc (0 : ℝ) 1 := ⟨hlam.1.le, hlam.2⟩
  have hδ_Ico : δ ∈ Ico (0 : ℝ) 1 := ⟨hδ.1.le, hδ.2⟩
  have hr₀_Ico : r₀ ∈ Ico (0 : ℝ) 1 := ⟨hr₀.1.le, hr₀.2⟩
  have hr₀_Ioo : r₀ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr₀.1], hr₀.2⟩
  set r := inducedAccuracy lam β K σ η r₀
  set rStar : ℕ → ℝ := fun t ↦ (invariantPhi lam β)^[t] r₀
  have hr_abs : ∀ t, |r t| ≤ 1 := fun t ↦
    (abs_inducedAccuracy_lt_one hlam_Icc β hr₀_Ioo (Or.inr hpol) t).le
  have hrStar_abs : ∀ t, |rStar t| ≤ 1 := fun t ↦ by
    have hm := iterate_invariantPhi_mem_Ico hlam_Icc β hr₀_Ico t
    rw [abs_of_nonneg hm.1]; exact hm.2.le
  have hle_term : ∀ t : ℕ, discountedTerm C δ r η t ≤ δ ^ t * valueEnvelope C (rStar t) := fun t ↦
    (discountedTerm_le_delta_pow hC hδ.1.le (hr_abs t) (hpol.eta_mem t)).1.trans
      (mul_le_mul_of_nonneg_left
        (valueEnvelope_inducedAccuracy_le_iterate hC hlam_Icc β hr₀_Ico (Or.inr hpol) t)
        (pow_nonneg hδ.1.le t))
  have hterm_eq : ∀ t : ℕ, discountedTerm C δ r η t = δ ^ t * valueEnvelope C (rStar t) := by
    by_contra hne; push Not at hne; obtain ⟨t₀, ht₀⟩ := hne
    have hlt := (summable_discountedTerm_of_summable_cost hδ_Ico hr_abs hpol.eta_mem
      hcost).tsum_lt_tsum hle_term (lt_of_le_of_ne (hle_term t₀) ht₀)
      (summable_discountedValueEnvelope hC hδ_Ico hrStar_abs)
    rw [← discountedWelfare_def, ← discountedValueSum_def] at hlt; linarith
  have hval_eq : ∀ t : ℕ, valueEnvelope C (r t) = valueEnvelope C (rStar t) := fun t ↦ by
    have hpow : 0 < δ ^ t := pow_pos hδ.1 t
    have h1 := (discountedTerm_le_delta_pow hC hδ.1.le (hr_abs t) (hpol.eta_mem t)).1
    have h2 := mul_le_mul_of_nonneg_left
      (valueEnvelope_inducedAccuracy_le_iterate hC hlam_Icc β hr₀_Ico (Or.inr hpol) t) hpow.le
    rw [discountedTerm_def] at h1
    have h3 := hterm_eq t; rw [discountedTerm_def] at h3
    exact mul_left_cancel₀ hpow.ne' (by linarith)
  have habs_succ_eq : ∀ t : ℕ, |r (t + 1)| = rStar (t + 1) := fun t ↦ by
    have hdom :=
      abs_inducedAccuracy_le_iterate_invariantPhi hlam_Icc β hr₀_Ico (Or.inr hpol) (t + 1)
    by_contra hne
    have hsep := hV_sep t |r (t + 1)| ⟨abs_nonneg _, lt_of_le_of_ne hdom hne⟩
    rw [valueEnvelope_abs_eq, hval_eq (t + 1)] at hsep
    exact (lt_irrefl _) hsep
  have hr_only : ∀ t : ℕ, r t = rStar t := fun t ↦ by
    induction t with
    | zero => simp [r, rStar]
    | succ k ih =>
      have hmem := iterate_invariantPhi_mem_Ioo_of_pos hlam β hr₀ k
      have hsucc := habs_succ_eq k
      have hstep_eq : r (k + 1) = transitionPsi lam β (r k) (K k) (η k) (σ k) :=
        inducedAccuracy_succ lam β K σ η r₀ k
      rw [hstep_eq, ih] at hsucc
      have hKS := (abs_transitionPsi_eq_invariantPhi_iff_of_pos hlam.1 β hmem
        (hpol.eta_mem k) (hpol.sigma_pos k)).mp
          (by simpa [rStar, Function.iterate_succ_apply'] using hsucc)
      rw [hstep_eq, ih, hKS.1, hKS.2]
      simpa [rStar, Function.iterate_succ_apply'] using
        transitionPsi_kalmanGainStar_optimalScaleStar lam β ⟨by linarith [hmem.1], hmem.2⟩ (η k)
  intro t
  have hmem := iterate_invariantPhi_mem_Ioo_of_pos hlam β hr₀ t
  have hsucc := habs_succ_eq t
  have hstep_eq : r (t + 1) = transitionPsi lam β (r t) (K t) (η t) (σ t) :=
    inducedAccuracy_succ lam β K σ η r₀ t
  rw [hstep_eq, hr_only t] at hsucc
  have hKS := (abs_transitionPsi_eq_invariantPhi_iff_of_pos hlam.1 β hmem
    (hpol.eta_mem t) (hpol.sigma_pos t)).mp
      (by simpa [rStar, Function.iterate_succ_apply'] using hsucc)
  refine ⟨hr_only t, hKS.1, hKS.2, fun η' hη' ↦ ?_⟩
  have h1 := hterm_eq t; rw [discountedTerm_def, hr_only t] at h1
  rw [mul_left_cancel₀ (pow_pos hδ.1 t).ne' h1]
  exact hC.instNetUtility_le_valueEnvelope (rStar t) hη'

/-- Corollary of `eq_separated_filtering_of_discountedWelfare_eq` when `valueEnvelope C` is
strictly increasing on `[0, 1]`. -/
theorem eq_separated_filtering_of_strictMono_valueEnvelope {C : ℝ → ℝ}
    (hC : IsAdmissibleSortingCost C) (hV_strict : StrictMonoOn (valueEnvelope C) (Icc 0 1))
    {δ lam : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (hlam : lam ∈ Ioc (0 : ℝ) 1) (β : ℝ) {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) {K σ η : ℕ → ℝ} (hpol : IsPosScalePolicy K σ η)
    (hcost : Summable (fun t : ℕ ↦ δ ^ t * C (η t)))
    (hopt : discountedWelfare C δ (inducedAccuracy lam β K σ η r₀) η =
      discountedValueSum C δ (fun t ↦ (invariantPhi lam β)^[t] r₀)) :
    ∀ t, inducedAccuracy lam β K σ η r₀ t = (invariantPhi lam β)^[t] r₀ ∧
      K t = optGainSeq lam β r₀ t ∧ σ t = optScaleSeq lam β r₀ t ∧
      IsMaxOn (instNetUtility C ((invariantPhi lam β)^[t] r₀)) (Ico 0 1) (η t) :=
  eq_separated_filtering_of_discountedWelfare_eq hC hδ hlam β hr₀ (fun t _ hx ↦
    let hm := iterate_invariantPhi_mem_Ioo_of_pos hlam β hr₀ (t + 1)
    hV_strict ⟨hx.1, hx.2.le.trans hm.2.le⟩ ⟨hm.1.le, hm.2.le⟩ hx.2) hpol hcost hopt

/-- Asymptotic convergence of the separated optimal accuracy sequence to `equilibriumAccuracy lam β`
for `lam ∈ (0, 1)`, `β ≠ 0`, and `r₀ ∈ [0, 1)`. -/
theorem tendsto_inducedAccuracy_separated {lam β : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (hβ : β ≠ 0)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Ico (0 : ℝ) 1) (η : ℕ → ℝ) :
    Tendsto (inducedAccuracy lam β (optGainSeq lam β r₀) (optScaleSeq lam β r₀) η r₀) atTop
      (𝓝 (equilibriumAccuracy lam β)) := by
  have heq : inducedAccuracy lam β (optGainSeq lam β r₀) (optScaleSeq lam β r₀) η r₀ =
      fun t ↦ (invariantPhi lam β)^[t] r₀ := by
    ext t; exact inducedAccuracy_separated ⟨hlam.1.le, hlam.2.le⟩ β ⟨by linarith [hr₀.1], hr₀.2⟩ η t
  rw [heq]; exact tendsto_iterate_invariantPhi_Ico hlam hβ hr₀

/-- Under the queueing barrier cost `barrierCost κ` (`0 < κ`), `optMatchingPolicy` coincides
everywhere with `optimalMatchmaking κ ((invariantPhi lam β)^[t] r₀)`. -/
theorem optMatchingPolicy_barrierCost_eq {κ lam : ℝ} (hκ : 0 < κ) (hlam : lam ∈ Icc (0 : ℝ) 1)
    (β : ℝ) {r₀ : ℝ} (hr₀ : r₀ ∈ Ico (0 : ℝ) 1) (t : ℕ) :
    optMatchingPolicy (barrierCost κ) (isAdmissibleSortingCost_barrierCost hκ) lam β r₀ t =
      optimalMatchmaking κ ((invariantPhi lam β)^[t] r₀) :=
  eq_optimalMatchmaking_of_isMaxOn_barrierCost hκ (iterate_invariantPhi_mem_Ico hlam β hr₀ t).1
    (optMatchingPolicy_mem _ (isAdmissibleSortingCost_barrierCost hκ) lam β r₀ t)
    (optMatchingPolicy_isMaxOn _ (isAdmissibleSortingCost_barrierCost hκ) lam β r₀ t)

/-- Asymptotic convergence of the separated optimal matchmaking policy under `barrierCost κ` to
`optimalMatchmaking κ (equilibriumAccuracy lam β)`. -/
theorem tendsto_optMatchingPolicy_barrierCost {κ lam β : ℝ} (hκ : 0 < κ)
    (hlam : lam ∈ Ioo (0 : ℝ) 1) (hβ : β ≠ 0) {r₀ : ℝ} (hr₀ : r₀ ∈ Ico (0 : ℝ) 1) :
    Tendsto (optMatchingPolicy (barrierCost κ) (isAdmissibleSortingCost_barrierCost hκ)
        lam β r₀) atTop (𝓝 (optimalMatchmaking κ (equilibriumAccuracy lam β))) := by
  have heq : optMatchingPolicy (barrierCost κ) (isAdmissibleSortingCost_barrierCost hκ)
      lam β r₀ = fun t ↦ optimalMatchmaking κ ((invariantPhi lam β)^[t] r₀) := by
    ext t; exact optMatchingPolicy_barrierCost_eq hκ ⟨hlam.1.le, hlam.2.le⟩ β hr₀ t
  rw [heq]
  exact ((continuous_optimalMatchmaking hκ).tendsto (equilibriumAccuracy lam β)).comp
    (tendsto_iterate_invariantPhi_Ico hlam hβ hr₀)

/-! #### Repaired Separation Principle — Formulation B (`r₀ = 0`, Literal Admissibility) -/

/-- Hybrid optimal gain sequence for `r₀ = 0` under literal `IsAdmissibleLiteral`: `1` at `t = 0`
(any positive gain achieves `Φ(0)` when `σ 0 = 0`) and `kalmanGainStar β (Φ^[t] 0)` for `t ≥ 1`. -/
noncomputable def hybridOptKSeq (lam β : ℝ) : ℕ → ℝ
  | 0 => 1
  | t + 1 => kalmanGainStar β ((invariantPhi lam β)^[t + 1] 0)

@[simp, grind =] theorem hybridOptKSeq_zero (lam β : ℝ) : hybridOptKSeq lam β 0 = 1 := by rfl
@[simp, grind =] theorem hybridOptKSeq_succ (lam β : ℝ) (t : ℕ) :
    hybridOptKSeq lam β (t + 1) = kalmanGainStar β ((invariantPhi lam β)^[t + 1] 0) := by rfl

/-- Hybrid optimal rating dispersion sequence for `r₀ = 0` under literal `IsAdmissibleLiteral`:
`0` at `t = 0` and `optimalScaleStar (Φ^[t] 0)` for `t ≥ 1`. -/
noncomputable def hybridOptScaleSeq (lam β : ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => optimalScaleStar ((invariantPhi lam β)^[t + 1] 0)

@[simp, grind =] theorem hybridOptScaleSeq_zero (lam β : ℝ) : hybridOptScaleSeq lam β 0 = 0 :=
  by rfl
@[simp, grind =] theorem hybridOptScaleSeq_succ (lam β : ℝ) (t : ℕ) :
    hybridOptScaleSeq lam β (t + 1) = optimalScaleStar ((invariantPhi lam β)^[t + 1] 0) := by rfl

/-- The hybrid separated policy from `r₀ = 0` satisfies literal `IsAdmissibleLiteral` whenever
`lam ∈ (0, 1]` and `C` is admissible. -/
theorem isAdmissibleLiteral_hybridSeparated {lam : ℝ} (hlam : lam ∈ Ioc (0 : ℝ) 1) (β : ℝ)
    {C : ℝ → ℝ} (hC : IsAdmissibleSortingCost C) :
    IsAdmissibleLiteral (hybridOptKSeq lam β) (hybridOptScaleSeq lam β)
      (optMatchingPolicy C hC lam β 0) := by
  refine ⟨hybridOptScaleSeq_zero lam β, fun t ↦ ⟨?_, ?_, optMatchingPolicy_mem C hC lam β 0 t⟩⟩
  · cases t with
    | zero => rw [hybridOptKSeq_zero]; exact zero_lt_one
    | succ k =>
      have hm := iterate_invariantPhi_succ_mem_Ioo hlam β ⟨le_rfl, one_pos⟩ k
      rw [hybridOptKSeq_succ]; exact kalmanGainStar_pos β ⟨by linarith [hm.1], hm.2⟩
  · rw [hybridOptScaleSeq_succ, optimalScaleStar_apply]
    exact (iterate_invariantPhi_succ_mem_Ioo hlam β ⟨le_rfl, one_pos⟩ t).1

/-- Under `(hybridOptKSeq, hybridOptScaleSeq)` from `r₀ = 0`, the induced accuracy sequence equals
`(invariantPhi lam β)^[t] 0` independently of the entire matchmaking policy `η`. -/
theorem inducedAccuracy_hybridSeparated {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (β : ℝ)
    (η : ℕ → ℝ) (t : ℕ) :
    inducedAccuracy lam β (hybridOptKSeq lam β) (hybridOptScaleSeq lam β) η 0 t =
      (invariantPhi lam β)^[t] 0 := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [inducedAccuracy_succ, ih, Function.iterate_succ_apply']
    cases k with
    | zero =>
      rw [Function.iterate_zero_apply, hybridOptKSeq_zero, hybridOptScaleSeq_zero]
      exact transitionPsi_zero_r_zero_sigma_eq zero_lt_one
    | succ m =>
      have hm := iterate_invariantPhi_mem_Ico hlam β ⟨le_rfl, one_pos⟩ (m + 1)
      rw [hybridOptKSeq_succ, hybridOptScaleSeq_succ]
      exact transitionPsi_kalmanGainStar_optimalScaleStar lam β ⟨by linarith [hm.1], hm.2⟩
        (η (m + 1))

/-- Exact evaluation of `discountedWelfare` for the hybrid separated policy from `r₀ = 0`. -/
theorem discountedWelfare_hybridSeparated_eq {C : ℝ → ℝ} (hC : IsAdmissibleSortingCost C)
    {δ lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (β : ℝ) :
    discountedWelfare C δ
        (inducedAccuracy lam β (hybridOptKSeq lam β) (hybridOptScaleSeq lam β)
          (optMatchingPolicy C hC lam β 0) 0)
        (optMatchingPolicy C hC lam β 0) =
      discountedValueSum C δ (fun t ↦ (invariantPhi lam β)^[t] 0) := by
  rw [discountedWelfare_def, discountedValueSum_def]
  congr 1; ext t
  rw [discountedTerm_def, inducedAccuracy_hybridSeparated hlam β,
    optMatchingPolicy_utility_eq C hC]

/-- Finite-horizon global optimality of `(hybridOptKSeq, hybridOptScaleSeq, optMatchingPolicy)`
over ALL `IsAdmissibleLiteral` policies starting from `r₀ = 0`. -/
theorem partialWelfare_le_hybridSeparated {C : ℝ → ℝ} (hC : IsAdmissibleSortingCost C)
    {δ lam : ℝ} (hδ : 0 ≤ δ) (hlam : lam ∈ Ioc (0 : ℝ) 1) (β : ℝ) {K σ η : ℕ → ℝ}
    (hadm : IsAdmissibleLiteral K σ η) (T : ℕ) :
    partialWelfare C δ (inducedAccuracy lam β K σ η 0) η T ≤
      partialWelfare C δ
        (inducedAccuracy lam β (hybridOptKSeq lam β) (hybridOptScaleSeq lam β)
          (optMatchingPolicy C hC lam β 0) 0)
        (optMatchingPolicy C hC lam β 0) T := by
  have hlam_Icc : lam ∈ Icc (0 : ℝ) 1 := ⟨hlam.1.le, hlam.2⟩
  refine (partialWelfare_le_partialValueSum_iterate hC hδ hlam_Icc β ⟨le_rfl, one_pos⟩
    (Or.inl hadm) hadm.eta_mem T).trans_eq ?_
  rw [partialWelfare_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [discountedTerm_def, inducedAccuracy_hybridSeparated hlam_Icc β, optMatchingPolicy_utility_eq]

/-- Infinite-horizon global optimality of `(hybridOptKSeq, hybridOptScaleSeq, optMatchingPolicy)`
over ALL `IsAdmissibleLiteral` policies from `r₀ = 0` with summable discounted sorting cost. -/
theorem discountedWelfare_le_hybridSeparated {C : ℝ → ℝ} (hC : IsAdmissibleSortingCost C)
    {δ lam : ℝ} (hδ : δ ∈ Ico (0 : ℝ) 1) (hlam : lam ∈ Ioc (0 : ℝ) 1) (β : ℝ)
    {K σ η : ℕ → ℝ} (hadm : IsAdmissibleLiteral K σ η)
    (hcost : Summable (fun t : ℕ ↦ δ ^ t * C (η t))) :
    discountedWelfare C δ (inducedAccuracy lam β K σ η 0) η ≤
      discountedWelfare C δ
        (inducedAccuracy lam β (hybridOptKSeq lam β) (hybridOptScaleSeq lam β)
          (optMatchingPolicy C hC lam β 0) 0)
        (optMatchingPolicy C hC lam β 0) := by
  have hlam_Icc : lam ∈ Icc (0 : ℝ) 1 := ⟨hlam.1.le, hlam.2⟩
  rw [discountedWelfare_hybridSeparated_eq hC hlam_Icc β]
  exact discountedWelfare_le_discountedValueSum_iterate hC hδ hlam_Icc β ⟨le_rfl, one_pos⟩
    (Or.inl hadm) hadm.eta_mem hcost

/-- Asymptotic convergence of the hybrid separated optimal accuracy sequence from `r₀ = 0` to
`equilibriumAccuracy lam β`. -/
theorem tendsto_inducedAccuracy_hybridSeparated {lam β : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    (hβ : β ≠ 0) (η : ℕ → ℝ) :
    Tendsto (inducedAccuracy lam β (hybridOptKSeq lam β) (hybridOptScaleSeq lam β) η 0) atTop
      (𝓝 (equilibriumAccuracy lam β)) := by
  have heq : inducedAccuracy lam β (hybridOptKSeq lam β) (hybridOptScaleSeq lam β) η 0 =
      fun t ↦ (invariantPhi lam β)^[t] 0 := by
    ext t; exact inducedAccuracy_hybridSeparated ⟨hlam.1.le, hlam.2.le⟩ β η t
  rw [heq]
  exact tendsto_iterate_invariantPhi_Ico hlam hβ ⟨le_rfl, one_pos⟩

/-! ### Kinetic Trajectory Bridge and Section 4.1 / 4.3 Benchmarks -/

private lemma boltzmannTrajectory_zero_eq (lam β : ℝ) (K η σ_seq : ℕ → ℝ)
    (f₀ : Measure (ℝ × ℝ)) :
    boltzmannTrajectory lam β K η σ_seq f₀ 0 = f₀ :=
  boltzmannTrajectory_zero lam β K η σ_seq f₀

private lemma boltzmannTrajectory_succ_eq (lam β : ℝ) (K η σ_seq : ℕ → ℝ)
    (f₀ : Measure (ℝ × ℝ)) (t : ℕ) :
    boltzmannTrajectory lam β K η σ_seq f₀ (t + 1) =
      boltzmannStep lam β (K t) (η t) (σ_seq (t + 1))
        (boltzmannTrajectory lam β K η σ_seq f₀ t) :=
  boltzmannTrajectory_succ lam β K η σ_seq f₀ t

/-- Exact skill-rating correlation of a centered bivariate Gaussian
`bivariateGaussian (bivariateGaussianCov 1 r σ)` with `|r| ≤ 1` and `0 < σ`. -/
theorem corr_bivariateGaussianCov {r σ : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) (hσ : 0 < σ) :
    let μ := bivariateGaussian (bivariateGaussianCov 1 r σ)
    cov[Prod.fst, Prod.snd; μ] /
      (Real.sqrt Var[Prod.fst; μ] * Real.sqrt Var[Prod.snd; μ]) = r := by
  intro μ
  have hS := bivariateGaussianCov_one_posSemidef (abs_le.mpr hr) σ
  rw [covariance_fst_snd_bivariateGaussian hS, variance_fst_bivariateGaussian hS,
    variance_snd_bivariateGaussian hS]
  simp only [bivariateGaussianCov_zero_zero, bivariateGaussianCov_zero_one,
    bivariateGaussianCov_one_one, Real.sqrt_one, one_mul, Real.sqrt_sq hσ.le]
  field_simp [hσ.ne']

/-- General Gaussian-closure bridge: starting from `bivariateGaussian` with covariance
`bivariateGaussianCov 1 r₀ (σ_seq 0)`, `boltzmannTrajectory` equals `bivariateGaussian` with
covariance `bivariateGaussianCov 1 r_t (σ_seq t)` for all `t : ℕ`, where
`r_t = inducedAccuracy lam β K σ_seq η r₀ t`. -/
theorem boltzmannTrajectory_eq_bivariateGaussianCov_of_mem {lam β : ℝ}
    (hlam : lam ∈ Icc (0 : ℝ) 1) {K η σ_seq : ℕ → ℝ} {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (-1 : ℝ) 1)
    (hK : ∀ t, 0 < K t) (hη : ∀ t, η t ∈ Ico (0 : ℝ) 1) (hσ₀ : 0 ≤ σ_seq 0)
    (hσ₀_r₀ : σ_seq 0 = 0 → r₀ = 0) (hσ_pos : ∀ t, 0 < σ_seq (t + 1)) (t : ℕ) :
    boltzmannTrajectory lam β K η σ_seq
        (bivariateGaussian (bivariateGaussianCov 1 r₀ (σ_seq 0))) t =
      bivariateGaussian
        (bivariateGaussianCov 1 (inducedAccuracy lam β K σ_seq η r₀ t) (σ_seq t)) ∧
      inducedAccuracy lam β K σ_seq η r₀ t ∈ Ioo (-1 : ℝ) 1 ∧ 0 ≤ σ_seq t := by
  induction t with
  | zero => rw [boltzmannTrajectory_zero_eq, inducedAccuracy_zero]; exact ⟨rfl, hr₀, hσ₀⟩
  | succ k ih =>
    rcases ih with ⟨hf_eq, hr_k, hσ_k⟩
    have hr_icc : inducedAccuracy lam β K σ_seq η r₀ k ∈ Icc (-1 : ℝ) 1 := ⟨hr_k.1.le, hr_k.2.le⟩
    have hσr0 : σ_seq k = 0 → inducedAccuracy lam β K σ_seq η r₀ k = 0 := fun h ↦ by
      cases k with | zero => exact hσ₀_r₀ h | succ m => exact absurd h (hσ_pos m).ne'
    have hstep : boltzmannTrajectory lam β K η σ_seq
        (bivariateGaussian (bivariateGaussianCov 1 r₀ (σ_seq 0))) (k + 1) =
        bivariateGaussian (bivariateGaussianCov 1
          (inducedAccuracy lam β K σ_seq η r₀ (k + 1)) (σ_seq (k + 1))) := by
      rw [boltzmannTrajectory_succ_eq, hf_eq, inducedAccuracy_succ]
      exact boltzmannStep_bivariateGaussianCov hσ_k hr_icc hσr0 hlam (hK k) (hη k)
    have hr_next : |inducedAccuracy lam β K σ_seq η r₀ (k + 1)| < 1 := by
      rw [inducedAccuracy_succ]
      rcases hσ_k.eq_or_lt with h0 | hpos
      · rw [hσr0 h0.symm, h0.symm]
        exact (abs_transitionPsi_zero_sigma_le hlam.1 β
          (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1) (hη k) (hK k)).trans_lt
          (invariantPhi_lt_one hlam.1 hlam.2 β ⟨by norm_num, by norm_num⟩)
      · exact (abs_transitionPsi_le_invariantPhi hlam.1 β hr_k (hη k) hpos (K k)).trans_lt
          (invariantPhi_lt_one hlam.1 hlam.2 β hr_k)
    exact ⟨hstep, abs_lt.mp hr_next, (hσ_pos k).le⟩

/-- Kinetic trajectory equivalence under Formulation A (`r₀ ∈ (0, 1)`, `σ₀ = r₀`):
`boltzmannTrajectory` equals `bivariateGaussian` with covariance
`bivariateGaussianCov 1 (Φ^[t] r₀) (optScaleSeq lam β r₀ t)`, independent of `η`. -/
theorem boltzmannTrajectory_separated_eq {lam : ℝ} (hlam : lam ∈ Ioc (0 : ℝ) 1) (β : ℝ)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) {η : ℕ → ℝ} (hη : ∀ t, η t ∈ Ico (0 : ℝ) 1) (t : ℕ) :
    boltzmannTrajectory lam β (optGainSeq lam β r₀) η (optScaleSeq lam β r₀)
        (bivariateGaussian (bivariateGaussianCov 1 r₀ r₀)) t =
      bivariateGaussian
        (bivariateGaussianCov 1 ((invariantPhi lam β)^[t] r₀) (optScaleSeq lam β r₀ t)) := by
  have hpol := isPosScalePolicy_separated hlam β hr₀ (isAdmissibleSortingCost_barrierCost one_pos)
  have hlam_Icc : lam ∈ Icc (0 : ℝ) 1 := ⟨hlam.1.le, hlam.2⟩
  have hr₀_Ioo : r₀ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr₀.1], hr₀.2⟩
  have hσ₀_r₀ : optScaleSeq lam β r₀ 0 = 0 → r₀ = 0 := fun h ↦ by
    rw [optScaleSeq_apply, Function.iterate_zero_apply] at h; exact h
  have hmain := (boltzmannTrajectory_eq_bivariateGaussianCov_of_mem (β := β) hlam_Icc hr₀_Ioo
    hpol.gain_pos hη (hpol.sigma_pos 0).le hσ₀_r₀ (fun s ↦ hpol.sigma_pos (s + 1)) t).1
  simpa [optScaleSeq_apply, inducedAccuracy_separated hlam_Icc β hr₀_Ioo η t] using hmain

/-- Kinetic trajectory equivalence under Formulation B (`r₀ = 0`, `σ₀ = 0`):
`boltzmannTrajectory` equals `bivariateGaussian` with covariance
`bivariateGaussianCov 1 (Φ^[t] 0) (hybridOptScaleSeq lam β t)`, independent of `η`. -/
theorem boltzmannTrajectory_hybridSeparated_eq {lam : ℝ} (hlam : lam ∈ Ioc (0 : ℝ) 1) (β : ℝ)
    {η : ℕ → ℝ} (hη : ∀ t, η t ∈ Ico (0 : ℝ) 1) (t : ℕ) :
    boltzmannTrajectory lam β (hybridOptKSeq lam β) η (hybridOptScaleSeq lam β)
        (bivariateGaussian (bivariateGaussianCov 1 0 0)) t =
      bivariateGaussian
        (bivariateGaussianCov 1 ((invariantPhi lam β)^[t] 0) (hybridOptScaleSeq lam β t)) := by
  have hadm :=
    isAdmissibleLiteral_hybridSeparated hlam β (isAdmissibleSortingCost_barrierCost one_pos)
  have hlam_Icc : lam ∈ Icc (0 : ℝ) 1 := ⟨hlam.1.le, hlam.2⟩
  have hmain := (boltzmannTrajectory_eq_bivariateGaussianCov hlam_Icc hadm.gain_pos hη
    (hybridOptScaleSeq_zero lam β) hadm.sigma_succ_pos rfl
    (fun s ↦ inducedAccuracy_succ lam β (hybridOptKSeq lam β) (hybridOptScaleSeq lam β) η 0 s)
    t).1
  rwa [inducedAccuracy_hybridSeparated hlam_Icc β η t] at hmain

/-- Section 4.3 data collapse benchmark: at `lam = 99/100, β = 1, r₀ = 1/10` (`σ₀ = 1/10`),
for ANY three matchmaking policies `η₁, η₂, η₃`, all three `boltzmannTrajectory` measures coincide
identically at every `t : ℕ`, share cross-correlation `(invariantPhi (99/100) 1)^[t] (1/10)`, and
converge to `equilibriumAccuracy (99/100) 1`. -/
theorem invariance_data_collapse_benchmark {η₁ η₂ η₃ : ℕ → ℝ}
    (hη₁ : ∀ t, η₁ t ∈ Ico (0 : ℝ) 1) (hη₂ : ∀ t, η₂ t ∈ Ico (0 : ℝ) 1)
    (hη₃ : ∀ t, η₃ t ∈ Ico (0 : ℝ) 1) :
    let K := optGainSeq (99 / 100) 1 (1 / 10)
    let σ := optScaleSeq (99 / 100) 1 (1 / 10)
    let f₀ := bivariateGaussian (bivariateGaussianCov 1 (1 / 10) (1 / 10))
    (∀ t,
      boltzmannTrajectory (99 / 100) 1 K η₁ σ f₀ t =
        boltzmannTrajectory (99 / 100) 1 K η₂ σ f₀ t ∧
      boltzmannTrajectory (99 / 100) 1 K η₂ σ f₀ t =
        boltzmannTrajectory (99 / 100) 1 K η₃ σ f₀ t ∧
      cov[Prod.fst, Prod.snd; boltzmannTrajectory (99 / 100) 1 K η₁ σ f₀ t] /
        (Real.sqrt Var[Prod.fst; boltzmannTrajectory (99 / 100) 1 K η₁ σ f₀ t] *
          Real.sqrt Var[Prod.snd; boltzmannTrajectory (99 / 100) 1 K η₁ σ f₀ t]) =
        (invariantPhi (99 / 100) 1)^[t] (1 / 10)) ∧
    Tendsto (fun t ↦ (invariantPhi (99 / 100) 1)^[t] (1 / 10)) atTop
      (𝓝 (equilibriumAccuracy (99 / 100) 1)) := by
  intro K σ f₀
  have hlam : (99 / 100 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hlam_Ioo : (99 / 100 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hr₀ : (1 / 10 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨fun t ↦ ?_,
    tendsto_iterate_invariantPhi_Ico hlam_Ioo one_ne_zero ⟨by norm_num, by norm_num⟩⟩
  have h1 := boltzmannTrajectory_separated_eq hlam 1 hr₀ hη₁ t
  have h2 := boltzmannTrajectory_separated_eq hlam 1 hr₀ hη₂ t
  have h3 := boltzmannTrajectory_separated_eq hlam 1 hr₀ hη₃ t
  have hmem := iterate_invariantPhi_mem_Ioo_of_pos hlam 1 hr₀ t
  have hcorr := corr_bivariateGaussianCov (σ := σ t) ⟨by linarith [hmem.1], hmem.2.le⟩
    (by simpa [σ, optScaleSeq_apply] using hmem.1)
  refine ⟨h1.trans h2.symm, h2.trans h3.symm, ?_⟩
  rw [h1]
  simpa [σ, optScaleSeq_apply] using hcorr

/-- Concrete Section 4.3 data collapse specialization at constant matching intensities
`η = 0`, `1/2`, and `9/10`. -/
theorem invariance_data_collapse_constants_benchmark :
    let K := optGainSeq (99 / 100) 1 (1 / 10)
    let σ := optScaleSeq (99 / 100) 1 (1 / 10)
    let f₀ := bivariateGaussian (bivariateGaussianCov 1 (1 / 10) (1 / 10))
    ∀ t,
      boltzmannTrajectory (99 / 100) 1 K (fun _ ↦ 0) σ f₀ t =
        boltzmannTrajectory (99 / 100) 1 K (fun _ ↦ 1 / 2) σ f₀ t ∧
      boltzmannTrajectory (99 / 100) 1 K (fun _ ↦ 1 / 2) σ f₀ t =
        boltzmannTrajectory (99 / 100) 1 K (fun _ ↦ 9 / 10) σ f₀ t :=
  fun t ↦ let h := (invariance_data_collapse_benchmark
    (η₁ := fun _ ↦ 0) (η₂ := fun _ ↦ 1 / 2) (η₃ := fun _ ↦ 9 / 10)
    (fun _ ↦ ⟨le_rfl, one_pos⟩) (fun _ ↦ ⟨by norm_num, by norm_num⟩)
    (fun _ ↦ ⟨by norm_num, by norm_num⟩)).1 t
    ⟨h.1, h.2.1⟩

/-- Section 4.3 suboptimal fixed-scale divergence benchmark: under fixed scale `σ_t ≡ 1` and gain
`K_t ≡ 1/10` starting from `r₀ = 1/10`, `η = 0` vs `η = 9/10` produce strictly different step-1
correlations and strictly different kinetic distributions at `t = 1`. -/
theorem suboptimal_fixed_scale_diverges_benchmark :
    let K : ℕ → ℝ := fun _ ↦ 1 / 10
    let σ : ℕ → ℝ := fun _ ↦ 1
    let η₀ : ℕ → ℝ := fun _ ↦ 0
    let η₉ : ℕ → ℝ := fun _ ↦ 9 / 10
    let f₀ := bivariateGaussian (bivariateGaussianCov 1 (1 / 10) 1)
    let f₁ := boltzmannTrajectory (99 / 100) 1 K η₀ σ f₀ 1
    let g₁ := boltzmannTrajectory (99 / 100) 1 K η₉ σ f₀ 1
    transitionPsi (99 / 100) 1 (1 / 10) (1 / 10) 0 1 ≠
      transitionPsi (99 / 100) 1 (1 / 10) (1 / 10) (9 / 10) 1 ∧
      cov[Prod.fst, Prod.snd; f₁] / (Real.sqrt Var[Prod.fst; f₁] * Real.sqrt Var[Prod.snd; f₁]) ≠
        cov[Prod.fst, Prod.snd; g₁] /
          (Real.sqrt Var[Prod.fst; g₁] * Real.sqrt Var[Prod.snd; g₁]) ∧
      f₁ ≠ g₁ := by
  intro K σ η₀ η₉ f₀ f₁ g₁
  have hψ_ne : transitionPsi (99 / 100) 1 (1 / 10) (1 / 10) 0 1 ≠
      transitionPsi (99 / 100) 1 (1 / 10) (1 / 10) (9 / 10) 1 := by
    intro heq
    have hsq := congrArg (· ^ 2) heq
    have hv0 : 0 < preScalingVar 1 (1 / 10) (1 / 10) 0 1 :=
      preScalingVar_pos 1 (1 / 10) one_pos (by norm_num) ⟨le_rfl, one_pos⟩
    have hv9 : 0 < preScalingVar 1 (1 / 10) (1 / 10) (9 / 10) 1 :=
      preScalingVar_pos 1 (1 / 10) one_pos (by norm_num) ⟨by norm_num, by norm_num⟩
    rw [transitionPsi_def, transitionPsi_def, div_pow, div_pow, mul_pow, mul_pow,
      Real.sq_sqrt hv0.le, Real.sq_sqrt hv9.le, transitionNum_def, transitionNum_def,
      preScalingVar_def, preScalingVar_def] at hsq
    norm_num at hsq
  have hf₁ : f₁ = boltzmannStep (99 / 100) 1 (1 / 10) 0 1 f₀ := by
    simp only [f₁, boltzmannTrajectory_succ_eq, boltzmannTrajectory_zero_eq, K, η₀, σ]
  have hg₁ : g₁ = boltzmannStep (99 / 100) 1 (1 / 10) (9 / 10) 1 f₀ := by
    simp only [g₁, boltzmannTrajectory_succ_eq, boltzmannTrajectory_zero_eq, K, η₉, σ]
  have hcorr_f :
      cov[Prod.fst, Prod.snd; f₁] / (Real.sqrt Var[Prod.fst; f₁] * Real.sqrt Var[Prod.snd; f₁]) =
        transitionPsi (99 / 100) 1 (1 / 10) (1 / 10) 0 1 := by
    rw [hf₁]
    exact corr_boltzmannStep zero_le_one ⟨by norm_num, by norm_num⟩ (fun h ↦ by norm_num at h)
      ⟨by norm_num, by norm_num⟩ (by norm_num) ⟨le_rfl, one_pos⟩ one_pos
  have hcorr_g :
      cov[Prod.fst, Prod.snd; g₁] / (Real.sqrt Var[Prod.fst; g₁] * Real.sqrt Var[Prod.snd; g₁]) =
        transitionPsi (99 / 100) 1 (1 / 10) (1 / 10) (9 / 10) 1 := by
    rw [hg₁]
    exact corr_boltzmannStep zero_le_one ⟨by norm_num, by norm_num⟩ (fun h ↦ by norm_num at h)
      ⟨by norm_num, by norm_num⟩ (by norm_num) ⟨by norm_num, by norm_num⟩ one_pos
  have hcorr_ne : cov[Prod.fst, Prod.snd; f₁] /
        (Real.sqrt Var[Prod.fst; f₁] * Real.sqrt Var[Prod.snd; f₁]) ≠
      cov[Prod.fst, Prod.snd; g₁] /
        (Real.sqrt Var[Prod.fst; g₁] * Real.sqrt Var[Prod.snd; g₁]) := by
    rw [hcorr_f, hcorr_g]; exact hψ_ne
  exact ⟨hψ_ne, hcorr_ne, fun hmeas ↦ hcorr_ne (by rw [hmeas])⟩

/-- Section 4.1 constant-policy kinetic trajectory (`lam = 99/100, β = 1, K ≡ 1/10, η ≡ 0,
σ ≡ 1`) from `f₀ = bivariateGaussian (bivariateGaussianCov 1 0 1)`: the trajectory remains centered
bivariate Gaussian with `|r_t| < 1` and exact correlation `inducedAccuracy ... t`. -/
theorem section41_boltzmannTrajectory :
    let K : ℕ → ℝ := fun _ ↦ 1 / 10
    let η : ℕ → ℝ := fun _ ↦ 0
    let σ : ℕ → ℝ := fun _ ↦ 1
    let f₀ := bivariateGaussian (bivariateGaussianCov 1 0 1)
    ∀ t : ℕ,
      boltzmannTrajectory (99 / 100) 1 K η σ f₀ t =
        bivariateGaussian (bivariateGaussianCov 1 (inducedAccuracy (99 / 100) 1 K σ η 0 t) 1) ∧
      IsCenteredBivariateGaussian (boltzmannTrajectory (99 / 100) 1 K η σ f₀ t) ∧
      |inducedAccuracy (99 / 100) 1 K σ η 0 t| < 1 ∧
      cov[Prod.fst, Prod.snd; boltzmannTrajectory (99 / 100) 1 K η σ f₀ t] /
        (Real.sqrt Var[Prod.fst; boltzmannTrajectory (99 / 100) 1 K η σ f₀ t] *
          Real.sqrt Var[Prod.snd; boltzmannTrajectory (99 / 100) 1 K η σ f₀ t]) =
        inducedAccuracy (99 / 100) 1 K σ η 0 t := by
  intro K η σ f₀ t
  have hmain := boltzmannTrajectory_eq_bivariateGaussianCov_of_mem (β := 1)
    (lam := 99 / 100) ⟨by norm_num, by norm_num⟩ (K := K) (η := η) (σ_seq := σ) (r₀ := 0)
    ⟨by norm_num, by norm_num⟩ (fun _ ↦ by norm_num) (fun _ ↦ ⟨le_rfl, one_pos⟩) zero_le_one
    (fun _ ↦ rfl) (fun _ ↦ one_pos) t
  have hr_abs : |inducedAccuracy (99 / 100) 1 K σ η 0 t| < 1 := abs_lt.mpr hmain.2.1
  have hcorr := corr_bivariateGaussianCov ⟨hmain.2.1.1.le, hmain.2.1.2.le⟩ one_pos
  refine ⟨hmain.1, (isCenteredBivariateGaussian_iff _).mpr
    ⟨_, bivariateGaussianCov_one_posSemidef hr_abs.le 1, hmain.1⟩, hr_abs, ?_⟩
  rw [hmain.1]; exact hcorr

end Papers.arxiv_2512_22038.MeanFieldRating
