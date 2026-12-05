module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Claudio A. Gallegos,
   Néstor Jara, "Discrete $\mu$-dichotomy spectrum: beyond uniformity and new insights",
   arXiv:2501.04676v1, https://arxiv.org/abs/2501.04676. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04676.CosOscillation
public import Papers.arxiv_2501_04676.Manifolds

/-!
# Concrete Slow-Dichotomy Examples and the USPP Conjecture

Formalizes the concrete slow-dichotomy examples of Subsection 2.1 and the USPP /
Projector-Commutativity analysis of Subsection 2.2 of `arXiv:2501.04676v1`:

- Scalar quadratic-exponential system $x(n + 1) = e^{-2n - 1} x(n)$ admitting $\mathrm{sNqD}$ with
  both projectors $\mathrm{Id}$ and $0$, violating $\mathrm{USP}$ and $\mathrm{UPP}$.
- Scalar exponential piecewise-constant system: both a machine-checked counterexample to the
  literal $n = -1$ threshold printed in `Newintroresumida.tex:472` and the complete verification
  for the intended $n = 0$ threshold.
- Scalar cosine-oscillation system ($2a < \omega < 3a$) admitting $\mathrm{sNED}$ without
  $\mathrm{NED}$, while satisfying both $\mathrm{USP}$ and $\mathrm{UPP}$.
- The USPP Conjecture and Projector-Commutativity Conjecture:
  - System-level predicates `SatisfiesUSPPEquiv` and `SatisfiesProjCommDichotomy` together with
    their non-vacuity on every system admitting $\mathrm{N}\mu\mathrm{D}$ and the conditional
    formulation from Subsection 2.2.
  - Machine-checked counterexamples refuting both global conjectures across all systems.

## Main declarations

- **Concrete slow-dichotomy systems**:
  - `Papers.arxiv_2501_04676.quadDecayStep`, `Papers.arxiv_2501_04676.quadDecay_sNqD_one`,
    `Papers.arxiv_2501_04676.quadDecay_sNqD_zero`, `Papers.arxiv_2501_04676.quadDecay_not_usp`,
    `Papers.arxiv_2501_04676.quadDecay_not_upp`.
  - `Papers.arxiv_2501_04676.piecewiseExpStepLiteral`,
    `Papers.arxiv_2501_04676.piecewiseExpLiteral_not_fundamental`,
    `Papers.arxiv_2501_04676.piecewiseExpLiteral_bwd_bound_one_false`,
    `Papers.arxiv_2501_04676.piecewiseExpStep`, `Papers.arxiv_2501_04676.piecewiseExp_sNED_one`,
    `Papers.arxiv_2501_04676.piecewiseExp_sNED_zero`,
    `Papers.arxiv_2501_04676.piecewiseExp_not_usp`,
    `Papers.arxiv_2501_04676.piecewiseExp_not_upp`.
  - `Papers.arxiv_2501_04676.cosOsc_sNED_and_not_NED_and_usp_upp`.
- **USPP and Projector-Commutativity analysis**:
  - `Papers.arxiv_2501_04676.SatisfiesUSPPEquiv`, `Papers.arxiv_2501_04676.USPPConjecture`,
    `Papers.arxiv_2501_04676.SatisfiesProjCommDichotomy`,
    `Papers.arxiv_2501_04676.ProjCommConjecture`,
    `Papers.arxiv_2501_04676.satisfiesUSPPEquiv_and_projComm_of_nmuD`,
    `Papers.arxiv_2501_04676.upp_and_splitting_of_projComm_of_sNmuD_of_usp`,
    `Papers.arxiv_2501_04676.not_projCommConjecture`,
    `Papers.arxiv_2501_04676.halfDecayExpStep`,
    `Papers.arxiv_2501_04676.not_usppConjecture`.

## Source correspondence

Corresponds to `Newintroresumida.tex` (`arXiv:2501.04676v1`),
Subsections 2.1 and 2.2 (`\label{707}`, and `\label{703}`).

## Formalization Notes

In `\label{718}` (`Newintroresumida.tex:472`), the piecewise scalar multiplier is written with
threshold $n < -1$ versus $n \ge -1$, for which $X(0) = 1 \ne e^{-2} = A(-1) X(-1)$ and
$\Phi(-1, 0) = e > e^{-1} = e^{-1 - 0 + 2\lvert 0\rvert}$; shifting the threshold to $n < 0$ versus
$n \ge 0$ (`piecewiseExpStep`) restores $X(n) = e^{-\lvert n\rvert}$ and all unit-constant bounds.
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2501_04676

open scoped Matrix.Norms.L2Operator

/-! ### Concrete slow-dichotomy examples -/

/-- Multiplier `A(n) = exp(-2n - 1)` of the quadratic-exponential slow dichotomy example
`\label{707}`. -/
noncomputable def quadDecayStep (n : ℤ) : ℝ :=
  Real.exp (-2 * (n : ℝ) - 1)

@[grind =]
lemma quadDecayStep_apply (n : ℤ) :
    quadDecayStep n = Real.exp (-2 * (n : ℝ) - 1) := by rfl

/-- Fundamental scalar solution `X(n) = exp(-n^2)` of `x(n + 1) = quadDecayStep n * x(n)`. -/
noncomputable def quadDecayFund (n : ℤ) : ℝ :=
  Real.exp (-((n : ℝ) ^ 2))

@[grind =]
lemma quadDecayFund_apply (n : ℤ) :
    quadDecayFund n = Real.exp (-((n : ℝ) ^ 2)) := by rfl

lemma quadDecayFund_step (n : ℤ) :
    quadDecayFund (n + 1) = quadDecayStep n * quadDecayFund n := by
  simp only [quadDecayFund, quadDecayStep, ← Real.exp_add]
  congr 1
  push_cast
  ring

/-- Forward quadratic-exponential inequality `\label{763}`:
`exp(-(k^2 - n^2)) ≤ (q(k) / q(n))⁻¹ * q(n)^(sgn(n) * 2)` for all `n ≤ k`. -/
theorem quadDecay_fwd_le {k n : ℤ} (hnk : n ≤ k) :
    Real.exp (-((k : ℝ) ^ 2 - (n : ℝ) ^ 2)) ≤
      (quadExpGrowthRate k / quadExpGrowthRate n) ^ (-1 : ℝ) *
        (quadExpGrowthRate n) ^ (intSign n * 2) := by
  rw [quadExpGrowthRate_eq_exp, quadExpGrowthRate_eq_exp, ← Real.exp_sub,
    ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, Real.exp_le_exp]
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · rw [intSign_of_neg hn]
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · rw [intSign_of_neg hk]
      nlinarith [sq_nonneg (k : ℝ)]
    · rw [intSign_zero, Int.cast_zero]
      nlinarith [sq_nonneg (n : ℝ)]
    · rw [intSign_of_pos hk]
      nlinarith [sq_nonneg (n : ℝ)]
  · rw [intSign_zero]
    rcases eq_or_lt_of_le hnk with rfl | hk
    · simp
    · rw [intSign_of_pos hk, Int.cast_zero]
      nlinarith [sq_nonneg (k : ℝ)]
  · have hk : 0 < k := lt_of_lt_of_le hn hnk
    rw [intSign_of_pos hn, intSign_of_pos hk]
    nlinarith [sq_nonneg (n : ℝ)]

/-- Backward quadratic-exponential inequality `\label{764}`:
`exp(-(k^2 - n^2)) ≤ (q(k) / q(n))^1 * q(n)^(sgn(n) * 2)` for all `k ≤ n`. -/
theorem quadDecay_bwd_le {k n : ℤ} (hkn : k ≤ n) :
    Real.exp (-((k : ℝ) ^ 2 - (n : ℝ) ^ 2)) ≤
      (quadExpGrowthRate k / quadExpGrowthRate n) ^ (1 : ℝ) *
        (quadExpGrowthRate n) ^ (intSign n * 2) := by
  rw [quadExpGrowthRate_eq_exp, quadExpGrowthRate_eq_exp, ← Real.exp_sub,
    ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, Real.exp_le_exp]
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have hk : k < 0 := lt_of_le_of_lt hkn hn
    rw [intSign_of_neg hn, intSign_of_neg hk]
    have hkr : (k : ℝ) ≤ (n : ℝ) := Int.cast_le.mpr hkn
    have hnr : (n : ℝ) < 0 := Int.cast_lt_zero.mpr hn
    have hsq : (n : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by nlinarith
    nlinarith
  · rw [intSign_zero]
    rcases eq_or_lt_of_le hkn with rfl | hk
    · simp
    · rw [intSign_of_neg hk, Int.cast_zero]
      nlinarith [sq_nonneg (k : ℝ)]
  · rw [intSign_of_pos hn]
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · rw [intSign_of_neg hk]
      nlinarith [sq_nonneg (k : ℝ)]
    · rw [intSign_zero, Int.cast_zero]
      nlinarith [sq_nonneg (n : ℝ)]
    · rw [intSign_of_pos hk]
      have hkr : 0 < (k : ℝ) := Int.cast_pos.mpr hk
      have hknr : (k : ℝ) ≤ (n : ℝ) := Int.cast_le.mpr hkn
      nlinarith

/-- System `x(n + 1) = exp(-2n - 1) x(n)` admits `sNqD` with identity projector and parameters
`(Id; -1, *, 2, *)`. -/
theorem quadDecay_sNqD_one :
    AdmitsSNMuDWith quadExpGrowthRate (scalarSystem quadDecayStep) (fun _ ↦ 1) (-1) 1 2 0 := by
  have hne : ∀ m : ℤ, quadDecayStep m ≠ 0 := fun m ↦ (Real.exp_pos _).ne'
  have hpos : ∀ m : ℤ, 0 < quadDecayFund m := fun m ↦ Real.exp_pos _
  rw [admitsSNMuDWith_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, 1,
    hasDichotomyBounds_one_of_fwd le_rfl (fun k n hnk ↦ ?_) 1 0⟩
  rw [← evolOp_of_le _ hnk,
    norm_evolOp_scalarSystem_of_fundamental hne hpos quadDecayFund_step k n]
  simp only [quadDecayFund, ← Real.exp_sub, one_mul]
  convert quadDecay_fwd_le hnk using 2
  ring

/-- System `x(n + 1) = exp(-2n - 1) x(n)` also admits `sNqD` with zero projector and parameters
`(0; *, 1, *, 2)`. -/
theorem quadDecay_sNqD_zero :
    AdmitsSNMuDWith quadExpGrowthRate (scalarSystem quadDecayStep) (fun _ ↦ 0) (-1) 1 0 2 := by
  have hne : ∀ m : ℤ, quadDecayStep m ≠ 0 := fun m ↦ (Real.exp_pos _).ne'
  have hpos : ∀ m : ℤ, 0 < quadDecayFund m := fun m ↦ Real.exp_pos _
  have hA : ∀ i : ℤ, IsUnit (scalarSystem quadDecayStep i) := fun i ↦
    isUnit_scalarSystem (hne i)
  rw [admitsSNMuDWith_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, 1,
    hasDichotomyBounds_zero_of_bwd hA le_rfl (fun k n hkn ↦ ?_) (-1) 0⟩
  rw [norm_evolOp_scalarSystem_of_fundamental hne hpos quadDecayFund_step k n]
  simp only [quadDecayFund, ← Real.exp_sub, one_mul]
  convert quadDecay_bwd_le hkn using 2
  ring

/-- System `x(n + 1) = exp(-2n - 1) x(n)` violates `USP` via the bounded nontrivial solution
`n ↦ exp(-n^2)`. -/
theorem quadDecay_not_usp : ¬ HasUSP (scalarSystem quadDecayStep) := by
  refine not_hasUSP_scalarSystem_of_bounded (C := 1) ?_ quadDecayFund_step fun n ↦ ?_
  · simp [quadDecayFund]
  · rw [quadDecayFund, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith [sq_nonneg (n : ℝ)]

/-- System `x(n + 1) = exp(-2n - 1) x(n)` violates `UPP` with respect to `quadExpGrowthRate`. -/
theorem quadDecay_not_upp : ¬ HasUPP quadExpGrowthRate (scalarSystem quadDecayStep) := by
  intro hupp
  rw [hasUPP_iff] at hupp
  have h1 : AdmitsSNMuDProj quadExpGrowthRate (scalarSystem quadDecayStep) (fun _ ↦ 1) :=
    admitsSNMuDProj_iff.mpr ⟨-1, 1, 2, 0, quadDecay_sNqD_one⟩
  have h0 : AdmitsSNMuDProj quadExpGrowthRate (scalarSystem quadDecayStep) (fun _ ↦ 0) :=
    admitsSNMuDProj_iff.mpr ⟨-1, 1, 0, 2, quadDecay_sNqD_zero⟩
  have heq := congrFun (congrFun (congrFun (hupp _ _ h1 h0) 0) 0) 0
  norm_num at heq

/-- Literal piecewise multiplier `A_lit(n) = e` for `n < -1` and `e⁻¹` for `n ≥ -1` as written in
`Newintroresumida.tex:472`. -/
noncomputable def piecewiseExpStepLiteral (n : ℤ) : ℝ :=
  if n < -1 then Real.exp 1 else (Real.exp 1)⁻¹

/-- Candidate fundamental solution `X(n) = exp(-n)` for `n ≥ 0` and `exp(n)` for `n < 0` in
`\label{718}`. -/
noncomputable def piecewiseExpFund (n : ℤ) : ℝ :=
  if 0 ≤ n then Real.exp (-(n : ℝ)) else Real.exp (n : ℝ)

/-- Disproof of the literal threshold in `\label{718}` (`Newintroresumida.tex:472`): for
`piecewiseExpStepLiteral`, `X(n) = piecewiseExpFund n` fails `X(0) = A_lit(-1) * X(-1)` at
`n = -1`. -/
theorem piecewiseExpLiteral_not_fundamental :
    ¬ IsFundamentalOperator (scalarSystem piecewiseExpStepLiteral)
        (scalarSystem piecewiseExpFund) := by
  intro hfund
  rw [isFundamentalOperator_iff] at hfund
  have h := congrFun (congrFun (hfund.1 (-1)) 0) 0
  have h0 : ¬ ((-1 : ℤ) < -1) := by omega
  have hneg1 : ¬ ((0 : ℤ) ≤ -1) := by omega
  simp only [Int.reduceNeg, neg_add_cancel, scalarSystem_apply, Matrix.diagonal_apply_eq,
    piecewiseExpFund, le_refl, ↓reduceIte, Int.cast_zero, neg_zero, Real.exp_zero,
    Matrix.mul_apply, Fin.sum_univ_one, piecewiseExpStepLiteral, h0, hneg1, Int.cast_neg,
    Int.cast_one, Real.exp_neg] at h
  have hexp_gt : (1 : ℝ) < Real.exp 1 := by
    simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr zero_lt_one
  have hinv_lt : (Real.exp 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hexp_gt
  have hpos : 0 < (Real.exp 1)⁻¹ := inv_pos.mpr (Real.exp_pos 1)
  nlinarith

/-- Disproof of the literal unit-constant backward bound `\Phi(k, n) ≤ exp(k - n + 2|n|)` at
`(k, n) = (-1, 0)` for `piecewiseExpStepLiteral`. -/
theorem piecewiseExpLiteral_bwd_bound_one_false :
    ¬ (∀ k n : ℤ, k ≤ n →
        ‖evolOp (scalarSystem piecewiseExpStepLiteral) k n‖ ≤
          Real.exp (((k : ℝ) - (n : ℝ)) + 2 * |(n : ℝ)|)) := by
  intro h
  have hspec := h (-1) 0 (by omega)
  have hstep_val : piecewiseExpStepLiteral (-1) = (Real.exp 1)⁻¹ := by
    simp [piecewiseExpStepLiteral]
  have hevol : evolOp (scalarSystem piecewiseExpStepLiteral) (-1) 0 =
      scalarSystem (fun _ ↦ Real.exp 1) 0 := by
    rw [evolOp_of_ge _ (by omega : (-1 : ℤ) ≤ 0)]
    have h01 : (0 : ℤ) = -1 + 1 := by omega
    rw [h01, fwdEvol_add_one, scalarSystem_inv (by rw [hstep_val]; positivity)]
    simp [scalarSystem_apply, hstep_val]
  rw [hevol, norm_scalarSystem, abs_of_pos (Real.exp_pos 1)] at hspec
  simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, sub_zero, abs_zero, mul_zero,
    add_zero] at hspec
  have hlt : Real.exp (-1 : ℝ) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
  linarith

/-- Intended repaired piecewise multiplier `A(n) = e` for `n < 0` and `e⁻¹` for `n ≥ 0` in
`\label{718}`, matching `X(n) = exp(-|n|)` for all `n ∈ ℤ`. -/
noncomputable def piecewiseExpStep (n : ℤ) : ℝ :=
  if n < 0 then Real.exp 1 else (Real.exp 1)⁻¹

lemma piecewiseExpFund_eq_exp_neg_abs (n : ℤ) :
    piecewiseExpFund n = Real.exp (-|(n : ℝ)|) := by
  dsimp only [piecewiseExpFund]
  split_ifs with hn
  · have hnr : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [abs_of_nonneg hnr]
  · have hneg : (n : ℝ) < 0 := Int.cast_lt_zero.mpr (not_le.mp hn)
    rw [abs_of_neg hneg, neg_neg]

lemma piecewiseExpFund_step (n : ℤ) :
    piecewiseExpFund (n + 1) = piecewiseExpStep n * piecewiseExpFund n := by
  rw [piecewiseExpFund_eq_exp_neg_abs, piecewiseExpFund_eq_exp_neg_abs]
  dsimp only [piecewiseExpStep]
  split_ifs with hn
  · have hn1 : (n + 1 : ℤ) ≤ 0 := by omega
    have hnr : (n : ℝ) < 0 := Int.cast_lt_zero.mpr hn
    have hn1r : ((n + 1 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hn1
    rw [← Real.exp_add, abs_of_neg hnr, abs_of_nonpos hn1r]
    congr 1
    push_cast
    ring
  · have hn0 : 0 ≤ n := not_lt.mp hn
    have hn1 : 0 ≤ n + 1 := by omega
    have hn0r : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn0
    have hn1r : (0 : ℝ) ≤ ((n + 1 : ℤ) : ℝ) := by exact_mod_cast hn1
    rw [← Real.exp_neg, ← Real.exp_add, abs_of_nonneg hn0r, abs_of_nonneg hn1r]
    congr 1
    push_cast
    ring

/-- Fundamental-operator property of `piecewiseExpFund` for `piecewiseExpStep`. -/
theorem piecewiseExp_isFundamentalOperator :
    IsFundamentalOperator (scalarSystem piecewiseExpStep) (scalarSystem piecewiseExpFund) := by
  rw [isFundamentalOperator_iff]
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [scalarSystem_apply, scalarSystem_apply, scalarSystem_apply, Matrix.diagonal_mul_diagonal]
    congr 1
    ext _
    exact piecewiseExpFund_step k
  · have hne : ∀ m : ℤ, piecewiseExpStep m ≠ 0 := fun m ↦ by
      dsimp only [piecewiseExpStep]
      split_ifs <;> positivity
    have hker : ∀ m : ℤ,
        LinearMap.ker (Matrix.toEuclideanLin (scalarSystem piecewiseExpStep m)) = ⊥ := by
      intro m
      rw [Submodule.eq_bot_iff]
      intro v hv
      have hdet : (scalarSystem piecewiseExpStep m).det ≠ 0 :=
        ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_scalarSystem (hne m))).ne_zero
      have hcle : (scalarSystem piecewiseExpStep m).toEuclideanCLE hdet v =
          (scalarSystem piecewiseExpStep m).toEuclideanCLE hdet 0 := by
        rw [Matrix.toEuclideanCLE_apply, map_zero]
        exact hv
      exact ((scalarSystem piecewiseExpStep m).toEuclideanCLE hdet).injective hcle
    rw [hker k, hker (k + 1)]
    exact ⟨LinearEquiv.refl ℝ _⟩

/-- Repaired system `x(n + 1) = piecewiseExpStep n * x(n)` admits `sNED` with identity projector
and unit constant `(Id; -1, *, 2, *)`. -/
theorem piecewiseExp_sNED_one :
    AdmitsSNMuDWith expGrowthRate (scalarSystem piecewiseExpStep) (fun _ ↦ 1) (-1) 1 2 0 := by
  have hne : ∀ m : ℤ, piecewiseExpStep m ≠ 0 := fun m ↦ by
    dsimp only [piecewiseExpStep]
    split_ifs <;> positivity
  have hpos : ∀ m : ℤ, 0 < piecewiseExpFund m := fun m ↦ by
    rw [piecewiseExpFund_eq_exp_neg_abs]
    exact Real.exp_pos _
  rw [admitsSNMuDWith_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, 1,
    hasDichotomyBounds_one_of_fwd le_rfl (fun k n hnk ↦ ?_) 1 0⟩
  rw [← evolOp_of_le _ hnk, norm_evolOp_scalarSystem_of_fundamental hne hpos piecewiseExpFund_step,
    piecewiseExpFund_eq_exp_neg_abs, piecewiseExpFund_eq_exp_neg_abs, ← Real.exp_sub,
    one_mul, expGrowthRate_div_rpow, expGrowthRate_rpow_intSign, ← Real.exp_add, Real.exp_le_exp]
  have hnkr : (n : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr hnk
  rcases le_total 0 (n : ℝ) with hn0 | hn0
  · rw [abs_of_nonneg hn0, abs_of_nonneg (le_trans hn0 hnkr)]
    linarith
  · rw [abs_of_nonpos hn0]
    rcases le_total 0 (k : ℝ) with hk0 | hk0
    · rw [abs_of_nonneg hk0]
      linarith
    · rw [abs_of_nonpos hk0]
      linarith

/-- Repaired system `x(n + 1) = piecewiseExpStep n * x(n)` also admits `sNED` with zero projector
and unit constant `(0; *, 1, *, 2)`. -/
theorem piecewiseExp_sNED_zero :
    AdmitsSNMuDWith expGrowthRate (scalarSystem piecewiseExpStep) (fun _ ↦ 0) (-1) 1 0 2 := by
  have hne : ∀ m : ℤ, piecewiseExpStep m ≠ 0 := fun m ↦ by
    dsimp only [piecewiseExpStep]
    split_ifs <;> positivity
  have hpos : ∀ m : ℤ, 0 < piecewiseExpFund m := fun m ↦ by
    rw [piecewiseExpFund_eq_exp_neg_abs]
    exact Real.exp_pos _
  have hA : ∀ m : ℤ, IsUnit (scalarSystem piecewiseExpStep m) := fun m ↦
    isUnit_scalarSystem (hne m)
  rw [admitsSNMuDWith_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, 1,
    hasDichotomyBounds_zero_of_bwd hA le_rfl (fun k n hkn ↦ ?_) (-1) 0⟩
  rw [norm_evolOp_scalarSystem_of_fundamental hne hpos piecewiseExpFund_step,
    piecewiseExpFund_eq_exp_neg_abs, piecewiseExpFund_eq_exp_neg_abs, ← Real.exp_sub,
    one_mul, expGrowthRate_div_rpow, expGrowthRate_rpow_intSign, ← Real.exp_add, Real.exp_le_exp]
  have hknr : (k : ℝ) ≤ (n : ℝ) := Int.cast_le.mpr hkn
  rcases le_total 0 (n : ℝ) with hn0 | hn0
  · rw [abs_of_nonneg hn0]
    rcases le_total 0 (k : ℝ) with hk0 | hk0
    · rw [abs_of_nonneg hk0]
      linarith
    · rw [abs_of_nonpos hk0]
      linarith
  · rw [abs_of_nonpos hn0, abs_of_nonpos (le_trans hknr hn0)]
    linarith

/-- Repaired system `piecewiseExpStep` violates `USP`. -/
theorem piecewiseExp_not_usp : ¬ HasUSP (scalarSystem piecewiseExpStep) := by
  refine not_hasUSP_scalarSystem_of_bounded (C := 1) ?_ piecewiseExpFund_step fun n ↦ ?_
  · rw [piecewiseExpFund_eq_exp_neg_abs]
    positivity
  · rw [piecewiseExpFund_eq_exp_neg_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    linarith [abs_nonneg (n : ℝ)]

/-- Repaired system `piecewiseExpStep` violates `UPP` with respect to `expGrowthRate`. -/
theorem piecewiseExp_not_upp : ¬ HasUPP expGrowthRate (scalarSystem piecewiseExpStep) := by
  intro hupp
  rw [hasUPP_iff] at hupp
  have h1 : AdmitsSNMuDProj expGrowthRate (scalarSystem piecewiseExpStep) (fun _ ↦ 1) :=
    admitsSNMuDProj_iff.mpr ⟨-1, 1, 2, 0, piecewiseExp_sNED_one⟩
  have h0 : AdmitsSNMuDProj expGrowthRate (scalarSystem piecewiseExpStep) (fun _ ↦ 0) :=
    admitsSNMuDProj_iff.mpr ⟨-1, 1, 0, 2, piecewiseExp_sNED_zero⟩
  have heq := congrFun (congrFun (congrFun (hupp _ _ h1 h0) 0) 0) 0
  norm_num at heq

/-- For `0 < a` and `2 * a < ω < 3 * a`, the scalar cosine-oscillation system
admits `sNED` with parameters `(Id; -ω + a, *, 2a, *)`, does not admit `NED`, and satisfies both
`USP` and `UPP`. -/
theorem cosOsc_sNED_and_not_NED_and_usp_upp {ω a : ℝ} (ha : 0 < a) (hω₁ : 2 * a < ω)
    (hω₂ : ω < 3 * a) :
    AdmitsSNMuDWith expGrowthRate (scalarSystem (cosOscStep ω a)) (fun _ ↦ 1)
        (-ω + a) 1 (2 * a) 0 ∧
      ¬ AdmitsNMuD expGrowthRate (scalarSystem (cosOscStep ω a)) ∧
      HasUSP (scalarSystem (cosOscStep ω a)) ∧
      HasUPP expGrowthRate (scalarSystem (cosOscStep ω a)) := by
  have hne : ∀ m : ℤ, cosOscStep ω a m ≠ 0 := cosOscStep_ne_zero ω a
  have hA : ∀ m : ℤ, IsUnit (scalarSystem (cosOscStep ω a) m) := fun m ↦
    isUnit_scalarSystem (hne m)
  have hevol_norm : ∀ k n : ℤ,
      ‖evolOp (scalarSystem (cosOscStep ω a)) k n‖ = cosOscEvol ω a k n := by
    intro k n
    have hstep : ∀ m : ℤ, cosOscEvol ω a (m + 1) 0 = cosOscStep ω a m * cosOscEvol ω a m 0 :=
      fun m ↦ cosOscEvol_add_one_left ω a m 0
    rw [norm_evolOp_scalarSystem_of_fundamental hne (fun m ↦ cosOscEvol_pos ω a m 0) hstep]
    rw [div_eq_iff (cosOscEvol_ne_zero ω a n 0), cosOscEvol_comp]
  have hsNED : AdmitsSNMuDWith expGrowthRate (scalarSystem (cosOscStep ω a)) (fun _ ↦ 1)
      (-ω + a) 1 (2 * a) 0 := by
    rw [admitsSNMuDWith_iff]
    refine ⟨by linarith, one_pos, by linarith, le_rfl, Real.exp (2 * a),
      hasDichotomyBounds_one_of_fwd (Real.one_le_exp (by linarith)) (fun k n hnk ↦ ?_) 1 0⟩
    rw [← evolOp_of_le _ hnk, hevol_norm, expGrowthRate_div_rpow, expGrowthRate_rpow_intSign]
    exact cosOscEvol_le_of_le ha.le hnk
  have hnot_zero : ¬ AdmitsSNMuDProj expGrowthRate (scalarSystem (cosOscStep ω a))
      (fun _ ↦ 0) := by
    intro h0
    rw [admitsSNMuDProj_iff] at h0
    rcases h0 with ⟨_, β, _, ν, hD⟩
    rw [admitsSNMuDWith_iff] at hD
    rcases hD with ⟨_, hβ, _, _, K, hbounds⟩
    rw [hasDichotomyBounds_iff_evolOp hA] at hbounds
    rcases hbounds with ⟨_, hK, _, hbwd⟩
    have hle : ∀ k n : ℤ, k ≤ n →
        Real.exp (-0 * ((k : ℝ) - (n : ℝ))) * cosOscEvol ω a k n ≤
          K * Real.exp (β * ((k : ℝ) - (n : ℝ))) * Real.exp (ν * |(n : ℝ)|) := by
      intro k n hkn
      have hb := hbwd k n hkn
      rw [sub_zero, mul_one, hevol_norm, expGrowthRate_div_rpow,
        expGrowthRate_rpow_intSign] at hb
      simpa only [neg_zero, zero_mul, Real.exp_zero, one_mul] using hb
    have hβ_le := beta_le_of_cosOsc_bwd (lt_of_lt_of_le zero_lt_one hK) hle
    linarith
  have hnot_NED : ¬ AdmitsNMuD expGrowthRate (scalarSystem (cosOscStep ω a)) := by
    intro hnmu
    rw [admitsNMuD_iff] at hnmu
    rcases hnmu with ⟨P, hP_nmu⟩
    rcases eq_one_or_eq_zero_of_isInvariantProjector_fin_one
        hP_nmu.to_admitsSNMuDProj.isInvariantProjector with rfl | rfl
    · rw [admitsNMuDProj_iff] at hP_nmu
      rcases hP_nmu with ⟨α, _, θ, _, hD⟩
      rw [admitsNMuDWith_iff] at hD
      rcases hD with ⟨_, _, _, _, hαθ, _, K, hbounds⟩
      rw [hasDichotomyBounds_iff] at hbounds
      rcases hbounds with ⟨_, hK, hfwd, _⟩
      have hle : ∀ k n : ℤ, n ≤ k →
          Real.exp (-0 * ((k : ℝ) - (n : ℝ))) * cosOscEvol ω a k n ≤
            K * Real.exp (α * ((k : ℝ) - (n : ℝ))) * Real.exp (θ * |(n : ℝ)|) := by
        intro k n hnk
        have hf := hfwd k n hnk
        rw [mul_one, ← evolOp_of_le _ hnk, hevol_norm, expGrowthRate_div_rpow,
          expGrowthRate_rpow_intSign] at hf
        simpa only [neg_zero, zero_mul, Real.exp_zero, one_mul] using hf
      have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
      have h1 := le_alpha_of_cosOsc_fwd hK0 hle
      have h2 := two_mul_le_theta_of_cosOsc_fwd hK0 hle
      linarith
    · exact hnot_zero hP_nmu.to_admitsSNMuDProj
  have hUSP : HasUSP (scalarSystem (cosOscStep ω a)) := by
    rw [hasUSP_iff]
    intro x hx hbdd
    by_contra hne0
    have hx0_ne : x 0 ≠ 0 := by
      intro hx0
      apply hne0
      funext k
      rw [hx.eq_evolOp hA k 0, hx0, map_zero, Pi.zero_apply]
    have hnorm0 : 0 < ‖x 0‖ := norm_pos_iff.mpr hx0_ne
    rw [Metric.isBounded_range_iff] at hbdd
    obtain ⟨B, hB⟩ := hbdd
    have hγ_gt : -ω + a < (0 : ℝ) := by linarith
    obtain ⟨m, hm⟩ := cosOscEvol_unbounded_atBot_of_gt (ω := ω) (a := a) (γ := 0)
      ha.le hγ_gt ((B + ‖x 0‖) / ‖x 0‖)
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at hm
    have hxm : ‖x (-(m : ℤ))‖ = cosOscEvol ω a (-(m : ℤ)) 0 * ‖x 0‖ := by
      have heq := hx.eq_evolOp hA (-(m : ℤ)) 0
      rw [heq, evolOp_scalarSystem_of_fundamental hne (fun j ↦ (cosOscEvol_pos ω a j 0).ne')
        (fun j ↦ cosOscEvol_add_one_left ω a j 0), toEuclideanLin_scalarSystem_apply]
      have hdiv : cosOscEvol ω a (-(m : ℤ)) 0 / cosOscEvol ω a 0 0 =
          cosOscEvol ω a (-(m : ℤ)) 0 := by simp
      rw [hdiv, norm_smul, Real.norm_eq_abs, abs_of_pos (cosOscEvol_pos ω a _ 0)]
    have hd := hB (-(m : ℤ)) 0
    rw [dist_eq_norm] at hd
    have hle : ‖x (-(m : ℤ))‖ ≤ B + ‖x 0‖ := by linarith [norm_sub_norm_le (x (-m)) (x 0)]
    have hgt : B + ‖x 0‖ < cosOscEvol ω a (-(m : ℤ)) 0 * ‖x 0‖ :=
      (div_lt_iff₀ hnorm0).mp hm
    linarith
  have hsProj : AdmitsSNMuDProj expGrowthRate (scalarSystem (cosOscStep ω a)) (fun _ ↦ 1) :=
    admitsSNMuDProj_iff.mpr ⟨-ω + a, 1, 2 * a, 0, hsNED⟩
  have hUPP := (upp_and_splitting_of_sNmuD_of_usp hsProj hUSP).2.2.2.2
  exact ⟨hsNED, hnot_NED, hUSP, hUPP⟩

/-! ### Subsection 2.2: USPP conjecture, projector commutativity, and counterexamples -/

/-- System-level USPP property (`\label{750}` specialized to `(μ, A)`): if `A` admits `sNμD`, then
`HasUSP A ↔ HasUPP μ A`, and in that case every `sNμD` projector `P` satisfies `im P = S` and
`ker P = U`. -/
def SatisfiesUSPPEquiv {d : ℕ} (μ : DiscreteGrowthRate)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  AdmitsSNMuD μ A →
    ((HasUSP A ↔ HasUPP μ A) ∧
      ((HasUSP A ∨ HasUPP μ A) →
        ∀ P : ℤ → Matrix (Fin d) (Fin d) ℝ, AdmitsSNMuDProj μ A P →
          projectorImageManifold P = stableManifold A ∧
            projectorKerManifold P = unstableManifold A))

@[grind =]
lemma satisfiesUSPPEquiv_iff {d : ℕ} {μ : DiscreteGrowthRate}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} :
    SatisfiesUSPPEquiv μ A ↔
      (AdmitsSNMuD μ A →
        ((HasUSP A ↔ HasUPP μ A) ∧
          ((HasUSP A ∨ HasUPP μ A) →
            ∀ P : ℤ → Matrix (Fin d) (Fin d) ℝ, AdmitsSNMuDProj μ A P →
              projectorImageManifold P = stableManifold A ∧
                projectorKerManifold P = unstableManifold A))) := by rfl

/-- Global USPP Conjecture (`\label{750}` quantified over all positive dimensions `d`, growth rates
`μ`, and systems `A`). -/
def USPPConjecture : Prop :=
  ∀ (d : ℕ) [NeZero d] (μ : DiscreteGrowthRate) (A : ℤ → Matrix (Fin d) (Fin d) ℝ),
    SatisfiesUSPPEquiv μ A

@[grind =]
lemma usppConjecture_iff :
    USPPConjecture ↔
      ∀ (d : ℕ) [NeZero d] (μ : DiscreteGrowthRate) (A : ℤ → Matrix (Fin d) (Fin d) ℝ),
        SatisfiesUSPPEquiv μ A := by rfl

/-- System-level projector-commutativity dichotomy property (`\label{744}` specialized to
`(μ, A)`): any two `sNμD` projectors `P, Q` of `A` commute on `ℤ` and either `(i)` for every
`n : ℕ` there exists `ξ ≠ 0` with `P n ξ = ξ` and `Q n ξ = 0`, or `(ii)` `P n = Q n` for all
`n : ℕ`. -/
def SatisfiesProjCommDichotomy {d : ℕ} (μ : DiscreteGrowthRate)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ P Q : ℤ → Matrix (Fin d) (Fin d) ℝ,
    AdmitsSNMuDProj μ A P → AdmitsSNMuDProj μ A Q →
      (∀ n : ℤ, P n * Q n = Q n * P n) ∧
        ((∀ n : ℕ, ∃ ξ : EuclideanSpace ℝ (Fin d), ξ ≠ 0 ∧
            Matrix.toEuclideanLin (P n) ξ = ξ ∧ Matrix.toEuclideanLin (Q n) ξ = 0) ∨
          ∀ n : ℕ, P n = Q n)

/-- Global Projector-Commutativity Conjecture (`\label{744}` quantified over all positive
dimensions `d`, growth rates `μ`, and systems `A`). -/
def ProjCommConjecture : Prop :=
  ∀ (d : ℕ) [NeZero d] (μ : DiscreteGrowthRate) (A : ℤ → Matrix (Fin d) (Fin d) ℝ),
    SatisfiesProjCommDichotomy μ A

/-- Non-vacuity of `SatisfiesUSPPEquiv` and `SatisfiesProjCommDichotomy`: every system admitting
`NμD` satisfies both predicates. -/
theorem satisfiesUSPPEquiv_and_projComm_of_nmuD {d : ℕ} {μ : DiscreteGrowthRate}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} (h : AdmitsNMuD μ A) :
    SatisfiesUSPPEquiv μ A ∧ SatisfiesProjCommDichotomy μ A := by
  rw [admitsNMuD_iff] at h
  rcases h with ⟨P₀, hP₀⟩
  obtain ⟨_, _, _, _, hUSP, hUPP⟩ := splitting_and_usp_upp_of_nmuD hP₀
  refine ⟨fun _ ↦ ⟨⟨fun _ ↦ hUPP, fun _ ↦ hUSP⟩, fun _ P hP ↦ ?_⟩, fun P Q hP hQ ↦ ?_⟩
  · have hsplit := upp_and_splitting_of_sNmuD_of_usp hP hUSP
    exact ⟨hsplit.1, hsplit.2.1⟩
  · have hPQ : P = Q := hasUPP_iff.mp hUPP P Q hP hQ
    subst hPQ
    exact ⟨fun _ ↦ rfl, Or.inr fun _ ↦ rfl⟩

/-- Conditional formulation of `\label{703}` matching the Subsection 2.2 signature (immediately
entailed by the stronger unconditional theorem `upp_and_splitting_of_sNmuD_of_usp`). -/
theorem upp_and_splitting_of_projComm_of_sNmuD_of_usp {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ}
    (_hComm : SatisfiesProjCommDichotomy μ A)
    (hD : AdmitsSNMuDProj μ A P) (hUSP : HasUSP A) :
    HasUPP μ A ∧ projectorImageManifold P = stableManifold A ∧
      projectorKerManifold P = unstableManifold A := by
  obtain ⟨hIm, hKer, _, _, hUPP⟩ := upp_and_splitting_of_sNmuD_of_usp hD hUSP
  exact ⟨hUPP, hIm, hKer⟩

/-- Refutation of the global Projector-Commutativity Conjecture `\label{744}`: on
`scalarSystem quadDecayStep` (`d = 1`) with `P = 0` and `Q = 1`, neither `(i)` nor `(ii)` holds. -/
theorem not_projCommConjecture : ¬ ProjCommConjecture := by
  intro hconj
  have h0 : AdmitsSNMuDProj quadExpGrowthRate (scalarSystem quadDecayStep) (fun _ ↦ 0) :=
    admitsSNMuDProj_iff.mpr ⟨-1, 1, 0, 2, quadDecay_sNqD_zero⟩
  have h1 : AdmitsSNMuDProj quadExpGrowthRate (scalarSystem quadDecayStep) (fun _ ↦ 1) :=
    admitsSNMuDProj_iff.mpr ⟨-1, 1, 2, 0, quadDecay_sNqD_one⟩
  have hsys := hconj 1 quadExpGrowthRate (scalarSystem quadDecayStep)
    (fun _ ↦ 0) (fun _ ↦ 1) h0 h1
  rcases hsys.2 with hleft | hright
  · obtain ⟨ξ, hξ_ne, hξ0, _⟩ := hleft 0
    rw [map_zero, LinearMap.zero_apply] at hξ0
    exact hξ_ne hξ0.symm
  · have h01 := congrFun (congrFun (hright 0) 0) 0
    norm_num at h01

/-- Half-sided exponential step `A(n) = 1` for `n < 0` and `e⁻¹` for `n ≥ 0` providing a concrete
1D counterexample to the `UPP ⇒ USP` direction of the global USPP Conjecture `\label{750}`. -/
noncomputable def halfDecayExpStep (n : ℤ) : ℝ :=
  if n < 0 then 1 else (Real.exp 1)⁻¹

/-- Fundamental solution `X(n) = 1` for `n ≤ 0` and `exp(-n)` for `n > 0` of `halfDecayExpStep`. -/
noncomputable def halfDecayExpFund (n : ℤ) : ℝ :=
  if n ≤ 0 then 1 else Real.exp (-(n : ℝ))

lemma halfDecayExpFund_step (n : ℤ) :
    halfDecayExpFund (n + 1) = halfDecayExpStep n * halfDecayExpFund n := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have hn0 : n ≤ 0 := hn.le
    have hn1 : n + 1 ≤ 0 := by omega
    simp [halfDecayExpFund, halfDecayExpStep, hn, hn0, hn1]
  · simp [halfDecayExpFund, halfDecayExpStep, Real.exp_neg]
  · have hnot0 : ¬ (n ≤ 0) := by omega
    have hnot1 : ¬ (n + 1 ≤ 0) := by omega
    have hnotlt : ¬ (n < 0) := by omega
    simp only [halfDecayExpFund, halfDecayExpStep, hnot0, hnot1, hnotlt, ↓reduceIte,
      ← Real.exp_neg, ← Real.exp_add]
    congr 1
    push_cast
    ring

/-- Refutation of the global USPP Conjecture `\label{750}`: `scalarSystem halfDecayExpStep` admits
`sNED` (`expGrowthRate`) with unique projector `P = 1` (`HasUPP`), yet admits a bounded nontrivial
solution (`¬ HasUSP`). -/
theorem not_usppConjecture : ¬ USPPConjecture := by
  intro huspp
  have hne : ∀ m : ℤ, halfDecayExpStep m ≠ 0 := fun m ↦ by
    dsimp only [halfDecayExpStep]
    split_ifs <;> positivity
  have hpos : ∀ m : ℤ, 0 < halfDecayExpFund m := fun m ↦ by
    dsimp only [halfDecayExpFund]
    split_ifs <;> positivity
  have hA : ∀ m : ℤ, IsUnit (scalarSystem halfDecayExpStep m) := fun m ↦
    isUnit_scalarSystem (hne m)
  have hsNED_one : AdmitsSNMuDWith expGrowthRate (scalarSystem halfDecayExpStep)
      (fun _ ↦ 1) (-1) 1 1 0 := by
    rw [admitsSNMuDWith_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, 1,
      hasDichotomyBounds_one_of_fwd le_rfl (fun k n hnk ↦ ?_) 1 0⟩
    rw [← evolOp_of_le _ hnk,
      norm_evolOp_scalarSystem_of_fundamental hne hpos halfDecayExpFund_step,
      one_mul, expGrowthRate_div_rpow, expGrowthRate_rpow_intSign, ← Real.exp_add]
    dsimp only [halfDecayExpFund]
    by_cases hk0 : k ≤ 0 <;> by_cases hn0 : n ≤ 0 <;> simp only [hk0, hn0, ↓reduceIte]
    · have hnr : (n : ℝ) ≤ 0 := by exact_mod_cast hn0
      have hkr : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
      rw [div_one]
      refine Real.one_le_exp ?_
      rw [abs_of_nonpos hnr]
      linarith
    · omega
    · have hnr : (n : ℝ) ≤ 0 := by exact_mod_cast hn0
      rw [div_one, Real.exp_le_exp, abs_of_nonpos hnr]
      linarith
    · rw [← Real.exp_sub, Real.exp_le_exp]
      have hn_ge : 0 ≤ n := by omega
      have hnr : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
      rw [abs_of_nonneg hnr]
      linarith
  have hnot_zero : ¬ AdmitsSNMuDProj expGrowthRate (scalarSystem halfDecayExpStep)
      (fun _ ↦ 0) := by
    intro h0
    rw [admitsSNMuDProj_iff] at h0
    rcases h0 with ⟨_, β, _, ν, hD⟩
    rw [admitsSNMuDWith_iff] at hD
    rcases hD with ⟨_, hβ, _, _, K, hbounds⟩
    rw [hasDichotomyBounds_iff_evolOp hA] at hbounds
    rcases hbounds with ⟨_, hK, _, hbwd⟩
    obtain ⟨m, hm⟩ := exists_nat_gt (Real.log K / β)
    have hspec := hbwd (-(m : ℤ)) 0 (by omega)
    rw [sub_zero, mul_one,
      norm_evolOp_scalarSystem_of_fundamental hne hpos halfDecayExpFund_step,
      expGrowthRate_div_rpow, expGrowthRate_rpow_intSign] at hspec
    have hval1 : halfDecayExpFund (-(m : ℤ)) / halfDecayExpFund 0 = 1 := by
      have hm0 : (-(m : ℤ)) ≤ 0 := by omega
      simp [halfDecayExpFund, hm0]
    rw [hval1] at hspec
    simp only [Int.cast_neg, Int.cast_natCast, Int.cast_zero, sub_zero, abs_zero, mul_zero,
      Real.exp_zero, mul_one] at hspec
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK
    have hm_mul : Real.log K < β * (m : ℝ) := by linarith [(div_lt_iff₀ hβ).mp hm]
    have hexp_lt : K * Real.exp (β * -(m : ℝ)) < 1 := by
      calc K * Real.exp (β * -(m : ℝ))
          = Real.exp (Real.log K - β * (m : ℝ)) := by
              rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hK_pos]
              ring_nf
        _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
        _ = 1 := Real.exp_zero
    linarith
  have hUPP : HasUPP expGrowthRate (scalarSystem halfDecayExpStep) := by
    rw [hasUPP_iff]
    intro P Q hP hQ
    have hP1 : P = (fun _ ↦ 1) := by
      rcases eq_one_or_eq_zero_of_isInvariantProjector_fin_one hP.isInvariantProjector with
        h1 | rfl
      · exact h1
      · exact False.elim (hnot_zero hP)
    have hQ1 : Q = (fun _ ↦ 1) := by
      rcases eq_one_or_eq_zero_of_isInvariantProjector_fin_one hQ.isInvariantProjector with
        h1 | rfl
      · exact h1
      · exact False.elim (hnot_zero hQ)
    rw [hP1, hQ1]
  have hnot_USP : ¬ HasUSP (scalarSystem halfDecayExpStep) := by
    refine not_hasUSP_scalarSystem_of_bounded (C := 1) ?_ halfDecayExpFund_step fun n ↦ ?_
    · simp [halfDecayExpFund]
    · rw [abs_of_pos (hpos n)]
      dsimp only [halfDecayExpFund]
      split_ifs with hn0
      · exact le_rfl
      · rw [Real.exp_le_one_iff]
        have hn_ge : 0 ≤ n := by omega
        have hnr : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
        linarith
  have hsAdmits : AdmitsSNMuD expGrowthRate (scalarSystem halfDecayExpStep) :=
    admitsSNMuD_iff.mpr ⟨fun _ ↦ 1, admitsSNMuDProj_iff.mpr ⟨-1, 1, 1, 0, hsNED_one⟩⟩
  have hequiv := (huspp 1 expGrowthRate (scalarSystem halfDecayExpStep) hsAdmits).1
  exact hnot_USP (hequiv.mpr hUPP)

end Papers.arxiv_2501_04676
