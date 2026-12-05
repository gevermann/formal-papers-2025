module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yu. Sachkov, "Families of Lorentzian problems on the Heisenberg group", arXiv:2511.19140
(2025-11-24), https://arxiv.org/abs/2511.19140. Original paper copyright (c) 2025 the author(s),
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2511_19140/README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2511_19140.Heisenberg

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Second Family of Lorentzian Problems on the Heisenberg Group

Formalization of Sections 3.1–3.6 of Yu. Sachkov, *"Families of Lorentzian problems on the
Heisenberg group"* (`arXiv:2511.19140`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2511_19140.secondLorentzForm`, `secondControlSet`, `secondFutureCone`,
  `secondPastCone`, `commutant_subset_interior_secondCones`, `secondLength`,
  `secondAttainableSetAt`, `secondAttainableSet`, `secondPastAttainableSet`,
  `secondAttainableSetFrom`, `IsSecondOptimal`: problem setup for the second Lorentzian family
  `g = ω₁² + ω₂² - ω₃² / ε²` with control set `U₂ = {u₃ ≥ √(u₁² + u₂²)}`.
- `Papers.arxiv_2511_19140.exists_periodic_secondTrajectory`,
  `Papers.arxiv_2511_19140.isGloballyControllable_second`: **Theorem 12** (`th:attain2`),
  constructing an explicit 3-piece periodic timelike trajectory and proving global controllability
  for every `ε > 0`.
- `Papers.arxiv_2511_19140.not_exists_secondOptimal`: **Corollary 2**, proving non-existence of
  length-maximizing trajectories for every `ε > 0`.
- `Papers.arxiv_2511_19140.secondNormalExtremal`, `secondAbnormalExtremal`, `secondExp`,
  `secondJacFactor`, `secondExpJacobian`, `secondExpJacobianMatrix`,
  `secondExp_hasDerivAt_entries`, `secondExpJacobian_eq`, `second_vertical_conjugate_times_iff`:
  normal and abnormal extremal trajectories, exponential mapping, Jacobian, and **Proposition 6**
  (`prop:conj2`).

## Source correspondence

- `lor_heis2.tex` (`arXiv:2511.19140`, Sections 3.1–3.6):
  - Section 3.1: `secondLorentzForm`, `secondControlSet`, `secondFutureCone`, `secondPastCone`,
    `commutant_subset_interior_secondCones`, `secondLength`, `IsSecondOptimal`.
  - Section 3.3, Theorem 12 (`th:attain2`): `exists_periodic_secondTrajectory`,
    `isGloballyControllable_second`.
  - Section 3.4, Corollary 2: `not_exists_secondOptimal`.
  - Sections 3.5–3.6, Proposition 6 (`prop:conj2`): `secondNormalExtremal`,
    `secondAbnormalExtremal`, `secondExp`, `secondExpJacobian`, `secondExpJacobian_eq`,
    `second_vertical_conjugate_times_iff`.

## Formalization Notes

- In `lor_heis2.tex` (Section 3.1, eq. (24)), the integrand of the length functional is printed as
  `√(u₃² - u₁² - u₃²)`; the intended Lorentzian norm integrand `√(u₃² - u₁² - u₂²)` is used.
- In `lor_heis2.tex` (Section 3.6, eq. following `prop:conj2`), the Jacobian of `(θ, φ, τ) ↦ Exp`
  has prefactor `-ε⁴ sinh θ / cosh³ θ` with `f(θ, τ) = 2(1 - cos τ)/cosh² θ + τ sin τ tanh² θ`,
  and `J = 0` holds iff `θ = 0` or `f(θ, τ) = 0` (the source omits the `f(θ, τ) = 0` branch for
  `θ ≠ 0`).
- In `lor_heis2.tex` (Section 3.6), `Exp` is written on `(T*_{q₀}M ∩ E) × ℝ₊` with `τ = h₃ t`;
  since `h₃ = -cosh θ / ε < 0` for `ε > 0`, positive times `t > 0` correspond to `τ < 0`, yielding
  vertical conjugate points `(0, 0, 2π n ε²)` at `t = 2π n / |h₃|` (`n ≥ 1`).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace Papers.arxiv_2511_19140

/-! ### 1. Second Family Setup (Section 3.1) -/

/-- Second-family Lorentzian quadratic form `g_ε = ω₁² + ω₂² - ω₃² / ε²` on `T_q M`. -/
def secondLorentzForm (ε : ℝ) (q v : HeisVec) : ℝ :=
  (heisOmega₁ q v) ^ 2 + (heisOmega₂ q v) ^ 2 - (heisOmega₃ q v) ^ 2 / ε ^ 2

/-- Definitional unfolding of `secondLorentzForm`. -/
lemma secondLorentzForm_def (ε : ℝ) (q v : HeisVec) :
    secondLorentzForm ε q v =
      (heisOmega₁ q v) ^ 2 + (heisOmega₂ q v) ^ 2 - (heisOmega₃ q v) ^ 2 / ε ^ 2 := by
  unfold secondLorentzForm; rfl

/-- Coordinate evaluation of `secondLorentzForm`. -/
@[simp] lemma secondLorentzForm_apply (ε : ℝ) (q v : HeisVec) :
    secondLorentzForm ε q v =
      v.1 ^ 2 + v.2.1 ^ 2 - (q.2.1 / 2 * v.1 - q.1 / 2 * v.2.1 + v.2.2) ^ 2 / ε ^ 2 := by
  unfold secondLorentzForm; rfl

private lemma heisControlField_def' (ε : ℝ) (q u : HeisVec) :
    heisControlField ε q u = u.1 • heisX₁ q + u.2.1 • heisX₂ q + (ε * u.2.2) • heisX₃ q := rfl

/-- Evaluation of `secondLorentzForm` on the orthonormal frame `u₁ X₁ + u₂ X₂ + ε u₃ X₃`. -/
theorem secondLorentzForm_frame {ε : ℝ} (hε : ε ≠ 0) (q u : HeisVec) :
    secondLorentzForm ε q (heisControlField ε q u) = u.1 ^ 2 + u.2.1 ^ 2 - u.2.2 ^ 2 := by
  simp only [secondLorentzForm_def, heisControlField_def', map_add, map_smul, smul_eq_mul,
    heisOmega₁_X₁, heisOmega₁_X₂, heisOmega₁_X₃, heisOmega₂_X₁, heisOmega₂_X₂, heisOmega₂_X₃,
    heisOmega₃_X₁, heisOmega₃_X₂, heisOmega₃_X₃, mul_one, mul_zero, add_zero, zero_add]
  field_simp [hε]

/-- Admissible control set `U₂ = {(u₁, u₂, u₃) ∈ ℝ³ | √(u₁² + u₂²) ≤ u₃}` of the second family. -/
def secondControlSet : Set HeisVec :=
  {u | √(u.1 ^ 2 + u.2.1 ^ 2) ≤ u.2.2}

/-- Membership characterization for `secondControlSet`. -/
@[simp] lemma mem_secondControlSet_iff {u : HeisVec} :
    u ∈ secondControlSet ↔ √(u.1 ^ 2 + u.2.1 ^ 2) ≤ u.2.2 := by
  unfold secondControlSet; rfl

/-- Every control `u ∈ secondControlSet` satisfies `0 ≤ u₃` and `u₁² + u₂² ≤ u₃²`. -/
theorem secondControlSet_nonneg_and_norm_sq_le {u : HeisVec} (hu : u ∈ secondControlSet) :
    0 ≤ u.2.2 ∧ u.1 ^ 2 + u.2.1 ^ 2 ≤ u.2.2 ^ 2 := by
  rw [mem_secondControlSet_iff] at hu
  refine ⟨le_trans (Real.sqrt_nonneg _) hu, ?_⟩
  have h1 := mul_self_le_mul_self (Real.sqrt_nonneg _) hu
  rwa [Real.mul_self_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), ← sq] at h1

/-- Sufficient condition for membership in `secondControlSet` from `0 ≤ u₃` and
`u₁² + u₂² ≤ u₃²`. -/
theorem mem_secondControlSet_of_norm_sq_le {u : HeisVec} (hu3 : 0 ≤ u.2.2)
    (hsq : u.1 ^ 2 + u.2.1 ^ 2 ≤ u.2.2 ^ 2) : u ∈ secondControlSet := by
  rw [mem_secondControlSet_iff]
  calc √(u.1 ^ 2 + u.2.1 ^ 2) ≤ √(u.2.2 ^ 2) := Real.sqrt_le_sqrt hsq
    _ = u.2.2 := Real.sqrt_sq hu3

/-- Positive cone property of `secondControlSet`: scaling by `c ≥ 0` preserves
`secondControlSet`. -/
theorem smul_mem_secondControlSet {c : ℝ} (hc : 0 ≤ c) {u : HeisVec}
    (hu : u ∈ secondControlSet) : c • u ∈ secondControlSet := by
  rw [mem_secondControlSet_iff] at hu ⊢
  have hsq : (c • u).1 ^ 2 + (c • u).2.1 ^ 2 = c ^ 2 * (u.1 ^ 2 + u.2.1 ^ 2) := by
    simp [smul_eq_mul]; ring
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  exact mul_le_mul_of_nonneg_left hu hc

/-- Future causal cone `C = {v ∈ T_{q₀}M | v₁² + v₂² ≤ v₃² / ε², v₃ ≥ 0}` of the second family. -/
def secondFutureCone (ε : ℝ) : Set HeisVec :=
  {v | v.1 ^ 2 + v.2.1 ^ 2 ≤ v.2.2 ^ 2 / ε ^ 2 ∧ 0 ≤ v.2.2}

/-- Past causal cone `C⁻ = -C` of the second family. -/
def secondPastCone (ε : ℝ) : Set HeisVec :=
  Neg.neg '' secondFutureCone ε

/-- Membership characterization for `secondFutureCone`. -/
@[simp] lemma mem_secondFutureCone_iff {ε : ℝ} {v : HeisVec} :
    v ∈ secondFutureCone ε ↔ v.1 ^ 2 + v.2.1 ^ 2 ≤ v.2.2 ^ 2 / ε ^ 2 ∧ 0 ≤ v.2.2 := by
  unfold secondFutureCone; rfl

/-- Membership characterization for `secondPastCone`. -/
@[simp] lemma mem_secondPastCone_iff {ε : ℝ} {v : HeisVec} :
    v ∈ secondPastCone ε ↔ v.1 ^ 2 + v.2.1 ^ 2 ≤ v.2.2 ^ 2 / ε ^ 2 ∧ v.2.2 ≤ 0 := by
  unfold secondPastCone
  simp only [mem_image, mem_secondFutureCone_iff]
  constructor
  · rintro ⟨w, ⟨hsq, hw⟩, rfl⟩
    exact ⟨by simpa [neg_sq] using hsq, by simp; linarith⟩
  · rintro ⟨hsq, hv⟩
    exact ⟨-v, ⟨by simpa [neg_sq] using hsq, by simp; linarith⟩, neg_neg v⟩

/-- For any `ε > 0`, every nonzero element `(0, 0, z)` of the commutant `ℝ X₃(q₀)` lies in the
interior of `secondFutureCone ε ∪ secondPastCone ε`. -/
theorem commutant_subset_interior_secondCones {ε : ℝ} (hε : 0 < ε) {z : ℝ} (hz : z ≠ 0) :
    (0, 0, z) ∈ interior (secondFutureCone ε ∪ secondPastCone ε) := by
  let W : Set HeisVec := {v | v.1 ^ 2 + v.2.1 ^ 2 < v.2.2 ^ 2 / ε ^ 2 ∧ v.2.2 ≠ 0}
  have hW_open : IsOpen W :=
    (isOpen_lt (by fun_prop : Continuous fun v : HeisVec ↦ v.1 ^ 2 + v.2.1 ^ 2)
      (by fun_prop : Continuous fun v : HeisVec ↦ v.2.2 ^ 2 / ε ^ 2)).inter
    (isOpen_ne.preimage (by fun_prop : Continuous fun v : HeisVec ↦ v.2.2))
  have hW_sub : W ⊆ secondFutureCone ε ∪ secondPastCone ε := by
    rintro v ⟨hlt, _⟩
    rcases le_total 0 v.2.2 with hpos | hneg
    · exact Or.inl (mem_secondFutureCone_iff.mpr ⟨le_of_lt hlt, hpos⟩)
    · exact Or.inr (mem_secondPastCone_iff.mpr ⟨le_of_lt hlt, hneg⟩)
  refine mem_interior.mpr ⟨W, hW_sub, hW_open, ?_, hz⟩
  simp only [zero_pow (by decide : 2 ≠ 0), add_zero]
  exact div_pos (sq_pos_of_ne_zero hz) (sq_pos_of_pos hε)

/-- Lorentzian length functional `l(u) = ∫₀^{t₁} √(u₃(t)² - u₁(t)² - u₂(t)²) dt` of the second
family. -/
def secondLength (t₁ : ℝ) (u : ℝ → HeisVec) : ℝ :=
  ∫ t in (0 : ℝ)..t₁, √((u t).2.2 ^ 2 - (u t).1 ^ 2 - (u t).2.1 ^ 2)

/-- Definitional unfolding of `secondLength`. -/
lemma secondLength_def (t₁ : ℝ) (u : ℝ → HeisVec) :
    secondLength t₁ u = ∫ t in (0 : ℝ)..t₁, √((u t).2.2 ^ 2 - (u t).1 ^ 2 - (u t).2.1 ^ 2) := by
  unfold secondLength; rfl

/-- Attainable set `𝒜(t₁)` of the second family from `q₀ = heisOne` in exact time `t₁ ≥ 0`. -/
def secondAttainableSetAt (ε t₁ : ℝ) : Set HeisVec :=
  {q₁ | ∃ q u, IsAdmissibleTrajectory ε secondControlSet t₁ q u ∧ q 0 = heisOne ∧ q t₁ = q₁}

/-- Attainable set `𝒜` of the second family from `q₀ = heisOne` in arbitrary time `t₁ ≥ 0`. -/
def secondAttainableSet (ε : ℝ) : Set HeisVec :=
  {q₁ | ∃ t₁ q u, IsAdmissibleTrajectory ε secondControlSet t₁ q u ∧ q 0 = heisOne ∧ q t₁ = q₁}

/-- Causal past attainable set `𝒜⁻` of the second family from `q₀ = heisOne`. -/
def secondPastAttainableSet (ε : ℝ) : Set HeisVec :=
  {q₁ | ∃ t₁ q u, IsAdmissibleTrajectory ε secondControlSet t₁ q u ∧ q 0 = q₁ ∧ q t₁ = heisOne}

/-- Forward attainable set `𝒜_{q₁}` of the second family starting at `q₁ ∈ M`. -/
def secondAttainableSetFrom (ε : ℝ) (q₁ : HeisVec) : Set HeisVec :=
  {q | ∃ t₁ q_cur u, IsAdmissibleTrajectory ε secondControlSet t₁ q_cur u ∧
    q_cur 0 = q₁ ∧ q_cur t₁ = q}

/-- Membership characterization for `secondAttainableSetAt`. -/
@[simp] lemma mem_secondAttainableSetAt_iff {ε t₁ : ℝ} {q₁ : HeisVec} :
    q₁ ∈ secondAttainableSetAt ε t₁ ↔
      ∃ q u, IsAdmissibleTrajectory ε secondControlSet t₁ q u ∧ q 0 = heisOne ∧ q t₁ = q₁ := by
  unfold secondAttainableSetAt; rfl

/-- Membership characterization for `secondAttainableSet`. -/
@[simp] lemma mem_secondAttainableSet_iff {ε : ℝ} {q₁ : HeisVec} :
    q₁ ∈ secondAttainableSet ε ↔
      ∃ t₁ q u, IsAdmissibleTrajectory ε secondControlSet t₁ q u ∧ q 0 = heisOne ∧ q t₁ = q₁ := by
  unfold secondAttainableSet; rfl

/-- Membership characterization for `secondPastAttainableSet`. -/
@[simp] lemma mem_secondPastAttainableSet_iff {ε : ℝ} {q₁ : HeisVec} :
    q₁ ∈ secondPastAttainableSet ε ↔
      ∃ t₁ q u, IsAdmissibleTrajectory ε secondControlSet t₁ q u ∧ q 0 = q₁ ∧ q t₁ = heisOne := by
  unfold secondPastAttainableSet; rfl

/-- Membership characterization for `secondAttainableSetFrom`. -/
@[simp] lemma mem_secondAttainableSetFrom_iff {ε : ℝ} {q₁ q : HeisVec} :
    q ∈ secondAttainableSetFrom ε q₁ ↔
      ∃ t₁ q_cur u, IsAdmissibleTrajectory ε secondControlSet t₁ q_cur u ∧
        q_cur 0 = q₁ ∧ q_cur t₁ = q := by
  unfold secondAttainableSetFrom; rfl

/-- An admissible trajectory `(q*, u*)` on `[0, T*]` from `q₀` to `q₁` is optimal for the second
family if it maximizes `secondLength` among all admissible trajectories from `q₀` to `q₁`. -/
def IsSecondOptimal (ε : ℝ) (q₁ : HeisVec) (T_star : ℝ)
    (q_star : ℝ → HeisVec) (u_star : ℝ → HeisVec) : Prop :=
  IsAdmissibleTrajectory ε secondControlSet T_star q_star u_star ∧
    q_star 0 = heisOne ∧ q_star T_star = q₁ ∧
    ∀ T q u, IsAdmissibleTrajectory ε secondControlSet T q u →
      q 0 = heisOne → q T = q₁ → secondLength T u ≤ secondLength T_star u_star

/-- Definitional characterization of `IsSecondOptimal`. -/
lemma isSecondOptimal_iff {ε : ℝ} {q₁ : HeisVec} {T_star : ℝ}
    {q_star u_star : ℝ → HeisVec} :
    IsSecondOptimal ε q₁ T_star q_star u_star ↔
      IsAdmissibleTrajectory ε secondControlSet T_star q_star u_star ∧
        q_star 0 = heisOne ∧ q_star T_star = q₁ ∧
        ∀ T q u, IsAdmissibleTrajectory ε secondControlSet T q u →
          q 0 = heisOne → q T = q₁ → secondLength T u ≤ secondLength T_star u_star := by
  unfold IsSecondOptimal; rfl

/-! ### 2. Curve Concatenation Helpers and Theorem 12 (`th:attain2`) -/

/-- Piecewise concatenation of two state trajectories `q₁` on `[0, T₁]` and `q₂` on `[0, T₂]`. -/
def concatCurve (T₁ : ℝ) (q₁ q₂ : ℝ → HeisVec) (t : ℝ) : HeisVec :=
  if t ≤ T₁ then q₁ t else q₂ (t - T₁)

/-- Definitional unfolding of `concatCurve`. -/
lemma concatCurve_def (T₁ : ℝ) (q₁ q₂ : ℝ → HeisVec) :
    concatCurve T₁ q₁ q₂ = fun t ↦ if t ≤ T₁ then q₁ t else q₂ (t - T₁) := by
  unfold concatCurve; rfl

/-- Pointwise evaluation of `concatCurve`. -/
@[simp] lemma concatCurve_apply (T₁ : ℝ) (q₁ q₂ : ℝ → HeisVec) (t : ℝ) :
    concatCurve T₁ q₁ q₂ t = if t ≤ T₁ then q₁ t else q₂ (t - T₁) := by
  unfold concatCurve; rfl

/-- Piecewise concatenation of two vector-valued controls/velocities `u₁` and `u₂`. -/
def concatControl (T₁ : ℝ) (u₁ u₂ : ℝ → HeisVec) (t : ℝ) : HeisVec :=
  if t ≤ T₁ then u₁ t else u₂ (t - T₁)

/-- Definitional unfolding of `concatControl`. -/
lemma concatControl_def (T₁ : ℝ) (u₁ u₂ : ℝ → HeisVec) :
    concatControl T₁ u₁ u₂ = fun t ↦ if t ≤ T₁ then u₁ t else u₂ (t - T₁) := by
  unfold concatControl; rfl

/-- Pointwise evaluation of `concatControl`. -/
@[simp] lemma concatControl_apply (T₁ : ℝ) (u₁ u₂ : ℝ → HeisVec) (t : ℝ) :
    concatControl T₁ u₁ u₂ t = if t ≤ T₁ then u₁ t else u₂ (t - T₁) := by
  unfold concatControl; rfl

/-- Continuity on `[0, T₁ + T₂]` of a joined curve concatenation `concatCurve T₁ q₁ q₂`. -/
lemma continuousOn_concatCurve {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    {q₁ q₂ : ℝ → HeisVec} (hc₁ : ContinuousOn q₁ (Icc 0 T₁))
    (hc₂ : ContinuousOn q₂ (Icc 0 T₂)) (hjoin : q₁ T₁ = q₂ 0) :
    ContinuousOn (concatCurve T₁ q₁ q₂) (Icc 0 (T₁ + T₂)) := by
  rw [← Icc_union_Icc_eq_Icc hT₁ (le_add_of_nonneg_right hT₂)]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · exact hc₁.congr fun t ht ↦ by simp [ht.2]
  · refine (hc₂.comp (continuous_sub_right T₁).continuousOn fun t (ht : t ∈ Icc T₁ (T₁ + T₂)) ↦
      ⟨sub_nonneg.mpr ht.1, tsub_le_iff_left.mpr ht.2⟩).congr
      fun t (ht : t ∈ Icc T₁ (T₁ + T₂)) ↦ ?_
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · simp [hjoin]
    · simp [not_le_of_gt hlt]

/-- Interval integrability on `[0, T₁ + T₂]` of a piecewise concatenation. -/
lemma intervalIntegrable_concat {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : IntervalIntegrable f₁ volume 0 T₁)
    (hf₂ : IntervalIntegrable f₂ volume 0 T₂) :
    IntervalIntegrable (fun t ↦ if t ≤ T₁ then f₁ t else f₂ (t - T₁)) volume 0 (T₁ + T₂) := by
  have h1 : IntervalIntegrable (fun t ↦ if t ≤ T₁ then f₁ t else f₂ (t - T₁)) volume 0 T₁ :=
    hf₁.congr fun t ht ↦ by
      rw [uIoc_of_le hT₁] at ht; exact (ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h).symm
  have h2 : IntervalIntegrable (fun t ↦ if t ≤ T₁ then f₁ t else f₂ (t - T₁))
      volume T₁ (T₁ + T₂) := by
    have hshift : IntervalIntegrable (fun t ↦ f₂ (t - T₁)) volume (0 + T₁) (T₂ + T₁) :=
      hf₂.comp_sub_right T₁
    rw [zero_add, add_comm T₂ T₁] at hshift
    exact hshift.congr fun t ht ↦ by
      rw [uIoc_of_le (le_add_of_nonneg_right hT₂)] at ht
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt ht.1)).symm
  exact h1.trans h2

/-- Splitting an interval integral `∫₀^t` of a piecewise concatenation across `T₁ < t`. -/
lemma integral_concat {T₁ t : ℝ} (hT₁ : 0 ≤ T₁) (ht : T₁ < t)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : IntervalIntegrable f₁ volume 0 T₁)
    (hf₂ : IntervalIntegrable f₂ volume 0 (t - T₁)) :
    (∫ s in (0 : ℝ)..t, if s ≤ T₁ then f₁ s else f₂ (s - T₁)) =
      (∫ s in (0 : ℝ)..T₁, f₁ s) + ∫ s in (0 : ℝ)..(t - T₁), f₂ s := by
  have h1 : IntervalIntegrable (fun s ↦ if s ≤ T₁ then f₁ s else f₂ (s - T₁)) volume 0 T₁ :=
    hf₁.congr fun s hs ↦ by
      rw [uIoc_of_le hT₁] at hs; exact (ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h).symm
  have h2 : IntervalIntegrable (fun s ↦ if s ≤ T₁ then f₁ s else f₂ (s - T₁)) volume T₁ t := by
    have hshift : IntervalIntegrable (fun s ↦ f₂ (s - T₁)) volume (0 + T₁) ((t - T₁) + T₁) :=
      hf₂.comp_sub_right T₁
    rw [zero_add, sub_add_cancel] at hshift
    exact hshift.congr fun s hs ↦ by
      rw [uIoc_of_le (le_of_lt ht)] at hs
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hs.1)).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  congr 1
  · refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ ?_)
    rw [uIoc_of_le hT₁] at hs; exact ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h
  · have heq : (∫ s in T₁..t, if s ≤ T₁ then f₁ s else f₂ (s - T₁)) =
        ∫ s in T₁..t, f₂ (s - T₁) :=
      intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ by
        rw [uIoc_of_le (le_of_lt ht)] at hs
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hs.1))
    rw [heq]
    have hcomp := intervalIntegral.integral_comp_sub_right f₂ T₁ (a := T₁) (b := t)
    rwa [sub_self] at hcomp

/-- Componentwise Carathéodory integral equation on `[0, T₁ + T₂]` for concatenated trajectories. -/
lemma component_integral_concat {T₁ T₂ t : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    {x₁ x₂ f₁ f₂ : ℝ → ℝ} (ht : t ∈ Icc 0 (T₁ + T₂))
    (hf₁ : IntervalIntegrable f₁ volume 0 T₁) (hf₂ : IntervalIntegrable f₂ volume 0 T₂)
    (hx₁ : ∀ s ∈ Icc 0 T₁, x₁ s = x₁ 0 + ∫ r in (0 : ℝ)..s, f₁ r)
    (hx₂ : ∀ s ∈ Icc 0 T₂, x₂ s = x₂ 0 + ∫ r in (0 : ℝ)..s, f₂ r)
    (hjoin : x₁ T₁ = x₂ 0) :
    (if t ≤ T₁ then x₁ t else x₂ (t - T₁)) =
      (if (0 : ℝ) ≤ T₁ then x₁ 0 else x₂ (0 - T₁)) +
        ∫ s in (0 : ℝ)..t, if s ≤ T₁ then f₁ s else f₂ (s - T₁) := by
  simp only [hT₁, ↓reduceIte]
  by_cases hle : t ≤ T₁
  · simp only [hle, ↓reduceIte]
    have hcongr : (∫ s in (0 : ℝ)..t, if s ≤ T₁ then f₁ s else f₂ (s - T₁)) =
        ∫ s in (0 : ℝ)..t, f₁ s :=
      intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ by
        rw [uIoc_of_le ht.1] at hs; exact ite_eq_left_iff.mpr fun h ↦ absurd (le_trans hs.2 hle) h)
    rw [hcongr]; exact hx₁ t ⟨ht.1, hle⟩
  · simp only [hle, ↓reduceIte]
    have hgt := lt_of_not_ge hle
    have ht2 : t - T₁ ∈ Icc 0 T₂ := ⟨sub_nonneg.mpr (le_of_lt hgt), tsub_le_iff_left.mpr ht.2⟩
    have ht2' : t - T₁ ∈ uIcc 0 T₂ := by rw [uIcc_of_le hT₂]; exact ht2
    rw [integral_concat hT₁ hgt hf₁ (hf₂.mono_set (uIcc_subset_uIcc_left ht2'))]
    have h1 := hx₁ T₁ ⟨hT₁, le_rfl⟩
    have h2 := hx₂ (t - T₁) ht2
    rw [hjoin] at h1; linarith

/-- Almost-everywhere property propagation across curve concatenation on `(0, T₁ + T₂]`. -/
lemma ae_Ioc_concat {T₁ T₂ : ℝ} {P₁ P₂ : ℝ → Prop}
    (h₁ : ∀ᵐ t ∂volume.restrict (Ioc 0 T₁), P₁ t)
    (h₂ : ∀ᵐ t ∂volume.restrict (Ioc 0 T₂), P₂ t) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 (T₁ + T₂)), if t ≤ T₁ then P₁ t else P₂ (t - T₁) := by
  rw [ae_restrict_iff' measurableSet_Ioc] at h₁ h₂ ⊢
  have h₂' : ∀ᵐ t ∂volume, t - T₁ ∈ Ioc 0 T₂ → P₂ (t - T₁) :=
    (measurePreserving_sub_right volume T₁).quasiMeasurePreserving.ae h₂
  filter_upwards [h₁, h₂'] with t ht1 ht2 ht
  by_cases hle : t ≤ T₁
  · simp only [hle, ↓reduceIte]; exact ht1 ⟨ht.1, hle⟩
  · simp only [hle, ↓reduceIte]
    exact ht2 ⟨sub_pos.mpr (lt_of_not_ge hle), tsub_le_iff_left.mpr ht.2⟩

private lemma const_secondTrajectory (ε : ℝ) {u₀ : HeisVec} (hu₀ : u₀ ∈ secondControlSet)
    {T : ℝ} (hT : 0 ≤ T) :
    IsAdmissibleTrajectory ε secondControlSet T
      (fun t ↦ (u₀.1 * t, u₀.2.1 * t, ε * u₀.2.2 * t)) (fun _ ↦ u₀) where
  nonneg_time := hT
  continuousOn_q := by fun_prop
  bounded_u := ⟨‖u₀‖, fun _ _ ↦ le_rfl⟩
  integrable_u1 := intervalIntegrable_const
  integrable_u2 := intervalIntegrable_const
  integrable_u3 := intervalIntegrable_const
  integrable_z_vel := by
    have hconst : (fun s : ℝ ↦
        -((u₀.2.1 * s) / 2) * u₀.1 + ((u₀.1 * s) / 2) * u₀.2.1 + ε * u₀.2.2) =
        fun _ ↦ ε * u₀.2.2 := by funext s; ring
    rw [hconst]; exact intervalIntegrable_const
  integral_x t _ := by simp [mul_comm]
  integral_y t _ := by simp [mul_comm]
  integral_z t _ := by
    have hconst : (fun s : ℝ ↦
        -((u₀.2.1 * s) / 2) * u₀.1 + ((u₀.1 * s) / 2) * u₀.2.1 + ε * u₀.2.2) =
        fun _ ↦ ε * u₀.2.2 := by funext s; ring
    rw [hconst, intervalIntegral.integral_const, smul_eq_mul]
    simp only [sub_zero]; ring
  ae_mem_U := ae_of_all _ fun _ ↦ hu₀

private lemma concat_z_vel_eq (ε T₁ : ℝ) (q₁ u₁ q₂ u₂ : ℝ → HeisVec) :
    (fun s ↦
      -((concatCurve T₁ q₁ q₂ s).2.1 / 2) * (concatControl T₁ u₁ u₂ s).1 +
        ((concatCurve T₁ q₁ q₂ s).1 / 2) * (concatControl T₁ u₁ u₂ s).2.1 +
        ε * (concatControl T₁ u₁ u₂ s).2.2) =
      fun s ↦ if s ≤ T₁ then
        -((q₁ s).2.1 / 2) * (u₁ s).1 + ((q₁ s).1 / 2) * (u₁ s).2.1 + ε * (u₁ s).2.2
      else
        -((q₂ (s - T₁)).2.1 / 2) * (u₂ (s - T₁)).1 +
          ((q₂ (s - T₁)).1 / 2) * (u₂ (s - T₁)).2.1 + ε * (u₂ (s - T₁)).2.2 := by
  funext s; by_cases h : s ≤ T₁ <;> simp [h]

private lemma admissible_concat {ε : ℝ} {U : Set HeisVec} {T₁ T₂ : ℝ}
    {q₁ u₁ q₂ u₂ : ℝ → HeisVec}
    (h₁ : IsAdmissibleTrajectory ε U T₁ q₁ u₁)
    (h₂ : IsAdmissibleTrajectory ε U T₂ q₂ u₂)
    (hjoin : q₁ T₁ = q₂ 0) :
    IsAdmissibleTrajectory ε U (T₁ + T₂) (concatCurve T₁ q₁ q₂) (concatControl T₁ u₁ u₂) where
  nonneg_time := add_nonneg h₁.nonneg_time h₂.nonneg_time
  continuousOn_q :=
    continuousOn_concatCurve h₁.nonneg_time h₂.nonneg_time h₁.continuousOn_q h₂.continuousOn_q hjoin
  bounded_u := by
    rcases h₁.bounded_u with ⟨M₁, hM₁⟩; rcases h₂.bounded_u with ⟨M₂, hM₂⟩
    refine ⟨max M₁ M₂, fun t ht ↦ ?_⟩
    by_cases hle : t ≤ T₁
    · simp only [concatControl_apply, hle, ↓reduceIte]
      exact le_trans (hM₁ t ⟨ht.1, hle⟩) (le_max_left _ _)
    · simp only [concatControl_apply, hle, ↓reduceIte]
      exact le_trans (hM₂ (t - T₁) ⟨sub_nonneg.mpr (le_of_lt (lt_of_not_ge hle)),
        tsub_le_iff_left.mpr ht.2⟩) (le_max_right _ _)
  integrable_u1 := by
    have : (fun t ↦ (concatControl T₁ u₁ u₂ t).1) =
        fun t ↦ if t ≤ T₁ then (u₁ t).1 else (u₂ (t - T₁)).1 := by
      funext t; by_cases h : t ≤ T₁ <;> simp [h]
    rw [this]; exact intervalIntegrable_concat h₁.nonneg_time h₂.nonneg_time h₁.integrable_u1
      h₂.integrable_u1
  integrable_u2 := by
    have : (fun t ↦ (concatControl T₁ u₁ u₂ t).2.1) =
        fun t ↦ if t ≤ T₁ then (u₁ t).2.1 else (u₂ (t - T₁)).2.1 := by
      funext t; by_cases h : t ≤ T₁ <;> simp [h]
    rw [this]; exact intervalIntegrable_concat h₁.nonneg_time h₂.nonneg_time h₁.integrable_u2
      h₂.integrable_u2
  integrable_u3 := by
    have : (fun t ↦ (concatControl T₁ u₁ u₂ t).2.2) =
        fun t ↦ if t ≤ T₁ then (u₁ t).2.2 else (u₂ (t - T₁)).2.2 := by
      funext t; by_cases h : t ≤ T₁ <;> simp [h]
    rw [this]; exact intervalIntegrable_concat h₁.nonneg_time h₂.nonneg_time h₁.integrable_u3
      h₂.integrable_u3
  integrable_z_vel := by
    rw [concat_z_vel_eq]
    exact intervalIntegrable_concat h₁.nonneg_time h₂.nonneg_time
      h₁.integrable_z_vel h₂.integrable_z_vel
  integral_x t ht := by
    have hcomp := component_integral_concat h₁.nonneg_time h₂.nonneg_time ht
      h₁.integrable_u1 h₂.integrable_u1 h₁.integral_x h₂.integral_x (congrArg Prod.fst hjoin)
    have hq_t : (concatCurve T₁ q₁ q₂ t).1 = if t ≤ T₁ then (q₁ t).1 else (q₂ (t - T₁)).1 := by
      by_cases h : t ≤ T₁ <;> simp [h]
    have hq_0 : (concatCurve T₁ q₁ q₂ 0).1 =
        if (0 : ℝ) ≤ T₁ then (q₁ 0).1 else (q₂ (0 - T₁)).1 := by
      simp [h₁.nonneg_time]
    have hu : (fun s ↦ (concatControl T₁ u₁ u₂ s).1) =
        fun s ↦ if s ≤ T₁ then (u₁ s).1 else (u₂ (s - T₁)).1 := by
      funext s; by_cases h : s ≤ T₁ <;> simp [h]
    rwa [hq_t, hq_0, hu]
  integral_y t ht := by
    have hcomp := component_integral_concat h₁.nonneg_time h₂.nonneg_time ht
      h₁.integrable_u2 h₂.integrable_u2 h₁.integral_y h₂.integral_y
      (congrArg (fun p : HeisVec ↦ p.2.1) hjoin)
    have hq_t : (concatCurve T₁ q₁ q₂ t).2.1 =
        if t ≤ T₁ then (q₁ t).2.1 else (q₂ (t - T₁)).2.1 := by
      by_cases h : t ≤ T₁ <;> simp [h]
    have hq_0 : (concatCurve T₁ q₁ q₂ 0).2.1 =
        if (0 : ℝ) ≤ T₁ then (q₁ 0).2.1 else (q₂ (0 - T₁)).2.1 := by
      simp [h₁.nonneg_time]
    have hu : (fun s ↦ (concatControl T₁ u₁ u₂ s).2.1) =
        fun s ↦ if s ≤ T₁ then (u₁ s).2.1 else (u₂ (s - T₁)).2.1 := by
      funext s; by_cases h : s ≤ T₁ <;> simp [h]
    rwa [hq_t, hq_0, hu]
  integral_z t ht := by
    have hcomp := component_integral_concat h₁.nonneg_time h₂.nonneg_time ht
      h₁.integrable_z_vel h₂.integrable_z_vel h₁.integral_z h₂.integral_z
      (congrArg (fun p : HeisVec ↦ p.2.2) hjoin)
    have hq_t : (concatCurve T₁ q₁ q₂ t).2.2 =
        if t ≤ T₁ then (q₁ t).2.2 else (q₂ (t - T₁)).2.2 := by
      by_cases h : t ≤ T₁ <;> simp [h]
    have hq_0 : (concatCurve T₁ q₁ q₂ 0).2.2 =
        if (0 : ℝ) ≤ T₁ then (q₁ 0).2.2 else (q₂ (0 - T₁)).2.2 := by
      simp [h₁.nonneg_time]
    rw [hq_t, hq_0, concat_z_vel_eq]; exact hcomp
  ae_mem_U := by
    filter_upwards [ae_Ioc_concat h₁.ae_mem_U h₂.ae_mem_U] with t ht
    by_cases hle : t ≤ T₁ <;> simp only [concatControl_apply, hle, ↓reduceIte] at ht ⊢ <;> exact ht

private lemma secondLength_concat {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    {u₁ u₂ : ℝ → HeisVec}
    (hint₁ : IntervalIntegrable
      (fun t ↦ √((u₁ t).2.2 ^ 2 - (u₁ t).1 ^ 2 - (u₁ t).2.1 ^ 2)) volume 0 T₁)
    (hint₂ : IntervalIntegrable
      (fun t ↦ √((u₂ t).2.2 ^ 2 - (u₂ t).1 ^ 2 - (u₂ t).2.1 ^ 2)) volume 0 T₂) :
    secondLength (T₁ + T₂) (concatControl T₁ u₁ u₂) = secondLength T₁ u₁ + secondLength T₂ u₂ := by
  simp only [secondLength_def]
  have heq : (fun t ↦ √((concatControl T₁ u₁ u₂ t).2.2 ^ 2 -
      (concatControl T₁ u₁ u₂ t).1 ^ 2 - (concatControl T₁ u₁ u₂ t).2.1 ^ 2)) =
      fun t ↦ if t ≤ T₁ then √((u₁ t).2.2 ^ 2 - (u₁ t).1 ^ 2 - (u₁ t).2.1 ^ 2)
        else √((u₂ (t - T₁)).2.2 ^ 2 - (u₂ (t - T₁)).1 ^ 2 - (u₂ (t - T₁)).2.1 ^ 2) := by
    funext t; by_cases h : t ≤ T₁ <;> simp [h]
  rw [heq]
  by_cases hT₂0 : T₂ = 0
  · subst hT₂0; simp only [add_zero, intervalIntegral.integral_same]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ ?_)
    rw [uIoc_of_le hT₁] at hs; exact ite_eq_left_iff.mpr fun hnot ↦ absurd hs.2 hnot
  · have hlt : T₁ < T₁ + T₂ := lt_add_of_pos_right T₁ (lt_of_le_of_ne hT₂ (Ne.symm hT₂0))
    have h := integral_concat hT₁ hlt hint₁ (by simpa [add_sub_cancel_left] using hint₂)
    simpa [add_sub_cancel_left] using h

private lemma secondFutureCone_subset_secondAttainableSet {ε : ℝ} (hε : 0 < ε) :
    secondFutureCone ε ⊆ secondAttainableSet ε := by
  rintro ⟨x, y, z⟩ ⟨hsq, hz⟩
  by_cases hz0 : z = 0
  · subst hz0; norm_num at hsq
    have hx0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy0 : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    subst hx0; subst hy0
    have h0 : (heisOne : HeisVec) ∈ secondControlSet := by
      simp [mem_secondControlSet_iff, heisOne_def]
    refine ⟨0, fun _ ↦ heisOne, fun _ ↦ heisOne, ?_, rfl, rfl⟩
    simpa [heisOne_def] using const_secondTrajectory ε h0 le_rfl
  · have hz_pos : 0 < z := lt_of_le_of_ne hz (Ne.symm hz0)
    let T := z / ε
    have hT : 0 < T := div_pos hz_pos hε
    let u₀ : HeisVec := (x / T, y / T, 1)
    have hu₀ : u₀ ∈ secondControlSet := by
      refine mem_secondControlSet_of_norm_sq_le zero_le_one ?_
      change (x / T) ^ 2 + (y / T) ^ 2 ≤ 1 ^ 2
      have h1 : (x / T) ^ 2 + (y / T) ^ 2 = (x ^ 2 + y ^ 2) / T ^ 2 := by ring
      have hTsq : T ^ 2 = z ^ 2 / ε ^ 2 := by dsimp [T]; ring
      rw [h1, one_pow, div_le_one (sq_pos_of_pos hT), hTsq]; exact hsq
    refine ⟨T, fun t ↦ (u₀.1 * t, u₀.2.1 * t, ε * u₀.2.2 * t), fun _ ↦ u₀,
      const_secondTrajectory ε hu₀ (le_of_lt hT), by ext <;> simp [heisOne_def], ?_⟩
    ext
    · exact div_mul_cancel₀ x (ne_of_gt hT)
    · exact div_mul_cancel₀ y (ne_of_gt hT)
    · dsimp [u₀, T]; field_simp [ne_of_gt hε]

/-- **Theorem 12 (`th:attain2`, Part 1)**: For every `ε > 0`, the second-family Lorentzian control
system admits a nontrivial periodic admissible trajectory `(q, u)` on `[0, T]` (`0 < T`,
`q 0 = q T = q₀`) with strictly positive Lorentzian length `0 < secondLength T u`. -/
theorem exists_periodic_secondTrajectory {ε : ℝ} (hε : 0 < ε) :
    ∃ T q u, IsAdmissibleTrajectory ε secondControlSet T q u ∧
      q 0 = heisOne ∧ q T = heisOne ∧ 0 < secondLength T u := by
  let u₁ : HeisVec := (1, 0, 2); let u₂ : HeisVec := (0, -1, 1)
  let u₃ : HeisVec := (-2 / 5, 3 / 5, 1)
  have hu₁ : u₁ ∈ secondControlSet :=
    mem_secondControlSet_of_norm_sq_le (by norm_num) (by norm_num)
  have hu₂ : u₂ ∈ secondControlSet :=
    mem_secondControlSet_of_norm_sq_le (by norm_num) (by norm_num)
  have hu₃ : u₃ ∈ secondControlSet :=
    mem_secondControlSet_of_norm_sq_le (by norm_num) (by norm_num)
  let T₁ := 8 * ε; let T₂ := 12 * ε; let T₃ := 20 * ε
  have hT₁ : 0 ≤ T₁ := by dsimp [T₁]; linarith
  have hT₂ : 0 ≤ T₂ := by dsimp [T₂]; linarith
  have hT₃ : 0 ≤ T₃ := by dsimp [T₃]; linarith
  let q₁ : ℝ → HeisVec := fun t ↦ (u₁.1 * t, u₁.2.1 * t, ε * u₁.2.2 * t)
  let q₂ : ℝ → HeisVec := fun t ↦ heisMul (q₁ T₁) (u₂.1 * t, u₂.2.1 * t, ε * u₂.2.2 * t)
  let q₃ : ℝ → HeisVec := fun t ↦ heisMul (q₂ T₂) (u₃.1 * t, u₃.2.1 * t, ε * u₃.2.2 * t)
  have hjoin₁₂ : q₁ T₁ = q₂ 0 := by ext <;> simp [q₁, q₂, heisMul_def]
  have hjoin₂₃ : q₂ T₂ = q₃ 0 := by ext <;> simp [q₂, q₃, heisMul_def]
  let q₁₂ := concatCurve T₁ q₁ q₂
  let u₁₂ := concatControl T₁ (fun _ ↦ u₁) (fun _ ↦ u₂)
  have hadm₁₂ := admissible_concat (const_secondTrajectory ε hu₁ hT₁)
    ((const_secondTrajectory ε hu₂ hT₂).mul_left (q₁ T₁)) hjoin₁₂
  have hjoin₁₂₃ : q₁₂ (T₁ + T₂) = q₃ 0 := by
    have hgt : ¬ T₁ + T₂ ≤ T₁ := by dsimp [T₁, T₂]; linarith
    simp only [q₁₂, concatCurve_apply, hgt, ↓reduceIte, add_sub_cancel_left]; exact hjoin₂₃
  refine ⟨(T₁ + T₂) + T₃, concatCurve (T₁ + T₂) q₁₂ q₃,
    concatControl (T₁ + T₂) u₁₂ (fun _ ↦ u₃),
    admissible_concat hadm₁₂ ((const_secondTrajectory ε hu₃ hT₃).mul_left (q₂ T₂)) hjoin₁₂₃,
    ?_, ?_, ?_⟩
  · simp [q₁₂, q₁, hT₁, add_nonneg hT₁ hT₂, heisOne_def]
  · have hgt : ¬ (T₁ + T₂) + T₃ ≤ T₁ + T₂ := by dsimp [T₃]; linarith
    simp only [concatCurve_apply, hgt, ↓reduceIte, add_sub_cancel_left]
    ext <;> simp [q₃, q₂, q₁, heisMul_def, u₁, u₂, u₃, T₁, T₂, T₃] <;> ring
  · have hlen₁ : secondLength T₁ (fun _ ↦ u₁) = T₁ * √3 := by
      simp only [secondLength_def, intervalIntegral.integral_const, smul_eq_mul, sub_zero, u₁]
      norm_num
    have hlen₂ : secondLength T₂ (fun _ ↦ u₂) = 0 := by
      simp only [secondLength_def, intervalIntegral.integral_const, smul_eq_mul, sub_zero, u₂]
      norm_num
    have hlen₃ : secondLength T₃ (fun _ ↦ u₃) = T₃ * √(12 / 25) := by
      simp only [secondLength_def, intervalIntegral.integral_const, smul_eq_mul, sub_zero, u₃]
      norm_num
    have hint₁₂ : IntervalIntegrable
        (fun t ↦ √((u₁₂ t).2.2 ^ 2 - (u₁₂ t).1 ^ 2 - (u₁₂ t).2.1 ^ 2)) volume 0 (T₁ + T₂) := by
      have heq : (fun t ↦ √((u₁₂ t).2.2 ^ 2 - (u₁₂ t).1 ^ 2 - (u₁₂ t).2.1 ^ 2)) =
          fun t ↦ if t ≤ T₁ then √(u₁.2.2 ^ 2 - u₁.1 ^ 2 - u₁.2.1 ^ 2)
            else √(u₂.2.2 ^ 2 - u₂.1 ^ 2 - u₂.2.1 ^ 2) := by
        funext t; by_cases h : t ≤ T₁ <;> simp [u₁₂, h]
      rw [heq]
      exact intervalIntegrable_concat hT₁ hT₂ intervalIntegrable_const intervalIntegrable_const
    rw [secondLength_concat (add_nonneg hT₁ hT₂) hT₃ hint₁₂ intervalIntegrable_const,
      secondLength_concat hT₁ hT₂ intervalIntegrable_const intervalIntegrable_const,
      hlen₁, hlen₂, hlen₃]
    have hpos1 : 0 < T₁ * √3 := mul_pos (by dsimp [T₁]; linarith) (Real.sqrt_pos.mpr (by norm_num))
    have hnonneg3 : 0 ≤ T₃ * √(12 / 25) := mul_nonneg hT₃ (Real.sqrt_nonneg _)
    linarith

private lemma secondAttainableSet_mul {ε : ℝ} {p r : HeisVec}
    (hp : p ∈ secondAttainableSet ε) (hr : r ∈ secondAttainableSet ε) :
    heisMul p r ∈ secondAttainableSet ε := by
  rcases hp with ⟨T₁, q₁, u₁, hadm₁, hq₁0, hq₁T⟩
  rcases hr with ⟨T₂, q₂, u₂, hadm₂, hq₂0, hq₂T⟩
  have hjoin : q₁ T₁ = heisMul p (q₂ 0) := by rw [hq₁T, hq₂0, heisMul_one]
  refine ⟨T₁ + T₂, concatCurve T₁ q₁ (fun t ↦ heisMul p (q₂ t)), concatControl T₁ u₁ u₂,
    admissible_concat hadm₁ (hadm₂.mul_left p) hjoin, ?_, ?_⟩
  · simp [hadm₁.nonneg_time, hq₁0]
  · by_cases hT₂0 : T₂ = 0
    · subst hT₂0; have hr1 : r = heisOne := hq₂T.symm.trans hq₂0
      simp only [add_zero, concatCurve_apply, le_rfl, ↓reduceIte, hq₁T, hr1, heisMul_one]
    · have hgt : ¬ T₁ + T₂ ≤ T₁ := by
        linarith [lt_of_le_of_ne hadm₂.nonneg_time (Ne.symm hT₂0)]
      simp [hgt, hq₂T]

private lemma heisOne_mem_interior_secondAttainableSet {ε : ℝ} (hε : 0 < ε) :
    heisOne ∈ interior (secondAttainableSet ε) := by
  let p₂ : HeisVec := (8 * ε, -12 * ε, -20 * ε ^ 2)
  have hp₂ : p₂ ∈ secondAttainableSet ε := by
    let u₁ : HeisVec := (1, 0, 2); let u₂ : HeisVec := (0, -1, 1)
    have hu₁ : u₁ ∈ secondControlSet :=
      mem_secondControlSet_of_norm_sq_le (by norm_num) (by norm_num)
    have hu₂ : u₂ ∈ secondControlSet :=
      mem_secondControlSet_of_norm_sq_le (by norm_num) (by norm_num)
    have h₁ : (8 * ε, 0, 16 * ε ^ 2) ∈ secondAttainableSet ε :=
      ⟨8 * ε, fun t ↦ (u₁.1 * t, u₁.2.1 * t, ε * u₁.2.2 * t), fun _ ↦ u₁,
        const_secondTrajectory ε hu₁ (by linarith),
        by ext <;> simp [heisOne_def], by ext <;> simp [u₁]; ring⟩
    have h₂ : (0, -12 * ε, 12 * ε ^ 2) ∈ secondAttainableSet ε :=
      ⟨12 * ε, fun t ↦ (u₂.1 * t, u₂.2.1 * t, ε * u₂.2.2 * t), fun _ ↦ u₂,
        const_secondTrajectory ε hu₂ (by linarith),
        by ext <;> simp [heisOne_def], by ext <;> simp [u₂]; ring⟩
    have heq : heisMul (8 * ε, 0, 16 * ε ^ 2) (0, -12 * ε, 12 * ε ^ 2) = p₂ := by
      ext <;> simp [p₂, heisMul_def]; ring
    rw [← heq]; exact secondAttainableSet_mul h₁ h₂
  let W : Set HeisVec := {v | v.1 ^ 2 + v.2.1 ^ 2 < v.2.2 ^ 2 / ε ^ 2 ∧ 0 < v.2.2}
  have hW_open : IsOpen W :=
    (isOpen_lt (by fun_prop : Continuous fun v : HeisVec ↦ v.1 ^ 2 + v.2.1 ^ 2)
      (by fun_prop : Continuous fun v : HeisVec ↦ v.2.2 ^ 2 / ε ^ 2)).inter
    (isOpen_lt continuous_const (by fun_prop : Continuous fun v : HeisVec ↦ v.2.2))
  let φ : HeisVec → HeisVec := fun r ↦ heisMul (heisInv p₂) r
  have hφ_cont : Continuous φ := by
    have : φ = fun r : HeisVec ↦
        (-p₂.1 + r.1, -p₂.2.1 + r.2.1, -p₂.2.2 + r.2.2 + (-p₂.1 * r.2.1 - r.1 * (-p₂.2.1)) / 2) :=
      rfl
    rw [this]; fun_prop
  have hφ_one : φ heisOne ∈ W := by
    have heq : φ heisOne = (-8 * ε, 12 * ε, 20 * ε ^ 2) := by
      ext <;> simp [φ, p₂, heisMul_def, heisInv_def, heisOne_def]
    rw [heq]; refine ⟨?_, by positivity⟩
    have hnum : (-8 * ε) ^ 2 + (12 * ε) ^ 2 = 208 * ε ^ 2 := by ring
    have hden : (20 * ε ^ 2) ^ 2 / ε ^ 2 = 400 * ε ^ 2 := by field_simp [ne_of_gt hε]; ring
    rw [hnum, hden]; nlinarith [sq_pos_of_pos hε]
  refine mem_interior.mpr ⟨φ ⁻¹' W, ?_, hW_open.preimage hφ_cont, hφ_one⟩
  intro r hr
  have hmul := secondAttainableSet_mul hp₂
    (secondFutureCone_subset_secondAttainableSet hε ⟨le_of_lt hr.1, le_of_lt hr.2⟩)
  have heq : heisMul p₂ (φ r) = r := by
    dsimp [φ]; rw [← heisMul_assoc, heisMul_heisInv, one_heisMul]
  rwa [heq] at hmul

/-- **Theorem 12 (`th:attain2`, Part 2)**: For every `ε > 0`, the second-family Lorentzian control
system is globally controllable (`secondAttainableSetFrom ε q₁ = Set.univ` for all `q₁ ∈ M`). -/
theorem isGloballyControllable_second {ε : ℝ} (hε : 0 < ε) (q₁ q₂ : HeisVec) :
    q₂ ∈ secondAttainableSetFrom ε q₁ := by
  rcases Metric.mem_nhds_iff.mp
      (mem_interior_iff_mem_nhds.mp (heisOne_mem_interior_secondAttainableSet hε))
    with ⟨δ, hδ, hball⟩
  let d : HeisVec := heisMul (heisInv q₁) q₂
  obtain ⟨N, hN⟩ := exists_nat_gt (‖d‖ / δ)
  have hN_pos : 0 < (N : ℝ) := lt_of_le_of_lt (div_nonneg (norm_nonneg d) (le_of_lt hδ)) hN
  have hstep_mem : ((1 / (N : ℝ)) • d) ∈ secondAttainableSet ε := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, heisOne_def]
    have hsub : ((1 / (N : ℝ)) • d) - (0, 0, 0) = (1 / (N : ℝ)) • d := sub_zero _
    rw [hsub, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr (le_of_lt hN_pos)),
      one_div_mul_eq_div, div_lt_iff₀ hN_pos]
    have hlt := (div_lt_iff₀ hδ).mp hN
    linarith [mul_comm (N : ℝ) δ]
  have hmul_k : ∀ k : ℕ, ((k : ℝ) / (N : ℝ)) • d ∈ secondAttainableSet ε := by
    intro k; induction k with
    | zero =>
      have h0 : (((0 : ℕ) : ℝ) / (N : ℝ)) • d = heisOne := by ext <;> simp [heisOne_def]
      rw [h0]
      exact secondFutureCone_subset_secondAttainableSet hε
        ⟨by simp [heisOne_def], by simp [heisOne_def]⟩
    | succ k ih =>
      have heq : heisMul (((k : ℝ) / (N : ℝ)) • d) ((1 / (N : ℝ)) • d) =
          (((k + 1 : ℕ) : ℝ) / (N : ℝ)) • d := by
        ext <;> simp [heisMul_def, smul_eq_mul] <;> ring
      rw [← heq]; exact secondAttainableSet_mul ih hstep_mem
  have hd_mem : d ∈ secondAttainableSet ε := by
    have hN_eq : ((N : ℝ) / (N : ℝ)) • d = d := by rw [div_self (ne_of_gt hN_pos), one_smul]
    simpa [hN_eq] using hmul_k N
  rcases hd_mem with ⟨T, q_cur, u, hadm, hq0, hqT⟩
  refine ⟨T, fun t ↦ heisMul q₁ (q_cur t), u, hadm.mul_left q₁, ?_, ?_⟩
  · dsimp only; rw [hq0, heisMul_one]
  · dsimp only; rw [hqT]; dsimp [d]; rw [← heisMul_assoc, heisMul_heisInv, one_heisMul]

/-! ### 3. Non-Existence of Optimal Trajectories (Corollary 2) -/

private lemma integrable_secondLength_integrand {ε T : ℝ} {q u : ℝ → HeisVec}
    (hadm : IsAdmissibleTrajectory ε secondControlSet T q u) :
    IntervalIntegrable
      (fun t ↦ √((u t).2.2 ^ 2 - (u t).1 ^ 2 - (u t).2.1 ^ 2)) volume 0 T := by
  rcases hadm.bounded_u with ⟨M, hM⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hadm.nonneg_time]
  have hmeas : AEStronglyMeasurable
      (fun t ↦ √((u t).2.2 ^ 2 - (u t).1 ^ 2 - (u t).2.1 ^ 2))
      (volume.restrict (Ioc 0 T)) :=
    Real.continuous_sqrt.comp_aestronglyMeasurable
      (((hadm.integrable_u3.aestronglyMeasurable.pow 2).sub
        (hadm.integrable_u1.aestronglyMeasurable.pow 2)).sub
        (hadm.integrable_u2.aestronglyMeasurable.pow 2))
  refine ⟨hmeas, HasFiniteIntegral.of_bounded (C := √(M ^ 2)) ?_⟩
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine ae_of_all _ fun t ht ↦ ?_
  have hu3_abs : |(u t).2.2| ≤ M := by
    simpa [Real.norm_eq_abs] using le_trans (norm_snd_le (u t).2)
      (le_trans (norm_snd_le (u t)) (hM t ⟨le_of_lt ht.1, ht.2⟩))
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  apply Real.sqrt_le_sqrt
  have hu3_sq : (u t).2.2 ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs (u t).2.2]; exact sq_le_sq' (by linarith [abs_nonneg (u t).2.2]) hu3_abs
  linarith [sq_nonneg (u t).1, sq_nonneg (u t).2.1]

/-- **Corollary 2**: For every `ε > 0` and any target point `q₁ ∈ M`, there exists no optimal
(length-maximizing) admissible trajectory for the second family. -/
theorem not_exists_secondOptimal {ε : ℝ} (hε : 0 < ε) (q₁ : HeisVec) :
    ¬ ∃ T_star q_star u_star, IsSecondOptimal ε q₁ T_star q_star u_star := by
  rintro ⟨T_star, q_star, u_star, hadm_s, hq0_s, hqT_s, hmax⟩
  rcases exists_periodic_secondTrajectory hε with ⟨T₀, q₀, u₀, hadm₀, hq0_0, hqT_0, hlen₀⟩
  have hadm_cat := admissible_concat hadm₀ hadm_s (hqT_0.trans hq0_s.symm)
  have hq0_cat : concatCurve T₀ q₀ q_star 0 = heisOne := by simp [hadm₀.nonneg_time, hq0_0]
  have hqT_cat : concatCurve T₀ q₀ q_star (T₀ + T_star) = q₁ := by
    by_cases hTs0 : T_star = 0
    · subst hTs0; simp only [add_zero, concatCurve_apply, le_rfl, ↓reduceIte, hqT_0]
      exact hq0_s.symm.trans hqT_s
    · have hgt : ¬ T₀ + T_star ≤ T₀ := by
        linarith [lt_of_le_of_ne hadm_s.nonneg_time (Ne.symm hTs0)]
      simp [hgt, hqT_s]
  have hlen_cat := secondLength_concat hadm₀.nonneg_time hadm_s.nonneg_time
    (integrable_secondLength_integrand hadm₀) (integrable_secondLength_integrand hadm_s)
  have hle := hmax (T₀ + T_star) (concatCurve T₀ q₀ q_star) (concatControl T₀ u₀ u_star)
    hadm_cat hq0_cat hqT_cat
  linarith

/-! ### 4. Normal and Abnormal Extremals and Conjugate Points (Sections 3.5–3.6) -/

/-- Normal extremal trajectory `t ↦ (x(t), y(t), z(t))` of the second family with initial
vertical covector `(h₁₀, h₂₀, h₃)` and `τ = h₃ * t` (Section 3.5.1, eqs. `xt2`–`zt2`). -/
def secondNormalExtremal (ε h₁₀ h₂₀ h₃ t : ℝ) : HeisVec :=
  let τ := h₃ * t
  ((h₁₀ * Real.sin τ + h₂₀ * (Real.cos τ - 1)) / h₃,
   (h₂₀ * Real.sin τ - h₁₀ * (Real.cos τ - 1)) / h₃,
   ((ε ^ 2 * h₃ ^ 2 - 1) / (2 * h₃ ^ 2)) * (τ - Real.sin τ) - ε ^ 2 * τ)

/-- Definitional unfolding of `secondNormalExtremal`. -/
lemma secondNormalExtremal_def (ε h₁₀ h₂₀ h₃ t : ℝ) :
    secondNormalExtremal ε h₁₀ h₂₀ h₃ t =
      let τ := h₃ * t
      ((h₁₀ * Real.sin τ + h₂₀ * (Real.cos τ - 1)) / h₃,
       (h₂₀ * Real.sin τ - h₁₀ * (Real.cos τ - 1)) / h₃,
       ((ε ^ 2 * h₃ ^ 2 - 1) / (2 * h₃ ^ 2)) * (τ - Real.sin τ) - ε ^ 2 * τ) := by
  unfold secondNormalExtremal; rfl

/-- Initial value `secondNormalExtremal ε h₁₀ h₂₀ h₃ 0 = heisOne`. -/
@[simp] theorem secondNormalExtremal_zero (ε h₁₀ h₂₀ h₃ : ℝ) :
    secondNormalExtremal ε h₁₀ h₂₀ h₃ 0 = heisOne := by
  ext <;> simp [secondNormalExtremal_def, heisOne_def]

/-- Abnormal extremal trajectory `t ↦ (x(t), y(t), z(t))` of the second family with `τ = h₃ * t`
and `z = -(ε² / 2)(τ + sin τ)` (Section 3.5.2). -/
def secondAbnormalExtremal (ε h₁₀ h₂₀ h₃ t : ℝ) : HeisVec :=
  let τ := h₃ * t
  ((h₁₀ * Real.sin τ + h₂₀ * (Real.cos τ - 1)) / h₃,
   (h₂₀ * Real.sin τ - h₁₀ * (Real.cos τ - 1)) / h₃,
   -(ε ^ 2 / 2) * (τ + Real.sin τ))

/-- Definitional unfolding of `secondAbnormalExtremal`. -/
lemma secondAbnormalExtremal_def (ε h₁₀ h₂₀ h₃ t : ℝ) :
    secondAbnormalExtremal ε h₁₀ h₂₀ h₃ t =
      let τ := h₃ * t
      ((h₁₀ * Real.sin τ + h₂₀ * (Real.cos τ - 1)) / h₃,
       (h₂₀ * Real.sin τ - h₁₀ * (Real.cos τ - 1)) / h₃,
       -(ε ^ 2 / 2) * (τ + Real.sin τ)) := by
  unfold secondAbnormalExtremal; rfl

/-- Exponential mapping `Exp(θ, φ, τ)` of the second family on the hyperboloid sheet
`h₁₀ = sinh θ cos φ`, `h₂₀ = sinh θ sin φ`, `ε h₃ = -cosh θ` (`τ = h₃ t`). -/
def secondExp (ε θ φ τ : ℝ) : HeisVec :=
  (-ε * Real.tanh θ * (Real.cos φ * Real.sin τ + Real.sin φ * (Real.cos τ - 1)),
   -ε * Real.tanh θ * (Real.sin φ * Real.sin τ - Real.cos φ * (Real.cos τ - 1)),
   (ε ^ 2 / 2) * Real.tanh θ ^ 2 * (τ - Real.sin τ) - ε ^ 2 * τ)

/-- Definitional unfolding of `secondExp`. -/
lemma secondExp_def (ε θ φ τ : ℝ) :
    secondExp ε θ φ τ =
      (-ε * Real.tanh θ * (Real.cos φ * Real.sin τ + Real.sin φ * (Real.cos τ - 1)),
       -ε * Real.tanh θ * (Real.sin φ * Real.sin τ - Real.cos φ * (Real.cos τ - 1)),
       (ε ^ 2 / 2) * Real.tanh θ ^ 2 * (τ - Real.sin τ) - ε ^ 2 * τ) := by
  unfold secondExp; rfl

/-- Equivalence between `secondExp ε θ φ τ` and `secondNormalExtremal` at
`h₁₀ = sinh θ cos φ`, `h₂₀ = sinh θ sin φ`, `h₃ = -cosh θ / ε`, and `t = -ε * τ / cosh θ`. -/
theorem secondExp_eq_secondNormalExtremal {ε : ℝ} (hε : ε ≠ 0) (θ φ τ : ℝ) :
    secondExp ε θ φ τ =
      secondNormalExtremal ε (Real.sinh θ * Real.cos φ) (Real.sinh θ * Real.sin φ)
        (-Real.cosh θ / ε) (-ε * τ / Real.cosh θ) := by
  have hcosh : Real.cosh θ ≠ 0 := ne_of_gt (Real.cosh_pos θ)
  have hτ : (-Real.cosh θ / ε) * (-ε * τ / Real.cosh θ) = τ := by field_simp [hε, hcosh]
  ext
  · simp only [secondExp_def, secondNormalExtremal_def, hτ, Real.tanh_eq_sinh_div_cosh]
    field_simp [hε, hcosh]
  · simp only [secondExp_def, secondNormalExtremal_def, hτ, Real.tanh_eq_sinh_div_cosh]
    field_simp [hε, hcosh]
  · simp only [secondExp_def, secondNormalExtremal_def, hτ, Real.tanh_eq_sinh_div_cosh]
    have hsq : Real.cosh θ ^ 2 - 1 = Real.sinh θ ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq θ]
    field_simp [hε, hcosh]
    linarith [mul_comm (Real.cosh θ ^ 2 - 1) (τ - Real.sin τ),
      congrArg (· * (τ - Real.sin τ)) hsq]

/-- Trigonometric factor `f(θ, τ) = 2(1 - cos τ)/cosh² θ + τ sin τ tanh² θ` in the Jacobian of
`secondExp`. -/
def secondJacFactor (θ τ : ℝ) : ℝ :=
  2 * (1 - Real.cos τ) / Real.cosh θ ^ 2 + τ * Real.sin τ * Real.tanh θ ^ 2

/-- Definitional unfolding of `secondJacFactor`. -/
lemma secondJacFactor_def (θ τ : ℝ) :
    secondJacFactor θ τ =
      2 * (1 - Real.cos τ) / Real.cosh θ ^ 2 + τ * Real.sin τ * Real.tanh θ ^ 2 := by
  unfold secondJacFactor; rfl

/-- Jacobian function `J(ε, θ, τ) = (ε⁴ sinh θ / cosh θ) * f(θ, τ)` of the second-family
exponential mapping (Section 3.6). -/
def secondExpJacobian (ε θ τ : ℝ) : ℝ :=
  (ε ^ 4 * Real.sinh θ / Real.cosh θ) *
    (2 * (1 - Real.cos τ) / Real.cosh θ ^ 2 + τ * Real.sin τ * Real.tanh θ ^ 2)

/-- Definitional unfolding of `secondExpJacobian`. -/
lemma secondExpJacobian_def (ε θ τ : ℝ) :
    secondExpJacobian ε θ τ =
      (ε ^ 4 * Real.sinh θ / Real.cosh θ) * secondJacFactor θ τ := by
  unfold secondExpJacobian secondJacFactor; rfl

/-- Exact 3×3 Jacobian matrix `∂(x, y, z) / ∂(θ, φ, τ)` of `(θ, φ, τ) ↦ secondExp ε θ φ τ`. -/
def secondExpJacobianMatrix (ε θ φ τ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(-ε / Real.cosh θ ^ 2) * (Real.cos φ * Real.sin τ + Real.sin φ * (Real.cos τ - 1)),
     ε * Real.tanh θ * (Real.sin φ * Real.sin τ - Real.cos φ * (Real.cos τ - 1)),
     -ε * Real.tanh θ * Real.cos (φ + τ);
     (-ε / Real.cosh θ ^ 2) * (Real.sin φ * Real.sin τ - Real.cos φ * (Real.cos τ - 1)),
     -ε * Real.tanh θ * (Real.cos φ * Real.sin τ + Real.sin φ * (Real.cos τ - 1)),
     -ε * Real.tanh θ * Real.sin (φ + τ);
     (ε ^ 2 * Real.sinh θ / Real.cosh θ ^ 3) * (τ - Real.sin τ),
     0,
     (ε ^ 2 / 2) * Real.tanh θ ^ 2 * (1 - Real.cos τ) - ε ^ 2]

/-- Definitional unfolding of `secondExpJacobianMatrix`. -/
lemma secondExpJacobianMatrix_def (ε θ φ τ : ℝ) :
    secondExpJacobianMatrix ε θ φ τ =
      !![(-ε / Real.cosh θ ^ 2) * (Real.cos φ * Real.sin τ + Real.sin φ * (Real.cos τ - 1)),
         ε * Real.tanh θ * (Real.sin φ * Real.sin τ - Real.cos φ * (Real.cos τ - 1)),
         -ε * Real.tanh θ * Real.cos (φ + τ);
         (-ε / Real.cosh θ ^ 2) * (Real.sin φ * Real.sin τ - Real.cos φ * (Real.cos τ - 1)),
         -ε * Real.tanh θ * (Real.cos φ * Real.sin τ + Real.sin φ * (Real.cos τ - 1)),
         -ε * Real.tanh θ * Real.sin (φ + τ);
         (ε ^ 2 * Real.sinh θ / Real.cosh θ ^ 3) * (τ - Real.sin τ),
         0,
         (ε ^ 2 / 2) * Real.tanh θ ^ 2 * (1 - Real.cos τ) - ε ^ 2] := by
  unfold secondExpJacobianMatrix; rfl

private lemma secondExpJacobianMatrix_entries (ε θ φ τ : ℝ) :
    secondExpJacobianMatrix ε θ φ τ 0 0 =
      (-ε / Real.cosh θ ^ 2) * (Real.cos φ * Real.sin τ + Real.sin φ * (Real.cos τ - 1)) ∧
    secondExpJacobianMatrix ε θ φ τ 0 1 =
      ε * Real.tanh θ * (Real.sin φ * Real.sin τ - Real.cos φ * (Real.cos τ - 1)) ∧
    secondExpJacobianMatrix ε θ φ τ 0 2 =
      -ε * Real.tanh θ * Real.cos (φ + τ) ∧
    secondExpJacobianMatrix ε θ φ τ 1 0 =
      (-ε / Real.cosh θ ^ 2) * (Real.sin φ * Real.sin τ - Real.cos φ * (Real.cos τ - 1)) ∧
    secondExpJacobianMatrix ε θ φ τ 1 1 =
      -ε * Real.tanh θ * (Real.cos φ * Real.sin τ + Real.sin φ * (Real.cos τ - 1)) ∧
    secondExpJacobianMatrix ε θ φ τ 1 2 =
      -ε * Real.tanh θ * Real.sin (φ + τ) ∧
    secondExpJacobianMatrix ε θ φ τ 2 0 =
      (ε ^ 2 * Real.sinh θ / Real.cosh θ ^ 3) * (τ - Real.sin τ) ∧
    secondExpJacobianMatrix ε θ φ τ 2 1 = 0 ∧
    secondExpJacobianMatrix ε θ φ τ 2 2 =
      (ε ^ 2 / 2) * Real.tanh θ ^ 2 * (1 - Real.cos τ) - ε ^ 2 := by
  unfold secondExpJacobianMatrix
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Each entry of `secondExpJacobianMatrix ε θ φ τ` is the partial derivative of `secondExp` with
respect to `(θ, φ, τ)`. -/
theorem secondExp_hasDerivAt_entries (ε θ φ τ : ℝ) :
    HasDerivAt (fun s ↦ (secondExp ε s φ τ).1) (secondExpJacobianMatrix ε θ φ τ 0 0) θ ∧
    HasDerivAt (fun s ↦ (secondExp ε θ s τ).1) (secondExpJacobianMatrix ε θ φ τ 0 1) φ ∧
    HasDerivAt (fun s ↦ (secondExp ε θ φ s).1) (secondExpJacobianMatrix ε θ φ τ 0 2) τ ∧
    HasDerivAt (fun s ↦ (secondExp ε s φ τ).2.1) (secondExpJacobianMatrix ε θ φ τ 1 0) θ ∧
    HasDerivAt (fun s ↦ (secondExp ε θ s τ).2.1) (secondExpJacobianMatrix ε θ φ τ 1 1) φ ∧
    HasDerivAt (fun s ↦ (secondExp ε θ φ s).2.1) (secondExpJacobianMatrix ε θ φ τ 1 2) τ ∧
    HasDerivAt (fun s ↦ (secondExp ε s φ τ).2.2) (secondExpJacobianMatrix ε θ φ τ 2 0) θ ∧
    HasDerivAt (fun s ↦ (secondExp ε θ s τ).2.2) (secondExpJacobianMatrix ε θ φ τ 2 1) φ ∧
    HasDerivAt (fun s ↦ (secondExp ε θ φ s).2.2) (secondExpJacobianMatrix ε θ φ τ 2 2) τ := by
  have hcosh : Real.cosh θ ≠ 0 := ne_of_gt (Real.cosh_pos θ)
  have htanh_deriv : HasDerivAt Real.tanh (1 / Real.cosh θ ^ 2) θ := by
    have h := (Real.hasDerivAt_sinh θ).div (Real.hasDerivAt_cosh θ) hcosh
    have hfn : Real.tanh = fun s ↦ Real.sinh s / Real.cosh s := funext Real.tanh_eq_sinh_div_cosh
    rw [hfn]; convert h using 1
    have hsq : Real.cosh θ ^ 2 - Real.sinh θ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq θ
    field_simp [hcosh]; linarith
  rcases secondExpJacobianMatrix_entries ε θ φ τ with
    ⟨hM00, hM01, hM02, hM10, hM11, hM12, hM20, hM21, hM22⟩
  rw [hM00, hM01, hM02, hM10, hM11, hM12, hM20, hM21, hM22]
  simp only [secondExp_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert ((htanh_deriv.const_mul (-ε)).mul_const
      (Real.cos φ * Real.sin τ + Real.sin φ * (Real.cos τ - 1))) using 1; ring
  · have hA : HasDerivAt (fun s ↦ Real.cos s * Real.sin τ + Real.sin s * (Real.cos τ - 1))
        (-(Real.sin φ * Real.sin τ - Real.cos φ * (Real.cos τ - 1))) φ := by
      convert ((Real.hasDerivAt_cos φ).mul_const (Real.sin τ)).add
        ((Real.hasDerivAt_sin φ).mul_const (Real.cos τ - 1)) using 1; ring
    convert (hA.const_mul (-ε * Real.tanh θ)) using 1; ring
  · have hA : HasDerivAt (fun s ↦ Real.cos φ * Real.sin s + Real.sin φ * (Real.cos s - 1))
        (Real.cos (φ + τ)) τ := by
      convert (((Real.hasDerivAt_sin τ).const_mul (Real.cos φ)).add
        (((Real.hasDerivAt_cos τ).sub_const 1).const_mul (Real.sin φ))) using 1
      rw [Real.cos_add]; ring
    exact hA.const_mul (-ε * Real.tanh θ)
  · convert ((htanh_deriv.const_mul (-ε)).mul_const
      (Real.sin φ * Real.sin τ - Real.cos φ * (Real.cos τ - 1))) using 1; ring
  · have hB : HasDerivAt (fun s ↦ Real.sin s * Real.sin τ - Real.cos s * (Real.cos τ - 1))
        (Real.cos φ * Real.sin τ + Real.sin φ * (Real.cos τ - 1)) φ := by
      convert ((Real.hasDerivAt_sin φ).mul_const (Real.sin τ)).sub
        ((Real.hasDerivAt_cos φ).mul_const (Real.cos τ - 1)) using 1; ring
    exact hB.const_mul (-ε * Real.tanh θ)
  · have hB : HasDerivAt (fun s ↦ Real.sin φ * Real.sin s - Real.cos φ * (Real.cos s - 1))
        (Real.sin (φ + τ)) τ := by
      convert (((Real.hasDerivAt_sin τ).const_mul (Real.sin φ)).sub
        (((Real.hasDerivAt_cos τ).sub_const 1).const_mul (Real.cos φ))) using 1
      rw [Real.sin_add]; ring
    exact hB.const_mul (-ε * Real.tanh θ)
  · have ht2 : HasDerivAt (fun s ↦ Real.tanh s ^ 2)
        (2 * Real.tanh θ * (1 / Real.cosh θ ^ 2)) θ := by
      convert htanh_deriv.pow 2 using 1; ring
    convert (((ht2.const_mul (ε ^ 2 / 2)).mul_const (τ - Real.sin τ)).sub_const (ε ^ 2 * τ))
      using 1
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hcosh]
  · exact hasDerivAt_const φ _
  · have hτ : HasDerivAt (fun s ↦ s - Real.sin s) (1 - Real.cos τ) τ :=
      (hasDerivAt_id τ).sub (Real.hasDerivAt_sin τ)
    convert ((hτ.const_mul ((ε ^ 2 / 2) * Real.tanh θ ^ 2)).sub
      ((hasDerivAt_id τ).const_mul (ε ^ 2))) using 1
    · funext s; simp
    · ring

/-- Exact determinant formula relating the 3×3 Jacobian determinant of `secondExp` to
`secondExpJacobian ε θ τ`:
`det (∂(x, y, z)/∂(θ, φ, τ)) = -secondExpJacobian ε θ τ / cosh² θ`. -/
theorem secondExpJacobian_eq (ε θ φ τ : ℝ) :
    Matrix.det (secondExpJacobianMatrix ε θ φ τ) =
      -(secondExpJacobian ε θ τ / Real.cosh θ ^ 2) := by
  have hcosh : Real.cosh θ ≠ 0 := ne_of_gt (Real.cosh_pos θ)
  rcases secondExpJacobianMatrix_entries ε θ φ τ with
    ⟨hM00, hM01, hM02, hM10, hM11, hM12, hM20, hM21, hM22⟩
  rw [Matrix.det_fin_three, hM00, hM01, hM02, hM10, hM11, hM12, hM20, hM21, hM22]
  simp only [secondExpJacobian_def, secondJacFactor_def,
    Real.cos_add, Real.sin_add, Real.tanh_eq_sinh_div_cosh]
  set A := Real.cos φ * Real.sin τ + Real.sin φ * (Real.cos τ - 1)
  set C := Real.sin φ * Real.sin τ - Real.cos φ * (Real.cos τ - 1)
  set cφτ := Real.cos φ * Real.cos τ - Real.sin φ * Real.sin τ
  set sφτ := Real.sin φ * Real.cos τ + Real.cos φ * Real.sin τ
  have hsc : Real.sin τ ^ 2 + Real.cos τ ^ 2 = 1 := Real.sin_sq_add_cos_sq τ
  have hsp : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  have hch : Real.cosh θ ^ 2 - Real.sinh θ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq θ
  have hAC : A ^ 2 + C ^ 2 = 2 * (1 - Real.cos τ) := by
    dsimp [A, C]
    linear_combination (Real.sin τ ^ 2 + (Real.cos τ - 1) ^ 2) * hsp + hsc
  have hcross : C * sφτ + A * cφτ = Real.sin τ := by
    dsimp [A, C, cφτ, sφτ]
    linear_combination Real.sin τ * hsp
  set r := ε ^ 2 / 2 * (Real.sinh θ / Real.cosh θ) ^ 2 * (1 - Real.cos τ) - ε ^ 2
  have hdet_simp :
      -ε / Real.cosh θ ^ 2 * A * (-ε * (Real.sinh θ / Real.cosh θ) * A) * r -
          -ε / Real.cosh θ ^ 2 * A * (-ε * (Real.sinh θ / Real.cosh θ) * sφτ) * 0 -
        ε * (Real.sinh θ / Real.cosh θ) * C * (-ε / Real.cosh θ ^ 2 * C) * r +
        ε * (Real.sinh θ / Real.cosh θ) * C * (-ε * (Real.sinh θ / Real.cosh θ) * sφτ) *
          (ε ^ 2 * Real.sinh θ / Real.cosh θ ^ 3 * (τ - Real.sin τ)) +
        -ε * (Real.sinh θ / Real.cosh θ) * cφτ * (-ε / Real.cosh θ ^ 2 * C) * 0 -
        -ε * (Real.sinh θ / Real.cosh θ) * cφτ * (-ε * (Real.sinh θ / Real.cosh θ) * A) *
          (ε ^ 2 * Real.sinh θ / Real.cosh θ ^ 3 * (τ - Real.sin τ)) =
      (ε ^ 2 * Real.sinh θ / Real.cosh θ ^ 3 * r) * (A ^ 2 + C ^ 2) -
        (ε ^ 4 * Real.sinh θ ^ 3 / Real.cosh θ ^ 5 * (τ - Real.sin τ)) * (C * sφτ + A * cφτ) := by
    ring
  rw [hdet_simp, hAC, hcross]
  dsimp [r]
  field_simp [hcosh]
  linear_combination (ε ^ 4 * Real.sinh θ ^ 3) * hsc +
    (2 * ε ^ 4 * Real.sinh θ * (Real.cos τ - 1)) * hch

/-- Characterization of the vanishing of `secondJacFactor θ τ`:
`secondJacFactor θ τ = 0 ↔ 2(1 - cos τ) + τ sin τ sinh² θ = 0`. -/
theorem secondJacFactor_eq_zero_iff (θ τ : ℝ) :
    secondJacFactor θ τ = 0 ↔
      2 * (1 - Real.cos τ) + τ * Real.sin τ * Real.sinh θ ^ 2 = 0 := by
  have hcosh : Real.cosh θ ≠ 0 := ne_of_gt (Real.cosh_pos θ)
  simp only [secondJacFactor_def, Real.tanh_eq_sinh_div_cosh, div_pow]
  have h1 : 2 * (1 - Real.cos τ) / Real.cosh θ ^ 2 +
      τ * Real.sin τ * (Real.sinh θ ^ 2 / Real.cosh θ ^ 2) =
      (2 * (1 - Real.cos τ) + τ * Real.sin τ * Real.sinh θ ^ 2) / Real.cosh θ ^ 2 := by ring
  rw [h1, div_eq_zero_iff]; simp [hcosh]

/-- **Proposition 6 (`prop:conj2`)**: Along the vertical extremal ray `θ = 0` (`h₃ = -1 / ε`), the
Jacobian factor `f(0, h₃ t) = 2(1 - cos(h₃ t))` vanishes at positive times `t > 0` if and only if
`t = 2 * π * n / |h₃|` for some `n ≥ 1`, giving vertical conjugate points `(0, 0, 2 * π * n * ε²)`
and first positive conjugate time `2 * π / |h₃|`. -/
theorem second_vertical_conjugate_times_iff {ε : ℝ} (hε : 0 < ε) (φ t : ℝ) (ht : 0 < t) :
    let h₃ := -Real.cosh 0 / ε
    secondJacFactor 0 (h₃ * t) = 0 ↔
      ∃ n : ℕ, 1 ≤ n ∧ t = 2 * Real.pi * n / |h₃| ∧
        secondExp ε 0 φ (h₃ * t) = (0, 0, 2 * Real.pi * n * ε ^ 2) := by
  dsimp only
  have h3_eq : -Real.cosh 0 / ε = -1 / ε := by rw [Real.cosh_zero]
  have habs : |-Real.cosh 0 / ε| = 1 / ε := by
    rw [h3_eq, neg_div, abs_neg, abs_of_pos (one_div_pos.mpr hε)]
  constructor
  · intro hf
    rw [secondJacFactor_eq_zero_iff] at hf
    simp only [Real.sinh_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hf
    rcases (Real.cos_eq_one_iff _).mp (by linarith) with ⟨k, hk⟩
    have hτ_neg : (-Real.cosh 0 / ε) * t < 0 := by
      rw [h3_eq]; exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) hε) ht
    have hk_neg : (k : ℝ) < 0 := by
      have h2pi : 0 < 2 * Real.pi := by positivity
      by_contra hge; push Not at hge
      have : 0 ≤ (k : ℝ) * (2 * Real.pi) := mul_nonneg hge (le_of_lt h2pi)
      linarith
    have hk_int : k < 0 := Int.cast_lt_zero.mp hk_neg
    have hnat : ((-k).toNat : ℝ) = -(k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
    have hτ_val : (-Real.cosh 0 / ε) * t = -(2 * Real.pi * ((-k).toNat : ℝ)) := by
      rw [hnat, ← hk]; ring
    have ht_eq : t = 2 * Real.pi * ((-k).toNat : ℝ) / (1 / ε) := by
      have h1 : (-1 / ε) * t = -(2 * Real.pi * ((-k).toNat : ℝ)) := by
        rw [← h3_eq]; exact hτ_val
      field_simp [ne_of_gt hε] at h1 ⊢; linarith
    refine ⟨(-k).toNat, by omega, by rw [habs]; exact ht_eq, ?_⟩
    ext
    · simp [secondExp_def]
    · simp [secondExp_def]
    · simp only [secondExp_def, Real.tanh_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul,
        zero_sub]
      rw [hτ_val]; ring
  · rintro ⟨n, _, ht_eq, _⟩
    rw [secondJacFactor_eq_zero_iff]
    simp only [Real.sinh_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
    have hτ_val : (-Real.cosh 0 / ε) * t = -(2 * Real.pi * (n : ℝ)) := by
      rw [ht_eq, habs, h3_eq]; field_simp [ne_of_gt hε]
    rw [hτ_val, Real.cos_neg]
    have heq : 2 * Real.pi * (n : ℝ) = (n : ℝ) * (2 * Real.pi) := by ring
    rw [heq, Real.cos_nat_mul_two_pi n]; ring

end Papers.arxiv_2511_19140
