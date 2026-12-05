module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Navdeep Kumar, Adarsh Gupta, Maxence
   Mohamed Elfatihi, Giorgia Ramponi, Kfir Yehuda Levy, Shie Mannor, "Dual Formulation for
   Non-Rectangular Lp Robust Markov Decision Processes", arXiv:2502.09432,
   https://arxiv.org/abs/2502.09432. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Contracting
public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import Papers.arxiv_2502_09432.GSTD
public import Papers.arxiv_2502_09432.Geometry

import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sherman–Morrison, Rank-One Perturbations, and Rectangular $L_p$ Robust Bellman Theory

This module formalizes Sherman–Morrison rank-one perturbation identities, strict denominator
positivity, and the `sa`-rectangular and `s`-rectangular robust Bellman fixed-point theory from
Sections 2–3, Appendix A (`rs:Lprvi`, `bg:worstPm`), Appendix C (`app:bg:ShermanMorrisonFormula`,
denominator positivity), and Appendix D (`eq:kappaDual`) of
*Dual Formulation for Non-Rectangular $L_p$ Robust Markov Decision Processes* (`arXiv:2502.09432`).

## Main definitions

- `dualPenalty`: the nominal dual penalty functional
  $\langle d^\pi, b^\pi \rangle \langle k, v^\pi_R \rangle /
  (1 + \gamma \langle k, v^\pi_b \rangle)$.
- `saRobustBellman`, `sRobustBellman`: the `sa`-rectangular and `s`-rectangular robust Bellman
  operators.
- `saRobustValue`, `sRobustValue`: their unique fixed points $v^\pi_{\mathcal{U}^{\texttt{sa}}_p}$
  and $v^\pi_{\mathcal{U}^{\texttt{s}}_p}$.

## Main results

- `shermanMorrison_isUnit_iff`, `shermanMorrison_inv`: recall of Proposition
  `app:bg:ShermanMorrisonFormula` via `PaperLib.LinearAlgebra.Matrix.Woodbury`.
- `denom_pos_of_saRect`, `denom_pos_of_nonRect`, `denom_pos_of_sRect`: strict denominator
  positivity $1 + \gamma k^\top D^\pi b^\pi > 0$ (`main.tex:975–982`).
- `returnVal_rankOneKernel`: exact Sherman–Morrison rank-one perturbation return identity.
- `robustReturn_saRectSet_eq_gstd`, `robustReturn_sRectSet_eq_gstd`: Proposition `rs:Lprvi`
  (`main.tex:826–832`).
- `saRectSet_exists_rankOne_worstKernel`, `sRectSet_exists_rankOne_worstKernel`: Proposition
  `main:bg:worstPm` / `bg:worstPm` (`main.tex:288–294, 845–850`).
- `gstd_saRobustValue_eq_sSup`, `gstd_saRobustValue_eq_sSup_unitSphere`,
  `robustReturn_saRectSet_dual`: Equation `eq:kappaDual` and Lemma `main.tex:1150–1163`.
-/

public section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2502_09432

section ShermanMorrisonAndRankOne

variable {S A : Type*}

/-- **Proposition `app:bg:ShermanMorrisonFormula` (`main.tex:917–921`), invertibility condition:**
Direct recall from `PaperLib.LinearAlgebra.Matrix.Woodbury`. -/
theorem shermanMorrison_isUnit_iff [Fintype S] [DecidableEq S] {M : Matrix S S ℝ}
    (hM : IsUnit M) (u v : S → ℝ) :
    IsUnit (M + Matrix.vecMulVec u v) ↔ 1 + v ⬝ᵥ (M⁻¹ *ᵥ u) ≠ 0 :=
  Matrix.sherman_morrison_isUnit_iff hM u v

/-- **Proposition `app:bg:ShermanMorrisonFormula` (`main.tex:917–921`), inverse formula:**
Direct recall from `PaperLib.LinearAlgebra.Matrix.Woodbury`. -/
theorem shermanMorrison_inv [Fintype S] [DecidableEq S] {M : Matrix S S ℝ}
    (hM : IsUnit M) {u v : S → ℝ} (hd : 1 + v ⬝ᵥ (M⁻¹ *ᵥ u) ≠ 0) :
    (M + Matrix.vecMulVec u v)⁻¹ =
      M⁻¹ - (1 + v ⬝ᵥ (M⁻¹ *ᵥ u))⁻¹ • Matrix.vecMulVec (M⁻¹ *ᵥ u) (v ᵥ* M⁻¹) :=
  Matrix.sherman_morrison_inv hM hd

/-- A rank-one perturbation `Phat - b kᵀ` with `b ≥ 0` and `k ∈ K_p` lies in
`saRectSet Phat p b`. -/
theorem rankOneKernel_mem_saRectSet [Fintype S] {Phat : S → A → S → ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {b : S → A → ℝ} {k : S → ℝ}
    (hPhat : HasUnitRowSums Phat) (hb : ∀ s a, 0 ≤ b s a) (hk : k ∈ pertDirSet p) :
    rankOneKernel Phat b k ∈ saRectSet Phat p b := by
  obtain ⟨hknorm, hksum⟩ := mem_pertDirSet.mp hk
  rw [mem_saRectSet]
  refine ⟨?_, fun s a ↦ ?_⟩
  · rw [hasUnitRowSums_iff]
    intro s a
    simp only [rankOneKernel_apply, Finset.sum_sub_distrib, ← Finset.mul_sum, hksum, mul_zero,
      sub_zero]
    exact hasUnitRowSums_iff.mp hPhat s a
  · have hdiff : (fun s' ↦ rankOneKernel Phat b k s a s' - Phat s a s') = (-(b s a)) • k := by
      ext s'; simp [rankOneKernel_apply]
    rw [hdiff, lpNorm_smul, abs_neg, abs_of_nonneg (hb s a)]
    calc b s a * lpNorm p k ≤ b s a * 1 := mul_le_mul_of_nonneg_left hknorm (hb s a)
      _ = b s a := mul_one _

/-- A rank-one perturbation `Phat - b kᵀ` with `b ∈ B_p(β)` and `k ∈ K_p` lies in
`nonRectSet Phat p β`. -/
theorem rankOneKernel_mem_nonRectSet [Fintype S] [Fintype A] {Phat : S → A → S → ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {β : ℝ} {b : S → A → ℝ} {k : S → ℝ}
    (hPhat : HasUnitRowSums Phat) (hb : b ∈ radiusBallSet p β) (hk : k ∈ pertDirSet p) :
    rankOneKernel Phat b k ∈ nonRectSet Phat p β := by
  rw [nonRectSet_eq_iUnion_saRectSet]
  exact Set.mem_biUnion hb (rankOneKernel_mem_saRectSet hPhat (mem_radiusBallSet.mp hb).1 hk)

/-- A rank-one perturbation `Phat - b kᵀ` with `b ∈ B^s_p(β)` and `k ∈ K_p` lies in
`sRectSet Phat p β`. -/
theorem rankOneKernel_mem_sRectSet [Fintype S] [Fintype A] {Phat : S → A → S → ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {β : S → ℝ} {b : S → A → ℝ} {k : S → ℝ}
    (hPhat : HasUnitRowSums Phat) (hb : b ∈ sRadiusBallSet p β) (hk : k ∈ pertDirSet p) :
    rankOneKernel Phat b k ∈ sRectSet Phat p β := by
  rw [sRectSet_eq_iUnion_saRectSet]
  exact Set.mem_biUnion hb (rankOneKernel_mem_saRectSet hPhat (mem_sRadiusBallSet.mp hb).1 hk)

/-- Strict positivity of the Sherman–Morrison denominator `1 + γ ⟨k, v^π_b⟩ > 0` for any
`sa`-rectangular valid uncertainty set (`main.tex:975–982`). -/
theorem denom_pos_of_saRect [Fintype S] [DecidableEq S] [Fintype A]
    {Phat : S → A → S → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {b : S → A → ℝ} {k : S → ℝ}
    {π : S → A → ℝ} {γ : ℝ}
    (hPhat : HasUnitRowSums Phat) (hb : ∀ s a, 0 ≤ b s a)
    (hValid : ValidUncertaintySet (saRectSet Phat p b))
    (hk : k ∈ pertDirSet p) (hπ : IsPolicy π) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    0 < 1 + γ * (k ⬝ᵥ valueFn Phat b π γ) := by
  have hPhat_ker : IsTransitionKernel Phat :=
    validUncertaintySet_iff.mp hValid Phat (self_mem_saRectSet hPhat hb)
  have hunit0 : IsUnit (1 - γ • policyKernel Phat π) :=
    isUnit_one_sub_smul_of_rowStochastic (policyKernel_mem_rowStochastic hPhat_ker hπ) hγ0 hγ1
  have hne_all : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 1 + t * (γ * (k ⬝ᵥ valueFn Phat b π γ)) ≠ 0 := by
    intro t ht0 ht1
    let bt : S → A → ℝ := fun s a ↦ t * b s a
    have hbt_nn : ∀ s a, 0 ≤ bt s a := fun s a ↦ mul_nonneg ht0 (hb s a)
    have hPt_mem : rankOneKernel Phat bt k ∈ saRectSet Phat p b := by
      have h1 := rankOneKernel_mem_saRectSet hPhat hbt_nn hk
      rw [mem_saRectSet] at h1 ⊢
      refine ⟨h1.1, fun s a ↦ (h1.2 s a).trans ?_⟩
      simpa [bt] using mul_le_of_le_one_left (hb s a) ht1
    have hPt_ker : IsTransitionKernel (rankOneKernel Phat bt k) :=
      validUncertaintySet_iff.mp hValid _ hPt_mem
    have hunit_t : IsUnit (1 - γ • policyKernel (rankOneKernel Phat bt k) π) :=
      isUnit_one_sub_smul_of_rowStochastic (policyKernel_mem_rowStochastic hPt_ker hπ) hγ0 hγ1
    have hmat : 1 - γ • policyKernel (rankOneKernel Phat bt k) π =
        (1 - γ • policyKernel Phat π) + (t * γ) • Matrix.vecMulVec (policyAvg π b) k := by
      rw [policyKernel_rankOneKernel, smul_sub, sub_sub_eq_add_sub, add_sub_right_comm]
      have havg : policyAvg π bt = t • policyAvg π b := policyAvg_smul π t b
      rw [havg]
      ext s s'
      simp [Matrix.vecMulVec_apply]
      ring
    rw [hmat] at hunit_t
    have hsm := (Matrix.sherman_morrison_isUnit_add_smul_iff hunit0 (t * γ) (policyAvg π b) k).mp
      hunit_t
    have hval : (1 - γ • policyKernel Phat π)⁻¹ *ᵥ policyAvg π b = valueFn Phat b π γ := by
      rw [valueFn_eq_mulVec, occupancyMatrix_eq_inv]
    rw [hval, mul_assoc] at hsm
    exact hsm
  by_contra hle
  push Not at hle
  set c : ℝ := γ * (k ⬝ᵥ valueFn Phat b π γ)
  have hc_neg : c ≤ -1 := by linarith
  have hc_ne : c ≠ 0 := by linarith
  let t₀ : ℝ := -1 / c
  have ht0 : 0 ≤ t₀ := div_nonneg_of_nonpos (by norm_num) (by linarith)
  have ht1 : t₀ ≤ 1 := by
    rw [div_le_iff_of_neg (by linarith)]
    linarith
  have hzero : 1 + t₀ * c = 0 := by
    simp only [t₀]
    field_simp
    ring
  exact hne_all t₀ ht0 ht1 hzero

/-- **Proposition (`main.tex:975–982`):** strict denominator positivity
`0 < 1 + γ ⟨k, D^π b^π⟩` for all `b ∈ B_p(β)` and `k ∈ K_p` under a valid non-rectangular
uncertainty set `U_p(β)`. -/
theorem denom_pos_of_nonRect [Fintype S] [DecidableEq S] [Fintype A]
    {Phat : S → A → S → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {β : ℝ} {b : S → A → ℝ} {k : S → ℝ}
    {π : S → A → ℝ} {γ : ℝ}
    (hPhat : HasUnitRowSums Phat) (hb : b ∈ radiusBallSet p β)
    (hValid : ValidUncertaintySet (nonRectSet Phat p β))
    (hk : k ∈ pertDirSet p) (hπ : IsPolicy π) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    0 < 1 + γ * (k ⬝ᵥ valueFn Phat b π γ) := by
  have hValid_sa : ValidUncertaintySet (saRectSet Phat p b) := by
    rw [validUncertaintySet_iff]
    intro P hP
    apply validUncertaintySet_iff.mp hValid P
    rw [nonRectSet_eq_iUnion_saRectSet]
    exact Set.mem_biUnion hb hP
  exact denom_pos_of_saRect hPhat (mem_radiusBallSet.mp hb).1 hValid_sa hk hπ hγ0 hγ1

/-- Strict denominator positivity for `s`-rectangular uncertainty sets. -/
theorem denom_pos_of_sRect [Fintype S] [DecidableEq S] [Fintype A]
    {Phat : S → A → S → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {β : S → ℝ} {b : S → A → ℝ} {k : S → ℝ}
    {π : S → A → ℝ} {γ : ℝ}
    (hPhat : HasUnitRowSums Phat) (hb : b ∈ sRadiusBallSet p β)
    (hValid : ValidUncertaintySet (sRectSet Phat p β))
    (hk : k ∈ pertDirSet p) (hπ : IsPolicy π) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    0 < 1 + γ * (k ⬝ᵥ valueFn Phat b π γ) := by
  have hValid_sa : ValidUncertaintySet (saRectSet Phat p b) := by
    rw [validUncertaintySet_iff]
    intro P hP
    apply validUncertaintySet_iff.mp hValid P
    rw [sRectSet_eq_iUnion_saRectSet]
    exact Set.mem_biUnion hb hP
  exact denom_pos_of_saRect hPhat (mem_sRadiusBallSet.mp hb).1 hValid_sa hk hπ hγ0 hγ1

/-- Occupancy matrix of a rank-one perturbation kernel `Phat - b kᵀ` via Sherman–Morrison. -/
theorem occupancyMatrix_rankOneKernel [Fintype S] [DecidableEq S] [Fintype A]
    {Phat : S → A → S → ℝ} {b : S → A → ℝ} {k : S → ℝ} {π : S → A → ℝ} {γ : ℝ}
    (hPhat : IsTransitionKernel Phat) (hπ : IsPolicy π) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hd : 1 + γ * (k ⬝ᵥ valueFn Phat b π γ) ≠ 0) :
    occupancyMatrix (rankOneKernel Phat b k) π γ =
      occupancyMatrix Phat π γ -
        (γ / (1 + γ * (k ⬝ᵥ valueFn Phat b π γ))) •
          Matrix.vecMulVec (valueFn Phat b π γ) (k ᵥ* occupancyMatrix Phat π γ) := by
  have hunit0 : IsUnit (1 - γ • policyKernel Phat π) :=
    isUnit_one_sub_smul_of_rowStochastic (policyKernel_mem_rowStochastic hPhat hπ) hγ0 hγ1
  rw [occupancyMatrix_eq_inv, policyKernel_rankOneKernel]
  have hmat : 1 - γ • (policyKernel Phat π - Matrix.vecMulVec (policyAvg π b) k) =
      (1 - γ • policyKernel Phat π) + γ • Matrix.vecMulVec (policyAvg π b) k := by
    rw [smul_sub, sub_sub_eq_add_sub, add_sub_right_comm]
  rw [hmat]
  have hval : (1 - γ • policyKernel Phat π)⁻¹ *ᵥ policyAvg π b = valueFn Phat b π γ := by
    rw [valueFn_eq_mulVec, occupancyMatrix_eq_inv]
  have hd' : 1 + γ * (k ⬝ᵥ ((1 - γ • policyKernel Phat π)⁻¹ *ᵥ policyAvg π b)) ≠ 0 := by
    rwa [hval]
  rw [Matrix.sherman_morrison_inv_add_smul_vecMulVec hunit0 γ hd', hval, ← occupancyMatrix_eq_inv]

/-- The nominal dual penalty functional
`dualPenalty Phat R π γ μ b k = ⟨d^π, b^π⟩ * ⟨k, v^π_R⟩ / (1 + γ ⟨k, v^π_b⟩)`. -/
noncomputable def dualPenalty [Fintype S] [DecidableEq S] [Fintype A]
    (Phat : S → A → S → ℝ) (R : S → A → ℝ) (π : S → A → ℝ) (γ : ℝ) (μ : S → ℝ)
    (b : S → A → ℝ) (k : S → ℝ) : ℝ :=
  (occMeasure Phat π γ μ ⬝ᵥ policyAvg π b) * (k ⬝ᵥ valueFn Phat R π γ) /
    (1 + γ * (k ⬝ᵥ valueFn Phat b π γ))

/-- Evaluation identity for `dualPenalty`. -/
theorem dualPenalty_eq [Fintype S] [DecidableEq S] [Fintype A]
    (Phat : S → A → S → ℝ) (R : S → A → ℝ) (π : S → A → ℝ) (γ : ℝ) (μ : S → ℝ)
    (b : S → A → ℝ) (k : S → ℝ) :
    dualPenalty Phat R π γ μ b k =
      (occMeasure Phat π γ μ ⬝ᵥ policyAvg π b) * (k ⬝ᵥ valueFn Phat R π γ) /
        (1 + γ * (k ⬝ᵥ valueFn Phat b π γ)) := by
  rfl

/-- Alternative form of `dualPenalty` with `J^π_b = ⟨d^π, b^π⟩` (as in Theorem `main.tex:530`). -/
theorem dualPenalty_eq_returnVal_mul [Fintype S] [DecidableEq S] [Fintype A]
    (Phat : S → A → S → ℝ) (R : S → A → ℝ) (π : S → A → ℝ) (γ : ℝ) (μ : S → ℝ)
    (b : S → A → ℝ) (k : S → ℝ) :
    dualPenalty Phat R π γ μ b k =
      returnVal Phat b π γ μ * ((k ⬝ᵥ valueFn Phat R π γ) /
        (1 + γ * (k ⬝ᵥ valueFn Phat b π γ))) := by
  rw [dualPenalty_eq, returnVal_eq_dot_occMeasure, mul_div_assoc]

/-- Continuity of `(b, k) ↦ dualPenalty Phat R π γ μ b k` on any domain where the denominator is
nonzero. -/
theorem continuousOn_dualPenalty [Fintype S] [DecidableEq S] [Fintype A]
    (Phat : S → A → S → ℝ) (R : S → A → ℝ) (π : S → A → ℝ) (γ : ℝ) (μ : S → ℝ)
    {T : Set ((S → A → ℝ) × (S → ℝ))}
    (hden : ∀ bk ∈ T, 1 + γ * (bk.2 ⬝ᵥ valueFn Phat bk.1 π γ) ≠ 0) :
    ContinuousOn (fun bk : (S → A → ℝ) × (S → ℝ) ↦ dualPenalty Phat R π γ μ bk.1 bk.2) T := by
  have hEq_f : (fun bk : (S → A → ℝ) × (S → ℝ) ↦ dualPenalty Phat R π γ μ bk.1 bk.2) =
      fun bk ↦ ((∑ s, occMeasure Phat π γ μ s * ∑ a, π s a * bk.1 s a) *
        (∑ s, bk.2 s * valueFn Phat R π γ s)) /
        (1 + γ * ∑ s, bk.2 s * ∑ s', occupancyMatrix Phat π γ s s' *
          ∑ a, π s' a * bk.1 s' a) := by
    funext ⟨b, k⟩
    rw [dualPenalty_eq, valueFn_eq_mulVec (R := b)]
    simp [dotProduct, policyAvg_apply, Matrix.mulVec]
  rw [hEq_f]
  refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
  intro bk hbk
  have hEq_d : 1 + γ * ∑ s, bk.2 s * ∑ s', occupancyMatrix Phat π γ s s' *
      ∑ a, π s' a * bk.1 s' a = 1 + γ * (bk.2 ⬝ᵥ valueFn Phat bk.1 π γ) := by
    rw [valueFn_eq_mulVec (R := bk.1)]
    simp [dotProduct, policyAvg_apply, Matrix.mulVec]
  rw [hEq_d]
  exact hden bk hbk

/-- Exact return of a rank-one perturbation kernel `Phat - b kᵀ` (`main.tex:386, 1161, 1209`):
`J^π_{Phat - b kᵀ} = J^π - γ * dualPenalty Phat R π γ μ b k`. -/
theorem returnVal_rankOneKernel [Fintype S] [DecidableEq S] [Fintype A]
    {Phat : S → A → S → ℝ} {b : S → A → ℝ} {k : S → ℝ} {R : S → A → ℝ}
    {π : S → A → ℝ} {γ : ℝ} {μ : S → ℝ}
    (hPhat : IsTransitionKernel Phat) (hπ : IsPolicy π) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hd : 1 + γ * (k ⬝ᵥ valueFn Phat b π γ) ≠ 0) :
    returnVal (rankOneKernel Phat b k) R π γ μ =
      returnVal Phat R π γ μ - γ * dualPenalty Phat R π γ μ b k := by
  have hvec : Matrix.vecMulVec (valueFn Phat b π γ) (k ᵥ* occupancyMatrix Phat π γ) *ᵥ
      policyAvg π R = (k ⬝ᵥ valueFn Phat R π γ) • valueFn Phat b π γ := by
    ext s
    rw [valueFn_eq_mulVec (R := R)]
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.vecMul]
    calc ∑ s', valueFn Phat b π γ s * (∑ t, k t * occupancyMatrix Phat π γ t s') *
            policyAvg π R s'
        = valueFn Phat b π γ s *
            ∑ s', (∑ t, k t * occupancyMatrix Phat π γ t s') * policyAvg π R s' := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s' _ ↦ by ring
      _ = valueFn Phat b π γ s *
            ∑ t, k t * ∑ s', occupancyMatrix Phat π γ t s' * policyAvg π R s' := by
            congr 1
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s' _ ↦ by ring
      _ = (∑ t, k t * ∑ s', occupancyMatrix Phat π γ t s' * policyAvg π R s') *
            valueFn Phat b π γ s := mul_comm _ _
  rw [returnVal_eq_dot, valueFn_eq_mulVec, occupancyMatrix_rankOneKernel hPhat hπ hγ0 hγ1 hd,
    Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, hvec,
    dotProduct_smul, smul_eq_mul, ← valueFn_eq_mulVec, ← returnVal_eq_dot (μ := μ) (R := R),
    ← returnVal_eq_dot (μ := μ) (R := b), returnVal_eq_dot_occMeasure (R := b), dualPenalty_eq]
  ring

end ShermanMorrisonAndRankOne

section RectangularBellmanAndDuals

variable {S A : Type*}

/-- The `sa`-rectangular robust Bellman operator
`(T^{sa} v)(s) = R^π(s) + γ ((Phat^π v)(s) - b^π(s) σ_q(v))`. -/
noncomputable def saRobustBellman [Fintype S] [Fintype A]
    (Phat : S → A → S → ℝ) (q : ℝ≥0∞) (b : S → A → ℝ) (R : S → A → ℝ)
    (π : S → A → ℝ) (γ : ℝ) (v : S → ℝ) : S → ℝ :=
  fun s ↦ policyAvg π R s + γ * ((policyKernel Phat π *ᵥ v) s - policyAvg π b s * gstd q v)

/-- Evaluation of `saRobustBellman`. -/
theorem saRobustBellman_apply [Fintype S] [Fintype A]
    (Phat : S → A → S → ℝ) (q : ℝ≥0∞) (b : S → A → ℝ) (R : S → A → ℝ)
    (π : S → A → ℝ) (γ : ℝ) (v : S → ℝ) (s : S) :
    saRobustBellman Phat q b R π γ v s =
      policyAvg π R s + γ * ((policyKernel Phat π *ᵥ v) s - policyAvg π b s * gstd q v) := by
  rfl

/-- Lower bound: for every `P ∈ saRectSet Phat p b` and every `v : S → ℝ`,
`saRobustBellman Phat q b R π γ v s ≤ policyAvg π R s + γ * (policyKernel P π *ᵥ v) s`. -/
theorem saRobustBellman_le_bellman [Fintype S] [Nonempty S] [Fintype A]
    {Phat : S → A → S → ℝ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {b : S → A → ℝ}
    {P : S → A → S → ℝ} (hPhat : HasUnitRowSums Phat) (hb : ∀ s a, 0 ≤ b s a)
    (hP : P ∈ saRectSet Phat p b) (R : S → A → ℝ) {π : S → A → ℝ} (hπ : IsPolicy π)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (v : S → ℝ) (s : S) :
    saRobustBellman Phat q b R π γ v s ≤
      policyAvg π R s + γ * (policyKernel P π *ᵥ v) s := by
  have hp1 : Fact (1 ≤ p) := ⟨one_le_left_of_holderConjugate hpq⟩
  rw [saRobustBellman_apply]
  suffices h : (policyKernel Phat π *ᵥ v) s - policyAvg π b s * gstd q v ≤
      (policyKernel P π *ᵥ v) s by
    nlinarith
  have hrow : ∀ a : A, Phat s a ⬝ᵥ v - b s a * gstd q v ≤ P s a ⬝ᵥ v := by
    intro a
    have hdiff_sum : ∑ s', (Phat s a s' - P s a s') = 0 := by
      rw [Finset.sum_sub_distrib, hasUnitRowSums_iff.mp hPhat s a,
        hasUnitRowSums_iff.mp (mem_saRectSet.mp hP).1 s a, sub_self]
    have hdiff_norm : lpNorm p (fun s' ↦ Phat s a s' - P s a s') ≤ b s a := by
      have hneg : (fun s' ↦ Phat s a s' - P s a s') = -(fun s' ↦ P s a s' - Phat s a s') := by
        ext s'; simp
      rw [hneg, lpNorm_neg]
      exact (mem_saRectSet.mp hP).2 s a
    by_cases hba : b s a = 0
    · have h0 : lpNorm p (fun s' ↦ Phat s a s' - P s a s') = 0 :=
        le_antisymm (hba ▸ hdiff_norm) (lpNorm_nonneg p _)
      have hEq : (fun s' ↦ Phat s a s' - P s a s') = 0 := (lpNorm_eq_zero_iff).mp h0
      have hPs : P s a = Phat s a := by
        ext s'
        have := congr_fun hEq s'
        simp only [Pi.zero_apply] at this
        linarith
      rw [hba, zero_mul, sub_zero, hPs]
    · have hba_pos : 0 < b s a := lt_of_le_of_ne (hb s a) (Ne.symm hba)
      let k : S → ℝ := (b s a)⁻¹ • (fun s' ↦ Phat s a s' - P s a s')
      have hk : k ∈ pertDirSet p := by
        rw [mem_pertDirSet]
        refine ⟨?_, ?_⟩
        · rw [lpNorm_smul, abs_of_pos (inv_pos.mpr hba_pos)]
          calc (b s a)⁻¹ * lpNorm p (fun s' ↦ Phat s a s' - P s a s')
              ≤ (b s a)⁻¹ * b s a := mul_le_mul_of_nonneg_left hdiff_norm (by positivity)
            _ = 1 := inv_mul_cancel₀ hba
        · simp only [k, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hdiff_sum, mul_zero]
      have hdot := dotProduct_le_gstd_of_mem_pertDirSet hpq hk v
      have hdot_eq : k ⬝ᵥ v = (b s a)⁻¹ * (Phat s a ⬝ᵥ v - P s a ⬝ᵥ v) := by
        simp only [k, dotProduct, Pi.smul_apply, smul_eq_mul]
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s' _ ↦ by ring
      rw [hdot_eq] at hdot
      have hmul := mul_le_mul_of_nonneg_left hdot (le_of_lt hba_pos)
      rw [mul_inv_cancel_left₀ hba] at hmul
      linarith
  have hlin : ∀ Q : S → A → S → ℝ,
      (policyKernel Q π *ᵥ v) s = ∑ a, π s a * (Q s a ⬝ᵥ v) := by
    intro Q
    simp only [Matrix.mulVec, dotProduct, policyKernel_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s' _ ↦ by ring
  rw [hlin Phat, hlin P, policyAvg_apply, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have h1 : π s a * (Phat s a ⬝ᵥ v) - π s a * b s a * gstd q v =
      π s a * (Phat s a ⬝ᵥ v - b s a * gstd q v) := by ring
  rw [h1]
  exact mul_le_mul_of_nonneg_left (hrow a) ((isProbDist_iff.mp (isPolicy_iff.mp hπ s)).1 a)

/-- Attainment of `saRobustBellman` by a rank-one perturbation kernel `Phat - b kᵀ`. -/
theorem saRobustBellman_eq_rankOneKernel [Fintype S] [Nonempty S] [Fintype A]
    {Phat : S → A → S → ℝ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (b : S → A → ℝ) (R : S → A → ℝ) (π : S → A → ℝ) (γ : ℝ) (v : S → ℝ) :
    ∃ k ∈ pertDirSet p, k ⬝ᵥ v = gstd q v ∧
      ∀ s, saRobustBellman Phat q b R π γ v s =
        policyAvg π R s + γ * (policyKernel (rankOneKernel Phat b k) π *ᵥ v) s := by
  obtain ⟨k, hk_mem, hk_eq⟩ := gstd_exists_dual_maximizer hpq v
  refine ⟨k, hk_mem, hk_eq, fun s ↦ ?_⟩
  rw [saRobustBellman_apply, policyKernel_rankOneKernel, Matrix.sub_mulVec, Pi.sub_apply]
  congr 2
  have hvec : (Matrix.vecMulVec (policyAvg π b) k *ᵥ v) s = policyAvg π b s * (k ⬝ᵥ v) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ ↦ by ring
  rw [hvec, hk_eq]

/-- `saRobustBellman` is a `γ`-contraction on `S → ℝ` whenever `saRectSet Phat p b` is valid. -/
theorem contractingWith_saRobustBellman [Fintype S] [Nonempty S] [Fintype A]
    {Phat : S → A → S → ℝ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {b : S → A → ℝ}
    (hPhat : HasUnitRowSums Phat) (hb : ∀ s a, 0 ≤ b s a)
    (hValid : ValidUncertaintySet (saRectSet Phat p b))
    (R : S → A → ℝ) {π : S → A → ℝ} (hπ : IsPolicy π)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ContractingWith ⟨γ, hγ0⟩ (saRobustBellman Phat q b R π γ) := by
  classical
  have hp1 : Fact (1 ≤ p) := ⟨one_le_left_of_holderConjugate hpq⟩
  refine ⟨by exact_mod_cast hγ1, lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ ?_⟩
  change dist (saRobustBellman Phat q b R π γ u) (saRobustBellman Phat q b R π γ v) ≤
    γ * dist u v
  rw [dist_pi_le_iff (mul_nonneg hγ0 dist_nonneg)]
  intro s
  rw [Real.dist_eq, abs_sub_le_iff]
  have hstep : ∀ x y : S → ℝ,
      saRobustBellman Phat q b R π γ x s - saRobustBellman Phat q b R π γ y s ≤ γ * dist x y := by
    intro x y
    obtain ⟨ky, hky_mem, _, hky_eq⟩ := saRobustBellman_eq_rankOneKernel (Phat := Phat) hpq b R π γ y
    let Py := rankOneKernel Phat b ky
    have hPy_mem : Py ∈ saRectSet Phat p b := rankOneKernel_mem_saRectSet hPhat hb hky_mem
    have hPy_ker : IsTransitionKernel Py := validUncertaintySet_iff.mp hValid Py hPy_mem
    have hstoc : policyKernel Py π ∈ Matrix.rowStochastic ℝ S :=
      policyKernel_mem_rowStochastic hPy_ker hπ
    have hle_x := saRobustBellman_le_bellman hpq hPhat hb hPy_mem R hπ hγ0 x s
    have heq_y : saRobustBellman Phat q b R π γ y s =
        policyAvg π R s + γ * (policyKernel Py π *ᵥ y) s := hky_eq s
    have hdiff : saRobustBellman Phat q b R π γ x s - saRobustBellman Phat q b R π γ y s ≤
        γ * ∑ s', policyKernel Py π s s' * (x s' - y s') := by
      have hsub : (policyKernel Py π *ᵥ x) s - (policyKernel Py π *ᵥ y) s =
          ∑ s', policyKernel Py π s s' * (x s' - y s') := by
        simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
      rw [← hsub, mul_sub]
      linarith
    have hsum : ∑ s', policyKernel Py π s s' * (x s' - y s') ≤ dist x y := by
      calc ∑ s', policyKernel Py π s s' * (x s' - y s')
          ≤ ∑ s', policyKernel Py π s s' * dist x y := by
            refine Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left ?_
              (Matrix.nonneg_of_mem_rowStochastic hstoc)
            calc x s' - y s' ≤ |x s' - y s'| := le_abs_self _
              _ = dist (x s') (y s') := (Real.dist_eq _ _).symm
              _ ≤ dist x y := dist_le_pi_dist x y s'
        _ = (∑ s', policyKernel Py π s s') * dist x y := (Finset.sum_mul _ _ _).symm
        _ = dist x y := by rw [Matrix.sum_row_of_mem_rowStochastic hstoc s, one_mul]
    exact hdiff.trans (mul_le_mul_of_nonneg_left hsum hγ0)
  exact ⟨hstep u v, by rw [dist_comm]; exact hstep v u⟩

/-- The `sa`-rectangular robust value function `v^π_{U^{sa}_p(b)}`, defined as the unique fixed
point of `saRobustBellman`. -/
noncomputable def saRobustValue [Fintype S] [Nonempty S] [Fintype A]
    {Phat : S → A → S → ℝ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {b : S → A → ℝ}
    (hPhat : HasUnitRowSums Phat) (hb : ∀ s a, 0 ≤ b s a)
    (hValid : ValidUncertaintySet (saRectSet Phat p b))
    (R : S → A → ℝ) {π : S → A → ℝ} (hπ : IsPolicy π)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) : S → ℝ :=
  (contractingWith_saRobustBellman hpq hPhat hb hValid R hπ hγ0 hγ1).fixedPoint _

/-- Fixed-point Bellman equation for `saRobustValue`. -/
theorem saRobustValue_eq_bellman [Fintype S] [Nonempty S] [Fintype A]
    {Phat : S → A → S → ℝ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {b : S → A → ℝ}
    (hPhat : HasUnitRowSums Phat) (hb : ∀ s a, 0 ≤ b s a)
    (hValid : ValidUncertaintySet (saRectSet Phat p b))
    (R : S → A → ℝ) {π : S → A → ℝ} (hπ : IsPolicy π)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    saRobustBellman Phat q b R π γ (saRobustValue hpq hPhat hb hValid R hπ hγ0 hγ1) =
      saRobustValue hpq hPhat hb hValid R hπ hγ0 hγ1 :=
  (contractingWith_saRobustBellman hpq hPhat hb hValid R hπ hγ0 hγ1).fixedPoint_isFixedPt

/-- Uniqueness of the `saRobustBellman` fixed point. -/
theorem saRobustValue_unique [Fintype S] [Nonempty S] [Fintype A]
    {Phat : S → A → S → ℝ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {b : S → A → ℝ}
    (hPhat : HasUnitRowSums Phat) (hb : ∀ s a, 0 ≤ b s a)
    (hValid : ValidUncertaintySet (saRectSet Phat p b))
    (R : S → A → ℝ) {π : S → A → ℝ} (hπ : IsPolicy π)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {v : S → ℝ}
    (hv : saRobustBellman Phat q b R π γ v = v) :
    v = saRobustValue hpq hPhat hb hValid R hπ hγ0 hγ1 :=
  (contractingWith_saRobustBellman hpq hPhat hb hValid R hπ hγ0 hγ1).fixedPoint_unique hv

/-- Decomposition of `saRobustValue` into nominal value minus GSTD penalty:
`v^π_{U^{sa}_p} = v^π_R - γ σ_q(v^π_{U^{sa}_p}) v^π_b`. -/
theorem saRobustValue_eq_sub_smul [Fintype S] [Nonempty S] [DecidableEq S] [Fintype A]
    {Phat : S → A → S → ℝ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {b : S → A → ℝ}
    (hPhat : HasUnitRowSums Phat) (hb : ∀ s a, 0 ≤ b s a)
    (hValid : ValidUncertaintySet (saRectSet Phat p b))
    (R : S → A → ℝ) {π : S → A → ℝ} (hπ : IsPolicy π)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    let v := saRobustValue hpq hPhat hb hValid R hπ hγ0 hγ1
    v = valueFn Phat R π γ - (γ * gstd q v) • valueFn Phat b π γ := by
  have hp1 : Fact (1 ≤ p) := ⟨one_le_left_of_holderConjugate hpq⟩
  intro v
  have hPhat_ker : IsTransitionKernel Phat :=
    validUncertaintySet_iff.mp hValid Phat (self_mem_saRectSet hPhat hb)
  have hfp := saRobustValue_eq_bellman hpq hPhat hb hValid R hπ hγ0 hγ1
  have hlin : (1 - γ • policyKernel Phat π) *ᵥ v =
      policyAvg π R - (γ * gstd q v) • policyAvg π b := by
    ext s
    have hs := congr_fun hfp s
    rw [saRobustBellman_apply] at hs
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hmul := congr_arg (occupancyMatrix Phat π γ *ᵥ ·) hlin
  rw [Matrix.mulVec_mulVec, occupancyMatrix_mul_one_sub hPhat_ker hπ hγ0 hγ1, Matrix.one_mulVec,
    Matrix.mulVec_sub, Matrix.mulVec_smul, ← valueFn_eq_mulVec, ← valueFn_eq_mulVec] at hmul
  exact hmul

/-- **Proposition `main:bg:worstPm` / `bg:worstPm` (`sa`-rectangular part,
`main.tex:288–294, 845–850`):**
There exists a rank-one worst kernel `P* = Phat - b k*ᵀ ∈ saRectSet Phat p b` (`k* ∈ K_p`,
`⟨k*, v*⟩ = σ_q(v*)`) whose value function equals `saRobustValue` and which minimizes `J^π_P` over
`saRectSet Phat p b`. -/
theorem saRectSet_exists_rankOne_worstKernel [Fintype S] [Nonempty S] [DecidableEq S] [Fintype A]
    {Phat : S → A → S → ℝ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {b : S → A → ℝ}
    (hPhat : HasUnitRowSums Phat) (hb : ∀ s a, 0 ≤ b s a)
    (hValid : ValidUncertaintySet (saRectSet Phat p b))
    (R : S → A → ℝ) {π : S → A → ℝ} (hπ : IsPolicy π)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    let v := saRobustValue hpq hPhat hb hValid R hπ hγ0 hγ1
    ∃ k ∈ pertDirSet p, k ⬝ᵥ v = gstd q v ∧
      rankOneKernel Phat b k ∈ saRectSet Phat p b ∧
      valueFn (rankOneKernel Phat b k) R π γ = v ∧
      ∀ P ∈ saRectSet Phat p b, ∀ s, v s ≤ valueFn P R π γ s := by
  have hp1 : Fact (1 ≤ p) := ⟨one_le_left_of_holderConjugate hpq⟩
  intro v
  obtain ⟨k, hk_mem, hk_dot, hk_bell⟩ := saRobustBellman_eq_rankOneKernel hpq b R π γ v
  have hPstar_mem : rankOneKernel Phat b k ∈ saRectSet Phat p b :=
    rankOneKernel_mem_saRectSet hPhat hb hk_mem
  have hPstar_ker : IsTransitionKernel (rankOneKernel Phat b k) :=
    validUncertaintySet_iff.mp hValid _ hPstar_mem
  have hfp := saRobustValue_eq_bellman hpq hPhat hb hValid R hπ hγ0 hγ1
  have hv_eq : valueFn (rankOneKernel Phat b k) R π γ = v := by
    symm
    refine valueFn_unique hPstar_ker hπ R hγ0 hγ1 ?_
    ext s
    have hs := congr_fun hfp s
    rw [hk_bell s] at hs
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hs.symm
  refine ⟨k, hk_mem, hk_dot, hPstar_mem, hv_eq, fun P hP s ↦ ?_⟩
  refine le_valueFn_of_le_bellman (validUncertaintySet_iff.mp hValid P hP) hπ R hγ0 hγ1
    (fun t ↦ ?_) s
  have ht := congr_fun hfp t
  have hle := saRobustBellman_le_bellman hpq hPhat hb hP R hπ hγ0 v t
  linarith

/-- **Proposition `rs:Lprvi` (`sa`-rectangular part, `main.tex:828`):**
`J^π_{U^{sa}_p(b)} = J^π - γ σ_q(v^π_{U^{sa}_p(b)}) ⟨d^π, b^π⟩`. -/
theorem robustReturn_saRectSet_eq_gstd [Fintype S] [Nonempty S] [DecidableEq S] [Fintype A]
    {Phat : S → A → S → ℝ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {b : S → A → ℝ}
    (hPhat : HasUnitRowSums Phat) (hb : ∀ s a, 0 ≤ b s a)
    (hValid : ValidUncertaintySet (saRectSet Phat p b))
    (R : S → A → ℝ) {π : S → A → ℝ} (hπ : IsPolicy π) {μ : S → ℝ} (hμ : IsProbDist μ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    let v := saRobustValue hpq hPhat hb hValid R hπ hγ0 hγ1
    robustReturn (saRectSet Phat p b) R π γ μ =
      returnVal Phat R π γ μ - γ * gstd q v * (occMeasure Phat π γ μ ⬝ᵥ policyAvg π b) := by
  intro v
  obtain ⟨k, _, _, hPstar_mem, hPstar_val, hle_all⟩ :=
    saRectSet_exists_rankOne_worstKernel hpq hPhat hb hValid R hπ hγ0 hγ1
  have hrob : robustReturn (saRectSet Phat p b) R π γ μ = μ ⬝ᵥ v := by
    rw [robustReturn_eq_sInf]
    have hlb : ∀ P ∈ saRectSet Phat p b, μ ⬝ᵥ v ≤ returnVal P R π γ μ := by
      intro P hP
      rw [returnVal_eq_dot]
      exact Finset.sum_le_sum fun s _ ↦
        mul_le_mul_of_nonneg_left (hle_all P hP s) ((isProbDist_iff.mp hμ).1 s)
    apply le_antisymm
    · refine csInf_le ⟨μ ⬝ᵥ v, ?_⟩ ⟨rankOneKernel Phat b k, hPstar_mem, ?_⟩
      · rintro _ ⟨P, hP, rfl⟩; exact hlb P hP
      · dsimp only
        rw [returnVal_eq_dot, hPstar_val]
    · refine le_csInf ⟨returnVal (rankOneKernel Phat b k) R π γ μ,
        rankOneKernel Phat b k, hPstar_mem, rfl⟩ ?_
      rintro _ ⟨P, hP, rfl⟩
      exact hlb P hP
  rw [hrob]
  have hdec := saRobustValue_eq_sub_smul hpq hPhat hb hValid R hπ hγ0 hγ1
  have hdot := congr_arg (μ ⬝ᵥ ·) hdec
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, ← returnVal_eq_dot (R := R),
    ← returnVal_eq_dot (R := b), returnVal_eq_dot_occMeasure (R := b)] at hdot
  exact hdot

/-- **Equation `eq:kappaDual` (`main.tex:1198`):**
For `sa`-rectangular `L_p` uncertainty, the GSTD of the robust value function equals the nominal
fractional dual `σ_q(v^π_{U^{sa}_p}) = max_{k ∈ K_p} ⟨k, v^π_R⟩ / (1 + γ ⟨k, v^π_b⟩)`. -/
theorem gstd_saRobustValue_eq_sSup [Fintype S] [Nonempty S] [DecidableEq S] [Fintype A]
    {Phat : S → A → S → ℝ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {b : S → A → ℝ}
    (hPhat : HasUnitRowSums Phat) (hb : ∀ s a, 0 ≤ b s a)
    (hValid : ValidUncertaintySet (saRectSet Phat p b))
    (R : S → A → ℝ) {π : S → A → ℝ} (hπ : IsPolicy π)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    let v := saRobustValue hpq hPhat hb hValid R hπ hγ0 hγ1
    gstd q v = sSup ((fun k ↦ (k ⬝ᵥ valueFn Phat R π γ) /
      (1 + γ * (k ⬝ᵥ valueFn Phat b π γ))) '' pertDirSet p) := by
  have hp1 : Fact (1 ≤ p) := ⟨one_le_left_of_holderConjugate hpq⟩
  intro v
  obtain ⟨k₀, hk₀_mem, hk₀_dot, _, _, _⟩ :=
    saRectSet_exists_rankOne_worstKernel hpq hPhat hb hValid R hπ hγ0 hγ1
  have hdec := saRobustValue_eq_sub_smul hpq hPhat hb hValid R hπ hγ0 hγ1
  have hupper : ∀ k ∈ pertDirSet p,
      (k ⬝ᵥ valueFn Phat R π γ) / (1 + γ * (k ⬝ᵥ valueFn Phat b π γ)) ≤ gstd q v := by
    intro k hk
    have hden := denom_pos_of_saRect hPhat hb hValid hk hπ hγ0 hγ1
    rw [div_le_iff₀ hden]
    have hkv := dotProduct_le_gstd_of_mem_pertDirSet hpq hk v
    have hdot : k ⬝ᵥ v = k ⬝ᵥ valueFn Phat R π γ - γ * gstd q v * (k ⬝ᵥ valueFn Phat b π γ) := by
      have := congr_arg (k ⬝ᵥ ·) hdec
      simpa [dotProduct_sub, dotProduct_smul, smul_eq_mul] using this
    linarith
  have hatt : (k₀ ⬝ᵥ valueFn Phat R π γ) / (1 + γ * (k₀ ⬝ᵥ valueFn Phat b π γ)) = gstd q v := by
    have hden := denom_pos_of_saRect hPhat hb hValid hk₀_mem hπ hγ0 hγ1
    rw [div_eq_iff (ne_of_gt hden)]
    have hdot : k₀ ⬝ᵥ v =
        k₀ ⬝ᵥ valueFn Phat R π γ - γ * gstd q v * (k₀ ⬝ᵥ valueFn Phat b π γ) := by
      have := congr_arg (k₀ ⬝ᵥ ·) hdec
      simpa [dotProduct_sub, dotProduct_smul, smul_eq_mul] using this
    linarith
  apply le_antisymm
  · rw [← hatt]
    exact le_csSup ⟨gstd q v, by rintro _ ⟨k, hk, rfl⟩; exact hupper k hk⟩ ⟨k₀, hk₀_mem, rfl⟩
  · refine csSup_le ⟨_, k₀, hk₀_mem, rfl⟩ ?_
    rintro _ ⟨k, hk, rfl⟩
    exact hupper k hk

/-- Unit-sphere equivalence for `gstd_saRobustValue_eq_sSup` (`main.tex:1151, 1198`):
when `2 ≤ |S|`, the supremum over `{k | ‖k‖_p = 1 ∧ ∑ s, k s = 0}` equals the supremum over
`pertDirSet p` (`‖k‖_p ≤ 1 ∧ ∑ s, k s = 0`). -/
theorem gstd_saRobustValue_eq_sSup_unitSphere [Fintype S] [Nonempty S] [DecidableEq S] [Fintype A]
    {Phat : S → A → S → ℝ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {b : S → A → ℝ}
    (hS : 2 ≤ Fintype.card S) (hPhat : HasUnitRowSums Phat) (hb : ∀ s a, 0 ≤ b s a)
    (hValid : ValidUncertaintySet (saRectSet Phat p b))
    (R : S → A → ℝ) {π : S → A → ℝ} (hπ : IsPolicy π)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    let v := saRobustValue hpq hPhat hb hValid R hπ hγ0 hγ1
    gstd q v = sSup ((fun k ↦ (k ⬝ᵥ valueFn Phat R π γ) /
      (1 + γ * (k ⬝ᵥ valueFn Phat b π γ))) '' {k : S → ℝ | lpNorm p k = 1 ∧ ∑ s, k s = 0}) := by
  have hp1 : Fact (1 ≤ p) := ⟨one_le_left_of_holderConjugate hpq⟩
  have hq1 : Fact (1 ≤ q) := ⟨one_le_right_of_holderConjugate hpq⟩
  intro v
  have hdec := saRobustValue_eq_sub_smul hpq hPhat hb hValid R hπ hγ0 hγ1
  have hsub : {k : S → ℝ | lpNorm p k = 1 ∧ ∑ s, k s = 0} ⊆ pertDirSet p := fun k hk ↦
    mem_pertDirSet.mpr ⟨le_of_eq hk.1, hk.2⟩
  have hupper : ∀ k ∈ {k : S → ℝ | lpNorm p k = 1 ∧ ∑ s, k s = 0},
      (k ⬝ᵥ valueFn Phat R π γ) / (1 + γ * (k ⬝ᵥ valueFn Phat b π γ)) ≤ gstd q v := by
    intro k hk
    have hden := denom_pos_of_saRect hPhat hb hValid (hsub hk) hπ hγ0 hγ1
    rw [div_le_iff₀ hden]
    have hkv := dotProduct_le_gstd_of_mem_pertDirSet hpq (hsub hk) v
    have hdot : k ⬝ᵥ v = k ⬝ᵥ valueFn Phat R π γ - γ * gstd q v * (k ⬝ᵥ valueFn Phat b π γ) := by
      have := congr_arg (k ⬝ᵥ ·) hdec
      simpa [dotProduct_sub, dotProduct_smul, smul_eq_mul] using this
    linarith
  have hex_unit : ∃ k₁ : S → ℝ, lpNorm p k₁ = 1 ∧ ∑ s, k₁ s = 0 ∧
      (k₁ ⬝ᵥ valueFn Phat R π γ) / (1 + γ * (k₁ ⬝ᵥ valueFn Phat b π γ)) = gstd q v := by
    by_cases hv0 : gstd q v = 0
    · classical
      have hnt : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨s₁, s₂, hne⟩ := exists_pair_ne S
      let w : S → ℝ := fun s ↦ if s = s₁ then 1 else if s = s₂ then -1 else 0
      have hw_sum : ∑ s, w s = 0 := by
        have hpt : ∀ s : S, w s = (if s = s₁ then (1 : ℝ) else 0) +
            (if s = s₂ then (-1 : ℝ) else 0) := by
          intro s; by_cases h1 : s = s₁
          · subst h1; simp [w, hne]
          · by_cases h2 : s = s₂
            · subst h2; simp [w, h1]
            · simp [w, h1, h2]
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        norm_num
      have hw_ne : w ≠ 0 := by
        intro h0
        have := congr_fun h0 s₁
        simp [w] at this
      have hw_pos : 0 < lpNorm p w :=
        lt_of_le_of_ne (lpNorm_nonneg p w) (Ne.symm (mt lpNorm_eq_zero_iff.mp hw_ne))
      let k₁ : S → ℝ := (lpNorm p w)⁻¹ • w
      have hk1_norm : lpNorm p k₁ = 1 := by
        rw [lpNorm_smul, abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ (ne_of_gt hw_pos)]
      have hk1_sum : ∑ s, k₁ s = 0 := by
        simp only [k₁, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hw_sum, mul_zero]
      have hconst : ∀ s, v s = gstdMean q v := by
        intro s
        have h0 : lpNorm q (fun t ↦ v t - gstdMean q v) = 0 := by
          rw [lpNorm_sub_gstdMean, hv0]
        have hfn := (lpNorm_eq_zero_iff).mp h0
        have hs := congr_fun hfn s
        simp only [Pi.zero_apply] at hs
        linarith
      have hk1_dot : k₁ ⬝ᵥ v = 0 := by
        simp only [dotProduct, hconst, ← Finset.sum_mul, hk1_sum, zero_mul]
      have hdot_dec : k₁ ⬝ᵥ valueFn Phat R π γ = 0 := by
        have h1 : k₁ ⬝ᵥ v =
            k₁ ⬝ᵥ valueFn Phat R π γ - γ * gstd q v * (k₁ ⬝ᵥ valueFn Phat b π γ) := by
          have := congr_arg (k₁ ⬝ᵥ ·) hdec
          simpa [dotProduct_sub, dotProduct_smul, smul_eq_mul] using this
        rw [hv0, hk1_dot] at h1
        linarith
      refine ⟨k₁, hk1_norm, hk1_sum, ?_⟩
      rw [hdot_dec, zero_div, hv0]
    · have hv_pos : 0 < gstd q v := lt_of_le_of_ne (gstd_nonneg q v) (Ne.symm hv0)
      obtain ⟨k₀, hk₀_mem, hk₀_dot, _, _, _⟩ :=
        saRectSet_exists_rankOne_worstKernel hpq hPhat hb hValid R hπ hγ0 hγ1
      obtain ⟨hk₀_le, hk₀_sum⟩ := mem_pertDirSet.mp hk₀_mem
      have hk₀_ne : k₀ ≠ 0 := by
        intro h0; rw [h0, zero_dotProduct] at hk₀_dot; linarith
      have hk₀_pos : 0 < lpNorm p k₀ :=
        lt_of_le_of_ne (lpNorm_nonneg p k₀) (Ne.symm (mt lpNorm_eq_zero_iff.mp hk₀_ne))
      have hk₀_eq1 : lpNorm p k₀ = 1 := by
        by_contra hne1
        have hlt1 : lpNorm p k₀ < 1 := lt_of_le_of_ne hk₀_le hne1
        let k' : S → ℝ := (lpNorm p k₀)⁻¹ • k₀
        have hk'_mem : k' ∈ pertDirSet p := by
          rw [mem_pertDirSet]
          refine ⟨?_, ?_⟩
          · rw [lpNorm_smul, abs_of_pos (inv_pos.mpr hk₀_pos),
              inv_mul_cancel₀ (ne_of_gt hk₀_pos)]
          · simp only [k', Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hk₀_sum, mul_zero]
        have hle' := dotProduct_le_gstd_of_mem_pertDirSet hpq hk'_mem v
        have hdot' : k' ⬝ᵥ v = (lpNorm p k₀)⁻¹ * gstd q v := by
          rw [← hk₀_dot]
          simp only [k', dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ by ring
        rw [hdot'] at hle'
        have hmul := mul_le_mul_of_nonneg_left hle' (le_of_lt hk₀_pos)
        rw [mul_inv_cancel_left₀ (ne_of_gt hk₀_pos)] at hmul
        nlinarith
      have hden := denom_pos_of_saRect hPhat hb hValid hk₀_mem hπ hγ0 hγ1
      refine ⟨k₀, hk₀_eq1, hk₀_sum, ?_⟩
      rw [div_eq_iff (ne_of_gt hden)]
      have hdot : k₀ ⬝ᵥ v =
          k₀ ⬝ᵥ valueFn Phat R π γ - γ * gstd q v * (k₀ ⬝ᵥ valueFn Phat b π γ) := by
        have := congr_arg (k₀ ⬝ᵥ ·) hdec
        simpa [dotProduct_sub, dotProduct_smul, smul_eq_mul] using this
      linarith
  obtain ⟨k₁, hk1_norm, hk1_sum, hk1_eq⟩ := hex_unit
  apply le_antisymm
  · rw [← hk1_eq]
    exact le_csSup ⟨gstd q v, by rintro _ ⟨k, hk, rfl⟩; exact hupper k hk⟩
      ⟨k₁, ⟨hk1_norm, hk1_sum⟩, rfl⟩
  · refine csSup_le ⟨_, k₁, ⟨hk1_norm, hk1_sum⟩, rfl⟩ ?_
    rintro _ ⟨k, hk, rfl⟩
    exact hupper k hk

/-- **Lemma (`main.tex:1150–1163`, `sa`-rectangular dual):**
`J^π_{U^{sa}_p(b)} = J^π - γ max_{k ∈ K_p} dualPenalty Phat R π γ μ b k`. -/
theorem robustReturn_saRectSet_dual [Fintype S] [Nonempty S] [DecidableEq S] [Fintype A]
    {Phat : S → A → S → ℝ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {b : S → A → ℝ}
    (hPhat : HasUnitRowSums Phat) (hb : ∀ s a, 0 ≤ b s a)
    (hValid : ValidUncertaintySet (saRectSet Phat p b))
    (R : S → A → ℝ) {π : S → A → ℝ} (hπ : IsPolicy π) {μ : S → ℝ} (hμ : IsProbDist μ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    robustReturn (saRectSet Phat p b) R π γ μ =
      returnVal Phat R π γ μ -
        γ * sSup ((fun k ↦ dualPenalty Phat R π γ μ b k) '' pertDirSet p) := by
  have hp1 : Fact (1 ≤ p) := ⟨one_le_left_of_holderConjugate hpq⟩
  have hPhat_ker : IsTransitionKernel Phat :=
    validUncertaintySet_iff.mp hValid Phat (self_mem_saRectSet hPhat hb)
  have hdb_nn : 0 ≤ occMeasure Phat π γ μ ⬝ᵥ policyAvg π b :=
    Finset.sum_nonneg fun s _ ↦
      mul_nonneg (occMeasure_nonneg hPhat_ker hπ hμ hγ0 hγ1 s) (policyAvg_nonneg hπ hb s)
  rw [robustReturn_saRectSet_eq_gstd hpq hPhat hb hValid R hπ hμ hγ0 hγ1,
    gstd_saRobustValue_eq_sSup hpq hPhat hb hValid R hπ hγ0 hγ1]
  have hscale :
      (occMeasure Phat π γ μ ⬝ᵥ policyAvg π b) *
        sSup ((fun k ↦ (k ⬝ᵥ valueFn Phat R π γ) /
          (1 + γ * (k ⬝ᵥ valueFn Phat b π γ))) '' pertDirSet p) =
      sSup ((fun k ↦ dualPenalty Phat R π γ μ b k) '' pertDirSet p) := by
    let c := occMeasure Phat π γ μ ⬝ᵥ policyAvg π b
    let f : (S → ℝ) → ℝ := fun k ↦
      (k ⬝ᵥ valueFn Phat R π γ) / (1 + γ * (k ⬝ᵥ valueFn Phat b π γ))
    have hEq : (fun k ↦ dualPenalty Phat R π γ μ b k) '' pertDirSet p =
        (fun x ↦ c * x) '' (f '' pertDirSet p) := by
      ext y
      simp only [Set.mem_image, dualPenalty_eq, c, f, mul_div_assoc]
      exact ⟨fun ⟨k, hk, hy⟩ ↦ ⟨f k, ⟨k, hk, rfl⟩, hy⟩,
        fun ⟨_, ⟨k, hk, rfl⟩, hy⟩ ↦ ⟨k, hk, hy⟩⟩
    rw [hEq]
    exact (Real.sSup_smul_of_nonneg hdb_nn (f '' pertDirSet p)).symm.trans (by congr 1)
  have : γ * sSup ((fun k ↦ (k ⬝ᵥ valueFn Phat R π γ) /
        (1 + γ * (k ⬝ᵥ valueFn Phat b π γ))) '' pertDirSet p) *
      (occMeasure Phat π γ μ ⬝ᵥ policyAvg π b) =
      γ * ((occMeasure Phat π γ μ ⬝ᵥ policyAvg π b) *
        sSup ((fun k ↦ (k ⬝ᵥ valueFn Phat R π γ) /
          (1 + γ * (k ⬝ᵥ valueFn Phat b π γ))) '' pertDirSet p)) := by ring
  rw [this, hscale]

/-- Helper: attainment of the dual `L_p` norm on nonnegative vectors (used in the `s`-rectangular
worst kernel `main.tex:849`): for `w ≥ 0` on nonempty `A`, there exists `u ≥ 0` with `‖u‖_p ≤ 1`
and `w ⬝ᵥ u = ‖w‖_q`. -/
theorem exists_nonneg_holder_maximizer [Fintype A] [Nonempty A] {p q : ℝ≥0∞}
    (hpq : p.HolderConjugate q) {w : A → ℝ} (hw : ∀ a, 0 ≤ w a) :
    ∃ u : A → ℝ, (∀ a, 0 ≤ u a) ∧ lpNorm p u ≤ 1 ∧ w ⬝ᵥ u = lpNorm q w := by
  classical
  have hp1 : Fact (1 ≤ p) := ⟨one_le_left_of_holderConjugate hpq⟩
  have hq1 : Fact (1 ≤ q) := ⟨one_le_right_of_holderConjugate hpq⟩
  by_cases hw0 : lpNorm q w = 0
  · refine ⟨0, fun _ ↦ le_rfl, by rw [lpNorm_zero]; exact zero_le_one, ?_⟩
    rw [dotProduct_zero, hw0]
  · have hw_pos : 0 < lpNorm q w := lt_of_le_of_ne (lpNorm_nonneg q w) (Ne.symm hw0)
    by_cases hq_top : q = ∞
    · subst hq_top
      have hp_one : p = 1 := by
        have h := hpq.inv_add_inv_eq_one
        simp only [ENNReal.inv_top, add_zero] at h
        exact ENNReal.inv_eq_one.mp h
      subst hp_one
      obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty w
      let u : A → ℝ := fun a ↦ if a = a₀ then 1 else 0
      refine ⟨u, fun a ↦ by dsimp [u]; split_ifs <;> norm_num, ?_, ?_⟩
      · rw [lpNorm_one]
        have : ∀ a : A, |u a| = if a = a₀ then 1 else 0 := fun a ↦ by
          dsimp [u]; split_ifs <;> norm_num
        simp_rw [this]
        simp
      · rw [lpNorm_top]
        have hsup : ⨆ a : A, |w a| = w a₀ := by
          apply le_antisymm
          · refine ciSup_le fun a ↦ ?_
            rw [abs_of_nonneg (hw a), ← ha₀]
            exact Finset.le_sup' w (Finset.mem_univ a)
          · rw [← abs_of_nonneg (hw a₀)]
            exact le_ciSup (Set.finite_range fun a ↦ |w a|).bddAbove a₀
        rw [hsup]
        simp [dotProduct, u]
    · by_cases hq_one : q = 1
      · subst hq_one
        have hp_top : p = ∞ := by
          have h := hpq.inv_add_inv_eq_one
          simp only [inv_one] at h
          by_contra hne
          have hpos : 0 < p⁻¹ := pos_iff_ne_zero.mpr (by rw [ne_eq, ENNReal.inv_eq_zero]; exact hne)
          have hgt : (1 : ℝ≥0∞) < p⁻¹ + 1 := by
            simpa [add_comm] using
              ENNReal.add_lt_add_left (a := (1 : ℝ≥0∞)) ENNReal.one_ne_top hpos
          exact ne_of_gt hgt h
        subst hp_top
        refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, ?_, ?_⟩
        · rw [lpNorm_top]
          refine ciSup_le fun _ ↦ by norm_num
        · rw [lpNorm_one]
          simp only [dotProduct, mul_one]
          exact Finset.sum_congr rfl fun a _ ↦ (abs_of_nonneg (hw a)).symm
      · have hq_gt1 : 1 < q := lt_of_le_of_ne hq1.out (Ne.symm hq_one)
        have hp_top : p ≠ ∞ := by
          intro hpt; subst hpt
          have h := hpq.inv_add_inv_eq_one
          simp only [ENNReal.inv_top, zero_add] at h
          exact hq_one (ENNReal.inv_eq_one.mp h)
        have hp_gt1 : 1 < p := by
          refine lt_of_le_of_ne hp1.out ?_
          intro hp1'
          have h := hpq.inv_add_inv_eq_one
          rw [← hp1', inv_one] at h
          have : q⁻¹ = 0 := by
            by_contra hne
            have hpos : 0 < q⁻¹ := pos_iff_ne_zero.mpr hne
            have hgt : (1 : ℝ≥0∞) < 1 + q⁻¹ := by
              simpa using ENNReal.add_lt_add_left (a := (1 : ℝ≥0∞)) ENNReal.one_ne_top hpos
            exact ne_of_gt hgt h
          exact hq_top (ENNReal.inv_eq_zero.mp this)
        have hp_toReal_gt1 : 1 < p.toReal := by
          rw [← ENNReal.toReal_one]
          exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp_gt1
        have hq_toReal_gt1 : 1 < q.toReal := by
          rw [← ENNReal.toReal_one]
          exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_top).mpr hq_gt1
        have hrel : (q.toReal - 1) * p.toReal = q.toReal := by
          have hp_ne0 : p ≠ 0 := ne_of_gt (lt_trans zero_lt_one hp_gt1)
          have hq_ne0 : q ≠ 0 := ne_of_gt (lt_trans zero_lt_one hq_gt1)
          have hinv_sum : (p.toReal)⁻¹ + (q.toReal)⁻¹ = 1 := by
            have h1 := congr_arg ENNReal.toReal hpq.inv_add_inv_eq_one
            rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp_ne0) (ENNReal.inv_ne_top.mpr hq_ne0),
              ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at h1
            exact h1
          have hp0 : p.toReal ≠ 0 := by linarith
          have hq0 : q.toReal ≠ 0 := by linarith
          field_simp at hinv_sum
          linarith
        let u : A → ℝ := fun a ↦ (w a / lpNorm q w) ^ (q.toReal - 1)
        have hu_nn : ∀ a, 0 ≤ u a := fun a ↦
          Real.rpow_nonneg (div_nonneg (hw a) (le_of_lt hw_pos)) _
        have hsum_q : ∑ a, w a ^ q.toReal = lpNorm q w ^ q.toReal := by
          rw [lpNorm_eq_sum (by linarith : 0 < q.toReal),
            ← Real.rpow_mul (Finset.sum_nonneg fun a _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
            one_div_mul_cancel (by linarith), Real.rpow_one]
          exact Finset.sum_congr rfl fun a _ ↦ by rw [abs_of_nonneg (hw a)]
        refine ⟨u, hu_nn, ?_, ?_⟩
        · rw [lpNorm_eq_sum (by linarith : 0 < p.toReal)]
          have hsum_p : ∑ a, |u a| ^ p.toReal = 1 := by
            calc ∑ a, |u a| ^ p.toReal
                = ∑ a, (w a / lpNorm q w) ^ q.toReal := by
                  refine Finset.sum_congr rfl fun a _ ↦ ?_
                  rw [abs_of_nonneg (hu_nn a)]
                  dsimp only [u]
                  rw [← Real.rpow_mul (div_nonneg (hw a) (le_of_lt hw_pos)), hrel]
              _ = (∑ a, w a ^ q.toReal) / lpNorm q w ^ q.toReal := by
                  simp_rw [Real.div_rpow (hw _) (le_of_lt hw_pos), ← Finset.sum_div]
              _ = 1 := by rw [hsum_q, div_self (ne_of_gt (Real.rpow_pos_of_pos hw_pos _))]
          rw [hsum_p, Real.one_rpow]
        · have hterm : ∀ a, w a * u a = w a ^ q.toReal / lpNorm q w ^ (q.toReal - 1) := by
            intro a
            dsimp only [u]
            rw [Real.div_rpow (hw a) (le_of_lt hw_pos), mul_div_assoc']
            congr 1
            by_cases hwa : w a = 0
            · rw [hwa, zero_mul, Real.zero_rpow (by linarith)]
            · have hwa_pos : 0 < w a := lt_of_le_of_ne (hw a) (Ne.symm hwa)
              calc w a * w a ^ (q.toReal - 1)
                  = w a ^ (1 : ℝ) * w a ^ (q.toReal - 1) := by rw [Real.rpow_one]
                _ = w a ^ q.toReal := by rw [← Real.rpow_add hwa_pos]; ring_nf
          simp only [dotProduct]
          simp_rw [hterm, ← Finset.sum_div, hsum_q, ← Real.rpow_sub hw_pos]
          have : q.toReal - (q.toReal - 1) = 1 := by ring
          rw [this, Real.rpow_one]

/-- The `s`-rectangular robust Bellman operator
`(T^s v)(s) = R^π(s) + γ ((Phat^π v)(s) - ‖π_s‖_q β_s σ_q(v))`. -/
noncomputable def sRobustBellman [Fintype S] [Fintype A]
    (Phat : S → A → S → ℝ) (q : ℝ≥0∞) (β : S → ℝ) (R : S → A → ℝ)
    (π : S → A → ℝ) (γ : ℝ) (v : S → ℝ) : S → ℝ :=
  fun s ↦ policyAvg π R s + γ * ((policyKernel Phat π *ᵥ v) s - lpNorm q (π s) * β s * gstd q v)

/-- Evaluation of `sRobustBellman`. -/
theorem sRobustBellman_apply [Fintype S] [Fintype A]
    (Phat : S → A → S → ℝ) (q : ℝ≥0∞) (β : S → ℝ) (R : S → A → ℝ)
    (π : S → A → ℝ) (γ : ℝ) (v : S → ℝ) (s : S) :
    sRobustBellman Phat q β R π γ v s =
      policyAvg π R s + γ * ((policyKernel Phat π *ᵥ v) s - lpNorm q (π s) * β s * gstd q v) := by
  rfl

/-- Lower bound: for every `P ∈ sRectSet Phat p β` and every `v : S → ℝ`,
`sRobustBellman Phat q β R π γ v s ≤ policyAvg π R s + γ * (policyKernel P π *ᵥ v) s`. -/
theorem sRobustBellman_le_bellman [Fintype S] [Nonempty S] [Fintype A]
    {Phat : S → A → S → ℝ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {β : S → ℝ}
    {P : S → A → S → ℝ} (hPhat : HasUnitRowSums Phat) (hP : P ∈ sRectSet Phat p β)
    (R : S → A → ℝ) {π : S → A → ℝ} (hπ : IsPolicy π) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (v : S → ℝ) (s : S) :
    sRobustBellman Phat q β R π γ v s ≤ policyAvg π R s + γ * (policyKernel P π *ᵥ v) s := by
  have hp1 : Fact (1 ≤ p) := ⟨one_le_left_of_holderConjugate hpq⟩
  have hq1 : Fact (1 ≤ q) := ⟨one_le_right_of_holderConjugate hpq⟩
  rw [sRectSet_eq_iUnion_saRectSet] at hP
  rcases Set.mem_iUnion₂.mp hP with ⟨b, hb_mem, hP_sa⟩
  have hle_sa := saRobustBellman_le_bellman hpq hPhat (mem_sRadiusBallSet.mp hb_mem).1 hP_sa R hπ
    hγ0 v s
  rw [saRobustBellman_apply] at hle_sa
  rw [sRobustBellman_apply]
  have havg_le : policyAvg π b s ≤ lpNorm q (π s) * β s := by
    rw [policyAvg_apply]
    calc ∑ a, π s a * b s a = π s ⬝ᵥ b s := rfl
      _ ≤ lpNorm q (π s) * lpNorm p (b s) := dotProduct_le_lpNorm_mul hpq.symm (π s) (b s)
      _ ≤ lpNorm q (π s) * β s :=
        mul_le_mul_of_nonneg_left ((mem_sRadiusBallSet.mp hb_mem).2 s) (lpNorm_nonneg q _)
  have hgstd_nn : 0 ≤ gstd q v := gstd_nonneg q v
  have hpen : γ * (policyAvg π b s * gstd q v) ≤ γ * (lpNorm q (π s) * β s * gstd q v) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right havg_le hgstd_nn) hγ0
  linarith

/-- Optimal state-action radius allocation `b* ∈ B^s_p(β)` attaining `b*^π(s) = ‖π_s‖_q β_s`. -/
theorem exists_sRect_opt_radius [Fintype A] [Nonempty A] {p q : ℝ≥0∞}
    (hpq : p.HolderConjugate q) {β : S → ℝ} (hβ : ∀ s, 0 ≤ β s)
    {π : S → A → ℝ} (hπ : IsPolicy π) :
    ∃ b ∈ sRadiusBallSet (S := S) (A := A) p β,
      ∀ s, policyAvg π b s = lpNorm q (π s) * β s := by
  have hp1 : Fact (1 ≤ p) := ⟨one_le_left_of_holderConjugate hpq⟩
  have hex : ∀ s : S, ∃ u : A → ℝ,
      (∀ a, 0 ≤ u a) ∧ lpNorm p u ≤ 1 ∧ π s ⬝ᵥ u = lpNorm q (π s) := fun s ↦
    exists_nonneg_holder_maximizer hpq (isProbDist_iff.mp (isPolicy_iff.mp hπ s)).1
  choose u hu_nn hu_norm hu_dot using hex
  let b : S → A → ℝ := fun s a ↦ β s * u s a
  refine ⟨b, mem_sRadiusBallSet.mpr ⟨fun s a ↦ mul_nonneg (hβ s) (hu_nn s a), fun s ↦ ?_⟩,
    fun s ↦ ?_⟩
  · have hb_eq : b s = β s • u s := by ext a; rfl
    rw [hb_eq, lpNorm_smul, abs_of_nonneg (hβ s)]
    calc β s * lpNorm p (u s) ≤ β s * 1 := mul_le_mul_of_nonneg_left (hu_norm s) (hβ s)
      _ = β s := mul_one _
  · simp only [policyAvg_apply, b]
    calc ∑ a, π s a * (β s * u s a)
        = (∑ a, π s a * u s a) * β s := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ by ring
      _ = lpNorm q (π s) * β s := by rw [← dotProduct, hu_dot s]

/-- `sRobustBellman` is a `γ`-contraction on `S → ℝ` whenever `sRectSet Phat p β` is valid. -/
theorem contractingWith_sRobustBellman [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {Phat : S → A → S → ℝ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {β : S → ℝ}
    (hPhat : HasUnitRowSums Phat) (hβ : ∀ s, 0 ≤ β s)
    (hValid : ValidUncertaintySet (sRectSet Phat p β))
    (R : S → A → ℝ) {π : S → A → ℝ} (hπ : IsPolicy π)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ContractingWith ⟨γ, hγ0⟩ (sRobustBellman Phat q β R π γ) := by
  have hp1 : Fact (1 ≤ p) := ⟨one_le_left_of_holderConjugate hpq⟩
  obtain ⟨bstar, hbstar_mem, hbstar_avg⟩ := exists_sRect_opt_radius hpq hβ hπ
  have hEq_sa : sRobustBellman Phat q β R π γ = saRobustBellman Phat q bstar R π γ := by
    ext v s
    rw [sRobustBellman_apply, saRobustBellman_apply, hbstar_avg s]
  rw [hEq_sa]
  have hValid_sa : ValidUncertaintySet (saRectSet Phat p bstar) := by
    rw [validUncertaintySet_iff]
    intro P hP
    apply validUncertaintySet_iff.mp hValid P
    rw [sRectSet_eq_iUnion_saRectSet]
    exact Set.mem_biUnion hbstar_mem hP
  exact contractingWith_saRobustBellman hpq hPhat (mem_sRadiusBallSet.mp hbstar_mem).1 hValid_sa R
    hπ hγ0 hγ1

/-- The `s`-rectangular robust value function `v^π_{U^s_p(β)}`, defined as the unique fixed point
of `sRobustBellman`. -/
noncomputable def sRobustValue [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {Phat : S → A → S → ℝ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {β : S → ℝ}
    (hPhat : HasUnitRowSums Phat) (hβ : ∀ s, 0 ≤ β s)
    (hValid : ValidUncertaintySet (sRectSet Phat p β))
    (R : S → A → ℝ) {π : S → A → ℝ} (hπ : IsPolicy π)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) : S → ℝ :=
  (contractingWith_sRobustBellman hpq hPhat hβ hValid R hπ hγ0 hγ1).fixedPoint _

/-- Fixed-point Bellman equation for `sRobustValue`. -/
theorem sRobustValue_eq_bellman [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {Phat : S → A → S → ℝ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {β : S → ℝ}
    (hPhat : HasUnitRowSums Phat) (hβ : ∀ s, 0 ≤ β s)
    (hValid : ValidUncertaintySet (sRectSet Phat p β))
    (R : S → A → ℝ) {π : S → A → ℝ} (hπ : IsPolicy π)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    sRobustBellman Phat q β R π γ (sRobustValue hpq hPhat hβ hValid R hπ hγ0 hγ1) =
      sRobustValue hpq hPhat hβ hValid R hπ hγ0 hγ1 :=
  (contractingWith_sRobustBellman hpq hPhat hβ hValid R hπ hγ0 hγ1).fixedPoint_isFixedPt

/-- **Proposition `bg:worstPm` (`s`-rectangular part, `main.tex:845–850`):**
There exists `(b*, k*) ∈ B^s_p(β) × K_p` with `b*^π(s) = ‖π_s‖_q β_s` and `⟨k*, v*⟩ = σ_q(v*)`
such that `P* = Phat - b* k*ᵀ ∈ sRectSet Phat p β` attains `sRobustValue` and minimizes `J^π_P`
over `sRectSet Phat p β`. -/
theorem sRectSet_exists_rankOne_worstKernel [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype A] [Nonempty A]
    {Phat : S → A → S → ℝ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {β : S → ℝ}
    (hPhat : HasUnitRowSums Phat) (hβ : ∀ s, 0 ≤ β s)
    (hValid : ValidUncertaintySet (sRectSet Phat p β))
    (R : S → A → ℝ) {π : S → A → ℝ} (hπ : IsPolicy π)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    let v := sRobustValue hpq hPhat hβ hValid R hπ hγ0 hγ1
    ∃ b ∈ sRadiusBallSet p β, ∃ k ∈ pertDirSet p,
      (∀ s, policyAvg π b s = lpNorm q (π s) * β s) ∧
      k ⬝ᵥ v = gstd q v ∧
      rankOneKernel Phat b k ∈ sRectSet Phat p β ∧
      valueFn (rankOneKernel Phat b k) R π γ = v ∧
      ∀ P ∈ sRectSet Phat p β, ∀ s, v s ≤ valueFn P R π γ s := by
  have hp1 : Fact (1 ≤ p) := ⟨one_le_left_of_holderConjugate hpq⟩
  intro v
  obtain ⟨b, hb_mem, hb_avg⟩ := exists_sRect_opt_radius hpq hβ hπ
  obtain ⟨k, hk_mem, hk_dot, hk_bell⟩ := saRobustBellman_eq_rankOneKernel hpq b R π γ v
  have hPstar_mem : rankOneKernel Phat b k ∈ sRectSet Phat p β :=
    rankOneKernel_mem_sRectSet hPhat hb_mem hk_mem
  have hPstar_ker : IsTransitionKernel (rankOneKernel Phat b k) :=
    validUncertaintySet_iff.mp hValid _ hPstar_mem
  have hfp : sRobustBellman Phat q β R π γ v = v :=
    (contractingWith_sRobustBellman hpq hPhat hβ hValid R hπ hγ0 hγ1).fixedPoint_isFixedPt
  have hv_eq : valueFn (rankOneKernel Phat b k) R π γ = v := by
    symm
    refine valueFn_unique hPstar_ker hπ R hγ0 hγ1 ?_
    ext s
    have hs := congr_fun hfp s
    rw [sRobustBellman_apply, ← hb_avg s, ← saRobustBellman_apply, hk_bell s] at hs
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hs.symm
  refine ⟨b, hb_mem, k, hk_mem, hb_avg, hk_dot, hPstar_mem, hv_eq, fun P hP s ↦ ?_⟩
  refine le_valueFn_of_le_bellman (validUncertaintySet_iff.mp hValid P hP) hπ R hγ0 hγ1
    (fun t ↦ ?_) s
  have ht := congr_fun hfp t
  have hle := sRobustBellman_le_bellman hpq hPhat hP R hπ hγ0 v t
  linarith

/-- **Proposition `rs:Lprvi` (`s`-rectangular part, `main.tex:829`):**
`J^π_{U^s_p(β)} = J^π - γ σ_q(v^π_{U^s_p(β)}) ∑ s, d^π(s) ‖π_s‖_q β_s`. -/
theorem robustReturn_sRectSet_eq_gstd [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype A] [Nonempty A]
    {Phat : S → A → S → ℝ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {β : S → ℝ}
    (hPhat : HasUnitRowSums Phat) (hβ : ∀ s, 0 ≤ β s)
    (hValid : ValidUncertaintySet (sRectSet Phat p β))
    (R : S → A → ℝ) {π : S → A → ℝ} (hπ : IsPolicy π) {μ : S → ℝ} (hμ : IsProbDist μ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    let v := sRobustValue hpq hPhat hβ hValid R hπ hγ0 hγ1
    robustReturn (sRectSet Phat p β) R π γ μ =
      returnVal Phat R π γ μ -
        γ * gstd q v * ∑ s, occMeasure Phat π γ μ s * (lpNorm q (π s) * β s) := by
  have hp1 : Fact (1 ≤ p) := ⟨one_le_left_of_holderConjugate hpq⟩
  intro v
  obtain ⟨b, hb_mem, k, _, hb_avg, _, hPstar_mem, hPstar_val, hle_all⟩ :=
    sRectSet_exists_rankOne_worstKernel hpq hPhat hβ hValid R hπ hγ0 hγ1
  have hValid_sa : ValidUncertaintySet (saRectSet Phat p b) := by
    rw [validUncertaintySet_iff]
    intro P hP
    apply validUncertaintySet_iff.mp hValid P
    rw [sRectSet_eq_iUnion_saRectSet]
    exact Set.mem_biUnion hb_mem hP
  have hv_eq_sa : v = saRobustValue hpq hPhat (mem_sRadiusBallSet.mp hb_mem).1 hValid_sa R hπ
      hγ0 hγ1 := by
    refine (contractingWith_saRobustBellman hpq hPhat (mem_sRadiusBallSet.mp hb_mem).1 hValid_sa R
      hπ hγ0 hγ1).fixedPoint_unique ?_
    change saRobustBellman Phat q b R π γ v = v
    have hfp : sRobustBellman Phat q β R π γ v = v :=
      (contractingWith_sRobustBellman hpq hPhat hβ hValid R hπ hγ0 hγ1).fixedPoint_isFixedPt
    ext s
    have hs := congr_fun hfp s
    rw [sRobustBellman_apply, ← hb_avg s, ← saRobustBellman_apply] at hs
    exact hs
  have hrob : robustReturn (sRectSet Phat p β) R π γ μ =
      robustReturn (saRectSet Phat p b) R π γ μ := by
    have hrob_s : robustReturn (sRectSet Phat p β) R π γ μ = μ ⬝ᵥ v := by
      rw [robustReturn_eq_sInf]
      have hlb : ∀ P ∈ sRectSet Phat p β, μ ⬝ᵥ v ≤ returnVal P R π γ μ := fun P hP ↦ by
        rw [returnVal_eq_dot]
        exact Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_left (hle_all P hP s) ((isProbDist_iff.mp hμ).1 s)
      apply le_antisymm
      · refine csInf_le ⟨μ ⬝ᵥ v, ?_⟩ ⟨rankOneKernel Phat b k, hPstar_mem, ?_⟩
        · rintro _ ⟨P, hP, rfl⟩; exact hlb P hP
        · dsimp only
          rw [returnVal_eq_dot, hPstar_val]
      · refine le_csInf ⟨returnVal (rankOneKernel Phat b k) R π γ μ,
          rankOneKernel Phat b k, hPstar_mem, rfl⟩ ?_
        rintro _ ⟨P, hP, rfl⟩; exact hlb P hP
    have hrob_sa : robustReturn (saRectSet Phat p b) R π γ μ = μ ⬝ᵥ v := by
      rw [robustReturn_saRectSet_eq_gstd hpq hPhat (mem_sRadiusBallSet.mp hb_mem).1 hValid_sa R
        hπ hμ hγ0 hγ1]
      have hdec := saRobustValue_eq_sub_smul hpq hPhat (mem_sRadiusBallSet.mp hb_mem).1 hValid_sa R
        hπ hγ0 hγ1
      have hdot := congr_arg (μ ⬝ᵥ ·) hdec
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, ← returnVal_eq_dot (R := R),
        ← returnVal_eq_dot (R := b), returnVal_eq_dot_occMeasure (R := b)] at hdot
      rw [hv_eq_sa, hdot]
    rw [hrob_s, hrob_sa]
  rw [hrob, robustReturn_saRectSet_eq_gstd hpq hPhat (mem_sRadiusBallSet.mp hb_mem).1 hValid_sa R
    hπ hμ hγ0 hγ1, ← hv_eq_sa]
  congr 2
  simp only [dotProduct]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [hb_avg s]

end RectangularBellmanAndDuals

end Papers.arxiv_2502_09432
