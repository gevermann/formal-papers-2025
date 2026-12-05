module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Heidergott, Frank den Hollander, Ines
   Lindner, Azadeh Parvaneh, "Optimal Structure of Signal Networks for Efficient Information
   Aggregation", arXiv:2505.21350, https://arxiv.org/abs/2505.21350. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_21350.AbsorbedKeyNodesODE

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Superharmonic Lyapunov Absorption Decay and `k = 1` Boundary Counterexample

Exponential pre-absorption survival decay, Lebesgue integrability of $1 - p_k(t)$ on $(0, \infty)$,
asymptotic absorption $p_k(t) \to 1$, and the general $k = 1$ mass-conservation counterexample to
the unguarded first equation of `\eqref{ODEs}` from Section 3.2 of Heidergott, den Hollander,
Lindner, and Parvaneh (`arXiv:2505.21350`):
1. **Superharmonic Lyapunov integrability & exponential absorption**:
   `one_sub_keyNodesAbsorbedProb_last_le_exp`, `integrableOn_one_sub_keyNodesAbsorbedProb_last`,
   and `tendsto_keyNodesAbsorbedProb_last_atTop`.
2. **General `k = 1` boundary counterexample**:
   `not_sum_eq_one_of_unguarded_k_eq_one_ode` proving that no pair $(p_0, p_1)$ on $[0, \infty)$ can
   simultaneously satisfy $p_0(0) = 1$, $p_1(0) = 0$, the unguarded $k = 1$ ODE
   $p_0'(t) = p_1(t)\mu(\hat{a}(t)) - p_0(t)\lambda(\hat{a}(t))$,
   $p_1'(t) = p_0(t)\lambda(\hat{a}(t))$, and $p_0(t) + p_1(t) = 1$ whenever $\lambda(0) > 0$
   and $\mu > 0$ on $[0, 1]$.

## Main declarations

* `Papers.arxiv_2505_21350.one_sub_keyNodesAbsorbedProb_last_le_exp`,
  `Papers.arxiv_2505_21350.integrableOn_one_sub_keyNodesAbsorbedProb_last`,
  `Papers.arxiv_2505_21350.tendsto_keyNodesAbsorbedProb_last_atTop`,
  `Papers.arxiv_2505_21350.not_sum_eq_one_of_unguarded_k_eq_one_ode`.

## Source correspondence

`Signal_network.tex` (`arXiv:2505.21350`):
* `\label{th:tauk}`, `\eqref{tauk}`, `\eqref{ODEs}` (Section 3.2):
  `one_sub_keyNodesAbsorbedProb_last_le_exp`, `integrableOn_one_sub_keyNodesAbsorbedProb_last`,
  `tendsto_keyNodesAbsorbedProb_last_atTop`, `not_sum_eq_one_of_unguarded_k_eq_one_ode`.

## Formalization Notes

* `\eqref{ODEs}` in Theorem `\ref{th:tauk}` states `dp₀/dt = p₁(t) μ(â(t)) - p₀(t) k λ(â(t))`
  for `k ≥ 1` without restricting `k > 1`. At `k = 1`, `S₁` is absorbing, so
  `dp₀/dt = -p₀(t) λ(â(t))`; the unguarded equation violates mass conservation `p₀(t) + p₁(t) = 1`
  whenever `λ(0) > 0` and `μ > 0` on `[0, 1]` (`not_sum_eq_one_of_unguarded_k_eq_one_ode`).
-/

@[expose] public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2505_21350

section KeyNodesLyapunov

private noncomputable def lyapunovGap (k : ℕ) (lamMin muMax : ℝ) : ℕ → ℝ
  | 0 => 1 / ((k : ℝ) * lamMin)
  | i + 1 => (1 + ((i + 1 : ℕ) : ℝ) * muMax * lyapunovGap k lamMin muMax i) /
      (((k - (i + 1) : ℕ) : ℝ) * lamMin)

private lemma lyapunovGap_pos {k : ℕ} {lamMin muMax : ℝ} (hlam : 0 < lamMin) (hmu : 0 ≤ muMax) :
    ∀ i, i < k → 0 < lyapunovGap k lamMin muMax i
  | 0, hk => div_pos one_pos (mul_pos (Nat.cast_pos.mpr hk) hlam)
  | i + 1, hk => by
      have ih := lyapunovGap_pos hlam hmu i (Nat.lt_of_succ_lt hk)
      have hmul : 0 ≤ ((i + 1 : ℕ) : ℝ) * muMax * lyapunovGap k lamMin muMax i :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hmu) ih.le
      exact div_pos (by linarith) (mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk)) hlam)

private noncomputable def lyapunovWeight (k : ℕ) (lamMin muMax : ℝ) (j : Fin (k + 1)) : ℝ :=
  ∑ m ∈ Finset.Ico j.1 k, lyapunovGap k lamMin muMax m

private lemma lyapunovWeight_last (k : ℕ) (lamMin muMax : ℝ) :
    lyapunovWeight k lamMin muMax (Fin.last k) = 0 := by simp [lyapunovWeight]

private lemma lyapunovWeight_sub_succ {k : ℕ} (lamMin muMax : ℝ) {i : ℕ} (hi : i < k) :
    lyapunovWeight k lamMin muMax ⟨i, by omega⟩ -
      lyapunovWeight k lamMin muMax ⟨i + 1, by omega⟩ =
      lyapunovGap k lamMin muMax i := by
  simp only [lyapunovWeight]
  have heq : Finset.Ico i k = insert i (Finset.Ico (i + 1) k) := by
    ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [heq, Finset.sum_insert (by simp)]; ring

private lemma row_sum_absorbedKeyNodesGen_mul {k : ℕ} (lam mu : ℝ → ℝ) (t : ℝ)
    (v : Fin (k + 1) → ℝ) {i : Fin (k + 1)} (hi : i.1 < k) :
    (∑ j : Fin (k + 1), absorbedKeyNodesGen k lam mu t i j * v j) =
      ((k - i.1 : ℕ) : ℝ) * lam (activationFraction lam mu (max t 0)) * v ⟨i.1 + 1, by omega⟩ +
      (if _h : 1 ≤ i.1 then (i.1 : ℝ) * mu (activationFraction lam mu (max t 0)) *
        v ⟨i.1 - 1, by omega⟩ else 0) -
      (((k - i.1 : ℕ) : ℝ) * lam (activationFraction lam mu (max t 0)) +
        (i.1 : ℝ) * mu (activationFraction lam mu (max t 0))) * v i := by
  classical
  have hik : i.1 ≠ k := Nat.ne_of_lt hi
  let jUp : Fin (k + 1) := ⟨i.1 + 1, by omega⟩
  have hterm (j : Fin (k + 1)) :
      absorbedKeyNodesGen k lam mu t i j * v j =
        (if j = jUp then ((k - i.1 : ℕ) : ℝ) * lam (activationFraction lam mu (max t 0)) * v j
          else 0) +
        (if 1 ≤ i.1 ∧ j.1 + 1 = i.1 then
          (i.1 : ℝ) * mu (activationFraction lam mu (max t 0)) * v j else 0) -
        (if j = i then (((k - i.1 : ℕ) : ℝ) * lam (activationFraction lam mu (max t 0)) +
          (i.1 : ℝ) * mu (activationFraction lam mu (max t 0))) * v j else 0) := by
    by_cases hup : j = jUp
    · subst hup
      have h1 : i.1 + 1 = jUp.1 := rfl
      have h2 : ¬ (1 ≤ i.1 ∧ jUp.1 + 1 = i.1) := by dsimp [jUp]; omega
      have h3 : jUp ≠ i := by intro hc; have := congrArg Fin.val hc; dsimp [jUp] at this; omega
      simp [absorbedKeyNodesGen_def, hik, h1, h2, h3]
    · have hup' : i.1 + 1 ≠ j.1 := fun hc ↦ hup (Fin.ext hc.symm)
      by_cases hdn : 1 ≤ i.1 ∧ j.1 + 1 = i.1
      · have h3 : j ≠ i := by intro hc; subst hc; omega
        simp [absorbedKeyNodesGen_def, hik, hup, hup', hdn, h3]
      · by_cases heq : j = i
        · subst heq; simp [absorbedKeyNodesGen_def, hik, hup]; ring
        · simp [absorbedKeyNodesGen_def, hik, hup, hup', hdn, Ne.symm heq, heq]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  congr 1; congr 1
  by_cases hi1 : 1 ≤ i.1
  · rw [dite_eq_left hi1]
    let jDn : Fin (k + 1) := ⟨i.1 - 1, by omega⟩
    rw [Finset.sum_eq_single jDn]
    · have hok : 1 ≤ i.1 ∧ jDn.1 + 1 = i.1 := ⟨hi1, by dsimp [jDn]; omega⟩
      simp only [hok, and_self, ite_true]; rfl
    · intro j _ hj
      have hne : ¬ (1 ≤ i.1 ∧ j.1 + 1 = i.1) := by rintro ⟨_, hc⟩; apply hj; ext; dsimp [jDn]; omega
      simp only [hne, ite_false]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dite_eq_right hi1]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : ¬ (1 ≤ i.1 ∧ j.1 + 1 = i.1) := fun h ↦ hi1 h.1
    simp only [hne, ite_false]

private lemma lyapunov_drift_le {k : ℕ} (hk : 1 ≤ k) {lam mu : ℝ → ℝ} {L_lam L_mu : ℝ≥0}
    (hlam : LipschitzOnWith L_lam lam (Icc 0 1)) (hmu : LipschitzOnWith L_mu mu (Icc 0 1))
    (hnonneg : ∀ a ∈ Icc 0 1, 0 ≤ lam a ∧ 0 ≤ mu a)
    {lamMin muMax : ℝ} (hlamMin_pos : 0 < lamMin) (hmuMax_nn : 0 ≤ muMax)
    (hbounds : ∀ t ≥ 0, lamMin ≤ lam (activationFraction lam mu t) ∧
      mu (activationFraction lam mu t) ≤ muMax)
    {t : ℝ} (ht : 0 ≤ t) :
    (∑ j : Fin (k + 1),
      (∑ i : Fin k, keyNodesAbsorbedProb k lam mu t i.castSucc *
        absorbedKeyNodesGen k lam mu t i.castSucc j) *
      lyapunovWeight k lamMin muMax j) ≤
      -(1 - keyNodesAbsorbedProb k lam mu t (Fin.last k)) := by
  let v := lyapunovWeight k lamMin muMax
  have hswap :
      (∑ j : Fin (k + 1),
        (∑ i : Fin k, keyNodesAbsorbedProb k lam mu t i.castSucc *
          absorbedKeyNodesGen k lam mu t i.castSucc j) * v j) =
      ∑ i : Fin k, keyNodesAbsorbedProb k lam mu t i.castSucc *
        (∑ j : Fin (k + 1), absorbedKeyNodesGen k lam mu t i.castSucc j * v j) := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [hswap]
  have hsurv : 1 - keyNodesAbsorbedProb k lam mu t (Fin.last k) =
      ∑ i : Fin k, keyNodesAbsorbedProb k lam mu t i.castSucc := by
    have htot := sum_keyNodesAbsorbedProb_eq_one (k := k) hlam hmu hnonneg ht
    rw [Fin.sum_univ_castSucc] at htot; linarith
  rw [hsurv, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hp_nn : 0 ≤ keyNodesAbsorbedProb k lam mu t i.castSucc :=
    (keyNodesAbsorbedProb_mem_Icc hlam hmu hnonneg ht i.castSucc).1
  suffices hrow : (∑ j : Fin (k + 1), absorbedKeyNodesGen k lam mu t i.castSucc j * v j) ≤ -1 by
    calc keyNodesAbsorbedProb k lam mu t i.castSucc *
          (∑ j : Fin (k + 1), absorbedKeyNodesGen k lam mu t i.castSucc j * v j)
      _ ≤ keyNodesAbsorbedProb k lam mu t i.castSucc * (-1) :=
          mul_le_mul_of_nonneg_left hrow hp_nn
      _ = -keyNodesAbsorbedProb k lam mu t i.castSucc := by ring
  have hmax : max t 0 = t := max_eq_left ht
  have hrate := hbounds t ht
  rw [row_sum_absorbedKeyNodesGen_mul lam mu t v i.2, hmax]
  simp only [Fin.val_castSucc]
  let jUp : Fin (k + 1) := ⟨i.1 + 1, by omega⟩
  have hdiff_up : v i.castSucc - v jUp = lyapunovGap k lamMin muMax i.1 := by
    have hi_eq : i.castSucc = ⟨i.1, by omega⟩ := rfl
    rw [hi_eq]; exact lyapunovWeight_sub_succ lamMin muMax i.2
  have hk_sub_pos : (0 : ℝ) < (k - i.1 : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt i.2)
  have hgap_i_pos : 0 < lyapunovGap k lamMin muMax i.1 :=
    lyapunovGap_pos hlamMin_pos hmuMax_nn i.1 i.2
  by_cases hi0 : i.1 = 0
  · rw [dite_eq_right (by omega : ¬(1 ≤ i.1)), add_zero]
    rw [hi0] at hdiff_up
    have hrw : ((k - i.1 : ℕ) : ℝ) * lam (activationFraction lam mu t) * v jUp -
        (((k - i.1 : ℕ) : ℝ) * lam (activationFraction lam mu t) +
          (i.1 : ℝ) * mu (activationFraction lam mu t)) * v i.castSucc =
        -((k : ℝ) * lam (activationFraction lam mu t) * lyapunovGap k lamMin muMax 0) := by
      rw [← hdiff_up, hi0]; simp only [Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero]; ring
    rw [hrw]
    have hmul : 1 ≤ (k : ℝ) * lam (activationFraction lam mu t) * lyapunovGap k lamMin muMax 0 := by
      have hdiv : (k : ℝ) * lamMin * lyapunovGap k lamMin muMax 0 = 1 := by
        simp only [lyapunovGap]; field_simp
      rw [← hdiv]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrate.1 (Nat.cast_pos.mpr hk).le)
        (lyapunovGap_pos hlamMin_pos hmuMax_nn 0 hk).le
    linarith
  · have hi1 : 1 ≤ i.1 := Nat.pos_of_ne_zero hi0
    rw [dite_eq_left hi1]
    have hdiff_dn :
        v ⟨i.1 - 1, by omega⟩ - v i.castSucc = lyapunovGap k lamMin muMax (i.1 - 1) := by
      have hj_eq : i.castSucc = ⟨(i.1 - 1) + 1, by omega⟩ := by ext; dsimp; omega
      rw [hj_eq]; exact lyapunovWeight_sub_succ lamMin muMax (by omega)
    have hrw : ((k - i.1 : ℕ) : ℝ) * lam (activationFraction lam mu t) * v jUp +
        (i.1 : ℝ) * mu (activationFraction lam mu t) * v ⟨i.1 - 1, by omega⟩ -
        (((k - i.1 : ℕ) : ℝ) * lam (activationFraction lam mu t) +
          (i.1 : ℝ) * mu (activationFraction lam mu t)) * v i.castSucc =
        (i.1 : ℝ) * mu (activationFraction lam mu t) * lyapunovGap k lamMin muMax (i.1 - 1) -
          ((k - i.1 : ℕ) : ℝ) * lam (activationFraction lam mu t) *
            lyapunovGap k lamMin muMax i.1 := by
      rw [← hdiff_up, ← hdiff_dn]; ring
    rw [hrw]
    have hgap_m_pos : 0 < lyapunovGap k lamMin muMax (i.1 - 1) :=
      lyapunovGap_pos hlamMin_pos hmuMax_nn (i.1 - 1) (by omega)
    have h1 : (i.1 : ℝ) * mu (activationFraction lam mu t) *
        lyapunovGap k lamMin muMax (i.1 - 1) ≤
        (i.1 : ℝ) * muMax * lyapunovGap k lamMin muMax (i.1 - 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrate.2 (Nat.cast_nonneg _))
        hgap_m_pos.le
    have h2 : ((k - i.1 : ℕ) : ℝ) * lamMin * lyapunovGap k lamMin muMax i.1 ≤
        ((k - i.1 : ℕ) : ℝ) * lam (activationFraction lam mu t) *
          lyapunovGap k lamMin muMax i.1 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrate.1 hk_sub_pos.le) hgap_i_pos.le
    have hid : ((k - i.1 : ℕ) : ℝ) * lamMin * lyapunovGap k lamMin muMax i.1 =
        1 + (i.1 : ℝ) * muMax * lyapunovGap k lamMin muMax (i.1 - 1) := by
      have hgap_eq : lyapunovGap k lamMin muMax i.1 =
          (1 + (i.1 : ℝ) * muMax * lyapunovGap k lamMin muMax (i.1 - 1)) /
            (((k - i.1 : ℕ) : ℝ) * lamMin) := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hi0; rw [hm]; rfl
      rw [hgap_eq]
      have hden_ne : ((k - i.1 : ℕ) : ℝ) * lamMin ≠ 0 := (mul_pos hk_sub_pos hlamMin_pos).ne'
      field_simp [hden_ne]
    linarith

private lemma exists_rate_bounds_of_pos {lam mu : ℝ → ℝ} {L_lam L_mu : ℝ≥0}
    (hlam : LipschitzOnWith L_lam lam (Icc 0 1)) (hmu : LipschitzOnWith L_mu mu (Icc 0 1))
    (hlam_pos : ∀ a ∈ Icc 0 1, 0 < lam a) (_hmu_nonneg : ∀ a ∈ Icc 0 1, 0 ≤ mu a) :
    ∃ lamMin muMax : ℝ, 0 < lamMin ∧ 0 ≤ muMax ∧
      ∀ a ∈ Icc 0 1, lamMin ≤ lam a ∧ mu a ≤ muMax := by
  have hne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, by simp⟩
  obtain ⟨a_min, ha_min, hmin⟩ := isCompact_Icc.exists_isMinOn hne hlam.continuousOn
  obtain ⟨a_max, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hmu.continuousOn
  exact ⟨lam a_min, max 0 (mu a_max), hlam_pos a_min ha_min, le_max_left _ _,
    fun a ha ↦ ⟨hmin ha, (hmax ha).trans (le_max_right _ _)⟩⟩

/-- **Lyapunov exponential decay** of the pre-absorption survival probability `1 - p_k(t)` for
all `k ≥ 1` whenever `λ > 0` on `[0, 1]`. -/
theorem one_sub_keyNodesAbsorbedProb_last_le_exp {k : ℕ} (hk : 1 ≤ k) {lam mu : ℝ → ℝ}
    {L_lam L_mu : ℝ≥0}
    (hlam : LipschitzOnWith L_lam lam (Icc 0 1)) (hmu : LipschitzOnWith L_mu mu (Icc 0 1))
    (hlam_pos : ∀ a ∈ Icc 0 1, 0 < lam a) (hmu_nonneg : ∀ a ∈ Icc 0 1, 0 ≤ mu a) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t ≥ 0,
      1 - keyNodesAbsorbedProb k lam mu t (Fin.last k) ≤ C * Real.exp (-c * t) := by
  have hnonneg : ∀ a ∈ Icc 0 1, 0 ≤ lam a ∧ 0 ≤ mu a := fun a ha ↦
    ⟨(hlam_pos a ha).le, hmu_nonneg a ha⟩
  obtain ⟨lamMin, muMax, hlamMin_pos, hmuMax_nn, hrate_b⟩ :=
    exists_rate_bounds_of_pos hlam hmu hlam_pos hmu_nonneg
  let v := lyapunovWeight k lamMin muMax
  let V : ℝ → ℝ := fun t ↦ ∑ j : Fin (k + 1), keyNodesAbsorbedProb k lam mu t j * v j
  have hv_pos_lt : ∀ j : Fin (k + 1), j.1 < k → 0 < v j := fun j hj ↦ by
    refine Finset.sum_pos (fun m hm ↦ ?_) ⟨j.1, Finset.mem_Ico.mpr ⟨le_rfl, hj⟩⟩
    rw [Finset.mem_Ico] at hm; exact lyapunovGap_pos hlamMin_pos hmuMax_nn m hm.2
  let M : ℝ := v 0
  have hM_pos : 0 < M := hv_pos_lt 0 (by simp; omega)
  have hV_upper : ∀ t ≥ 0, V t ≤ M * (1 - keyNodesAbsorbedProb k lam mu t (Fin.last k)) := by
    intro t ht
    change ∑ j : Fin (k + 1), keyNodesAbsorbedProb k lam mu t j * v j ≤ _
    rw [Fin.sum_univ_castSucc, show v (Fin.last k) = 0 from lyapunovWeight_last k lamMin muMax,
      mul_zero, add_zero]
    have hv_le : ∀ j : Fin (k + 1), v j ≤ M := fun j ↦ by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (Nat.zero_le _)) ?_
      intro r hr _; rw [Finset.mem_Ico] at hr
      exact (lyapunovGap_pos hlamMin_pos hmuMax_nn r hr.2).le
    calc ∑ i : Fin k, keyNodesAbsorbedProb k lam mu t i.castSucc * v i.castSucc
      _ ≤ ∑ i : Fin k, keyNodesAbsorbedProb k lam mu t i.castSucc * M :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hv_le _)
            (keyNodesAbsorbedProb_mem_Icc hlam hmu hnonneg ht i.castSucc).1
      _ = M * (1 - keyNodesAbsorbedProb k lam mu t (Fin.last k)) := by
          rw [← Finset.sum_mul, mul_comm]; congr 1
          have htot := sum_keyNodesAbsorbedProb_eq_one (k := k) hlam hmu hnonneg ht
          rw [Fin.sum_univ_castSucc] at htot; linarith
  let m : ℝ := v ⟨k - 1, by omega⟩
  have hm_pos : 0 < m := hv_pos_lt ⟨k - 1, by omega⟩ (by dsimp; omega)
  have hV_lower : ∀ t ≥ 0, m * (1 - keyNodesAbsorbedProb k lam mu t (Fin.last k)) ≤ V t := by
    intro t ht
    change _ ≤ ∑ j : Fin (k + 1), keyNodesAbsorbedProb k lam mu t j * v j
    rw [Fin.sum_univ_castSucc, show v (Fin.last k) = 0 from lyapunovWeight_last k lamMin muMax,
      mul_zero, add_zero]
    have hsurv : 1 - keyNodesAbsorbedProb k lam mu t (Fin.last k) =
        ∑ i : Fin k, keyNodesAbsorbedProb k lam mu t i.castSucc := by
      have htot := sum_keyNodesAbsorbedProb_eq_one (k := k) hlam hmu hnonneg ht
      rw [Fin.sum_univ_castSucc] at htot; linarith
    rw [hsurv, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_
      (keyNodesAbsorbedProb_mem_Icc hlam hmu hnonneg ht i.castSucc).1
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (by dsimp; omega)) ?_
    intro r hr _; rw [Finset.mem_Ico] at hr
    exact (lyapunovGap_pos hlamMin_pos hmuMax_nn r hr.2).le
  let c : ℝ := 1 / M
  have hc_pos : 0 < c := div_pos one_pos hM_pos
  have hV_deriv : ∀ t ≥ 0, HasDerivWithinAt V
      (∑ j : Fin (k + 1),
        (∑ i : Fin k, keyNodesAbsorbedProb k lam mu t i.castSucc *
          absorbedKeyNodesGen k lam mu t i.castSucc j) * v j) (Ici 0) t := fun t ht ↦
    HasDerivWithinAt.fun_sum fun j _ ↦
      (hasDerivWithinAt_keyNodesAbsorbedProb_master hlam hmu hnonneg ht j).mul_const (v j)
  have hV_exp : ∀ t ≥ 0, V t ≤ V 0 * Real.exp (-c * t) := by
    intro t ht
    let ψ : ℝ → ℝ := fun s ↦ V s * Real.exp (c * s)
    let ψ' : ℝ → ℝ := fun s ↦
      (∑ j : Fin (k + 1), (∑ i : Fin k, keyNodesAbsorbedProb k lam mu s i.castSucc *
        absorbedKeyNodesGen k lam mu s i.castSucc j) * v j) * Real.exp (c * s) +
      V s * (c * Real.exp (c * s))
    have hψ_anti : AntitoneOn ψ (Icc 0 t) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) ?_ (f' := ψ') ?_ ?_
      · exact ((continuousOn_finsetSum _ fun j _ ↦
          (continuous_keyNodesAbsorbedProb hlam hmu hnonneg j).mul continuousOn_const).mono
            Icc_subset_Ici_self).mul
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
      · intro s hs
        have hs' : s ∈ Icc 0 t := interior_subset hs
        have hs_pos : 0 < s := by
          have hs_ioo : s ∈ Ioo 0 t := by rwa [interior_Icc] at hs
          exact hs_ioo.1
        exact (((hV_deriv s hs'.1).hasDerivAt (Ici_mem_nhds hs_pos)).mul
          (by simpa [mul_comm] using ((hasDerivAt_id' s).const_mul c).exp)).hasDerivWithinAt
      · intro s hs
        have hs' : s ∈ Icc 0 t := interior_subset hs
        have hdrift := lyapunov_drift_le hk hlam hmu hnonneg hlamMin_pos hmuMax_nn
          (fun r hr ↦ hrate_b _ (activationFraction_mem_Icc hlam hmu hnonneg hr)) hs'.1
        have hVle := hV_upper s hs'.1
        have hM_mul : c * M = 1 := by simp only [c]; field_simp
        have hcV : c * V s ≤ 1 - keyNodesAbsorbedProb k lam mu s (Fin.last k) := by
          calc c * V s ≤ c * (M * (1 - keyNodesAbsorbedProb k lam mu s (Fin.last k))) :=
                mul_le_mul_of_nonneg_left hVle hc_pos.le
            _ = (c * M) * (1 - keyNodesAbsorbedProb k lam mu s (Fin.last k)) := by ring
            _ = 1 - keyNodesAbsorbedProb k lam mu s (Fin.last k) := by rw [hM_mul, one_mul]
        rw [show ψ' s = ((∑ j : Fin (k + 1), (∑ i : Fin k, keyNodesAbsorbedProb k lam mu s
          i.castSucc * absorbedKeyNodesGen k lam mu s i.castSucc j) * v j) + c * V s) *
          Real.exp (c * s) by dsimp only [ψ']; ring]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
    have hψ_le := hψ_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    calc V t = ψ t * Real.exp (-c * t) := by
          simp only [ψ]; rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ V 0 * Real.exp (-c * t) := mul_le_mul_of_nonneg_right (by simpa [ψ] using hψ_le)
          (Real.exp_pos _).le
  refine ⟨M / m, c, div_pos hM_pos hm_pos, hc_pos, fun t ht ↦ ?_⟩
  have hV0_eq : V 0 = M := by
    dsimp only [V]
    rw [Finset.sum_eq_single (0 : Fin (k + 1))]
    · simp [M]
    · intro j _ hj; rw [keyNodesAbsorbedProb_zero_of_ne k lam mu hj, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hlow := hV_lower t ht
  have hup := hV_exp t ht; rw [hV0_eq] at hup
  have hdiv : 1 - keyNodesAbsorbedProb k lam mu t (Fin.last k) ≤ (M * Real.exp (-c * t)) / m :=
    (le_div_iff₀ hm_pos).mpr (by linarith)
  simpa [div_mul_eq_mul_div] using hdiv

/-- **Lyapunov integrability** of the survival probability `∫_{0}^{∞} (1 - p_k(t)) dt < ∞` for
all `k ≥ 1` whenever `λ > 0` on `[0, 1]`. -/
theorem integrableOn_one_sub_keyNodesAbsorbedProb_last {k : ℕ} (hk : 1 ≤ k) {lam mu : ℝ → ℝ}
    {L_lam L_mu : ℝ≥0}
    (hlam : LipschitzOnWith L_lam lam (Icc 0 1)) (hmu : LipschitzOnWith L_mu mu (Icc 0 1))
    (hlam_pos : ∀ a ∈ Icc 0 1, 0 < lam a) (hmu_nonneg : ∀ a ∈ Icc 0 1, 0 ≤ mu a) :
    IntegrableOn (fun t ↦ 1 - keyNodesAbsorbedProb k lam mu t (Fin.last k)) (Ioi 0) := by
  have hnonneg : ∀ a ∈ Icc 0 1, 0 ≤ lam a ∧ 0 ≤ mu a := fun a ha ↦
    ⟨(hlam_pos a ha).le, hmu_nonneg a ha⟩
  obtain ⟨C, c, _, hc_pos, hdecay⟩ :=
    one_sub_keyNodesAbsorbedProb_last_le_exp hk hlam hmu hlam_pos hmu_nonneg
  have hexp_int : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-c * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -c < 0) 0).const_mul C
  refine hexp_int.mono'
    (((continuousOn_const.sub (continuous_keyNodesAbsorbedProb hlam hmu hnonneg (Fin.last k))).mono
      Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (one_sub_keyNodesAbsorbedProb_last_pos hk hlam hmu hnonneg
    ht.le).le]
  exact hdecay t ht.le

/-- Asymptotic absorption `p_k(t) → 1` as `t → ∞` for all `k ≥ 1` whenever `λ > 0` on `[0, 1]`.
-/
theorem tendsto_keyNodesAbsorbedProb_last_atTop {k : ℕ} (hk : 1 ≤ k) {lam mu : ℝ → ℝ}
    {L_lam L_mu : ℝ≥0}
    (hlam : LipschitzOnWith L_lam lam (Icc 0 1)) (hmu : LipschitzOnWith L_mu mu (Icc 0 1))
    (hlam_pos : ∀ a ∈ Icc 0 1, 0 < lam a) (hmu_nonneg : ∀ a ∈ Icc 0 1, 0 ≤ mu a) :
    Tendsto (fun t ↦ keyNodesAbsorbedProb k lam mu t (Fin.last k)) atTop (𝓝 1) := by
  have hnonneg : ∀ a ∈ Icc 0 1, 0 ≤ lam a ∧ 0 ≤ mu a := fun a ha ↦
    ⟨(hlam_pos a ha).le, hmu_nonneg a ha⟩
  obtain ⟨C, c, _, hc_pos, hdecay⟩ :=
    one_sub_keyNodesAbsorbedProb_last_le_exp hk hlam hmu hlam_pos hmu_nonneg
  have h0 : Tendsto (fun t ↦ 1 - keyNodesAbsorbedProb k lam mu t (Fin.last k)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h := fun t : ℝ ↦ C * Real.exp (-c * t)) ?_ ?_ ?_
    · simpa using tendsto_const_nhds.mul
        (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : -c < 0)))
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (one_sub_keyNodesAbsorbedProb_last_pos hk hlam hmu hnonneg ht).le
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact hdecay t ht
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0

/-- **Boundary counterexample at `k = 1`**: for any `lam, mu` Lipschitz on `[0, 1]` with
`0 < lam 0` and `∀ a ∈ [0, 1], 0 ≤ lam a ∧ 0 < mu a`, no pair `(p₀, p₁)` on `[0, ∞)` can
simultaneously satisfy `p₀(0) = 1`, `p₁(0) = 0`, the unguarded `k = 1` equation
`p₀'(t) = p₁(t) μ(â(t)) - p₀(t) λ(â(t))`, `p₁'(t) = p₀(t) λ(â(t))`, and `p₀(t) + p₁(t) = 1`. -/
theorem not_sum_eq_one_of_unguarded_k_eq_one_ode {lam mu : ℝ → ℝ} {L_lam L_mu : ℝ≥0}
    (hlam : LipschitzOnWith L_lam lam (Icc 0 1)) (hmu : LipschitzOnWith L_mu mu (Icc 0 1))
    (hnonneg : ∀ a ∈ Icc 0 1, 0 ≤ lam a ∧ 0 < mu a) (hlam0 : 0 < lam 0) :
    ¬ ∃ p₀ p₁ : ℝ → ℝ, p₀ 0 = 1 ∧ p₁ 0 = 0 ∧
      (∀ t ≥ 0, HasDerivAt p₀
        (p₁ t * mu (activationFraction lam mu t) - p₀ t * lam (activationFraction lam mu t)) t) ∧
      (∀ t ≥ 0, HasDerivAt p₁ (p₀ t * lam (activationFraction lam mu t)) t) ∧
      (∀ t ≥ 0, p₀ t + p₁ t = 1) := by
  rintro ⟨p₀, p₁, hp₀0, hp₁0, hp₀d, hp₁d, hsum⟩
  have hnonneg' : ∀ a ∈ Icc 0 1, 0 ≤ lam a ∧ 0 ≤ mu a := fun a ha ↦
    ⟨(hnonneg a ha).1, (hnonneg a ha).2.le⟩
  have hzero_deriv : ∀ t ≥ 0, p₁ t * mu (activationFraction lam mu t) = 0 := by
    intro t ht
    have hev : (fun s ↦ p₀ s + p₁ s) =ᶠ[𝓝[Ici 0] t] (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [self_mem_nhdsWithin] with s hs; exact hsum s hs
    exact (uniqueDiffOn_Ici 0 t ht).eq_deriv _
      (((hp₀d t ht).add (hp₁d t ht)).congr_deriv (by ring)).hasDerivWithinAt
      ((hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq hev (hsum t ht))
  have hp₁_zero : ∀ t ≥ 0, p₁ t = 0 := fun t ht ↦
    (mul_eq_zero.mp (hzero_deriv t ht)).resolve_right
      ((hnonneg _ (activationFraction_mem_Icc hlam hmu hnonneg' ht)).2).ne'
  have hev0 : p₁ =ᶠ[𝓝[Ici 0] 0] fun _ ↦ (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with s hs; exact hp₁_zero s hs
  have hlam_zero : p₀ 0 * lam (activationFraction lam mu 0) = 0 :=
    (uniqueDiffOn_Ici 0 0 le_rfl).eq_deriv _ (hp₁d 0 le_rfl).hasDerivWithinAt
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq hev0 hp₁0)
  rw [hp₀0, activationFraction_zero, one_mul] at hlam_zero
  exact absurd hlam_zero hlam0.ne'

end KeyNodesLyapunov

end Papers.arxiv_2505_21350
