module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenye Li, Hongxu Chen, Jiacai Liu, Ke Wei,
   "Policy Mirror Descent with Temporal Difference Learning: Sample Complexity under Online Markov
   Data", arXiv:2512.24056 (v1), https://arxiv.org/abs/2512.24056v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2512_24056/README.md.
-/

public import Papers.arxiv_2512_24056.Algorithms

/-!
# Stochastic Noise Identities and Error Control Bounds

Formalizes the stochastic noise decompositions and both first-moment and second-moment error
bounds from
*Policy Mirror Descent with Temporal Difference Learning: Sample Complexity under Online Markov
Data*
(`arXiv:2512.24056v1`).

## Source correspondence

- `manuscript.tex`:
  - Eqs. `\label{eq:Expected-TD-AC-PMD:stochastic-noise}` and
    `\label{eq:Approximated-TD-AC-PMD:stochastic-noise}`: `expectedStochNoise`,
    `expectedCriticStep_eq_weightedBellmanOp_add_noise`, `approxStochNoise`,
    `approxCriticStep_eq_weightedBellmanOp_add_noise`.
  - Lemma `\label{lem:Expected-TD-AC-PMD:error-control}`: `errorControlPsi`,
    `weighted_geom_mixing_le_errorControlPsi`, `expectedStochNoise_conditional_norm_le`,
    `approxStochNoise_conditional_norm_le`.
  - Lemmas `\label{lem:Expected-TD-AC-PMD:error-control-2}` and
    `\label{lem:Approximated-TD-AC-PMD:error-control-2}`:
    `expVal_expectedRollout_norm_expectedStochNoise_le`, `expVal_norm_expectedStochNoise_le`,
    `expVal_approxRollout_norm_approxStochNoise_le`, `expVal_norm_approxStochNoise_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_24056

open scoped BigOperators Matrix NNReal Topology
open Finset ProbabilityTheory Set

section NoiseControl

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
variable [DecidableEq S] [DecidableEq A]

omit [Nonempty S] [DecidableEq S] in
/-- Weighted stochastic noise $\bar\omega_k = \bar\delta_k - (\mathcal{F}^{\pi_{k+1}}_{\sigma}
Q^k - Q^k)$. -/
noncomputable def expectedStochNoise (M : FiniteMDP S A) (σ : S × A → ℝ) (π_next : S → PMF A)
    (Q : S × A → ℝ) {B : ℕ} (c : Fin B → ℝ) (traj : Fin B → S × A × S) : S × A → ℝ :=
  fun sa ↦
    (∑ t : Fin B, c t * expectedTDError M π_next Q (traj t) sa) -
      (weightedBellmanOp M σ 1 π_next Q sa - Q sa)

omit [Nonempty S] [Nonempty A] in
lemma expectedCriticStep_eq_weightedBellmanOp_add_noise (M : FiniteMDP S A) (σ : S × A → ℝ)
    (α : ℝ) {B : ℕ} (c : Fin B → ℝ) (Q : S × A → ℝ) (π_next : S → PMF A)
    (traj : Fin B → S × A × S) :
    expectedCriticStep M α c Q π_next traj =
      weightedBellmanOp M σ α π_next Q +
        α • expectedStochNoise M σ π_next Q c traj := by
  ext sa
  simp only [expectedCriticStep_apply, weightedBellmanOp_apply, expectedStochNoise,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
  ring

omit [Nonempty S] [Nonempty A] in
/-- Approximate TD-PMD weighted stochastic noise $\bar\omega_k$. -/
noncomputable def approxStochNoise (M : FiniteMDP S A) (σ : S × A → ℝ) (π_next : S → PMF A)
    (Q : S × A → ℝ) {B : ℕ} (c : Fin B → ℝ) (traj : Fin B → S × A × S × A × S) :
    S × A → ℝ :=
  fun sa ↦
    (∑ t : Fin B, c t * approxTDError M Q (traj t) sa) -
      (weightedBellmanOp M σ 1 π_next Q sa - Q sa)

omit [Nonempty S] [Nonempty A] in
lemma approxCriticStep_eq_weightedBellmanOp_add_noise (M : FiniteMDP S A) (σ : S × A → ℝ)
    (α : ℝ) {B : ℕ} (c : Fin B → ℝ) (Q : S × A → ℝ) (π_next : S → PMF A)
    (traj : Fin B → S × A × S × A × S) :
    approxCriticStep M α c Q traj =
      weightedBellmanOp M σ α π_next Q +
        α • approxStochNoise M σ π_next Q c traj := by
  ext sa
  simp only [approxCriticStep_apply, weightedBellmanOp_apply, approxStochNoise,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
  ring

/-- Error-control function $\Psi(B, \vartheta, m, \kappa)$ from
`\label{lem:Expected-TD-AC-PMD:error-control}` (`manuscript.tex` lines 647–653). -/
noncomputable def errorControlPsi (γ : ℝ) (B : ℕ) (ϑ m κ : ℝ) : ℝ :=
  if ϑ < κ then m / ((1 - γ) * (κ - ϑ)) * κ ^ B
  else if ϑ = κ then m / (1 - γ) * (B : ℝ) * ϑ ^ (B - 1)
  else if ϑ < 1 then m / ((1 - γ) * (ϑ - κ)) * ϑ ^ B
  else m / ((B : ℝ) * (1 - γ) * (1 - κ))

lemma errorControlPsi_nonneg {γ : ℝ} (hγ : γ < 1) (B : ℕ) {ϑ m κ : ℝ}
    (hϑ0 : 0 ≤ ϑ) (hm : 0 < m) (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ errorControlPsi γ B ϑ m κ := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  rw [errorControlPsi]
  split_ifs with h1 h2 h3
  · exact mul_nonneg (div_nonneg hm.le (mul_pos h1γ (sub_pos.mpr h1)).le) (pow_nonneg hκ.1.le B)
  · exact mul_nonneg (mul_nonneg (div_nonneg hm.le h1γ.le) (Nat.cast_nonneg B))
      (pow_nonneg hϑ0 _)
  · exact mul_nonneg (div_nonneg hm.le (mul_pos h1γ (sub_pos.mpr (lt_of_le_of_ne
      (not_lt.mp h1) (Ne.symm h2)))).le) (pow_nonneg hϑ0 B)
  · exact div_nonneg hm.le (mul_nonneg (mul_nonneg (Nat.cast_nonneg B) h1γ.le)
      (sub_pos.mpr hκ.2).le)

private lemma sum_geom_diff (a b : ℝ) :
    ∀ n : ℕ, 0 < n → (a - b) * ∑ i ∈ Finset.range n, b ^ (n - 1 - i) * a ^ i = a ^ n - b ^ n
  | 0, hn => by simp at hn
  | 1, _ => by simp
  | n + 2, _ => by
    have hsplit : ∑ i ∈ Finset.range (n + 2), b ^ (n + 2 - 1 - i) * a ^ i =
        b * ∑ i ∈ Finset.range (n + 1), b ^ (n + 1 - 1 - i) * a ^ i + a ^ (n + 1) := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      have hzero : n + 2 - 1 - (n + 1) = 0 := by omega
      rw [hzero, pow_zero, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < n + 1 := Finset.mem_range.mp hi
      have hexp : n + 2 - 1 - i = (n + 1 - 1 - i) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    rw [hsplit, mul_add, mul_left_comm (a - b) b, sum_geom_diff a b (n + 1) (Nat.succ_pos _),
      pow_succ' a (n + 1), pow_succ' b (n + 1)]
    ring

/-- Weighted geometric mixing bound: for any $B \ge 1$, $\vartheta \in [0, 1]$, $m > 0$,
$\kappa \in (0, 1)$,
$\frac{1}{1-\gamma}\sum_{t=0}^{B-1} c_t(\vartheta)\, m \kappa^t \le \Psi(B, \vartheta, m, \kappa)$.
-/
lemma weighted_geom_mixing_le_errorControlPsi {γ : ℝ} (hγ : γ < 1) {B : ℕ} (hB : 0 < B)
    {ϑ m κ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1) (hm : 0 < m) (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - γ)⁻¹ * (∑ t : Fin B, avgWeight B ϑ t * (m * κ ^ t.1)) ≤
      errorControlPsi γ B ϑ m κ := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  have h1κ : 0 < 1 - κ := sub_pos.mpr hκ.2
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hsum_pos : 0 < ∑ l ∈ Finset.range B, ϑ ^ l := sum_range_pow_pos hB hϑ0
  have hge1 : 1 ≤ ∑ l ∈ Finset.range B, ϑ ^ l := by
    obtain ⟨B', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hB.ne'
    rw [Finset.sum_range_succ']
    linarith [pow_zero ϑ,
      Finset.sum_nonneg (s := Finset.range B') (fun l _ ↦ pow_nonneg hϑ0 (l + 1))]
  rw [errorControlPsi]
  split_ifs with hlt heq hlt1
  · by_cases hϑ_zero : ϑ = 0
    · subst hϑ_zero
      have hsub : B - 1 + 1 = B := Nat.succ_pred_eq_of_pos hB
      have hterm : ∑ t : Fin B, avgWeight B 0 t * (m * κ ^ t.1) = m * κ ^ (B - 1) := by
        rw [Finset.sum_eq_single ⟨B - 1, by omega⟩]
        · simp [avgWeight_zero hB]
        · intro t _ ht
          have hne : t.1 ≠ B - 1 := fun h ↦ ht (Fin.ext h)
          simp [avgWeight_zero hB, hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hterm]
      have hpow : κ ^ B = κ * κ ^ (B - 1) := by
        conv_lhs => rw [← hsub, pow_succ']
      refine le_of_eq ?_
      rw [hpow]
      field_simp [h1γ.ne', hκ.1.ne']
      simp
    · have hϑ_lt1 : ϑ < 1 := hlt.trans hκ.2
      have h1 : 1 - ϑ ^ B = (1 - ϑ) * ∑ l ∈ Finset.range B, ϑ ^ l := by
        rw [mul_comm, geom_sum_mul_neg]
      have hgeom : (1 - ϑ) / (1 - ϑ ^ B) ≤ 1 := by
        rw [div_le_one (sub_pos.mpr (pow_lt_one₀ hϑ0 hϑ_lt1 hB.ne')), h1]
        exact le_mul_of_one_le_right (sub_pos.mpr hϑ_lt1).le hge1
      have hκϑ_pos : 0 < κ - ϑ := sub_pos.mpr hlt
      have hsum_id : ∑ t : Fin B, ϑ ^ (B - 1 - t.1) * κ ^ t.1 = (κ ^ B - ϑ ^ B) / (κ - ϑ) := by
        rw [Fin.sum_univ_eq_sum_range (fun i ↦ ϑ ^ (B - 1 - i) * κ ^ i)]
        exact eq_div_of_mul_eq hκϑ_pos.ne' ((mul_comm _ _).trans (sum_geom_diff κ ϑ B hB))
      have hden_eq : (∑ l ∈ Finset.range B, ϑ ^ l)⁻¹ = (1 - ϑ) / (1 - ϑ ^ B) := by
        rw [eq_div_iff (sub_pos.mpr (pow_lt_one₀ hϑ0 hϑ_lt1 hB.ne')).ne',
          inv_mul_eq_iff_eq_mul₀ hsum_pos.ne']
        linarith [h1]
      calc (1 - γ)⁻¹ * (∑ t : Fin B, avgWeight B ϑ t * (m * κ ^ t.1))
          = m / (1 - γ) * ((1 - ϑ) / (1 - ϑ ^ B)) * ((κ ^ B - ϑ ^ B) / (κ - ϑ)) := by
            have hmul : (1 - γ)⁻¹ * (∑ t : Fin B, avgWeight B ϑ t * (m * κ ^ t.1)) =
                (1 - γ)⁻¹ * m * (∑ l ∈ Finset.range B, ϑ ^ l)⁻¹ *
                  ∑ t : Fin B, ϑ ^ (B - 1 - t.1) * κ ^ t.1 := by
              simp only [avgWeight_def, div_eq_mul_inv, Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ ↦ by ring
            rw [hmul, hden_eq, hsum_id]
            ring
        _ ≤ m / (1 - γ) * 1 * (κ ^ B / (κ - ϑ)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hgeom (div_nonneg hm.le h1γ.le))
              (div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hϑ0 B)) hκϑ_pos.le)
              (div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hϑ0 hlt.le B)) hκϑ_pos.le)
              (mul_nonneg (div_nonneg hm.le h1γ.le) zero_le_one)
        _ = m / ((1 - γ) * (κ - ϑ)) * κ ^ B := by
            field_simp [h1γ.ne', hκϑ_pos.ne']
  · subst heq
    have hsum_id : ∑ t : Fin B, ϑ ^ (B - 1 - t.1) * ϑ ^ t.1 = (B : ℝ) * ϑ ^ (B - 1) := by
      have hterm : ∀ t : Fin B, ϑ ^ (B - 1 - t.1) * ϑ ^ t.1 = ϑ ^ (B - 1) := by
        intro t
        rw [← pow_add]
        congr 1
        omega
      simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    calc (1 - γ)⁻¹ * (∑ t : Fin B, avgWeight B ϑ t * (m * ϑ ^ t.1))
        = m / (1 - γ) * (∑ l ∈ Finset.range B, ϑ ^ l)⁻¹ *
            (∑ t : Fin B, ϑ ^ (B - 1 - t.1) * ϑ ^ t.1) := by
          simp only [avgWeight_def, div_eq_mul_inv, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ by ring
      _ = m / (1 - γ) * (∑ l ∈ Finset.range B, ϑ ^ l)⁻¹ * ((B : ℝ) * ϑ ^ (B - 1)) := by
          rw [hsum_id]
      _ ≤ m / (1 - γ) * 1 * ((B : ℝ) * ϑ ^ (B - 1)) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hge1) (div_nonneg hm.le h1γ.le))
            (mul_nonneg (Nat.cast_nonneg B) (pow_nonneg hϑ0 _))
      _ = m / (1 - γ) * (B : ℝ) * ϑ ^ (B - 1) := by ring
  · have hκϑ : κ < ϑ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
    have hϑκ_pos : 0 < ϑ - κ := sub_pos.mpr hκϑ
    have h1 : 1 - ϑ ^ B = (1 - ϑ) * ∑ l ∈ Finset.range B, ϑ ^ l := by
      rw [mul_comm, geom_sum_mul_neg]
    have hgeom : (1 - ϑ) / (1 - ϑ ^ B) ≤ 1 := by
      rw [div_le_one (sub_pos.mpr (pow_lt_one₀ hϑ0 hlt1 hB.ne')), h1]
      exact le_mul_of_one_le_right (sub_pos.mpr hlt1).le hge1
    have hsum_id : ∑ t : Fin B, ϑ ^ (B - 1 - t.1) * κ ^ t.1 = (ϑ ^ B - κ ^ B) / (ϑ - κ) := by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ ϑ ^ (B - 1 - i) * κ ^ i)]
      exact eq_div_of_mul_eq hϑκ_pos.ne' ((mul_comm _ _).trans (sum_geom_diff κ ϑ B hB |>
        fun h ↦ by linarith))
    have hden_eq : (∑ l ∈ Finset.range B, ϑ ^ l)⁻¹ = (1 - ϑ) / (1 - ϑ ^ B) := by
      rw [eq_div_iff (sub_pos.mpr (pow_lt_one₀ hϑ0 hlt1 hB.ne')).ne',
        inv_mul_eq_iff_eq_mul₀ hsum_pos.ne']
      linarith [h1]
    calc (1 - γ)⁻¹ * (∑ t : Fin B, avgWeight B ϑ t * (m * κ ^ t.1))
        = m / (1 - γ) * ((1 - ϑ) / (1 - ϑ ^ B)) * ((ϑ ^ B - κ ^ B) / (ϑ - κ)) := by
          have hmul : (1 - γ)⁻¹ * (∑ t : Fin B, avgWeight B ϑ t * (m * κ ^ t.1)) =
              m / (1 - γ) * (∑ l ∈ Finset.range B, ϑ ^ l)⁻¹ *
                ∑ t : Fin B, ϑ ^ (B - 1 - t.1) * κ ^ t.1 := by
            simp only [avgWeight_def, div_eq_mul_inv, Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ ↦ by ring
          rw [hmul, hden_eq, hsum_id]
      _ ≤ m / (1 - γ) * 1 * (ϑ ^ B / (ϑ - κ)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hgeom (div_nonneg hm.le h1γ.le))
            (div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hκ.1.le B)) hϑκ_pos.le)
            (div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hκ.1.le hκϑ.le B)) hϑκ_pos.le)
            (mul_nonneg (div_nonneg hm.le h1γ.le) zero_le_one)
      _ = m / ((1 - γ) * (ϑ - κ)) * ϑ ^ B := by
          field_simp [h1γ.ne', hϑκ_pos.ne']
  · have hϑ_eq_one : ϑ = 1 := le_antisymm hϑ1 (not_lt.mp hlt1)
    subst hϑ_eq_one
    have hsum_le : ∑ t : Fin B, κ ^ t.1 ≤ (1 - κ)⁻¹ := by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ κ ^ i)]
      exact sum_range_pow_le_inv_one_sub hκ.1.le hκ.2 B
    calc (1 - γ)⁻¹ * (∑ t : Fin B, avgWeight B 1 t * (m * κ ^ t.1))
        = m / ((B : ℝ) * (1 - γ)) * ∑ t : Fin B, κ ^ t.1 := by
          simp_rw [avgWeight_one]
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          field_simp [hBpos.ne', h1γ.ne']
      _ ≤ m / ((B : ℝ) * (1 - γ)) * (1 - κ)⁻¹ := by
          refine mul_le_mul_of_nonneg_left hsum_le ?_
          exact div_nonneg hm.le (mul_nonneg (Nat.cast_nonneg B) h1γ.le)
      _ = m / ((B : ℝ) * (1 - γ) * (1 - κ)) := by
          field_simp [hBpos.ne', h1γ.ne', h1κ.ne']

private lemma row_sum_pow_of_isStochasticMatrix {S' : Type*} [Fintype S'] [DecidableEq S']
    {P : Matrix S' S' ℝ} (hP : IsStochasticMatrix P) (t : ℕ) (s₀ : S') :
    ∑ s : S', (P ^ t) s₀ s = 1 := by
  induction t generalizing s₀ with
  | zero => simp [pow_zero, Matrix.one_apply]
  | succ t ih =>
    have hmul : ∀ j, (P ^ (t + 1)) s₀ j = ∑ x : S', P s₀ x * (P ^ t) x j := by
      intro j
      rw [pow_succ']
      rfl
    simp_rw [hmul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ih, mul_one, hP.row_sum]

omit [Nonempty S] [Nonempty A] [DecidableEq S] [DecidableEq A] in
private lemma bellmanQOp_sub_Q_abs_le (M : FiniteMDP S A) (π : S → PMF A) {Q : S × A → ℝ}
    (hQ : ∀ sa, Q sa ∈ Set.Icc 0 (1 - M.γ)⁻¹) (sa : S × A) :
    |bellmanQOp M π Q sa - Q sa| ≤ (1 - M.γ)⁻¹ := by
  have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.gamma_lt_one
  have hbell : bellmanQOp M π Q sa ∈ Set.Icc 0 (1 - M.γ)⁻¹ := by
    have hsum_nn : 0 ≤ ∑ s' : S, (M.P sa.1 sa.2 s').toReal *
        ∑ a' : A, (π s' a').toReal * Q (s', a') :=
      Finset.sum_nonneg fun s' _ ↦ mul_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun a' _ ↦ mul_nonneg ENNReal.toReal_nonneg (hQ _).1)
    have hsum_le : ∑ s' : S, (M.P sa.1 sa.2 s').toReal *
        ∑ a' : A, (π s' a').toReal * Q (s', a') ≤ (1 - M.γ)⁻¹ := by
      calc ∑ s' : S, (M.P sa.1 sa.2 s').toReal *
            ∑ a' : A, (π s' a').toReal * Q (s', a')
          ≤ ∑ s' : S, (M.P sa.1 sa.2 s').toReal * (1 - M.γ)⁻¹ := by
            refine Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left ?_
              ENNReal.toReal_nonneg
            calc ∑ a' : A, (π s' a').toReal * Q (s', a')
                ≤ ∑ a' : A, (π s' a').toReal * (1 - M.γ)⁻¹ :=
                  Finset.sum_le_sum fun a' _ ↦
                    mul_le_mul_of_nonneg_left (hQ _).2 ENNReal.toReal_nonneg
              _ = (1 - M.γ)⁻¹ := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
        _ = (1 - M.γ)⁻¹ := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    rw [bellmanQOp_apply]
    constructor
    · exact add_nonneg (M.r_nonneg _ _) (mul_nonneg M.gamma_nonneg hsum_nn)
    · calc M.r sa.1 sa.2 + M.γ * ∑ s' : S, (M.P sa.1 sa.2 s').toReal *
            ∑ a' : A, (π s' a').toReal * Q (s', a')
          ≤ 1 + M.γ * (1 - M.γ)⁻¹ :=
            add_le_add (M.r_le_one _ _) (mul_le_mul_of_nonneg_left hsum_le M.gamma_nonneg)
        _ = (1 - M.γ)⁻¹ := by field_simp [h1γ.ne']; ring
  rw [abs_le]
  constructor <;> linarith [hbell.1, hbell.2, (hQ sa).1, (hQ sa).2]

omit [Fintype S] [Nonempty S] [Nonempty A] in
private lemma expectedTDError_abs_le (M : FiniteMDP S A) (π_next : S → PMF A)
    {Q : S × A → ℝ} (hQ : ∀ sa, Q sa ∈ Set.Icc 0 (1 - M.γ)⁻¹)
    (step : S × A × S) (sa : S × A) :
    |expectedTDError M π_next Q step sa| ≤ (1 - M.γ)⁻¹ := by
  have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.gamma_lt_one
  rw [expectedTDError_def]
  split_ifs
  · have hsum_nn : 0 ≤ ∑ a' : A, (π_next step.2.2 a').toReal * Q (step.2.2, a') :=
      Finset.sum_nonneg fun a' _ ↦ mul_nonneg ENNReal.toReal_nonneg (hQ _).1
    have hsum_le : ∑ a' : A, (π_next step.2.2 a').toReal * Q (step.2.2, a') ≤ (1 - M.γ)⁻¹ := by
      calc ∑ a' : A, (π_next step.2.2 a').toReal * Q (step.2.2, a')
          ≤ ∑ a' : A, (π_next step.2.2 a').toReal * (1 - M.γ)⁻¹ :=
            Finset.sum_le_sum fun a' _ ↦ mul_le_mul_of_nonneg_left (hQ _).2 ENNReal.toReal_nonneg
        _ = (1 - M.γ)⁻¹ := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    have hy0 : 0 ≤ M.r step.1 step.2.1 +
        M.γ * (∑ a' : A, (π_next step.2.2 a').toReal * Q (step.2.2, a')) :=
      add_nonneg (M.r_nonneg _ _) (mul_nonneg M.gamma_nonneg hsum_nn)
    have hy1 : M.r step.1 step.2.1 +
        M.γ * (∑ a' : A, (π_next step.2.2 a').toReal * Q (step.2.2, a')) ≤ (1 - M.γ)⁻¹ := by
      calc M.r step.1 step.2.1 +
            M.γ * (∑ a' : A, (π_next step.2.2 a').toReal * Q (step.2.2, a'))
          ≤ 1 + M.γ * (1 - M.γ)⁻¹ :=
            add_le_add (M.r_le_one _ _) (mul_le_mul_of_nonneg_left hsum_le M.gamma_nonneg)
        _ = (1 - M.γ)⁻¹ := by field_simp [h1γ.ne']; ring
    rw [abs_le]
    constructor <;> linarith [hy0, hy1, (hQ (step.1, step.2.1)).1, (hQ (step.1, step.2.1)).2]
  · simpa using inv_nonneg.mpr h1γ.le

omit [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] in
private lemma approxTDError_abs_le (M : FiniteMDP S A) {Q : S × A → ℝ}
    (hQ : ∀ sa, Q sa ∈ Set.Icc 0 (1 - M.γ)⁻¹) (step : S × A × S × A × S) (sa : S × A) :
    |approxTDError M Q step sa| ≤ (1 - M.γ)⁻¹ := by
  have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.gamma_lt_one
  rw [approxTDError_def]
  split_ifs
  · have hy0 : 0 ≤ M.r step.1 step.2.1 + M.γ * Q (step.2.2.1, step.2.2.2.1) :=
      add_nonneg (M.r_nonneg _ _) (mul_nonneg M.gamma_nonneg (hQ _).1)
    have hy1 : M.r step.1 step.2.1 + M.γ * Q (step.2.2.1, step.2.2.2.1) ≤ (1 - M.γ)⁻¹ := by
      calc M.r step.1 step.2.1 + M.γ * Q (step.2.2.1, step.2.2.2.1)
          ≤ 1 + M.γ * (1 - M.γ)⁻¹ :=
            add_le_add (M.r_le_one _ _) (mul_le_mul_of_nonneg_left (hQ _).2 M.gamma_nonneg)
        _ = (1 - M.γ)⁻¹ := by field_simp [h1γ.ne']; ring
    rw [abs_le]
    constructor <;> linarith [hy0, hy1, (hQ (step.1, step.2.1)).1, (hQ (step.1, step.2.1)).2]
  · simpa using inv_nonneg.mpr h1γ.le

omit [Nonempty A] in
/-- **Expected TD-PMD conditional noise bound**:
given $(s_0, Q, \pi_{\text{next}})$, the expected noise norm satisfies
$\|\mathbb{E}[\bar\omega_k \mid \mathcal{G}_k]\|_\infty \le \Psi(B, \vartheta, m_b, \kappa_b)$. -/
theorem expectedStochNoise_conditional_norm_le (M : FiniteMDP S A) {πb : S → PMF A}
    (hErg : (stateTransitionMatrix M πb).IsPrimitive)
    {m κ : ℝ} (hm : 0 < m) (hκ : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hmix : ∀ s : S, ∀ t : ℕ,
      tvDistVec (((stateTransitionMatrix M πb) ^ t) s) (stationaryStateDist M πb hErg) ≤ m * κ ^ t)
    {B : ℕ} (hB : 0 < B) {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1)
    (π_next : S → PMF A) {Q : S × A → ℝ} (hQ : ∀ sa, Q sa ∈ Set.Icc 0 (1 - M.γ)⁻¹)
    (s₀ : S) :
    ‖fun sa ↦ expVal (expectedRollout M πb s₀ B) (fun r ↦
      expectedStochNoise M (behaviorStateActionDist M πb hErg) π_next Q
        (avgWeight B ϑ) r.1 sa)‖ ≤ errorControlPsi M.γ B ϑ m κ := by
  have hψ_nn : 0 ≤ errorControlPsi M.γ B ϑ m κ :=
    errorControlPsi_nonneg M.gamma_lt_one B hϑ0 hm hκ
  rw [pi_norm_le_iff_of_nonneg hψ_nn]
  intro sa
  rw [Real.norm_eq_abs]
  have hexp_noise : expVal (expectedRollout M πb s₀ B) (fun r ↦
      expectedStochNoise M (behaviorStateActionDist M πb hErg) π_next Q
        (avgWeight B ϑ) r.1 sa) =
      ∑ t : Fin B, avgWeight B ϑ t *
        ((((stateTransitionMatrix M πb) ^ t.1) s₀ sa.1 -
          stationaryStateDist M πb hErg sa.1) *
          (πb sa.1 sa.2).toReal * (bellmanQOp M π_next Q sa - Q sa)) := by
    simp only [expectedStochNoise]
    rw [expVal_sub (finite_support_of_finite _), expVal_const (finite_support_of_finite _),
      expVal_sum (finite_support_of_finite _)]
    have hconst_split : weightedBellmanOp M (behaviorStateActionDist M πb hErg) 1 π_next Q sa -
        Q sa = ∑ t : Fin B, avgWeight B ϑ t * (behaviorStateActionDist M πb hErg sa *
          (bellmanQOp M π_next Q sa - Q sa)) := by
      rw [← Finset.sum_mul, sum_avgWeight_eq_one hB hϑ0, one_mul, weightedBellmanOp_apply, one_mul]
      ring
    rw [hconst_split, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [expVal_mul_left (finite_support_of_finite _)]
    have htd := expVal_expectedRollout_tdError M πb π_next Q s₀ sa B t
    change expVal (expectedRollout M πb s₀ B) (fun r ↦ expectedTDError M π_next Q (r.1 t) sa) = _
      at htd
    rw [htd, behaviorStateActionDist_apply]
    ring
  have hbell_le : |bellmanQOp M π_next Q sa - Q sa| ≤ (1 - M.γ)⁻¹ :=
    bellmanQOp_sub_Q_abs_le M π_next hQ sa
  have hP := isStochasticMatrix_stateTransitionMatrix M πb
  have hν := isProbDist_stationaryStateDist M πb hErg
  rw [hexp_noise]
  calc |∑ t : Fin B, avgWeight B ϑ t *
          ((((stateTransitionMatrix M πb) ^ t.1) s₀ sa.1 -
            stationaryStateDist M πb hErg sa.1) *
            (πb sa.1 sa.2).toReal * (bellmanQOp M π_next Q sa - Q sa))|
      ≤ ∑ t : Fin B, |avgWeight B ϑ t *
          ((((stateTransitionMatrix M πb) ^ t.1) s₀ sa.1 -
            stationaryStateDist M πb hErg sa.1) *
            (πb sa.1 sa.2).toReal * (bellmanQOp M π_next Q sa - Q sa))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t : Fin B, avgWeight B ϑ t * ((m * κ ^ t.1) * 1 * (1 - M.γ)⁻¹) := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (avgWeight_nonneg hϑ0 t),
          abs_of_nonneg ENNReal.toReal_nonneg]
        have heq_sum : ∑ s : S, ((stateTransitionMatrix M πb) ^ t.1) s₀ s =
            ∑ s : S, stationaryStateDist M πb hErg s :=
          (row_sum_pow_of_isStochasticMatrix hP t.1 s₀).trans hν.sum_eq_one.symm
        have htv : |((stateTransitionMatrix M πb) ^ t.1) s₀ sa.1 -
            stationaryStateDist M πb hErg sa.1| ≤ m * κ ^ t.1 :=
          (abs_entry_le_tvDistVec heq_sum sa.1).trans (hmix s₀ t.1)
        have hπb : (πb sa.1 sa.2).toReal ≤ 1 := pmf_toReal_le_one (πb sa.1) sa.2
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul htv hπb ENNReal.toReal_nonneg (mul_nonneg hm.le
            (pow_nonneg hκ.1.le _))) hbell_le (abs_nonneg _)
            (mul_nonneg (mul_nonneg hm.le (pow_nonneg hκ.1.le _)) zero_le_one))
          (avgWeight_nonneg hϑ0 t)
    _ = (1 - M.γ)⁻¹ * ∑ t : Fin B, avgWeight B ϑ t * (m * κ ^ t.1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ by ring
    _ ≤ errorControlPsi M.γ B ϑ m κ :=
        weighted_geom_mixing_le_errorControlPsi M.gamma_lt_one hB hϑ0 hϑ1 hm hκ

omit [Nonempty A] in
/-- **Approximate TD-PMD conditional noise bound** (analog of
`\label{lem:Expected-TD-AC-PMD:error-control}` for Lemma `\label{lem:approximated-Fjk-bound}`). -/
theorem approxStochNoise_conditional_norm_le (M : FiniteMDP S A) (πb : S → PMF A)
    (hErg : ∀ π' : S → PMF A, (compStateTransitionMatrix M πb π').IsPrimitive)
    {m κ : ℝ} (hm : 0 < m) (hκ : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hmix : ∀ π' : S → PMF A, ∀ s : S, ∀ t : ℕ,
      tvDistVec (((compStateTransitionMatrix M πb π') ^ t) s)
        (stationaryCompDist M πb hErg π') ≤ m * κ ^ t)
    {B : ℕ} (hB : 0 < B) {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1)
    (π_next : S → PMF A) {Q : S × A → ℝ} (hQ : ∀ sa, Q sa ∈ Set.Icc 0 (1 - M.γ)⁻¹)
    (s₀ : S) :
    ‖fun sa ↦ expVal (approxRollout M πb π_next s₀ B) (fun r ↦
      approxStochNoise M (compStateActionDist M πb hErg π_next) π_next Q
        (avgWeight B ϑ) r.1 sa)‖ ≤ errorControlPsi M.γ B ϑ m κ := by
  have hψ_nn : 0 ≤ errorControlPsi M.γ B ϑ m κ :=
    errorControlPsi_nonneg M.gamma_lt_one B hϑ0 hm hκ
  rw [pi_norm_le_iff_of_nonneg hψ_nn]
  intro sa
  rw [Real.norm_eq_abs]
  have hexp_noise : expVal (approxRollout M πb π_next s₀ B) (fun r ↦
      approxStochNoise M (compStateActionDist M πb hErg π_next) π_next Q
        (avgWeight B ϑ) r.1 sa) =
      ∑ t : Fin B, avgWeight B ϑ t *
        ((((compStateTransitionMatrix M πb π_next) ^ t.1) s₀ sa.1 -
          stationaryCompDist M πb hErg π_next sa.1) *
          (πb sa.1 sa.2).toReal * (bellmanQOp M π_next Q sa - Q sa)) := by
    simp only [approxStochNoise]
    rw [expVal_sub (finite_support_of_finite _), expVal_const (finite_support_of_finite _),
      expVal_sum (finite_support_of_finite _)]
    have hconst_split : weightedBellmanOp M (compStateActionDist M πb hErg π_next) 1 π_next Q sa -
        Q sa = ∑ t : Fin B, avgWeight B ϑ t * (compStateActionDist M πb hErg π_next sa *
          (bellmanQOp M π_next Q sa - Q sa)) := by
      rw [← Finset.sum_mul, sum_avgWeight_eq_one hB hϑ0, one_mul, weightedBellmanOp_apply, one_mul]
      ring
    rw [hconst_split, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [expVal_mul_left (finite_support_of_finite _)]
    have htd := expVal_approxRollout_tdError M πb π_next Q s₀ sa B t
    change expVal (approxRollout M πb π_next s₀ B) (fun r ↦ approxTDError M Q (r.1 t) sa) = _
      at htd
    rw [htd, compStateActionDist_apply]
    ring
  have hbell_le : |bellmanQOp M π_next Q sa - Q sa| ≤ (1 - M.γ)⁻¹ :=
    bellmanQOp_sub_Q_abs_le M π_next hQ sa
  have hP := isStochasticMatrix_compStateTransitionMatrix M πb π_next
  have hν := isProbDist_stationaryCompDist M πb hErg π_next
  rw [hexp_noise]
  calc |∑ t : Fin B, avgWeight B ϑ t *
          ((((compStateTransitionMatrix M πb π_next) ^ t.1) s₀ sa.1 -
            stationaryCompDist M πb hErg π_next sa.1) *
            (πb sa.1 sa.2).toReal * (bellmanQOp M π_next Q sa - Q sa))|
      ≤ ∑ t : Fin B, |avgWeight B ϑ t *
          ((((compStateTransitionMatrix M πb π_next) ^ t.1) s₀ sa.1 -
            stationaryCompDist M πb hErg π_next sa.1) *
            (πb sa.1 sa.2).toReal * (bellmanQOp M π_next Q sa - Q sa))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t : Fin B, avgWeight B ϑ t * ((m * κ ^ t.1) * 1 * (1 - M.γ)⁻¹) := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (avgWeight_nonneg hϑ0 t),
          abs_of_nonneg ENNReal.toReal_nonneg]
        have heq_sum : ∑ s : S, ((compStateTransitionMatrix M πb π_next) ^ t.1) s₀ s =
            ∑ s : S, stationaryCompDist M πb hErg π_next s :=
          (row_sum_pow_of_isStochasticMatrix hP t.1 s₀).trans hν.sum_eq_one.symm
        have htv : |((compStateTransitionMatrix M πb π_next) ^ t.1) s₀ sa.1 -
            stationaryCompDist M πb hErg π_next sa.1| ≤ m * κ ^ t.1 :=
          (abs_entry_le_tvDistVec heq_sum sa.1).trans (hmix π_next s₀ t.1)
        have hπb : (πb sa.1 sa.2).toReal ≤ 1 := pmf_toReal_le_one (πb sa.1) sa.2
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul htv hπb ENNReal.toReal_nonneg (mul_nonneg hm.le
            (pow_nonneg hκ.1.le _))) hbell_le (abs_nonneg _)
            (mul_nonneg (mul_nonneg hm.le (pow_nonneg hκ.1.le _)) zero_le_one))
          (avgWeight_nonneg hϑ0 t)
    _ = (1 - M.γ)⁻¹ * ∑ t : Fin B, avgWeight B ϑ t * (m * κ ^ t.1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ by ring
    _ ≤ errorControlPsi M.γ B ϑ m κ :=
        weighted_geom_mixing_le_errorControlPsi M.gamma_lt_one hB hϑ0 hϑ1 hm hκ

private lemma sum_symm_split {B : ℕ} (g : Fin B → Fin B → ℝ)
    (hg : ∀ i j : Fin B, g j i = g i j) :
    ∑ i : Fin B, ∑ j : Fin B, g i j =
      ∑ i : Fin B, g i i +
        2 * ∑ i : Fin B, ∑ j ∈ Finset.univ.filter (fun j : Fin B ↦ i.1 < j.1), g i j := by
  have hrow : ∀ i : Fin B, ∑ j : Fin B, g i j =
      g i i + ∑ j ∈ Finset.univ.filter (fun j : Fin B ↦ i.1 < j.1), g i j +
        ∑ j ∈ Finset.univ.filter (fun j : Fin B ↦ j.1 < i.1), g i j := by
    intro i
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin B)) (fun j ↦ i = j)]
    have hdiag : ∑ j ∈ Finset.univ.filter (fun j : Fin B ↦ i = j), g i j = g i i := by
      rw [Finset.sum_eq_single i]
      · intro j hj hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact absurd hj.symm hne
      · intro hi
        simp at hi
    rw [hdiag]
    have hne : ∑ j ∈ Finset.univ.filter (fun j : Fin B ↦ ¬i = j), g i j =
        ∑ j ∈ Finset.univ.filter (fun j : Fin B ↦ i.1 < j.1), g i j +
          ∑ j ∈ Finset.univ.filter (fun j : Fin B ↦ j.1 < i.1), g i j := by
      have hunion : Finset.univ.filter (fun j : Fin B ↦ ¬i = j) =
          Finset.univ.filter (fun j : Fin B ↦ i.1 < j.1) ∪
            Finset.univ.filter (fun j : Fin B ↦ j.1 < i.1) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        omega
      rw [hunion, Finset.sum_union]
      rw [Finset.disjoint_filter]
      intro j _ h1 h2
      omega
    rw [hne, add_assoc]
  have hlower : ∑ i : Fin B, ∑ j ∈ Finset.univ.filter (fun j : Fin B ↦ j.1 < i.1), g i j =
      ∑ i : Fin B, ∑ j ∈ Finset.univ.filter (fun j : Fin B ↦ i.1 < j.1), g i j := by
    have hL : ∑ i : Fin B, ∑ j ∈ Finset.univ.filter (fun j : Fin B ↦ j.1 < i.1), g i j =
        ∑ p ∈ (Finset.univ : Finset (Fin B × Fin B)).filter (fun p ↦ p.2.1 < p.1.1),
          g p.1 p.2 := by
      simp_rw [Finset.sum_filter]
      rw [← Fintype.sum_prod_type']
    have hR : ∑ i : Fin B, ∑ j ∈ Finset.univ.filter (fun j : Fin B ↦ i.1 < j.1), g i j =
        ∑ p ∈ (Finset.univ : Finset (Fin B × Fin B)).filter (fun p ↦ p.1.1 < p.2.1),
          g p.1 p.2 := by
      simp_rw [Finset.sum_filter]
      rw [← Fintype.sum_prod_type']
    rw [hL, hR]
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp' ⊢
      exact hp'
    · intro p₁ _ p₂ _ heq
      exact Prod.ext (Prod.ext_iff.mp heq).2 (Prod.ext_iff.mp heq).1
    · intro p hp'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp'
      exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'⟩, rfl⟩
    · intro p _
      exact hg p.2 p.1
  simp_rw [hrow, Finset.sum_add_distrib, hlower]
  ring

omit [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] [DecidableEq S] [DecidableEq A] in
private lemma expVal_sum_sq_avgWeight_one_le {R : Type*} {p : PMF R} (hp : p.support.Finite)
    {B : ℕ} (hB : 0 < B) {γ m κ : ℝ} (h1γ : 0 < 1 - γ) (hm : 0 < m)
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) {ω : R → Fin B → ℝ}
    (hω_bound : ∀ r t, |ω r t| ≤ 2 * (1 - γ)⁻¹)
    (hcov : ∀ i j : Fin B, i.1 < j.1 →
      expVal p (fun r ↦ ω r i * ω r j) ≤ 2 * (1 - γ)⁻¹ ^ 2 * (m * κ ^ (j.1 - i.1 - 1))) :
    expVal p (fun r ↦ (∑ t : Fin B, (B : ℝ)⁻¹ * ω r t) ^ 2) ≤
      4 * (B : ℝ)⁻¹ * (1 - γ)⁻¹ ^ 2 * (1 + m * (1 - κ)⁻¹) := by
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hsq : ∀ r, (∑ t : Fin B, (B : ℝ)⁻¹ * ω r t) ^ 2 =
      (B : ℝ)⁻¹ ^ 2 * (∑ t : Fin B, ω r t ^ 2 +
        2 * ∑ i : Fin B, ∑ j ∈ Finset.univ.filter (fun j : Fin B ↦ i.1 < j.1), ω r i * ω r j) := by
    intro r
    rw [← Finset.mul_sum, mul_pow, sq (∑ t : Fin B, ω r t), Finset.sum_mul_sum]
    congr 1
    have hsplit := sum_symm_split (fun i j ↦ ω r i * ω r j) (fun i j ↦ mul_comm _ _)
    simp_rw [← sq] at hsplit
    exact hsplit
  simp_rw [hsq]
  rw [expVal_mul_left hp, expVal_add hp, expVal_sum hp, expVal_mul_left hp, expVal_sum hp]
  have hdiag : ∑ t : Fin B, expVal p (fun r ↦ ω r t ^ 2) ≤ (B : ℝ) * (4 * (1 - γ)⁻¹ ^ 2) := by
    calc ∑ t : Fin B, expVal p (fun r ↦ ω r t ^ 2)
        ≤ ∑ _t : Fin B, (4 * (1 - γ)⁻¹ ^ 2) := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          refine (expVal_mono_of_le hp fun r ↦ ?_).trans_eq (expVal_const hp _)
          have hsq_le : ω r t ^ 2 ≤ (2 * (1 - γ)⁻¹) ^ 2 := by
            rw [← sq_abs (ω r t)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hω_bound r t) 2
          linarith
      _ = (B : ℝ) * (4 * (1 - γ)⁻¹ ^ 2) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hoff_term : ∀ i : Fin B,
      expVal p (fun r ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin B ↦ i.1 < j.1), ω r i * ω r j) ≤
        2 * (1 - γ)⁻¹ ^ 2 * m * (1 - κ)⁻¹ := by
    intro i
    rw [expVal_sum hp]
    have hle1 : ∑ j ∈ Finset.univ.filter (fun j : Fin B ↦ i.1 < j.1),
        expVal p (fun r ↦ ω r i * ω r j) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin B ↦ i.1 < j.1),
          2 * (1 - γ)⁻¹ ^ 2 * (m * κ ^ (j.1 - i.1 - 1)) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact hcov i j hj
    have hgeom : ∑ j ∈ Finset.univ.filter (fun j : Fin B ↦ i.1 < j.1), κ ^ (j.1 - i.1 - 1) ≤
        (1 - κ)⁻¹ := by
      let s := Finset.univ.filter (fun j : Fin B ↦ i.1 < j.1)
      let f : Fin B → ℕ := fun j ↦ j.1 - i.1 - 1
      have hinj : Set.InjOn f s := by
        intro j₁ hj₁ j₂ hj₂ heq
        simp only [s, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        exact Fin.ext (by dsimp [f] at heq; omega)
      have hsub : s.image f ⊆ Finset.range B := by
        intro d hd
        rcases Finset.mem_image.mp hd with ⟨j, hj, rfl⟩
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_range, f]
        omega
      calc ∑ j ∈ s, κ ^ f j
          = ∑ d ∈ s.image f, κ ^ d := (Finset.sum_image (fun j₁ hj₁ j₂ hj₂ h ↦ hinj hj₁ hj₂ h)).symm
        _ ≤ ∑ d ∈ Finset.range B, κ ^ d :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ ↦ pow_nonneg hκ.1.le d
        _ ≤ (1 - κ)⁻¹ := sum_range_pow_le_inv_one_sub hκ.1.le hκ.2 B
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin B ↦ i.1 < j.1), expVal p (fun r ↦ ω r i * ω r j)
        ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin B ↦ i.1 < j.1),
            2 * (1 - γ)⁻¹ ^ 2 * (m * κ ^ (j.1 - i.1 - 1)) := hle1
      _ = 2 * (1 - γ)⁻¹ ^ 2 * m *
            ∑ j ∈ Finset.univ.filter (fun j : Fin B ↦ i.1 < j.1), κ ^ (j.1 - i.1 - 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ 2 * (1 - γ)⁻¹ ^ 2 * m * (1 - κ)⁻¹ :=
          mul_le_mul_of_nonneg_left hgeom (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) hm.le)
  have hoff : ∑ i : Fin B, expVal p (fun r ↦
      ∑ j ∈ Finset.univ.filter (fun j : Fin B ↦ i.1 < j.1), ω r i * ω r j) ≤
      (B : ℝ) * (2 * (1 - γ)⁻¹ ^ 2 * m * (1 - κ)⁻¹) := by
    calc ∑ i : Fin B, expVal p (fun r ↦
          ∑ j ∈ Finset.univ.filter (fun j : Fin B ↦ i.1 < j.1), ω r i * ω r j)
        ≤ ∑ _i : Fin B, (2 * (1 - γ)⁻¹ ^ 2 * m * (1 - κ)⁻¹) :=
          Finset.sum_le_sum fun i _ ↦ hoff_term i
      _ = (B : ℝ) * (2 * (1 - γ)⁻¹ ^ 2 * m * (1 - κ)⁻¹) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  calc (B : ℝ)⁻¹ ^ 2 * (∑ t : Fin B, expVal p (fun r ↦ ω r t ^ 2) +
          2 * ∑ i : Fin B, expVal p (fun r ↦
            ∑ j ∈ Finset.univ.filter (fun j : Fin B ↦ i.1 < j.1), ω r i * ω r j))
      ≤ (B : ℝ)⁻¹ ^ 2 * ((B : ℝ) * (4 * (1 - γ)⁻¹ ^ 2) +
          2 * ((B : ℝ) * (2 * (1 - γ)⁻¹ ^ 2 * m * (1 - κ)⁻¹))) :=
        mul_le_mul_of_nonneg_left (add_le_add hdiag (mul_le_mul_of_nonneg_left hoff zero_le_two))
          (sq_nonneg _)
    _ = 4 * (B : ℝ)⁻¹ * (1 - γ)⁻¹ ^ 2 * (1 + m * (1 - κ)⁻¹) := by
        field_simp [hBpos.ne', h1γ.ne']
        ring

omit [Nonempty S] [Nonempty A] [DecidableEq S] [DecidableEq A] in
private lemma expVal_norm_le_sqrt_of_coord_sq {R : Type*} {p : PMF R} (hp : p.support.Finite)
    {B : ℕ} {γ m κ : ℝ} (h1γ : 0 < 1 - γ) (hm : 0 < m) (hκ : κ ∈ Set.Ioo (0 : ℝ) 1)
    (v : R → S × A → ℝ)
    (hcoord : ∀ sa : S × A,
      expVal p (fun r ↦ v r sa ^ 2) ≤ 4 * (B : ℝ)⁻¹ * (1 - γ)⁻¹ ^ 2 * (1 + m * (1 - κ)⁻¹)) :
    expVal p (fun r ↦ ‖v r‖) ≤
      Real.sqrt (4 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (1 - γ)⁻¹ ^ 2 *
        (1 + m * (1 - κ)⁻¹)) * Real.sqrt (B : ℝ)⁻¹ := by
  have hpi : ∀ w : S × A → ℝ, ‖w‖ ^ 2 ≤ ∑ sa : S × A, w sa ^ 2 := by
    intro w
    have hle : ‖w‖ ≤ Real.sqrt (∑ sa : S × A, w sa ^ 2) := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro sa
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun y _ ↦ sq_nonneg (w y))
        (Finset.mem_univ sa))
    calc ‖w‖ ^ 2
        ≤ Real.sqrt (∑ sa : S × A, w sa ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = ∑ sa : S × A, w sa ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun y _ ↦ sq_nonneg (w y))
  have hsq_exp : (expVal p (fun r ↦ ‖v r‖)) ^ 2 ≤
      4 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (1 - γ)⁻¹ ^ 2 *
        (1 + m * (1 - κ)⁻¹) * (B : ℝ)⁻¹ := by
    calc (expVal p (fun r ↦ ‖v r‖)) ^ 2
        ≤ expVal p (fun r ↦ ‖v r‖ ^ 2) := sq_expVal_le_expVal_sq hp _
      _ ≤ expVal p (fun r ↦ ∑ sa : S × A, v r sa ^ 2) := expVal_mono_of_le hp fun r ↦ hpi (v r)
      _ = ∑ sa : S × A, expVal p (fun r ↦ v r sa ^ 2) := expVal_sum hp _ _
      _ ≤ ∑ _sa : S × A, (4 * (B : ℝ)⁻¹ * (1 - γ)⁻¹ ^ 2 * (1 + m * (1 - κ)⁻¹)) :=
          Finset.sum_le_sum fun sa _ ↦ hcoord sa
      _ = 4 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (1 - γ)⁻¹ ^ 2 *
            (1 + m * (1 - κ)⁻¹) * (B : ℝ)⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
          ring
  have hC_nn : 0 ≤ 4 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (1 - γ)⁻¹ ^ 2 *
      (1 + m * (1 - κ)⁻¹) := by
    have h1κ : 0 < 1 - κ := sub_pos.mpr hκ.2
    positivity
  calc expVal p (fun r ↦ ‖v r‖)
      ≤ Real.sqrt (4 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (1 - γ)⁻¹ ^ 2 *
          (1 + m * (1 - κ)⁻¹) * (B : ℝ)⁻¹) := Real.le_sqrt_of_sq_le hsq_exp
    _ = Real.sqrt (4 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (1 - γ)⁻¹ ^ 2 *
          (1 + m * (1 - κ)⁻¹)) * Real.sqrt (B : ℝ)⁻¹ := Real.sqrt_mul hC_nn (B : ℝ)⁻¹

omit [Nonempty A] in
/-- **Expected TD-PMD conditional second-moment / norm noise bound**: with uniform weights $c_t
= B^{-1}$,
$\mathbb{E}[\|\bar\omega_k\|_\infty \mid \mathcal{G}_k] \le
\sqrt{4 |\mathcal{S}||\mathcal{A}| (1-\gamma)^{-2} (1 + m_b (1 - \kappa_b)^{-1})} B^{-1/2}$. -/
theorem expVal_expectedRollout_norm_expectedStochNoise_le (M : FiniteMDP S A) {πb : S → PMF A}
    (hErg : (stateTransitionMatrix M πb).IsPrimitive)
    {m κ : ℝ} (hm : 0 < m) (hκ : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hmix : ∀ s : S, ∀ t : ℕ,
      tvDistVec (((stateTransitionMatrix M πb) ^ t) s) (stationaryStateDist M πb hErg) ≤ m * κ ^ t)
    {B : ℕ} (hB : 0 < B) (π_next : S → PMF A)
    {Q : S × A → ℝ} (hQ : ∀ sa, Q sa ∈ Set.Icc 0 (1 - M.γ)⁻¹) (s₀ : S) :
    expVal (expectedRollout M πb s₀ B) (fun r ↦
      ‖expectedStochNoise M (behaviorStateActionDist M πb hErg) π_next Q
        (avgWeight B 1) r.1‖) ≤
      Real.sqrt (4 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (1 - M.γ)⁻¹ ^ 2 *
        (1 + m * (1 - κ)⁻¹)) * Real.sqrt (B : ℝ)⁻¹ := by
  have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.gamma_lt_one
  have hP := isStochasticMatrix_stateTransitionMatrix M πb
  have hν := isProbDist_stationaryStateDist M πb hErg
  let σ := behaviorStateActionDist M πb hErg
  have hσ_le : ∀ sa, σ sa ≤ 1 := behaviorStateActionDist_le_one M πb hErg
  have hσ_nn : ∀ sa, 0 ≤ σ sa := (isProbDist_behaviorStateActionDist M πb hErg).nonneg
  let p := expectedRollout M πb s₀ B
  have hp : p.support.Finite := finite_support_of_finite p
  refine expVal_norm_le_sqrt_of_coord_sq hp h1γ hm hκ _ fun sa ↦ ?_
  let ω : ((Fin B → S × A × S) × S) → Fin B → ℝ := fun r t ↦
    expectedTDError M π_next Q (r.1 t) sa - (weightedBellmanOp M σ 1 π_next Q sa - Q sa)
  have hω_eq : ∀ r, expectedStochNoise M (behaviorStateActionDist M πb hErg) π_next Q
      (avgWeight B 1) r.1 sa =
      ∑ t : Fin B, (B : ℝ)⁻¹ * ω r t := by
    intro r
    have hBne : (B : ℝ) ≠ 0 := (Nat.cast_pos.mpr hB).ne'
    simp only [expectedStochNoise, ω, avgWeight_one, mul_sub, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hBne, one_mul]
    rfl
  simp_rw [hω_eq]
  have hbell_le : |bellmanQOp M π_next Q sa - Q sa| ≤ (1 - M.γ)⁻¹ :=
    bellmanQOp_sub_Q_abs_le M π_next hQ sa
  have hdrift_le : |weightedBellmanOp M σ 1 π_next Q sa - Q sa| ≤ (1 - M.γ)⁻¹ := by
    rw [weightedBellmanOp_apply, one_mul, add_sub_cancel_left, abs_mul, abs_of_nonneg (hσ_nn sa)]
    calc σ sa * |bellmanQOp M π_next Q sa - Q sa|
        ≤ 1 * (1 - M.γ)⁻¹ := mul_le_mul (hσ_le sa) hbell_le (abs_nonneg _) zero_le_one
      _ = (1 - M.γ)⁻¹ := one_mul _
  have hω_bound : ∀ r t, |ω r t| ≤ 2 * (1 - M.γ)⁻¹ := by
    intro r t
    calc |ω r t|
        ≤ |expectedTDError M π_next Q (r.1 t) sa| +
            |weightedBellmanOp M σ 1 π_next Q sa - Q sa| := abs_sub _ _
      _ ≤ (1 - M.γ)⁻¹ + (1 - M.γ)⁻¹ :=
          add_le_add (expectedTDError_abs_le M π_next hQ _ sa) hdrift_le
      _ = 2 * (1 - M.γ)⁻¹ := by ring
  refine expVal_sum_sq_avgWeight_one_le hp hB h1γ hm hκ hω_bound ?_
  intro i j hij
  let g : (Fin (i.1 + 1) → S × A × S) → ℝ := fun pref ↦
    expectedTDError M π_next Q (pref ⟨i.1, Nat.lt_succ_self i.1⟩) sa -
      (weightedBellmanOp M σ 1 π_next Q sa - Q sa)
  let h : (Fin (B - (i.1 + 1)) → S × A × S) × S → ℝ := fun suf ↦
    expectedTDError M π_next Q (suf.1 ⟨j.1 - (i.1 + 1), by omega⟩) sa -
      (weightedBellmanOp M σ 1 π_next Q sa - Q sa)
  have hsplit_eq : (fun r : (Fin B → S × A × S) × S ↦ ω r i * ω r j) =
      fun r ↦ g (fun q ↦ r.1 ⟨q.1, by omega⟩) *
        h (fun q ↦ r.1 ⟨i.1 + 1 + q.1, by omega⟩, r.2) := by
    ext r
    have hi_eq : (⟨i.1, by omega⟩ : Fin B) = i := by ext; rfl
    have hj_eq : (⟨i.1 + 1 + (j.1 - (i.1 + 1)), by omega⟩ : Fin B) = j := by
      ext; dsimp; omega
    dsimp only [ω, g, h]
    rw [hi_eq, hj_eq]
  rw [show expVal p (fun r ↦ ω r i * ω r j) =
      expVal (expectedRollout M πb s₀ B) (fun r ↦
        g (fun q ↦ r.1 ⟨q.1, by omega⟩) *
          h (fun q ↦ r.1 ⟨i.1 + 1 + q.1, by omega⟩, r.2)) from by rw [hsplit_eq]]
  rw [expVal_expectedRollout_split M πb B s₀ i.1 i.2 g h]
  have hg_bound : ∀ pref, |g pref| ≤ 2 * (1 - M.γ)⁻¹ := by
    intro pref
    calc |g pref|
        ≤ |expectedTDError M π_next Q (pref ⟨i.1, Nat.lt_succ_self i.1⟩) sa| +
            |weightedBellmanOp M σ 1 π_next Q sa - Q sa| := abs_sub _ _
      _ ≤ (1 - M.γ)⁻¹ + (1 - M.γ)⁻¹ :=
          add_le_add (expectedTDError_abs_le M π_next hQ _ sa) hdrift_le
      _ = 2 * (1 - M.γ)⁻¹ := by ring
  have hh_bound : ∀ s_next : S,
      |expVal (expectedRollout M πb s_next (B - (i.1 + 1))) h| ≤
        (1 - M.γ)⁻¹ * (m * κ ^ (j.1 - i.1 - 1)) := by
    intro s_next
    have hexp_h : expVal (expectedRollout M πb s_next (B - (i.1 + 1))) h =
        (((stateTransitionMatrix M πb) ^ (j.1 - (i.1 + 1))) s_next sa.1 -
          stationaryStateDist M πb hErg sa.1) *
          (πb sa.1 sa.2).toReal * (bellmanQOp M π_next Q sa - Q sa) := by
      simp only [h]
      rw [expVal_sub (finite_support_of_finite _), expVal_const (finite_support_of_finite _)]
      have htd := expVal_expectedRollout_tdError M πb π_next Q s_next sa (B - (i.1 + 1))
        ⟨j.1 - (i.1 + 1), by omega⟩
      change expVal (expectedRollout M πb s_next (B - (i.1 + 1)))
        (fun suf ↦ expectedTDError M π_next Q (suf.1 ⟨j.1 - (i.1 + 1), by omega⟩) sa) = _ at htd
      rw [htd, weightedBellmanOp_apply, one_mul, add_sub_cancel_left]
      dsimp only
      rw [show σ sa = stationaryStateDist M πb hErg sa.1 * (πb sa.1 sa.2).toReal from rfl]
      ring
    rw [hexp_h, abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    have heq_sum : ∑ s : S, ((stateTransitionMatrix M πb) ^ (j.1 - (i.1 + 1))) s_next s =
        ∑ s : S, stationaryStateDist M πb hErg s :=
      (row_sum_pow_of_isStochasticMatrix hP _ s_next).trans hν.sum_eq_one.symm
    have htv : |((stateTransitionMatrix M πb) ^ (j.1 - (i.1 + 1))) s_next sa.1 -
        stationaryStateDist M πb hErg sa.1| ≤ m * κ ^ (j.1 - (i.1 + 1)) :=
      (abs_entry_le_tvDistVec heq_sum sa.1).trans (hmix s_next _)
    have hsub_eq : j.1 - (i.1 + 1) = j.1 - i.1 - 1 := by omega
    rw [hsub_eq] at htv
    have hπb : (πb sa.1 sa.2).toReal ≤ 1 := pmf_toReal_le_one (πb sa.1) sa.2
    calc |((stateTransitionMatrix M πb) ^ (j.1 - (i.1 + 1))) s_next sa.1 -
            stationaryStateDist M πb hErg sa.1| *
          (πb sa.1 sa.2).toReal * |bellmanQOp M π_next Q sa - Q sa|
        ≤ (m * κ ^ (j.1 - i.1 - 1)) * 1 * (1 - M.γ)⁻¹ :=
          mul_le_mul (mul_le_mul htv hπb ENNReal.toReal_nonneg (mul_nonneg hm.le
            (pow_nonneg hκ.1.le _))) hbell_le (abs_nonneg _)
            (mul_nonneg (mul_nonneg hm.le (pow_nonneg hκ.1.le _)) zero_le_one)
      _ = (1 - M.γ)⁻¹ * (m * κ ^ (j.1 - i.1 - 1)) := by ring
  refine (expVal_mono_of_le (finite_support_of_finite _) fun pref ↦ ?_).trans_eq
    (expVal_const (finite_support_of_finite _) _)
  calc g pref.1 * expVal (expectedRollout M πb pref.2 (B - (i.1 + 1))) h
      ≤ |g pref.1 * expVal (expectedRollout M πb pref.2 (B - (i.1 + 1))) h| := le_abs_self _
    _ = |g pref.1| * |expVal (expectedRollout M πb pref.2 (B - (i.1 + 1))) h| := abs_mul _ _
    _ ≤ (2 * (1 - M.γ)⁻¹) * ((1 - M.γ)⁻¹ * (m * κ ^ (j.1 - i.1 - 1))) :=
        mul_le_mul (hg_bound pref.1) (hh_bound pref.2) (abs_nonneg _)
          (mul_nonneg zero_le_two (inv_nonneg.mpr h1γ.le))
    _ = 2 * (1 - M.γ)⁻¹ ^ 2 * (m * κ ^ (j.1 - i.1 - 1)) := by ring

/-- **Expected TD-PMD trace-level noise bound**.
-/
theorem expVal_norm_expectedStochNoise_le (M : FiniteMDP S A) (mir : MirrorMap A)
    {πb : S → PMF A} (π₀ : S → PMF A) (s₀ : S) (α η : ℕ → ℝ) (B : ℕ → ℕ)
    (hErg : (stateTransitionMatrix M πb).IsPrimitive)
    {m κ : ℝ} (hm : 0 < m) (hκ : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hmix : ∀ s : S, ∀ t : ℕ,
      tvDistVec (((stateTransitionMatrix M πb) ^ t) s) (stationaryStateDist M πb hErg) ≤ m * κ ^ t)
    (hα : ∀ k, α k ∈ Set.Icc 0 1) (hB : ∀ k, 0 < B k) (k : ℕ) :
    expVal (expectedTracePMF M mir πb π₀ s₀ α η B (fun j ↦ avgWeight (B j) 1) (k + 1))
      (fun t ↦ match t with
        | .step prev traj _ =>
          let Qk := expectedQ M mir π₀ s₀ α η B (fun j ↦ avgWeight (B j) 1) prev
          let πk1 := policyMirrorStep mir (η k) Qk
            (expectedPi M mir π₀ s₀ α η B (fun j ↦ avgWeight (B j) 1) prev)
          ‖expectedStochNoise M (behaviorStateActionDist M πb hErg) πk1 Qk
            (avgWeight (B k) 1) traj‖) ≤
      Real.sqrt (4 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (1 - M.γ)⁻¹ ^ 2 *
        (1 + m * (1 - κ)⁻¹)) * Real.sqrt (B k : ℝ)⁻¹ := by
  let c := fun j ↦ avgWeight (B j) 1
  have htr := finite_support_expectedTracePMF M mir πb π₀ s₀ α η B c k
  have hc0 : ∀ j t, 0 ≤ c j t := fun j t ↦ avgWeight_nonneg zero_le_one t
  have hc1 : ∀ j, ∑ t : Fin (B j), c j t = 1 := fun j ↦ sum_avgWeight_eq_one (hB j) zero_le_one
  rw [expectedTracePMF_succ, expVal_bind htr (fun prev _ ↦
    finite_support_bind (finite_support_of_finite _) fun _ _ ↦ finite_support_pure _)]
  refine (expVal_mono_of_le htr fun prev ↦ ?_).trans_eq (expVal_const htr _)
  rw [expVal_bind (finite_support_of_finite _) (fun _ _ ↦ finite_support_pure _)]
  simp only [expVal_pure]
  have hQk := expectedTrace_Q_mem_Icc M mir π₀ s₀ α η B c hα hc0 hc1 prev
  exact expVal_expectedRollout_norm_expectedStochNoise_le M hErg hm hκ hmix (hB k) _ hQk _

omit [Nonempty A] in
/-- **Approximate TD-PMD conditional second-moment / norm noise bound**. -/
theorem expVal_approxRollout_norm_approxStochNoise_le (M : FiniteMDP S A) (πb : S → PMF A)
    (hErg : ∀ π' : S → PMF A, (compStateTransitionMatrix M πb π').IsPrimitive)
    {m κ : ℝ} (hm : 0 < m) (hκ : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hmix : ∀ π' : S → PMF A, ∀ s : S, ∀ t : ℕ,
      tvDistVec (((compStateTransitionMatrix M πb π') ^ t) s)
        (stationaryCompDist M πb hErg π') ≤ m * κ ^ t)
    {B : ℕ} (hB : 0 < B) (π_next : S → PMF A)
    {Q : S × A → ℝ} (hQ : ∀ sa, Q sa ∈ Set.Icc 0 (1 - M.γ)⁻¹) (s₀ : S) :
    expVal (approxRollout M πb π_next s₀ B) (fun r ↦
      ‖approxStochNoise M (compStateActionDist M πb hErg π_next) π_next Q
        (avgWeight B 1) r.1‖) ≤
      Real.sqrt (4 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (1 - M.γ)⁻¹ ^ 2 *
        (1 + m * (1 - κ)⁻¹)) * Real.sqrt (B : ℝ)⁻¹ := by
  have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.gamma_lt_one
  have hP := isStochasticMatrix_compStateTransitionMatrix M πb π_next
  have hν := isProbDist_stationaryCompDist M πb hErg π_next
  let σ := compStateActionDist M πb hErg π_next
  have hσ_le : ∀ sa, σ sa ≤ 1 := compStateActionDist_le_one M πb hErg π_next
  have hσ_nn : ∀ sa, 0 ≤ σ sa := (isProbDist_compStateActionDist M πb hErg π_next).nonneg
  let p := approxRollout M πb π_next s₀ B
  have hp : p.support.Finite := finite_support_of_finite p
  refine expVal_norm_le_sqrt_of_coord_sq hp h1γ hm hκ _ fun sa ↦ ?_
  let ω : ((Fin B → S × A × S × A × S) × S) → Fin B → ℝ := fun r t ↦
    approxTDError M Q (r.1 t) sa - (weightedBellmanOp M σ 1 π_next Q sa - Q sa)
  have hω_eq : ∀ r, approxStochNoise M (compStateActionDist M πb hErg π_next) π_next Q
      (avgWeight B 1) r.1 sa =
      ∑ t : Fin B, (B : ℝ)⁻¹ * ω r t := by
    intro r
    have hBne : (B : ℝ) ≠ 0 := (Nat.cast_pos.mpr hB).ne'
    simp only [approxStochNoise, ω, avgWeight_one, mul_sub, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hBne, one_mul]
    rfl
  simp_rw [hω_eq]
  have hbell_le : |bellmanQOp M π_next Q sa - Q sa| ≤ (1 - M.γ)⁻¹ :=
    bellmanQOp_sub_Q_abs_le M π_next hQ sa
  have hdrift_le : |weightedBellmanOp M σ 1 π_next Q sa - Q sa| ≤ (1 - M.γ)⁻¹ := by
    rw [weightedBellmanOp_apply, one_mul, add_sub_cancel_left, abs_mul, abs_of_nonneg (hσ_nn sa)]
    calc σ sa * |bellmanQOp M π_next Q sa - Q sa|
        ≤ 1 * (1 - M.γ)⁻¹ := mul_le_mul (hσ_le sa) hbell_le (abs_nonneg _) zero_le_one
      _ = (1 - M.γ)⁻¹ := one_mul _
  have hω_bound : ∀ r t, |ω r t| ≤ 2 * (1 - M.γ)⁻¹ := by
    intro r t
    calc |ω r t|
        ≤ |approxTDError M Q (r.1 t) sa| +
            |weightedBellmanOp M σ 1 π_next Q sa - Q sa| := abs_sub _ _
      _ ≤ (1 - M.γ)⁻¹ + (1 - M.γ)⁻¹ := add_le_add (approxTDError_abs_le M hQ _ sa) hdrift_le
      _ = 2 * (1 - M.γ)⁻¹ := by ring
  refine expVal_sum_sq_avgWeight_one_le hp hB h1γ hm hκ hω_bound ?_
  intro i j hij
  let g : (Fin (i.1 + 1) → S × A × S × A × S) → ℝ := fun pref ↦
    approxTDError M Q (pref ⟨i.1, Nat.lt_succ_self i.1⟩) sa -
      (weightedBellmanOp M σ 1 π_next Q sa - Q sa)
  let h : (Fin (B - (i.1 + 1)) → S × A × S × A × S) × S → ℝ := fun suf ↦
    approxTDError M Q (suf.1 ⟨j.1 - (i.1 + 1), by omega⟩) sa -
      (weightedBellmanOp M σ 1 π_next Q sa - Q sa)
  have hsplit_eq : (fun r : (Fin B → S × A × S × A × S) × S ↦ ω r i * ω r j) =
      fun r ↦ g (fun q ↦ r.1 ⟨q.1, by omega⟩) *
        h (fun q ↦ r.1 ⟨i.1 + 1 + q.1, by omega⟩, r.2) := by
    ext r
    have hi_eq : (⟨i.1, by omega⟩ : Fin B) = i := by ext; rfl
    have hj_eq : (⟨i.1 + 1 + (j.1 - (i.1 + 1)), by omega⟩ : Fin B) = j := by
      ext; dsimp; omega
    dsimp only [ω, g, h]
    rw [hi_eq, hj_eq]
  rw [show expVal p (fun r ↦ ω r i * ω r j) =
      expVal (approxRollout M πb π_next s₀ B) (fun r ↦
        g (fun q ↦ r.1 ⟨q.1, by omega⟩) *
          h (fun q ↦ r.1 ⟨i.1 + 1 + q.1, by omega⟩, r.2)) from by rw [hsplit_eq]]
  rw [expVal_approxRollout_split M πb π_next B s₀ i.1 i.2 g h]
  have hg_bound : ∀ pref, |g pref| ≤ 2 * (1 - M.γ)⁻¹ := by
    intro pref
    calc |g pref|
        ≤ |approxTDError M Q (pref ⟨i.1, Nat.lt_succ_self i.1⟩) sa| +
            |weightedBellmanOp M σ 1 π_next Q sa - Q sa| := abs_sub _ _
      _ ≤ (1 - M.γ)⁻¹ + (1 - M.γ)⁻¹ := add_le_add (approxTDError_abs_le M hQ _ sa) hdrift_le
      _ = 2 * (1 - M.γ)⁻¹ := by ring
  have hh_bound : ∀ s_next : S,
      |expVal (approxRollout M πb π_next s_next (B - (i.1 + 1))) h| ≤
        (1 - M.γ)⁻¹ * (m * κ ^ (j.1 - i.1 - 1)) := by
    intro s_next
    have hexp_h : expVal (approxRollout M πb π_next s_next (B - (i.1 + 1))) h =
        (((compStateTransitionMatrix M πb π_next) ^ (j.1 - (i.1 + 1))) s_next sa.1 -
          stationaryCompDist M πb hErg π_next sa.1) *
          (πb sa.1 sa.2).toReal * (bellmanQOp M π_next Q sa - Q sa) := by
      simp only [h]
      rw [expVal_sub (finite_support_of_finite _), expVal_const (finite_support_of_finite _)]
      have htd := expVal_approxRollout_tdError M πb π_next Q s_next sa (B - (i.1 + 1))
        ⟨j.1 - (i.1 + 1), by omega⟩
      change expVal (approxRollout M πb π_next s_next (B - (i.1 + 1)))
        (fun suf ↦ approxTDError M Q (suf.1 ⟨j.1 - (i.1 + 1), by omega⟩) sa) = _ at htd
      rw [htd, weightedBellmanOp_apply, one_mul, add_sub_cancel_left]
      dsimp only
      rw [show σ sa = stationaryCompDist M πb hErg π_next sa.1 * (πb sa.1 sa.2).toReal from rfl]
      ring
    rw [hexp_h, abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    have heq_sum : ∑ s : S, ((compStateTransitionMatrix M πb π_next) ^ (j.1 - (i.1 + 1))) s_next s =
        ∑ s : S, stationaryCompDist M πb hErg π_next s :=
      (row_sum_pow_of_isStochasticMatrix hP _ s_next).trans hν.sum_eq_one.symm
    have htv : |((compStateTransitionMatrix M πb π_next) ^ (j.1 - (i.1 + 1))) s_next sa.1 -
        stationaryCompDist M πb hErg π_next sa.1| ≤ m * κ ^ (j.1 - (i.1 + 1)) :=
      (abs_entry_le_tvDistVec heq_sum sa.1).trans (hmix π_next s_next _)
    have hsub_eq : j.1 - (i.1 + 1) = j.1 - i.1 - 1 := by omega
    rw [hsub_eq] at htv
    have hπb : (πb sa.1 sa.2).toReal ≤ 1 := pmf_toReal_le_one (πb sa.1) sa.2
    calc |((compStateTransitionMatrix M πb π_next) ^ (j.1 - (i.1 + 1))) s_next sa.1 -
            stationaryCompDist M πb hErg π_next sa.1| *
          (πb sa.1 sa.2).toReal * |bellmanQOp M π_next Q sa - Q sa|
        ≤ (m * κ ^ (j.1 - i.1 - 1)) * 1 * (1 - M.γ)⁻¹ :=
          mul_le_mul (mul_le_mul htv hπb ENNReal.toReal_nonneg (mul_nonneg hm.le
            (pow_nonneg hκ.1.le _))) hbell_le (abs_nonneg _)
            (mul_nonneg (mul_nonneg hm.le (pow_nonneg hκ.1.le _)) zero_le_one)
      _ = (1 - M.γ)⁻¹ * (m * κ ^ (j.1 - i.1 - 1)) := by ring
  refine (expVal_mono_of_le (finite_support_of_finite _) fun pref ↦ ?_).trans_eq
    (expVal_const (finite_support_of_finite _) _)
  calc g pref.1 * expVal (approxRollout M πb π_next pref.2 (B - (i.1 + 1))) h
      ≤ |g pref.1 * expVal (approxRollout M πb π_next pref.2 (B - (i.1 + 1))) h| := le_abs_self _
    _ = |g pref.1| * |expVal (approxRollout M πb π_next pref.2 (B - (i.1 + 1))) h| := abs_mul _ _
    _ ≤ (2 * (1 - M.γ)⁻¹) * ((1 - M.γ)⁻¹ * (m * κ ^ (j.1 - i.1 - 1))) :=
        mul_le_mul (hg_bound pref.1) (hh_bound pref.2) (abs_nonneg _)
          (mul_nonneg zero_le_two (inv_nonneg.mpr h1γ.le))
    _ = 2 * (1 - M.γ)⁻¹ ^ 2 * (m * κ ^ (j.1 - i.1 - 1)) := by ring

/-- **Approximate TD-PMD trace-level noise bound**. -/
theorem expVal_norm_approxStochNoise_le (M : FiniteMDP S A) (mir : MirrorMap A)
    (πb π₀ : S → PMF A) (s₀ : S) (α η : ℕ → ℝ) (B : ℕ → ℕ)
    (hErg : ∀ π' : S → PMF A, (compStateTransitionMatrix M πb π').IsPrimitive)
    {m κ : ℝ} (hm : 0 < m) (hκ : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hmix : ∀ π' : S → PMF A, ∀ s : S, ∀ t : ℕ,
      tvDistVec (((compStateTransitionMatrix M πb π') ^ t) s)
        (stationaryCompDist M πb hErg π') ≤ m * κ ^ t)
    (hα : ∀ k, α k ∈ Set.Icc 0 1) (hB : ∀ k, 0 < B k) (k : ℕ) :
    expVal (approxTracePMF M mir πb π₀ s₀ α η B (fun j ↦ avgWeight (B j) 1) (k + 1))
      (fun t ↦ match t with
        | .step prev traj _ =>
          let Qk := approxQ M mir π₀ s₀ α η B (fun j ↦ avgWeight (B j) 1) prev
          let πk1 := policyMirrorStep mir (η k) Qk
            (approxPi M mir π₀ s₀ α η B (fun j ↦ avgWeight (B j) 1) prev)
          ‖approxStochNoise M (compStateActionDist M πb hErg πk1) πk1 Qk
            (avgWeight (B k) 1) traj‖) ≤
      Real.sqrt (4 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (1 - M.γ)⁻¹ ^ 2 *
        (1 + m * (1 - κ)⁻¹)) * Real.sqrt (B k : ℝ)⁻¹ := by
  let c := fun j ↦ avgWeight (B j) 1
  have htr := finite_support_approxTracePMF M mir πb π₀ s₀ α η B c k
  have hc0 : ∀ j t, 0 ≤ c j t := fun j t ↦ avgWeight_nonneg zero_le_one t
  have hc1 : ∀ j, ∑ t : Fin (B j), c j t = 1 := fun j ↦ sum_avgWeight_eq_one (hB j) zero_le_one
  rw [approxTracePMF_succ, expVal_bind htr (fun prev _ ↦
    finite_support_bind (finite_support_of_finite _) fun _ _ ↦ finite_support_pure _)]
  refine (expVal_mono_of_le htr fun prev ↦ ?_).trans_eq (expVal_const htr _)
  rw [expVal_bind (finite_support_of_finite _) (fun _ _ ↦ finite_support_pure _)]
  simp only [expVal_pure]
  have hQk := approxTrace_Q_mem_Icc M mir π₀ s₀ α η B c hα hc0 hc1 prev
  exact expVal_approxRollout_norm_approxStochNoise_le M πb hErg hm hκ hmix (hB k) _ hQk _

end NoiseControl

end Papers.arxiv_2512_24056
