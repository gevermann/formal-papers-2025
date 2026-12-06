module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangshuo Zhou, Zechun Hu, Renming Song,
   "Favorite sites of one-dimensional asymmetric simple random walk", arXiv:2511.02316v1,
   https://arxiv.org/abs/2511.02316. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02316.Preliminaries
public import Papers.arxiv_2511_02316.FavoriteSitesIO
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Thick-Point Bounds, Maximum Local Time Asymptotics, and Lemma 3.3

This module formalizes the upper and lower tail bounds for the maximum local time $\xi(n)$
(Equations (4.1), (4.2a), (4.2), (4.3)), Lemma 2.4 (`lem:2.4`), the thick-point pair count
estimates (Equations (4.4)–(4.6)), and Lemma 3.3 (`lem:4.1`) from Sections 2–3 of Guangshuo Zhou,
Zechun Hu, and Renming Song, *Favorite sites of one-dimensional asymmetric simple random walk*
(`arXiv:2511.02316v1`).

## Main declarations

* `prob_localTime_ge_mul_lambda_log_le`, `prob_localTime_ge_one_add_le`,
  `prob_localTime_ge_two_mul_le`, `prob_maxLocalTime_ge_two_mul_le`,
  `prob_maxLocalTime_ge_one_add_le`: single-site and maximum local time upper tails (Eq. (4.1)).
* `prob_maxLocalTime_lt_le_one_sub_pow`, `prob_maxLocalTime_le_le_one_sub_pow`,
  `eventually_prob_maxLocalTime_le_exp_neg`, `prob_compl_eventD_le`: maximum local time lower tails
  and $(D_n^\epsilon)^c$ bound (Eqs. (4.2a), (4.2), (4.3)).
* `lem_2_4_maxLocalTime_div_log_tendsto_ae`,
  `IsAsymmetricSimpleRandomWalk.lem_2_4_maxLocalTime_div_log_tendsto_ae`: Lemma 2.4 (`lem:2.4`),
  $\lim_{n \to \infty} \xi(n) / \log n = \lambda$ almost surely.
* `iUnion_compl_eventE_subset`, `sum_ge_subset_iUnion_ge`,
  `prob_thickPairCountTwo_pos_le`: thick-point pair count estimates (Eqs. (4.4)–(4.6)).
* `lem_3_3_prob_iUnion_compl_eventD_inter_eventE_le`, `lem_3_3_eventually_eventD_inter_eventE_ae`,
  `lem_3_3_prob_eventually_eventD_inter_eventE_eq_one`: Lemma 3.3 (`lem:4.1`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology TauCeti TauCeti.Probability Asymptotics
open scoped ENNReal NNReal

namespace Papers.arxiv_2511_02316

/-! ### 1. Markov Factorization and Single-Site / Maximum Local Time Upper Tails (Eq. (4.1)) -/

private lemma untopA_coe' (t : ℕ) : (t : WithTop ℕ).untopA = t := rfl
private lemma walkLaw0_eq_walkLaw (p : unitInterval) : walkLaw0 p = walkLaw p 0 := rfl

private theorem walkLaw_inter_shift_const (p : unitInterval) (x : ℤ) (t : ℕ)
    {A B : Set (ℕ → ℤ)} (hA : MeasurableSet[Filtration.piLE t] A) (hB : MeasurableSet B)
    {c : ℝ≥0∞} (hc : ∀ z : ℤ, walkLaw p z B = c) :
    walkLaw p x (A ∩ (shift ℤ)^[t] ⁻¹' B) = walkLaw p x A * c := by
  have hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ ℤ)) (fun _ ↦ (t : WithTop ℕ)) :=
    isStoppingTime_const (Filtration.piLE (X := fun _ : ℕ ↦ ℤ)) t
  have hsm := Measure.markovChainLaw_inter_preimage_stoppedValue_shift_iterate
    (Measure.dirac x) (integerWalk p) hτ (by rwa [IsStoppingTime.measurableSpace_const]) hB
  have hne : {s : ℕ → ℤ | (t : WithTop ℕ) ≠ ⊤} = Set.univ := by ext s; simp
  rw [← walkLaw_def, hne, Set.inter_univ,
    show stoppedValue (fun n ↦ (shift ℤ)^[n]) (fun _ : ℕ → ℤ ↦ (t : WithTop ℕ)) = (shift ℤ)^[t]
      by funext s; exact stoppedValue_of_eq rfl,
    show stoppedValue (fun n (s : ℕ → ℤ) ↦ s n) (fun _ : ℕ → ℤ ↦ (t : WithTop ℕ)) = fun s ↦ s t
      by funext s; exact stoppedValue_of_eq rfl] at hsm
  rw [hsm]; simp_rw [← walkLaw_def, hc]
  rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]

private theorem walkLaw_eq_walkLaw0_of_add_inv (p : unitInterval) {B : Set (ℕ → ℤ)}
    (hBm : MeasurableSet B) (hinv : ∀ (y : ℤ) (w : ℕ → ℤ), (fun k ↦ w k + y) ∈ B ↔ w ∈ B)
    (y : ℤ) : walkLaw p y B = walkLaw0 p B := by
  have hlaw : walkLaw p y = (walkLaw0 p).map (fun w k ↦ w k + y) := by
    simpa only [walkLaw0_eq_walkLaw, zero_add] using (walkLaw_map_add p 0 y).symm
  rw [hlaw, Measure.map_apply (by fun_prop) hBm]; congr 1; ext w; exact hinv y w

private theorem walkLaw_real_le_one' (p : unitInterval) (x : ℤ) (E : Set (ℕ → ℤ)) :
    (walkLaw p x).real E ≤ 1 :=
  (measureReal_mono (Set.subset_univ E) (measure_ne_top _ _)).trans_eq probReal_univ

private theorem measureReal_biUnion_finset_le' {α : Type*} {μ : Measure (ℕ → ℤ)}
    [IsProbabilityMeasure μ] (S : Finset α) (f : α → Set (ℕ → ℤ)) :
    μ.real (⋃ a ∈ (S : Set α), f a) ≤ ∑ a ∈ S, μ.real (f a) := by
  rw [measureReal_def]
  exact (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _)
    (measure_biUnion_finset_le S f)).trans_eq
    (by rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]; rfl)

private theorem tsum_walkLaw0_ne_top_of_summable {p : unitInterval} {E : ℕ → Set (ℕ → ℤ)}
    (hsum : Summable fun n : ℕ ↦ (walkLaw0 p).real (E n)) :
    (∑' n : ℕ, walkLaw0 p (E n)) ≠ ⊤ := by
  have heq : (fun n : ℕ ↦ walkLaw0 p (E n)) = fun n ↦ ENNReal.ofReal ((walkLaw0 p).real (E n)) := by
    funext n; rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum]
  exact ENNReal.ofReal_ne_top

private theorem abs_sub_le_of_unit_steps {s : ℕ → ℤ}
    (hstep : ∀ k : ℕ, s (k + 1) = s k + 1 ∨ s (k + 1) = s k - 1) :
    ∀ m n : ℕ, m ≤ n → |s n - s m| ≤ ((n - m : ℕ) : ℤ) := by
  intro m n hmn; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn; rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    have htri := abs_add_le (s (m + d + 1) - s (m + d)) (s (m + d) - s m)
    have h1 : |s (m + d + 1) - s (m + d)| = 1 := by
      rcases hstep (m + d) with h | h <;> rw [h] <;> norm_num
    rw [show s (m + (d + 1)) - s m = (s (m + d + 1) - s (m + d)) + (s (m + d) - s m) by
      rw [Nat.add_assoc]; ring]
    omega

/-- General single-site local time upper tail (`Hu-Song-Zhou-11-4.tex:400-408`):
for $1 / 2 < p < 1$, $c > 0$, $z \in \mathbb{Z}$, and $n \ge 1$,
$\mathbf{P}(\xi(z, n) \ge c \lambda \log n) \le (2q)^{-1} n^{-c}$. -/
theorem prob_localTime_ge_mul_lambda_log_le {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {c : ℝ} (hc : 0 < c)
    (z : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    (walkLaw0 p).real {s : ℕ → ℤ | c * lambdaParam p * Real.log n ≤ (localTime s z n : ℝ)} ≤
      (2 * qParam p)⁻¹ * (n : ℝ) ^ (-c) := by
  have h2q_pos : 0 < 2 * qParam p := two_mul_qParam_pos hp1
  have h2q_lt : 2 * qParam p < 1 := two_mul_qParam_lt_one hp
  have hlog2q_neg : Real.log (2 * qParam p) < 0 := Real.log_neg h2q_pos h2q_lt
  have hlam_pos : 0 < lambdaParam p := lambdaParam_pos hp hp1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp only [Nat.cast_one, Real.log_one, mul_zero, Real.one_rpow, mul_one]
    exact (walkLaw_real_le_one' p 0 _).trans ((one_le_inv₀ h2q_pos).mpr h2q_lt.le)
  · have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    set u : ℝ := c * lambdaParam p * Real.log (n : ℝ); set k : ℕ := ⌈u⌉₊
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by dsimp [u]; positivity)).ne'
    have hmeas_le : (walkLaw0 p).real {s : ℕ → ℤ | u ≤ (localTime s z n : ℝ)} ≤
        (walkLaw0 p).real {s : ℕ → ℤ | k ≤ totalLocalTimeNat s z} := by
      rw [measureReal_def, measureReal_def]
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      have hfin := integerWalk_ae_forall_finite_setOf_eq p (ne_of_gt hp) (Measure.dirac 0)
      rw [← walkLaw0_def] at hfin
      filter_upwards [hfin] with s hs hloc
      exact (Nat.ceil_le.mpr hloc).trans
        (localTime_le_totalLocalTimeNat n ((hs z).subset fun _ h ↦ h.2))
    refine hmeas_le.trans ((prob_totalLocalTimeNat_ge_le hp hp1 z hk1).trans ?_)
    have hpow_eq : (2 * qParam p) ^ (k - 1) = (2 * qParam p)⁻¹ * (2 * qParam p) ^ (k : ℝ) := by
      rw [Real.rpow_natCast]; conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      rw [mul_comm ((2 * qParam p) ^ (k - 1)), ← mul_assoc, inv_mul_cancel₀ h2q_pos.ne', one_mul]
    have hrpow_eq : (2 * qParam p) ^ u = (n : ℝ) ^ (-c) := by
      rw [Real.rpow_def_of_pos h2q_pos, Real.rpow_def_of_pos hn_pos]; congr 1; dsimp [u]
      have hlam_eq : Real.log (2 * qParam p) * lambdaParam p = -1 := by
        rw [lambdaParam_def, mul_div_assoc', mul_neg_one, div_eq_iff hlog2q_neg.ne]; ring
      rw [show Real.log (2 * qParam p) * (c * lambdaParam p * Real.log (n : ℝ)) =
        c * (Real.log (2 * qParam p) * lambdaParam p) * Real.log (n : ℝ) by ring, hlam_eq]; ring
    rw [hpow_eq, ← hrpow_eq]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge h2q_pos h2q_lt.le
      (Nat.le_ceil u)) (inv_nonneg.mpr h2q_pos.le)

/-- Single-site upper tail at level $(1 + \epsilon)\lambda \log n$. -/
theorem prob_localTime_ge_one_add_le {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {ε : ℝ} (hε : 0 < ε)
    (z : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    (walkLaw0 p).real
        {s : ℕ → ℤ | (1 + ε) * lambdaParam p * Real.log n ≤ (localTime s z n : ℝ)} ≤
      (2 * qParam p)⁻¹ * (n : ℝ) ^ (-(1 + ε)) :=
  prob_localTime_ge_mul_lambda_log_le hp hp1 (by linarith) z hn

/-- Single-site upper tail at level $2(1 + \epsilon/2)\lambda \log n$
(`Hu-Song-Zhou-11-4.tex:400-408`). -/
theorem prob_localTime_ge_two_mul_le {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {ε : ℝ} (hε : 0 < ε)
    (z : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    (walkLaw0 p).real
        {s : ℕ → ℤ | 2 * (1 + ε / 2) * lambdaParam p * Real.log n ≤ (localTime s z n : ℝ)} ≤
      (2 * qParam p)⁻¹ * (n : ℝ) ^ (-2 * (1 + ε / 2)) := by
  simpa only [neg_mul] using
    prob_localTime_ge_mul_lambda_log_le hp hp1 (c := 2 * (1 + ε / 2)) (by linarith) z hn

private theorem prob_maxLocalTime_ge_mul_lambda_log_le {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {c : ℝ} (hc : 0 < c)
    {n : ℕ} (hn : 1 ≤ n) :
    (walkLaw0 p).real
        {s : ℕ → ℤ | c * lambdaParam p * Real.log n ≤ (maxLocalTime s n : ℝ)} ≤
      (3 * (2 * qParam p)⁻¹) * (n : ℝ) ^ (1 - c) := by
  have h2q_pos : 0 < 2 * qParam p := two_mul_qParam_pos hp1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let S : Finset ℤ := Finset.Icc (-(n : ℤ)) (n : ℤ)
  have hsub_ae :
      {s : ℕ → ℤ | c * lambdaParam p * Real.log n ≤ (maxLocalTime s n : ℝ)} ≤ᵐ[walkLaw0 p]
      (⋃ z ∈ (S : Set ℤ),
        {s : ℕ → ℤ | c * lambdaParam p * Real.log n ≤ (localTime s z n : ℝ)} : Set (ℕ → ℤ)) := by
    filter_upwards [ae_init_and_unit_steps_walkLaw p 0] with s ⟨hs0, hstep⟩ hmax
    obtain ⟨z, hz⟩ := exists_localTime_eq_maxLocalTime s n
    obtain ⟨k, hk, rfl⟩ := pos_localTime_iff.mp (hz.symm ▸ maxLocalTime_pos hn)
    have h1 := abs_sub_le_of_unit_steps hstep 0 k (Nat.zero_le k)
    rw [hs0, sub_zero, Nat.sub_zero] at h1
    refine Set.mem_biUnion (Finset.mem_Icc.mpr (abs_le.mp
      (h1.trans (by exact_mod_cast (Finset.mem_Ioc.mp hk).2)))) ?_
    change c * lambdaParam p * Real.log n ≤ (localTime s (s k) n : ℝ); rwa [hz]
  have hunion := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)).trans
    (measureReal_biUnion_finset_le' S _)
  have hcard : (S.card : ℝ) ≤ 3 * (n : ℝ) := by
    rw [show S.card = 2 * n + 1 by dsimp [S]; rw [Int.card_Icc]; omega]; push_cast
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; linarith
  exact (hunion.trans (Finset.sum_le_sum fun z _ ↦
      prob_localTime_ge_mul_lambda_log_le hp hp1 hc z hn)).trans <| by
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by
      rw [show (3 * (n : ℝ)) * ((2 * qParam p)⁻¹ * (n : ℝ) ^ (-c)) =
        (3 * (2 * qParam p)⁻¹) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-c)) by rw [Real.rpow_one]; ring,
        ← Real.rpow_add hn_pos, sub_eq_add_neg])

/-- **Equation (4.1)** (`eq:4.1`, `Hu-Song-Zhou-11-4.tex:410-415`):
for $1 / 2 < p < 1$ and $\epsilon > 0$, there exists $C > 0$ such that for all $n \ge 1$,
$\mathbf{P}(\xi(n) \ge 2(1 + \epsilon / 2) \lambda \log n) \le C n^{-(1 + \epsilon)}$. -/
theorem prob_maxLocalTime_ge_two_mul_le {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {ε : ℝ} (hε0 : 0 < ε) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      (walkLaw0 p).real
          {s : ℕ → ℤ | 2 * (1 + ε / 2) * lambdaParam p * Real.log n ≤ (maxLocalTime s n : ℝ)} ≤
        C * (n : ℝ) ^ (-(1 + ε)) := by
  have h2q_pos : 0 < 2 * qParam p := two_mul_qParam_pos hp1
  refine ⟨3 * (2 * qParam p)⁻¹, by positivity, fun n hn ↦ ?_⟩
  have h := prob_maxLocalTime_ge_mul_lambda_log_le hp hp1 (c := 2 * (1 + ε / 2)) (by linarith) hn
  rwa [show (1 : ℝ) - 2 * (1 + ε / 2) = -(1 + ε) by ring] at h

/-- Maximum local time upper tail at level $(1 + \epsilon) \lambda \log n$:
for $1 / 2 < p < 1$ and $\epsilon > 0$, there exists $C > 0$ such that for all $n \ge 1$,
$\mathbf{P}(\xi(n) \ge (1 + \epsilon) \lambda \log n) \le C n^{-\epsilon}$. -/
theorem prob_maxLocalTime_ge_one_add_le {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      (walkLaw0 p).real
          {s : ℕ → ℤ | (1 + ε) * lambdaParam p * Real.log n ≤ (maxLocalTime s n : ℝ)} ≤
        C * (n : ℝ) ^ (-ε) := by
  have h2q_pos : 0 < 2 * qParam p := two_mul_qParam_pos hp1
  refine ⟨3 * (2 * qParam p)⁻¹, by positivity, fun n hn ↦ ?_⟩
  have h := prob_maxLocalTime_ge_mul_lambda_log_le hp hp1 (c := 1 + ε) (by linarith) hn
  rwa [show (1 : ℝ) - (1 + ε) = -ε by ring] at h

/-! ### 2. Maximum Local Time Lower Tail and Event $D_n^\epsilon$ (Eqs. (4.2a), (4.2), (4.3)) -/

/-- Event that a path makes `k` successive returns to its starting point `w 0`, each taking at most
`u` steps. -/
private def returnInBound (u : ℕ) : ℕ → Set (ℕ → ℤ)
  | 0 => Set.univ
  | k + 1 =>
    {w : ℕ → ℤ | ∃ t : ℕ, 1 ≤ t ∧ t ≤ u ∧ w t = w 0 ∧
      (∀ i : ℕ, 1 ≤ i → i < t → w i ≠ w 0) ∧ (shift ℤ)^[t] w ∈ returnInBound u k}

private theorem returnInBound_iff_of_eqOn_Iic (u : ℕ) :
    ∀ (k : ℕ) {s₁ s₂ : ℕ → ℤ}, (∀ i ≤ k * u, s₁ i = s₂ i) →
      (s₁ ∈ returnInBound u k ↔ s₂ ∈ returnInBound u k)
  | 0, _, _, _ => Iff.rfl
  | k + 1, s₁, s₂, h => by
    have hdir : ∀ w₁ w₂ : ℕ → ℤ, (∀ i ≤ (k + 1) * u, w₁ i = w₂ i) →
        w₁ ∈ returnInBound u (k + 1) → w₂ ∈ returnInBound u (k + 1) := by
      intro w₁ w₂ hw ⟨t, ht1, htu, hwt, havoid, hrest⟩
      refine ⟨t, ht1, htu, by rw [← hw t (by nlinarith), ← hw 0 (Nat.zero_le _)]; exact hwt,
        fun i hi1 hit ↦ ?_, (returnInBound_iff_of_eqOn_Iic u k fun i hi ↦ ?_).mp hrest⟩
      · rw [← hw i (by nlinarith), ← hw 0 (Nat.zero_le _)]; exact havoid i hi1 hit
      · simp only [shift_iterate_apply]; exact hw (i + t) (by nlinarith)
    exact ⟨hdir s₁ s₂ h, hdir s₂ s₁ fun i hi ↦ (h i hi).symm⟩

private theorem measurableSet_returnInBound (u k : ℕ) : MeasurableSet (returnInBound u k) :=
  Filtration.piLE.le (k * u) _
    (measurableSet_piLE_of_eqOn_Iic fun _ _ h ↦ returnInBound_iff_of_eqOn_Iic u k h)

private theorem walkLaw_returnInBound (p : unitInterval) (u : ℕ) :
    ∀ (k : ℕ) (z : ℤ),
      walkLaw p z (returnInBound u k) = ENNReal.ofReal ((1 - gammaSeq p (u + 1)) ^ k)
  | 0, z => by simp [returnInBound]
  | k + 1, z => by
    let A : ℕ → Set (ℕ → ℤ) := fun t ↦
      {w : ℕ → ℤ | w t = w 0 ∧ ∀ i : ℕ, 1 ≤ i → i < t → w i ≠ w 0}
    have hA_piLE : ∀ t : ℕ, MeasurableSet[Filtration.piLE t] (A t) := fun t ↦
      measurableSet_piLE_of_eqOn_Iic fun s₁ s₂ h ↦ by
        simp only [A, Set.mem_ofPred_eq, h t le_rfl, h 0 (Nat.zero_le t)]
        exact and_congr_right fun _ ↦ forall_congr' fun i ↦ imp_congr_right fun _ ↦
          imp_congr_right fun hit ↦ by rw [h i hit.le]
    have hA_meas : ∀ t : ℕ, MeasurableSet (A t) := fun t ↦ Filtration.piLE.le t _ (hA_piLE t)
    have hA_disj : Set.PairwiseDisjoint (Finset.Icc 1 u : Set ℕ) A := by
      intro t₁ ht₁ t₂ ht₂ hne; rw [Function.onFun, Set.disjoint_iff]
      rintro w ⟨⟨h1, ha₁⟩, ⟨h2, ha₂⟩⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ha₂ t₁ (Finset.mem_Icc.mp ht₁).1 hlt h1
      · exact ha₁ t₂ (Finset.mem_Icc.mp ht₂).1 hgt h2
    have hunion : returnInBound u (k + 1) =
        ⋃ t ∈ Finset.Icc 1 u, (A t ∩ (shift ℤ)^[t] ⁻¹' returnInBound u k) := by
      ext w
      simp only [returnInBound, A, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc,
        Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun ⟨t, h1, h2, h3, h4, h5⟩ ↦ ⟨t, ⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩,
        fun ⟨t, ⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ ↦ ⟨t, h1, h2, h3, h4, h5⟩⟩
    have hstep : walkLaw p z (returnInBound u (k + 1)) =
        (∑ t ∈ Finset.Icc 1 u, walkLaw p z (A t)) *
          ENNReal.ofReal ((1 - gammaSeq p (u + 1)) ^ k) := by
      rw [hunion, measure_biUnion_finset
          (fun _ ht₁ _ ht₂ hne ↦
            (hA_disj ht₁ ht₂ hne).mono Set.inter_subset_left Set.inter_subset_left)
          (fun t _ ↦ (hA_meas t).inter
            ((measurableSet_returnInBound u k).preimage (measurable_shift_iterate t))),
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun t _ ↦
        walkLaw_inter_shift_const p z t (hA_piLE t) (measurableSet_returnInBound u k)
          (walkLaw_returnInBound p u k)
    have hA_union : (⋃ t ∈ Finset.Icc 1 u, A t) =
        {w : ℕ → ℤ | ∃ t : ℕ, 1 ≤ t ∧ t ≤ u ∧ w t = w 0} := by
      ext w; simp only [Set.mem_iUnion, Finset.mem_Icc, A, Set.mem_ofPred_eq]
      refine ⟨fun ⟨t, ⟨h1, h2⟩, h3, _⟩ ↦ ⟨t, h1, h2, h3⟩, fun hex ↦ ?_⟩
      classical
      have ht := Nat.find_spec hex
      exact ⟨Nat.find hex, ⟨ht.1, ht.2.1⟩, ht.2.2,
        fun i hi1 hit hwi ↦ Nat.find_min hex hit ⟨hi1, le_trans hit.le ht.2.1, hwi⟩⟩
    have hsum_A : ∑ t ∈ Finset.Icc 1 u, walkLaw p z (A t) =
        ENNReal.ofReal (1 - gammaSeq p (u + 1)) := by
      rw [← measure_biUnion_finset hA_disj (fun t _ ↦ hA_meas t), hA_union,
        walkLaw_eq_walkLaw0_of_add_inv p
          (hA_union ▸ Finset.measurableSet_biUnion _ fun t _ ↦ hA_meas t) (fun _ _ ↦ by simp)]
      have hae : {w : ℕ → ℤ | ∃ t : ℕ, 1 ≤ t ∧ t ≤ u ∧ w t = w 0} =ᵐ[walkLaw0 p]
          (noReturnBeforeEvent (u + 1))ᶜ := by
        filter_upwards [ae_init_and_unit_steps_walkLaw p 0] with w ⟨hw0, _⟩
        rw [Set.mem_compl_iff, noReturnBeforeEvent_def, Set.mem_ofPred_eq, hw0]
        push Not
        exact ⟨fun ⟨t, h1, h2, h3⟩ ↦ ⟨t, h1, by omega, h3⟩,
          fun ⟨t, h1, h2, h3⟩ ↦ ⟨t, h1, by omega, h3⟩⟩
      rw [measure_congr hae, prob_compl_eq_one_sub (measurableSet_noReturnBeforeEvent (u + 1)),
        gammaSeq_def, measureReal_def, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
        ENNReal.ofReal_one, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hnn : 0 ≤ 1 - gammaSeq p (u + 1) := by
      rw [gammaSeq_def, walkLaw0_apply]; exact sub_nonneg.mpr (walkLaw_real_le_one' p 0 _)
    rw [hstep, hsum_A, ← ENNReal.ofReal_mul hnn, pow_succ']

private theorem card_visits_ge_of_mem_returnInBound (u : ℕ) :
    ∀ (k : ℕ) {w : ℕ → ℤ}, w ∈ returnInBound u k →
      k ≤ ((Finset.Ioc 0 (k * u)).filter fun m ↦ w m = w 0).card
  | 0, _, _ => Nat.zero_le _
  | k + 1, w, ⟨t, ht1, htu, hwt, _, hrest⟩ => by
    let S₁ : Finset ℕ := (Finset.Ioc 0 (k * u)).filter
      fun m ↦ (shift ℤ)^[t] w m = (shift ℤ)^[t] w 0
    have hS₁ : k ≤ S₁.card := card_visits_ge_of_mem_returnInBound u k hrest
    have ht_not : t ∉ S₁.image (fun m ↦ m + t) := by
      simp only [Finset.mem_image, S₁, Finset.mem_filter, Finset.mem_Ioc]
      rintro ⟨m, ⟨⟨hm0, _⟩, _⟩, hmt⟩; omega
    have hsub : insert t (S₁.image (fun m ↦ m + t)) ⊆
        (Finset.Ioc 0 ((k + 1) * u)).filter fun m ↦ w m = w 0 := by
      intro m hm
      simp only [Finset.mem_insert, Finset.mem_image, S₁, Finset.mem_filter, Finset.mem_Ioc] at hm ⊢
      rcases hm with rfl | ⟨j, ⟨⟨hj0, hju⟩, hjw⟩, rfl⟩
      · exact ⟨⟨by omega, by nlinarith⟩, hwt⟩
      · simp only [shift_iterate_apply, zero_add] at hjw
        exact ⟨⟨by omega, by nlinarith⟩, hjw.trans hwt⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem ht_not,
      Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.add_right_cancel h)] at hcard; omega

private theorem walkLaw0_real_iInter_compl_returnBlock (p : unitInterval) (u a b : ℕ)
    (hab : a ≤ b) :
    (walkLaw0 p).real (⋂ r ∈ Set.Ico a b, ((shift ℤ)^[r * (u * u)] ⁻¹' returnInBound u u)ᶜ) =
      (1 - (1 - gammaSeq p (u + 1)) ^ u) ^ (b - a) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab; rw [Nat.add_sub_cancel_left]
  have h1g_nn : 0 ≤ 1 - gammaSeq p (u + 1) := by
    rw [gammaSeq_def, walkLaw0_apply]; exact sub_nonneg.mpr (walkLaw_real_le_one' p 0 _)
  have h1g_le1 : 1 - gammaSeq p (u + 1) ≤ 1 := by
    have : 0 ≤ gammaSeq p (u + 1) := by rw [gammaSeq_def]; exact measureReal_nonneg
    linarith
  have henn :
      walkLaw0 p (⋂ r ∈ Set.Ico a (a + k), ((shift ℤ)^[r * (u * u)] ⁻¹' returnInBound u u)ᶜ) =
      (1 - ENNReal.ofReal ((1 - gammaSeq p (u + 1)) ^ u)) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hInter :
          (⋂ r ∈ Set.Ico a (a + (k + 1)), ((shift ℤ)^[r * (u * u)] ⁻¹' returnInBound u u)ᶜ) =
          (⋂ r ∈ Set.Ico a (a + k), ((shift ℤ)^[r * (u * u)] ⁻¹' returnInBound u u)ᶜ) ∩
            (shift ℤ)^[(a + k) * (u * u)] ⁻¹' (returnInBound u u)ᶜ := by
        rw [show Set.Ico a (a + (k + 1)) = Insert.insert (a + k) (Set.Ico a (a + k)) by
          ext r; simp only [Set.mem_Ico, Set.mem_insert_iff]; omega,
          Set.biInter_insert, Set.inter_comm]; rfl
      have hmeas_prev : MeasurableSet[Filtration.piLE ((a + k) * (u * u))]
          (⋂ r ∈ Set.Ico a (a + k), ((shift ℤ)^[r * (u * u)] ⁻¹' returnInBound u u)ᶜ) := by
        refine MeasurableSet.biInter (Set.to_countable _) fun r hr ↦
          MeasurableSet.compl (measurableSet_piLE_of_eqOn_Iic fun s₁ s₂ h ↦ ?_)
        refine returnInBound_iff_of_eqOn_Iic u u fun i hi ↦ ?_
        simp only [shift_iterate_apply]
        have : (r + 1) * (u * u) ≤ (a + k) * (u * u) :=
          Nat.mul_le_mul_right _ (Set.mem_Ico.mp hr).2
        exact h _ (by nlinarith)
      rw [hInter, walkLaw0_eq_walkLaw, walkLaw_inter_shift_const p 0 ((a + k) * (u * u)) hmeas_prev
        (measurableSet_returnInBound u u).compl
        (fun z ↦ by rw [prob_compl_eq_one_sub (measurableSet_returnInBound u u),
          walkLaw_returnInBound]), ← walkLaw0_eq_walkLaw, ih, pow_succ]
  rw [measureReal_def, henn, ENNReal.toReal_pow, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 (pow_nonneg h1g_nn u),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (pow_le_one₀ h1g_nn h1g_le1))]

private theorem localTime_ge_of_shift_returnInBound {s : ℕ → ℤ} {u r n : ℕ}
    (hru : (r + 1) * (u * u) ≤ n) (hret : (shift ℤ)^[r * (u * u)] s ∈ returnInBound u u) :
    u + (if 0 < r * (u * u) then 1 else 0) ≤ localTime s (s (r * (u * u))) n := by
  let S₀ := (Finset.Ioc 0 (u * u)).filter
    fun m ↦ (shift ℤ)^[r * (u * u)] s m = (shift ℤ)^[r * (u * u)] s 0
  have hcard : u ≤ S₀.card := card_visits_ge_of_mem_returnInBound u u hret
  have hS_sub : S₀.image (fun m ↦ m + r * (u * u)) ⊆
      (Finset.Ioc 0 n).filter fun k ↦ s k = s (r * (u * u)) := by
    intro k hk; simp only [Finset.mem_image, S₀, Finset.mem_filter, Finset.mem_Ioc] at hk ⊢
    rcases hk with ⟨m, ⟨⟨hm0, hmu⟩, hms⟩, rfl⟩
    simp only [shift_iterate_apply, zero_add] at hms; exact ⟨⟨by omega, by nlinarith⟩, hms⟩
  have hcard_img : u ≤ (S₀.image (fun m ↦ m + r * (u * u))).card := by
    rwa [Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.add_right_cancel h)]
  rw [localTime_def]; split_ifs with hpos
  · have hnot : r * (u * u) ∉ S₀.image (fun m ↦ m + r * (u * u)) := by
      simp only [Finset.mem_image, S₀, Finset.mem_filter, Finset.mem_Ioc]
      rintro ⟨m, ⟨⟨hm0, _⟩, _⟩, hmt⟩; omega
    have hins : insert (r * (u * u)) (S₀.image (fun m ↦ m + r * (u * u))) ⊆
        (Finset.Ioc 0 n).filter fun k ↦ s k = s (r * (u * u)) :=
      Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpos, by nlinarith⟩, rfl⟩)
        hS_sub
    have hc := Finset.card_le_card hins
    rw [Finset.card_insert_of_notMem hnot] at hc; omega
  · exact hcard_img.trans (Finset.card_le_card hS_sub)

/-- **Equation (4.2a)** (`eq:4.2a`, `Hu-Song-Zhou-11-4.tex:446`, strict-inequality form):
for any $u, n \in \mathbb{N}$ with $v = \lfloor n / u^2 \rfloor$,
$\mathbf{P}(\xi(n) < u) \le (1 - (1 - \gamma(u + 1))^u)^v$. -/
theorem prob_maxLocalTime_lt_le_one_sub_pow (p : unitInterval) (u n : ℕ) :
    (walkLaw0 p).real {s : ℕ → ℤ | maxLocalTime s n < u} ≤
      (1 - (1 - gammaSeq p (u + 1)) ^ u) ^ (n / (u * u)) := by
  have hsub : {s : ℕ → ℤ | maxLocalTime s n < u} ⊆
      ⋂ r ∈ Set.Ico 0 (n / (u * u)), ((shift ℤ)^[r * (u * u)] ⁻¹' returnInBound u u)ᶜ := by
    intro s hs; simp only [Set.mem_iInter, Set.mem_Ico, Set.mem_compl_iff, Set.mem_preimage]
    intro r ⟨_, hrv⟩ hret
    have hloc := localTime_ge_of_shift_returnInBound
      ((Nat.mul_le_mul_right (u * u) hrv).trans (Nat.div_mul_le_self n (u * u))) hret
    have := (Nat.le_add_right u _).trans (hloc.trans (localTime_le_maxLocalTime s _ n))
    exact not_le_of_gt hs this
  simpa only [Nat.sub_zero] using (measureReal_mono hsub (measure_ne_top _ _)).trans_eq
    (walkLaw0_real_iInter_compl_returnBlock p u 0 (n / (u * u)) (Nat.zero_le _))

/-- **Equation (4.2a)** (`eq:4.2a`, `Hu-Song-Zhou-11-4.tex:446`, non-strict form):
for any $u \ge 1$ and $n \in \mathbb{N}$ with $v = \lfloor n / u^2 \rfloor$,
$\mathbf{P}(\xi(n) \le u) \le (1 - (1 - \gamma(u + 1))^u)^{v - 1}$. -/
theorem prob_maxLocalTime_le_le_one_sub_pow (p : unitInterval) {u : ℕ} (hu : 1 ≤ u) (n : ℕ) :
    (walkLaw0 p).real {s : ℕ → ℤ | maxLocalTime s n ≤ u} ≤
      (1 - (1 - gammaSeq p (u + 1)) ^ u) ^ (n / (u * u) - 1) := by
  rcases Nat.eq_zero_or_pos (n / (u * u)) with hv0 | hv1
  · rw [hv0, Nat.zero_sub, pow_zero]; exact walkLaw_real_le_one' p 0 _
  · have hsub : {s : ℕ → ℤ | maxLocalTime s n ≤ u} ⊆
        ⋂ r ∈ Set.Ico 1 (n / (u * u)), ((shift ℤ)^[r * (u * u)] ⁻¹' returnInBound u u)ᶜ := by
      intro s hs; simp only [Set.mem_iInter, Set.mem_Ico, Set.mem_compl_iff, Set.mem_preimage]
      intro r ⟨hr1, hrv⟩ hret
      have hloc := localTime_ge_of_shift_returnInBound
        ((Nat.mul_le_mul_right (u * u) hrv).trans (Nat.div_mul_le_self n (u * u))) hret
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by nlinarith : 0 < r * (u * u)) h] at hloc
      exact absurd (hloc.trans (localTime_le_maxLocalTime s _ n))
        (not_le_of_gt (Nat.lt_succ_of_le hs))
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans_eq
      (walkLaw0_real_iInter_compl_returnBlock p u 1 (n / (u * u)) hv1)

private theorem real_log_le_rpow_div {x η : ℝ} (hx : 0 < x) (hη : 0 < η) :
    Real.log x ≤ x ^ η / η := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx η)
  rw [Real.log_rpow hx] at h1; rw [le_div_iff₀ hη]; linarith

/-- **Equation (4.2)** (`eq:4.2`, `Hu-Song-Zhou-11-4.tex:472-474`):
for $1 / 2 < p < 1$, $\epsilon < 1$, and $\alpha \in (0, \epsilon / 2)$, for all
sufficiently large $n$,
$\mathbf{P}(\xi(n) \le (1 - \epsilon / 2) \lambda \log n) \le \exp(-n^\alpha)$. -/
theorem eventually_prob_maxLocalTime_le_exp_neg {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {ε α : ℝ}
    (hε1 : ε < 1) (hα0 : 0 < α) (hα : α < ε / 2) :
    ∀ᶠ n : ℕ in atTop,
      (walkLaw0 p).real
          {s : ℕ → ℤ | (maxLocalTime s n : ℝ) ≤ (1 - ε / 2) * lambdaParam p * Real.log n} ≤
        Real.exp (-(n : ℝ) ^ α) := by
  have h2q_pos : 0 < 2 * qParam p := two_mul_qParam_pos hp1
  have hlog2q_neg : Real.log (2 * qParam p) < 0 := Real.log_neg h2q_pos (two_mul_qParam_lt_one hp)
  have hlam_pos : 0 < lambdaParam p := lambdaParam_pos hp hp1
  have hc_pos : 0 < (1 - ε / 2) * lambdaParam p := by nlinarith
  set u : ℕ → ℕ := fun n ↦ ⌊(1 - ε / 2) * lambdaParam p * Real.log n⌋₊
  have hu_tend : Tendsto u atTop atTop := tendsto_nat_floor_atTop.comp
    (Tendsto.const_mul_atTop hc_pos (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have h1g_tend : Tendsto (fun n : ℕ ↦ 1 - gammaSeq p (u n + 1)) atTop (𝓝 (2 * qParam p)) := by
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_gammaSeq hp hp1).comp ((tendsto_add_atTop_nat 1).comp hu_tend))
    rwa [show (1 : ℝ) - gammaParam p = 2 * qParam p by
      simp [gammaParam_apply, qParam_apply]] at hsub
  have hlog1g_tend := (Real.continuousAt_log h2q_pos.ne').tendsto.comp h1g_tend
  set θ : ℝ := ((1 - ε / 2) + (1 - α)) / 2; set γ : ℝ := (1 - α - θ) / 2
  have hθ_gt : 1 - ε / 2 < θ := by dsimp [θ]; linarith
  have hγ_pos : 0 < γ := by dsimp [γ, θ]; linarith
  have hlog_thresh : (θ / (1 - ε / 2)) * Real.log (2 * qParam p) < Real.log (2 * qParam p) := by
    have : 1 < θ / (1 - ε / 2) := (one_lt_div (by linarith)).mpr hθ_gt; nlinarith
  have hev_rpow : ∀ᶠ n : ℕ in atTop,
      ((1 - ε / 2) * lambdaParam p * Real.log (n : ℝ)) ^ 2 ≤ (1 / 4) * (n : ℝ) ^ γ ∧
      4 ≤ (n : ℝ) ^ (1 - γ) := by
    have h1 := ((isLittleO_log_rpow_atTop (by positivity : 0 < γ / 2)).tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop
    have h2 := (tendsto_rpow_atTop (by dsimp [γ, θ]; linarith : 0 < 1 - γ)).comp
      tendsto_natCast_atTop_atTop
    filter_upwards [h1.eventually (Iio_mem_nhds (by positivity :
        (0 : ℝ) < 1 / (2 * ((1 - ε / 2) * lambdaParam p)))),
      h2.eventually (eventually_ge_atTop 4), eventually_ge_atTop 2] with n hn1 hn2 hn_ge2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
    have hmul : (1 - ε / 2) * lambdaParam p * Real.log (n : ℝ) ≤ (1 / 2) * (n : ℝ) ^ (γ / 2) := by
      have hlt := (div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos (γ / 2))).mp hn1
      have := mul_le_mul_of_nonneg_left hlt.le hc_pos.le
      rw [show (1 - ε / 2) * lambdaParam p *
          (1 / (2 * ((1 - ε / 2) * lambdaParam p)) * (n : ℝ) ^ (γ / 2)) =
          ((1 - ε / 2) * lambdaParam p * ((1 - ε / 2) * lambdaParam p)⁻¹) *
            ((1 / 2) * (n : ℝ) ^ (γ / 2)) by rw [one_div, mul_inv]; ring,
        mul_inv_cancel₀ hc_pos.ne', one_mul] at this; exact this
    have hrhs : ((1 / 2) * (n : ℝ) ^ (γ / 2)) ^ 2 = (1 / 4) * (n : ℝ) ^ γ := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (γ / 2)) 2, ← Real.rpow_mul hn_pos.le]; norm_num
    exact ⟨hrhs ▸ sq_le_sq' (by nlinarith) hmul, hn2⟩
  filter_upwards [hlog1g_tend.eventually (Ioi_mem_nhds hlog_thresh),
    h1g_tend.eventually (Ioi_mem_nhds h2q_pos), hu_tend.eventually (eventually_ge_atTop 1),
    hev_rpow, eventually_ge_atTop 2] with n hn_log hn_pos1g hn_u1 ⟨hn_u2, hn_4⟩ hn_ge2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
  set β : ℝ := (1 - gammaSeq p (u n + 1)) ^ u n; set v : ℕ := n / (u n * u n)
  have hsub_u : {s : ℕ → ℤ | (maxLocalTime s n : ℝ) ≤ (1 - ε / 2) * lambdaParam p * Real.log n} ⊆
      {s : ℕ → ℤ | maxLocalTime s n ≤ u n} := fun _ hs ↦ Nat.le_floor hs
  have hstep1 := (measureReal_mono hsub_u (measure_ne_top _ _)).trans
    (prob_maxLocalTime_le_le_one_sub_pow p hn_u1 n)
  have hβ_pos : 0 < β := pow_pos hn_pos1g (u n)
  have hβ_le1 : β ≤ 1 := pow_le_one₀ hn_pos1g.le (by
    have := gammaParam_le_gammaSeq hp hp1 (u n + 1); have := gammaParam_pos hp; linarith)
  have hexp_le : (1 - β) ^ (v - 1) ≤ Real.exp (-(β * ((v - 1 : ℕ) : ℝ))) :=
    (pow_le_pow_left₀ (b := Real.exp (-β)) (sub_nonneg.mpr hβ_le1)
      (by linarith [Real.add_one_le_exp (-β)]) (v - 1)).trans_eq
      (by rw [← Real.exp_nat_mul]; congr 1; ring)
  have hu_le : (u n : ℝ) ≤ (1 - ε / 2) * lambdaParam p * Real.log (n : ℝ) :=
    Nat.floor_le (by positivity)
  have hβ_ge : (n : ℝ) ^ (-θ) ≤ β := by
    have hlogβ : -θ * Real.log (n : ℝ) ≤ Real.log β := by
      rw [Real.log_pow]
      have hlam_eq : lambdaParam p * Real.log (2 * qParam p) = -1 := by
        rw [lambdaParam_def, div_mul_cancel₀ _ hlog2q_neg.ne]
      have h1 : -θ * Real.log (n : ℝ) = ((1 - ε / 2) * lambdaParam p * Real.log (n : ℝ)) *
          ((θ / (1 - ε / 2)) * Real.log (2 * qParam p)) := by
        have hθ_eq : (1 - ε / 2) * (θ / (1 - ε / 2)) = θ := mul_div_cancel₀ θ (by linarith)
        calc -θ * Real.log (n : ℝ) = ((1 - ε / 2) * (θ / (1 - ε / 2))) *
              (lambdaParam p * Real.log (2 * qParam p)) * Real.log (n : ℝ) := by
              rw [hθ_eq, hlam_eq]; ring
          _ = _ := by ring
      exact h1.le.trans ((mul_le_mul_of_nonpos_right hu_le (by nlinarith)).trans
        (mul_le_mul_of_nonneg_left hn_log.le (Nat.cast_nonneg _)))
    rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_log hβ_pos]
    exact Real.exp_le_exp.mpr (by linarith)
  have hv_ge : (n : ℝ) ^ (1 - γ) ≤ ((v - 1 : ℕ) : ℝ) := by
    have hu2_pos : (0 : ℝ) < (u n : ℝ) ^ 2 := by positivity
    have hdiv_ge : 4 * (n : ℝ) ^ (1 - γ) ≤ (n : ℝ) / (u n : ℝ) ^ 2 := by
      rw [le_div_iff₀ hu2_pos]
      calc 4 * (n : ℝ) ^ (1 - γ) * (u n : ℝ) ^ 2
          ≤ 4 * (n : ℝ) ^ (1 - γ) * ((1 / 4) * (n : ℝ) ^ γ) :=
            mul_le_mul_of_nonneg_left ((sq_le_sq' (by nlinarith) hu_le).trans hn_u2) (by positivity)
        _ = (n : ℝ) := by rw [show 4 * (n : ℝ) ^ (1 - γ) * ((1 / 4) * (n : ℝ) ^ γ) =
            (n : ℝ) ^ (1 - γ) * (n : ℝ) ^ γ by ring, ← Real.rpow_add hn_pos, sub_add_cancel,
            Real.rpow_one]
    have hv_real : (n : ℝ) / (u n : ℝ) ^ 2 - 1 ≤ (v : ℝ) := by
      have : ((n : ℕ) : ℝ) < (((u n * u n) * (v + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_mul_div_succ n (Nat.mul_pos hn_u1 hn_u1)
      push_cast at this; rw [sub_le_iff_le_add, div_le_iff₀ hu2_pos]; linarith [sq (u n : ℝ)]
    have hv1 : 1 ≤ v := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (v : ℝ))
    rw [Nat.cast_sub hv1, Nat.cast_one]; linarith
  have hprod : (n : ℝ) ^ α ≤ β * ((v - 1 : ℕ) : ℝ) :=
    ((Real.rpow_le_rpow_of_exponent_le (z := 1 - θ - γ) (Nat.one_le_cast.mpr (by omega))
      (by dsimp [γ, θ]; linarith)).trans_eq
      (by rw [← Real.rpow_add hn_pos]; congr 1; ring)).trans
      (mul_le_mul hβ_ge hv_ge (by positivity) hβ_pos.le)
  exact hstep1.trans (hexp_le.trans (Real.exp_le_exp.mpr (by linarith)))

private theorem eventually_exp_neg_rpow_le_rpow {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-(n : ℝ) ^ α) ≤ (n : ℝ) ^ (-β) := by
  have hlim := ((isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / β)),
    eventually_ge_atTop 1] with n hn hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hmul : β * Real.log (n : ℝ) ≤ (n : ℝ) ^ α :=
    (mul_le_mul_of_nonneg_left ((div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos α)).mp hn).le
      hβ.le).trans_eq (by rw [← mul_assoc, mul_one_div_cancel hβ.ne', one_mul])
  conv_rhs => rw [Real.rpow_def_of_pos hn_pos]
  exact Real.exp_le_exp.mpr (by linarith)

/-- **Equation (4.3)** (`eq:4.3`, `Hu-Song-Zhou-11-4.tex:477-483`):
for $1 / 2 < p < 1$ and $\epsilon \in (0, 1)$, there exists $C > 0$ such that for all $n \ge 1$,
$\mathbf{P}((D_n^\epsilon)^c) \le C n^{-(1 + \epsilon)}$. -/
theorem prob_compl_eventD_le {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      (walkLaw0 p).real (eventD p ε n)ᶜ ≤ C * (n : ℝ) ^ (-(1 + ε)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := prob_maxLocalTime_ge_two_mul_le hp hp1 hε0
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((eventually_prob_maxLocalTime_le_exp_neg hp hp1 hε1 (α := ε / 4) (by linarith)
      (by linarith)).and (eventually_exp_neg_rpow_le_rpow (α := ε / 4) (β := 1 + ε)
      (by linarith) (by linarith)))
  set C : ℝ := max (C₁ + 1) (((max N₀ 1 : ℕ) : ℝ) ^ (1 + ε))
  refine ⟨C, lt_of_lt_of_le (by linarith : 0 < C₁ + 1) (le_max_left _ _), fun n hn ↦ ?_⟩
  by_cases hnN : N₀ ≤ n
  · have hsub : (eventD p ε n)ᶜ ⊆
        {s : ℕ → ℤ | (maxLocalTime s n : ℝ) ≤ (1 - ε / 2) * lambdaParam p * Real.log n} ∪
        {s : ℕ → ℤ | 2 * (1 + ε / 2) * lambdaParam p * Real.log n ≤ (maxLocalTime s n : ℝ)} := by
      intro s hs
      simp only [eventD_def, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le] at hs
      rcases hs with h1 | h2 <;> [exact Or.inl h1.le; exact Or.inr h2.le]
    have h1 := ((measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)).trans
      (add_le_add ((hN₀ n hnN).1.trans (hN₀ n hnN).2) (hC₁ n hn))
    refine h1.trans ?_
    rw [show (n : ℝ) ^ (-(1 + ε)) + C₁ * (n : ℝ) ^ (-(1 + ε)) =
      (C₁ + 1) * (n : ℝ) ^ (-(1 + ε)) by ring]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hpow : (n : ℝ) ^ (1 + ε) ≤ ((max N₀ 1 : ℕ) : ℝ) ^ (1 + ε) :=
      Real.rpow_le_rpow hn_pos.le (by exact_mod_cast (by omega : n ≤ max N₀ 1)) (by linarith)
    exact (walkLaw_real_le_one' p 0 _).trans ((by rw [← Real.rpow_add hn_pos, add_neg_cancel,
      Real.rpow_zero] : (1 : ℝ) = (n : ℝ) ^ (1 + ε) * (n : ℝ) ^ (-(1 + ε))).le.trans
      (mul_le_mul_of_nonneg_right (hpow.trans (le_max_right _ _)) (by positivity)))

/-! ### 3. Lemma 2.4 (`lem:2.4`): Almost Sure Limit of $\xi(n) / \log n$ -/

private theorem ae_eventually_lower_maxLocalTime_div_log {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᵐ s ∂walkLaw0 p, ∀ᶠ n : ℕ in atTop,
      (1 - ε / 2) * lambdaParam p < (maxLocalTime s n : ℝ) / Real.log n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((eventually_prob_maxLocalTime_le_exp_neg hp hp1 hε1 (α := ε / 4) (by linarith)
      (by linarith)).and (eventually_exp_neg_rpow_le_rpow (α := ε / 4) (β := 2)
      (by linarith) (by norm_num)))
  have hsum : Summable fun n : ℕ ↦ (walkLaw0 p).real
      {s : ℕ → ℤ | (maxLocalTime s n : ℝ) ≤ (1 - ε / 2) * lambdaParam p * Real.log n} := by
    rw [← summable_nat_add_iff N]
    exact Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun n ↦ (hN (n + N) (Nat.le_add_left N n)).1.trans (hN (n + N) (Nat.le_add_left N n)).2)
      ((summable_nat_add_iff N).mpr (Real.summable_nat_rpow.mpr (by norm_num)))
  filter_upwards [ae_eventually_notMem (tsum_walkLaw0_ne_top_of_summable hsum)] with s hs
  filter_upwards [hs, eventually_ge_atTop 2] with n hn hn2
  exact (lt_div_iff₀ (Real.log_pos (by exact_mod_cast hn2))).mpr (lt_of_not_ge hn)

private theorem ae_eventually_upper_maxLocalTime_div_log {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ s ∂walkLaw0 p, ∀ᶠ n : ℕ in atTop,
      (maxLocalTime s n : ℝ) / Real.log n ≤ (1 + 2 * ε) * lambdaParam p := by
  have hlam_pos : 0 < lambdaParam p := lambdaParam_pos hp hp1
  obtain ⟨C, _, hC⟩ := prob_maxLocalTime_ge_one_add_le hp hp1 hε
  have hsum : Summable fun k : ℕ ↦ (walkLaw0 p).real {s : ℕ → ℤ |
      (1 + ε) * lambdaParam p * Real.log ((2 ^ k : ℕ) : ℝ) ≤ (maxLocalTime s (2 ^ k) : ℝ)} := by
    refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hε))).mul_left C)
    refine (hC (2 ^ k) Nat.one_le_two_pow).trans (le_of_eq ?_)
    congr 1; push_cast
    rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm (k : ℝ) (-ε), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  filter_upwards [ae_eventually_notMem (tsum_walkLaw0_ne_top_of_summable hsum)] with s hs
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hs
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt ((1 + ε) / ε)
  set K : ℕ := max (max K₀ K₁) 1
  refine eventually_atTop.mpr ⟨2 ^ K, fun n hn ↦ ?_⟩
  set k : ℕ := Nat.log 2 n
  have hKk : K ≤ k := Nat.le_log_of_pow_le one_lt_two hn
  have hK0 : K₀ ≤ k := le_trans (le_trans (le_max_left K₀ K₁) (le_max_left _ _)) hKk
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hKk
  have hk_gt : (1 + ε) / ε < (k : ℝ) := lt_of_lt_of_le hK₁
    (Nat.cast_le.mpr (le_trans (le_trans (le_max_right K₀ K₁) (le_max_left _ _)) hKk))
  have hmax_le : (maxLocalTime s n : ℝ) ≤ (maxLocalTime s (2 ^ (k + 1)) : ℝ) := by
    exact_mod_cast maxLocalTime_mono s (Nat.lt_pow_succ_log_self one_lt_two n).le
  have hbound : (maxLocalTime s (2 ^ (k + 1)) : ℝ) <
      (1 + ε) * lambdaParam p * Real.log ((2 ^ (k + 1) : ℕ) : ℝ) :=
    lt_of_not_ge (hK₀ (k + 1) (by omega))
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hlog2k_le : (k : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ))
      (Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by have := @Nat.one_le_two_pow K; omega)))
    rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
  have hlog2k1 : Real.log ((2 ^ (k + 1) : ℕ) : ℝ) = ((k : ℝ) + 1) * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; push_cast; rfl
  have hratio : ((k : ℝ) + 1) / (k : ℝ) ≤ (1 + 2 * ε) / (1 + ε) := by
    rw [div_le_div_iff₀ hk_pos (by linarith)]
    have : 1 + ε < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk_gt; nlinarith
  rw [div_le_iff₀ (lt_of_lt_of_le (mul_pos hk_pos hlog2_pos) hlog2k_le)]
  calc (maxLocalTime s n : ℝ)
      ≤ (1 + ε) * lambdaParam p * (((k : ℝ) + 1) * Real.log 2) := by
        rw [← hlog2k1]; exact hmax_le.trans hbound.le
    _ = ((1 + ε) * (((k : ℝ) + 1) / (k : ℝ))) * lambdaParam p * ((k : ℝ) * Real.log 2) := by
        field_simp [hk_pos.ne']
    _ ≤ ((1 + ε) * ((1 + 2 * ε) / (1 + ε))) * lambdaParam p * ((k : ℝ) * Real.log 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hratio (by linarith)) hlam_pos.le) (by positivity)
    _ ≤ (1 + 2 * ε) * lambdaParam p * Real.log (n : ℝ) := by
        rw [mul_div_cancel₀ _ (by linarith : 1 + ε ≠ 0)]
        exact mul_le_mul_of_nonneg_left hlog2k_le (by positivity)

/-- **Lemma 2.4** (`lem:2.4`, `Hu-Song-Zhou-11-4.tex:197-202`):
for $1 / 2 < p < 1$, almost surely under `walkLaw0 p`,
$\lim_{n \to \infty} \frac{\xi(n)}{\log n} = \lambda$. -/
theorem lem_2_4_maxLocalTime_div_log_tendsto_ae {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∀ᵐ s ∂walkLaw0 p,
      Tendsto (fun n : ℕ ↦ (maxLocalTime s n : ℝ) / Real.log n) atTop (𝓝 (lambdaParam p)) := by
  have hlam_pos : 0 < lambdaParam p := lambdaParam_pos hp hp1
  have hlow := ae_all_iff.mpr fun m : ℕ ↦ ae_eventually_lower_maxLocalTime_div_log hp hp1
    (ε := 1 / ((m : ℝ) + 2)) (by positivity) ((div_lt_one (by positivity)).mpr (by linarith))
  have hup := ae_all_iff.mpr fun m : ℕ ↦ ae_eventually_upper_maxLocalTime_div_log hp hp1
    (ε := 1 / ((m : ℝ) + 1)) (by positivity)
  filter_upwards [hlow, hup] with s hs_low hs_up
  rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * lambdaParam p / δ)
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hsmall1 : 2 * (1 / ((m : ℝ) + 1)) * lambdaParam p < δ := by
    have := (div_lt_iff₀ hδ).mp hm
    rw [show 2 * (1 / ((m : ℝ) + 1)) * lambdaParam p = (2 * lambdaParam p) / ((m : ℝ) + 1) by ring,
      div_lt_iff₀ hm1]; nlinarith
  have hsmall2 : ((1 / ((m : ℝ) + 2)) / 2) * lambdaParam p < δ := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ hlam_pos.le) hsmall1
    rw [div_div, show 2 * (1 / ((m : ℝ) + 1)) = 2 / ((m : ℝ) + 1) by ring,
      div_le_div_iff₀ (by positivity) hm1]; nlinarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hs_low m).and (hs_up m))
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]; obtain ⟨hl, hu⟩ := hN n hn; constructor <;> nlinarith

/-- **Lemma 2.4 on any i.i.d. partial-sum walk** (`lem:2.4`, `Hu-Song-Zhou-11-4.tex:197-202`):
for any realization `IsAsymmetricSimpleRandomWalk P p 0 X S` with $1 / 2 < p < 1$, almost surely
$\lim_{n \to \infty} \frac{\xi(n)}{\log n} = \lambda$. -/
theorem IsAsymmetricSimpleRandomWalk.lem_2_4_maxLocalTime_div_log_tendsto_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : unitInterval} {X S : ℕ → Ω → ℤ}
    (h : IsAsymmetricSimpleRandomWalk P p 0 X S) (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (maxLocalTime (fun k ↦ S k ω) n : ℝ) / Real.log n)
        atTop (𝓝 (lambdaParam p)) :=
  ae_of_ae_map h.hasLaw_walkLaw.aemeasurable <| by
    rw [h.hasLaw_walkLaw.map_eq]
    exact Papers.arxiv_2511_02316.lem_2_4_maxLocalTime_div_log_tendsto_ae hp hp1

/-! ### 4. Equations (4.4)–(4.6): Thick-Point Pair Count Estimates -/

/-- **Equation (4.4)** (`eq:4.4`, `Hu-Song-Zhou-11-4.tex:492-494`):
for $1 / 2 < p < 1$, $\epsilon \le 1$, $\rho > 0$, and $N \ge 1$,
$\bigcup_{k \ge \lceil N^\rho \rceil} (E_k^\epsilon)^c \subseteq
\bigcup_{n \ge N} \{\mathrm{F}_{\lfloor (n+1)^\rho \rfloor, n^\rho} > 0\}$. -/
theorem iUnion_compl_eventE_subset {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {ε ρ : ℝ}
    (hε1 : ε ≤ 1) (hρ : 0 < ρ) {N : ℕ} (hN : 1 ≤ N) :
    (⋃ k ≥ ⌈(N : ℝ) ^ ρ⌉₊, (eventE p ε k)ᶜ) ⊆
      ⋃ n ≥ N, {s : ℕ → ℤ | 0 < thickPairCountTwo p ε ⌊((n + 1 : ℝ) ^ ρ)⌋₊ ((n : ℝ) ^ ρ) s} := by
  intro s hs
  simp only [Set.mem_iUnion, Set.mem_compl_iff, mem_eventE_iff, Set.mem_ofPred_eq] at hs ⊢
  obtain ⟨k, hk_ge, hfk_ne⟩ := hs
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hk_real : (N : ℝ) ^ ρ ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk_ge)
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos ρ) hk_real
  set n : ℕ := ⌊(k : ℝ) ^ (1 / ρ)⌋₊
  have hNn : N ≤ n := Nat.le_floor <|
    (by rw [← Real.rpow_mul hN_pos.le, mul_one_div_cancel hρ.ne', Real.rpow_one] :
      (N : ℝ) = ((N : ℝ) ^ ρ) ^ (1 / ρ)).le.trans
      (Real.rpow_le_rpow (by positivity) hk_real (by positivity))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (le_trans hN hNn)
  have hk_inv : ((k : ℝ) ^ (1 / ρ)) ^ ρ = (k : ℝ) := by
    rw [← Real.rpow_mul hk_pos.le, one_div_mul_cancel hρ.ne', Real.rpow_one]
  have hnρ_le_k : (n : ℝ) ^ ρ ≤ (k : ℝ) :=
    (Real.rpow_le_rpow (Nat.cast_nonneg n) (Nat.floor_le (by positivity)) hρ.le).trans_eq hk_inv
  have hk_le_floor : k ≤ ⌊((n + 1 : ℝ) ^ ρ)⌋₊ := Nat.le_floor <|
    hk_inv.symm.le.trans (Real.rpow_le_rpow (by positivity) (Nat.lt_floor_add_one _).le hρ.le)
  exact ⟨n, hNn, lt_of_lt_of_le (Nat.pos_of_ne_zero hfk_ne)
    (thickPairCount_le_thickPairCountTwo (s := s) (lambdaParam_pos hp hp1).le
      (sub_nonneg.mpr hε1) hk_le_floor (Real.rpow_pos_of_pos hn_pos ρ) hnρ_le_k)⟩

/-- Pointwise decomposition underlying **Equation (4.5)** (`eq:4.5`,
`Hu-Song-Zhou-11-4.tex:497-499`). -/
private theorem exists_mem_Icc_of_le_add {X Y ε q : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hε : 0 < ε) (hq : 0 < q) (hsum : q ≤ X + Y) :
    ∃ r ∈ Finset.Icc 0 ⌊1 / ε⌋₊, (r : ℝ) * ε * q ≤ X ∧ (1 - ((r : ℝ) + 1) * ε) * q ≤ Y := by
  set r : ℕ := min ⌊1 / ε⌋₊ ⌊X / (ε * q)⌋₊
  refine ⟨r, Finset.mem_Icc.mpr ⟨Nat.zero_le r, min_le_left _ _⟩, ?_, ?_⟩
  · have hr_le := (Nat.cast_le.mpr (min_le_right ⌊1 / ε⌋₊ ⌊X / (ε * q)⌋₊)).trans
      (Nat.floor_le (by positivity : 0 ≤ X / (ε * q)))
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right hr_le (by positivity)).trans_eq
      (div_mul_cancel₀ X (by positivity))
  · rcases le_or_gt ⌊1 / ε⌋₊ ⌊X / (ε * q)⌋₊ with hle | hgt
    · have hr_eq : r = ⌊1 / ε⌋₊ := min_eq_left hle
      have h2 : 1 < ((r : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp (hr_eq ▸ Nat.lt_floor_add_one (1 / ε))
      exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hq.le).trans hY
    · have hr_eq : r = ⌊X / (ε * q)⌋₊ := min_eq_right hgt.le
      have h2 : X < ((r : ℝ) + 1) * (ε * q) :=
        (div_lt_iff₀ (by positivity)).mp (hr_eq ▸ Nat.lt_floor_add_one (X / (ε * q)))
      nlinarith

/-- **Equation (4.5)** (`eq:4.5`, `Hu-Song-Zhou-11-4.tex:497-499`):
for non-negative random variables $X, Y$, $\epsilon > 0$, and $q > 0$,
$\{X + Y \ge q\} \subseteq \bigcup_{r=0}^{\lfloor 1/\epsilon \rfloor}
\{X \ge r \epsilon q,\; Y \ge (1 - (r + 1)\epsilon) q\}$. -/
theorem sum_ge_subset_iUnion_ge {Ω : Type*} {X Y : Ω → ℝ}
    (hX : ∀ ω, 0 ≤ X ω) (hY : ∀ ω, 0 ≤ Y ω) {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) :
    {ω : Ω | q ≤ X ω + Y ω} ⊆
      ⋃ r ∈ Finset.Icc 0 ⌊1 / ε⌋₊,
        {ω : Ω | (r : ℝ) * ε * q ≤ X ω ∧ (1 - ((r : ℝ) + 1) * ε) * q ≤ Y ω} := fun ω hω ↦ by
  obtain ⟨r, hr, h1, h2⟩ := exists_mem_Icc_of_le_add (hX ω) (hY ω) hε hq hω
  exact Set.mem_biUnion hr ⟨h1, h2⟩

/-- Extension of the uniform two-site total local time tail bound (`Preliminaries.lean`) to all
nonzero `z : ℤ` and all real thresholds `a : ℝ` (with `+ 1` for the time-`0` visit). -/
private theorem exists_prob_one_add_twoSite_ge_le_all_ne_zero {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ C > 0, ∀ z : ℤ, z ≠ 0 → ∀ a : ℝ,
      (walkLaw0 p).real
          {w : ℕ → ℤ | a ≤ (1 + totalLocalTimeNat w 0 + totalLocalTimeNat w z : ℝ)} ≤
        C * ((2 * qParam p + (hParam p) ^ (1 / 2 : ℝ)) /
          (1 + (hParam p) ^ (1 / 2 : ℝ))) ^ a := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_prob_totalLocalTimeNat_zero_add_ge_le_uniform hp hp1
  set ρ₁ : ℝ := (2 * qParam p + (hParam p) ^ (1 / 2 : ℝ)) / (1 + (hParam p) ^ (1 / 2 : ℝ))
  have hh_pos : 0 < hParam p := hParam_pos (by linarith) hp1
  have hsh_pos : 0 < (hParam p) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hh_pos _
  have h2q_pos : 0 < 2 * qParam p := two_mul_qParam_pos hp1
  have h2q_lt : 2 * qParam p < 1 := two_mul_qParam_lt_one hp
  have hρ₁_pos : 0 < ρ₁ := by dsimp [ρ₁]; positivity
  have hρ₁_lt : ρ₁ < 1 := by dsimp [ρ₁]; rw [div_lt_one (by linarith)]; linarith
  have hmeas_sum : ∀ y : ℤ, Measurable fun w : ℕ → ℤ ↦
      (totalLocalTimeNat w 0 + totalLocalTimeNat w y : ℝ) := fun y ↦
    (Measurable.of_discrete.comp (measurable_totalLocalTimeNat 0)).add
      (Measurable.of_discrete.comp (measurable_totalLocalTimeNat y))
  have hbound_ne : ∀ z : ℤ, z ≠ 0 → ∀ u : ℝ, 0 ≤ u →
      (walkLaw0 p).real {w : ℕ → ℤ | u ≤ (totalLocalTimeNat w 0 + totalLocalTimeNat w z : ℝ)} ≤
        C₀ * ρ₁ ^ u := by
    intro z hz u hu
    rcases lt_or_gt_of_ne hz with hz_neg | hz_pos
    · set y : ℤ := -z; have hy_pos : 0 < y := by omega
      let B : Set (ℕ → ℤ) := {w : ℕ → ℤ | u ≤ (totalLocalTimeNat w 0 + totalLocalTimeNat w y : ℝ)}
      have hBm : MeasurableSet B := measurableSet_Ici.preimage (hmeas_sum y)
      have htrans : (walkLaw0 p).real
          {w : ℕ → ℤ | u ≤ (totalLocalTimeNat w 0 + totalLocalTimeNat w z : ℝ)} =
          (walkLaw p y).real B := by
        have hlaw : walkLaw0 p = (walkLaw p y).map (fun w n ↦ w n + (-y)) := by
          simpa only [walkLaw0_apply, add_neg_cancel] using (walkLaw_map_add p y (-y)).symm
        have hEm : MeasurableSet {w : ℕ → ℤ |
            u ≤ (totalLocalTimeNat w 0 + totalLocalTimeNat w z : ℝ)} :=
          measurableSet_Ici.preimage (hmeas_sum z)
        have hpre : (fun (w : ℕ → ℤ) (n : ℕ) ↦ w n + (-y)) ⁻¹'
            {w : ℕ → ℤ | u ≤ (totalLocalTimeNat w 0 + totalLocalTimeNat w z : ℝ)} = B := by
          ext w
          have h1 : totalLocalTimeNat (fun n ↦ w n + (-y)) 0 = totalLocalTimeNat w y := by
            simp only [totalLocalTimeNat_def, add_neg_eq_zero]
          have h2 : totalLocalTimeNat (fun n ↦ w n + (-y)) z = totalLocalTimeNat w 0 := by
            simp only [totalLocalTimeNat_def,
              show ∀ n, w n + (-y) = z ↔ w n = 0 from fun _ ↦ by omega]
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, B, h1, h2, add_comm]
        rw [hlaw, measureReal_def, measureReal_def, Measure.map_apply (by fun_prop) hEm, hpre]
      let τ : (ℕ → ℤ) → WithTop ℕ := hittingAfter (fun n s ↦ s n) {y} 0
      have hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ ℤ)) τ :=
        Filtration.adapted_piLE.isStoppingTime_hittingAfter MeasurableSet.of_discrete
      let θ : (ℕ → ℤ) → (ℕ → ℤ) := stoppedValue (fun n ↦ (shift ℤ)^[n]) τ
      have hθm : Measurable θ :=
        measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n) hτ.measurable'
      have hsmul := Measure.markovChainLaw_restrict_map_stoppedValue_shift_iterate_eq_smul
        (Measure.dirac 0) (integerWalk p) hτ MeasurableSet.univ (y := y) (fun s hs ↦ by
          obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hs.2
          have ht' : τ s = (t : WithTop ℕ) := ht.symm
          rw [show stoppedValue (fun n s ↦ s n) τ s = s t by simp [stoppedValue, ht', untopA_coe']]
          simpa [τ, ht', untopA_coe'] using hittingAfter_mem_set_of_ne_top
            (u := fun n (s : ℕ → ℤ) ↦ s n) (s := {y}) (n := 0) (ω := s) hs.2)
      have hfactor :
          (walkLaw0 p).real ({s : ℕ → ℤ | τ s ≠ ⊤} ∩ θ ⁻¹' B) = (walkLaw p y).real B := by
        have heq : walkLaw0 p ({s : ℕ → ℤ | τ s ≠ ⊤} ∩ θ ⁻¹' B) =
            walkLaw0 p {s : ℕ → ℤ | τ s ≠ ⊤} * walkLaw p y B := by
          rw [Set.inter_comm, ← Measure.restrict_apply (hBm.preimage hθm),
            ← Measure.map_apply hθm hBm, walkLaw0_def, walkLaw_def]
          simpa only [Set.univ_inter, θ, smul_apply, smul_eq_mul] using
            congrArg (fun μ : Measure (ℕ → ℤ) ↦ μ B) hsmul
        rw [measureReal_def, heq, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
          walkLaw_hittingAfter_singleton_ne_top_real_of_le hp hp1 hy_pos.le, one_mul]
      have hsub_ae : ({s : ℕ → ℤ | τ s ≠ ⊤} ∩ θ ⁻¹' B : Set (ℕ → ℤ)) ≤ᵐ[walkLaw0 p] B := by
        have hfin := integerWalk_ae_forall_finite_setOf_eq p (ne_of_gt hp) (Measure.dirac 0)
        rw [← walkLaw0_def] at hfin
        filter_upwards [hfin] with s hfs ⟨hne, hθB⟩
        obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hne
        have ht' : τ s = (t : WithTop ℕ) := ht.symm
        have hle_site (x : ℤ) : totalLocalTimeNat (θ s) x ≤ totalLocalTimeNat s x := by
          rw [totalLocalTimeNat_def, totalLocalTimeNat_def,
            ← Set.ncard_image_of_injective (f := fun m : ℕ ↦ m + t) _
              (fun _ _ h ↦ Nat.add_right_cancel h)]
          refine Set.ncard_le_ncard ?_ ((hfs x).subset fun _ hk ↦ hk.2)
          rintro _ ⟨m, ⟨hm0, hmx⟩, rfl⟩
          exact ⟨Nat.add_pos_left hm0 t, by simpa [θ, stoppedValue, ht', untopA_coe'] using hmx⟩
        exact (show u ≤ (totalLocalTimeNat (θ s) 0 + totalLocalTimeNat (θ s) y : ℝ) from hθB).trans
          (by exact_mod_cast Nat.add_le_add (hle_site 0) (hle_site y))
      rw [htrans, ← hfactor]
      exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)).trans
        (hC₀ y hy_pos u hu)
    · exact hC₀ z hz_pos u hu
  refine ⟨max C₀ 1 * ρ₁⁻¹, by positivity, fun z hz a ↦ ?_⟩
  by_cases ha : 1 ≤ a
  · rw [show {w : ℕ → ℤ | a ≤ (1 + totalLocalTimeNat w 0 + totalLocalTimeNat w z : ℝ)} =
        {w : ℕ → ℤ | a - 1 ≤ (totalLocalTimeNat w 0 + totalLocalTimeNat w z : ℝ)} by
      ext w; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith]
    refine (hbound_ne z hz (a - 1) (by linarith)).trans ?_
    rw [sub_eq_add_neg, Real.rpow_add hρ₁_pos, Real.rpow_neg_one,
      show C₀ * (ρ₁ ^ a * ρ₁⁻¹) = (C₀ * ρ₁⁻¹) * ρ₁ ^ a by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr hρ₁_pos.le))
      (Real.rpow_pos_of_pos hρ₁_pos a).le
  · push Not at ha
    have hpow_ge : ρ₁ ≤ ρ₁ ^ a := by
      conv_lhs => rw [← Real.rpow_one ρ₁]
      exact Real.rpow_le_rpow_of_exponent_ge hρ₁_pos hρ₁_lt.le ha.le
    have h1_le : 1 ≤ ρ₁⁻¹ * ρ₁ ^ a := by
      rw [← inv_mul_cancel₀ hρ₁_pos.ne']
      exact mul_le_mul_of_nonneg_left hpow_ge (inv_nonneg.mpr hρ₁_pos.le)
    exact (walkLaw_real_le_one' p 0 _).trans
      ((by linarith : (1 : ℝ) ≤ 1 * (ρ₁⁻¹ * ρ₁ ^ a)).trans
        ((mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans_eq (by ring)))

/-- Time-reversal identity for `walkLaw0 p` via `Measure.infinitePi`. -/
private theorem walkLaw0_reversed_prefix_count_eq (p : unitInterval) (i : ℕ) (z : ℤ) (a : ℝ) :
    walkLaw0 p {s : ℕ → ℤ |
        a ≤ (((Finset.range i).filter fun l ↦ s (i - l) - s i ∈ ({0, z} : Finset ℤ)).card : ℝ)} =
      walkLaw0 p {s : ℕ → ℤ |
        a ≤ (((Finset.range i).filter fun l ↦ s l ∈ ({0, -z} : Finset ℤ)).card : ℝ)} := by
  let μ : Measure ℤ := bernoulliMeasure (1 : ℤ) (-1 : ℤ) p
  let P : Measure (ℕ → ℤ) := Measure.infinitePi fun _ : ℕ ↦ μ
  let S : ℕ → (ℕ → ℤ) → ℤ := fun n ω ↦ 0 + ∑ k ∈ Finset.range n, ω k
  have hwalk : IsAsymmetricSimpleRandomWalk P p 0 (fun k ω ↦ ω k) S :=
    { measurable_step := fun n ↦ measurable_pi_apply n
      indep_step := iIndepFun_infinitePi (fun _ ↦ measurable_id)
      hasLaw_step := fun n ↦ ⟨(measurable_pi_apply n).aemeasurable,
        Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ μ) n⟩
      walk_eq := fun _ _ ↦ rfl }
  have hS_meas : Measurable (fun (ω : ℕ → ℤ) (n : ℕ) ↦ S n ω) :=
    measurable_pi_iff.mpr fun n ↦ measurable_const.add
      (Finset.measurable_sum (Finset.range n) fun k _ ↦ measurable_pi_apply k)
  let A₁ : Set (ℕ → ℤ) := {s : ℕ → ℤ |
    a ≤ (((Finset.range i).filter fun l ↦ s (i - l) - s i ∈ ({0, z} : Finset ℤ)).card : ℝ)}
  let A₂ : Set (ℕ → ℤ) := {s : ℕ → ℤ |
    a ≤ (((Finset.range i).filter fun l ↦ s l ∈ ({0, -z} : Finset ℤ)).card : ℝ)}
  have hA₁m : MeasurableSet A₁ := Filtration.piLE.le i _
    (measurableSet_piLE_of_eqOn_Iic fun s₁ s₂ h ↦ by
      have hc : ((Finset.range i).filter fun l ↦ s₁ (i - l) - s₁ i ∈ ({0, z} : Finset ℤ)) =
          ((Finset.range i).filter fun l ↦ s₂ (i - l) - s₂ i ∈ ({0, z} : Finset ℤ)) := by
        ext l; simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
        intro _; rw [h i le_rfl, h (i - l) (Nat.sub_le i l)]
      simp only [A₁, Set.mem_ofPred_eq, hc])
  have hA₂m : MeasurableSet A₂ := Filtration.piLE.le i _
    (measurableSet_piLE_of_eqOn_Iic fun s₁ s₂ h ↦ by
      have hc : ((Finset.range i).filter fun l ↦ s₁ l ∈ ({0, -z} : Finset ℤ)) =
          ((Finset.range i).filter fun l ↦ s₂ l ∈ ({0, -z} : Finset ℤ)) := by
        ext l; simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
        intro hl; rw [h l hl.le]
      simp only [A₂, Set.mem_ofPred_eq, hc])
  rw [walkLaw0_apply, ← hwalk.hasLaw_walkLaw.map_eq, Measure.map_apply hS_meas hA₁m,
    Measure.map_apply hS_meas hA₂m]
  let e : ℕ ≃ ℕ :=
    { toFun := fun k ↦ if k < i then i - 1 - k else k
      invFun := fun k ↦ if k < i then i - 1 - k else k
      left_inv := fun k ↦ by dsimp only; split_ifs <;> omega
      right_inv := fun k ↦ by dsimp only; split_ifs <;> omega }
  have hS_rev : ∀ (ω : ℕ → ℤ) (l : ℕ), l ≤ i →
      S l (MeasurableEquiv.piCongrLeft (fun _ : ℕ ↦ ℤ) e ω) = S i ω - S (i - l) ω := by
    intro ω l hli
    have hev : ∀ k : ℕ, MeasurableEquiv.piCongrLeft (fun _ : ℕ ↦ ℤ) e ω k = ω (e.symm k) :=
      fun k ↦ by simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    simp only [S, zero_add, hev]
    have hsum1 : ∑ k ∈ Finset.range l, ω (e.symm k) = ∑ m ∈ Finset.Ico (i - l) i, ω m :=
      Finset.sum_bij (fun k _ ↦ i - 1 - k)
        (fun _ hk ↦ Finset.mem_Ico.mpr (by rw [Finset.mem_range] at hk; omega))
        (fun _ hk₁ _ hk₂ _ ↦ by rw [Finset.mem_range] at hk₁ hk₂; omega)
        (fun m hm ↦ ⟨i - 1 - m, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hm; omega),
          by rw [Finset.mem_Ico] at hm; omega⟩)
        (fun k hk ↦ by rw [Finset.mem_range] at hk; simp [e, show k < i by omega])
    linarith [Finset.sum_range_add_sum_Ico ω (Nat.sub_le i l)]
  have hpre_eq : (fun ω n ↦ S n ω) ⁻¹' A₁ =
      (MeasurableEquiv.piCongrLeft (fun _ : ℕ ↦ ℤ) e) ⁻¹' ((fun ω n ↦ S n ω) ⁻¹' A₂) := by
    ext ω
    have hc : ((Finset.range i).filter fun l ↦ S (i - l) ω - S i ω ∈ ({0, z} : Finset ℤ)) =
        ((Finset.range i).filter fun l ↦
          S l (MeasurableEquiv.piCongrLeft (fun _ : ℕ ↦ ℤ) e ω) ∈ ({0, -z} : Finset ℤ)) := by
      ext l; simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
      intro hl; rw [hS_rev ω l hl.le]; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    simp only [Set.mem_preimage, A₁, A₂, Set.mem_ofPred_eq, hc]
  rw [hpre_eq, ← Measure.map_apply (MeasurableEquiv.measurable _) (hA₂m.preimage hS_meas),
    Measure.infinitePi_map_piCongrLeft (μ := fun _ : ℕ ↦ μ) e]

private theorem prob_range_two_le_one_add {p : unitInterval} (hp : 1 / 2 < (p : ℝ))
    (N : ℕ) (z : ℤ) (a : ℝ) :
    (walkLaw0 p).real
        {w : ℕ → ℤ | a ≤ (((Finset.range N).filter fun l ↦ w l ∈ ({0, z} : Finset ℤ)).card : ℝ)} ≤
      (walkLaw0 p).real
        {w : ℕ → ℤ | a ≤ (1 + totalLocalTimeNat w 0 + totalLocalTimeNat w z : ℝ)} := by
  have hf := integerWalk_ae_forall_finite_setOf_eq p (ne_of_gt hp) (Measure.dirac 0)
  rw [← walkLaw0_def] at hf; rw [measureReal_def, measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hf] with w hwf hw
  have hsub1 : ((Finset.range N).filter fun l ↦ w l ∈ ({0, z} : Finset ℤ)) ⊆
      insert 0 (((Finset.Ioc 0 N).filter fun l ↦ w l = 0) ∪
        ((Finset.Ioc 0 N).filter fun l ↦ w l = z)) := by
    intro l hl
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_union, Finset.mem_Ioc] at hl ⊢
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · exact Or.inl rfl
    · rcases hl.2 with h1 | h2
      · exact Or.inr (Or.inl ⟨⟨hl0, hl.1.le⟩, h1⟩)
      · exact Or.inr (Or.inr ⟨⟨hl0, hl.1.le⟩, h2⟩)
  have h1 := (Finset.card_le_card hsub1).trans
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) 1))
  have h2 := localTime_le_totalLocalTimeNat (s := w) (z := 0) N ((hwf 0).subset fun _ hk ↦ hk.2)
  have h3 := localTime_le_totalLocalTimeNat (s := w) (z := z) N ((hwf z).subset fun _ hk ↦ hk.2)
  rw [localTime_def] at h2 h3
  exact hw.trans (by exact_mod_cast (by omega : ((Finset.range N).filter
    fun l ↦ w l ∈ ({0, z} : Finset ℤ)).card ≤ 1 + totalLocalTimeNat w 0 + totalLocalTimeNat w z))

/-- Single-pair bound inside the proof of Equation (4.6) (`Hu-Song-Zhou-11-4.tex:501-520`). -/
private theorem prob_thickPair_single_le {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {ε ρ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hεδ : 1 + deltaParam p / 2 < (1 + deltaParam p) * (1 - ε) ^ 2)
    (hρ0 : 0 < ρ) :
    ∃ C_pair > 0, ∀ n : ℕ, 1 ≤ n →
      ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ ⌊((n + 1 : ℝ) ^ ρ)⌋₊ →
        (walkLaw0 p).real {s : ℕ → ℤ |
          (1 - ε) * lambdaParam p * Real.log ((n : ℝ) ^ ρ) ≤
            (min (localTime s (s i) ⌊((n + 1 : ℝ) ^ ρ)⌋₊)
              (localTime s (s j) ⌊((n + 1 : ℝ) ^ ρ)⌋₊) : ℝ) ∧
          notInOpenSlice s i j ∧ s i ≠ s j} ≤
        C_pair * (n : ℝ) ^ (-ρ * (1 + deltaParam p / 2)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_prob_one_add_twoSite_ge_le_all_ne_zero hp hp1
  set ρ₁ : ℝ := (2 * qParam p + (hParam p) ^ (1 / 2 : ℝ)) / (1 + (hParam p) ^ (1 / 2 : ℝ))
  have hh_pos : 0 < hParam p := hParam_pos (by linarith) hp1
  have h2q_pos : 0 < 2 * qParam p := two_mul_qParam_pos hp1
  have hlog2q_ne : Real.log (2 * qParam p) ≠ 0 :=
    (Real.log_neg h2q_pos (two_mul_qParam_lt_one hp)).ne
  have hρ₁_pos : 0 < ρ₁ := by
    dsimp [ρ₁]; have := Real.rpow_pos_of_pos hh_pos (1 / 2 : ℝ); positivity
  have hlam_pos : 0 < lambdaParam p := lambdaParam_pos hp hp1
  set R : ℕ := ⌊1 / ε⌋₊; set C_pair : ℝ := ((R + 1 : ℕ) : ℝ) * C₁ ^ 2
  refine ⟨C_pair, mul_pos (Nat.cast_pos.mpr (Nat.succ_pos R)) (sq_pos_of_pos hC₁_pos),
    fun n hn i j hi1 hij hjM ↦ ?_⟩
  set M : ℕ := ⌊((n + 1 : ℝ) ^ ρ)⌋₊
  set q : ℝ := 2 * (1 - ε) * lambdaParam p * Real.log ((n : ℝ) ^ ρ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp only [Nat.cast_one, Real.one_rpow, mul_one]
    have hC₁_ge1 : 1 ≤ C₁ := by
      have h0 := hC₁ 1 one_ne_zero 0; simp only [Real.rpow_zero, mul_one] at h0
      have huniv : {w : ℕ → ℤ |
          (0 : ℝ) ≤ (1 + totalLocalTimeNat w 0 + totalLocalTimeNat w 1 : ℝ)} = Set.univ := by
        ext w; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; positivity
      rwa [huniv, probReal_univ] at h0
    have hR1 : (1 : ℝ) ≤ ((R + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos R)
    exact (walkLaw_real_le_one' p 0 _).trans (by dsimp [C_pair]; nlinarith)
  · have hq_pos : 0 < q := by
      dsimp [q]; rw [Real.log_rpow hn_pos]
      have : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2); positivity
    let Z : Finset ℤ := (Finset.Icc (-((j - i : ℕ) : ℤ)) ((j - i : ℕ) : ℤ)).erase 0
    let E1 : ℤ → ℝ → Set (ℕ → ℤ) := fun z a ↦
      {s : ℕ → ℤ | a ≤ (((Finset.range i).filter
        fun l ↦ s (i - l) - s i ∈ ({0, z} : Finset ℤ)).card : ℝ)}
    let E2 : ℤ → Set (ℕ → ℤ) := fun z ↦ {w : ℕ → ℤ | w (j - i) - w 0 = z}
    let E3 : ℤ → ℝ → Set (ℕ → ℤ) := fun z b ↦
      {w : ℕ → ℤ | b ≤ (((Finset.range (M - j + 1)).filter
        fun l ↦ w l - w 0 ∈ ({0, -z} : Finset ℤ)).card : ℝ)}
    have hsub_ae : {s : ℕ → ℤ |
          (1 - ε) * lambdaParam p * Real.log ((n : ℝ) ^ ρ) ≤
            (min (localTime s (s i) M) (localTime s (s j) M) : ℝ) ∧
          notInOpenSlice s i j ∧ s i ≠ s j} ≤ᵐ[walkLaw0 p]
        (⋃ z ∈ (Z : Set ℤ), ⋃ r ∈ (Finset.Icc 0 R : Set ℕ),
          (E1 z ((r : ℝ) * ε * q) ∩ (shift ℤ)^[i] ⁻¹' E2 z ∩
            (shift ℤ)^[j] ⁻¹' E3 z ((1 - ((r : ℝ) + 1) * ε) * q)) : Set (ℕ → ℤ)) := by
      filter_upwards [ae_init_and_unit_steps_walkLaw p 0] with s ⟨_, hstep⟩ ⟨hmin, hopen, hne⟩
      set z : ℤ := s j - s i
      have hz_mem : z ∈ Z := Finset.mem_erase.mpr
        ⟨sub_ne_zero.mpr hne.symm,
          Finset.mem_Icc.mpr (abs_le.mp (abs_sub_le_of_unit_steps hstep i j hij.le))⟩
      let Xn : ℕ := ((Finset.range i).filter fun l ↦ s (i - l) - s i ∈ ({0, z} : Finset ℤ)).card
      let Yn : ℕ := ((Finset.range (M - j + 1)).filter
        fun l ↦ s (j + l) - s j ∈ ({0, -z} : Finset ℤ)).card
      have hloc_sum : localTime s (s i) M + localTime s (s j) M ≤ Xn + Yn := by
        let U : Finset ℕ := (Finset.Ioc 0 M).filter fun k ↦ s k = s i ∨ s k = s j
        have hU_eq : U.card = localTime s (s i) M + localTime s (s j) M := by
          rw [localTime_def, localTime_def, ← Finset.card_union_of_disjoint]
          · congr 1; ext k; simp only [U, Finset.mem_union, Finset.mem_filter]; tauto
          · rw [Finset.disjoint_left]; intro k h1 h2
            simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
        have hU_sub : U ⊆
            ((Finset.range i).filter fun l ↦ s (i - l) - s i ∈ ({0, z} : Finset ℤ)).image
              (fun l ↦ i - l) ∪
            ((Finset.range (M - j + 1)).filter fun l ↦ s (j + l) - s j ∈ ({0, -z} : Finset ℤ)).image
              (fun l ↦ j + l) := by
          intro k hk; simp only [U, Finset.mem_filter, Finset.mem_Ioc] at hk
          rcases hk with ⟨⟨hk0, hkM⟩, hsk⟩
          by_cases hki : k ≤ i
          · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i - k, ?_, by omega⟩)
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
            refine ⟨by omega, ?_⟩
            rw [show i - (i - k) = k by omega]; rcases hsk with h1 | h2 <;> [left; right] <;> omega
          · have hjk : j ≤ k := by
              by_contra! hkj; have := (notInOpenSlice_def _ _ _).mp hopen k (by omega) hkj
              rcases hsk with h1 | h2 <;> [exact this.1 h1; exact this.2 h2]
            refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k - j, ?_, by omega⟩)
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
            refine ⟨by omega, ?_⟩
            rw [show j + (k - j) = k by omega]; rcases hsk with h1 | h2 <;> [right; left] <;> omega
        rw [← hU_eq]; exact (Finset.card_le_card hU_sub).trans
          ((Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le Finset.card_image_le))
      have hq_le : q ≤ (Xn : ℝ) + (Yn : ℝ) := by
        have h1 : (min (localTime s (s i) M) (localTime s (s j) M) : ℝ) ≤
            (localTime s (s i) M : ℝ) := by exact_mod_cast min_le_left _ _
        have h2 : (min (localTime s (s i) M) (localTime s (s j) M) : ℝ) ≤
            (localTime s (s j) M : ℝ) := by exact_mod_cast min_le_right _ _
        exact (show q ≤ (localTime s (s i) M : ℝ) + (localTime s (s j) M : ℝ) by
          dsimp [q]; linarith).trans (by exact_mod_cast hloc_sum)
      obtain ⟨r, hr, hr1, hr2⟩ := exists_mem_Icc_of_le_add (Nat.cast_nonneg Xn) (Nat.cast_nonneg Yn)
        hε0 hq_pos hq_le
      refine Set.mem_biUnion hz_mem (Set.mem_biUnion hr ⟨⟨hr1, ?_⟩, ?_⟩)
      · simp only [Set.mem_preimage, E2, Set.mem_ofPred_eq, shift_iterate_apply, zero_add,
          Nat.sub_add_cancel hij.le]; rfl
      · simp only [Set.mem_preimage, E3, Set.mem_ofPred_eq, shift_iterate_apply, zero_add]
        simpa only [Yn, add_comm j] using hr2
    have hE2m : ∀ z : ℤ, MeasurableSet (E2 z) := fun z ↦ Filtration.piLE.le (j - i) _
      (measurableSet_piLE_of_eqOn_Iic fun s₁ s₂ h ↦ by
        simp only [E2, Set.mem_ofPred_eq, h (j - i) le_rfl, h 0 (Nat.zero_le _)])
    have hfactor : ∀ z ∈ Z, ∀ r ∈ Finset.Icc 0 R,
        (walkLaw0 p).real (E1 z ((r : ℝ) * ε * q) ∩ (shift ℤ)^[i] ⁻¹' E2 z ∩
          (shift ℤ)^[j] ⁻¹' E3 z ((1 - ((r : ℝ) + 1) * ε) * q)) =
        (walkLaw0 p).real (E1 z ((r : ℝ) * ε * q)) * (walkLaw0 p).real (E2 z) *
          (walkLaw0 p).real (E3 z ((1 - ((r : ℝ) + 1) * ε) * q)) := by
      intro z _ r _
      set a : ℝ := (r : ℝ) * ε * q; set b : ℝ := (1 - ((r : ℝ) + 1) * ε) * q
      have hE1_pi : MeasurableSet[Filtration.piLE i] (E1 z a) :=
        measurableSet_piLE_of_eqOn_Iic fun s₁ s₂ h ↦ by
          have hc : ((Finset.range i).filter fun l ↦ s₁ (i - l) - s₁ i ∈ ({0, z} : Finset ℤ)) =
              ((Finset.range i).filter fun l ↦ s₂ (i - l) - s₂ i ∈ ({0, z} : Finset ℤ)) := by
            ext l; simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
            intro _; rw [h i le_rfl, h (i - l) (Nat.sub_le i l)]
          simp only [E1, Set.mem_ofPred_eq, hc]
      have hE3m : MeasurableSet (E3 z b) := Filtration.piLE.le (M - j) _
        (measurableSet_piLE_of_eqOn_Iic fun s₁ s₂ h ↦ by
          have hc : ((Finset.range (M - j + 1)).filter fun l ↦ s₁ l - s₁ 0 ∈ ({0, -z} : Finset ℤ)) =
              ((Finset.range (M - j + 1)).filter fun l ↦ s₂ l - s₂ 0 ∈ ({0, -z} : Finset ℤ)) := by
            ext l; simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
            intro hl; rw [h 0 (Nat.zero_le _), h l (by omega)]
          simp only [E3, Set.mem_ofPred_eq, hc])
      have hE12_pi : MeasurableSet[Filtration.piLE j] (E1 z a ∩ (shift ℤ)^[i] ⁻¹' E2 z) :=
        (Filtration.piLE.mono hij.le _ hE1_pi).inter
          (measurableSet_piLE_of_eqOn_Iic fun s₁ s₂ h ↦ by
            simp only [Set.mem_preimage, E2, Set.mem_ofPred_eq, shift_iterate_apply, zero_add,
              Nat.sub_add_cancel hij.le, h j le_rfl, h i hij.le])
      rw [measureReal_def, walkLaw0_apply, walkLaw_inter_shift_const p 0 j hE12_pi hE3m
          (walkLaw_eq_walkLaw0_of_add_inv p hE3m fun _ _ ↦ by simp [E3]),
        walkLaw_inter_shift_const p 0 i hE1_pi (hE2m z)
          (walkLaw_eq_walkLaw0_of_add_inv p (hE2m z) fun _ _ ↦ by simp [E2]),
        ← walkLaw0_apply, ENNReal.toReal_mul, ENNReal.toReal_mul]; rfl
    have hE1_le : ∀ z ∈ Z, ∀ a : ℝ, (walkLaw0 p).real (E1 z a) ≤ C₁ * ρ₁ ^ a := fun z hz a ↦ by
      rw [measureReal_def, walkLaw0_reversed_prefix_count_eq p i z a, ← measureReal_def]
      exact (prob_range_two_le_one_add hp i (-z) a).trans
        (hC₁ (-z) (neg_ne_zero.mpr (Finset.mem_erase.mp hz).1) a)
    have hE3_le : ∀ z ∈ Z, ∀ b : ℝ, (walkLaw0 p).real (E3 z b) ≤ C₁ * ρ₁ ^ b := fun z hz b ↦ by
      have hae : ∀ᵐ w ∂walkLaw0 p, w ∈ E3 z b ↔ w ∈ {w : ℕ → ℤ |
          b ≤ (((Finset.range (M - j + 1)).filter
            fun l ↦ w l ∈ ({0, -z} : Finset ℤ)).card : ℝ)} := by
        filter_upwards [ae_init_and_unit_steps_walkLaw p 0] with w ⟨hw0, _⟩
        simp only [E3, Set.mem_ofPred_eq, hw0, sub_zero]
      rw [measureReal_def, measure_congr hae, ← measureReal_def]
      exact (prob_range_two_le_one_add hp (M - j + 1) (-z) b).trans
        (hC₁ (-z) (neg_ne_zero.mpr (Finset.mem_erase.mp hz).1) b)
    have hE2_sum : ∑ z ∈ Z, (walkLaw0 p).real (E2 z) ≤ 1 := by
      have hdisj : Set.PairwiseDisjoint (Z : Set ℤ) E2 := fun _ _ _ _ hne ↦ by
        rw [Function.onFun, Set.disjoint_iff]; rintro w ⟨h1, h2⟩; exact hne (h1.symm.trans h2)
      have heq : ∑ z ∈ Z, (walkLaw0 p).real (E2 z) = (walkLaw0 p).real (⋃ z ∈ Z, E2 z) := by
        rw [measureReal_def, measure_biUnion_finset hdisj fun z _ ↦ hE2m z,
          ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]; rfl
      exact heq.le.trans (walkLaw_real_le_one' p 0 _)
    have hρ₁_prod : ∀ r : ℕ,
        ρ₁ ^ ((r : ℝ) * ε * q) * ρ₁ ^ ((1 - ((r : ℝ) + 1) * ε) * q) ≤
          (n : ℝ) ^ (-ρ * (1 + deltaParam p / 2)) := fun r ↦ by
      rw [← Real.rpow_add hρ₁_pos,
        show (r : ℝ) * ε * q + (1 - ((r : ℝ) + 1) * ε) * q =
          2 * (1 - ε) ^ 2 * lambdaParam p * ρ * Real.log (n : ℝ) by
          dsimp [q]; rw [Real.log_rpow hn_pos]; ring,
        Real.rpow_def_of_pos hρ₁_pos, Real.rpow_def_of_pos hn_pos,
        show Real.log ρ₁ * (2 * (1 - ε) ^ 2 * lambdaParam p * ρ * Real.log (n : ℝ)) =
          -(1 + deltaParam p) * (1 - ε) ^ 2 * ρ * Real.log (n : ℝ) by
          dsimp [ρ₁]; rw [lambdaParam_def, deltaParam_def]; field_simp [hlog2q_ne]; ring]
      have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
      exact Real.exp_le_exp.mpr
        (by linarith [mul_le_mul_of_nonneg_right (by nlinarith :
          -(1 + deltaParam p) * (1 - ε) ^ 2 * ρ ≤ -ρ * (1 + deltaParam p / 2)) hlogn_nn])
    have hunion := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)).trans
      ((measureReal_biUnion_finset_le' Z _).trans (Finset.sum_le_sum fun _ _ ↦
        measureReal_biUnion_finset_le' (Finset.Icc 0 R) _))
    calc (walkLaw0 p).real _
        ≤ ∑ z ∈ Z, ∑ r ∈ Finset.Icc 0 R,
            (walkLaw0 p).real (E1 z ((r : ℝ) * ε * q)) * (walkLaw0 p).real (E2 z) *
              (walkLaw0 p).real (E3 z ((1 - ((r : ℝ) + 1) * ε) * q)) :=
          hunion.trans (le_of_eq (Finset.sum_congr rfl fun z hz ↦
            Finset.sum_congr rfl fun r hr ↦ hfactor z hz r hr))
      _ ≤ ∑ z ∈ Z, ∑ _r ∈ Finset.Icc 0 R,
            (walkLaw0 p).real (E2 z) * (C₁ ^ 2 * (n : ℝ) ^ (-ρ * (1 + deltaParam p / 2))) := by
          refine Finset.sum_le_sum fun z hz ↦ Finset.sum_le_sum fun r _ ↦ ?_
          have h13 : (walkLaw0 p).real (E1 z ((r : ℝ) * ε * q)) *
              (walkLaw0 p).real (E3 z ((1 - ((r : ℝ) + 1) * ε) * q)) ≤
              C₁ ^ 2 * (n : ℝ) ^ (-ρ * (1 + deltaParam p / 2)) :=
            (mul_le_mul (hE1_le z hz _) (hE3_le z hz _) measureReal_nonneg (by positivity)).trans
              ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left (hρ₁_prod r) (by positivity)))
          rw [show (walkLaw0 p).real (E1 z ((r : ℝ) * ε * q)) * (walkLaw0 p).real (E2 z) *
              (walkLaw0 p).real (E3 z ((1 - ((r : ℝ) + 1) * ε) * q)) =
              (walkLaw0 p).real (E2 z) * ((walkLaw0 p).real (E1 z ((r : ℝ) * ε * q)) *
                (walkLaw0 p).real (E3 z ((1 - ((r : ℝ) + 1) * ε) * q))) by ring]
          exact mul_le_mul_of_nonneg_left h13 measureReal_nonneg
      _ = (∑ z ∈ Z, (walkLaw0 p).real (E2 z)) *
            (C_pair * (n : ℝ) ^ (-ρ * (1 + deltaParam p / 2))) := by
          simp only [Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul]
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [C_pair]; ring
      _ ≤ C_pair * (n : ℝ) ^ (-ρ * (1 + deltaParam p / 2)) :=
          (mul_le_mul_of_nonneg_right hE2_sum (by positivity)).trans_eq (one_mul _)

/-- **Equation (4.6)** (`eq:4.6`, `Hu-Song-Zhou-11-4.tex:501-529`):
for $1 / 2 < p < 1$, $\epsilon \in (0, 1)$ with $(1 + \delta)(1 - \epsilon)^2 > 1 + \delta / 2$,
and $\rho > 0$ with $\rho \delta / 2 > 1 + \delta$, there exists $C > 0$ such that for all
$n \ge 1$,
$\mathbf{P}(\mathrm{F}_{\lfloor (n+1)^\rho \rfloor, n^\rho} > 0) \le C n^{-(1 + \delta)}$. -/
theorem prob_thickPairCountTwo_pos_le {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {ε ρ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hεδ : 1 + deltaParam p / 2 < (1 + deltaParam p) * (1 - ε) ^ 2)
    (hρ0 : 0 < ρ) (hρδ : 1 + deltaParam p < ρ * deltaParam p / 2) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      (walkLaw0 p).real
          {s : ℕ → ℤ | 0 < thickPairCountTwo p ε ⌊((n + 1 : ℝ) ^ ρ)⌋₊ ((n : ℝ) ^ ρ) s} ≤
        C * (n : ℝ) ^ (-(1 + deltaParam p)) := by
  obtain ⟨C_pair, hC_pair_pos, hpair_bound⟩ := prob_thickPair_single_le hp hp1 hε0 hε1 hεδ hρ0
  have hlam_pos : 0 < lambdaParam p := lambdaParam_pos hp hp1
  set η : ℝ := ρ * deltaParam p / 2 - (1 + deltaParam p); have hη_pos : 0 < η := sub_pos.mpr hρδ
  set C : ℝ := C_pair * (2 : ℝ) ^ ρ * (2 * lambdaParam p * ρ) * ((2 : ℝ) ^ η / η)
  refine ⟨C, by dsimp [C]; positivity, fun n hn ↦ ?_⟩
  set M : ℕ := ⌊((n + 1 : ℝ) ^ ρ)⌋₊
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1n : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have h1M : 1 ≤ M := Nat.le_floor <|
    (by simp : ((1 : ℕ) : ℝ) = (1 : ℝ) ^ ρ).le.trans
      (Real.rpow_le_rpow zero_le_one (by linarith) hρ0.le)
  let J : ℕ → Finset ℕ := fun i ↦
    (Finset.Icc (i + 1) M).filter (fun j : ℕ ↦ (j : ℝ) ≤ (i : ℝ) + 2 * lambdaParam p * Real.log M)
  let Pij : ℕ → ℕ → Set (ℕ → ℤ) := fun i j ↦
    {s : ℕ → ℤ | (1 - ε) * lambdaParam p * Real.log ((n : ℝ) ^ ρ) ≤
        (min (localTime s (s i) M) (localTime s (s j) M) : ℝ) ∧
      notInOpenSlice s i j ∧ s i ≠ s j}
  have hsub_pos : {s : ℕ → ℤ | 0 < thickPairCountTwo p ε M ((n : ℝ) ^ ρ) s} ⊆
      ⋃ i ∈ (Finset.Icc 1 M : Set ℕ), ⋃ j ∈ (J i : Set ℕ), Pij i j := by
    intro s hs
    classical
    simp only [Set.mem_ofPred_eq, thickPairCountTwo_def] at hs
    obtain ⟨i, hi, hi_pos⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp hs
    obtain ⟨j, hj, hj_pos⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp hi_pos
    have hcond : s ∈ Pij i j := by
      by_contra hnot
      have h0 : (if (1 - ε) * lambdaParam p * Real.log ((n : ℝ) ^ ρ) ≤
          (min (localTime s (s i) M) (localTime s (s j) M) : ℝ) ∧
          notInOpenSlice s i j ∧ s i ≠ s j then 1 else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot
      omega
    exact Set.mem_biUnion hi (Set.mem_biUnion hj hcond)
  have hunion_ij : (walkLaw0 p).real {s : ℕ → ℤ | 0 < thickPairCountTwo p ε M ((n : ℝ) ^ ρ) s} ≤
      ∑ i ∈ Finset.Icc 1 M, ∑ j ∈ J i, (walkLaw0 p).real (Pij i j) :=
    (measureReal_mono hsub_pos (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le' (Finset.Icc 1 M) _).trans
        (Finset.sum_le_sum fun i _ ↦ measureReal_biUnion_finset_le' (J i) _))
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr h1M)
  have hJ_card : ∀ i : ℕ, ((J i).card : ℝ) ≤ 2 * lambdaParam p * Real.log (M : ℝ) := fun i ↦ by
    have hsubJ : J i ⊆ Finset.Icc (i + 1) (i + ⌊2 * lambdaParam p * Real.log (M : ℝ)⌋₊) := by
      intro j hj; simp only [J, Finset.mem_filter, Finset.mem_Icc] at hj ⊢
      have := Nat.le_floor (by rw [Nat.cast_sub (by omega : i ≤ j)]; linarith :
        ((j - i : ℕ) : ℝ) ≤ 2 * lambdaParam p * Real.log (M : ℝ))
      exact ⟨hj.1.1, by omega⟩
    exact (Nat.cast_le.mpr ((Finset.card_le_card hsubJ).trans (by rw [Nat.card_Icc]; omega))).trans
      (Nat.floor_le (by positivity))
  have hM_le2 : (M : ℝ) ≤ (2 * (n : ℝ)) ^ ρ := (Nat.floor_le (by positivity)).trans
    (Real.rpow_le_rpow (by positivity) (by linarith) hρ0.le)
  have hM_le : (M : ℝ) ≤ (2 : ℝ) ^ ρ * (n : ℝ) ^ ρ :=
    hM_le2.trans_eq (Real.mul_rpow (by norm_num) hn_pos.le)
  have hlogM_le : Real.log (M : ℝ) ≤ ρ * ((2 : ℝ) ^ η / η) * (n : ℝ) ^ η := by
    have h1 := Real.log_le_log (Nat.cast_pos.mpr h1M) hM_le2
    rw [Real.log_rpow (by positivity)] at h1
    have h2 := real_log_le_rpow_div (x := 2 * (n : ℝ)) (by positivity) hη_pos
    rw [Real.mul_rpow (by norm_num) hn_pos.le] at h2
    exact (h1.trans (mul_le_mul_of_nonneg_left h2 hρ0.le)).trans_eq (by ring)
  calc (walkLaw0 p).real {s : ℕ → ℤ | 0 < thickPairCountTwo p ε M ((n : ℝ) ^ ρ) s}
      ≤ ∑ i ∈ Finset.Icc 1 M, ∑ _j ∈ J i, C_pair * (n : ℝ) ^ (-ρ * (1 + deltaParam p / 2)) :=
        hunion_ij.trans (Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦
          hpair_bound n hn i j (Finset.mem_Icc.mp hi).1
            (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1; omega)
            (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).2)
    _ ≤ (M : ℝ) * (2 * lambdaParam p * Real.log (M : ℝ)) *
          (C_pair * (n : ℝ) ^ (-ρ * (1 + deltaParam p / 2))) := by
        refine (Finset.sum_le_sum (g := fun _ ↦ (2 * lambdaParam p * Real.log (M : ℝ)) *
          (C_pair * (n : ℝ) ^ (-ρ * (1 + deltaParam p / 2)))) fun i _ ↦ ?_).trans_eq (by
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring)
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hJ_card i) (by positivity)
    _ ≤ ((2 : ℝ) ^ ρ * (n : ℝ) ^ ρ) *
          (2 * lambdaParam p * (ρ * ((2 : ℝ) ^ η / η) * (n : ℝ) ^ η)) *
          (C_pair * (n : ℝ) ^ (-ρ * (1 + deltaParam p / 2))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hM_le
          (mul_le_mul_of_nonneg_left hlogM_le (by positivity)) (by positivity) (by positivity))
          (by positivity)
    _ = C * (n : ℝ) ^ (-(1 + deltaParam p)) := by
        rw [show ((2 : ℝ) ^ ρ * (n : ℝ) ^ ρ) *
            (2 * lambdaParam p * (ρ * ((2 : ℝ) ^ η / η) * (n : ℝ) ^ η)) *
            (C_pair * (n : ℝ) ^ (-ρ * (1 + deltaParam p / 2))) =
            C * ((n : ℝ) ^ ρ * (n : ℝ) ^ η * (n : ℝ) ^ (-ρ * (1 + deltaParam p / 2))) by
              dsimp [C]; ring,
          ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 2; dsimp [η]; ring

/-! ### 5. Lemma 3.3 (`lem:4.1`): Tail Decay and Eventual $D_n^\epsilon \cap E_n^\epsilon$ -/

private theorem tsum_rpow_neg_one_add_le {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 1 ≤ N) :
    (∑' k : ℕ, ((N + k : ℕ) : ℝ) ^ (-(1 + α))) ≤ (1 + 1 / α) * (N : ℝ) ^ (-α) := by
  have hstep : ∀ m : ℕ, 1 ≤ m →
      (((m + 1 : ℕ) : ℝ)) ^ (-(1 + α)) ≤ (m : ℝ) ^ (-α) / α - ((m + 1 : ℕ) : ℝ) ^ (-α) / α := by
    intro m hm; have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    let g : ℝ → ℝ := fun x ↦ -(x ^ (-α) / α)
    obtain ⟨c, ⟨hc1, hc2⟩, hslope⟩ := exists_hasDerivAt_eq_slope g (fun x ↦ x ^ (-(1 + α)))
      (by push_cast; linarith : (m : ℝ) < ((m + 1 : ℕ) : ℝ))
      (fun x hx ↦ (((Real.continuousAt_rpow_const x (-α)
        (Or.inl (lt_of_lt_of_le hm_pos hx.1).ne')).div_const α).neg).continuousWithinAt)
      (fun x hx ↦ by
        convert ((Real.hasDerivAt_rpow_const (x := x) (p := -α)
          (Or.inl (lt_trans hm_pos hx.1).ne')).div_const α).neg using 1
        rw [show -(1 + α) = -α - 1 by ring]; field_simp [hα.ne'])
    rw [show ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 by push_cast; ring, div_one] at hslope
    have hmono :=
      Real.rpow_le_rpow_of_nonpos (lt_trans hm_pos hc1) hc2.le (by linarith : -(1 + α) ≤ 0)
    dsimp [g] at hslope; linarith
  have hsum_all : Summable fun k : ℕ ↦ ((N + k : ℕ) : ℝ) ^ (-(1 + α)) := by
    simp_rw [Nat.add_comm N]
    exact (summable_nat_add_iff N).mpr (Real.summable_nat_rpow.mpr (by linarith))
  have hsum_tail : Summable fun k : ℕ ↦ ((N + (k + 1) : ℕ) : ℝ) ^ (-(1 + α)) := by
    simp_rw [show ∀ k : ℕ, N + (k + 1) = (k + 1) + N by omega]
    exact (summable_nat_add_iff 1).mpr ((summable_nat_add_iff N).mpr
      (Real.summable_nat_rpow.mpr (by linarith)))
  have htail_le : (∑' k : ℕ, ((N + (k + 1) : ℕ) : ℝ) ^ (-(1 + α))) ≤ (N : ℝ) ^ (-α) / α := by
    refine hsum_tail.tsum_le_of_sum_range_le fun L ↦ ?_
    have htele : ∀ L : ℕ, ∑ k ∈ Finset.range L, ((N + (k + 1) : ℕ) : ℝ) ^ (-(1 + α)) ≤
        (N : ℝ) ^ (-α) / α - ((N + L : ℕ) : ℝ) ^ (-α) / α := fun L ↦ by
      induction L with
      | zero => simp
      | succ L ih =>
        rw [Finset.sum_range_succ, show N + (L + 1) = (N + L) + 1 by omega]
        linarith [hstep (N + L) (by omega)]
    have : 0 ≤ ((N + L : ℕ) : ℝ) ^ (-α) / α := by positivity
    linarith [htele L]
  have hsplit := hsum_all.tsum_eq_zero_add; rw [Nat.add_zero] at hsplit; rw [hsplit]
  have h0_le :=
    Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hN) (by linarith : -(1 + α) ≤ -α)
  linarith [show (N : ℝ) ^ (-α) + (N : ℝ) ^ (-α) / α = (1 + 1 / α) * (N : ℝ) ^ (-α) by ring]

private theorem measureReal_biUnion_ge_rpow_le {p : unitInterval}
    {A : ℕ → Set (ℕ → ℤ)} {C α : ℝ} (hC : 0 < C) (hα : 0 < α) {M : ℕ} (hM : 1 ≤ M)
    (hbound : ∀ n ≥ M, (walkLaw0 p).real (A n) ≤ C * (n : ℝ) ^ (-(1 + α))) :
    (walkLaw0 p).real (⋃ n ≥ M, A n) ≤ C * (1 + 1 / α) * (M : ℝ) ^ (-α) := by
  have hunion_eq : (⋃ n ≥ M, A n) = ⋃ k : ℕ, A (M + k) := by
    ext s; simp only [Set.mem_iUnion]
    exact ⟨fun ⟨n, hn, hs⟩ ↦ ⟨n - M, by rwa [Nat.add_sub_of_le hn]⟩,
      fun ⟨k, hs⟩ ↦ ⟨M + k, Nat.le_add_right M k, hs⟩⟩
  have hsum : Summable fun k : ℕ ↦ C * ((M + k : ℕ) : ℝ) ^ (-(1 + α)) := by
    have hb : Summable fun k : ℕ ↦ ((M + k : ℕ) : ℝ) ^ (-(1 + α)) := by
      simp_rw [Nat.add_comm M]
      exact (summable_nat_add_iff M).mpr (Real.summable_nat_rpow.mpr (by linarith))
    exact hb.mul_left C
  have hle : walkLaw0 p (⋃ k : ℕ, A (M + k)) ≤
      ENNReal.ofReal (∑' k : ℕ, C * ((M + k : ℕ) : ℝ) ^ (-(1 + α))) :=
    (measure_iUnion_le _).trans ((tsum_le_tsum
      (g := fun k ↦ ENNReal.ofReal (C * ((M + k : ℕ) : ℝ) ^ (-(1 + α)))) fun k ↦ by
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
        exact ENNReal.ofReal_le_ofReal (hbound (M + k) (Nat.le_add_right M k))).trans_eq
      (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum).symm)
  rw [hunion_eq, measureReal_def]
  have h1 := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ by positivity))
  rw [tsum_mul_left] at h1
  refine h1.trans ?_
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (tsum_rpow_neg_one_add_le hα hM) hC.le

/-- **Lemma 3.3** (`lem:4.1`, `Hu-Song-Zhou-11-4.tex:386-390`):
for $1 / 2 < p < 1$, $\epsilon \in (0, 1)$ with $(1 + \delta)(1 - \epsilon)^2 > 1 + \delta / 2$,
and $\rho > 0$ with $\rho \delta / 2 > 1 + \delta$, there exists $C > 0$ such that for all
$N \ge 1$,
$\mathbf{P}(\bigcup_{n \ge N} (D_n^\epsilon \cap E_n^\epsilon)^c) \le
C N^{-(\epsilon \wedge (\delta / \rho))}$. -/
theorem lem_3_3_prob_iUnion_compl_eventD_inter_eventE_le {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {ε ρ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hεδ : 1 + deltaParam p / 2 < (1 + deltaParam p) * (1 - ε) ^ 2)
    (hρ0 : 0 < ρ) (hρδ : 1 + deltaParam p < ρ * deltaParam p / 2) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
      (walkLaw0 p).real (⋃ n ≥ N, (eventD p ε n ∩ eventE p ε n)ᶜ) ≤
        C * (N : ℝ) ^ (-(min ε (deltaParam p / ρ))) := by
  have hδ_pos : 0 < deltaParam p := deltaParam_pos hp hp1
  obtain ⟨C_D, hC_D_pos, hC_D⟩ := prob_compl_eventD_le hp hp1 hε0 hε1
  obtain ⟨C_E, hC_E_pos, hC_E⟩ := prob_thickPairCountTwo_pos_le hp hp1 hε0 hε1 hεδ hρ0 hρδ
  set C : ℝ := C_D * (1 + 1 / ε) + C_E * (1 + 1 / deltaParam p) * (2 : ℝ) ^ (deltaParam p)
  refine ⟨C, by dsimp [C]; positivity, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hsplit : (⋃ n ≥ N, (eventD p ε n ∩ eventE p ε n)ᶜ) ⊆
      (⋃ n ≥ N, (eventD p ε n)ᶜ) ∪ (⋃ n ≥ N, (eventE p ε n)ᶜ) := by
    intro s hs; simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union]
      at hs ⊢
    obtain ⟨n, hn, hnot⟩ := hs; rw [not_and_or] at hnot
    rcases hnot with hD | hE <;> [exact Or.inl ⟨n, hn, hD⟩; exact Or.inr ⟨n, hn, hE⟩]
  have hD_tail : (walkLaw0 p).real (⋃ n ≥ N, (eventD p ε n)ᶜ) ≤
      (C_D * (1 + 1 / ε)) * (N : ℝ) ^ (-ε) :=
    measureReal_biUnion_ge_rpow_le hC_D_pos hε0 hN fun n hn ↦ hC_D n (le_trans hN hn)
  have hE_tail : (walkLaw0 p).real (⋃ n ≥ N, (eventE p ε n)ᶜ) ≤
      (C_E * (1 + 1 / deltaParam p) * (2 : ℝ) ^ (deltaParam p)) *
        (N : ℝ) ^ (-(deltaParam p / ρ)) := by
    set M₀ : ℕ := ⌊(N : ℝ) ^ (1 / ρ)⌋₊
    have hM₀_ge1 : 1 ≤ M₀ :=
      Nat.le_floor (by simpa using Real.one_le_rpow hN1 (by positivity : 0 ≤ 1 / ρ))
    have hceil_le : ⌈(M₀ : ℝ) ^ ρ⌉₊ ≤ N := Nat.ceil_le.mpr <|
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) hρ0.le).trans_eq
        (by rw [← Real.rpow_mul hN_pos.le, one_div_mul_cancel hρ0.ne', Real.rpow_one])
    have hE_sub : (⋃ k ≥ N, (eventE p ε k)ᶜ) ⊆
        ⋃ n ≥ M₀, {s : ℕ → ℤ | 0 < thickPairCountTwo p ε ⌊((n + 1 : ℝ) ^ ρ)⌋₊ ((n : ℝ) ^ ρ) s} :=
      Set.Subset.trans (fun s hs ↦ by
        simp only [Set.mem_iUnion] at hs ⊢; obtain ⟨k, hk, hsk⟩ := hs
        exact ⟨k, le_trans hceil_le hk, hsk⟩)
        (iUnion_compl_eventE_subset hp hp1 hε1.le hρ0 hM₀_ge1)
    have h1 := (measureReal_mono hE_sub (measure_ne_top _ _)).trans
      (measureReal_biUnion_ge_rpow_le hC_E_pos hδ_pos hM₀_ge1 fun m hm ↦
        hC_E m (le_trans hM₀_ge1 hm))
    have hM₀_lower : (1 / 2) * (N : ℝ) ^ (1 / ρ) ≤ (M₀ : ℝ) := by
      have := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / ρ))
      have : (1 : ℝ) ≤ (M₀ : ℝ) := Nat.one_le_cast.mpr hM₀_ge1; linarith
    have hM₀_rpow : (M₀ : ℝ) ^ (-deltaParam p) ≤
        (2 : ℝ) ^ (deltaParam p) * (N : ℝ) ^ (-(deltaParam p / ρ)) :=
      (Real.rpow_le_rpow_of_nonpos (by positivity) hM₀_lower (by linarith)).trans_eq (by
        rw [Real.mul_rpow (by norm_num) (by positivity), one_div, Real.inv_rpow (by norm_num),
          Real.rpow_neg (by norm_num), inv_inv, ← Real.rpow_mul hN_pos.le]; congr 2; ring)
    exact h1.trans ((mul_le_mul_of_nonneg_left hM₀_rpow (by positivity)).trans_eq (by ring))
  have hmin1 :=
    Real.rpow_le_rpow_of_exponent_le hN1 (neg_le_neg (min_le_left ε (deltaParam p / ρ)))
  have hmin2 :=
    Real.rpow_le_rpow_of_exponent_le hN1 (neg_le_neg (min_le_right ε (deltaParam p / ρ)))
  exact (((measureReal_mono hsplit (measure_ne_top _ _)).trans (measureReal_union_le _ _)).trans
    (add_le_add (hD_tail.trans (mul_le_mul_of_nonneg_left hmin1 (by positivity)))
      (hE_tail.trans (mul_le_mul_of_nonneg_left hmin2 (by positivity))))).trans_eq
    (by dsimp [C]; ring)

/-- **Lemma 3.3, almost-sure form** (`lem:4.1`, `Hu-Song-Zhou-11-4.tex:391-394`):
for $1 / 2 < p < 1$ and $\epsilon \in (0, 1)$ with $(1 + \delta)(1 - \epsilon)^2 > 1 + \delta / 2$,
almost surely $D_n^\epsilon \cap E_n^\epsilon$ occurs eventually. -/
theorem lem_3_3_eventually_eventD_inter_eventE_ae {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hεδ : 1 + deltaParam p / 2 < (1 + deltaParam p) * (1 - ε) ^ 2) :
    ∀ᵐ s ∂walkLaw0 p, ∀ᶠ n : ℕ in atTop, s ∈ eventD p ε n ∩ eventE p ε n := by
  have hδ_pos : 0 < deltaParam p := deltaParam_pos hp hp1
  set ρ : ℝ := 2 * (1 + deltaParam p) / deltaParam p + 1
  have hρ0 : 0 < ρ := by dsimp [ρ]; positivity
  obtain ⟨C, _, hC⟩ := lem_3_3_prob_iUnion_compl_eventD_inter_eventE_le hp hp1 hε0 hε1 hεδ hρ0
    (by dsimp [ρ]; field_simp [hδ_pos.ne']; linarith)
  rw [ae_iff, show {s : ℕ → ℤ | ¬ ∀ᶠ n : ℕ in atTop, s ∈ eventD p ε n ∩ eventE p ε n} =
      ⋂ N : ℕ, ⋃ n ≥ N, (eventD p ε n ∩ eventE p ε n)ᶜ by
    ext s; simp only [eventually_atTop, not_exists, not_forall, Set.mem_ofPred_eq, Set.mem_iInter,
      Set.mem_iUnion, Set.mem_compl_iff]]
  have htend : Tendsto (fun N : ℕ ↦ C * (N : ℝ) ^ (-(min ε (deltaParam p / ρ)))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      ((tendsto_rpow_neg_atTop (lt_min hε0 (div_pos hδ_pos hρ0))).comp
        tendsto_natCast_atTop_atTop).const_mul C
  have hreal_zero : (walkLaw0 p).real (⋂ N : ℕ, ⋃ n ≥ N, (eventD p ε n ∩ eventE p ε n)ᶜ) = 0 :=
    le_antisymm (ge_of_tendsto htend (eventually_atTop.mpr ⟨1, fun N hN ↦
      (measureReal_mono (Set.iInter_subset _ N) (measure_ne_top _ _)).trans (hC N hN)⟩))
      measureReal_nonneg
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal_zero
  exact hreal_zero.resolve_right (measure_ne_top _ _)

/-- **Lemma 3.3, probability-$1$ form** (`lem:4.1`, `Hu-Song-Zhou-11-4.tex:391-394`):
for $1 / 2 < p < 1$ and $\epsilon \in (0, 1)$ with $(1 + \delta)(1 - \epsilon)^2 > 1 + \delta / 2$,
$\mathbf{P}(D_n^\epsilon \cap E_n^\epsilon \text{ occurs eventually}) = 1$. -/
theorem lem_3_3_prob_eventually_eventD_inter_eventE_eq_one {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hεδ : 1 + deltaParam p / 2 < (1 + deltaParam p) * (1 - ε) ^ 2) :
    (walkLaw0 p).real {s : ℕ → ℤ | ∀ᶠ n : ℕ in atTop, s ∈ eventD p ε n ∩ eventE p ε n} = 1 := by
  rw [measureReal_def, show walkLaw0 p
      {s : ℕ → ℤ | ∀ᶠ n : ℕ in atTop, s ∈ eventD p ε n ∩ eventE p ε n} = 1 by
    rw [← measure_univ (μ := walkLaw0 p)]; refine measure_congr ?_
    filter_upwards [lem_3_3_eventually_eventD_inter_eventE_ae hp hp1 hε0 hε1 hεδ] with _ hs
    exact ⟨fun _ ↦ trivial, fun _ ↦ hs⟩, ENNReal.toReal_one]

end Papers.arxiv_2511_02316
