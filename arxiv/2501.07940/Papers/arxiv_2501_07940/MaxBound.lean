module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hana Formánková Levá, Gabriela Holubová,
   "Notes on number of one-troughed travelling waves in asymmetrically supported bending beam",
   arXiv:2501.07940, https://arxiv.org/abs/2501.07940v1, DOI:
   https://doi.org/10.21136/AM.2025.0035-25. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Papers.arxiv_2501_07940.BeamODE
public import Papers.arxiv_2501_07940.ThetaMin
public import Papers.arxiv_2501_07940.LFunction

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiplicity Upper Bounds, Supremum Bound `Ls`, and Maximum Bound `≤ 6`

This module formalizes the multiplicity estimates of Section 3 and the uniform upper bound of
Section 4 for even one-troughed travelling wave solutions of the asymmetrically supported bending
beam equation from `arXiv:2501.07940`.

## Main declarations

* `empty_admissible_no_waves`, `empty_admissible_ncard_eq_zero`: nonexistence when
  $\theta_2(c, p) \le \theta_{\min}(c)$.
* `pk`, `kappa2_div_kappa1_lt_iff`: strip threshold curves $p_k = 1 - ((k^2 - 1)/(k^2 + 1))^2$
  characterizing $\kappa_2 / \kappa_1 < k$.
* `lemma_p_gt_p0`, `corollary_zero_solutions`, `lemma_p_le_p0`, `lemma_p_lt_p0`: strip-wise
  finiteness and integer counting bounds on even one-troughed travelling waves.
* `Ls`, `Omega`, `Lfun_lt_Ls`, `L2Term_theta1_lt_Ls_sub_one`, `lemma_sup_L`: global upper bound
  $L(c, p, \theta) < L_s(c) = 1 - \frac{c}{\pi}(\sqrt{2 - c^2} + \theta_{\min}(c))$.
* `Ls_lt_seven`: certified interval-by-interval proof that $L_s(c) < 7$ for $c \in (0, \sqrt{2})$.
* `theorem_max_number_xi`, `theorem_max_number`, `theorem_max_number_pde`: main multiplicity
  theorem establishing at most $6$ even one-troughed travelling waves for $c^2 \in (0, 2)$ and
  $0 < b / a < c^4 / 4$.
* `tendsto_Lfun_zero`, `paper_p_zero_limit_disproof`: corrected $p \to 0^+$ limit formula for
  $L(c, p, \theta)$ and explicit counterexample to the Section 4 limit expression in the source.

## Source correspondence

* Section 3 and Section 4 of `arXiv:2501.07940v1`.

## Formalization Notes

* In Section 4, the displayed $p \to 0^+$ limit formula for $\tilde{L}(c, \theta)$ writes
  $\theta_{\min}(c)$ in place of $\theta$ in the linear tail term and omits the branch shift
  $\mathbf{1}_{A/B > 0}$ arising from $\frac{1}{2} + \frac{1}{\pi}\arctan(A/B)$, where
  $A = c^2 - 1 + c^2 \theta \sqrt{2 - c^2}$ and $B = c(\sqrt{2 - c^2} + \theta(1 - c^2))$.
  See `tendsto_Lfun_zero` for the repaired statement and `paper_p_zero_limit_disproof` for the
  counterexample at $(c, \theta) = (1, -2)$.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2501_07940

/-! ### 1. Parameter Strip Thresholds and Empty Admissible Interval -/

/-- Threshold curves $p_k = 1 - \left(\frac{k^2 - 1}{k^2 + 1}\right)^2$ characterizing the strips
$\kappa_2 / \kappa_1 < k$. -/
noncomputable def pk (k : ℕ) : ℝ :=
  1 - (((k : ℝ) ^ 2 - 1) / ((k : ℝ) ^ 2 + 1)) ^ 2

/-- Defining formula for `pk`. -/
theorem pk_def (k : ℕ) :
    pk k = 1 - (((k : ℝ) ^ 2 - 1) / ((k : ℝ) ^ 2 + 1)) ^ 2 := rfl

private lemma xi_pos_of_p' {c p : ℝ} (hc0 : 0 < c) (hp0 : 0 < p) : 0 < p * c ^ 4 / 4 := by
  positivity

private lemma xi_lt_of_p' {c p : ℝ} (hc0 : 0 < c) (hp1 : p < 1) : p * c ^ 4 / 4 < c ^ 4 / 4 := by
  nlinarith [show (0 : ℝ) < c ^ 4 by positivity]

private lemma kappa1_sq_eq_p {c p : ℝ} (hc0 : 0 < c) (hp0 : 0 < p) :
    kappa1 c (p * c ^ 4 / 4) ^ 2 = c ^ 2 * (1 - Real.sqrt (1 - p)) / 2 := by
  have hξ0 : 0 < p * c ^ 4 / 4 := xi_pos_of_p' hc0 hp0
  have hsum := kappa1_sq_add_kappa2_sq (c := c) hξ0.le
  have hsub := kappa2_sq_sub_kappa1_sq (c := c) hξ0.le
  have hdisc : Real.sqrt (c ^ 4 - 4 * (p * c ^ 4 / 4)) = c ^ 2 * Real.sqrt (1 - p) := by
    rw [show c ^ 4 - 4 * (p * c ^ 4 / 4) = (c ^ 2) ^ 2 * (1 - p) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg c)]
  linarith

private lemma kappa2_sq_eq_p {c p : ℝ} (hc0 : 0 < c) (hp0 : 0 < p) :
    kappa2 c (p * c ^ 4 / 4) ^ 2 = c ^ 2 * (1 + Real.sqrt (1 - p)) / 2 := by
  have hξ0 : 0 < p * c ^ 4 / 4 := xi_pos_of_p' hc0 hp0
  have hsum := kappa1_sq_add_kappa2_sq (c := c) hξ0.le
  have hsub := kappa2_sq_sub_kappa1_sq (c := c) hξ0.le
  have hdisc : Real.sqrt (c ^ 4 - 4 * (p * c ^ 4 / 4)) = c ^ 2 * Real.sqrt (1 - p) := by
    rw [show c ^ 4 - 4 * (p * c ^ 4 / 4) = (c ^ 2) ^ 2 * (1 - p) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg c)]
  linarith

private lemma xi_kappa_pos {c p : ℝ} (hc0 : 0 < c) (hp0 : 0 < p) (hp1 : p < 1) :
    0 < p * c ^ 4 / 4 ∧ p * c ^ 4 / 4 < c ^ 4 / 4 ∧
      0 < kappa1 c (p * c ^ 4 / 4) ∧ 0 < kappa2 c (p * c ^ 4 / 4) := by
  have hξ0 : 0 < p * c ^ 4 / 4 := xi_pos_of_p' hc0 hp0
  have hξ_lt : p * c ^ 4 / 4 < c ^ 4 / 4 := xi_lt_of_p' hc0 hp1
  exact ⟨hξ0, hξ_lt, kappa1_pos hξ0 hξ_lt.le, kappa2_pos hc0.ne'⟩

/-- Equivalence $\kappa_2 / \kappa_1 < k \iff p_k < p$ for $0 < c$, $0 < p < 1$, and $1 \le k$. -/
theorem kappa2_div_kappa1_lt_iff {c p : ℝ} (hc0 : 0 < c) (hp0 : 0 < p) (hp1 : p < 1)
    {k : ℕ} (hk : 1 ≤ k) :
    kappa2 c (p * c ^ 4 / 4) / kappa1 c (p * c ^ 4 / 4) < k ↔ pk k < p := by
  let ξ := p * c ^ 4 / 4
  obtain ⟨hξ0, hξ_lt, hk1, hk2⟩ := xi_kappa_pos hc0 hp0 hp1
  have hratio_pos : 0 < kappa2 c ξ / kappa1 c ξ := div_pos hk2 hk1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by lia)
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let u := Real.sqrt (1 - p)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by linarith)
  have hu_sq : u ^ 2 = 1 - p := Real.sq_sqrt (by linarith)
  have hu_lt : u < 1 := (Real.sqrt_lt' one_pos).mpr (by linarith)
  have h1u : 0 < 1 - u := by linarith
  have hratio_sq : (kappa2 c ξ / kappa1 c ξ) ^ 2 = (1 + u) / (1 - u) := by
    rw [div_pow, kappa1_sq_eq_p hc0 hp0, kappa2_sq_eq_p hc0 hp0]
    have hc2_ne : c ^ 2 ≠ 0 := pow_ne_zero 2 hc0.ne'
    dsimp only [u]
    field_simp [hc2_ne, h1u.ne']
  have hrhs_nn : 0 ≤ ((k : ℝ) ^ 2 - 1) / ((k : ℝ) ^ 2 + 1) := by
    have : 1 ≤ (k : ℝ) ^ 2 := by nlinarith
    positivity
  have hk2_pos : 0 < (k : ℝ) ^ 2 + 1 := by positivity
  rw [← sq_lt_sq₀ hratio_pos.le hk_pos.le, hratio_sq, div_lt_iff₀ h1u]
  constructor
  · intro hlt
    have hu_bound : u < ((k : ℝ) ^ 2 - 1) / ((k : ℝ) ^ 2 + 1) := by
      rw [lt_div_iff₀ hk2_pos]; linarith
    have hu2_lt : u ^ 2 < (((k : ℝ) ^ 2 - 1) / ((k : ℝ) ^ 2 + 1)) ^ 2 :=
      (sq_lt_sq₀ hu_pos.le hrhs_nn).mpr hu_bound
    rw [pk_def]; linarith
  · intro hpk
    rw [pk_def] at hpk
    have hu2_lt : u ^ 2 < (((k : ℝ) ^ 2 - 1) / ((k : ℝ) ^ 2 + 1)) ^ 2 := by linarith
    have hu_bound : u < ((k : ℝ) ^ 2 - 1) / ((k : ℝ) ^ 2 + 1) :=
      (sq_lt_sq₀ hu_pos.le hrhs_nn).mp hu2_lt
    rw [lt_div_iff₀ hk2_pos] at hu_bound
    linarith

/-- Nonexistence of even one-troughed travelling waves when the admissible slope interval
$(\theta_{\min}(c), \theta_2(c, p))$ is empty ($\theta_2(c, p) \le \theta_{\min}(c)$). -/
theorem empty_admissible_no_waves {c p : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (hp0 : 0 < p) (hp1 : p < 1) (hempty : theta2 c p ≤ thetaMin c) :
    ∀ z, ¬ IsEvenOneTroughedWave c (p * c ^ 4 / 4) z := by
  intro z hz
  obtain ⟨t₁, ⟨ht₁_neg, ht₁_set, _⟩, _⟩ := evenOneTroughed_crossing_structure hz hc2
  have ht₁ : z t₁ = -1 := by
    have : t₁ ∈ {t : ℝ | z t = -1} := by rw [ht₁_set]; simp
    exact this
  obtain ⟨hθ_mem, _⟩ := matching_system_of_wave hc0 hc2 hp0 hp1 hz ht₁_neg ht₁
  linarith [hθ_mem.1, hθ_mem.2]

/-- Cardinality of the even one-troughed wave set is $0$ when
$\theta_2(c, p) \le \theta_{\min}(c)$. -/
theorem empty_admissible_ncard_eq_zero {c p : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (hp0 : 0 < p) (hp1 : p < 1) (hempty : theta2 c p ≤ thetaMin c) :
    {z | IsEvenOneTroughedWave c (p * c ^ 4 / 4) z}.Finite ∧
      {z | IsEvenOneTroughedWave c (p * c ^ 4 / 4) z}.ncard = 0 := by
  have hem : {z | IsEvenOneTroughedWave c (p * c ^ 4 / 4) z} = ∅ :=
    Set.eq_empty_of_forall_notMem (empty_admissible_no_waves hc0 hc2 hp0 hp1 hempty)
  rw [hem]
  exact ⟨Set.finite_empty, Set.ncard_empty _⟩

/-! ### 2. Strip-Wise Multiplicity Bounds -/

private noncomputable def waveCrossingTime {c ξ : ℝ} (hc2 : c ^ 2 < 2) {z : ℝ → ℝ}
    (hz : IsEvenOneTroughedWave c ξ z) : ℝ :=
  Classical.choose (evenOneTroughed_crossing_structure hz hc2).exists

private lemma waveCrossingTime_neg {c ξ : ℝ} (hc2 : c ^ 2 < 2) {z : ℝ → ℝ}
    (hz : IsEvenOneTroughedWave c ξ z) : waveCrossingTime hc2 hz < 0 :=
  (Classical.choose_spec (evenOneTroughed_crossing_structure hz hc2).exists).1

private lemma waveCrossingTime_val {c ξ : ℝ} (hc2 : c ^ 2 < 2) {z : ℝ → ℝ}
    (hz : IsEvenOneTroughedWave c ξ z) : z (waveCrossingTime hc2 hz) = -1 := by
  have hset := (Classical.choose_spec (evenOneTroughed_crossing_structure hz hc2).exists).2.1
  have hmem : waveCrossingTime hc2 hz ∈
      ({waveCrossingTime hc2 hz, -waveCrossingTime hc2 hz} : Set ℝ) := by simp
  dsimp only [waveCrossingTime] at hmem
  rwa [← hset] at hmem

private noncomputable def waveSlope (c ξ : ℝ) (z : ℝ → ℝ) : ℝ := by
  classical
  exact if h : c ^ 2 < 2 ∧ IsEvenOneTroughedWave c ξ z then
    deriv z (waveCrossingTime h.1 h.2)
  else 0

private lemma waveSlope_eq {c ξ : ℝ} (hc2 : c ^ 2 < 2) {z : ℝ → ℝ}
    (hz : IsEvenOneTroughedWave c ξ z) :
    waveSlope c ξ z = deriv z (waveCrossingTime hc2 hz) := by
  classical
  rw [waveSlope, dite_eq_left ⟨hc2, hz⟩]

private lemma waveSlope_injOn {c p : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (hp0 : 0 < p) (hp1 : p < 1) :
    Set.InjOn (waveSlope c (p * c ^ 4 / 4)) {z | IsEvenOneTroughedWave c (p * c ^ 4 / 4) z} := by
  intro z₁ hz₁ z₂ hz₂ hEq
  rw [waveSlope_eq hc2 hz₁, waveSlope_eq hc2 hz₂] at hEq
  exact wave_to_theta_injective hc0 hc2 hp0 hp1 hz₁ hz₂
    (waveCrossingTime_neg hc2 hz₁) (waveCrossingTime_val hc2 hz₁)
    (waveCrossingTime_neg hc2 hz₂) (waveCrossingTime_val hc2 hz₂) hEq

private lemma theta1_ne_of_p_le_p0 {c p θ : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (hp1 : p ≤ 1) (hp : p ≤ p0 c) (hθ : θ < 0) : θ ≠ theta1 c p := by
  rcases eq_or_lt_of_le hp with hp_eq | hp_lt
  · have hzero : theta1 c p = 0 := by
      rw [theta1_def]
      have hc4 : (c ^ 4 : ℝ) ≠ 0 := pow_ne_zero 4 hc0.ne'
      have hsq : (2 - c ^ 2) ^ 2 - (c ^ 2 * Real.sqrt (1 - p)) ^ 2 = 0 := by
        rw [mul_pow, Real.sq_sqrt (by linarith), hp_eq, p0_def]
        field_simp [hc4]; ring
      have hA_pos : 0 < 2 - c ^ 2 + c ^ 2 * Real.sqrt (1 - p) := by
        linarith [show 0 ≤ c ^ 2 * Real.sqrt (1 - p) by positivity]
      have hden0 : 2 - c ^ 2 - c ^ 2 * Real.sqrt (1 - p) = 0 :=
        (mul_eq_zero.mp (by nlinarith)).resolve_right hA_pos.ne'
      rw [hden0, div_zero]
    exact hzero ▸ hθ.ne
  · exact (lt_trans hθ (theta1_pos_of_p_lt_p0 hc0 hc2 hp1 hp_lt)).ne

private lemma ceil_half_sub_one {k : ℕ} (hk : 1 ≤ k) :
    Nat.ceil ((k : ℝ) / 2) - 1 = (k - 1) / 2 := by
  let q : ℕ := (k - 1) / 2
  let n : ℕ := q + 1
  have hn0 : n ≠ 0 := Nat.succ_ne_zero q
  have h1 : 2 * q < k := by dsimp only [q]; omega
  have h2 : k ≤ 2 * n := by dsimp only [n, q]; omega
  have hlo : ((n - 1 : ℕ) : ℝ) < (k : ℝ) / 2 := by
    have h1' : ((2 * q : ℕ) : ℝ) < (k : ℝ) := Nat.cast_lt.mpr h1
    rw [Nat.cast_mul, Nat.cast_ofNat] at h1'
    have hsub : n - 1 = q := by dsimp only [n]; omega
    rw [hsub]; linarith
  have hhi : (k : ℝ) / 2 ≤ (n : ℝ) := by
    have h2' : (k : ℝ) ≤ ((2 * n : ℕ) : ℝ) := Nat.cast_le.mpr h2
    rw [Nat.cast_mul, Nat.cast_ofNat] at h2'
    linarith
  rw [(Nat.ceil_eq_iff hn0).mpr ⟨hlo, hhi⟩]
  dsimp only [n, q]
  omega

private lemma ceil_succ_half_sub_one (k : ℕ) :
    Nat.ceil (((k : ℝ) + 1) / 2) - 1 = k / 2 := by
  simpa [Nat.cast_add, Nat.cast_one] using ceil_half_sub_one (k := k + 1) (Nat.le_add_left 1 k)

private lemma finite_ncard_le_of_injOn_finset {α β : Type*} {S : Set α} {T : Finset β}
    {f : α → β} (hm : Set.MapsTo f S (T : Set β)) (hi : Set.InjOn f S) :
    S.Finite ∧ S.ncard ≤ T.card := by
  have hfin : S.Finite := Set.Finite.of_injOn hm hi T.finite_toSet
  have hle : S.ncard ≤ (T : Set β).ncard :=
    Set.ncard_le_ncard_of_injOn f (fun a ha ↦ hm ha) hi T.finite_toSet
  refine ⟨hfin, ?_⟩
  rwa [Set.ncard_coe_finset] at hle

private noncomputable def waveBranchMap (c p : ℝ) (z : ℝ → ℝ) : ℕ ⊕ ℕ :=
  let ξ := p * c ^ 4 / 4
  let θ := waveSlope c ξ z
  if θ < theta1 c p then Sum.inl (Nat.floor (Lfun c p θ))
  else if θ = theta1 c p then Sum.inr (Nat.floor (L2Term c ξ (theta1 c p)))
  else Sum.inr (Nat.floor (Lfun c p θ))

private lemma waveBranchMap_injOn {c p : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (hp0 : 0 < p) (hp1 : p < 1) (hp : p0 c < p) :
    Set.InjOn (waveBranchMap c p) {z | IsEvenOneTroughedWave c (p * c ^ 4 / 4) z} := by
  intro z₁ hz₁ z₂ hz₂ hEq
  let ξ := p * c ^ 4 / 4
  have hm1 := matching_system_of_wave hc0 hc2 hp0 hp1 hz₁
    (waveCrossingTime_neg hc2 hz₁) (waveCrossingTime_val hc2 hz₁)
  have hm2 := matching_system_of_wave hc0 hc2 hp0 hp1 hz₂
    (waveCrossingTime_neg hc2 hz₂) (waveCrossingTime_val hc2 hz₂)
  rw [← waveSlope_eq hc2 hz₁] at hm1
  rw [← waveSlope_eq hc2 hz₂] at hm2
  set θ₁ := waveSlope c ξ z₁
  set θ₂ := waveSlope c ξ z₂
  have hθ_inj : θ₁ = θ₂ → z₁ = z₂ :=
    fun h ↦ waveSlope_injOn hc0 hc2 hp0 hp1 hz₁ hz₂ h
  dsimp only [waveBranchMap] at hEq
  change (if θ₁ < theta1 c p then Sum.inl (Nat.floor (Lfun c p θ₁))
    else if θ₁ = theta1 c p then Sum.inr (Nat.floor (L2Term c ξ (theta1 c p)))
    else Sum.inr (Nat.floor (Lfun c p θ₁))) =
    (if θ₂ < theta1 c p then Sum.inl (Nat.floor (Lfun c p θ₂))
    else if θ₂ = theta1 c p then Sum.inr (Nat.floor (L2Term c ξ (theta1 c p)))
    else Sum.inr (Nat.floor (Lfun c p θ₂))) at hEq
  by_cases h1 : θ₁ < theta1 c p <;> by_cases h2 : θ₂ < theta1 c p
  · rw [ite_eq_left h1, ite_eq_left h2, Sum.inl.injEq] at hEq
    rcases hm1.2.2 with ⟨_, m₁, _, hL₁⟩ | ⟨heq', _⟩
    · rcases hm2.2.2 with ⟨_, m₂, _, hL₂⟩ | ⟨heq'', _⟩
      · have hm_eq : m₁ = m₂ := by
          rw [hL₁, hL₂, Nat.floor_natCast, Nat.floor_natCast] at hEq; exact hEq
        have hL_eq : Lfun c p θ₁ = Lfun c p θ₂ := by rw [hL₁, hL₂, hm_eq]
        exact hθ_inj ((Lfun_strictAntiOn_Iio_theta1 hc0 hc2 hp0 hp1 hp).injOn h1 h2 hL_eq)
      · exact False.elim (h2.ne heq'')
    · exact False.elim (h1.ne heq')
  · rw [ite_eq_left h1, ite_eq_right h2] at hEq
    split_ifs at hEq
  · rw [ite_eq_right h1, ite_eq_left h2] at hEq
    split_ifs at hEq
  · rw [ite_eq_right h1, ite_eq_right h2] at hEq
    by_cases he1 : θ₁ = theta1 c p <;> by_cases he2 : θ₂ = theta1 c p
    · exact hθ_inj (he1.trans he2.symm)
    · rw [ite_eq_left he1, ite_eq_right he2, Sum.inr.injEq] at hEq
      have hgt2 : theta1 c p < θ₂ := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm he2)
      rcases hm1.2.2 with ⟨hne, _⟩ | ⟨_, m₁, _, _, hL₁⟩
      · exact False.elim (hne he1)
      · rcases hm2.2.2 with ⟨_, m₂, _, hL₂⟩ | ⟨heq'', _⟩
        · have hm_eq : m₁ = m₂ := by
            rw [hL₁, hL₂, Nat.floor_natCast, Nat.floor_natCast] at hEq; exact hEq
          have hlt := Lfun_gt_at_theta1 hc0 hc2 hp0 hp1 hp hgt2 hm2.1.2
          rw [hL₁, hL₂, hm_eq] at hlt
          exact False.elim (lt_irrefl _ hlt)
        · exact False.elim (he2 heq'')
    · rw [ite_eq_right he1, ite_eq_left he2, Sum.inr.injEq] at hEq
      have hgt1 : theta1 c p < θ₁ := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm he1)
      rcases hm1.2.2 with ⟨_, m₁, _, hL₁⟩ | ⟨heq', _⟩
      · rcases hm2.2.2 with ⟨hne, _⟩ | ⟨_, m₂, _, _, hL₂⟩
        · exact False.elim (hne he2)
        · have hm_eq : m₁ = m₂ := by
            rw [hL₁, hL₂, Nat.floor_natCast, Nat.floor_natCast] at hEq; exact hEq
          have hlt := Lfun_gt_at_theta1 hc0 hc2 hp0 hp1 hp hgt1 hm1.1.2
          rw [hL₁, hL₂, hm_eq] at hlt
          exact False.elim (lt_irrefl _ hlt)
      · exact False.elim (he1 heq')
    · rw [ite_eq_right he1, ite_eq_right he2, Sum.inr.injEq] at hEq
      have hgt1 : theta1 c p < θ₁ := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm he1)
      have hgt2 : theta1 c p < θ₂ := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm he2)
      rcases hm1.2.2 with ⟨_, m₁, _, hL₁⟩ | ⟨heq', _⟩
      · rcases hm2.2.2 with ⟨_, m₂, _, hL₂⟩ | ⟨heq'', _⟩
        · have hm_eq : m₁ = m₂ := by
            rw [hL₁, hL₂, Nat.floor_natCast, Nat.floor_natCast] at hEq; exact hEq
          have hL_eq : Lfun c p θ₁ = Lfun c p θ₂ := by rw [hL₁, hL₂, hm_eq]
          exact hθ_inj ((Lfun_strictAntiOn_Ioo_theta1_theta2 hc0 hc2 hp0 hp1).injOn
            ⟨hgt1, hm1.1.2⟩ ⟨hgt2, hm2.1.2⟩ hL_eq)
        · exact False.elim (he2 heq'')
      · exact False.elim (he1 heq')

private lemma card_le_of_p_gt_p0_bounds {c p : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (hp0 : 0 < p) (hp1 : p < 1) (hp : p0 c < p) (lo₁ hi₁ hi₂ : ℕ)
    (h1 : ∀ θ < theta1 c p, thetaMin c < θ → (lo₁ : ℝ) - 1 < Lfun c p θ ∧
      Lfun c p θ < (hi₁ : ℝ) + 1)
    (h2 : L2Term c (p * c ^ 4 / 4) (theta1 c p) < (hi₂ : ℝ) + 1)
    (h3 : ∀ θ ∈ Set.Ioo (theta1 c p) (theta2 c p), Lfun c p θ < (hi₂ : ℝ) + 1) :
    {z | IsEvenOneTroughedWave c (p * c ^ 4 / 4) z}.Finite ∧
      {z | IsEvenOneTroughedWave c (p * c ^ 4 / 4) z}.ncard ≤ (hi₁ + 1 - lo₁) + hi₂ := by
  let ξ := p * c ^ 4 / 4
  let S : Set (ℝ → ℝ) := {z | IsEvenOneTroughedWave c ξ z}
  let T : Finset (ℕ ⊕ ℕ) := (Finset.Icc lo₁ hi₁).disjSum (Finset.Icc 1 hi₂)
  have hm : Set.MapsTo (waveBranchMap c p) S (T : Set (ℕ ⊕ ℕ)) := by
    intro z hz
    have hmatch := matching_system_of_wave hc0 hc2 hp0 hp1 hz
      (waveCrossingTime_neg hc2 hz) (waveCrossingTime_val hc2 hz)
    rw [← waveSlope_eq hc2 hz] at hmatch
    set θ := waveSlope c ξ z
    obtain ⟨hθ_mem, _, hcases⟩ := hmatch
    rw [Finset.mem_coe]
    dsimp only [waveBranchMap, T]
    change (if θ < theta1 c p then Sum.inl (Nat.floor (Lfun c p θ))
      else if θ = theta1 c p then Sum.inr (Nat.floor (L2Term c ξ (theta1 c p)))
      else Sum.inr (Nat.floor (Lfun c p θ))) ∈ _
    by_cases hlt : θ < theta1 c p
    · rw [ite_eq_left hlt, Finset.inl_mem_disjSum, Finset.mem_Icc]
      rcases hcases with ⟨_, m, _, hm_eq⟩ | ⟨heq', _⟩
      · obtain ⟨hlo, hhi⟩ := h1 θ hlt hθ_mem.1
        have hm_lo : lo₁ ≤ m := by
          have : (lo₁ : ℝ) < (m : ℝ) + 1 := by linarith
          exact Nat.le_of_lt_succ (by exact_mod_cast this)
        have hm_hi : m ≤ hi₁ := by
          have : (m : ℝ) < (hi₁ : ℝ) + 1 := by linarith
          exact Nat.le_of_lt_succ (by exact_mod_cast this)
        rw [hm_eq, Nat.floor_natCast]
        exact ⟨hm_lo, hm_hi⟩
      · exact False.elim (hlt.ne heq')
    · rw [ite_eq_right hlt]
      by_cases heq : θ = theta1 c p
      · rw [ite_eq_left heq, Finset.inr_mem_disjSum, Finset.mem_Icc]
        rcases hcases with ⟨hne, _⟩ | ⟨_, m, hm_pos, _, hm_eq⟩
        · exact False.elim (hne heq)
        · have hm_hi : m ≤ hi₂ := by
            have : (m : ℝ) < (hi₂ : ℝ) + 1 := by linarith
            exact Nat.le_of_lt_succ (by exact_mod_cast this)
          rw [hm_eq, Nat.floor_natCast]
          exact ⟨hm_pos, hm_hi⟩
      · rw [ite_eq_right heq, Finset.inr_mem_disjSum, Finset.mem_Icc]
        have hgt : theta1 c p < θ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
        rcases hcases with ⟨_, m, hm_pos, hm_eq⟩ | ⟨heq', _⟩
        · have hhi := h3 θ ⟨hgt, hθ_mem.2⟩
          have hm_hi : m ≤ hi₂ := by
            have : (m : ℝ) < (hi₂ : ℝ) + 1 := by linarith
            exact Nat.le_of_lt_succ (by exact_mod_cast this)
          rw [hm_eq, Nat.floor_natCast]
          exact ⟨hm_pos, hm_hi⟩
        · exact False.elim (heq heq')
  obtain ⟨hfin, hle⟩ :=
    finite_ncard_le_of_injOn_finset hm (waveBranchMap_injOn hc0 hc2 hp0 hp1 hp)
  have hTcard : T.card ≤ (hi₁ + 1 - lo₁) + hi₂ := by
    dsimp only [T]
    rw [Finset.card_disjSum, Nat.card_Icc, Nat.card_Icc]
    omega
  exact ⟨hfin, hle.trans hTcard⟩

/-- Multiplicity upper bound in the regime $p > p_0(c)$: if $\kappa_2 / \kappa_1 < k$, there are
finitely many even one-troughed travelling waves and at most $2(\lceil k/2 \rceil - 1)$ of them. -/
theorem lemma_p_gt_p0 {c p : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2) (hp0 : 0 < p) (hp1 : p < 1)
    (hp : p0 c < p) {k : ℕ} (hk : kappa2 c (p * c ^ 4 / 4) / kappa1 c (p * c ^ 4 / 4) < k) :
    {z | IsEvenOneTroughedWave c (p * c ^ 4 / 4) z}.Finite ∧
      {z | IsEvenOneTroughedWave c (p * c ^ 4 / 4) z}.ncard ≤
        2 * (Nat.ceil ((k : ℝ) / 2) - 1) := by
  let ξ := p * c ^ 4 / 4
  have hξ0 : 0 < ξ := xi_pos_of_p' hc0 hp0
  have hξ_lt : ξ < c ^ 4 / 4 := xi_lt_of_p' hc0 hp1
  have hk1 := kappa1_pos hξ0 hξ_lt.le
  have hratio_gt : 1 < kappa2 c ξ / kappa1 c ξ :=
    (one_lt_div hk1).mpr (kappa1_lt_kappa2 hξ_lt)
  have hk_ge1 : 1 ≤ k := by
    have : (1 : ℝ) < k := hratio_gt.trans hk
    exact_mod_cast this.le
  let q : ℕ := (k - 1) / 2
  have hq_ge : (k : ℝ) / 2 ≤ (q : ℝ) + 1 := by
    have h2 : k ≤ 2 * (q + 1) := by dsimp only [q]; omega
    have h2' : (k : ℝ) ≤ ((2 * (q + 1) : ℕ) : ℝ) := Nat.cast_le.mpr h2
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h2'
    linarith
  have hratio_half : kappa2 c ξ / (2 * kappa1 c ξ) < (q : ℝ) + 1 := by
    have : kappa2 c ξ / (2 * kappa1 c ξ) = (kappa2 c ξ / kappa1 c ξ) / 2 := by ring
    linarith
  obtain ⟨hfin, hle⟩ := card_le_of_p_gt_p0_bounds hc0 hc2 hp0 hp1 hp 2 (1 + q) q
    (fun θ hlt _ ↦ by
      have hmem := Lfun_mem_Ioo_of_lt_theta1 hc0 hc2 hp0 hp1 hp hlt
      exact ⟨by push_cast; linarith [hmem.1], by push_cast; linarith [hmem.2]⟩)
    (by
      have hmem := L2Term_at_theta1_mem_Ioo hc0 hc2 hp0 hp1 hp
      linarith [hmem.2])
    (fun θ hmem_Ioo ↦ by
      have hmem := Lfun_mem_Ioo_of_mem_Ioo_theta1_theta2 hc0 hc2 hp0 hp1 hp hmem_Ioo
      linarith [hmem.2])
  rw [ceil_half_sub_one hk_ge1]
  refine ⟨hfin, hle.trans_eq (by dsimp only [q]; omega)⟩

/-- Nonexistence of even one-troughed travelling waves in the region $p > 16 / 25$ and
$p > p_0(c)$. -/
theorem corollary_zero_solutions {c p : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (hp0 : 16 / 25 < p) (hp1 : p < 1) (hp : p0 c < p) :
    ¬ ∃ z, IsEvenOneTroughedWave c (p * c ^ 4 / 4) z := by
  have hp_pos : 0 < p := by linarith
  have hpk2 : pk 2 < p := by
    rw [pk_def]
    linarith [show (1 : ℝ) - ((((2 : ℕ) : ℝ) ^ 2 - 1) / (((2 : ℕ) : ℝ) ^ 2 + 1)) ^ 2 =
      16 / 25 by norm_num]
  have hratio : kappa2 c (p * c ^ 4 / 4) / kappa1 c (p * c ^ 4 / 4) < (2 : ℕ) :=
    (kappa2_div_kappa1_lt_iff hc0 hp_pos hp1 (k := 2) (by norm_num)).mpr hpk2
  obtain ⟨hfin, hcard⟩ := lemma_p_gt_p0 hc0 hc2 hp_pos hp1 hp hratio
  have hceil : Nat.ceil (((2 : ℕ) : ℝ) / 2) - 1 = 0 := by norm_num
  rw [hceil, mul_zero, Nat.le_zero, Set.ncard_eq_zero hfin] at hcard
  rintro ⟨z, hz⟩
  have hmem : z ∈ ({z | IsEvenOneTroughedWave c (p * c ^ 4 / 4) z} : Set (ℝ → ℝ)) := hz
  rw [hcard] at hmem
  exact hmem

private lemma card_le_of_floor_Lfun_bounds {c p : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (hp0 : 0 < p) (hp1 : p < 1) (B : ℕ)
    (hne1 : ∀ θ ∈ Set.Ioo (thetaMin c) (theta2 c p), θ ≠ theta1 c p)
    (hinj : Set.InjOn (Lfun c p) (Set.Ioo (thetaMin c) (theta2 c p)))
    (hB : ∀ θ ∈ Set.Ioo (thetaMin c) (theta2 c p), Lfun c p θ < (B : ℝ) + 1) :
    {z | IsEvenOneTroughedWave c (p * c ^ 4 / 4) z}.Finite ∧
      {z | IsEvenOneTroughedWave c (p * c ^ 4 / 4) z}.ncard ≤ B := by
  let ξ := p * c ^ 4 / 4
  let S : Set (ℝ → ℝ) := {z | IsEvenOneTroughedWave c ξ z}
  let T : Finset ℕ := Finset.Icc 1 B
  let F : (ℝ → ℝ) → ℕ := fun z ↦ Nat.floor (Lfun c p (waveSlope c ξ z))
  have hm : Set.MapsTo F S (T : Set ℕ) := by
    intro z hz
    have hmatch := matching_system_of_wave hc0 hc2 hp0 hp1 hz
      (waveCrossingTime_neg hc2 hz) (waveCrossingTime_val hc2 hz)
    rw [← waveSlope_eq hc2 hz] at hmatch
    set θ := waveSlope c ξ z
    obtain ⟨hθ_mem, _, hcases⟩ := hmatch
    rcases hcases with ⟨_, m, hm_pos, hm_eq⟩ | ⟨heq', _⟩
    · have hm_lt : (m : ℝ) < (B : ℝ) + 1 := hm_eq ▸ hB θ hθ_mem
      have hm_le : m ≤ B := Nat.le_of_lt_succ (by exact_mod_cast hm_lt)
      rw [Finset.mem_coe, Finset.mem_Icc]
      dsimp only [F]
      rw [hm_eq, Nat.floor_natCast]
      exact ⟨hm_pos, hm_le⟩
    · exact False.elim (hne1 θ hθ_mem heq')
  have hi : Set.InjOn F S := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have hm1 := matching_system_of_wave hc0 hc2 hp0 hp1 hz₁
      (waveCrossingTime_neg hc2 hz₁) (waveCrossingTime_val hc2 hz₁)
    have hm2 := matching_system_of_wave hc0 hc2 hp0 hp1 hz₂
      (waveCrossingTime_neg hc2 hz₂) (waveCrossingTime_val hc2 hz₂)
    rw [← waveSlope_eq hc2 hz₁] at hm1
    rw [← waveSlope_eq hc2 hz₂] at hm2
    set θ₁ := waveSlope c ξ z₁
    set θ₂ := waveSlope c ξ z₂
    rcases hm1.2.2 with ⟨_, m₁, _, hL₁⟩ | ⟨heq', _⟩
    · rcases hm2.2.2 with ⟨_, m₂, _, hL₂⟩ | ⟨heq'', _⟩
      · have hm_eq : m₁ = m₂ := by
          dsimp only [F] at hEq
          change Nat.floor (Lfun c p θ₁) = Nat.floor (Lfun c p θ₂) at hEq
          rwa [hL₁, hL₂, Nat.floor_natCast, Nat.floor_natCast] at hEq
        have hL_eq : Lfun c p θ₁ = Lfun c p θ₂ := by rw [hL₁, hL₂, hm_eq]
        exact waveSlope_injOn hc0 hc2 hp0 hp1 hz₁ hz₂ (hinj hm1.1 hm2.1 hL_eq)
      · exact False.elim (hne1 θ₂ hm2.1 heq'')
    · exact False.elim (hne1 θ₁ hm1.1 heq')
  obtain ⟨hfin, hle⟩ := finite_ncard_le_of_injOn_finset hm hi
  have hTcard : T.card = B := by dsimp only [T]; rw [Nat.card_Icc]; omega
  exact ⟨hfin, hle.trans_eq hTcard⟩

/-- Multiplicity upper bound in the regime $p \le p_0(c)$: if $\kappa_2 / \kappa_1 < k$, there
are finitely many even one-troughed travelling waves and at most $\lceil (k + 1)/2 \rceil - 1$ of
them. -/
theorem lemma_p_le_p0 {c p : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2) (hp0 : 0 < p) (hp1 : p < 1)
    (hp : p ≤ p0 c) {k : ℕ} (hk : kappa2 c (p * c ^ 4 / 4) / kappa1 c (p * c ^ 4 / 4) < k) :
    {z | IsEvenOneTroughedWave c (p * c ^ 4 / 4) z}.Finite ∧
      {z | IsEvenOneTroughedWave c (p * c ^ 4 / 4) z}.ncard ≤
        Nat.ceil (((k : ℝ) + 1) / 2) - 1 := by
  let ξ := p * c ^ 4 / 4
  let q : ℕ := k / 2
  have hq_ge : ((k : ℝ) + 1) / 2 ≤ (q : ℝ) + 1 := by
    have h2 : k + 1 ≤ 2 * (q + 1) := by dsimp only [q]; omega
    have h2' : ((k + 1 : ℕ) : ℝ) ≤ ((2 * (q + 1) : ℕ) : ℝ) := Nat.cast_le.mpr h2
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h2'
    push_cast at h2' ⊢; linarith
  rw [ceil_succ_half_sub_one]
  refine card_le_of_floor_Lfun_bounds hc0 hc2 hp0 hp1 q
    (fun θ hθ_mem ↦ theta1_ne_of_p_le_p0 hc0 hc2 hp1.le hp (lt_trans hθ_mem.2 (theta2_neg hc2)))
    ((Lfun_strictAntiOn_Iio_theta2 hc0 hc2 hp0 hp1 hp).injOn.mono fun _ h ↦ h.2)
    fun θ hθ_mem ↦ ?_
  have hmem := Lfun_mem_Ioo_of_p_le_p0 hc0 hc2 hp0 hp1 hp hθ_mem.2
  have hratio : 1 / 2 + kappa2 c ξ / (2 * kappa1 c ξ) < ((k : ℝ) + 1) / 2 := by
    rw [show kappa2 c ξ / (2 * kappa1 c ξ) = (kappa2 c ξ / kappa1 c ξ) / 2 by ring]
    linarith
  linarith [hmem.2]

/-- Multiplicity upper bound in the strict regime $p < p_0(c)$: if $\kappa_2 / \kappa_1 < k$,
there are finitely many even one-troughed travelling waves and at most
$\lceil (k + 1)/2 \rceil - 1$ of them. -/
theorem lemma_p_lt_p0 {c p : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2) (hp0 : 0 < p) (hp1 : p < 1)
    (hp : p < p0 c) {k : ℕ} (hk : kappa2 c (p * c ^ 4 / 4) / kappa1 c (p * c ^ 4 / 4) < k) :
    {z | IsEvenOneTroughedWave c (p * c ^ 4 / 4) z}.Finite ∧
      {z | IsEvenOneTroughedWave c (p * c ^ 4 / 4) z}.ncard ≤
        Nat.ceil (((k : ℝ) + 1) / 2) - 1 :=
  lemma_p_le_p0 hc0 hc2 hp0 hp1 hp.le hk

/-! ### 3. Global Supremum Bound `Ls` -/

/-- Upper envelope $L_s(c) = 1 - \frac{c}{\pi}(\sqrt{2 - c^2} + \theta_{\min}(c))$ of the
counting function $L(c, p, \theta)$. -/
noncomputable def Ls (c : ℝ) : ℝ :=
  1 - (c / Real.pi) * (Real.sqrt (2 - c ^ 2) + thetaMin c)

/-- Defining formula for `Ls`. -/
theorem Ls_def (c : ℝ) :
    Ls c = 1 - (c / Real.pi) * (Real.sqrt (2 - c ^ 2) + thetaMin c) := rfl

/-- Admissible parameter domain $\Omega(c) = (0, 1) \times (\theta_{\min}(c), \theta_2(c, p))$. -/
def Omega (c : ℝ) : Set (ℝ × ℝ) :=
  {q | q.1 ∈ Set.Ioo 0 1 ∧ q.2 ∈ Set.Ioo (thetaMin c) (theta2 c q.1)}

/-- Defining formula for `Omega`. -/
theorem Omega_def (c : ℝ) :
    Omega c = {q | q.1 ∈ Set.Ioo 0 1 ∧ q.2 ∈ Set.Ioo (thetaMin c) (theta2 c q.1)} := rfl

private lemma num2_neg_of_lt_theta2 {c p θ : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (hp0 : 0 < p) (hp1 : p < 1) (hθ : θ < theta2 c p) :
    num2 c (p * c ^ 4 / 4) θ < 0 := by
  let ξ := p * c ^ 4 / 4
  obtain ⟨hξ0, hξ_lt, hk1, hk2⟩ := xi_kappa_pos hc0 hp0 hp1
  have hmul := kappa1_sq_mul_kappa2_sq (c := c) hξ0.le hξ_lt.le
  have hθ_neg : θ < 0 := lt_trans hθ (theta2_neg hc2)
  have hr_pos : 0 < Real.sqrt (2 - c ^ 2) := Real.sqrt_pos.mpr (by linarith)
  rw [num2_def]
  have hA : -kappa2 c ξ ^ 2 + ξ < 0 := by
    rw [show -kappa2 c ξ ^ 2 + ξ = -kappa2 c ξ ^ 2 * (1 - kappa1 c ξ ^ 2) by
      linear_combination -hmul]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hk2))
      (sub_pos.mpr (kappa1_sq_lt_one hc2 hξ0.le))
  have hB : ξ * θ * Real.sqrt (2 - c ^ 2) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hξ0 hθ_neg) hr_pos
  dsimp only [ξ] at hA hB
  exact mul_neg_of_pos_of_neg hk1 (by linarith)

private lemma L2Term_lt_neg_linear {c p θ : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (hp0 : 0 < p) (hp1 : p < 1) (hθ : θ < theta2 c p) :
    L2Term c (p * c ^ 4 / 4) θ < -(c / Real.pi) * (Real.sqrt (2 - c ^ 2) + θ) := by
  let ξ := p * c ^ 4 / 4
  obtain ⟨hξ0, hξ_lt, hk1, hk2⟩ := xi_kappa_pos hc0 hp0 hp1
  change 0 < kappa1 c ξ at hk1
  have hk1_sq_lt := kappa1_sq_lt_one hc2 hξ0.le
  have hsum := kappa1_sq_add_kappa2_sq (c := c) hξ0.le
  have hmul := kappa1_sq_mul_kappa2_sq (c := c) hξ0.le hξ_lt.le
  have hden2_neg : denom2 c ξ θ < 0 := denom2_lt_zero hc0 hc2 hp0 hθ
  have hθ_lt_r : θ < -Real.sqrt (2 - c ^ 2) :=
    lt_trans hθ (theta2_lt_neg_sqrt hc0 hc2 hp0)
  have hr_pos : 0 < Real.sqrt (2 - c ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hnum2_neg : num2 c ξ θ < 0 := num2_neg_of_lt_theta2 hc0 hc2 hp0 hp1 hθ
  have hy_pos : 0 < denom2 c ξ θ / num2 c ξ θ := div_pos_of_neg_of_neg hden2_neg hnum2_neg
  have harc_eq : 1 / 2 - Real.arctan (num2 c ξ θ / denom2 c ξ θ) / Real.pi =
      Real.arctan (denom2 c ξ θ / num2 c ξ θ) / Real.pi := by
    have harc := Real.arctan_inv_of_pos hy_pos
    rw [inv_div] at harc
    have harc' : Real.arctan (num2 c ξ θ / denom2 c ξ θ) =
        Real.pi / 2 - Real.arctan (denom2 c ξ θ / num2 c ξ θ) := by linarith
    rw [harc']
    field_simp [Real.pi_ne_zero]; ring
  have harc_lt : Real.arctan (denom2 c ξ θ / num2 c ξ θ) < denom2 c ξ θ / num2 c ξ θ :=
    Real.arctan_lt_self hy_pos
  have hL2_lt :
      L2Term c ξ θ < (kappa2 c ξ / kappa1 c ξ) * (denom2 c ξ θ / num2 c ξ θ) / Real.pi := by
    rw [L2Term_def]
    change (kappa2 c ξ / kappa1 c ξ) *
        (1 / 2 - Real.arctan (num2 c ξ θ / denom2 c ξ θ) / Real.pi) < _
    rw [harc_eq]
    have h1 : (kappa2 c ξ / kappa1 c ξ) * (Real.arctan (denom2 c ξ θ / num2 c ξ θ) / Real.pi) =
        (kappa2 c ξ / kappa1 c ξ / Real.pi) * Real.arctan (denom2 c ξ θ / num2 c ξ θ) := by ring
    have h2 : (kappa2 c ξ / kappa1 c ξ) * (denom2 c ξ θ / num2 c ξ θ) / Real.pi =
        (kappa2 c ξ / kappa1 c ξ / Real.pi) * (denom2 c ξ θ / num2 c ξ θ) := by ring
    rw [h1, h2]
    exact mul_lt_mul_of_pos_left harc_lt (div_pos (div_pos hk2 hk1) Real.pi_pos)
  let r := Real.sqrt (2 - c ^ 2)
  let u := -(r + θ)
  have hu_pos : 0 < u := by dsimp only [u, r]; linarith
  have hD_val : 1 - kappa1 c ξ ^ 2 - kappa1 c ξ ^ 2 * θ * r =
      1 - kappa1 c ξ ^ 2 + kappa1 c ξ ^ 2 * r ^ 2 + kappa1 c ξ ^ 2 * r * u := by
    dsimp only [u]; ring
  have hD_pos : 0 < 1 - kappa1 c ξ ^ 2 - kappa1 c ξ ^ 2 * θ * r := by
    rw [hD_val]
    have h1 : 0 < 1 - kappa1 c ξ ^ 2 := sub_pos.mpr hk1_sq_lt
    have h2 : 0 ≤ kappa1 c ξ ^ 2 * r ^ 2 := by positivity
    have h3 : 0 < kappa1 c ξ ^ 2 * r * u := by positivity
    linarith
  have hnum_fac : -num2 c ξ θ = kappa1 c ξ * kappa2 c ξ ^ 2 *
      (1 - kappa1 c ξ ^ 2 - kappa1 c ξ ^ 2 * θ * r) := by
    rw [num2_def]
    change -(kappa1 c ξ * (-(kappa2 c ξ) ^ 2 + ξ + ξ * θ * r)) = _
    linear_combination -(kappa1 c ξ * (1 + θ * r)) * hmul.symm
  have hden_fac : -denom2 c ξ θ = kappa1 c ξ ^ 2 * kappa2 c ξ ^ 2 *
      (-(θ * (1 - kappa1 c ξ ^ 2) + r)) := by
    rw [denom2_def]
    change -(ξ * (θ * kappa2 c ξ ^ 2 + r + θ * (1 - c ^ 2))) = _
    linear_combination -(θ * kappa2 c ξ ^ 2 + r + θ * (1 - c ^ 2)) * hmul.symm +
      (kappa1 c ξ ^ 2 * kappa2 c ξ ^ 2 * θ) * hsum.symm
  have hratio_alg : (kappa2 c ξ / kappa1 c ξ) * (denom2 c ξ θ / num2 c ξ θ) =
      kappa2 c ξ * (-(θ * (1 - kappa1 c ξ ^ 2) + r)) /
        (1 - kappa1 c ξ ^ 2 - kappa1 c ξ ^ 2 * θ * r) := by
    rw [show denom2 c ξ θ / num2 c ξ θ = (-denom2 c ξ θ) / (-num2 c ξ θ) by ring,
      hden_fac, hnum_fac]
    field_simp [hk1.ne', hk2.ne', hD_pos.ne']
  have hk2_lt_c : kappa2 c ξ < c := by
    have hsq : kappa2 c ξ ^ 2 < c ^ 2 := by linarith [sq_pos_of_pos hk1]
    nlinarith
  have hdiff_pos : 0 < c * u * (1 - kappa1 c ξ ^ 2 - kappa1 c ξ ^ 2 * θ * r) -
      kappa2 c ξ * (-(θ * (1 - kappa1 c ξ ^ 2) + r)) := by
    have hquad : c * u * (1 - kappa1 c ξ ^ 2 - kappa1 c ξ ^ 2 * θ * r) -
        kappa2 c ξ * (-(θ * (1 - kappa1 c ξ ^ 2) + r)) =
        c * kappa1 c ξ ^ 2 * r * u ^ 2 +
          ((c - kappa2 c ξ) * (1 - kappa1 c ξ ^ 2) + c * kappa1 c ξ ^ 2 * r ^ 2) * u +
          kappa2 c ξ * kappa1 c ξ ^ 2 * r := by
      rw [hD_val, show θ = -r - u by dsimp only [u]; ring]
      ring
    rw [hquad]
    have ht1 : 0 < c * kappa1 c ξ ^ 2 * r * u ^ 2 := by positivity
    have ht2 : 0 < ((c - kappa2 c ξ) * (1 - kappa1 c ξ ^ 2) + c * kappa1 c ξ ^ 2 * r ^ 2) * u := by
      have : 0 < (c - kappa2 c ξ) * (1 - kappa1 c ξ ^ 2) :=
        mul_pos (sub_pos.mpr hk2_lt_c) (sub_pos.mpr hk1_sq_lt)
      have : 0 < c * kappa1 c ξ ^ 2 * r ^ 2 := by positivity
      exact mul_pos (by linarith) hu_pos
    have ht3 : 0 < kappa2 c ξ * kappa1 c ξ ^ 2 * r := by positivity
    linarith
  have hbound : (kappa2 c ξ / kappa1 c ξ) * (denom2 c ξ θ / num2 c ξ θ) < -c * (r + θ) := by
    rw [hratio_alg, div_lt_iff₀ hD_pos]
    have hcu : -c * (r + θ) = c * u := by dsimp only [u]; ring
    rw [hcu]
    linarith
  have hfinal : (kappa2 c ξ / kappa1 c ξ) * (denom2 c ξ θ / num2 c ξ θ) / Real.pi <
      -(c / Real.pi) * (Real.sqrt (2 - c ^ 2) + θ) := by
    have hdiv := div_lt_div_of_pos_right hbound Real.pi_pos
    simpa only [r, neg_mul, mul_div_assoc] using hdiv.trans_eq (by ring)
  exact hL2_lt.trans hfinal

/-- Pointwise strict bound $L(c, p, \theta) < L_s(c)$ for $(p, \theta) \in \Omega(c)$. -/
theorem Lfun_lt_Ls {c p θ : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2) (hp0 : 0 < p) (hp1 : p < 1)
    (hθ : θ ∈ Set.Ioo (thetaMin c) (theta2 c p)) :
    Lfun c p θ < Ls c := by
  let ξ := p * c ^ 4 / 4
  have hL1 : L1Term c ξ θ < 1 := by
    rw [L1Term_def]
    have harc := Real.arctan_lt_pi_div_two
      (kappa2 c ξ * (-kappa1 c ξ ^ 2 + ξ + ξ * θ * Real.sqrt (2 - c ^ 2)) /
        (ξ * (θ * kappa1 c ξ ^ 2 + Real.sqrt (2 - c ^ 2) + θ * (1 - c ^ 2))))
    have hdiv : Real.arctan
        (kappa2 c ξ * (-kappa1 c ξ ^ 2 + ξ + ξ * θ * Real.sqrt (2 - c ^ 2)) /
          (ξ * (θ * kappa1 c ξ ^ 2 + Real.sqrt (2 - c ^ 2) + θ * (1 - c ^ 2)))) / Real.pi <
        1 / 2 := by
      rw [div_lt_iff₀ Real.pi_pos]
      linarith
    linarith
  have hL2 : L2Term c ξ θ < -(c / Real.pi) * (Real.sqrt (2 - c ^ 2) + thetaMin c) := by
    have h1 := L2Term_lt_neg_linear hc0 hc2 hp0 hp1 hθ.2
    have h2 : -(c / Real.pi) * (Real.sqrt (2 - c ^ 2) + θ) <
        -(c / Real.pi) * (Real.sqrt (2 - c ^ 2) + thetaMin c) := by
      have hcpi : 0 < c / Real.pi := div_pos hc0 Real.pi_pos
      nlinarith [hθ.1]
    exact h1.trans h2
  rw [Lfun_def, Lxi_def, Ls_def]
  change L1Term c ξ θ + L2Term c ξ θ < _
  linarith

/-- Strict upper bound $\mathrm{L2Term}(c, p c^4/4, \theta_1(c, p)) < L_s(c) - 1$ whenever
$\theta_{\min}(c) < \theta_1(c, p)$ and $p > p_0(c)$. -/
theorem L2Term_theta1_lt_Ls_sub_one {c p : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (hp0 : 0 < p) (hp1 : p < 1) (hp : p0 c < p) (hmin : thetaMin c < theta1 c p) :
    L2Term c (p * c ^ 4 / 4) (theta1 c p) < Ls c - 1 := by
  have h12 := theta1_lt_theta2_of_p_gt_p0 hc0 hc2 hp1 hp
  have h1 := L2Term_lt_neg_linear hc0 hc2 hp0 hp1 h12
  have h2 : -(c / Real.pi) * (Real.sqrt (2 - c ^ 2) + theta1 c p) <
      -(c / Real.pi) * (Real.sqrt (2 - c ^ 2) + thetaMin c) := by
    have hcpi : 0 < c / Real.pi := div_pos hc0 Real.pi_pos
    nlinarith
  rw [Ls_def]
  linarith

/-- Uniform supremum bound $\sup_{\Omega(c)} L(c, p, \theta) \le L_s(c)$ for $c \in (0, \sqrt{2})$
whenever $\Omega(c)$ is nonempty. -/
theorem lemma_sup_L {c : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2) (hOmega : (Omega c).Nonempty) :
    BddAbove ((fun q : ℝ × ℝ ↦ Lfun c q.1 q.2) '' Omega c) ∧
      sSup ((fun q : ℝ × ℝ ↦ Lfun c q.1 q.2) '' Omega c) ≤ Ls c := by
  have hupper : ∀ y ∈ (fun q : ℝ × ℝ ↦ Lfun c q.1 q.2) '' Omega c, y ≤ Ls c := by
    rintro y ⟨⟨p, θ⟩, hq, rfl⟩
    rw [Omega_def] at hq
    exact (Lfun_lt_Ls hc0 hc2 hq.1.1 hq.1.2 hq.2).le
  exact ⟨⟨Ls c, hupper⟩, csSup_le (hOmega.image _) hupper⟩

/-! ### 4. Certified Bound `Ls c < 7` and Main Theorem (`≤ 6` Waves) -/

private lemma arctan_ge_poly11 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 + x ^ 9 / 9 - x ^ 11 / 11 ≤ Real.arctan x := by
  let p : ℝ → ℝ := fun t ↦
    t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 + t ^ 9 / 9 - t ^ 11 / 11
  let f : ℝ → ℝ := fun t ↦ Real.arctan t - p t
  have hf_cont : Continuous f := by dsimp only [f, p]; fun_prop
  have hp_deriv : ∀ t : ℝ, HasDerivAt p
      (1 - t ^ 2 + t ^ 4 - t ^ 6 + t ^ 8 - t ^ 10) t := fun t ↦ by
    have h1 := hasDerivAt_id t
    have h3 := (hasDerivAt_pow 3 t).div_const 3
    have h5 := (hasDerivAt_pow 5 t).div_const 5
    have h7 := (hasDerivAt_pow 7 t).div_const 7
    have h9 := (hasDerivAt_pow 9 t).div_const 9
    have h11 := (hasDerivAt_pow 11 t).div_const 11
    exact (((((h1.sub h3).add h5).sub h7).add h9).sub h11).congr_deriv (by ring)
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hf_cont.continuousOn
      (fun t _ ↦ ((Real.hasDerivAt_arctan t).sub (hp_deriv t)).hasDerivWithinAt) ?_
    intro t _
    have hden : 0 < 1 + t ^ 2 := by positivity
    have hid : (1 + t ^ 2)⁻¹ - (1 - t ^ 2 + t ^ 4 - t ^ 6 + t ^ 8 - t ^ 10) =
        t ^ 12 / (1 + t ^ 2) := by
      field_simp [hden.ne']; ring
    rw [one_div, hid]
    positivity
  have hle := hf_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [f, p, Real.arctan_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_zero, add_zero] at hle
  linarith

private lemma arctan_le_poly5 {x : ℝ} (hx : 0 ≤ x) :
    Real.arctan x ≤ x - x ^ 3 / 3 + x ^ 5 / 5 := by
  let p : ℝ → ℝ := fun t ↦ t - t ^ 3 / 3 + t ^ 5 / 5
  let g : ℝ → ℝ := fun t ↦ p t - Real.arctan t
  have hg_cont : Continuous g := by dsimp only [g, p]; fun_prop
  have hp_deriv : ∀ t : ℝ, HasDerivAt p (1 - t ^ 2 + t ^ 4) t := fun t ↦ by
    have h1 := hasDerivAt_id t
    have h3 := (hasDerivAt_pow 3 t).div_const 3
    have h5 := (hasDerivAt_pow 5 t).div_const 5
    exact ((h1.sub h3).add h5).congr_deriv (by ring)
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hg_cont.continuousOn
      (fun t _ ↦ ((hp_deriv t).sub (Real.hasDerivAt_arctan t)).hasDerivWithinAt) ?_
    intro t _
    have hden : 0 < 1 + t ^ 2 := by positivity
    have hid : (1 - t ^ 2 + t ^ 4) - (1 + t ^ 2)⁻¹ = t ^ 6 / (1 + t ^ 2) := by
      field_simp [hden.ne']; ring
    rw [one_div, hid]
    positivity
  have hle := hg_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [g, p, Real.arctan_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_zero, add_zero] at hle
  linarith

private lemma exp_bound_deg7 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t ≤ 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 +
      t ^ 6 / 720 + t ^ 7 * 8 / (5040 * 7) := by
  have hb := Real.exp_bound' ht0 ht1 (n := 7) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 7, t ^ m / (m.factorial : ℝ)) +
      t ^ 7 * ((7 : ℕ) + 1) / ((Nat.factorial 7 : ℝ) * 7) =
      1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 +
        t ^ 6 / 720 + t ^ 7 * 8 / (5040 * 7) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

private lemma ratio_c_sq_anti {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    2 * (1 - y ^ 2) / (1 + y ^ 2) ≤ 2 * (1 - x ^ 2) / (1 + x ^ 2) := by
  have hy2 : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx hxy 2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma ratio_lam_sq_mono {a r b : ℝ} (ha : 0 ≤ a) (har : a ≤ r) (hrb : r ≤ b) :
    a ^ 2 / (1 + b ^ 2) ≤ r ^ 2 / (1 + r ^ 2) := by
  have h1 : a ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ ha har 2
  have h2 : r ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (le_trans ha har) hrb 2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg a, sq_nonneg r]

private lemma rat_cast_le {x y : ℚ} (h : x ≤ y) : (x : ℝ) ≤ (y : ℝ) := by exact_mod_cast h

private lemma rat_cast_nonneg {x : ℚ} (h : 0 ≤ x) : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast h

private lemma ls_bound_on_Icc (a b c_hi om_hi lam_lo A_lo phi_hi E_hi exp1_hi : ℚ)
    (hchk : 0 ≤ a ∧ b ≤ 1 ∧ a ≤ b ∧ 0 < c_hi ∧ 0 < om_hi ∧ 0 ≤ lam_lo ∧ 0 ≤ A_lo ∧
      0 < phi_hi ∧ 0 ≤ E_hi ∧ 0 ≤ exp1_hi ∧
      2 * (1 - a ^ 2) / (1 + a ^ 2) ≤ c_hi ^ 2 ∧
      1 / (1 + a ^ 2) ≤ om_hi ^ 2 ∧
      lam_lo ^ 2 ≤ a ^ 2 / (1 + b ^ 2) ∧
      A_lo ≤ a * (3 * (31415 / 10000) / 2 - (b - b ^ 3 / 3 + b ^ 5 / 5)) ∧
      (31416 / 10000 / 2) * om_hi ≤ phi_hi * (1 + A_lo / 16) ^ 16 ∧
      b * (3 * (31416 / 10000) / 2 -
        (a - a ^ 3 / 3 + a ^ 5 / 5 - a ^ 7 / 7 + a ^ 9 / 9 - a ^ 11 / 11) + phi_hi) ≤ E_hi ∧
      E_hi / 8 ≤ 1 ∧
      1 + E_hi / 8 + (E_hi / 8) ^ 2 / 2 + (E_hi / 8) ^ 3 / 6 + (E_hi / 8) ^ 4 / 24 +
        (E_hi / 8) ^ 5 / 120 + (E_hi / 8) ^ 6 / 720 +
        (E_hi / 8) ^ 7 * 8 / (5040 * 7) ≤ exp1_hi ∧
      1 + (c_hi / (31415 / 10000)) * (exp1_hi ^ 8 - lam_lo) < 7)
    {c : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (ha_le : (a : ℝ) ≤ Real.sqrt (2 - c ^ 2) / Real.sqrt (2 + c ^ 2))
    (hb_ge : Real.sqrt (2 - c ^ 2) / Real.sqrt (2 + c ^ 2) ≤ (b : ℝ)) :
    Ls c < 7 := by
  rcases hchk with ⟨ha, hb, hab, hc_pos, hom_pos, hlam_nn, hA_nn, hphi_pos, hE_nn, _,
    hc_sq, hom_sq, hlam_sq, hA, hphi, hE, hE8, hexp1, hls⟩
  let r := Real.sqrt (2 - c ^ 2) / Real.sqrt (2 + c ^ 2)
  have h2sub_pos : 0 < 2 - c ^ 2 := by linarith
  have h2add_pos : 0 < 2 + c ^ 2 := by positivity
  have hr_pos : 0 < r := div_pos (Real.sqrt_pos.mpr h2sub_pos) (Real.sqrt_pos.mpr h2add_pos)
  have hlam_def' : lam c = Real.sqrt (2 - c ^ 2) / 2 := lam_def c
  have hom_def' : om c = Real.sqrt (2 + c ^ 2) / 2 := om_def c
  have hr_eq : lam c / om c = r := by rw [hlam_def', hom_def']; dsimp only [r]; field_simp
  have hsum : lam c ^ 2 + om c ^ 2 = 1 := lam_sq_add_om_sq hc2.le
  have hsub : lam c ^ 2 - om c ^ 2 = -c ^ 2 / 2 := lam_sq_sub_om_sq hc2.le
  have hom_pos' : 0 < om c := om_pos c
  have hlam_pos' : 0 < lam c := lam_pos hc2
  have h1r2 : 0 < 1 + r ^ 2 := by positivity
  have hom_sq_r : om c ^ 2 = 1 / (1 + r ^ 2) := by
    refine eq_div_of_mul_eq h1r2.ne' ?_
    rw [← hr_eq]; field_simp [hom_pos'.ne']; linarith
  have hlam_sq_r : lam c ^ 2 = r ^ 2 / (1 + r ^ 2) := by
    rw [show lam c = r * om c by rw [← hr_eq]; field_simp [hom_pos'.ne'], mul_pow, hom_sq_r]
    ring
  have hc_sq_r : c ^ 2 = 2 * (1 - r ^ 2) / (1 + r ^ 2) := by
    have h1 : c ^ 2 = 2 * (om c ^ 2 - lam c ^ 2) := by linarith
    rw [h1, hom_sq_r, hlam_sq_r]; ring
  have haR : (0 : ℝ) ≤ a := rat_cast_nonneg ha
  have hbR : (b : ℝ) ≤ 1 := by exact_mod_cast hb
  have hb_nn : (0 : ℝ) ≤ b := le_trans haR (rat_cast_le hab)
  have hc_le : c ≤ (c_hi : ℝ) := by
    have h1 : c ^ 2 ≤ (c_hi : ℝ) ^ 2 := by
      rw [hc_sq_r]
      exact (ratio_c_sq_anti haR ha_le).trans (by exact_mod_cast hc_sq)
    exact (sq_le_sq₀ hc0.le (rat_cast_nonneg hc_pos.le)).mp h1
  have hom_le : om c ≤ (om_hi : ℝ) := by
    have h1 : om c ^ 2 ≤ (om_hi : ℝ) ^ 2 := by
      rw [hom_sq_r]
      have hdiv : 1 / (1 + r ^ 2) ≤ 1 / (1 + (a : ℝ) ^ 2) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith [haR, ha_le])
      exact hdiv.trans (by exact_mod_cast hom_sq)
    exact (sq_le_sq₀ hom_pos'.le (rat_cast_nonneg hom_pos.le)).mp h1
  have hlam_ge : (lam_lo : ℝ) ≤ lam c := by
    have h1 : (lam_lo : ℝ) ^ 2 ≤ lam c ^ 2 := by
      rw [hlam_sq_r]
      exact (by exact_mod_cast hlam_sq : (lam_lo : ℝ) ^ 2 ≤ _).trans
        (ratio_lam_sq_mono haR ha_le hb_ge)
    exact (sq_le_sq₀ (rat_cast_nonneg hlam_nn) hlam_pos'.le).mp h1
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  have hA_le : (A_lo : ℝ) ≤ r * (3 * Real.pi / 2 - Real.arctan r) := by
    have harc_b : Real.arctan r ≤ (b : ℝ) - (b : ℝ) ^ 3 / 3 + (b : ℝ) ^ 5 / 5 :=
      (Real.arctan_mono hb_ge).trans (arctan_le_poly5 hb_nn)
    have hAR : (A_lo : ℝ) ≤ (a : ℝ) * (3 * (31415 / 10000 : ℝ) / 2 -
        ((b : ℝ) - (b : ℝ) ^ 3 / 3 + (b : ℝ) ^ 5 / 5)) := by
      have := rat_cast_le hA; push_cast at this; exact this
    have hb3 : 0 ≤ (b : ℝ) ^ 3 := by positivity
    have hb5 : (b : ℝ) ^ 5 ≤ 1 := pow_le_one₀ hb_nn hbR
    have hbr_pos : 0 < 3 * (31415 / 10000 : ℝ) / 2 -
        ((b : ℝ) - (b : ℝ) ^ 3 / 3 + (b : ℝ) ^ 5 / 5) := by linarith
    exact hAR.trans (mul_le_mul ha_le (by linarith) hbr_pos.le hr_pos.le)
  have hphi_mem := phiStar_mem_Ioo hc0 hc2
  have hphi_eq := phiStar_exp_mul_sin hc0 hc2
  change Real.exp (r * (3 * Real.pi / 2 - Real.arctan r + phiStar c)) *
      Real.sin (phiStar c) = om c at hphi_eq
  have hsin_pos : 0 < Real.sin (phiStar c) :=
    Real.sin_pos_of_pos_of_lt_pi hphi_mem.1 (lt_trans hphi_mem.2 (half_lt_self Real.pi_pos))
  have hphi_le : phiStar c ≤ (phi_hi : ℝ) := by
    have hsin_ge : (2 / Real.pi) * phiStar c ≤ Real.sin (phiStar c) :=
      Real.mul_le_sin hphi_mem.1.le hphi_mem.2.le
    have hA_nnR : (0 : ℝ) ≤ A_lo := rat_cast_nonneg hA_nn
    have hexp_ge : (1 + (A_lo : ℝ) / 16) ^ 16 ≤
        Real.exp (r * (3 * Real.pi / 2 - Real.arctan r + phiStar c)) := by
      have hpow : (1 + (A_lo : ℝ) / 16) ^ 16 ≤ Real.exp (A_lo : ℝ) := by
        have h16 := pow_le_pow_left₀ (by positivity)
          (by linarith [Real.add_one_le_exp ((A_lo : ℝ) / 16)] :
            1 + (A_lo : ℝ) / 16 ≤ Real.exp ((A_lo : ℝ) / 16)) 16
        rwa [← Real.exp_nat_mul, show (↑(16 : ℕ) : ℝ) * ((A_lo : ℝ) / 16) = (A_lo : ℝ) by
          norm_num; ring] at h16
      have hle_exp : (A_lo : ℝ) ≤ r * (3 * Real.pi / 2 - Real.arctan r + phiStar c) := by
        have : 0 ≤ r * phiStar c := mul_nonneg hr_pos.le hphi_mem.1.le
        linarith
      exact hpow.trans (Real.exp_le_exp.mpr hle_exp)
    have hpow_pos : 0 < (1 + (A_lo : ℝ) / 16) ^ 16 := by positivity
    have hprod : (2 / Real.pi) * phiStar c * (1 + (A_lo : ℝ) / 16) ^ 16 ≤ (om_hi : ℝ) := by
      have h1 := mul_le_mul hsin_ge hexp_ge hpow_pos.le hsin_pos.le
      rw [mul_comm (Real.sin (phiStar c)), hphi_eq] at h1
      exact h1.trans hom_le
    have hphiR : (31416 / 10000 / 2 : ℝ) * (om_hi : ℝ) ≤
        (phi_hi : ℝ) * (1 + (A_lo : ℝ) / 16) ^ 16 := by
      have := rat_cast_le hphi; push_cast at this; exact this
    have h2 : phiStar c * (1 + (A_lo : ℝ) / 16) ^ 16 ≤ (Real.pi / 2) * (om_hi : ℝ) := by
      have := mul_le_mul_of_nonneg_left hprod (half_pos Real.pi_pos).le
      rw [show Real.pi / 2 * (2 / Real.pi * phiStar c * (1 + (A_lo : ℝ) / 16) ^ 16) =
        phiStar c * (1 + (A_lo : ℝ) / 16) ^ 16 by field_simp [Real.pi_ne_zero]] at this
      exact this
    have h3 : (Real.pi / 2) * (om_hi : ℝ) ≤ (31416 / 10000 / 2 : ℝ) * (om_hi : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (rat_cast_nonneg hom_pos.le)
    exact le_of_mul_le_mul_right ((h2.trans h3).trans hphiR) hpow_pos
  have harc_a_ge : (a : ℝ) - (a : ℝ) ^ 3 / 3 + (a : ℝ) ^ 5 / 5 - (a : ℝ) ^ 7 / 7 +
      (a : ℝ) ^ 9 / 9 - (a : ℝ) ^ 11 / 11 ≤ Real.arctan r :=
    (arctan_ge_poly11 haR).trans (Real.arctan_mono ha_le)
  have hE_ge : r * (3 * Real.pi / 2 - Real.arctan r + phiStar c) ≤ (E_hi : ℝ) := by
    have hER : (b : ℝ) * (3 * (31416 / 10000 : ℝ) / 2 -
        ((a : ℝ) - (a : ℝ) ^ 3 / 3 + (a : ℝ) ^ 5 / 5 - (a : ℝ) ^ 7 / 7 +
          (a : ℝ) ^ 9 / 9 - (a : ℝ) ^ 11 / 11) + (phi_hi : ℝ)) ≤ (E_hi : ℝ) := by
      have := rat_cast_le hE; push_cast at this; exact this
    have hfac_pos : 0 ≤ 3 * Real.pi / 2 - Real.arctan r + phiStar c := by
      have := Real.arctan_lt_pi_div_two r; linarith [hphi_mem.1]
    have hfac_le : 3 * Real.pi / 2 - Real.arctan r + phiStar c ≤
        3 * (31416 / 10000 : ℝ) / 2 -
        ((a : ℝ) - (a : ℝ) ^ 3 / 3 + (a : ℝ) ^ 5 / 5 - (a : ℝ) ^ 7 / 7 +
          (a : ℝ) ^ 9 / 9 - (a : ℝ) ^ 11 / 11) + (phi_hi : ℝ) := by linarith
    exact (mul_le_mul hb_ge hfac_le hfac_pos hb_nn).trans hER
  have hexp_le : Real.exp (r * (3 * Real.pi / 2 - Real.arctan r + phiStar c)) ≤
      (exp1_hi : ℝ) ^ 8 := by
    have hE_nnR : (0 : ℝ) ≤ E_hi := rat_cast_nonneg hE_nn
    have hE8R : (E_hi : ℝ) / (8 : ℝ) ≤ 1 := by
      have := rat_cast_le hE8; push_cast at this; exact this
    have hexp1R : 1 + (E_hi : ℝ) / 8 + ((E_hi : ℝ) / 8) ^ 2 / 2 + ((E_hi : ℝ) / 8) ^ 3 / 6 +
        ((E_hi : ℝ) / 8) ^ 4 / 24 + ((E_hi : ℝ) / 8) ^ 5 / 120 + ((E_hi : ℝ) / 8) ^ 6 / 720 +
        ((E_hi : ℝ) / 8) ^ 7 * 8 / (5040 * 7) ≤ (exp1_hi : ℝ) := by
      have := rat_cast_le hexp1; push_cast at this; exact this
    have hstep := (exp_bound_deg7 (div_nonneg hE_nnR (by norm_num : (0 : ℝ) ≤ 8)) hE8R).trans hexp1R
    have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hstep 8
    rw [← Real.exp_nat_mul, show (↑(8 : ℕ) : ℝ) * ((E_hi : ℝ) / 8) = (E_hi : ℝ) by
      norm_num; ring] at hpow
    exact (Real.exp_le_exp.mpr hE_ge).trans hpow
  have hLs_eq : Ls c = 1 + (c / Real.pi) * (om c / Real.tan (phiStar c) - lam c) := by
    have hnt := neg_thetaMin_eq_div_tan_add hc0 hc2
    rw [← hlam_def', ← hom_def'] at hnt
    have hr2 : Real.sqrt (2 - c ^ 2) = 2 * lam c := by rw [hlam_def']; ring
    rw [Ls_def, hr2, show thetaMin c = -(om c / Real.tan (phiStar c) + lam c) by linarith]
    ring
  have hcos_le : om c / Real.tan (phiStar c) ≤ om c / Real.sin (phiStar c) := by
    rw [Real.tan_eq_sin_div_cos, div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hom_pos'.le (Real.cos_le_one _))
      hsin_pos.le
  have hsin_exp : om c / Real.sin (phiStar c) =
      Real.exp (r * (3 * Real.pi / 2 - Real.arctan r + phiStar c)) := by
    dsimp only [r]
    rw [← hphi_eq, mul_div_cancel_right₀ _ hsin_pos.ne']
  have hbrack_nn : 0 ≤ om c / Real.tan (phiStar c) - lam c := by
    have hnt := neg_thetaMin_eq_div_tan_add hc0 hc2
    rw [← hlam_def', ← hom_def'] at hnt
    have hlt := thetaMin_lt_neg_sqrt hc0 hc2
    have hr2 : Real.sqrt (2 - c ^ 2) = 2 * lam c := by rw [hlam_def']; ring
    linarith
  have hbrack_le : om c / Real.tan (phiStar c) - lam c ≤ (exp1_hi : ℝ) ^ 8 - (lam_lo : ℝ) := by
    linarith [hcos_le, hsin_exp, hexp_le, hlam_ge]
  have hcpi_le : c / Real.pi ≤ (c_hi : ℝ) / (31415 / 10000 : ℝ) :=
    div_le_div₀ (rat_cast_nonneg hc_pos.le) hc_le (by norm_num) hpi_lo.le
  have hprod : (c / Real.pi) * (om c / Real.tan (phiStar c) - lam c) ≤
      ((c_hi : ℝ) / (31415 / 10000 : ℝ)) * ((exp1_hi : ℝ) ^ 8 - (lam_lo : ℝ)) :=
    mul_le_mul hcpi_le hbrack_le hbrack_nn (by positivity)
  have hlsR : 1 + ((c_hi : ℝ) / (31415 / 10000 : ℝ)) * ((exp1_hi : ℝ) ^ 8 - (lam_lo : ℝ)) < 7 := by
    have : ((1 + (c_hi / (31415 / 10000)) * (exp1_hi ^ 8 - lam_lo) : ℚ) : ℝ) < ((7 : ℚ) : ℝ) := by
      exact_mod_cast hls
    push_cast at this
    exact this
  linarith

/-- Uniform strict bound $L_s(c) < 7$ for all $c \in (0, \sqrt{2})$. -/
theorem Ls_lt_seven {c : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2) : Ls c < 7 := by
  let r := Real.sqrt (2 - c ^ 2) / Real.sqrt (2 + c ^ 2)
  have hr_pos : 0 < r :=
    div_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (by positivity))
  have hr_lt1 : r < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (by positivity))]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith [sq_pos_of_pos hc0])
  rcases le_or_gt r (35 / 100) with h | h
  · exact ls_bound_on_Icc 0 (35 / 100) (14143 / 10000) 1 0 0 (15708 / 10000) (21992 / 10000)
      (13164 / 10000) (by norm_num) hc0 hc2
      (by change _ ≤ r; push_cast; linarith) (by change r ≤ _; push_cast; linarith)
  rcases le_or_gt r (55 / 100) with h1 | h1
  · exact ls_bound_on_Icc (35 / 100) (55 / 100) (12504 / 10000) (9439 / 10000) (3066 / 10000)
      (14726 / 10000) (3625 / 10000) (26061 / 10000) (138509 / 100000) (by norm_num) hc0 hc2
      (by change _ ≤ r; push_cast; linarith) (by change r ≤ _; push_cast; linarith)
  rcases le_or_gt r (65 / 100) with h2 | h2
  · exact ls_bound_on_Icc (55 / 100) (65 / 100) (10349 / 10000) (8763 / 10000) (4611 / 10000)
      (22718 / 10000) (1646 / 10000) (28433 / 10000) (142677 / 100000) (by norm_num) hc0 hc2
      (by change _ ≤ r; push_cast; linarith) (by change r ≤ _; push_cast; linarith)
  rcases le_or_gt r (70 / 100) with h3 | h3
  · exact ls_bound_on_Icc (65 / 100) (70 / 100) (9011 / 10000) (8385 / 10000) (5325 / 10000)
      (26604 / 10000) (1125 / 10000) (29742 / 10000) (145031 / 100000) (by norm_num) hc0 hc2
      (by change _ ≤ r; push_cast; linarith) (by change r ≤ _; push_cast; linarith)
  rcases le_or_gt r (75 / 100) with h4 | h4
  · exact ls_bound_on_Icc (70 / 100) (75 / 100) (8274 / 10000) (8193 / 10000) (5599 / 10000)
      (28387 / 10000) (944 / 10000) (31475 / 10000) (148207 / 100000) (by norm_num) hc0 hc2
      (by change _ ≤ r; push_cast; linarith) (by change r ≤ _; push_cast; linarith)
  rcases le_or_gt r (78 / 100) with h5 | h5
  · exact ls_bound_on_Icc (75 / 100) (78 / 100) (7484 / 10000) (8 / 10) (5913 / 10000)
      (30245 / 10000) (788 / 10000) (32362 / 10000) (14986 / 10000) (by norm_num) hc0 hc2
      (by change _ ≤ r; push_cast; linarith) (by change r ≤ _; push_cast; linarith)
  rcases le_or_gt r (80 / 100) with h6 | h6
  · exact ls_bound_on_Icc (78 / 100) (80 / 100) (6979 / 10000) (7886 / 10000) (609 / 1000)
      (31335 / 10000) (709 / 10000) (32983 / 10000) (151027 / 100000) (by norm_num) hc0 hc2
      (by change _ ≤ r; push_cast; linarith) (by change r ≤ _; push_cast; linarith)
  rcases le_or_gt r (815 / 1000) with h7 | h7
  · exact ls_bound_on_Icc (80 / 100) (815 / 1000) (6626 / 10000) (7809 / 10000) (6201 / 10000)
      (32046 / 10000) (661 / 10000) (33468 / 10000) (151946 / 100000) (by norm_num) hc0 hc2
      (by change _ ≤ r; push_cast; linarith) (by change r ≤ _; push_cast; linarith)
  rcases le_or_gt r (830 / 1000) with h8 | h8
  · exact ls_bound_on_Icc (815 / 1000) (830 / 1000) (6353 / 10000) (7752 / 10000) (6271 / 10000)
      (32551 / 10000) (63 / 1000) (33989 / 10000) (152939 / 100000) (by norm_num) hc0 hc2
      (by change _ ≤ r; push_cast; linarith) (by change r ≤ _; push_cast; linarith)
  rcases le_or_gt r (845 / 1000) with h9 | h9
  · exact ls_bound_on_Icc (830 / 1000) (845 / 1000) (607 / 1000) (7695 / 10000) (6339 / 10000)
      (33052 / 10000) (6 / 100) (3451 / 1000) (153938 / 100000) (by norm_num) hc0 hc2
      (by change _ ≤ r; push_cast; linarith) (by change r ≤ _; push_cast; linarith)
  rcases le_or_gt r (860 / 1000) with h10 | h10
  · exact ls_bound_on_Icc (845 / 1000) (860 / 1000) (5777 / 10000) (7639 / 10000) (6406 / 10000)
      (33548 / 10000) (571 / 10000) (3503 / 1000) (154942 / 100000) (by norm_num) hc0 hc2
      (by change _ ≤ r; push_cast; linarith) (by change r ≤ _; push_cast; linarith)
  rcases le_or_gt r (875 / 1000) with h11 | h11
  · exact ls_bound_on_Icc (860 / 1000) (875 / 1000) (5472 / 10000) (7582 / 10000) (6472 / 10000)
      (34038 / 10000) (545 / 10000) (35554 / 10000) (15596 / 10000) (by norm_num) hc0 hc2
      (by change _ ≤ r; push_cast; linarith) (by change r ≤ _; push_cast; linarith)
  rcases le_or_gt r (890 / 1000) with h12 | h12
  · exact ls_bound_on_Icc (875 / 1000) (890 / 1000) (5153 / 10000) (7526 / 10000) (6536 / 10000)
      (34523 / 10000) (519 / 10000) (36078 / 10000) (156985 / 100000) (by norm_num) hc0 hc2
      (by change _ ≤ r; push_cast; linarith) (by change r ≤ _; push_cast; linarith)
  rcases le_or_gt r (905 / 1000) with h13 | h13
  · exact ls_bound_on_Icc (890 / 1000) (905 / 1000) (4817 / 10000) (747 / 1000) (6598 / 10000)
      (35002 / 10000) (496 / 10000) (36606 / 10000) (158024 / 100000) (by norm_num) hc0 hc2
      (by change _ ≤ r; push_cast; linarith) (by change r ≤ _; push_cast; linarith)
  rcases le_or_gt r (920 / 1000) with h14 | h14
  · exact ls_bound_on_Icc (905 / 1000) (920 / 1000) (4461 / 10000) (7415 / 10000) (666 / 1000)
      (35475 / 10000) (473 / 10000) (37136 / 10000) (159075 / 100000) (by norm_num) hc0 hc2
      (by change _ ≤ r; push_cast; linarith) (by change r ≤ _; push_cast; linarith)
  rcases le_or_gt r (950 / 1000) with h15 | h15
  · exact ls_bound_on_Icc (920 / 1000) (950 / 1000) (4079 / 10000) (736 / 1000) (6669 / 10000)
      (35818 / 10000) (457 / 10000) (3828 / 1000) (161366 / 100000) (by norm_num) hc0 hc2
      (by change _ ≤ r; push_cast; linarith) (by change r ≤ _; push_cast; linarith)
  · exact ls_bound_on_Icc (950 / 1000) 1 (3202 / 10000) (725 / 1000) (6717 / 10000)
      (36533 / 10000) (425 / 10000) (40174 / 10000) (165232 / 100000) (by norm_num) hc0 hc2
      (by change _ ≤ r; push_cast; linarith) (by change r ≤ _; push_cast; linarith)

private lemma max_number_of_p {c p : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (hp0 : 0 < p) (hp1 : p < 1) :
    {z | IsEvenOneTroughedWave c (p * c ^ 4 / 4) z}.Finite ∧
      {z | IsEvenOneTroughedWave c (p * c ^ 4 / 4) z}.ncard ≤ 6 := by
  let ξ := p * c ^ 4 / 4
  have hLs7 : Ls c < 7 := Ls_lt_seven hc0 hc2
  by_cases hp : p ≤ p0 c
  · refine card_le_of_floor_Lfun_bounds hc0 hc2 hp0 hp1 6
      (fun θ hθ_mem ↦ theta1_ne_of_p_le_p0 hc0 hc2 hp1.le hp (lt_trans hθ_mem.2 (theta2_neg hc2)))
      ((Lfun_strictAntiOn_Iio_theta2 hc0 hc2 hp0 hp1 hp).injOn.mono fun _ h ↦ h.2) ?_
    intro θ hθ_mem
    have := Lfun_lt_Ls hc0 hc2 hp0 hp1 hθ_mem
    push_cast; linarith
  · push Not at hp
    by_cases hmin : theta1 c p ≤ thetaMin c
    · refine card_le_of_floor_Lfun_bounds hc0 hc2 hp0 hp1 6
        (fun θ hθ_mem ↦ (lt_of_le_of_lt hmin hθ_mem.1).ne')
        ((Lfun_strictAntiOn_Ioo_theta1_theta2 hc0 hc2 hp0 hp1).injOn.mono
          (show Set.Ioo (thetaMin c) (theta2 c p) ⊆ Set.Ioo (theta1 c p) (theta2 c p) from
            fun _ h ↦ ⟨lt_of_le_of_lt hmin h.1, h.2⟩)) ?_
      intro θ hθ_mem
      have := Lfun_lt_Ls hc0 hc2 hp0 hp1 hθ_mem
      push_cast; linarith
    · push Not at hmin
      let α := L2Term c ξ (theta1 c p)
      have hα_lt6 : α < 6 := by
        linarith [L2Term_theta1_lt_Ls_sub_one hc0 hc2 hp0 hp1 hp hmin]
      have hα_pos : 0 < α := (L2Term_at_theta1_mem_Ioo hc0 hc2 hp0 hp1 hp).1
      let M : ℕ := Nat.floor α
      have hM_le_α : (M : ℝ) ≤ α := Nat.floor_le hα_pos.le
      have hM_lt : α < (M : ℝ) + 1 := Nat.lt_floor_add_one α
      have hM_le5 : M ≤ 5 := by
        have hlt6 : (M : ℝ) < 6 := hM_le_α.trans_lt hα_lt6
        have : M < 6 := by exact_mod_cast hlt6
        omega
      obtain ⟨hfin, hle⟩ := card_le_of_p_gt_p0_bounds hc0 hc2 hp0 hp1 hp (M + 2) 6 M
        (fun θ hlt hmin_θ ↦ by
          have h1 := Lfun_lt_at_theta1 hc0 hc2 hp0 hp1 hp hlt
          have h2 := Lfun_lt_Ls hc0 hc2 hp0 hp1
            ⟨hmin_θ, hlt.trans (theta1_lt_theta2_of_p_gt_p0 hc0 hc2 hp1 hp)⟩
          exact ⟨by push_cast; linarith, by push_cast; linarith⟩)
        hM_lt
        (fun θ hmem_Ioo ↦ by
          have h1 := Lfun_gt_at_theta1 hc0 hc2 hp0 hp1 hp hmem_Ioo.1 hmem_Ioo.2
          linarith)
      exact ⟨hfin, hle.trans (by omega)⟩

/-- Maximum multiplicity bound for the reduced ODE with unrescaled stiffness ratio
$0 < \xi < c^4 / 4$: there are at most $6$ even one-troughed travelling wave profiles. -/
theorem theorem_max_number_xi {c ξ : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (hξ0 : 0 < ξ) (hξ : ξ < c ^ 4 / 4) :
    {z | IsEvenOneTroughedWave c ξ z}.Finite ∧
      {z | IsEvenOneTroughedWave c ξ z}.ncard ≤ 6 := by
  let p : ℝ := 4 * ξ / c ^ 4
  have hc4 : 0 < c ^ 4 := pow_pos hc0 4
  have hp0 : 0 < p := by dsimp only [p]; positivity
  have hp1 : p < 1 := by dsimp only [p]; rw [div_lt_one hc4]; linarith
  have hξ_eq : p * c ^ 4 / 4 = ξ := by
    dsimp only [p]; field_simp [hc4.ne']
  simpa only [hξ_eq] using max_number_of_p hc0 hc2 hp0 hp1

/-- Main multiplicity theorem: for $0 < c$, $c^2 < 2$, $0 < a$, $0 < b$, and $b / a < c^4 / 4$,
there are at most $6$ even one-troughed travelling wave profiles. -/
theorem theorem_max_number {c a b : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (ha : 0 < a) (hb : 0 < b) (hba : b / a < c ^ 4 / 4) :
    {z | IsEvenOneTroughedWave c (b / a) z}.Finite ∧
      {z | IsEvenOneTroughedWave c (b / a) z}.ncard ≤ 6 :=
  theorem_max_number_xi hc0 hc2 (div_pos hb ha) hba

/-- PDE-level multiplicity bound: for $0 < c$, $c^2 < 2$, $0 < a$, $0 < b$, and $b / a < c^4 / 4$,
the set of classical bending-beam PDE solutions lifted from even one-troughed travelling wave
profiles is finite of cardinality at most $6$. -/
theorem theorem_max_number_pde {c a b : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (ha : 0 < a) (hb : 0 < b) (hba : b / a < c ^ 4 / 4) :
    {u | IsBeamPDESolution a b u ∧
      ∃ z, u = travellingWaveProfileToPDE a c z ∧ IsEvenOneTroughedWave c (b / a) z}.Finite ∧
    {u | IsBeamPDESolution a b u ∧
      ∃ z, u = travellingWaveProfileToPDE a c z ∧ IsEvenOneTroughedWave c (b / a) z}.ncard ≤ 6 := by
  let S_ode : Set (ℝ → ℝ) := {z | IsEvenOneTroughedWave c (b / a) z}
  let S_pde : Set (ℝ × ℝ → ℝ) := {u | IsBeamPDESolution a b u ∧
    ∃ z, u = travellingWaveProfileToPDE a c z ∧ IsEvenOneTroughedWave c (b / a) z}
  obtain ⟨hfin, hcard⟩ := theorem_max_number hc0 hc2 ha hb hba
  have hsub : S_pde ⊆ travellingWaveProfileToPDE a c '' S_ode := by
    rintro u ⟨_, z, rfl, hz⟩
    exact ⟨z, hz, rfl⟩
  have hfin_im : (travellingWaveProfileToPDE a c '' S_ode).Finite := hfin.image _
  refine ⟨hfin_im.subset hsub, ?_⟩
  exact (Set.ncard_le_ncard hsub hfin_im).trans
    ((Set.ncard_image_le hfin).trans hcard)

/-! ### 5. Repaired `p → 0+` Limit Formula and Source Disproof -/

private lemma tendsto_kappa1_zero {c : ℝ} :
    Tendsto (fun p ↦ kappa1 c (p * c ^ 4 / 4)) (𝓝[>] 0) (nhds 0) := by
  have hcont : Continuous (fun p : ℝ ↦ Real.sqrt ((c ^ 2 - Real.sqrt (c ^ 4 -
      4 * (p * c ^ 4 / 4))) / 2)) := by fun_prop
  have hat0 := hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hval : Real.sqrt ((c ^ 2 - Real.sqrt (c ^ 4 - 4 * ((0 : ℝ) * c ^ 4 / 4))) / 2) = 0 := by
    rw [zero_mul, zero_div, mul_zero, sub_zero,
      show c ^ 4 = (c ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg c), sub_self, zero_div,
      Real.sqrt_zero]
  rw [hval] at hat0
  exact hat0.congr fun p ↦ (kappa1_def c _).symm

private lemma tendsto_kappa1_sq_zero {c : ℝ} :
    Tendsto (fun p ↦ kappa1 c (p * c ^ 4 / 4) ^ 2) (𝓝[>] 0) (nhds 0) := by
  simpa using tendsto_kappa1_zero.pow 2

private lemma tendsto_kappa2_zero {c : ℝ} (hc0 : 0 < c) :
    Tendsto (fun p ↦ kappa2 c (p * c ^ 4 / 4)) (𝓝[>] 0) (nhds c) := by
  have hcont : Continuous (fun p : ℝ ↦ Real.sqrt ((c ^ 2 + Real.sqrt (c ^ 4 -
      4 * (p * c ^ 4 / 4))) / 2)) := by fun_prop
  have hat0 := hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hval : Real.sqrt ((c ^ 2 + Real.sqrt (c ^ 4 - 4 * ((0 : ℝ) * c ^ 4 / 4))) / 2) = c := by
    rw [zero_mul, zero_div, mul_zero, sub_zero,
      show c ^ 4 = (c ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg c),
      show (c ^ 2 + c ^ 2) / 2 = c ^ 2 by ring, Real.sqrt_sq hc0.le]
  rw [hval] at hat0
  exact hat0.congr fun p ↦ (kappa2_def c _).symm

private lemma tendsto_L1Term_zero {c θ : ℝ} (hc0 : 0 < c)
    (hA : c ^ 2 - 1 + c ^ 2 * θ * Real.sqrt (2 - c ^ 2) ≠ 0)
    (hB : Real.sqrt (2 - c ^ 2) + θ * (1 - c ^ 2) ≠ 0) :
    Tendsto (fun p ↦ L1Term c (p * c ^ 4 / 4) θ) (𝓝[>] 0)
      (nhds ((if 0 < (c ^ 2 - 1 + c ^ 2 * θ * Real.sqrt (2 - c ^ 2)) /
          (c * (Real.sqrt (2 - c ^ 2) + θ * (1 - c ^ 2))) then (1 : ℝ) else 0) +
        Real.arctan ((c * (c ^ 2 - 1) * θ - c * Real.sqrt (2 - c ^ 2)) /
          (c ^ 2 - 1 + c ^ 2 * θ * Real.sqrt (2 - c ^ 2))) / Real.pi)) := by
  let ξ : ℝ → ℝ := fun p ↦ p * c ^ 4 / 4
  let r := Real.sqrt (2 - c ^ 2)
  let A := c ^ 2 - 1 + c ^ 2 * θ * r
  let B := c * (r + θ * (1 - c ^ 2))
  have hB_ne : B ≠ 0 := mul_ne_zero hc0.ne' hB
  let q : ℝ → ℝ := fun p ↦ 2 / (1 + Real.sqrt (1 - p))
  have hq : Tendsto q (𝓝[>] 0) (nhds 1) := by
    have hca : ContinuousAt q 0 := by
      dsimp only [q]
      refine ContinuousAt.div continuousAt_const (continuousAt_const.add ?_) (by norm_num)
      fun_prop
    have hq0 : q 0 = 1 := by dsimp only [q]; norm_num
    rw [← hq0]; exact hca.tendsto.mono_left nhdsWithin_le_nhds
  have hk1_sq_eq : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      kappa1 c (ξ p) ^ 2 = (p * c ^ 2 / 4) * q p := fun p hp ↦ by
    have hs : Real.sqrt (1 - p) ^ 2 = 1 - p := Real.sq_sqrt (by linarith [hp.2])
    have h1p : 1 + Real.sqrt (1 - p) ≠ 0 := by positivity
    calc kappa1 c (ξ p) ^ 2
        = c ^ 2 * (1 - Real.sqrt (1 - p)) / 2 := kappa1_sq_eq_p hc0 hp.1
      _ = c ^ 2 * ((1 - Real.sqrt (1 - p)) * (1 + Real.sqrt (1 - p))) /
            (2 * (1 + Real.sqrt (1 - p))) := by field_simp [h1p]
      _ = c ^ 2 * (1 - Real.sqrt (1 - p) ^ 2) / (2 * (1 + Real.sqrt (1 - p))) := by ring
      _ = (p * c ^ 2 / 4) * q p := by rw [hs]; dsimp only [q]; field_simp [h1p]; ring
  let num1' : ℝ → ℝ := fun p ↦ kappa2 c (ξ p) * (-q p + c ^ 2 + c ^ 2 * θ * r)
  let denom1' : ℝ → ℝ := fun p ↦ c ^ 2 * (θ * kappa1 c (ξ p) ^ 2 + r + θ * (1 - c ^ 2))
  have hnum_lim : Tendsto num1' (𝓝[>] 0) (nhds (c * A)) := by
    have h2 : Tendsto (fun p ↦ -q p + c ^ 2 + c ^ 2 * θ * r) (𝓝[>] 0) (nhds A) := by
      have h := (hq.neg.add (tendsto_const_nhds (x := c ^ 2))).add
        (tendsto_const_nhds (x := c ^ 2 * θ * r))
      rwa [show -(1 : ℝ) + c ^ 2 + c ^ 2 * θ * r = A by dsimp only [A]; ring] at h
    exact (tendsto_kappa2_zero hc0).mul h2
  have hden_lim : Tendsto denom1' (𝓝[>] 0) (nhds (c * B)) := by
    have h1 : Tendsto (fun p ↦ θ * kappa1 c (ξ p) ^ 2 + r + θ * (1 - c ^ 2))
        (𝓝[>] 0) (nhds (r + θ * (1 - c ^ 2))) := by
      have h := (((tendsto_kappa1_sq_zero (c := c)).const_mul θ).add
        (tendsto_const_nhds (x := r))).add (tendsto_const_nhds (x := θ * (1 - c ^ 2)))
      rwa [mul_zero, zero_add] at h
    have h2 := h1.const_mul (c ^ 2)
    rwa [show c ^ 2 * (r + θ * (1 - c ^ 2)) = c * B by dsimp only [B]; ring] at h2
  have hrat : Tendsto (fun p ↦ num1 c (ξ p) θ / denom1 c (ξ p) θ) (𝓝[>] 0) (nhds (A / B)) := by
    have hev : (fun p ↦ num1 c (ξ p) θ / denom1 c (ξ p) θ) =ᶠ[𝓝[>] 0]
        fun p ↦ num1' p / denom1' p := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with p hp
      have hfac_ne : p * c ^ 2 / 4 ≠ 0 := by have := hp.1; positivity
      have hkq := hk1_sq_eq p hp
      rw [num1_def, denom1_def]
      dsimp only [num1', denom1', ξ, r] at hkq ⊢
      have hnum : kappa2 c (p * c ^ 4 / 4) * (-kappa1 c (p * c ^ 4 / 4) ^ 2 + p * c ^ 4 / 4 +
            p * c ^ 4 / 4 * θ * Real.sqrt (2 - c ^ 2)) =
          (p * c ^ 2 / 4) * (kappa2 c (p * c ^ 4 / 4) *
            (-q p + c ^ 2 + c ^ 2 * θ * Real.sqrt (2 - c ^ 2))) := by rw [hkq]; ring
      have hden : p * c ^ 4 / 4 * (θ * kappa1 c (p * c ^ 4 / 4) ^ 2 + Real.sqrt (2 - c ^ 2) +
            θ * (1 - c ^ 2)) =
          (p * c ^ 2 / 4) * (c ^ 2 * (θ * kappa1 c (p * c ^ 4 / 4) ^ 2 +
            Real.sqrt (2 - c ^ 2) + θ * (1 - c ^ 2))) := by ring
      rw [hnum, hden, mul_div_mul_left _ _ hfac_ne]
    have hdiv := hnum_lim.div hden_lim (mul_ne_zero hc0.ne' hB_ne)
    rw [show (c * A) / (c * B) = A / B by field_simp [hc0.ne']] at hdiv
    exact hdiv.congr' hev.symm
  have hid : 1 / 2 + Real.arctan (A / B) / Real.pi =
      (if 0 < A / B then (1 : ℝ) else 0) +
        Real.arctan ((c * (c ^ 2 - 1) * θ - c * r) / A) / Real.pi := by
    have hBA : (A / B)⁻¹ = B / A := by rw [inv_div]
    have hneg : -(B / A) = (c * (c ^ 2 - 1) * θ - c * r) / A := by
      dsimp only [B]; field_simp [hA]; ring
    rcases lt_or_gt_of_ne (div_ne_zero hA hB_ne) with hlt | hgt
    · rw [ite_eq_right hlt.not_gt, zero_add]
      have harc := Real.arctan_inv_of_neg hlt
      rw [hBA] at harc
      have harc' : Real.arctan (A / B) = -(Real.pi / 2) + (-Real.arctan (B / A)) := by linarith
      rw [harc', ← Real.arctan_neg, hneg]
      field_simp [Real.pi_ne_zero]; ring
    · rw [ite_eq_left hgt]
      have harc := Real.arctan_inv_of_pos hgt
      rw [hBA] at harc
      have harc' : Real.arctan (A / B) = Real.pi / 2 + (-Real.arctan (B / A)) := by linarith
      rw [harc', ← Real.arctan_neg, hneg]
      field_simp [Real.pi_ne_zero]; ring
  have h1 : Tendsto (fun p ↦ 1 / 2 + Real.arctan (num1 c (ξ p) θ / denom1 c (ξ p) θ) / Real.pi)
      (𝓝[>] 0) (nhds (1 / 2 + Real.arctan (A / B) / Real.pi)) :=
    tendsto_const_nhds.add ((Real.continuous_arctan.continuousAt.tendsto.comp hrat).div_const
      Real.pi)
  rw [hid] at h1
  exact h1.congr fun p ↦ (L1Term_def c (ξ p) θ).symm

private lemma tendsto_L2Term_zero {c θ : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (hθ : θ < -Real.sqrt (2 - c ^ 2)) :
    Tendsto (fun p ↦ L2Term c (p * c ^ 4 / 4) θ) (𝓝[>] 0)
      (nhds (-(c / Real.pi) * (Real.sqrt (2 - c ^ 2) + θ))) := by
  let ξ : ℝ → ℝ := fun p ↦ p * c ^ 4 / 4
  let r := Real.sqrt (2 - c ^ 2)
  have htheta2_lim : Tendsto (theta2 c) (𝓝[>] 0) (nhds (-r)) := by
    have hca : ContinuousAt (fun p : ℝ ↦
        -2 * r / (2 - c ^ 2 + c ^ 2 * Real.sqrt (1 - p))) 0 := by
      refine ContinuousAt.div continuousAt_const (continuousAt_const.add
        (continuousAt_const.mul (by fun_prop))) ?_
      rw [sub_zero, Real.sqrt_one, mul_one, show 2 - c ^ 2 + c ^ 2 = (2 : ℝ) by ring]
      norm_num
    have hval : -2 * r / (2 - c ^ 2 + c ^ 2 * Real.sqrt (1 - (0 : ℝ))) = -r := by
      rw [sub_zero, Real.sqrt_one, mul_one, show 2 - c ^ 2 + c ^ 2 = (2 : ℝ) by ring]; ring
    have ht := hca.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    rw [hval] at ht
    exact ht.congr fun p ↦ (theta2_def c p).symm
  have hev_th2 : ∀ᶠ p in 𝓝[>] 0, p ∈ Set.Ioo (0 : ℝ) 1 ∧ θ < theta2 c p :=
    Filter.Eventually.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1))
      (htheta2_lim.eventually (Ioi_mem_nhds hθ))
  let y : ℝ → ℝ := fun p ↦ denom2 c (ξ p) θ / num2 c (ξ p) θ
  have hy_pos : ∀ᶠ p in 𝓝[>] 0, 0 < y p := by
    filter_upwards [hev_th2] with p ⟨hp, hθ2⟩
    exact div_pos_of_neg_of_neg (denom2_lt_zero hc0 hc2 hp.1 hθ2)
      (num2_neg_of_lt_theta2 hc0 hc2 hp.1 hp.2 hθ2)
  have hy_formula : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      y p = kappa1 c (ξ p) * (-(θ * (1 - kappa1 c (ξ p) ^ 2) + r)) /
        (1 - kappa1 c (ξ p) ^ 2 - kappa1 c (ξ p) ^ 2 * θ * r) := fun p hp ↦ by
    have hξ0 : 0 < ξ p := xi_pos_of_p' hc0 hp.1
    have hξ_lt : ξ p < c ^ 4 / 4 := xi_lt_of_p' hc0 hp.2
    have hk1' := kappa1_pos hξ0 hξ_lt.le
    have hk2' := kappa2_pos (ξ := ξ p) hc0.ne'
    have hsum := kappa1_sq_add_kappa2_sq (c := c) hξ0.le
    have hmul := kappa1_sq_mul_kappa2_sq (c := c) hξ0.le hξ_lt.le
    dsimp only [y]
    rw [denom2_def, num2_def]
    have hden_eq : (p * c ^ 4 / 4) * (θ * kappa2 c (ξ p) ^ 2 + r + θ * (1 - c ^ 2)) =
        kappa1 c (ξ p) ^ 2 * kappa2 c (ξ p) ^ 2 * (-(-(θ * (1 - kappa1 c (ξ p) ^ 2) + r))) := by
      change ξ p * _ = _
      linear_combination (θ * kappa2 c (ξ p) ^ 2 + r + θ * (1 - c ^ 2)) * hmul.symm -
        (kappa1 c (ξ p) ^ 2 * kappa2 c (ξ p) ^ 2 * θ) * hsum.symm
    have hnum_eq : kappa1 c (ξ p) * (-kappa2 c (ξ p) ^ 2 + p * c ^ 4 / 4 + p * c ^ 4 / 4 * θ * r) =
        -kappa1 c (ξ p) * kappa2 c (ξ p) ^ 2 *
          (1 - kappa1 c (ξ p) ^ 2 - kappa1 c (ξ p) ^ 2 * θ * r) := by
      change kappa1 c (ξ p) * (-kappa2 c (ξ p) ^ 2 + ξ p + ξ p * θ * r) = _
      linear_combination (kappa1 c (ξ p) * (1 + θ * r)) * hmul.symm
    change ((p * c ^ 4 / 4) * (θ * kappa2 c (ξ p) ^ 2 + r + θ * (1 - c ^ 2))) /
        (kappa1 c (ξ p) * (-kappa2 c (ξ p) ^ 2 + p * c ^ 4 / 4 + p * c ^ 4 / 4 * θ * r)) = _
    rw [hden_eq, hnum_eq]
    field_simp [hk1'.ne', hk2'.ne']
  have hden_lim : Tendsto (fun p ↦ 1 - kappa1 c (ξ p) ^ 2 - kappa1 c (ξ p) ^ 2 * θ * r)
      (𝓝[>] 0) (nhds 1) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_kappa1_sq_zero (c := c))).sub
      (((tendsto_kappa1_sq_zero (c := c)).const_mul θ).mul_const r)
    simpa [mul_assoc, mul_comm θ] using h
  have hfac_lim : Tendsto (fun p ↦ -(θ * (1 - kappa1 c (ξ p) ^ 2) + r)) (𝓝[>] 0)
      (nhds (-(r + θ))) := by
    have h := ((((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_kappa1_sq_zero (c := c))).const_mul θ).add (tendsto_const_nhds (x := r))).neg
    rwa [sub_zero, mul_one, add_comm θ r] at h
  have hy_lim : Tendsto y (𝓝[>] 0) (nhds 0) := by
    have h := ((tendsto_kappa1_zero (c := c)).mul hfac_lim).div hden_lim one_ne_zero
    rw [zero_mul, zero_div] at h
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with p hp
    exact (hy_formula p hp).symm
  have harc_slope : Tendsto (fun p ↦ Real.arctan (y p) / y p) (𝓝[>] 0) (nhds 1) := by
    have hslope := (Real.hasDerivAt_arctan 0).tendsto_slope_zero
    simp only [zero_add, Real.arctan_zero, sub_zero, smul_eq_mul, inv_mul_eq_div] at hslope
    have hslope' : Tendsto (fun t : ℝ ↦ Real.arctan t / t) (𝓝[≠] 0) (nhds 1) := by
      simpa [show (1 + (0 : ℝ) ^ 2)⁻¹ = 1 by norm_num] using hslope
    have hy_ne : Tendsto y (𝓝[>] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within y hy_lim
        (hy_pos.mono fun _ hp ↦ hp.ne')
    simpa [Function.comp_def] using hslope'.comp hy_ne
  have hpref_lim : Tendsto (fun p ↦ (kappa2 c (ξ p) / kappa1 c (ξ p)) * y p / Real.pi)
      (𝓝[>] 0) (nhds (-(c / Real.pi) * (r + θ))) := by
    have h := (((tendsto_kappa2_zero hc0).mul hfac_lim).div hden_lim one_ne_zero).div_const Real.pi
    rw [div_one, show c * -(r + θ) / Real.pi = -(c / Real.pi) * (r + θ) by ring] at h
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with p hp
    have hk1' := kappa1_pos (xi_pos_of_p' hc0 hp.1) (xi_lt_of_p' hc0 hp.2).le
    simp only [Pi.div_apply]
    rw [hy_formula p hp]
    dsimp only [ξ]
    field_simp [hk1'.ne']
  have h := hpref_lim.mul harc_slope
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [hev_th2, hy_pos] with p _ hyp
  have harc := Real.arctan_inv_of_pos hyp
  rw [show (y p)⁻¹ = num2 c (ξ p) θ / denom2 c (ξ p) θ by dsimp only [y]; rw [inv_div]] at harc
  have hL2_eq : 1 / 2 - Real.arctan (num2 c (ξ p) θ / denom2 c (ξ p) θ) / Real.pi =
      Real.arctan (y p) / Real.pi := by rw [harc]; field_simp [Real.pi_ne_zero]; ring
  rw [L2Term_def]
  change _ = (kappa2 c (ξ p) / kappa1 c (ξ p)) *
      (1 / 2 - Real.arctan (num2 c (ξ p) θ / denom2 c (ξ p) θ) / Real.pi)
  rw [hL2_eq]
  field_simp [hyp.ne']

/-- Repaired limit of $L(c, p, \theta)$ as $p \to 0^+$ for $0 < c$, $c^2 < 2$, and
$\theta < -\sqrt{2 - c^2}$ away from the vertical asymptotes $A = 0$ and $B = 0$, where
$A = c^2 - 1 + c^2 \theta \sqrt{2 - c^2}$ and $B = c(\sqrt{2 - c^2} + \theta(1 - c^2))$. -/
theorem tendsto_Lfun_zero {c θ : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (hθ : θ < -Real.sqrt (2 - c ^ 2))
    (hA : c ^ 2 - 1 + c ^ 2 * θ * Real.sqrt (2 - c ^ 2) ≠ 0)
    (hB : Real.sqrt (2 - c ^ 2) + θ * (1 - c ^ 2) ≠ 0) :
    Tendsto (fun p ↦ Lfun c p θ) (𝓝[>] 0)
      (nhds ((if 0 < (c ^ 2 - 1 + c ^ 2 * θ * Real.sqrt (2 - c ^ 2)) /
          (c * (Real.sqrt (2 - c ^ 2) + θ * (1 - c ^ 2))) then (1 : ℝ) else 0) +
        Real.arctan ((c * (c ^ 2 - 1) * θ - c * Real.sqrt (2 - c ^ 2)) /
          (c ^ 2 - 1 + c ^ 2 * θ * Real.sqrt (2 - c ^ 2))) / Real.pi -
        (c / Real.pi) * (Real.sqrt (2 - c ^ 2) + θ))) := by
  have hsum := (tendsto_L1Term_zero hc0 hA hB).add (tendsto_L2Term_zero hc0 hc2 hθ)
  rw [neg_mul, ← sub_eq_add_neg] at hsum
  exact hsum.congr fun p ↦ (Lfun_def c p θ).symm ▸ (Lxi_def c (p * c ^ 4 / 4) θ).symm

/-- Counterexample refuting the unadjusted Section 4 $p \to 0^+$ limit formula in the source
paper at $c = 1$, $\theta = -2$. -/
theorem paper_p_zero_limit_disproof :
    Tendsto (fun p ↦ Lfun 1 p (-2)) (𝓝[>] 0)
      (nhds (Real.arctan (1 / 2) / Real.pi + 1 / Real.pi)) ∧
    Real.arctan (1 / 2) / Real.pi + 1 / Real.pi <
      Real.arctan ((1 * (1 ^ 2 - 1) * (-2) - 1 * Real.sqrt (2 - 1 ^ 2)) /
        (1 ^ 2 - 1 + 1 ^ 2 * (-2) * Real.sqrt (2 - 1 ^ 2))) / Real.pi -
        (1 / Real.pi) * (Real.sqrt (2 - 1 ^ 2) + thetaMin 1) := by
  have hc0 : (0 : ℝ) < 1 := one_pos
  have hc2 : (1 : ℝ) ^ 2 < 2 := by norm_num
  have hsqrt : Real.sqrt (2 - (1 : ℝ) ^ 2) = 1 := by norm_num
  have hθ : (-2 : ℝ) < -Real.sqrt (2 - 1 ^ 2) := by rw [hsqrt]; norm_num
  have hA : (1 : ℝ) ^ 2 - 1 + 1 ^ 2 * (-2) * Real.sqrt (2 - 1 ^ 2) ≠ 0 := by rw [hsqrt]; norm_num
  have hB : Real.sqrt (2 - (1 : ℝ) ^ 2) + (-2) * (1 - 1 ^ 2) ≠ 0 := by rw [hsqrt]; norm_num
  have hlim := tendsto_Lfun_zero hc0 hc2 hθ hA hB
  have hif : ((1 : ℝ) ^ 2 - 1 + 1 ^ 2 * (-2) * Real.sqrt (2 - 1 ^ 2)) /
      (1 * (Real.sqrt (2 - 1 ^ 2) + (-2) * (1 - 1 ^ 2))) = -2 := by rw [hsqrt]; norm_num
  have harg : (1 * ((1 : ℝ) ^ 2 - 1) * (-2) - 1 * Real.sqrt (2 - 1 ^ 2)) /
      (1 ^ 2 - 1 + 1 ^ 2 * (-2) * Real.sqrt (2 - 1 ^ 2)) = 1 / 2 := by rw [hsqrt]; norm_num
  have hsimp : (if 0 < ((1 : ℝ) ^ 2 - 1 + 1 ^ 2 * (-2) * Real.sqrt (2 - 1 ^ 2)) /
        (1 * (Real.sqrt (2 - 1 ^ 2) + (-2) * (1 - 1 ^ 2))) then (1 : ℝ) else 0) +
      Real.arctan ((1 * (1 ^ 2 - 1) * (-2) - 1 * Real.sqrt (2 - 1 ^ 2)) /
        (1 ^ 2 - 1 + 1 ^ 2 * (-2) * Real.sqrt (2 - 1 ^ 2))) / Real.pi -
      (1 / Real.pi) * (Real.sqrt (2 - 1 ^ 2) + (-2)) =
      Real.arctan (1 / 2) / Real.pi + 1 / Real.pi := by
    rw [hif, ite_eq_right (by norm_num), zero_add, harg, hsqrt]; ring
  rw [hsimp] at hlim
  refine ⟨hlim, ?_⟩
  have hspec := thetaMin_spec hc0 hc2
  rw [hsqrt] at hspec
  have htStar : Real.pi < (Real.sqrt (2 + (1 : ℝ) ^ 2) / 2) * tStar 1 := tStar_mem_Ioo.1
  have hsqrt3 : Real.sqrt (2 + (1 : ℝ) ^ 2) < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have ht_pos : 0 < tStar 1 := by
    have : 0 < Real.sqrt (2 + (1 : ℝ) ^ 2) / 2 := by positivity
    nlinarith [Real.pi_pos]
  have hhalf : Real.sqrt (2 + (1 : ℝ) ^ 2) / 2 < 1 := (div_lt_one (by norm_num)).mpr hsqrt3
  have htStar_gt3 : 3 < tStar 1 := by
    have hmul : Real.sqrt (2 + (1 : ℝ) ^ 2) / 2 * tStar 1 < 1 * tStar 1 :=
      mul_lt_mul_of_pos_right hhalf ht_pos
    linarith [Real.pi_gt_three]
  have hexp_gt8 : 8 < Real.exp (tStar 1) := by
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have h8 : (8 : ℝ) < Real.exp 3 := by
      have hp := pow_lt_pow_left₀ h2 (by norm_num) (by norm_num : 3 ≠ 0)
      rw [← Real.exp_nat_mul] at hp; norm_num at hp; exact hp
    exact h8.trans (Real.exp_lt_exp.mpr htStar_gt3)
  have hthetaMin_lt : thetaMin 1 < -2 := by
    have hquad : 8 < thetaMin 1 ^ 2 + thetaMin 1 + 1 := by
      calc (8 : ℝ) < Real.exp (tStar 1) := hexp_gt8
        _ = Real.exp (2 * (1 / 2) * tStar 1) := by ring_nf
        _ = thetaMin 1 ^ 2 + 1 * thetaMin 1 + 1 := hspec
        _ = thetaMin 1 ^ 2 + thetaMin 1 + 1 := by ring
    have hneg : thetaMin 1 < 0 := thetaMin_neg hc0 hc2
    by_contra hge; push Not at hge; nlinarith
  rw [harg, hsqrt]
  have hlt : 1 / Real.pi < -(1 / Real.pi) * (1 + thetaMin 1) := by
    have := mul_lt_mul_of_pos_left (show 1 < -(1 + thetaMin 1) by linarith)
      (one_div_pos.mpr Real.pi_pos)
    linarith
  linarith

end Papers.arxiv_2501_07940
