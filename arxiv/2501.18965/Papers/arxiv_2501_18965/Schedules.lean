module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Schaipp, Alexander Hägele, Adrien
   Taylor, Umut Simsekli, Francis Bach, "The Surprising Agreement Between Convex Optimization
   Theory and Learning-Rate Scheduling for Large Model Training", arXiv:2501.18965v2,
   https://arxiv.org/abs/2501.18965v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Auxiliary Lemmas and Learning-Rate Schedules

This module formalizes the auxiliary telescoping and harmonic number lemmas and the learning-rate
schedules from *The Surprising Agreement Between Convex Optimization Theory and Learning-Rate
Scheduling for Large Model Training* (`arXiv:2501.18965v2`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_18965.qt_equality`: Weighted telescoping decomposition expressing $q_T$ in
  terms of the full weighted average and successive suffix differences.
* `Papers.arxiv_2501_18965.sum_Icc_sub_eq`, `Papers.arxiv_2501_18965.sum_sq_Icc_sub_eq`,
  `Papers.arxiv_2501_18965.summation_identities`: Closed-form summation identities for
  $\sum_{s=1}^{T+1-l} s$ and $\sum_{s=1}^{T+1-l} s^2$.
* `Papers.arxiv_2501_18965.realHarmonic`, `Papers.arxiv_2501_18965.bound_harmonic_number`:
  Real-valued harmonic numbers $H_t$ and the chain
  $\ln t \le \ln(t + 1) \le \int_0^t \frac{1}{s + 1}\,ds \le H_t \le 1 + \ln t$.
* `Papers.arxiv_2501_18965.constSchedule`, `Papers.arxiv_2501_18965.wsdSchedule`,
  `Papers.arxiv_2501_18965.linearDecaySchedule`, `Papers.arxiv_2501_18965.cosineSchedule`,
  `Papers.arxiv_2501_18965.cosineScaledSchedule`, `Papers.arxiv_2501_18965.cooldownFraction`,
  `Papers.arxiv_2501_18965.invSqrtSchedule`, `Papers.arxiv_2501_18965.oneSubSqrtSchedule`,
  `Papers.arxiv_2501_18965.extendedWsdSchedule`:
  All learning-rate schedules analyzed in the paper.

## Source correspondence

* Appendix D, Lemmas D.1–D.3 (`appendix.tex:405-430`): `qt_equality`, `sum_Icc_sub_eq`,
  `sum_sq_Icc_sub_eq`, `summation_identities`, `realHarmonic`, `bound_harmonic_number`.
* Sections 1, 3.2, 4.1, 5.1, 5.2 (`paper.tex:154-168, 367-368, 470-495, 542-554`) and
  Appendices B.2, B.3 (`appendix.tex:122-149, 151-170`): `constSchedule`, `wsdSchedule`,
  `linearDecaySchedule`, `cosineSchedule`, `cosineScaledSchedule`, `cooldownFraction`,
  `invSqrtSchedule`, `oneSubSqrtSchedule`, `extendedWsdSchedule`.
-/

public section

namespace Papers.arxiv_2501_18965

/-! ## Appendix D Auxiliary Lemmas -/

private lemma sum_Icc_pos {w : ℕ → ℝ} {k T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T)
    (hw : ∀ t ∈ Finset.Icc 1 T, 0 < w t) : 0 < ∑ t ∈ Finset.Icc k T, w t := by
  refine Finset.sum_pos (fun t ht ↦ hw t ?_) (Finset.nonempty_Icc.mpr hkT)
  simp only [Finset.mem_Icc] at ht ⊢; exact ⟨le_trans hk ht.1, ht.2⟩

private lemma sum_Icc_cons_left (f : ℕ → ℝ) {k T : ℕ} (hkT : k ≤ T) :
    (∑ t ∈ Finset.Icc k T, f t) = f k + ∑ t ∈ Finset.Icc (k + 1) T, f t := by
  rw [← Finset.insert_Icc_add_one_left_eq_Icc hkT, Finset.sum_insert]; simp

private lemma qt_step_identity (q w : ℕ → ℝ) {k T : ℕ} (hk : 1 ≤ k) (hkT : k + 1 ≤ T)
    (hw : ∀ t ∈ Finset.Icc 1 T, 0 < w t) :
    (w k / ∑ t ∈ Finset.Icc (k + 1) T, w t) *
        ((1 / ∑ t ∈ Finset.Icc k T, w t) * ∑ t ∈ Finset.Icc k T, w t * (q t - q k)) =
      (1 / ∑ t ∈ Finset.Icc (k + 1) T, w t) * (∑ t ∈ Finset.Icc (k + 1) T, w t * q t) -
        (1 / ∑ t ∈ Finset.Icc k T, w t) * (∑ t ∈ Finset.Icc k T, w t * q t) := by
  have hk_le : k ≤ T := Nat.le_of_succ_le hkT
  have hSk_ne : (∑ t ∈ Finset.Icc k T, w t) ≠ 0 := ne_of_gt (sum_Icc_pos hk hk_le hw)
  have hSk1_ne : (∑ t ∈ Finset.Icc (k + 1) T, w t) ≠ 0 :=
    ne_of_gt (sum_Icc_pos (Nat.le_add_right_of_le hk) hkT hw)
  have h_split_w := sum_Icc_cons_left w hk_le
  have h_split_wq := sum_Icc_cons_left (fun t ↦ w t * q t) hk_le
  have h_diff_sum : (∑ t ∈ Finset.Icc k T, w t * (q t - q k)) =
      (∑ t ∈ Finset.Icc (k + 1) T, w t * q t) - q k * (∑ t ∈ Finset.Icc (k + 1) T, w t) := by
    have hsub : ∀ t ∈ Finset.Icc k T, w t * (q t - q k) = w t * q t - q k * w t := fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib, ← Finset.mul_sum, h_split_wq, h_split_w]
    ring
  rw [h_diff_sum]
  set S1 := ∑ t ∈ Finset.Icc (k + 1) T, w t
  set S0 := ∑ t ∈ Finset.Icc k T, w t
  rw [h_split_wq]; have hS0 : S0 = w k + S1 := h_split_w
  field_simp [hSk_ne, hSk1_ne]; rw [hS0]; ring

/-- Weighted telescoping identity expressing the final sequence value $q_T$ as the full weighted
average over $\{1, \ldots, T\}$ plus a sum of weighted suffix deviations. -/
theorem qt_equality (q w : ℕ → ℝ) {T : ℕ} (hT : 1 ≤ T)
    (hw : ∀ t ∈ Finset.Icc 1 T, 0 < w t) :
    q T = (1 / ∑ t ∈ Finset.Icc 1 T, w t) * (∑ t ∈ Finset.Icc 1 T, w t * q t) +
      ∑ k ∈ Finset.Icc 1 (T - 1), (w k / ∑ t ∈ Finset.Icc (k + 1) T, w t) *
        ((1 / ∑ t ∈ Finset.Icc k T, w t) * ∑ t ∈ Finset.Icc k T, w t * (q t - q k)) := by
  let A : ℕ → ℝ := fun k ↦ (1 / ∑ t ∈ Finset.Icc k T, w t) * (∑ t ∈ Finset.Icc k T, w t * q t)
  have h_sum_congr : (∑ k ∈ Finset.Icc 1 (T - 1), (w k / ∑ t ∈ Finset.Icc (k + 1) T, w t) *
      ((1 / ∑ t ∈ Finset.Icc k T, w t) * ∑ t ∈ Finset.Icc k T, w t * (q t - q k))) =
    ∑ k ∈ Finset.Icc 1 (T - 1), (A (k + 1) - A k) := by
    refine Finset.sum_congr rfl (fun k hk ↦ ?_)
    simp only [Finset.mem_Icc] at hk; exact qt_step_identity q w hk.1 (by omega) hw
  rw [h_sum_congr]; change q T = A 1 + ∑ k ∈ Finset.Icc 1 (T - 1), (A (k + 1) - A k)
  have h_tele : A 1 + (∑ k ∈ Finset.Icc 1 (T - 1), (A (k + 1) - A k)) = A T := by
    rcases eq_or_lt_of_le hT with rfl | hT_lt
    · simp
    · have hIco : Finset.Icc 1 (T - 1) = Finset.Ico 1 T := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      linarith [show (∑ k ∈ Finset.Icc 1 (T - 1), (A (k + 1) - A k)) = A T - A 1 by
        rw [hIco, Finset.sum_Ico_sub A hT]]
  rw [h_tele]; dsimp only [A]; simp only [Finset.Icc_self, Finset.sum_singleton]
  field_simp [ne_of_gt (hw T (Finset.mem_Icc.mpr ⟨hT, le_rfl⟩))]

private lemma sum_Icc_one_eq (n : ℕ) :
    (∑ s ∈ Finset.Icc 1 n, (s : ℝ)) = (1 / 2 : ℝ) * ((n : ℝ) + 1) * (n : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have h_split : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h_split, Finset.sum_insert (by simp), ih]; push_cast; ring

private lemma sum_sq_Icc_one_eq (n : ℕ) :
    (∑ s ∈ Finset.Icc 1 n, (s : ℝ) ^ 2) =
      (1 / 6 : ℝ) * (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) * (n : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have h_split : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h_split, Finset.sum_insert (by simp), ih]; push_cast; ring

/-- Closed-form identity for the arithmetic sum $\sum_{s=1}^{T+1-l} s$ when $l \le T$. -/
theorem sum_Icc_sub_eq {l T : ℕ} (hl : l ≤ T) :
    (∑ s ∈ Finset.Icc 1 (T + 1 - l), (s : ℝ)) =
      (1 / 2 : ℝ) * ((T : ℝ) + 2 - (l : ℝ)) * ((T : ℝ) + 1 - (l : ℝ)) := by
  rw [sum_Icc_one_eq (T + 1 - l)]
  have hcast : ((T + 1 - l : ℕ) : ℝ) = (T : ℝ) + 1 - (l : ℝ) := by
    rw [Nat.cast_sub (Nat.le_add_right_of_le hl), Nat.cast_add, Nat.cast_one]
  rw [hcast]; ring

/-- Closed-form identity for the sum of squares $\sum_{s=1}^{T+1-l} s^2$ when $l \le T$. -/
theorem sum_sq_Icc_sub_eq {l T : ℕ} (hl : l ≤ T) :
    (∑ s ∈ Finset.Icc 1 (T + 1 - l), (s : ℝ) ^ 2) =
      (1 / 6 : ℝ) * (2 * (T : ℝ) + 3 - 2 * (l : ℝ)) *
        ((T : ℝ) + 2 - (l : ℝ)) * ((T : ℝ) + 1 - (l : ℝ)) := by
  rw [sum_sq_Icc_one_eq (T + 1 - l)]
  have hcast : ((T + 1 - l : ℕ) : ℝ) = (T : ℝ) + 1 - (l : ℝ) := by
    rw [Nat.cast_sub (Nat.le_add_right_of_le hl), Nat.cast_add, Nat.cast_one]
  rw [hcast]; ring

/-- Combined first- and second-moment summation identities over $\{1, \ldots, T + 1 - l\}$. -/
theorem summation_identities {l T : ℕ} (hl : l ≤ T) :
    (∑ s ∈ Finset.Icc 1 (T + 1 - l), (s : ℝ)) =
      (1 / 2 : ℝ) * ((T : ℝ) + 2 - (l : ℝ)) * ((T : ℝ) + 1 - (l : ℝ)) ∧
    (∑ s ∈ Finset.Icc 1 (T + 1 - l), (s : ℝ) ^ 2) =
      (1 / 6 : ℝ) * (2 * (T : ℝ) + 3 - 2 * (l : ℝ)) *
        ((T : ℝ) + 2 - (l : ℝ)) * ((T : ℝ) + 1 - (l : ℝ)) :=
  ⟨sum_Icc_sub_eq hl, sum_sq_Icc_sub_eq hl⟩

/-- The $t$-th harmonic number $H_t = \sum_{s=1}^t \frac{1}{s}$ as a real number, with $H_0 = 0$. -/
noncomputable def realHarmonic (t : ℕ) : ℝ := (harmonic t : ℝ)
theorem realHarmonic_def (t : ℕ) : realHarmonic t = (harmonic t : ℝ) := by rfl

@[simp, grind =] theorem realHarmonic_zero : realHarmonic 0 = 0 := by simp [realHarmonic]

theorem realHarmonic_succ (t : ℕ) : realHarmonic (t + 1) = realHarmonic t + 1 / ((t : ℝ) + 1) := by
  simp [realHarmonic, harmonic_succ, one_div]

@[simp, grind =] theorem realHarmonic_one : realHarmonic 1 = 1 := by
  rw [realHarmonic_succ 0, realHarmonic_zero]; norm_num

/-- Representation of the real harmonic number $H_t$ as $\sum_{s=1}^t \frac{1}{s}$. -/
theorem realHarmonic_eq_sum_Icc (t : ℕ) :
    realHarmonic t = ∑ s ∈ Finset.Icc 1 t, (1 / (s : ℝ)) := by
  induction t with
  | zero => simp
  | succ m ih =>
    rw [realHarmonic_succ, ih]
    have h_split : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h_split, Finset.sum_insert (by simp)]; push_cast; ring

theorem realHarmonic_nonneg (t : ℕ) : 0 ≤ realHarmonic t := by
  rw [realHarmonic_eq_sum_Icc]; exact Finset.sum_nonneg (fun _ _ ↦ by positivity)

theorem realHarmonic_pos {t : ℕ} (ht : 1 ≤ t) : 0 < realHarmonic t := by
  rw [realHarmonic_eq_sum_Icc]
  refine Finset.sum_pos (fun s hs ↦ ?_) (Finset.nonempty_Icc.mpr ht)
  simp only [Finset.mem_Icc] at hs
  exact div_pos one_pos (Nat.cast_pos.mpr (by omega))

theorem realHarmonic_mono {s t : ℕ} (hst : s ≤ t) : realHarmonic s ≤ realHarmonic t := by
  rw [realHarmonic_eq_sum_Icc s, realHarmonic_eq_sum_Icc t]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hst)
    (fun _ _ _ ↦ by positivity)

/-- Difference of harmonic numbers $H_b - H_a = \sum_{s=a+1}^b \frac{1}{s}$ for $a \le b$. -/
theorem realHarmonic_sub_eq_sum_Icc {a b : ℕ} (hab : a ≤ b) :
    realHarmonic b - realHarmonic a = ∑ s ∈ Finset.Icc (a + 1) b, (1 / (s : ℝ)) := by
  rw [realHarmonic_eq_sum_Icc b, realHarmonic_eq_sum_Icc a]
  have h_union : Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Icc (a + 1) b := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have h_disj : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) b) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
  rw [h_union, Finset.sum_union h_disj]; ring

/-- Chain of logarithmic, integral, and series bounds for the harmonic number $H_t$ for $t \ge 1$:
$\ln t \le \ln(t+1) \le \int_0^t \frac{1}{s+1}\,ds \le \sum_{s=1}^t \frac{1}{s} = H_t$
and $H_t \le 1 + \ln t$. -/
theorem bound_harmonic_number {t : ℕ} (ht : 1 ≤ t) :
    Real.log (t : ℝ) ≤ Real.log ((t : ℝ) + 1) ∧
    Real.log ((t : ℝ) + 1) ≤ ∫ s in (0 : ℝ)..(t : ℝ), 1 / (s + 1) ∧
    (∫ s in (0 : ℝ)..(t : ℝ), 1 / (s + 1)) ≤ ∑ s ∈ Finset.Icc 1 t, (1 / (s : ℝ)) ∧
    (∑ s ∈ Finset.Icc 1 t, (1 / (s : ℝ))) = realHarmonic t ∧
    realHarmonic t ≤ 1 + Real.log (t : ℝ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : Real.log (t : ℝ) ≤ Real.log ((t : ℝ) + 1) := Real.log_le_log ht_pos (by linarith)
  have h_int_eq : (∫ s in (0 : ℝ)..(t : ℝ), 1 / (s + 1)) = Real.log ((t : ℝ) + 1) := by
    have hcomp :
        (∫ s in (0 : ℝ)..(t : ℝ), 1 / (s + 1)) = ∫ u in (0 + 1 : ℝ)..((t : ℝ) + 1), u⁻¹ := by
      simp only [one_div]; exact intervalIntegral.integral_comp_add_right (fun u : ℝ ↦ u⁻¹) 1
    rw [hcomp, zero_add, integral_inv_of_pos zero_lt_one (by linarith), div_one]
  have h2 : Real.log ((t : ℝ) + 1) ≤ ∫ s in (0 : ℝ)..(t : ℝ), 1 / (s + 1) := by linarith [h_int_eq]
  have h4 : (∑ s ∈ Finset.Icc 1 t, (1 / (s : ℝ))) = realHarmonic t :=
    (realHarmonic_eq_sum_Icc t).symm
  have h3 : (∫ s in (0 : ℝ)..(t : ℝ), 1 / (s + 1)) ≤ ∑ s ∈ Finset.Icc 1 t, (1 / (s : ℝ)) := by
    rw [h_int_eq, h4, realHarmonic_def]
    have hlog := log_add_one_le_harmonic t; push_cast at hlog; exact hlog
  have h5 : realHarmonic t ≤ 1 + Real.log (t : ℝ) := by
    rw [realHarmonic_def]; exact harmonic_le_one_add_log t
  exact ⟨h1, h2, h3, h4, h5⟩

/-! ## Learning-Rate Schedules -/

/-- The constant learning-rate schedule $\eta_t = 1$. -/
def constSchedule : ℕ → ℝ := fun _ ↦ 1
theorem constSchedule_def : constSchedule = fun _ ↦ 1 := by rfl
@[simp, grind =] theorem constSchedule_apply (t : ℕ) : constSchedule t = 1 := by rfl
theorem constSchedule_pos (t : ℕ) : 0 < constSchedule t := by simp

theorem sum_Icc_constSchedule {k T : ℕ} (hk : k ≤ T + 1) :
    (∑ t ∈ Finset.Icc k T, constSchedule t) = (T : ℝ) + 1 - (k : ℝ) := by
  simp only [constSchedule_apply, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  rw [Nat.cast_sub hk, Nat.cast_add, Nat.cast_one]

/-- The warmup-stable-decay (\texttt{WSD}) schedule without warmup, which equals $1$ up to the
cooldown start $T_0$ and decays linearly to $0$ at step $T + 1$:
$\eta_t = 1$ for $t < T_0$ and $\eta_t = 1 - \frac{t - T_0}{T + 1 - T_0}$ for $t \ge T_0$. -/
noncomputable def wsdSchedule (T₀ T t : ℕ) : ℝ :=
  if t < T₀ then 1 else 1 - ((t : ℝ) - (T₀ : ℝ)) / ((T : ℝ) + 1 - (T₀ : ℝ))
theorem wsdSchedule_def (T₀ T t : ℕ) :
    wsdSchedule T₀ T t =
      if t < T₀ then 1 else 1 - ((t : ℝ) - (T₀ : ℝ)) / ((T : ℝ) + 1 - (T₀ : ℝ)) := by rfl

theorem wsdSchedule_of_lt {T₀ T t : ℕ} (ht : t < T₀) : wsdSchedule T₀ T t = 1 := by
  simp [wsdSchedule, ht]

theorem wsdSchedule_of_ge {T₀ T t : ℕ} (ht : T₀ ≤ t) :
    wsdSchedule T₀ T t = 1 - ((t : ℝ) - (T₀ : ℝ)) / ((T : ℝ) + 1 - (T₀ : ℝ)) := by
  simp [wsdSchedule, not_lt.mpr ht]

theorem wsdSchedule_eq_div_of_ge {T₀ T t : ℕ} (hT₀ : T₀ ≤ T) (ht : T₀ ≤ t) :
    wsdSchedule T₀ T t = ((T : ℝ) + 1 - (t : ℝ)) / ((T : ℝ) + 1 - (T₀ : ℝ)) := by
  rw [wsdSchedule_of_ge ht]
  have hT₀_le : (T₀ : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr hT₀
  field_simp [show (T : ℝ) + 1 - (T₀ : ℝ) ≠ 0 by linarith]; ring

@[simp, grind =] theorem wsdSchedule_at_cooldown_start (T₀ T : ℕ) : wsdSchedule T₀ T T₀ = 1 := by
  rw [wsdSchedule_of_ge le_rfl]; simp

@[simp, grind =] theorem wsdSchedule_at_succ_horizon {T₀ T : ℕ} (hT₀ : T₀ ≤ T) :
    wsdSchedule T₀ T (T + 1) = 0 := by
  rw [wsdSchedule_eq_div_of_ge hT₀ (Nat.le_add_right_of_le hT₀)]; push_cast; ring

theorem wsdSchedule_pos {T₀ T t : ℕ} (hT₀ : T₀ ≤ T) (ht : t ∈ Finset.Icc 1 T) :
    0 < wsdSchedule T₀ T t := by
  simp only [Finset.mem_Icc] at ht
  by_cases hlt : t < T₀
  · rw [wsdSchedule_of_lt hlt]; exact zero_lt_one
  · rw [wsdSchedule_eq_div_of_ge hT₀ (not_lt.mp hlt)]
    have ht_le : (t : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr ht.2
    have hT₀_le : (T₀ : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr hT₀
    exact div_pos (by linarith) (by linarith)

theorem wsdSchedule_nonneg {T₀ T t : ℕ} (hT₀ : T₀ ≤ T) (ht : t ≤ T + 1) :
    0 ≤ wsdSchedule T₀ T t := by
  by_cases hlt : t < T₀
  · rw [wsdSchedule_of_lt hlt]; exact zero_le_one
  · rw [wsdSchedule_eq_div_of_ge hT₀ (not_lt.mp hlt)]
    have ht_le : (t : ℝ) ≤ (T : ℝ) + 1 := by exact_mod_cast ht
    have hT₀_le : (T₀ : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr hT₀
    exact div_nonneg (by linarith) (by linarith)

theorem wsdSchedule_le_one {T₀ T t : ℕ} (hT₀ : T₀ ≤ T) : wsdSchedule T₀ T t ≤ 1 := by
  by_cases hlt : t < T₀
  · rw [wsdSchedule_of_lt hlt]
  · have hge : T₀ ≤ t := not_lt.mp hlt
    rw [wsdSchedule_of_ge hge]
    have hT₀_le : (T₀ : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hge
    have hT_ge : (T₀ : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr hT₀
    linarith [div_nonneg (show 0 ≤ (t : ℝ) - (T₀ : ℝ) by linarith)
      (show 0 ≤ (T : ℝ) + 1 - (T₀ : ℝ) by linarith)]

theorem wsdSchedule_self_eq_constSchedule {T t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    wsdSchedule T T t = constSchedule t := by
  simp only [Finset.mem_Icc] at ht
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · rw [wsdSchedule_of_lt hlt, constSchedule_apply]
  · rw [wsdSchedule_at_cooldown_start, constSchedule_apply]

/-- The linear-decay schedule $\eta_t = 1 - \frac{t - 1}{T} = \frac{T + 1 - t}{T}$, obtained as the
special case of the \texttt{WSD} schedule with cooldown starting at $T_0 = 1$. -/
noncomputable def linearDecaySchedule (T t : ℕ) : ℝ := wsdSchedule 1 T t
theorem linearDecaySchedule_def (T t : ℕ) : linearDecaySchedule T t = wsdSchedule 1 T t := by rfl

theorem linearDecaySchedule_eq_div {T t : ℕ} (hT : 1 ≤ T) (ht : 1 ≤ t) :
    linearDecaySchedule T t = ((T : ℝ) + 1 - (t : ℝ)) / (T : ℝ) := by
  rw [linearDecaySchedule_def, wsdSchedule_eq_div_of_ge hT ht]; push_cast; ring

@[simp, grind =] theorem linearDecaySchedule_one (T : ℕ) : linearDecaySchedule T 1 = 1 := by
  simp [linearDecaySchedule]

theorem linearDecaySchedule_at_succ_horizon {T : ℕ} (hT : 1 ≤ T) :
    linearDecaySchedule T (T + 1) = 0 := by simp [linearDecaySchedule, hT]

theorem linearDecaySchedule_pos {T t : ℕ} (hT : 1 ≤ T) (ht : t ∈ Finset.Icc 1 T) :
    0 < linearDecaySchedule T t := wsdSchedule_pos hT ht

theorem linearDecaySchedule_le_one {T : ℕ} (hT : 1 ≤ T) (t : ℕ) :
    linearDecaySchedule T t ≤ 1 := wsdSchedule_le_one hT

/-- The \texttt{Cosine} learning-rate schedule
$\eta_t = \frac{1}{2}\left(1 + \cos\left(\frac{t - 1}{T}\pi\right)\right)$
for $1 \le t \le T + 1$. -/
noncomputable def cosineSchedule (T t : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (1 + Real.cos (((t : ℝ) - 1) / (T : ℝ) * Real.pi))
theorem cosineSchedule_def (T t : ℕ) :
    cosineSchedule T t =
      (1 / 2 : ℝ) * (1 + Real.cos (((t : ℝ) - 1) / (T : ℝ) * Real.pi)) := by rfl

@[simp, grind =] theorem cosineSchedule_one (T : ℕ) : cosineSchedule T 1 = 1 := by
  simp [cosineSchedule]; norm_num

theorem cosineSchedule_at_succ_horizon {T : ℕ} (hT : 1 ≤ T) :
    cosineSchedule T (T + 1) = 0 := by
  rw [cosineSchedule_def]
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : (((T + 1 : ℕ) : ℝ) - 1) / (T : ℝ) * Real.pi = Real.pi := by
    push_cast; rw [add_sub_cancel_right, div_self hT_ne, one_mul]
  rw [harg, Real.cos_pi]; ring

theorem cosineSchedule_pos {T t : ℕ} (hT : 1 ≤ T) (ht : t ∈ Finset.Icc 1 T) :
    0 < cosineSchedule T t := by
  simp only [Finset.mem_Icc] at ht; rw [cosineSchedule_def]
  set θ : ℝ := ((t : ℝ) - 1) / (T : ℝ) * Real.pi
  have h_half : (1 / 2 : ℝ) * (1 + Real.cos θ) = Real.cos (θ / 2) ^ 2 := by
    have h2 : θ = 2 * (θ / 2) := by ring
    have hcs := Real.cos_sq (θ / 2); rw [← h2] at hcs; linarith
  rw [h_half]
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_ge : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht.1
  have ht_le : (t : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr ht.2
  have hpi : 0 < Real.pi := Real.pi_pos
  have h_low : -(Real.pi / 2) < θ / 2 := by
    have h_nonneg : 0 ≤ θ / 2 := by
      dsimp only [θ]; have h1 : 0 ≤ (t : ℝ) - 1 := by linarith
      positivity
    linarith
  have h_high : θ / 2 < Real.pi / 2 := by
    dsimp only [θ]
    have hfrac : ((t : ℝ) - 1) / (T : ℝ) < 1 := by rw [div_lt_one hT_pos]; linarith
    calc ((t : ℝ) - 1) / (T : ℝ) * Real.pi / 2 =
        (((t : ℝ) - 1) / (T : ℝ)) * (Real.pi / 2) := by ring
      _ < 1 * (Real.pi / 2) := mul_lt_mul_of_pos_right hfrac (by linarith)
      _ = Real.pi / 2 := one_mul _
  exact sq_pos_of_pos (Real.cos_pos_of_mem_Ioo ⟨h_low, h_high⟩)

theorem cosineSchedule_nonneg (T t : ℕ) : 0 ≤ cosineSchedule T t := by
  rw [cosineSchedule_def]; linarith [Real.neg_one_le_cos (((t : ℝ) - 1) / (T : ℝ) * Real.pi)]

theorem cosineSchedule_le_one (T t : ℕ) : cosineSchedule T t ≤ 1 := by
  rw [cosineSchedule_def]; linarith [Real.cos_le_one (((t : ℝ) - 1) / (T : ℝ) * Real.pi)]

/-- The \texttt{Cosine} schedule decaying to $0.1$ of the peak learning-rate
(`paper.tex:167`, `appendix.tex:163`): $\eta_t = 0.1 + 0.9 \cdot \eta_t^{\cos}$. -/
noncomputable def cosineScaledSchedule (T t : ℕ) : ℝ :=
  (1 / 10 : ℝ) + (9 / 10 : ℝ) * cosineSchedule T t
theorem cosineScaledSchedule_def (T t : ℕ) :
    cosineScaledSchedule T t = (1 / 10 : ℝ) + (9 / 10 : ℝ) * cosineSchedule T t := by rfl

@[simp, grind =] theorem cosineScaledSchedule_one (T : ℕ) : cosineScaledSchedule T 1 = 1 := by
  rw [cosineScaledSchedule_def, cosineSchedule_one]; norm_num

theorem cosineScaledSchedule_at_succ_horizon {T : ℕ} (hT : 1 ≤ T) :
    cosineScaledSchedule T (T + 1) = (1 / 10 : ℝ) := by
  rw [cosineScaledSchedule_def, cosineSchedule_at_succ_horizon hT]; ring

theorem cosineScaledSchedule_pos (T t : ℕ) : 0 < cosineScaledSchedule T t := by
  rw [cosineScaledSchedule_def]
  linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 10) (cosineSchedule_nonneg T t)]

theorem cosineScaledSchedule_le_one (T t : ℕ) : cosineScaledSchedule T t ≤ 1 := by
  rw [cosineScaledSchedule_def]; linarith [cosineSchedule_le_one T t]

/-- The cooldown fraction $c = \frac{T - T_0}{T}$ of a \texttt{WSD} schedule on horizon $T$ with
cooldown starting at step $T_0$. -/
noncomputable def cooldownFraction (T₀ T : ℕ) : ℝ := ((T : ℝ) - (T₀ : ℝ)) / (T : ℝ)
theorem cooldownFraction_def (T₀ T : ℕ) :
    cooldownFraction T₀ T = ((T : ℝ) - (T₀ : ℝ)) / (T : ℝ) := by rfl
@[simp, grind =] theorem cooldownFraction_self (T : ℕ) : cooldownFraction T T = 0 := by
  simp [cooldownFraction]

theorem cooldownFraction_nonneg {T₀ T : ℕ} (hT₀ : T₀ ≤ T) : 0 ≤ cooldownFraction T₀ T := by
  rw [cooldownFraction_def]
  have hle : (T₀ : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr hT₀
  exact div_nonneg (by linarith) (Nat.cast_nonneg T)

theorem cooldownFraction_le_one (T₀ T : ℕ) : cooldownFraction T₀ T ≤ 1 := by
  rw [cooldownFraction_def]
  rcases eq_or_ne T 0 with rfl | hT
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT))]
    linarith [Nat.cast_nonneg (α := ℝ) T₀]

/-- The inverse square-root learning-rate schedule $\eta_t = 1 / \sqrt{t}$. -/
noncomputable def invSqrtSchedule (t : ℕ) : ℝ := 1 / Real.sqrt (t : ℝ)
theorem invSqrtSchedule_def (t : ℕ) : invSqrtSchedule t = 1 / Real.sqrt (t : ℝ) := by rfl
@[simp, grind =] theorem invSqrtSchedule_one : invSqrtSchedule 1 = 1 := by simp [invSqrtSchedule]

theorem invSqrtSchedule_pos {t : ℕ} (ht : 1 ≤ t) : 0 < invSqrtSchedule t := by
  rw [invSqrtSchedule_def]
  exact div_pos one_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))

/-- The \texttt{1-sqrt} cooldown learning-rate schedule:
$\eta_t = 1$ for $t < T_0$ and $\eta_t = 1 - \sqrt{\frac{t - T_0}{T + 1 - T_0}}$ for $t \ge T_0$. -/
noncomputable def oneSubSqrtSchedule (T₀ T t : ℕ) : ℝ :=
  if t < T₀ then 1 else 1 - Real.sqrt (((t : ℝ) - (T₀ : ℝ)) / ((T : ℝ) + 1 - (T₀ : ℝ)))
theorem oneSubSqrtSchedule_def (T₀ T t : ℕ) :
    oneSubSqrtSchedule T₀ T t =
      if t < T₀ then 1
      else 1 - Real.sqrt (((t : ℝ) - (T₀ : ℝ)) / ((T : ℝ) + 1 - (T₀ : ℝ))) := by rfl

theorem oneSubSqrtSchedule_of_lt {T₀ T t : ℕ} (ht : t < T₀) :
    oneSubSqrtSchedule T₀ T t = 1 := by simp [oneSubSqrtSchedule, ht]

theorem oneSubSqrtSchedule_of_ge {T₀ T t : ℕ} (ht : T₀ ≤ t) :
    oneSubSqrtSchedule T₀ T t =
      1 - Real.sqrt (((t : ℝ) - (T₀ : ℝ)) / ((T : ℝ) + 1 - (T₀ : ℝ))) := by
  simp [oneSubSqrtSchedule, not_lt.mpr ht]

/-- Specialization of `oneSubSqrtSchedule` to $T_0 = 1$ (`appendix.tex:131`):
$\eta_t = 1 - \sqrt{\frac{t - 1}{T}}$ for $t \ge 1$. -/
theorem oneSubSqrtSchedule_one_eq {T t : ℕ} (ht : 1 ≤ t) :
    oneSubSqrtSchedule 1 T t = 1 - Real.sqrt (((t : ℝ) - 1) / (T : ℝ)) := by
  rw [oneSubSqrtSchedule_of_ge ht]; push_cast; ring_nf

@[simp, grind =] theorem oneSubSqrtSchedule_at_cooldown_start (T₀ T : ℕ) :
    oneSubSqrtSchedule T₀ T T₀ = 1 := by rw [oneSubSqrtSchedule_of_ge le_rfl]; simp

theorem oneSubSqrtSchedule_at_succ_horizon {T₀ T : ℕ} (hT₀ : T₀ ≤ T) :
    oneSubSqrtSchedule T₀ T (T + 1) = 0 := by
  rw [oneSubSqrtSchedule_of_ge (Nat.le_add_right_of_le hT₀)]
  have hT₀_le : (T₀ : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr hT₀
  have hdiv : (((T + 1 : ℕ) : ℝ) - (T₀ : ℝ)) / ((T : ℝ) + 1 - (T₀ : ℝ)) = 1 := by
    push_cast; exact div_self (by linarith)
  rw [hdiv, Real.sqrt_one, sub_self]

theorem oneSubSqrtSchedule_pos {T₀ T t : ℕ} (hT₀ : T₀ ≤ T) (ht : t ∈ Finset.Icc 1 T) :
    0 < oneSubSqrtSchedule T₀ T t := by
  simp only [Finset.mem_Icc] at ht
  by_cases hlt : t < T₀
  · rw [oneSubSqrtSchedule_of_lt hlt]; exact zero_lt_one
  · have hge : T₀ ≤ t := not_lt.mp hlt
    rw [oneSubSqrtSchedule_of_ge hge]
    have ht_le : (t : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr ht.2
    have hT₀_le : (T₀ : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr hT₀
    have hT₀_t : (T₀ : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hge
    have hfrac : ((t : ℝ) - (T₀ : ℝ)) / ((T : ℝ) + 1 - (T₀ : ℝ)) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    have hsqrt : Real.sqrt (((t : ℝ) - (T₀ : ℝ)) / ((T : ℝ) + 1 - (T₀ : ℝ))) < 1 := by
      calc Real.sqrt (((t : ℝ) - (T₀ : ℝ)) / ((T : ℝ) + 1 - (T₀ : ℝ))) < Real.sqrt 1 :=
          Real.sqrt_lt_sqrt (div_nonneg (by linarith) (by linarith)) hfrac
        _ = 1 := Real.sqrt_one
    linarith

theorem oneSubSqrtSchedule_le_one (T₀ T t : ℕ) : oneSubSqrtSchedule T₀ T t ≤ 1 := by
  by_cases hlt : t < T₀
  · rw [oneSubSqrtSchedule_of_lt hlt]
  · rw [oneSubSqrtSchedule_of_ge (not_lt.mp hlt)]
    linarith [Real.sqrt_nonneg (((t : ℝ) - (T₀ : ℝ)) / ((T : ℝ) + 1 - (T₀ : ℝ)))]

/-- The extended \texttt{WSD} schedule for continued training from horizon $T_1$ (with cooldown
start $T_{0,1}$) to horizon $T_2$ (with cooldown start $T_{0,2}$ and step-down factor $\rho > 0$):
$\eta_t = 1$ for $t < T_{0,1}$, $\eta_t = \rho$ for $T_{0,1} \le t < T_{0,2}$, and
$\eta_t = \rho \left(1 - \frac{t - T_{0,2}}{T_2 + 1 - T_{0,2}}\right)$ for $t \ge T_{0,2}$. -/
noncomputable def extendedWsdSchedule (T₀₁ T₀₂ T₂ : ℕ) (ρ : ℝ) (t : ℕ) : ℝ :=
  if t < T₀₁ then 1
  else if t < T₀₂ then ρ
  else ρ * (1 - ((t : ℝ) - (T₀₂ : ℝ)) / ((T₂ : ℝ) + 1 - (T₀₂ : ℝ)))
theorem extendedWsdSchedule_def (T₀₁ T₀₂ T₂ : ℕ) (ρ : ℝ) (t : ℕ) :
    extendedWsdSchedule T₀₁ T₀₂ T₂ ρ t =
      if t < T₀₁ then 1
      else if t < T₀₂ then ρ
      else ρ * (1 - ((t : ℝ) - (T₀₂ : ℝ)) / ((T₂ : ℝ) + 1 - (T₀₂ : ℝ))) := by rfl

/-- On the constant phase $t < T_{0,1}$ of the short run, the extended \texttt{WSD} schedule
coincides with the original short-run \texttt{WSD} schedule, allowing checkpoint reuse. -/
theorem extendedWsdSchedule_eq_wsdSchedule_on_short {T₀₁ T₁ T₀₂ T₂ : ℕ} (ρ : ℝ) {t : ℕ}
    (ht : t < T₀₁) :
    extendedWsdSchedule T₀₁ T₀₂ T₂ ρ t = wsdSchedule T₀₁ T₁ t := by
  simp [extendedWsdSchedule, wsdSchedule, ht]

theorem extendedWsdSchedule_at_succ_horizon {T₀₁ T₀₂ T₂ : ℕ} (ρ : ℝ)
    (h12 : T₀₁ ≤ T₀₂) (hT₂ : T₀₂ ≤ T₂) :
    extendedWsdSchedule T₀₁ T₀₂ T₂ ρ (T₂ + 1) = 0 := by
  have hnot1 : ¬ T₂ + 1 < T₀₁ := by omega
  have hnot2 : ¬ T₂ + 1 < T₀₂ := by omega
  simp only [extendedWsdSchedule, hnot1, hnot2, ↓reduceIte]
  have hT₀₂_le : (T₀₂ : ℝ) ≤ (T₂ : ℝ) := Nat.cast_le.mpr hT₂
  have hdiv : (((T₂ + 1 : ℕ) : ℝ) - (T₀₂ : ℝ)) / ((T₂ : ℝ) + 1 - (T₀₂ : ℝ)) = 1 := by
    push_cast; exact div_self (by linarith)
  rw [hdiv, sub_self, mul_zero]

theorem extendedWsdSchedule_pos {T₀₁ T₀₂ T₂ : ℕ} {ρ : ℝ} (hT₂ : T₀₂ ≤ T₂) (hρ : 0 < ρ)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 T₂) :
    0 < extendedWsdSchedule T₀₁ T₀₂ T₂ ρ t := by
  simp only [Finset.mem_Icc] at ht
  by_cases h1 : t < T₀₁
  · simp [extendedWsdSchedule, h1]
  · by_cases h2 : t < T₀₂
    · simp [extendedWsdSchedule, h1, h2, hρ]
    · simp only [extendedWsdSchedule, h1, h2, ↓reduceIte]
      have hwsd : 1 - ((t : ℝ) - (T₀₂ : ℝ)) / ((T₂ : ℝ) + 1 - (T₀₂ : ℝ)) =
          wsdSchedule T₀₂ T₂ t := (wsdSchedule_of_ge (not_lt.mp h2)).symm
      rw [hwsd]; exact mul_pos hρ (wsdSchedule_pos hT₂ (Finset.mem_Icc.mpr ht))

end Papers.arxiv_2501_18965
