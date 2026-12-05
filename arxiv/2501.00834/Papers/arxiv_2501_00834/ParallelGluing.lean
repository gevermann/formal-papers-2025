module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Blank, "Inheritance of shadowing
   for dynamical semigroups", arXiv:2501.00834, https://arxiv.org/abs/2501.00834. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00834.SinglePerturbation
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Parallel Dyadic Gluing and Uniform / Average Shadowing

Formalization of Lemma `l:inf-prod` (`prod_one_add_le_exp_sum`,
`limsup_prod_one_add_le_exp_limsup_sum`) and Theorem `t:main`(b)
(`HasStrongSinglePerturbation.hasShadowingProp_uniform_and_average` and its projections) from
Section 4 of Michael Blank, *Inheritance of shadowing for dynamical
semigroups* (`arXiv:2501.00834v1`), together with the shared dyadic gluing limit extraction
(`symmRate`, `dyadicOffset`, `stepIndex`, `dyadicShift`, `exists_dyadic_limit_shadowing`) used in
Section 5 (`Theorem t:main-na`). No Lipschitz or equicontinuity assumptions are imposed on the
generators.
-/

public section

namespace Papers.arxiv_2501_00834

open Filter Set
open scoped Topology

/-! ### 1. Finite and upper-limit product inequalities (Lemma `l:inf-prod`) -/

/-- For any nonnegative sequence `b : ℕ → ℝ` and finite index set `s : Finset ℕ`,
`∏ k ∈ s, (1 + b k) ≤ Real.exp (∑ k ∈ s, b k)`. -/
theorem prod_one_add_le_exp_sum {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k) (s : Finset ℕ) :
    ∏ k ∈ s, (1 + b k) ≤ Real.exp (∑ k ∈ s, b k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Real.exp_add]
    exact mul_le_mul (by linarith [Real.add_one_le_exp (b a)]) ih
      (Finset.prod_nonneg fun k _ ↦ by linarith [hb k]) (Real.exp_nonneg _)

/-- Upper-limit bound `limsup_{n → ∞} ∏_{k=1}^n (1 + b_k) ≤ exp(limsup_{n → ∞} ∑_{k=1}^n b_k)`
for nonnegative sequences `b : ℕ → ℝ` with bounded partial sums (Lemma `l:inf-prod`). -/
theorem limsup_prod_one_add_le_exp_limsup_sum {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k)
    (hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ∑ k ∈ Finset.Icc 1 n, b k)) :
    limsup (fun n ↦ ∏ k ∈ Finset.Icc 1 n, (1 + b k)) atTop ≤
      Real.exp (limsup (fun n ↦ ∑ k ∈ Finset.Icc 1 n, b k) atTop) := by
  rcases hbdd with ⟨M, hM⟩
  have hExpBdd : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ Real.exp (∑ k ∈ Finset.Icc 1 n, b k)) :=
    ⟨Real.exp M, hM.mono fun n hn ↦ Real.exp_le_exp.mpr hn⟩
  have hExpCobdd := isCoboundedUnder_le_of_eventually_le (l := atTop)
    (Eventually.of_forall fun n : ℕ ↦ Real.exp_nonneg (∑ k ∈ Finset.Icc 1 n, b k))
  refine (limsup_le_limsup (Eventually.of_forall fun n ↦ prod_one_add_le_exp_sum hb _)
    (isCoboundedUnder_le_of_eventually_le atTop
      (Eventually.of_forall fun n ↦ Finset.prod_nonneg fun k _ ↦ by linarith [hb k]))
    hExpBdd).trans ((limsup_le_iff' hExpCobdd hExpBdd).mpr fun c hc ↦ ?_)
  have hcpos : 0 < c := lt_of_le_of_lt (Real.exp_nonneg _) hc
  exact (eventually_lt_of_limsup_lt ((Real.lt_log_iff_exp_lt hcpos).mpr hc) ⟨M, hM⟩).mono
    fun n hn ↦ (Real.exp_le_exp.mpr hn.le).trans_eq (Real.exp_log hcpos)

/-! ### 2. Symmetrized decay rates, alternating dyadic grid, and gap bounds -/

/-- Two-sided symmetrization `max (φ k) (φ (-k))` of a decay rate `φ : ℤ → ℝ`. -/
@[expose] noncomputable def symmRate (φ : ℤ → ℝ) (k : ℤ) : ℝ := max (φ k) (φ (-k))
lemma symmRate_def (φ : ℤ → ℝ) (k : ℤ) : symmRate φ k = max (φ k) (φ (-k)) := rfl
lemma symmRate_nonneg {φ : ℤ → ℝ} (hφ0 : ∀ k, 0 ≤ φ k) (k : ℤ) : 0 ≤ symmRate φ k :=
  (hφ0 k).trans (le_max_left _ _)
lemma le_symmRate (φ : ℤ → ℝ) (k : ℤ) : φ k ≤ symmRate φ k := le_max_left _ _
lemma summable_symmRate {φ : ℤ → ℝ} (hφ0 : ∀ k, 0 ≤ φ k) (hφ : Summable φ) :
    Summable (symmRate φ) :=
  Summable.of_nonneg_of_le (symmRate_nonneg hφ0)
    (fun k ↦ max_le (le_add_of_nonneg_right (hφ0 (-k))) (le_add_of_nonneg_left (hφ0 k)))
    (hφ.add (hφ.comp_injective neg_injective))

private lemma int_ediv_eq_iff {t d m : ℤ} (hd : 0 < d) :
    t / d = m ↔ m * d ≤ t ∧ t < (m + 1) * d := by
  have h1 := Int.mul_ediv_add_emod t d; have h2 := Int.emod_nonneg t hd.ne'
  have h3 := Int.emod_lt_of_pos t hd; have hcomm : (t / d) * d = d * (t / d) := mul_comm _ _
  constructor
  · rintro rfl; constructor <;> linarith
  · rintro ⟨hlo, hhi⟩; set q := t / d
    rcases lt_trichotomy q m with hlt | rfl | hgt
    · have : (q + 1) * d ≤ m * d := mul_le_mul_of_nonneg_right (by omega) hd.le; linarith
    · rfl
    · have : (m + 1) * d ≤ q * d := mul_le_mul_of_nonneg_right (by omega) hd.le; linarith

/-- Left endpoint `c_n` of the `0`-th level-`n` dyadic block `[c_n, c_n + 2^n - 1]`. -/
@[expose] def dyadicOffset : ℕ → ℤ
  | 0 => 0 | n + 1 => if Even n then dyadicOffset n else dyadicOffset n - (2 : ℤ) ^ n
lemma dyadicOffset_zero : dyadicOffset 0 = 0 := rfl

/-- Index `k_n(m)` of the first level-`n` subblock merged into level-`(n + 1)` block `m`. -/
@[expose] def stepIndex (n : ℕ) (m : ℤ) : ℤ := if Even n then 2 * m else 2 * m - 1
lemma stepIndex_apply (n : ℕ) (m : ℤ) : stepIndex n m = if Even n then 2 * m else 2 * m - 1 := rfl

/-- Gluing cut point `s₀ + 1` of the level-`(n + 1)` dyadic block containing `t`. -/
@[expose] def dyadicShift (n : ℕ) (t : ℤ) : ℤ :=
  dyadicOffset (n + 1) + (2 * ((t - dyadicOffset (n + 1)) / ((2 : ℤ) ^ (n + 1))) + 1) *
    ((2 : ℤ) ^ n)
lemma dyadicShift_def (n : ℕ) (t : ℤ) : dyadicShift n t = dyadicOffset (n + 1) +
    (2 * ((t - dyadicOffset (n + 1)) / ((2 : ℤ) ^ (n + 1))) + 1) * ((2 : ℤ) ^ n) := rfl

private lemma dyadicOffset_nonpos : ∀ n : ℕ, dyadicOffset n ≤ 0
  | 0 => le_rfl
  | n + 1 => by
    simp only [dyadicOffset]; split_ifs <;>
      linarith [dyadicOffset_nonpos n, (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ n)]

private lemma dyadicOffset_anti {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) : dyadicOffset n₂ ≤ dyadicOffset n₁ := by
  induction n₂, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    simp only [dyadicOffset]; split_ifs <;> linarith [(by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ k)]

private lemma dyadicOffset_add_two_pow_mono {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    dyadicOffset n₁ + (2 : ℤ) ^ n₁ ≤ dyadicOffset n₂ + (2 : ℤ) ^ n₂ := by
  induction n₂, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    simp only [dyadicOffset, pow_succ]; split_ifs <;>
      linarith [(by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ k)]

private lemma dyadicOffset_step2 (n : ℕ) :
    dyadicOffset (n + 2) ≤ dyadicOffset n - (2 : ℤ) ^ n ∧
      dyadicOffset n + (2 : ℤ) ^ n + (2 : ℤ) ^ n ≤ dyadicOffset (n + 2) + (2 : ℤ) ^ (n + 2) := by
  have h2n : (0 : ℤ) ≤ (2 : ℤ) ^ n := by positivity
  by_cases hn : Even n <;>
    have hn1 := show Even (n + 1) ↔ ¬ Even n from Nat.even_add_one <;>
    simp only [dyadicOffset, hn, hn1, not_true_eq_false, not_false_eq_true, ↓reduceIte,
      pow_succ] <;> constructor <;> linarith

private lemma dyadicOffset_lower_and_upper : ∀ k : ℕ,
    dyadicOffset (2 * k + 2) ≤ -((2 : ℤ) ^ (2 * k)) ∧
      (2 : ℤ) ^ (2 * k) ≤ dyadicOffset (2 * k + 2) + (2 : ℤ) ^ (2 * k + 2)
  | 0 => by simp [dyadicOffset]
  | k + 1 => by
    obtain ⟨hlo, hhi⟩ := dyadicOffset_lower_and_upper k
    obtain ⟨s1, s2⟩ := dyadicOffset_step2 (2 * k + 2)
    have hpow2 : (2 : ℤ) ^ (2 * k + 2) = 4 * ((2 : ℤ) ^ (2 * k)) := by rw [pow_add]; norm_num; ring
    rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 2 by ring,
      show (2 : ℤ) ^ (2 * (k + 1)) = (2 : ℤ) ^ (2 * k + 2) from rfl]; constructor <;> linarith

lemma dyadicOffset_covers (n : ℕ) (t : ℤ) (hn : t.natAbs + 4 ≤ n) :
    dyadicOffset n ≤ t ∧ t + 1 < dyadicOffset n + (2 : ℤ) ^ n := by
  let k := (n - 2) / 2; have hk2 : 2 * k + 2 ≤ n := by omega
  have hkt : (t.natAbs : ℤ) + 1 < (2 : ℤ) ^ (2 * k) := by
    exact_mod_cast lt_of_le_of_lt (by omega : t.natAbs + 1 ≤ 2 * k) Nat.lt_two_pow_self
  obtain ⟨hlo, hhi⟩ := dyadicOffset_lower_and_upper k
  have hlo' := dyadicOffset_anti hk2; have hhi' := dyadicOffset_add_two_pow_mono hk2
  refine ⟨by linarith [show -(t.natAbs : ℤ) ≤ t by omega],
    by linarith [show t ≤ (t.natAbs : ℤ) by omega]⟩

lemma dyadicOffset_succ_add_mul (n : ℕ) (m : ℤ) :
    dyadicOffset (n + 1) + m * ((2 : ℤ) ^ (n + 1)) =
      dyadicOffset n + stepIndex n m * ((2 : ℤ) ^ n) := by
  simp only [dyadicOffset, stepIndex, pow_succ]; split_ifs <;> ring

private lemma dyadicShift_bounds (n : ℕ) (t : ℤ) :
    -((2 : ℤ) ^ n) ≤ t - dyadicShift n t ∧ t - dyadicShift n t < (2 : ℤ) ^ n := by
  obtain ⟨hlo, hhi⟩ := (int_ediv_eq_iff (by positivity : (0 : ℤ) < (2 : ℤ) ^ (n + 1))).mp rfl
  simp only [dyadicShift, pow_succ] at hlo hhi ⊢; constructor <;> nlinarith

lemma dyadicShift_eq_of_div {n : ℕ} {t m : ℤ}
    (hdiv : (t - dyadicOffset (n + 1)) / ((2 : ℤ) ^ (n + 1)) = m) :
    dyadicShift n t = dyadicOffset n + (stepIndex n m + 1) * ((2 : ℤ) ^ n) := by
  rw [dyadicShift, hdiv, show (2 * m + 1) * ((2 : ℤ) ^ n) =
    m * ((2 : ℤ) ^ (n + 1)) + (2 : ℤ) ^ n by rw [pow_succ]; ring, ← add_assoc,
    dyadicOffset_succ_add_mul]; ring

private lemma dyadicShift_self_of_eq (n : ℕ) (m : ℤ) :
    dyadicShift n (dyadicOffset n + (stepIndex n m + 1) * ((2 : ℤ) ^ n)) =
      dyadicOffset n + (stepIndex n m + 1) * ((2 : ℤ) ^ n) := by
  refine dyadicShift_eq_of_div ?_
  rw [int_ediv_eq_iff (by positivity : (0 : ℤ) < (2 : ℤ) ^ (n + 1))]
  have h2n : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
  have hlo_eq := dyadicOffset_succ_add_mul n m
  simp only [pow_succ] at hlo_eq ⊢; constructor <;> nlinarith

private lemma dyadicOffset_mod_two_pow : ∀ {k r : ℕ}, k < r →
    (2 : ℤ) ^ (k + 1) ∣ dyadicOffset (r + 1) - dyadicOffset (k + 1)
  | k, r, hkr => by
    induction r, hkr using Nat.le_induction with
    | base =>
      by_cases hk : Even (k + 1)
      · simp only [dyadicOffset, hk, ↓reduceIte]; exact ⟨0, by ring⟩
      · simp only [dyadicOffset, hk, ↓reduceIte]; exact ⟨-1, by ring⟩
    | succ r hkr ih =>
      have hstep : (2 : ℤ) ^ (k + 1) ∣ dyadicOffset (r + 2) - dyadicOffset (r + 1) := by
        by_cases hr : Even (r + 1)
        · simp only [dyadicOffset, hr, ↓reduceIte]; exact ⟨0, by ring⟩
        · simp only [dyadicOffset, hr, ↓reduceIte]; rw [sub_sub_cancel_left]
          exact dvd_neg.mpr (pow_dvd_pow (2 : ℤ) (by omega))
      simpa [sub_add_sub_cancel] using dvd_add hstep ih

lemma dyadicShift_injective (t : ℤ) : Function.Injective (fun r : ℕ ↦ dyadicShift r t) := by
  suffices hlt : ∀ {r₁ r₂ : ℕ}, r₁ < r₂ → dyadicShift r₁ t ≠ dyadicShift r₂ t from fun r₁ r₂ h ↦ by
    rcases lt_trichotomy r₁ r₂ with h1 | rfl | h2
    · exact absurd h (hlt h1)
    · rfl
    · exact absurd h.symm (hlt h2)
  intro r₁ r₂ hlt h
  set q₁ := (t - dyadicOffset (r₁ + 1)) / ((2 : ℤ) ^ (r₁ + 1))
  set q₂ := (t - dyadicOffset (r₂ + 1)) / ((2 : ℤ) ^ (r₂ + 1))
  have hd1 : (2 : ℤ) ^ (r₁ + 1) ∣ (2 * q₂ + 1) * ((2 : ℤ) ^ r₂) :=
    dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega)) _
  have heq : (2 * q₁ + 1) * ((2 : ℤ) ^ r₁) =
      (dyadicOffset (r₂ + 1) - dyadicOffset (r₁ + 1)) + (2 * q₂ + 1) * ((2 : ℤ) ^ r₂) := by
    have hs : dyadicShift r₁ t = dyadicShift r₂ t := h; simp only [dyadicShift] at hs; linarith
  have hd3 : (2 : ℤ) ^ (r₁ + 1) ∣ (2 * q₁ + 1) * ((2 : ℤ) ^ r₁) := by
    rw [heq]; exact dvd_add (dyadicOffset_mod_two_pow hlt) hd1
  rw [pow_succ, mul_comm ((2 : ℤ) ^ r₁) 2] at hd3
  have hd4 := (mul_dvd_mul_iff_right (by positivity : (2 : ℤ) ^ r₁ ≠ 0)).mp hd3
  omega

private lemma summable_psi_sub_dyadicShift {ψ : ℤ → ℝ} (hψsum : Summable ψ) (t : ℤ) :
    Summable (fun n : ℕ ↦ ψ (t - dyadicShift n t)) :=
  hψsum.comp_injective fun n₁ n₂ h ↦
    dyadicShift_injective t (show dyadicShift n₁ t = dyadicShift n₂ t by omega)

private lemma prod_one_add_dyadic_weight_le_exp {ψ : ℤ → ℝ}
    (hψ0 : ∀ k, 0 ≤ ψ k) (hψsum : Summable ψ) (n : ℕ) :
    (∏ i ∈ Finset.range n, (1 + (ψ ((2 : ℤ) ^ i - 1) + ψ (-((2 : ℤ) ^ i))))) ≤
      Real.exp (∑' k : ℤ, ψ k) := by
  let f₁ : ℕ → ℤ := fun r ↦ (2 : ℤ) ^ r - 1; let f₂ : ℕ → ℤ := fun r ↦ -((2 : ℤ) ^ r)
  have hf₁ : Function.Injective f₁ := fun r₁ r₂ h ↦ Nat.pow_right_injective (by decide : 2 ≤ 2)
    (by exact_mod_cast (sub_left_injective h) : (2 : ℕ) ^ r₁ = 2 ^ r₂)
  have hf₂ : Function.Injective f₂ := fun r₁ r₂ h ↦ Nat.pow_right_injective (by decide : 2 ≤ 2)
    (by exact_mod_cast (neg_injective h) : (2 : ℕ) ^ r₁ = 2 ^ r₂)
  let S₁ := (Finset.range n).image f₁; let S₂ := (Finset.range n).image f₂
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; rintro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨r₁, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨r₂, _, h2⟩
    have h1 : (1 : ℤ) ≤ (2 : ℤ) ^ r₁ := one_le_pow₀ (by decide)
    have h2' : (0 : ℤ) < (2 : ℤ) ^ r₂ := by positivity
    dsimp only [f₁, f₂] at h2; omega
  have hsum_le : ∑ i ∈ Finset.range n, (ψ (f₁ i) + ψ (f₂ i)) ≤ ∑' k : ℤ, ψ k := by
    rw [Finset.sum_add_distrib, ← Finset.sum_image (fun _ _ _ _ h ↦ hf₁ h),
      ← Finset.sum_image (fun _ _ _ _ h ↦ hf₂ h), ← Finset.sum_union hdisj]
    exact hψsum.sum_le_tsum (S₁ ∪ S₂) (fun k _ ↦ hψ0 k)
  exact (prod_one_add_le_exp_sum (fun _ ↦ add_nonneg (hψ0 _) (hψ0 _)) _).trans
    (Real.exp_le_exp.mpr hsum_le)

private lemma dyadic_gap_uniform_bound {ψ : ℤ → ℝ} {γ : ℕ → ℤ → ℝ} {B : ℝ}
    (hψ0 : ∀ k, 0 ≤ ψ k) (hψsum : Summable ψ) (hB0 : 0 ≤ B) (hγ_bdd0 : ∀ m, γ 0 m ≤ B)
    (hγ_rec : ∀ n m, γ (n + 1) m ≤ γ n (stepIndex n m + 1) +
      ψ ((2 : ℤ) ^ n - 1) * γ n (stepIndex n m) + ψ (-((2 : ℤ) ^ n)) * γ n (stepIndex n m + 2))
    (n : ℕ) (m : ℤ) : γ n m ≤ Real.exp (∑' k : ℤ, ψ k) * B := by
  let a : ℕ → ℝ := fun r ↦ ψ ((2 : ℤ) ^ r - 1) + ψ (-((2 : ℤ) ^ r))
  have hstep : ∀ r : ℕ, ∀ j : ℤ, γ r j ≤ (∏ i ∈ Finset.range r, (1 + a i)) * B := fun r ↦ by
    induction r with
    | zero => intro j; simpa using hγ_bdd0 j
    | succ r ih =>
      intro j; rw [Finset.prod_range_succ]; dsimp only [a]
      nlinarith [ih (stepIndex r j + 1), ih (stepIndex r j), ih (stepIndex r j + 2),
        hγ_rec r j, hψ0 ((2 : ℤ) ^ r - 1), hψ0 (-((2 : ℤ) ^ r))]
  exact (hstep n m).trans
    (mul_le_mul_of_nonneg_right (prod_one_add_dyadic_weight_le_exp hψ0 hψsum n) hB0)

private noncomputable def dyadicTerm (γ : ℕ → ℤ → ℝ) (r : ℕ) (s : ℤ) : ℝ :=
  if s = dyadicShift r s then
    γ r (stepIndex r ((s - dyadicOffset (r + 1)) / ((2 : ℤ) ^ (r + 1)))) else 0
private lemma dyadicTerm_nonneg {γ : ℕ → ℤ → ℝ} (hγ0 : ∀ n m, 0 ≤ γ n m) (r : ℕ) (s : ℤ) :
    0 ≤ dyadicTerm γ r s := by dsimp only [dyadicTerm]; split_ifs <;> [exact hγ0 _ _; exact le_rfl]
private noncomputable def effGap (γ : ℕ → ℤ → ℝ) (n : ℕ) (s : ℤ) : ℝ :=
  ∑ r ∈ Finset.range n, dyadicTerm γ r s
private lemma effGap_nonneg {γ : ℕ → ℤ → ℝ} (hγ0 : ∀ n m, 0 ≤ γ n m) (n : ℕ) (s : ℤ) :
    0 ≤ effGap γ n s := Finset.sum_nonneg fun _ _ ↦ dyadicTerm_nonneg hγ0 _ _
private lemma effGap_mono {γ : ℕ → ℤ → ℝ} (hγ0 : ∀ n m, 0 ≤ γ n m) (n : ℕ) (s : ℤ) :
    effGap γ n s ≤ effGap γ (n + 1) s :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ n))
    fun _ _ _ ↦ dyadicTerm_nonneg hγ0 _ _

private lemma le_effGap_dyadicShift {γ : ℕ → ℤ → ℝ} (hγ0 : ∀ n m, 0 ≤ γ n m)
    {n r : ℕ} (hr : r < n) (t : ℤ) :
    γ r (stepIndex r ((t - dyadicOffset (r + 1)) / ((2 : ℤ) ^ (r + 1)))) ≤
      effGap γ n (dyadicShift r t) := by
  let q := (t - dyadicOffset (r + 1)) / ((2 : ℤ) ^ (r + 1)); let s := dyadicShift r t
  have hs_eq : s = dyadicOffset r + (stepIndex r q + 1) * ((2 : ℤ) ^ r) :=
    dyadicShift_eq_of_div rfl
  have hdiv : (s - dyadicOffset (r + 1)) / ((2 : ℤ) ^ (r + 1)) = q := by
    rw [int_ediv_eq_iff (by positivity : (0 : ℤ) < (2 : ℤ) ^ (r + 1)), hs_eq]
    have h2r : (0 : ℤ) < (2 : ℤ) ^ r := by positivity
    have hlo_eq := dyadicOffset_succ_add_mul r q
    simp only [pow_succ] at hlo_eq ⊢; constructor <;> nlinarith
  have hself : s = dyadicShift r s := by rw [hs_eq, dyadicShift_self_of_eq]
  have hle := Finset.single_le_sum (f := fun r' ↦ dyadicTerm γ r' s)
    (fun r' _ ↦ dyadicTerm_nonneg hγ0 r' s) (Finset.mem_range.mpr hr)
  dsimp only [dyadicTerm] at hle; rwa [ite_eq_left hself, hdiv] at hle

private lemma effGap_le_of_forall_le {γ : ℕ → ℤ → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hγM : ∀ n m, γ n m ≤ M) (n : ℕ) (s : ℤ) : effGap γ n s ≤ (n : ℝ) * M :=
  (Finset.sum_le_sum fun _ _ ↦ by
    dsimp only [dyadicTerm]; split_ifs <;> [exact hγM _ _; exact hM0]).trans_eq (by simp)

private noncomputable def dyadicBlockEnergy (γ : ℕ → ℤ → ℝ) (n : ℕ) (m : ℤ) : ℝ :=
  γ n m + ∑ q ∈ Finset.range n,
    ∑ s ∈ Finset.Icc (dyadicOffset n + m * ((2 : ℤ) ^ n))
        (dyadicOffset n + (m + 1) * ((2 : ℤ) ^ n) - 1), dyadicTerm γ q s
private lemma dyadicBlockEnergy_zero (γ : ℕ → ℤ → ℝ) (m : ℤ) :
    dyadicBlockEnergy γ 0 m = γ 0 m := by simp [dyadicBlockEnergy]
private lemma dyadicBlockEnergy_nonneg {γ : ℕ → ℤ → ℝ} (hγ0 : ∀ n m, 0 ≤ γ n m) (n : ℕ) (m : ℤ) :
    0 ≤ dyadicBlockEnergy γ n m :=
  add_nonneg (hγ0 n m) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    dyadicTerm_nonneg hγ0 _ _)

private lemma sum_Icc_split_mid {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) (f : ℤ → ℝ) :
    (∑ s ∈ Finset.Icc a c, f s) =
      (∑ s ∈ Finset.Icc a (b - 1), f s) + ∑ s ∈ Finset.Icc b c, f s := by
  rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 ↦ by
    simp only [Finset.mem_Icc] at h1 h2; omega)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega

private lemma dyadicBlockEnergy_rec {ψ : ℤ → ℝ} {γ : ℕ → ℤ → ℝ}
    (hψ0 : ∀ k, 0 ≤ ψ k) (hγ0 : ∀ n m, 0 ≤ γ n m)
    (hγ_rec : ∀ n m, γ (n + 1) m ≤
      γ n (stepIndex n m + 1) + ψ ((2 : ℤ) ^ n - 1) * γ n (stepIndex n m) +
        ψ (-((2 : ℤ) ^ n)) * γ n (stepIndex n m + 2))
    (n : ℕ) (m : ℤ) :
    dyadicBlockEnergy γ (n + 1) m ≤
      (1 + ψ ((2 : ℤ) ^ n - 1)) * dyadicBlockEnergy γ n (stepIndex n m) +
        dyadicBlockEnergy γ n (stepIndex n m + 1) +
        ψ (-((2 : ℤ) ^ n)) * dyadicBlockEnergy γ n (stepIndex n m + 2) := by
  let k := stepIndex n m; let a := dyadicOffset n + k * ((2 : ℤ) ^ n)
  let b := dyadicOffset n + (k + 1) * ((2 : ℤ) ^ n)
  let c := dyadicOffset n + (k + 2) * ((2 : ℤ) ^ n) - 1
  have hab : a ≤ b := by dsimp only [a, b]; nlinarith [(by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ n)]
  have hbc : b ≤ c := by
    have : (1 : ℤ) ≤ (2 : ℤ) ^ n := one_le_pow₀ (by decide); dsimp only [b, c]; nlinarith
  have ha_eq : dyadicOffset (n + 1) + m * ((2 : ℤ) ^ (n + 1)) = a := dyadicOffset_succ_add_mul n m
  have hc_eq : dyadicOffset (n + 1) + (m + 1) * ((2 : ℤ) ^ (n + 1)) - 1 = c := by
    have := dyadicOffset_succ_add_mul n (m + 1)
    dsimp only [c, k, stepIndex] at this ⊢; split_ifs at this ⊢ <;> linarith
  have htop : (∑ s ∈ Finset.Icc a c, dyadicTerm γ n s) = γ n k := by
    rw [Finset.sum_eq_single b]
    · have hb_div : (b - dyadicOffset (n + 1)) / ((2 : ℤ) ^ (n + 1)) = m := by
        rw [int_ediv_eq_iff (by positivity : (0 : ℤ) < (2 : ℤ) ^ (n + 1))]
        have h2n : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
        have hlo_eq := dyadicOffset_succ_add_mul n m
        dsimp only [b, k]; simp only [pow_succ] at hlo_eq ⊢; constructor <;> nlinarith
      dsimp only [dyadicTerm]; rw [ite_eq_left (dyadicShift_self_of_eq n m).symm, hb_div]
    · intro s hs hsb
      dsimp only [dyadicTerm]; refine ite_eq_right_iff.mpr fun hself ↦ False.elim (hsb ?_)
      simp only [Finset.mem_Icc, a, c] at hs
      have h2n : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
      have hlo_eq := dyadicOffset_succ_add_mul n m
      have hq : (s - dyadicOffset (n + 1)) / ((2 : ℤ) ^ (n + 1)) = m := by
        rw [int_ediv_eq_iff (by positivity : (0 : ℤ) < (2 : ℤ) ^ (n + 1))]
        dsimp only [k] at hs; simp only [pow_succ] at hlo_eq ⊢; constructor <;> nlinarith
      rw [hself, dyadicShift_eq_of_div hq]
    · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨hab, hbc⟩) hnot
  have hlower : (∑ q ∈ Finset.range n, ∑ s ∈ Finset.Icc a c, dyadicTerm γ q s) =
      (∑ q ∈ Finset.range n, ∑ s ∈ Finset.Icc a (b - 1), dyadicTerm γ q s) +
      (∑ q ∈ Finset.range n, ∑ s ∈ Finset.Icc b c, dyadicTerm γ q s) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ sum_Icc_split_mid hab hbc _
  have hE_eq : dyadicBlockEnergy γ (n + 1) m =
      γ (n + 1) m + dyadicBlockEnergy γ n k - γ n k +
        dyadicBlockEnergy γ n (k + 1) - γ n (k + 1) + γ n k := by
    simp only [dyadicBlockEnergy, ha_eq, hc_eq, Finset.sum_range_succ, hlower, htop, a, b, c]
    ring_nf
  have hE_le : ∀ j, γ n j ≤ dyadicBlockEnergy γ n j := fun j ↦
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      dyadicTerm_nonneg hγ0 _ _)
  have hrec := hγ_rec n m; have ha0 := hψ0 ((2 : ℤ) ^ n - 1); have hb0 := hψ0 (-((2 : ℤ) ^ n))
  have hE1 := hE_le k; have hE2 := hE_le (k + 2); nlinarith

private lemma sum_stepIndex_shift_le {f : ℤ → ℝ} (hf0 : ∀ j, 0 ≤ f j) (r K₀ : ℕ) (d : ℤ)
    (hd : d ∈ ({0, 1, 2} : Finset ℤ)) :
    (∑ m ∈ Finset.Icc (-(K₀ : ℤ)) (K₀ : ℤ), f (stepIndex r m + d)) ≤
      ∑ j ∈ Finset.Icc (-((2 * K₀ + 2 : ℕ) : ℤ)) ((2 * K₀ + 2 : ℕ) : ℤ), f j := by
  rw [(Finset.sum_image (s := Finset.Icc (-(K₀ : ℤ)) (K₀ : ℤ)) (g := fun m ↦ stepIndex r m + d)
    (fun x _ y _ h ↦ by dsimp only [stepIndex] at h; split_ifs at h <;> omega)).symm]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) (fun j _ _ ↦ hf0 j)
  rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
  simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, stepIndex] at hm hd ⊢
  rcases hd with rfl | rfl | rfl <;> split_ifs <;> omega

private lemma dyadicBlockEnergy_window_bound {ψ : ℤ → ℝ} {γ : ℕ → ℤ → ℝ}
    (hψ0 : ∀ k, 0 ≤ ψ k) (hψsum : Summable ψ) (hγ0 : ∀ n m, 0 ≤ γ n m)
    (hγ_rec : ∀ n m, γ (n + 1) m ≤
      γ n (stepIndex n m + 1) + ψ ((2 : ℤ) ^ n - 1) * γ n (stepIndex n m) +
        ψ (-((2 : ℤ) ^ n)) * γ n (stepIndex n m + 2))
    (n K : ℕ) :
    (∑ m ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), dyadicBlockEnergy γ n m) ≤
      Real.exp (∑' k : ℤ, ψ k) *
        ∑ j ∈ Finset.Icc (-((2 ^ n * (K + 2) - 2 : ℕ) : ℤ)) ((2 ^ n * (K + 2) - 2 : ℕ) : ℤ),
          γ 0 j := by
  let a : ℕ → ℝ := fun r ↦ ψ ((2 : ℤ) ^ r - 1) + ψ (-((2 : ℤ) ^ r))
  have ha0 : ∀ r, 0 ≤ a r := fun r ↦ add_nonneg (hψ0 _) (hψ0 _)
  have hstep : ∀ r K₀ : ℕ,
      (∑ m ∈ Finset.Icc (-(K₀ : ℤ)) (K₀ : ℤ), dyadicBlockEnergy γ (r + 1) m) ≤
        (1 + a r) *
          ∑ j ∈ Finset.Icc (-((2 * K₀ + 2 : ℕ) : ℤ)) ((2 * K₀ + 2 : ℕ) : ℤ),
            dyadicBlockEnergy γ r j := by
    intro r K₀
    let W := Finset.Icc (-((2 * K₀ + 2 : ℕ) : ℤ)) ((2 * K₀ + 2 : ℕ) : ℤ)
    have hW0 : ∀ j, 0 ≤ dyadicBlockEnergy γ r j := dyadicBlockEnergy_nonneg hγ0 r
    have hinj : ∀ d : ℤ, Function.Injective (fun m : ℤ ↦ stepIndex r m + d) := fun d x y h ↦ by
      dsimp only [stepIndex] at h; split_ifs at h <;> omega
    have hdisj : Disjoint ((Finset.Icc (-(K₀ : ℤ)) (K₀ : ℤ)).image (fun m : ℤ ↦ stepIndex r m))
        ((Finset.Icc (-(K₀ : ℤ)) (K₀ : ℤ)).image (fun m : ℤ ↦ stepIndex r m + 1)) := by
      rw [Finset.disjoint_left]; rintro x hx₀ hx₁
      rcases Finset.mem_image.mp hx₀ with ⟨m₁, _, rfl⟩
      rcases Finset.mem_image.mp hx₁ with ⟨m₂, _, h2⟩
      simp only [stepIndex] at h2; split_ifs at h2 <;> omega
    have h_eo : (∑ m ∈ Finset.Icc (-(K₀ : ℤ)) (K₀ : ℤ), dyadicBlockEnergy γ r (stepIndex r m)) +
        (∑ m ∈ Finset.Icc (-(K₀ : ℤ)) (K₀ : ℤ), dyadicBlockEnergy γ r (stepIndex r m + 1)) ≤
        ∑ j ∈ W, dyadicBlockEnergy γ r j := by
      rw [← Finset.sum_image (fun x _ y _ h ↦ hinj 0 (by simpa using h)),
        ← Finset.sum_image (fun x _ y _ h ↦ hinj 1 h), ← Finset.sum_union hdisj]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) (fun j _ _ ↦ hW0 j)
      rcases Finset.mem_union.mp hx with h | h <;>
        rcases Finset.mem_image.mp h with ⟨m, hm, rfl⟩ <;>
        simp only [W, stepIndex, Finset.mem_Icc] at hm ⊢ <;> split_ifs <;> omega
    have h_e1 : (∑ m ∈ Finset.Icc (-(K₀ : ℤ)) (K₀ : ℤ), dyadicBlockEnergy γ r (stepIndex r m)) ≤
        ∑ j ∈ W, dyadicBlockEnergy γ r j := by
      simpa [W] using sum_stepIndex_shift_le hW0 r K₀ 0 (by simp)
    have h_e2 : (∑ m ∈ Finset.Icc (-(K₀ : ℤ)) (K₀ : ℤ),
          dyadicBlockEnergy γ r (stepIndex r m + 2)) ≤ ∑ j ∈ W, dyadicBlockEnergy γ r j :=
      sum_stepIndex_shift_le hW0 r K₀ 2 (by simp)
    have hsum_rec := Finset.sum_le_sum fun m (_ : m ∈ Finset.Icc (-(K₀ : ℤ)) (K₀ : ℤ)) ↦
      dyadicBlockEnergy_rec hψ0 hγ0 hγ_rec r m
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_rec
    have ha1 := hψ0 ((2 : ℤ) ^ r - 1); have ha2 := hψ0 (-((2 : ℤ) ^ r))
    dsimp only [a]; nlinarith
  have hprod : ∀ r K₀ : ℕ,
      (∑ m ∈ Finset.Icc (-(K₀ : ℤ)) (K₀ : ℤ), dyadicBlockEnergy γ r m) ≤
        (∏ i ∈ Finset.range r, (1 + a i)) *
          ∑ j ∈ Finset.Icc (-((2 ^ r * (K₀ + 2) - 2 : ℕ) : ℤ)) ((2 ^ r * (K₀ + 2) - 2 : ℕ) : ℤ),
            γ 0 j := by
    intro r; induction r with
    | zero => intro K₀; simp [dyadicBlockEnergy_zero]
    | succ r ih =>
      intro K₀
      have hK' : 2 ^ r * (2 * K₀ + 2 + 2) - 2 = 2 ^ (r + 1) * (K₀ + 2) - 2 := by
        have : 2 ^ r * (2 * K₀ + 2 + 2) = 2 ^ (r + 1) * (K₀ + 2) := by rw [pow_succ]; ring
        omega
      have hih := ih (2 * K₀ + 2); rw [hK'] at hih
      have hmul := mul_le_mul_of_nonneg_left hih (add_nonneg zero_le_one (ha0 r))
      exact (hstep r K₀).trans (hmul.trans_eq (by rw [Finset.prod_range_succ]; ring))
  exact (hprod n K).trans (mul_le_mul_of_nonneg_right
    (prod_one_add_dyadic_weight_le_exp hψ0 hψsum n) (Finset.sum_nonneg fun j _ ↦ hγ0 0 j))

private lemma sum_effGap_Icc_le_blockEnergy (γ : ℕ → ℤ → ℝ) (hγ0 : ∀ n m, 0 ≤ γ n m) (n N : ℕ) :
    (∑ s ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), effGap γ n s) ≤
      ∑ m ∈ Finset.Icc (-((N / 2 ^ n + 2 : ℕ) : ℤ)) ((N / 2 ^ n + 2 : ℕ) : ℤ),
        dyadicBlockEnergy γ n m := by
  let M := N / 2 ^ n + 2
  let B := fun m : ℤ ↦ Finset.Icc (dyadicOffset n + m * ((2 : ℤ) ^ n))
    (dyadicOffset n + (m + 1) * ((2 : ℤ) ^ n) - 1)
  have hdisj : (Finset.Icc (-(M : ℤ)) (M : ℤ) : Set ℤ).PairwiseDisjoint B := by
    intro m₁ _ m₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro s hs₁ hs₂; simp only [B, Finset.mem_Icc] at hs₁ hs₂
    have h2n : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · have := mul_le_mul_of_nonneg_right (by omega : m₁ + 1 ≤ m₂) h2n.le; omega
    · exact hne rfl
    · have := mul_le_mul_of_nonneg_right (by omega : m₂ + 1 ≤ m₁) h2n.le; omega
  have hsub : Finset.Icc (-(N : ℤ)) (N : ℤ) ⊆ (Finset.Icc (-(M : ℤ)) (M : ℤ)).biUnion B := by
    intro s hs; simp only [Finset.mem_Icc] at hs
    have h2n : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
    obtain ⟨hNlo, hNhi⟩ := (int_ediv_eq_iff h2n).mp
      (rfl : (N : ℤ) / ((2 : ℤ) ^ n) = (N : ℤ) / ((2 : ℤ) ^ n))
    obtain ⟨hslo, hshi⟩ := (int_ediv_eq_iff h2n).mp
      (rfl : (s - dyadicOffset n) / ((2 : ℤ) ^ n) = (s - dyadicOffset n) / ((2 : ℤ) ^ n))
    have hoff0 : dyadicOffset n ≤ 0 := dyadicOffset_nonpos n
    have hoff_lo : -((2 : ℤ) ^ n) ≤ dyadicOffset n := by
      have := dyadicOffset_add_two_pow_mono (Nat.zero_le n); simp [dyadicOffset] at this; linarith
    refine Finset.mem_biUnion.mpr ⟨(s - dyadicOffset n) / ((2 : ℤ) ^ n),
      Finset.mem_Icc.mpr ⟨?_, ?_⟩, by simp only [B, Finset.mem_Icc]; omega⟩
    · have : 0 < ((N : ℤ) / ((2 : ℤ) ^ n) + 2 +
          (s - dyadicOffset n) / ((2 : ℤ) ^ n)) * ((2 : ℤ) ^ n) := by linarith
      dsimp only [M]; push_cast; nlinarith
    · have : 0 < ((N : ℤ) / ((2 : ℤ) ^ n) + 2 -
          (s - dyadicOffset n) / ((2 : ℤ) ^ n)) * ((2 : ℤ) ^ n) := by linarith
      dsimp only [M]; push_cast; nlinarith
  calc ∑ s ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), effGap γ n s
      ≤ ∑ s ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).biUnion B, effGap γ n s :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ ↦ effGap_nonneg hγ0 n s)
    _ = ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ s ∈ B m, effGap γ n s := Finset.sum_biUnion hdisj
    _ ≤ ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), dyadicBlockEnergy γ n m :=
        Finset.sum_le_sum fun m _ ↦ by
          simp only [dyadicBlockEnergy, effGap, B]; rw [Finset.sum_comm]
          exact le_add_of_nonneg_left (hγ0 n m)

private lemma hasCesaroLimsupLe_effGap {ψ : ℤ → ℝ} {γ : ℕ → ℤ → ℝ} {ε : ℝ}
    (hψ0 : ∀ k, 0 ≤ ψ k) (hψsum : Summable ψ) (hγ0 : ∀ n m, 0 ≤ γ n m)
    (hγ_rec : ∀ n m, γ (n + 1) m ≤
      γ n (stepIndex n m + 1) + ψ ((2 : ℤ) ^ n - 1) * γ n (stepIndex n m) +
        ψ (-((2 : ℤ) ^ n)) * γ n (stepIndex n m + 2))
    (hγ_ces : HasCesaroLimsupLe (γ 0) ε) (n : ℕ) :
    HasCesaroLimsupLe (effGap γ n) (Real.exp (∑' k : ℤ, ψ k) * ε) := by
  have hε0 : 0 ≤ ε := le_of_not_gt fun hlt ↦ by
    obtain ⟨N, hN⟩ := (hγ_ces.eventually_le_of_gt (show ε < ε / 2 by linarith)).exists
    linarith [twoSidedWindowAvg_nonneg (hγ0 0) N]
  rw [hasCesaroLimsupLe_iff_forall_gt (effGap_nonneg hγ0 n)]
  intro c' hc'; set E := Real.exp (∑' k : ℤ, ψ k)
  have hEpos : 0 < E := Real.exp_pos _; have hdiff_pos : 0 < c' - E * ε := by linarith
  let c₁ := ε + (c' - E * ε) / (2 * E)
  have hc₁ : ε < c₁ := by dsimp only [c₁]; linarith [show 0 < (c' - E * ε) / (2 * E) by positivity]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hγ_ces.eventually_le_of_gt hc₁)
  let C : ℝ := E * 8 * ((2 : ℝ) ^ n) * c₁
  have hCabs : 0 < 2 * (|C| + 1) := by have := abs_nonneg C; linarith
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop zero_lt_two))))
      ((c' - E * ε) / (2 * (|C| + 1))) (by positivity))
  refine eventually_atTop.mpr ⟨max N₀ N₁, fun N hN ↦ ?_⟩
  let M := N / 2 ^ n + 2; let K := 2 ^ n * (M + 2) - 2
  have hKN_lo : N ≤ K := by
    have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hlt : N < 2 ^ n * (N / 2 ^ n + 1) := by
      nlinarith [Nat.div_add_mod N (2 ^ n), Nat.mod_lt N (by positivity : 0 < 2 ^ n)]
    have : 2 ^ n * (N / 2 ^ n + 2 + 2) = 2 ^ n * (N / 2 ^ n + 1) + 3 * 2 ^ n := by ring
    dsimp only [K, M]; omega
  have hKN_hi : K ≤ N + 4 * 2 ^ n := by
    have hle : 2 ^ n * (N / 2 ^ n) ≤ N := Nat.mul_div_le N (2 ^ n)
    have : 2 ^ n * (N / 2 ^ n + 2 + 2) = 2 ^ n * (N / 2 ^ n) + 4 * 2 ^ n := by ring
    dsimp only [K, M]; omega
  have hK_avg : twoSidedWindowAvg (γ 0) K ≤ c₁ := hN₀ K ((le_of_max_le_left hN).trans hKN_lo)
  have hwin : (2 * (K : ℝ) + 1) / (2 * (N : ℝ) + 1) ≤
      1 + 8 * ((2 : ℝ) ^ n) / (2 * (N : ℝ) + 1) := by
    have hK_real : (K : ℝ) ≤ (N : ℝ) + 4 * ((2 : ℝ) ^ n) := by exact_mod_cast hKN_hi
    rw [div_le_iff₀ (by positivity), one_add_mul, div_mul_cancel₀ _ (by positivity)]; linarith
  have hN1_bound := hN₁ N (le_of_max_le_right hN)
  rw [Function.comp_apply, Real.dist_eq, sub_zero,
    abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * (N : ℝ) + 1))] at hN1_bound
  have hC_term : C * (2 * (N : ℝ) + 1)⁻¹ ≤ (c' - E * ε) / 2 := by
    have hC0 : 0 ≤ C := by dsimp only [C]; positivity
    have h1 : C * (2 * (N : ℝ) + 1)⁻¹ ≤ C * ((c' - E * ε) / (2 * (|C| + 1))) :=
      mul_le_mul_of_nonneg_left hN1_bound.le hC0
    have h2 : C * ((c' - E * ε) / (2 * (|C| + 1))) ≤ (c' - E * ε) / 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [le_abs_self C]
    exact h1.trans h2
  have hsum_le := (sum_effGap_Icc_le_blockEnergy γ hγ0 n N).trans
    (dyadicBlockEnergy_window_bound hψ0 hψsum hγ0 hγ_rec n M)
  have havg_eq : (E * ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), γ 0 j) / (2 * (N : ℝ) + 1) =
      E * ((2 * (K : ℝ) + 1) / (2 * (N : ℝ) + 1)) * twoSidedWindowAvg (γ 0) K := by
    rw [twoSidedWindowAvg_def]; field_simp [show (2 * (K : ℝ) + 1) ≠ 0 by positivity]
  have hstep1 : E * ((2 * (K : ℝ) + 1) / (2 * (N : ℝ) + 1)) * twoSidedWindowAvg (γ 0) K ≤
      E * c₁ + C * (2 * (N : ℝ) + 1)⁻¹ := by
    have havg0 := twoSidedWindowAvg_nonneg (hγ0 0) K
    calc E * ((2 * (K : ℝ) + 1) / (2 * (N : ℝ) + 1)) * twoSidedWindowAvg (γ 0) K
        ≤ E * (1 + 8 * ((2 : ℝ) ^ n) / (2 * (N : ℝ) + 1)) * c₁ := by gcongr
      _ = E * c₁ + C * (2 * (N : ℝ) + 1)⁻¹ := by
          dsimp only [C]; field_simp [show (2 * (N : ℝ) + 1) ≠ 0 by positivity]
  have hstep3 : E * c₁ + (c' - E * ε) / 2 = c' := by dsimp only [c₁]; field_simp [hEpos.ne']; ring
  rw [twoSidedWindowAvg_def]
  linarith [div_le_div_of_nonneg_right hsum_le (show 0 ≤ 2 * (N : ℝ) + 1 by positivity)]

/-! ### 3. Cesàro convolution and dyadic Cauchy limit extraction -/

private lemma hasCesaroLimsupLe_tsum_conv {ψ u : ℤ → ℝ} {B c : ℝ}
    (hψ0 : ∀ k, 0 ≤ ψ k) (hψsum : Summable ψ)
    (hu0 : ∀ s, 0 ≤ u s) (hubdd : ∀ s, u s ≤ B)
    (hu : HasCesaroLimsupLe u c) :
    HasCesaroLimsupLe (fun t ↦ ∑' k : ℤ, ψ k * u (t - k)) ((∑' k : ℤ, ψ k) * c) := by
  have hB0 : 0 ≤ B := (hu0 0).trans (hubdd 0)
  have hc0 : 0 ≤ c := le_of_not_gt fun hlt ↦ by
    obtain ⟨N, hN⟩ := (hu.eventually_le_of_gt (show c < c / 2 by linarith)).exists
    linarith [twoSidedWindowAvg_nonneg hu0 N]
  set Ψ := ∑' k : ℤ, ψ k; have hΨ0 : 0 ≤ Ψ := tsum_nonneg hψ0
  have hterm_sum : ∀ t : ℤ, Summable (fun k : ℤ ↦ ψ k * u (t - k)) := fun t ↦
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hψ0 k) (hu0 _))
      (fun k ↦ mul_le_mul_of_nonneg_left (hubdd _) (hψ0 k)) (hψsum.mul_right B)
  rw [hasCesaroLimsupLe_iff_forall_gt fun t ↦ tsum_nonneg fun k ↦ mul_nonneg (hψ0 k) (hu0 _)]
  intro c' hc'
  rcases eq_or_lt_of_le hΨ0 with hΨz | hΨpos
  · have hψz : ∀ k, ψ k = 0 := fun k ↦ le_antisymm
      ((hψsum.le_tsum k (fun j _ ↦ hψ0 j)).trans_eq hΨz.symm) (hψ0 k)
    have hc'pos : 0 < c' := by rw [← hΨz, zero_mul] at hc'; exact hc'
    refine Eventually.of_forall fun N ↦ ?_
    have hvz : (fun t ↦ ∑' k : ℤ, ψ k * u (t - k)) = fun _ ↦ 0 := by ext t; simp [hψz]
    rw [hvz, twoSidedWindowAvg_const]; exact hc'pos.le
  · let η := c' - Ψ * c; have hη : 0 < η := by dsimp only [η]; linarith
    obtain ⟨F, hF0⟩ := eventually_atTop.mp
      (Metric.tendsto_nhds.mp hψsum.hasSum (η / (2 * (B + 1))) (by positivity))
    have hF_le_Ψ : ∑ k ∈ F, ψ k ≤ Ψ := hψsum.sum_le_tsum F (fun k _ ↦ hψ0 k)
    have htail_ψ : Ψ - ∑ k ∈ F, ψ k < η / (2 * (B + 1)) := by
      have hF := hF0 F le_rfl
      rwa [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hF_le_Ψ)] at hF
    have hshift : ∀ᶠ N in atTop, ∀ k ∈ F,
        twoSidedWindowAvg (fun t ↦ u (t - k)) N ≤ c + η / (2 * Ψ) := by
      rw [Finset.eventually_all]; intro k _
      have hs := hasCesaroLimsupLe_shift
        ⟨B, fun s ↦ by rw [abs_of_nonneg (hu0 s)]; exact hubdd s⟩ (-k) hu
      simpa [sub_eq_add_neg] using hs.eventually_le_of_gt (lt_add_of_pos_right c (by positivity))
    refine hshift.mono fun N hN ↦ ?_
    have hpt : ∀ t : ℤ, (∑' k : ℤ, ψ k * u (t - k)) ≤ (∑ k ∈ F, ψ k * u (t - k)) + η / 2 := by
      intro t; rw [← (hterm_sum t).sum_add_tsum_compl (s := F)]
      have hcompl_le : (∑' k : {k : ℤ // k ∉ F}, ψ k * u (t - k)) ≤
          (∑' k : {k : ℤ // k ∉ F}, ψ k) * B := by
        rw [← tsum_mul_right]
        exact Summable.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_left (hubdd _) (hψ0 _))
          ((hterm_sum t).subtype _) ((hψsum.subtype _).mul_right B)
      have hcompl_eq : (∑' k : {k : ℤ // k ∉ F}, ψ k) = Ψ - ∑ k ∈ F, ψ k := by
        have hsum_c := hψsum.sum_add_tsum_compl (s := F)
        change (∑ k ∈ F, ψ k) + (∑' k : {k : ℤ // k ∉ F}, ψ k) = Ψ at hsum_c; linarith
      rw [hcompl_eq] at hcompl_le
      have htail_mul : (Ψ - ∑ k ∈ F, ψ k) * B ≤ η / 2 := by
        have h1 := mul_le_mul_of_nonneg_right htail_ψ.le hB0
        rw [div_mul_eq_mul_div] at h1
        have h2 : η * B / (2 * (B + 1)) ≤ η / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        exact h1.trans h2
      gcongr; exact hcompl_le.trans htail_mul
    have havg_sum : twoSidedWindowAvg (fun t ↦ ∑ k ∈ F, ψ k * u (t - k)) N =
        ∑ k ∈ F, ψ k * twoSidedWindowAvg (fun t ↦ u (t - k)) N := by
      simp only [twoSidedWindowAvg_def, div_eq_mul_inv, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ by simp_rw [mul_assoc]; rw [← Finset.mul_sum]
    calc twoSidedWindowAvg (fun t ↦ ∑' k : ℤ, ψ k * u (t - k)) N
        ≤ twoSidedWindowAvg (fun t ↦ (∑ k ∈ F, ψ k * u (t - k)) + η / 2) N :=
          twoSidedWindowAvg_mono hpt N
      _ = (∑ k ∈ F, ψ k * twoSidedWindowAvg (fun t ↦ u (t - k)) N) + η / 2 := by
          rw [twoSidedWindowAvg_add, twoSidedWindowAvg_const, havg_sum]
      _ ≤ (∑ k ∈ F, ψ k * (c + η / (2 * Ψ))) + η / 2 := by
          gcongr with k hk; exacts [hψ0 k, hN k hk]
      _ = (∑ k ∈ F, ψ k) * (c + η / (2 * Ψ)) + η / 2 := by rw [← Finset.sum_mul]
      _ ≤ Ψ * (c + η / (2 * Ψ)) + η / 2 := by gcongr
      _ = c' := by dsimp only [η]; field_simp [hΨpos.ne']; ring

private lemma two_mul_add_eleven_le_two_pow : ∀ k : ℕ, 2 * (k + 5) + 1 ≤ 2 ^ (k + 5)
  | 0 => by decide
  | k + 1 => by
      have ih := two_mul_add_eleven_le_two_pow k
      have h2 := le_trans (by decide : 2 ≤ 2 ^ 5)
        (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 5 ≤ k + 5))
      have hpow : 2 ^ (k + 6) = 2 ^ (k + 5) + 2 ^ (k + 5) := by rw [pow_succ]; ring
      linarith

private lemma sq_le_two_pow_add_sixteen : ∀ r : ℕ, r ^ 2 ≤ 2 ^ r + 16
  | 0 | 1 | 2 | 3 | 4 => by decide
  | r + 5 => by
    induction r with
    | zero => decide
    | succ k ih =>
      have hpow : 2 ^ (k + 6) = 2 ^ (k + 5) + 2 ^ (k + 5) := by rw [pow_succ]; ring
      linarith [two_mul_add_eleven_le_two_pow k, show (k + 6) ^ 2 = (k + 5) ^ 2 + (2 * (k + 5) + 1)
        by ring]

private lemma dyadicOffset_ge_neg_three_mul : ∀ k : ℕ,
    -(3 * (2 : ℤ) ^ (2 * k)) ≤ dyadicOffset (2 * k + 2) ∧
      -(3 * (2 : ℤ) ^ (2 * k)) ≤ dyadicOffset (2 * k + 3)
  | 0 => by simp [dyadicOffset]
  | k + 1 => by
    obtain ⟨_, h2⟩ := dyadicOffset_ge_neg_three_mul k
    have hev : Even (2 * (k + 1) + 2) := ⟨k + 2, by ring⟩
    have hodd : ¬ Even (2 * k + 3) := Nat.not_even_iff_odd.mpr ⟨k + 1, by ring⟩
    have hpow1 : (2 : ℤ) ^ (2 * k + 3) = 8 * ((2 : ℤ) ^ (2 * k)) := by
      rw [show 2 * k + 3 = (2 * k) + 3 by ring, pow_add]; norm_num; ring
    have hpow2 : (2 : ℤ) ^ (2 * (k + 1)) = 4 * ((2 : ℤ) ^ (2 * k)) := by
      rw [show 2 * (k + 1) = (2 * k) + 2 by ring, pow_add]; norm_num; ring
    have hs1 : dyadicOffset (2 * (k + 1) + 2) =
        dyadicOffset (2 * k + 3) - (2 : ℤ) ^ (2 * k + 3) := by
      rw [show 2 * (k + 1) + 2 = (2 * k + 3) + 1 by ring]; simp [dyadicOffset, hodd]
    have hs2 : dyadicOffset (2 * (k + 1) + 3) = dyadicOffset (2 * (k + 1) + 2) := by
      simp [dyadicOffset, hev]
    rw [hpow2]; constructor <;> linarith [(by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ (2 * k))]

private lemma dyadicOffset_add_two_pow_bounds {r : ℕ} (hr : 4 ≤ r) :
    (2 : ℤ) ^ (r - 3) ≤ |dyadicOffset (r + 1) + (2 : ℤ) ^ r| ∧
      |dyadicOffset (r + 1) + (2 : ℤ) ^ r| ≤ 3 * ((2 : ℤ) ^ (r - 1)) := by
  let k := (r - 2) / 2; obtain ⟨hlo_k, hhi_k⟩ := dyadicOffset_lower_and_upper k
  obtain ⟨hneg3, _⟩ := dyadicOffset_ge_neg_three_mul k
  have h2k_ge : (2 : ℤ) ^ (r - 3) ≤ (2 : ℤ) ^ (2 * k) := pow_le_pow_right₀ (by decide) (by omega)
  by_cases hev : Even r
  · rcases hev with ⟨m, hm⟩; have hr_eq : r = 2 * k + 2 := by dsimp only [k]; omega
    have hoff_eq : dyadicOffset (r + 1) = dyadicOffset (2 * k + 2) := by
      rw [hr_eq]; simp [dyadicOffset, show Even (2 * k + 2) from ⟨k + 1, by ring⟩]
    have hpow_eq : (2 : ℤ) ^ r = 2 * ((2 : ℤ) ^ (r - 1)) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ r)]; rw [pow_succ, mul_comm]
    have hpos : (2 : ℤ) ^ (r - 3) ≤ dyadicOffset (r + 1) + (2 : ℤ) ^ r := by
      rw [hoff_eq, show (2 : ℤ) ^ r = (2 : ℤ) ^ (2 * k + 2) by rw [hr_eq]]; linarith
    refine ⟨hpos.trans (le_abs_self _), ?_⟩
    rw [abs_of_nonneg (by linarith [(by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ (r - 3))]), hoff_eq]
    linarith [dyadicOffset_nonpos (2 * k + 2), (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ (r - 1))]
  · rcases Nat.not_even_iff_odd.mp hev with ⟨m, hm⟩
    have hr_eq : r = 2 * k + 3 := by dsimp only [k]; omega
    have hodd3 : ¬ Even (2 * k + 3) := Nat.not_even_iff_odd.mpr ⟨k + 1, by ring⟩
    have hoff_eq : dyadicOffset (r + 1) = dyadicOffset (2 * k + 2) - (2 : ℤ) ^ (2 * k + 3) := by
      rw [hr_eq, show 2 * k + 3 + 1 = (2 * k + 3) + 1 by ring]
      simp [dyadicOffset, hodd3, show Even (2 * k + 2) from ⟨k + 1, by ring⟩]
    have hpow_le : (2 : ℤ) ^ (2 * k) ≤ (2 : ℤ) ^ (r - 1) := pow_le_pow_right₀ (by decide) (by omega)
    rw [show dyadicOffset (r + 1) + (2 : ℤ) ^ r = dyadicOffset (2 * k + 2) by
      rw [hoff_eq, hr_eq]; ring, abs_of_nonpos (dyadicOffset_nonpos _)]; constructor <;> nlinarith

private lemma sum_dyadic_psi_large_bound {ψ : ℤ → ℝ} (hψ0 : ∀ k, 0 ≤ ψ k) (hψsum : Summable ψ)
    (R_lg : Finset ℕ) (N : ℕ) (hR_lg : ∀ r ∈ R_lg, 16 * (N : ℤ) < (2 : ℤ) ^ r) :
    (∑ t ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ∑ r ∈ R_lg, ψ (t - dyadicShift r t)) ≤
      10 * (∑' k : ℤ, ψ k) := by
  set Ψ := ∑' k : ℤ, ψ k; have hΨ0 : 0 ≤ Ψ := tsum_nonneg hψ0
  let R_lg4 := R_lg.filter (fun r ↦ 4 ≤ r)
  have hlg4_prop : ∀ r ∈ R_lg4, ∀ t ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      t - dyadicShift r t = t - (dyadicOffset (r + 1) + (2 : ℤ) ^ r) ∧
        (2 : ℤ) ^ (r - 4) < |t - dyadicShift r t| ∧ |t - dyadicShift r t| ≤ (2 : ℤ) ^ (r + 2) := by
    intro r hr t ht; simp only [Finset.mem_Icc] at ht
    obtain ⟨hr_mem, hr4⟩ := Finset.mem_filter.mp hr; have hN2r := hR_lg r hr_mem
    have hpow_16 : (2 : ℤ) ^ r = 16 * ((2 : ℤ) ^ (r - 4)) := by
      rw [show r = (r - 4) + 4 by omega, pow_add]; norm_num; ring
    have hpow_34 : (2 : ℤ) ^ (r - 3) = 2 * ((2 : ℤ) ^ (r - 4)) := by
      rw [show r - 3 = (r - 4) + 1 by omega, pow_succ, mul_comm]
    have hpow_r4 : (2 : ℤ) ^ (r - 4) ≤ (2 : ℤ) ^ (r - 1) := pow_le_pow_right₀ (by decide) (by omega)
    have hdiv0 : (t - dyadicOffset (r + 1)) / ((2 : ℤ) ^ (r + 1)) = 0 := by
      rw [int_ediv_eq_iff (by positivity : (0 : ℤ) < (2 : ℤ) ^ (r + 1))]
      have hoff_hi : dyadicOffset (r + 1) ≤ -((2 : ℤ) ^ (r - 3)) := by
        let k := (r - 2) / 2; obtain ⟨hlo_k, _⟩ := dyadicOffset_lower_and_upper k
        exact ((dyadicOffset_anti (by omega : 2 * k + 2 ≤ r + 1)).trans hlo_k).trans
          (neg_le_neg (pow_le_pow_right₀ (by decide) (by omega : r - 3 ≤ 2 * k)))
      have hoff_lo : -(3 * ((2 : ℤ) ^ (r - 1))) ≤ dyadicOffset (r + 1) := by
        let m := (r - 1) / 2; obtain ⟨h1, h2⟩ := dyadicOffset_ge_neg_three_mul m
        have h2m : (2 : ℤ) ^ (2 * m) ≤ (2 : ℤ) ^ (r - 1) := pow_le_pow_right₀ (by decide) (by omega)
        rcases (by omega : r + 1 = 2 * m + 2 ∨ r + 1 = 2 * m + 3) with h | h <;>
          (rw [h]; nlinarith)
      have hpow_r1 : (2 : ℤ) ^ (r + 1) = 4 * ((2 : ℤ) ^ (r - 1)) := by
        rw [show r + 1 = (r - 1) + 2 by omega, pow_add]; norm_num; ring
      simp only [zero_mul, zero_add, one_mul]; constructor <;> linarith [ht.1, ht.2]
    have hval : t - dyadicShift r t = t - (dyadicOffset (r + 1) + (2 : ℤ) ^ r) := by
      simp [dyadicShift, hdiv0]
    obtain ⟨hmid_lo, hmid_hi⟩ := dyadicOffset_add_two_pow_bounds hr4
    have htabs : |t| ≤ (N : ℤ) := abs_le.mpr ⟨ht.1, ht.2⟩
    refine ⟨hval, ?_, ?_⟩
    · rw [hval, abs_sub_comm]
      linarith [abs_sub_abs_le_abs_sub (dyadicOffset (r + 1) + (2 : ℤ) ^ r) t]
    · rw [hval]; have hpow_up : (2 : ℤ) ^ (r + 2) = 8 * ((2 : ℤ) ^ (r - 1)) := by
        rw [show r + 2 = (r - 1) + 3 by omega, pow_add]; norm_num; ring
      linarith [abs_sub t (dyadicOffset (r + 1) + (2 : ℤ) ^ r)]
  rw [Finset.sum_comm, ← Finset.sum_filter_add_sum_filter_not R_lg (fun r ↦ 4 ≤ r)]
  have hsmall_le : (∑ r ∈ R_lg.filter (fun r ↦ ¬ 4 ≤ r),
      ∑ t ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ψ (t - dyadicShift r t)) ≤ 4 * Ψ := by
    have hterm_le : ∀ r ∈ R_lg.filter (fun r ↦ ¬ 4 ≤ r),
        (∑ t ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ψ (t - dyadicShift r t)) ≤ Ψ := fun r hr ↦ by
      have hr_lg := hR_lg r (Finset.mem_filter.mp hr).1
      have hr_lt4 : r < 4 := by have := (Finset.mem_filter.mp hr).2; omega
      have hN0 : N = 0 := by
        rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl <;>
          norm_num at hr_lg <;> omega
      subst hN0; simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton]
      exact hψsum.le_tsum _ (fun _ _ ↦ hψ0 _)
    have hcard4 : ((R_lg.filter (fun r ↦ ¬ 4 ≤ r)).card : ℝ) ≤ 4 := by
      exact_mod_cast (Finset.card_le_card (fun r hr ↦ Finset.mem_range.mpr
        (by have := (Finset.mem_filter.mp hr).2; omega) :
        R_lg.filter (fun r ↦ ¬ 4 ≤ r) ⊆ Finset.range 4)).trans_eq (Finset.card_range 4)
    exact ((Finset.sum_le_sum hterm_le).trans_eq (by simp)).trans
      (mul_le_mul_of_nonneg_right hcard4 hΨ0)
  let S : ℕ → Finset ℤ := fun r ↦
    (Finset.Icc (-(N : ℤ)) (N : ℤ)).image (fun t ↦ t - dyadicShift r t)
  have hcls_le : ∀ j ∈ Finset.range 6, (∑ r ∈ R_lg4.filter (fun r ↦ r % 6 = j),
      ∑ t ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ψ (t - dyadicShift r t)) ≤ Ψ := fun j _ ↦ by
    have hdisjP : (R_lg4.filter (fun r ↦ r % 6 = j) : Set ℕ).PairwiseDisjoint S := by
      intro r₁ hr₁ r₂ hr₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro k hk₁ hk₂
      rcases Finset.mem_image.mp hk₁ with ⟨t₁, ht₁, rfl⟩
      rcases Finset.mem_image.mp hk₂ with ⟨t₂, ht₂, heq⟩
      have ha₁ := (hlg4_prop r₁ (Finset.mem_filter.mp hr₁).1 t₁ ht₁).2
      have ha₂ := (hlg4_prop r₂ (Finset.mem_filter.mp hr₂).1 t₂ ht₂).2
      have hm1 := (Finset.mem_filter.mp hr₁).2; have hm2 := (Finset.mem_filter.mp hr₂).2
      rw [← heq] at ha₁
      rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
      · linarith [pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (by omega : r₁ + 2 ≤ r₂ - 4)]
      · exact hne rfl
      · linarith [pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (by omega : r₂ + 2 ≤ r₁ - 4)]
    calc (∑ r ∈ R_lg4.filter (fun r ↦ r % 6 = j),
            ∑ t ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ψ (t - dyadicShift r t))
        = ∑ k ∈ (R_lg4.filter (fun r ↦ r % 6 = j)).biUnion S, ψ k := by
          rw [Finset.sum_biUnion hdisjP]
          exact Finset.sum_congr rfl fun r hr ↦ (Finset.sum_image fun t₁ ht₁ t₂ ht₂ h ↦ by
            linarith [(hlg4_prop r (Finset.mem_filter.mp hr).1 t₁ ht₁).1,
              (hlg4_prop r (Finset.mem_filter.mp hr).1 t₂ ht₂).1]).symm
      _ ≤ Ψ := hψsum.sum_le_tsum _ (fun _ _ ↦ hψ0 _)
  have hlg4_le : (∑ r ∈ R_lg4, ∑ t ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ψ (t - dyadicShift r t)) ≤
      6 * Ψ := by
    rw [show (∑ r ∈ R_lg4, ∑ t ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ψ (t - dyadicShift r t)) =
        ∑ j ∈ Finset.range 6, ∑ r ∈ R_lg4.filter (fun r ↦ r % 6 = j),
          ∑ t ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ψ (t - dyadicShift r t) by
      rw [← Finset.sum_biUnion]
      · congr 1; ext r; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        exact ⟨fun hr ↦ ⟨r % 6, Nat.mod_lt r (by decide), hr, rfl⟩, fun ⟨_, _, hr, _⟩ ↦ hr⟩
      · intro j₁ _ j₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro r hr₁ hr₂; simp only [Finset.mem_filter] at hr₁ hr₂; omega]
    exact (Finset.sum_le_sum hcls_le).trans_eq (by simp)
  exact (add_le_add hlg4_le hsmall_le).trans_eq (by ring)

private lemma sum_dyadic_psi_window_bound {ψ : ℤ → ℝ} (hψ0 : ∀ k, 0 ≤ ψ k) (hψsum : Summable ψ)
    {n M : ℕ} (hnM : n ≤ M) (N : ℕ) :
    ∃ R_sm_card : ℝ, 0 ≤ R_sm_card ∧ R_sm_card ^ 2 ≤ 32 * (N : ℝ) + 36 ∧
      (∑ t ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ∑ r ∈ Finset.Ico n M, ψ (t - dyadicShift r t)) ≤
        (∑' k : ℤ, ψ k) * ((2 * (N : ℝ) + 1) * ((1 / 2 : ℝ) ^ n) + 3 * R_sm_card + 10) := by
  set Ψ := ∑' k : ℤ, ψ k; have hΨ0 : 0 ≤ Ψ := tsum_nonneg hψ0
  let R_sm := (Finset.Ico n M).filter (fun r ↦ (2 : ℤ) ^ r ≤ 16 * (N : ℤ))
  let R_lg := (Finset.Ico n M).filter (fun r ↦ 16 * (N : ℤ) < (2 : ℤ) ^ r)
  have hsplit_R : ∀ t, (∑ r ∈ Finset.Ico n M, ψ (t - dyadicShift r t)) =
      (∑ r ∈ R_sm, ψ (t - dyadicShift r t)) + ∑ r ∈ R_lg, ψ (t - dyadicShift r t) := fun t ↦
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm.trans (by
      congr 1; exact Finset.sum_congr (by ext r; simp [R_lg]) fun _ _ ↦ rfl)
  have hsm_term : ∀ r ∈ R_sm,
      (∑ t ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ψ (t - dyadicShift r t)) ≤
        ((2 * (N : ℝ) + 1) * ((1 / 2 : ℝ) ^ (r + 1)) + 3) * Ψ := by
    intro r _
    let d := (2 : ℤ) ^ (r + 1); let c := dyadicOffset (r + 1)
    let q_lo := (-(N : ℤ) - c) / d; let q_hi := ((N : ℤ) - c) / d
    let Q := Finset.Icc q_lo q_hi; let K := Finset.Icc (-((2 : ℤ) ^ r)) ((2 : ℤ) ^ r)
    let emb : ℤ → ℤ × ℤ := fun t ↦ ((t - c) / d, t - dyadicShift r t)
    have hd : (0 : ℤ) < d := by dsimp only [d]; positivity
    obtain ⟨hlo1, _⟩ := (int_ediv_eq_iff hd).mp (rfl : q_lo = (-(N : ℤ) - c) / d)
    obtain ⟨_, hhi2⟩ := (int_ediv_eq_iff hd).mp (rfl : q_hi = ((N : ℤ) - c) / d)
    have hemb_inj : Set.InjOn emb (Finset.Icc (-(N : ℤ)) (N : ℤ)) := fun t₁ _ t₂ _ h ↦ by
      have h1 : (t₁ - c) / d = (t₂ - c) / d := (Prod.mk.inj h).1
      have h2 : t₁ - dyadicShift r t₁ = t₂ - dyadicShift r t₂ := (Prod.mk.inj h).2
      have hc : dyadicShift r t₁ = dyadicShift r t₂ := by simp only [dyadicShift, c, d, h1]
      omega
    have hemb_mem : ∀ t ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), emb t ∈ Q ×ˢ K := by
      intro t ht; simp only [Finset.mem_Icc] at ht
      obtain ⟨htlo, hthi⟩ := (int_ediv_eq_iff hd).mp (rfl : (t - c) / d = (t - c) / d)
      refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩,
        Finset.mem_Icc.mpr ⟨(dyadicShift_bounds r t).1, (dyadicShift_bounds r t).2.le⟩⟩
      · have : 0 < ((t - c) / d - q_lo + 1) * d := by linarith
        dsimp only [emb]; nlinarith
      · have : 0 < (q_hi - (t - c) / d + 1) * d := by linarith
        dsimp only [emb]; nlinarith
    have hsum_prod : (∑ t ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ψ (t - dyadicShift r t)) ≤
        (Q.card : ℝ) * ∑ k ∈ K, ψ k := by
      have hle := Finset.sum_le_sum_of_injOn emb hemb_inj (Finset.image_subset_iff.mpr hemb_mem)
        (fun _ _ ↦ le_rfl) (fun p _ _ ↦ hψ0 p.2)
      rw [Finset.sum_product] at hle; simp only [Finset.sum_const, nsmul_eq_mul] at hle; exact hle
    have hQ_card : (Q.card : ℝ) ≤ (2 * (N : ℝ) + 1) * ((1 / 2 : ℝ) ^ (r + 1)) + 3 := by
      have hcard_int : (Q.card : ℤ) ≤ 2 * (N : ℤ) / d + 3 := by
        have hq_le : q_lo ≤ q_hi := by
          have : 0 < (q_hi - q_lo + 1) * d := by linarith
          nlinarith
        rw [Int.card_Icc, Int.ofNat_toNat, max_eq_left (by omega : 0 ≤ q_hi + 1 - q_lo)]
        obtain ⟨_, hNhi⟩ := (int_ediv_eq_iff hd).mp (rfl : 2 * (N : ℤ) / d = 2 * (N : ℤ) / d)
        have : 0 < (2 * (N : ℤ) / d + 3 - (q_hi + 1 - q_lo)) * d := by linarith
        nlinarith
      have hcard_real : (Q.card : ℝ) ≤ ((2 * (N : ℤ) / d : ℤ) : ℝ) + 3 := by
        exact_mod_cast hcard_int
      have hdiv_le : ((2 * (N : ℤ) / d : ℤ) : ℝ) ≤ (2 * (N : ℝ)) / ((2 : ℝ) ^ (r + 1)) := by
        rw [le_div_iff₀ (by positivity)]
        have hd_eq : (d : ℝ) = (2 : ℝ) ^ (r + 1) := by dsimp only [d]; push_cast; rfl
        rw [← hd_eq]; exact_mod_cast Int.ediv_mul_le (2 * (N : ℤ)) hd.ne'
      calc (Q.card : ℝ) ≤ ((2 * (N : ℤ) / d : ℤ) : ℝ) + 3 := hcard_real
        _ ≤ (2 * (N : ℝ)) / ((2 : ℝ) ^ (r + 1)) + 3 := by linarith
        _ ≤ (2 * (N : ℝ) + 1) * ((1 / 2 : ℝ) ^ (r + 1)) + 3 := by
            rw [one_div, inv_pow, ← div_eq_mul_inv]; gcongr; linarith
    exact hsum_prod.trans (mul_le_mul hQ_card (hψsum.sum_le_tsum K (fun k _ ↦ hψ0 k))
      (Finset.sum_nonneg fun k _ ↦ hψ0 k) (by positivity))
  have hgeom : (∑ r ∈ Finset.Ico n M, ((1 / 2 : ℝ) ^ (r + 1))) ≤ (1 / 2 : ℝ) ^ n := by
    have hsum_eq : (∑ r ∈ Finset.Ico n M, ((1 / 2 : ℝ) ^ (r + 1))) =
        (1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ M := by
      clear * - hnM; induction M, hnM using Nat.le_induction with
      | base => simp
      | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ih, pow_succ]; ring
    linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ M by positivity]
  have hRsm_sq : (R_sm.card : ℝ) ^ 2 ≤ 32 * (N : ℝ) + 36 := by
    rcases R_sm.eq_empty_or_nonempty with hemp | hne
    · rw [hemp]; norm_num; positivity
    · let rmax := R_sm.max' hne
      have hcard_le : R_sm.card ≤ rmax + 1 :=
        (Finset.card_le_card fun r hr ↦ Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Finset.le_max' R_sm r hr))).trans_eq (Finset.card_range _)
      have hcard_sq : R_sm.card ^ 2 ≤ (rmax + 1) ^ 2 := Nat.pow_le_pow_left hcard_le 2
      have h2r : 2 ^ rmax ≤ 16 * N := by
        exact_mod_cast (Finset.mem_filter.mp (Finset.max'_mem R_sm hne)).2
      have hsq : rmax ^ 2 ≤ 16 * N + 16 := (sq_le_two_pow_add_sixteen rmax).trans (by linarith)
      exact_mod_cast (by nlinarith : R_sm.card ^ 2 ≤ 32 * N + 36)
  have hsm_total : (∑ t ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ∑ r ∈ R_sm, ψ (t - dyadicShift r t)) ≤
      Ψ * ((2 * (N : ℝ) + 1) * ((1 / 2 : ℝ) ^ n) + 3 * (R_sm.card : ℝ)) := by
    rw [Finset.sum_comm]
    have hsub_ge : (∑ r ∈ R_sm, ((1 / 2 : ℝ) ^ (r + 1))) ≤ (1 / 2 : ℝ) ^ n :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ ↦ by positivity)).trans hgeom
    calc ∑ r ∈ R_sm, ∑ t ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ψ (t - dyadicShift r t)
        ≤ ∑ r ∈ R_sm, (((2 * (N : ℝ) + 1) * ((1 / 2 : ℝ) ^ (r + 1)) + 3) * Ψ) :=
          Finset.sum_le_sum hsm_term
      _ = Ψ * ((2 * (N : ℝ) + 1) * (∑ r ∈ R_sm, ((1 / 2 : ℝ) ^ (r + 1))) +
            3 * (R_sm.card : ℝ)) := by
          simp only [add_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            ← Finset.mul_sum, ← Finset.sum_mul]; ring
      _ ≤ Ψ * ((2 * (N : ℝ) + 1) * ((1 / 2 : ℝ) ^ n) + 3 * (R_sm.card : ℝ)) := by gcongr
  have hlg_total := sum_dyadic_psi_large_bound hψ0 hψsum R_lg N
    (fun r hr ↦ (Finset.mem_filter.mp hr).2)
  refine ⟨R_sm.card, Nat.cast_nonneg _, hRsm_sq, ?_⟩
  calc ∑ t ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ∑ r ∈ Finset.Ico n M, ψ (t - dyadicShift r t)
      = (∑ t ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ∑ r ∈ R_sm, ψ (t - dyadicShift r t)) +
          ∑ t ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ∑ r ∈ R_lg, ψ (t - dyadicShift r t) := by
        simp_rw [hsplit_R, Finset.sum_add_distrib]
    _ ≤ Ψ * ((2 * (N : ℝ) + 1) * ((1 / 2 : ℝ) ^ n) + 3 * (R_sm.card : ℝ)) + 10 * Ψ :=
        add_le_add hsm_total hlg_total
    _ = Ψ * ((2 * (N : ℝ) + 1) * ((1 / 2 : ℝ) ^ n) + 3 * (R_sm.card : ℝ) + 10) := by ring

private lemma dyadic_dist_le_tsum_effGap {X : Type*} [MetricSpace X]
    {ψ : ℤ → ℝ} {y : ℤ → X} {z : ℕ → ℤ → X} {γ : ℕ → ℤ → ℝ} {B : ℝ}
    (hψ0 : ∀ k, 0 ≤ ψ k) (hψsum : Summable ψ) (hB0 : 0 ≤ B)
    (hz0 : z 0 = y) (hγ0 : ∀ n m, 0 ≤ γ n m)
    (hγ_EB : ∀ n m, γ n m ≤ Real.exp (∑' k : ℤ, ψ k) * B)
    (hz_step : ∀ n t, dist (z (n + 1) t) (z n t) ≤
      ψ (t - dyadicShift n t) *
        γ n (stepIndex n ((t - dyadicOffset (n + 1)) / ((2 : ℤ) ^ (n + 1)))))
    (n : ℕ) (t : ℤ) : dist (z n t) (y t) ≤ ∑' s : ℤ, ψ (t - s) * effGap γ n s := by
  have hE0 : 0 ≤ Real.exp (∑' k : ℤ, ψ k) := Real.exp_nonneg _
  have hfin : dist (z n t) (y t) ≤
      ∑ r ∈ Finset.range n, ψ (t - dyadicShift r t) * effGap γ n (dyadicShift r t) := by
    induction n with
    | zero => simp [hz0]
    | succ n ih =>
      have hstep_n : dist (z (n + 1) t) (z n t) ≤
          ψ (t - dyadicShift n t) * effGap γ (n + 1) (dyadicShift n t) :=
        (hz_step n t).trans (mul_le_mul_of_nonneg_left
          (le_effGap_dyadicShift hγ0 (Nat.lt_succ_self n) t) (hψ0 _))
      have hmono : (∑ r ∈ Finset.range n, ψ (t - dyadicShift r t) * effGap γ n (dyadicShift r t)) ≤
          ∑ r ∈ Finset.range n, ψ (t - dyadicShift r t) * effGap γ (n + 1) (dyadicShift r t) :=
        Finset.sum_le_sum fun r _ ↦
          mul_le_mul_of_nonneg_left (effGap_mono hγ0 n (dyadicShift r t)) (hψ0 _)
      rw [Finset.sum_range_succ]; linarith [dist_triangle (z (n + 1) t) (z n t) (y t)]
  have hsum_img : (∑ r ∈ Finset.range n, ψ (t - dyadicShift r t) * effGap γ n (dyadicShift r t)) =
      ∑ s ∈ (Finset.range n).image (fun r ↦ dyadicShift r t), ψ (t - s) * effGap γ n s :=
    (Finset.sum_image (s := Finset.range n) (g := fun r ↦ dyadicShift r t)
      (f := fun s ↦ ψ (t - s) * effGap γ n s) (fun _ _ _ _ h ↦ dyadicShift_injective t h)).symm
  have hsum_s : Summable (fun s : ℤ ↦ ψ (t - s) * effGap γ n s) :=
    Summable.of_nonneg_of_le (fun s ↦ mul_nonneg (hψ0 _) (effGap_nonneg hγ0 n s))
      (fun s ↦ mul_le_mul_of_nonneg_left (effGap_le_of_forall_le (mul_nonneg hE0 hB0) hγ_EB n s)
        (hψ0 _))
      ((hψsum.comp_injective (Equiv.subLeft t).injective).mul_right
        ((n : ℝ) * (Real.exp (∑' k : ℤ, ψ k) * B)))
  exact hfin.trans (hsum_img.trans_le (hsum_s.sum_le_tsum _
    (fun s _ ↦ mul_nonneg (hψ0 _) (effGap_nonneg hγ0 n s))))

private lemma exists_dyadic_limit_average {X : Type*} [MetricSpace X]
    {ψ : ℤ → ℝ} {y x : ℤ → X} {z : ℕ → ℤ → X} {γ : ℕ → ℤ → ℝ} {B : ℝ}
    (hψ0 : ∀ k, 0 ≤ ψ k) (hψsum : Summable ψ) (hB0 : 0 ≤ B)
    (hz0 : z 0 = y) (hγ0 : ∀ n m, 0 ≤ γ n m)
    (hγ_rec : ∀ n m, γ (n + 1) m ≤
      γ n (stepIndex n m + 1) + ψ ((2 : ℤ) ^ n - 1) * γ n (stepIndex n m) +
        ψ (-((2 : ℤ) ^ n)) * γ n (stepIndex n m + 2))
    (hz_step : ∀ n t, dist (z (n + 1) t) (z n t) ≤
      ψ (t - dyadicShift n t) *
        γ n (stepIndex n ((t - dyadicOffset (n + 1)) / ((2 : ℤ) ^ (n + 1)))))
    (hγ_EB : ∀ n m, γ n m ≤ Real.exp (∑' k : ℤ, ψ k) * B)
    (hx_lim : ∀ t : ℤ, Tendsto (fun n : ℕ ↦ z n t) atTop (nhds (x t)))
    (ε : ℝ) (hε : HasCesaroLimsupLe (γ 0) ε) :
    Shadows .average ((∑' k : ℤ, ψ k) * Real.exp (∑' k : ℤ, ψ k) * ε) x y := by
  set Ψ := ∑' k : ℤ, ψ k; set E := Real.exp Ψ
  have hΨ0 : 0 ≤ Ψ := tsum_nonneg hψ0; have hE0 : 0 ≤ E := Real.exp_nonneg _
  rw [shadows_average_iff]
  have hzn_ces : ∀ n : ℕ, HasCesaroLimsupLe (fun t ↦ dist (z n t) (y t)) (Ψ * E * ε) := by
    intro n
    have hconv := hasCesaroLimsupLe_tsum_conv hψ0 hψsum (effGap_nonneg hγ0 n)
      (effGap_le_of_forall_le (mul_nonneg hE0 hB0) hγ_EB n)
      (hasCesaroLimsupLe_effGap hψ0 hψsum hγ0 hγ_rec hε n)
    have hconv_eq : (fun t ↦ ∑' k : ℤ, ψ k * effGap γ n (t - k)) =
        fun t ↦ ∑' s : ℤ, ψ (t - s) * effGap γ n s := by
      ext t; rw [← (Equiv.subLeft t).tsum_eq (fun s ↦ ψ (t - s) * effGap γ n s)]
      simp [Equiv.subLeft_apply, sub_sub_cancel]
    rw [hconv_eq, ← mul_assoc] at hconv
    exact hconv.mono_left (fun _ ↦ dist_nonneg)
      (dyadic_dist_le_tsum_effGap hψ0 hψsum hB0 hz0 hγ0 hγ_EB hz_step n)
  rw [hasCesaroLimsupLe_iff_forall_gt (fun _ ↦ dist_nonneg)]
  intro c' hc'; let η := c' - Ψ * E * ε; have hη : 0 < η := by dsimp only [η]; linarith
  obtain ⟨n, hn⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (E * B * Ψ))) (η / 3) (by positivity))
  have hn_bound : E * B * Ψ * ((1 / 2 : ℝ) ^ n) < η / 3 := by
    have h0 := hn n le_rfl
    rwa [Real.dist_eq, mul_zero, sub_zero, abs_of_nonneg (by positivity)] at h0
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((hzn_ces n).eventually_le_of_gt
    (lt_add_of_pos_right (Ψ * E * ε) (by positivity : 0 < η / 3)))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop zero_lt_two))))
      ((η / 6) / (2 + 10 * E * B * Ψ + 1)) (by positivity))
  let M₀ : ℕ := Nat.ceil (18 * E * B * Ψ / (η / 6)) + 1
  refine eventually_atTop.mpr ⟨max (max N₀ N₁) (M₀ ^ 2), fun N hN ↦ ?_⟩
  have hM_ex : ∀ᶠ M in atTop, ∀ t ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      dist (x t) (z M t) ≤ 1 / ((N : ℝ) + 1) := by
    rw [Finset.eventually_all]; intro t _
    exact (Metric.tendsto_nhds.mp (hx_lim t) (1 / ((N : ℝ) + 1)) (by positivity)).mono
      fun M hM ↦ by rw [dist_comm]; exact hM.le
  obtain ⟨M, hMn, hM_close⟩ := (eventually_ge_atTop n |>.and hM_ex).exists
  have hpt : ∀ t ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      dist (x t) (y t) ≤ 1 / ((N : ℝ) + 1) +
        E * B * (∑ r ∈ Finset.Ico n M, ψ (t - dyadicShift r t)) + dist (z n t) (y t) := by
    intro t ht
    have htel0 : dist (z M t) (z n t) ≤
        ∑ r ∈ Finset.Ico n M, ψ (t - dyadicShift r t) * (E * B) := by
      clear * - hMn hz_step hγ_EB hψ0; induction M, hMn using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [Finset.sum_Ico_succ_top hm]
        have hs := (hz_step m t).trans (mul_le_mul_of_nonneg_left (hγ_EB m _) (hψ0 _))
        linarith [dist_triangle (z (m + 1) t) (z m t) (z n t)]
    have htel := htel0.trans_eq ((Finset.sum_mul _ _ _).symm.trans (mul_comm _ _))
    linarith [dist_triangle (x t) (z M t) (y t), dist_triangle (z M t) (z n t) (y t), hM_close t ht]
  have hcard : ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℝ) = 2 * (N : ℝ) + 1 := by
    rw [Int.card_Icc, show ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 by omega]; push_cast; ring
  obtain ⟨R_sm_card, hR0, hRsq, htail_w⟩ := sum_dyadic_psi_window_bound hψ0 hψsum hMn N
  have hN1_b := hN₁ N (le_of_max_le_right (le_of_max_le_left hN))
  rw [Function.comp_apply, Real.dist_eq, sub_zero,
    abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * (N : ℝ) + 1))] at hN1_b
  have hpart1 : (2 + 10 * E * B * Ψ) / (2 * (N : ℝ) + 1) ≤ η / 6 := by
    have hmul : (2 + 10 * E * B * Ψ) / (2 * (N : ℝ) + 1) ≤
        ((2 + 10 * E * B * Ψ) / (2 + 10 * E * B * Ψ + 1)) * (η / 6) := by
      rw [div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left hN1_b.le (by positivity)).trans_eq (by ring)
    have h2 : (2 + 10 * E * B * Ψ) / (2 + 10 * E * B * Ψ + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    nlinarith [show 0 ≤ η / 6 by positivity]
  have hpart2 : (3 * E * B * Ψ * R_sm_card) / (2 * (N : ℝ) + 1) ≤ η / 6 := by
    have hM₀_pos : (0 : ℝ) < M₀ := by dsimp only [M₀]; positivity
    have hN_real : (M₀ : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast (le_of_max_le_right hN)
    have hM₀_ge1 : (1 : ℝ) ≤ M₀ := by
      dsimp only [M₀]; push_cast
      linarith [show (0 : ℝ) ≤ (⌈18 * E * B * Ψ / (η / 6)⌉₊ : ℕ) from Nat.cast_nonneg _]
    have habs : R_sm_card * (M₀ : ℝ) ≤ 6 * (2 * (N : ℝ) + 1) := by
      have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by nlinarith
      have : (R_sm_card * (M₀ : ℝ)) ^ 2 ≤ (6 * (2 * (N : ℝ) + 1)) ^ 2 := by nlinarith
      nlinarith
    have hM₀_bound : 18 * E * B * Ψ ≤ (η / 6) * (M₀ : ℝ) :=
      ((div_le_iff₀ (by positivity : 0 < η / 6)).mp (by
        dsimp only [M₀]; push_cast; linarith [Nat.le_ceil (18 * E * B * Ψ / (η / 6))])).trans_eq
          (mul_comm _ _)
    rw [div_le_iff₀ (by positivity)]
    exact le_of_mul_le_mul_right (by
      calc 3 * E * B * Ψ * R_sm_card * (M₀ : ℝ)
          ≤ (18 * E * B * Ψ) * (2 * (N : ℝ) + 1) := by
            nlinarith [show 0 ≤ 3 * E * B * Ψ by positivity]
        _ ≤ ((η / 6) * (M₀ : ℝ)) * (2 * (N : ℝ) + 1) := by gcongr
        _ = η / 6 * (2 * (N : ℝ) + 1) * (M₀ : ℝ) := by ring) hM₀_pos
  have havg_zn := hN₀ N (le_of_max_le_left (le_of_max_le_left hN))
  have hfirst_le : (2 * (N : ℝ) + 1) * (1 / ((N : ℝ) + 1)) ≤ 2 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  calc twoSidedWindowAvg (fun t ↦ dist (x t) (y t)) N
      = (∑ t ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), dist (x t) (y t)) / (2 * (N : ℝ) + 1) :=
        twoSidedWindowAvg_def _ _
    _ ≤ ((2 * (N : ℝ) + 1) * (1 / ((N : ℝ) + 1)) +
          E * B * (∑ t ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            ∑ r ∈ Finset.Ico n M, ψ (t - dyadicShift r t)) +
          ∑ t ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), dist (z n t) (y t)) / (2 * (N : ℝ) + 1) := by
        refine div_le_div_of_nonneg_right ((Finset.sum_le_sum hpt).trans_eq ?_) (by positivity)
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum]
    _ ≤ (2 + E * B * (Ψ * ((2 * (N : ℝ) + 1) * ((1 / 2 : ℝ) ^ n) + 3 * R_sm_card + 10)) +
          ∑ t ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), dist (z n t) (y t)) / (2 * (N : ℝ) + 1) := by
        gcongr
    _ = (2 + 10 * E * B * Ψ) / (2 * (N : ℝ) + 1) +
          (3 * E * B * Ψ * R_sm_card) / (2 * (N : ℝ) + 1) +
          E * B * Ψ * ((1 / 2 : ℝ) ^ n) + twoSidedWindowAvg (fun t ↦ dist (z n t) (y t)) N := by
        rw [twoSidedWindowAvg_def]; field_simp [show (2 * (N : ℝ) + 1) ≠ 0 by positivity]; ring
    _ ≤ η / 6 + η / 6 + η / 3 + (Ψ * E * ε + η / 3) := by linarith
    _ = c' := by dsimp only [η]; ring

/-- Shared Cauchy limit and uniform/Cesàro shadowing extraction for a sequence of dyadic
approximations `z : ℕ → ℤ → X` with gap array `γ : ℕ → ℤ → ℝ`. -/
theorem exists_dyadic_limit_shadowing {X : Type*} [MetricSpace X] [CompleteSpace X]
    {ψ : ℤ → ℝ} {y : ℤ → X} {z : ℕ → ℤ → X} {γ : ℕ → ℤ → ℝ} {B : ℝ}
    (hψ0 : ∀ k, 0 ≤ ψ k) (hψsum : Summable ψ) (hB0 : 0 ≤ B)
    (hz0 : z 0 = y)
    (hγ0 : ∀ n m, 0 ≤ γ n m) (hγ_bdd0 : ∀ m, γ 0 m ≤ B)
    (hγ_rec : ∀ n m, γ (n + 1) m ≤
      γ n (stepIndex n m + 1) + ψ ((2 : ℤ) ^ n - 1) * γ n (stepIndex n m) +
        ψ (-((2 : ℤ) ^ n)) * γ n (stepIndex n m + 2))
    (hz_step : ∀ n t, dist (z (n + 1) t) (z n t) ≤
      ψ (t - dyadicShift n t) *
        γ n (stepIndex n ((t - dyadicOffset (n + 1)) / ((2 : ℤ) ^ (n + 1))))) :
    ∃ x : ℤ → X,
      (∀ t : ℤ, Tendsto (fun n : ℕ ↦ z n t) atTop (nhds (x t))) ∧
      (∀ ε : ℝ, (∀ m : ℤ, γ 0 m ≤ ε) →
        Shadows .uniform ((∑' k : ℤ, ψ k) * Real.exp (∑' k : ℤ, ψ k) * ε) x y) ∧
      (∀ ε : ℝ, HasCesaroLimsupLe (γ 0) ε →
        Shadows .average ((∑' k : ℤ, ψ k) * Real.exp (∑' k : ℤ, ψ k) * ε) x y) := by
  set Ψ := ∑' k : ℤ, ψ k; set E := Real.exp Ψ
  have hΨ0 : 0 ≤ Ψ := tsum_nonneg hψ0; have hE0 : 0 ≤ E := Real.exp_nonneg _
  have hγ_EB : ∀ n m, γ n m ≤ E * B := dyadic_gap_uniform_bound hψ0 hψsum hB0 hγ_bdd0 hγ_rec
  have hz_conv : ∀ t : ℤ, ∃ xt : X, Tendsto (fun n : ℕ ↦ z n t) atTop (nhds xt) := fun t ↦
    cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist
      (Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg)
        (fun r ↦ (dist_comm (z r t) _).trans_le ((hz_step r t).trans
          (mul_le_mul_of_nonneg_left (hγ_EB r _) (hψ0 _))))
        ((summable_psi_sub_dyadicShift hψsum t).mul_right (E * B))))
  let x : ℤ → X := fun t ↦ Classical.choose (hz_conv t)
  have hx_lim : ∀ t : ℤ, Tendsto (fun n : ℕ ↦ z n t) atTop (nhds (x t)) :=
    fun t ↦ Classical.choose_spec (hz_conv t)
  refine ⟨x, hx_lim, ?_, exists_dyadic_limit_average hψ0 hψsum hB0 hz0 hγ0 hγ_rec hz_step hγ_EB
    hx_lim⟩
  intro ε hε; rw [shadows_uniform_iff]; intro t
  have hε0 : 0 ≤ ε := (hγ0 0 0).trans (hε 0)
  have hγ_Eε : ∀ n m, γ n m ≤ E * ε := dyadic_gap_uniform_bound hψ0 hψsum hε0 hε hγ_rec
  refine le_of_tendsto ((hx_lim t).dist tendsto_const_nhds) (Eventually.of_forall fun n ↦ ?_)
  have hfin_u : dist (z n t) (y t) ≤
      (∑ r ∈ Finset.range n, ψ (t - dyadicShift r t)) * (E * ε) := by
    clear * - hz0 hz_step hγ_Eε hψ0; induction n with
    | zero => simp [hz0]
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul]
      have hs := (hz_step n t).trans (mul_le_mul_of_nonneg_left (hγ_Eε n _) (hψ0 _))
      linarith [dist_triangle (z (n + 1) t) (z n t) (y t)]
  have hsum_le_Ψ : (∑ r ∈ Finset.range n, ψ (t - dyadicShift r t)) ≤ Ψ := by
    rw [← Finset.sum_image (fun _ _ _ _ h ↦ dyadicShift_injective t (sub_right_injective h))]
    exact hψsum.sum_le_tsum _ (fun _ _ ↦ hψ0 _)
  exact hfin_u.trans
    ((mul_le_mul_of_nonneg_right hsum_le_Ψ (mul_nonneg hE0 hε0)).trans_eq (by ring))

/-! ### 4. Autonomous `(U, U)` and `(A, A)` shadowing (Theorem `t:main`(b)) -/

variable {X : Type*} [MetricSpace X]

private noncomputable def extendSemigroupBlock (G : Set (X → X)) (g_r : X → X)
    (hGsurj : ∀ x : X, ∃ y : X, x ∈ stepSet G y) (u : ℤ → X) (a b : ℤ) : ℤ → X :=
  let rec bwd : ℕ → X | 0 => u a | k + 1 => Classical.choose (hGsurj (bwd k))
  fun t ↦ if t < a then bwd (a - t).toNat else if b < t then g_r^[(t - b).toNat] (u b) else u t

omit [MetricSpace X] in
private lemma extendSemigroupBlock_eq_of_mem {G : Set (X → X)} (g_r : X → X)
    (hGsurj : ∀ x : X, ∃ y : X, x ∈ stepSet G y) (u : ℤ → X) {a b t : ℤ} (ha : a ≤ t) (hb : t ≤ b) :
    extendSemigroupBlock G g_r hGsurj u a b t = u t := by
  simp [extendSemigroupBlock, not_lt.mpr ha, not_lt.mpr hb]

omit [MetricSpace X] in
private lemma extendSemigroupBlock_succ_right {G : Set (X → X)} (g_r : X → X)
    (hGsurj : ∀ x : X, ∃ y : X, x ∈ stepSet G y) (u : ℤ → X) {a b : ℤ} (hab : a ≤ b) :
    extendSemigroupBlock G g_r hGsurj u a b (b + 1) = g_r (u b) := by
  simp [extendSemigroupBlock, show ¬ b + 1 < a by omega]

omit [MetricSpace X] in
private lemma extendSemigroupBlock_step_left {G : Set (X → X)} (g_r : X → X)
    (hGsurj : ∀ x : X, ∃ y : X, x ∈ stepSet G y) (u : ℤ → X) {a b t : ℤ} (hab : a ≤ b)
    (ht : t < a) : extendSemigroupBlock G g_r hGsurj u a b (t + 1) ∈
      stepSet G (extendSemigroupBlock G g_r hGsurj u a b t) := by
  simp only [extendSemigroupBlock, ht, ↓reduceIte,
    show (a - t).toNat = (a - (t + 1)).toNat + 1 by omega]
  by_cases ht1 : t + 1 < a
  · simp only [ht1, ↓reduceIte]; exact Classical.choose_spec (hGsurj _)
  · simp only [show t + 1 = a by omega, lt_irrefl, ↓reduceIte, not_lt.mpr hab, sub_self,
      Int.toNat_zero]; exact Classical.choose_spec (hGsurj _)

omit [MetricSpace X] in
private lemma extendSemigroupBlock_step_right {G : Set (X → X)} {g_r : X → X} (hg_r : g_r ∈ G)
    (hGsurj : ∀ x : X, ∃ y : X, x ∈ stepSet G y) (u : ℤ → X) {a b t : ℤ} (hab : a ≤ b)
    (ht : b ≤ t) : extendSemigroupBlock G g_r hGsurj u a b (t + 1) ∈
      stepSet G (extendSemigroupBlock G g_r hGsurj u a b t) := by
  simp only [extendSemigroupBlock, show ¬ t < a by omega, show ¬ t + 1 < a by omega,
    show b < t + 1 by omega, ↓reduceIte, show (t + 1 - b).toNat = (t - b).toNat + 1 by omega,
    Function.iterate_succ_apply']
  by_cases hbt : b < t
  · simp only [hbt, ↓reduceIte]; exact mem_stepSet_iff.mpr ⟨g_r, hg_r, rfl⟩
  · simp only [show t = b by omega, lt_irrefl, ↓reduceIte, sub_self, Int.toNat_zero,
      Function.iterate_zero, id_eq]; exact mem_stepSet_iff.mpr ⟨g_r, hg_r, rfl⟩

private lemma exists_mem_dist_le_stepGap_add {G : Set (X → X)} (hGne : G.Nonempty) (x y : X)
    {η : ℝ} (hη : 0 < η) : ∃ g ∈ G, dist (g x) y ≤ stepGap G x y + η := by
  by_contra! h; linarith [(le_stepGap_iff hGne).mpr fun g hg ↦ (h g hg).le]

private lemma stepGap_le_add_dist {G : Set (X → X)} (hGne : G.Nonempty) (x y₁ y₂ : X) :
    stepGap G x y₁ ≤ stepGap G x y₂ + dist y₂ y₁ := by
  suffices stepGap G x y₁ - dist y₂ y₁ ≤ stepGap G x y₂ by linarith
  exact (le_stepGap_iff hGne).mpr fun g hg ↦ by
    linarith [stepGap_le_dist hg x y₁, dist_triangle (g x) y₂ y₁]

/-- Block trajectory predicate on dyadic level-`n` intervals `[c_n + m 2^n, c_n + (m + 1) 2^n)`. -/
def IsBlockTrajectory (G : Set (X → X)) (n : ℕ) (u : ℤ → X) : Prop :=
  ∀ m t : ℤ, dyadicOffset n + m * ((2 : ℤ) ^ n) ≤ t →
    t + 1 < dyadicOffset n + (m + 1) * ((2 : ℤ) ^ n) → u (t + 1) ∈ stepSet G (u t)
omit [MetricSpace X] in @[simp, grind =]
lemma isBlockTrajectory_iff {G : Set (X → X)} {n : ℕ} {u : ℤ → X} :
    IsBlockTrajectory G n u ↔ ∀ m t : ℤ, dyadicOffset n + m * ((2 : ℤ) ^ n) ≤ t →
      t + 1 < dyadicOffset n + (m + 1) * ((2 : ℤ) ^ n) → u (t + 1) ∈ stepSet G (u t) := Iff.rfl

private lemma autonomousBlockGluing_perturbationSet {G : Set (X → X)} {g_r : X → X}
    (hg_r : g_r ∈ G) (hGsurj : ∀ x : X, ∃ y : X, x ∈ stepSet G y) (n : ℕ) (u : ℤ → X)
    (hu : IsBlockTrajectory G n u) (m : ℤ)
    (hgap : stepGap G (u (dyadicOffset n + (stepIndex n m + 1) * ((2 : ℤ) ^ n) - 1))
      (u (dyadicOffset n + (stepIndex n m + 1) * ((2 : ℤ) ^ n) - 1 + 1)) ≠ 0) :
    perturbationSet G (extendSemigroupBlock G g_r hGsurj u
      (dyadicOffset n + stepIndex n m * ((2 : ℤ) ^ n))
      (dyadicOffset n + (stepIndex n m + 2) * ((2 : ℤ) ^ n) - 1)) =
      {(dyadicOffset n + (stepIndex n m + 1) * ((2 : ℤ) ^ n) - 1 + 1) - 1} := by
  let k := stepIndex n m; let a := dyadicOffset n + k * ((2 : ℤ) ^ n)
  let b := dyadicOffset n + (k + 2) * ((2 : ℤ) ^ n) - 1
  let s₀ := dyadicOffset n + (k + 1) * ((2 : ℤ) ^ n) - 1
  change perturbationSet G (extendSemigroupBlock G g_r hGsurj u a b) = {(s₀ + 1) - 1}
  have h2n : (1 : ℤ) ≤ (2 : ℤ) ^ n := one_le_pow₀ (by decide)
  have hab : a ≤ b := by dsimp only [a, b]; nlinarith
  rw [add_sub_cancel_right]; ext t; simp only [mem_perturbationSet_iff, mem_singleton_iff]
  refine ⟨fun ht ↦ ?_, ?_⟩
  · by_contra hne
    have hstep : extendSemigroupBlock G g_r hGsurj u a b (t + 1) ∈
        stepSet G (extendSemigroupBlock G g_r hGsurj u a b t) := by
      by_cases hta : t < a
      · exact extendSemigroupBlock_step_left g_r hGsurj u hab hta
      · by_cases htb : t + 1 ≤ b
        · rw [extendSemigroupBlock_eq_of_mem g_r hGsurj u (by omega) (by omega),
            extendSemigroupBlock_eq_of_mem g_r hGsurj u (by omega) htb]
          by_cases hmid : t < s₀
          · exact hu k t (by dsimp only [a] at hta; omega) (by dsimp only [s₀] at hmid; omega)
          · refine hu (k + 1) t (by dsimp only [s₀] at hmid hne; omega) ?_
            have : (k + 1 + 1) * ((2 : ℤ) ^ n) = (k + 2) * ((2 : ℤ) ^ n) := by ring
            dsimp only [b] at htb; omega
        · exact extendSemigroupBlock_step_right hg_r hGsurj u hab (by omega)
    linarith [stepGap_eq_zero_of_mem_stepSet hstep]
  · rintro rfl
    rw [extendSemigroupBlock_eq_of_mem g_r hGsurj u (by dsimp only [a, s₀]; nlinarith)
        (by dsimp only [b, s₀]; nlinarith),
      extendSemigroupBlock_eq_of_mem g_r hGsurj u (by dsimp only [a, s₀]; nlinarith)
        (by dsimp only [b, s₀]; nlinarith)]
    exact lt_of_le_of_ne (stepGap_nonneg _ _ _) (Ne.symm hgap)

private noncomputable def autonomousBlockGluing {G : Set (X → X)} {φ : ℤ → ℝ}
    (hGne : G.Nonempty) (hGsurj : ∀ x : X, ∃ y : X, x ∈ stepSet G y)
    (hA : HasStrongSinglePerturbation G φ) {η : ℝ} (hη : 0 < η)
    (n : ℕ) (u : ℤ → X) (hu : IsBlockTrajectory G n u) (m : ℤ) : ℤ → X :=
  let a := dyadicOffset n + stepIndex n m * ((2 : ℤ) ^ n)
  let b := dyadicOffset n + (stepIndex n m + 2) * ((2 : ℤ) ^ n) - 1
  let s₀ := dyadicOffset n + (stepIndex n m + 1) * ((2 : ℤ) ^ n) - 1
  let hopt := exists_mem_dist_le_stepGap_add hGne (u b) (u (b + 1)) hη
  if hgap : stepGap G (u s₀) (u (s₀ + 1)) = 0 then u
  else Classical.choose ((hasStrongSinglePerturbation_iff.mp hA).2 (s₀ + 1)
    (extendSemigroupBlock G hopt.choose hGsurj u a b)
    (autonomousBlockGluing_perturbationSet hopt.choose_spec.1 hGsurj n u hu m hgap))

private lemma autonomousBlockGluing_spec {G : Set (X → X)} {φ : ℤ → ℝ}
    (hGne : G.Nonempty) (hGsurj : ∀ x : X, ∃ y : X, x ∈ stepSet G y)
    (hGclosed : ∀ x : X, IsClosed (stepSet G x)) (hA : HasStrongSinglePerturbation G φ)
    {η : ℝ} (hη : 0 < η) (n : ℕ) (u : ℤ → X) (hu : IsBlockTrajectory G n u) (m : ℤ) :
    let w := autonomousBlockGluing hGne hGsurj hA hη n u hu m
    let b := dyadicOffset n + (stepIndex n m + 2) * ((2 : ℤ) ^ n) - 1
    let s₀ := dyadicOffset n + (stepIndex n m + 1) * ((2 : ℤ) ^ n) - 1
    (∀ t : ℤ, dyadicOffset (n + 1) + m * ((2 : ℤ) ^ (n + 1)) ≤ t →
      t + 1 < dyadicOffset (n + 1) + (m + 1) * ((2 : ℤ) ^ (n + 1)) →
      w (t + 1) ∈ stepSet G (w t)) ∧
    (∀ t : ℤ, dyadicOffset (n + 1) + m * ((2 : ℤ) ^ (n + 1)) ≤ t →
      t < dyadicOffset (n + 1) + (m + 1) * ((2 : ℤ) ^ (n + 1)) →
      dist (w t) (u t) ≤ φ (t - (s₀ + 1)) * stepGap G (u s₀) (u (s₀ + 1))) ∧
    stepGap G (w b) (u (b + 1)) ≤
      stepGap G (u b) (u (b + 1)) + φ ((2 : ℤ) ^ n) * stepGap G (u s₀) (u (s₀ + 1)) + η := by
  unfold autonomousBlockGluing; dsimp only
  let a := dyadicOffset n + stepIndex n m * ((2 : ℤ) ^ n)
  let b := dyadicOffset n + (stepIndex n m + 2) * ((2 : ℤ) ^ n) - 1
  let s₀ := dyadicOffset n + (stepIndex n m + 1) * ((2 : ℤ) ^ n) - 1
  let hopt := exists_mem_dist_le_stepGap_add hGne (u b) (u (b + 1)) hη
  have ha_eq : dyadicOffset (n + 1) + m * ((2 : ℤ) ^ (n + 1)) = a := dyadicOffset_succ_add_mul n m
  have hb_eq : dyadicOffset (n + 1) + (m + 1) * ((2 : ℤ) ^ (n + 1)) - 1 = b := by
    have := dyadicOffset_succ_add_mul n (m + 1)
    dsimp only [b, stepIndex] at this ⊢; split_ifs at this ⊢ <;> linarith
  split_ifs with hgap
  · refine ⟨fun t hlo hhi ↦ ?_, fun t _ _ ↦ by rw [dist_self, hgap, mul_zero],
        by rw [hgap, mul_zero, add_zero]; linarith⟩
    by_cases ht : t < s₀
    · exact hu (stepIndex n m) t (by linarith) (by dsimp only [s₀] at ht; omega)
    · by_cases hteq : t = s₀
      · subst hteq; exact mem_stepSet_of_stepGap_eq_zero hGne (hGclosed (u s₀)) hgap
      · refine hu (stepIndex n m + 1) t (by dsimp only [s₀] at ht hteq; omega) ?_
        have : (stepIndex n m + 1 + 1) * ((2 : ℤ) ^ n) =
            (stepIndex n m + 2) * ((2 : ℤ) ^ n) := by ring
        dsimp only [b] at hb_eq; omega
  · set hex := (hasStrongSinglePerturbation_iff.mp hA).2 (s₀ + 1)
      (extendSemigroupBlock G hopt.choose hGsurj u a b)
      (autonomousBlockGluing_perturbationSet hopt.choose_spec.1 hGsurj n u hu m hgap)
    set w := Classical.choose hex; rcases Classical.choose_spec hex with ⟨hw_traj, hw_appr⟩
    have h2n : (1 : ℤ) ≤ (2 : ℤ) ^ n := one_le_pow₀ (by decide)
    have hab : a ≤ b := by dsimp only [a, b]; nlinarith
    have hs₀_a : a ≤ s₀ := by dsimp only [a, s₀]; nlinarith
    have hs₀1_b : s₀ + 1 ≤ b := by dsimp only [s₀, b]; nlinarith
    refine ⟨fun t _ _ ↦ isTrajectory_iff.mp hw_traj t, fun t hlo hhi ↦ ?_, ?_⟩
    · have h1 := approximatesStrongly_iff.mp hw_appr t
      rwa [show s₀ + 1 - 1 = s₀ by ring,
        extendSemigroupBlock_eq_of_mem hopt.choose hGsurj u (by linarith) (by omega),
        extendSemigroupBlock_eq_of_mem hopt.choose hGsurj u hs₀_a (by omega),
        extendSemigroupBlock_eq_of_mem hopt.choose hGsurj u (by omega) hs₀1_b] at h1
    · rcases mem_stepSet_iff.mp (isTrajectory_iff.mp hw_traj b) with ⟨g', hg', hgw⟩
      have hstep_wb := stepGap_le_dist hg' (w b) (u (b + 1))
      have hb1 := approximatesStrongly_iff.mp hw_appr (b + 1)
      rw [show s₀ + 1 - 1 = s₀ by ring, extendSemigroupBlock_succ_right hopt.choose hGsurj u hab,
        extendSemigroupBlock_eq_of_mem hopt.choose hGsurj u hs₀_a (by omega),
        extendSemigroupBlock_eq_of_mem hopt.choose hGsurj u (by omega) hs₀1_b,
        show b + 1 - (s₀ + 1) = (2 : ℤ) ^ n by dsimp only [b, s₀]; ring, ← hgw] at hb1
      change stepGap G (w b) (u (b + 1)) ≤ stepGap G (u b) (u (b + 1)) +
        φ ((2 : ℤ) ^ n) * stepGap G (u s₀) (u (s₀ + 1)) + η
      linarith [dist_triangle (g' (w b)) (hopt.choose (u b)) (u (b + 1)), hopt.choose_spec.2]

/-- General dyadic gluing core for Theorem `t:main`(b), parameterized by the limit-passage step
from dyadic block trajectories `z n` to a global trajectory `x`. -/
theorem hasShadowingProp_uniform_and_average_core [CompleteSpace X]
    {G : Set (X → X)} {φ : ℤ → ℝ} (hGne : G.Nonempty) (hGsurj : ∀ x : X, ∃ y : X, x ∈ stepSet G y)
    (hGclosed : ∀ x : X, IsClosed (stepSet G x))
    (hA : HasStrongSinglePerturbation G φ) (hφsum : Summable φ)
    (hlim : ∀ (z : ℕ → ℤ → X) (x : ℤ → X), (∀ n, IsBlockTrajectory G n (z n)) →
      (∀ n t, φ (t - dyadicShift n t) = 0 → z (n + 1) t = z n t) →
      (∀ t : ℤ, Tendsto (fun n : ℕ ↦ z n t) atTop (nhds (x t))) → IsTrajectory G x) :
    HasShadowingProp G .uniform .uniform ∧ HasShadowingProp G .average .average := by
  have hφ0 : ∀ k, 0 ≤ φ k := (hasStrongSinglePerturbation_iff.mp hA).1
  let ψ : ℤ → ℝ := fun k ↦ symmRate φ k + symmRate φ (k + 1)
  have hψ0 : ∀ k, 0 ≤ ψ k := fun k ↦ add_nonneg (symmRate_nonneg hφ0 k) (symmRate_nonneg hφ0 _)
  have hψsum : Summable ψ := (summable_symmRate hφ0 hφsum).add
    ((summable_symmRate hφ0 hφsum).comp_injective (add_left_injective 1))
  have hφ_le_ψ : ∀ k, φ k ≤ ψ k := fun k ↦
    (le_symmRate φ k).trans (le_add_of_nonneg_right (symmRate_nonneg hφ0 (k + 1)))
  have hφ2n_le_ψ : ∀ n : ℕ, φ ((2 : ℤ) ^ n) ≤ ψ ((2 : ℤ) ^ n - 1) := fun n ↦ by
    dsimp only [ψ]; rw [sub_add_cancel]
    exact (le_symmRate φ _).trans (le_add_of_nonneg_left (symmRate_nonneg hφ0 _))
  set Ψ := ∑' k : ℤ, ψ k; set E := Real.exp Ψ
  have hΨ0 : 0 ≤ Ψ := tsum_nonneg hψ0; have hE0 : 0 ≤ E := Real.exp_nonneg _
  have hbuild : ∀ (y : ℤ → X) {ε : ℝ}, 0 < ε → ∃ (z : ℕ → ℤ → X) (γ : ℕ → ℤ → ℝ),
      z 0 = y ∧ (∀ n, IsBlockTrajectory G n (z n)) ∧
      (∀ m, γ 0 m = stepGap G (y m) (y (m + 1)) + ε / 2) ∧ (∀ n m, 0 ≤ γ n m) ∧
      (∀ n m, γ (n + 1) m ≤ γ n (stepIndex n m + 1) + ψ ((2 : ℤ) ^ n - 1) * γ n (stepIndex n m) +
        ψ (-((2 : ℤ) ^ n)) * γ n (stepIndex n m + 2)) ∧
      (∀ n t, dist (z (n + 1) t) (z n t) ≤ ψ (t - dyadicShift n t) *
        γ n (stepIndex n ((t - dyadicOffset (n + 1)) / ((2 : ℤ) ^ (n + 1))))) ∧
      (∀ n t, φ (t - dyadicShift n t) = 0 → z (n + 1) t = z n t) := by
    intro y ε hε; have hη : ∀ n : ℕ, 0 < ε / ((2 : ℝ) ^ (n + 2)) := fun _ ↦ by positivity
    let pair : ∀ n : ℕ, Σ' u : ℤ → X, IsBlockTrajectory G n u :=
      Nat.rec (motive := fun n ↦ Σ' u : ℤ → X, IsBlockTrajectory G n u)
        ⟨y, fun m t hlo hhi ↦ by simp only [pow_zero, mul_one] at hlo hhi; omega⟩
        fun n ih ↦ ⟨fun t ↦ autonomousBlockGluing hGne hGsurj hA (hη n) n ih.1 ih.2
            ((t - dyadicOffset (n + 1)) / ((2 : ℤ) ^ (n + 1))) t,
          fun m t hlo hhi ↦ by
            simp only [Nat.succ_eq_add_one] at hlo hhi ⊢
            have hd : (0 : ℤ) < (2 : ℤ) ^ (n + 1) := by positivity
            rw [(int_ediv_eq_iff (m := m) hd).mpr ⟨by linarith, by linarith⟩,
              (int_ediv_eq_iff (m := m) hd).mpr ⟨by linarith, by linarith⟩]
            exact (autonomousBlockGluing_spec hGne hGsurj hGclosed hA (hη n) n ih.1 ih.2 m).1
              t hlo hhi⟩
    let z : ℕ → ℤ → X := fun n ↦ (pair n).1
    let raw : ℕ → ℤ → ℝ := fun n m ↦ stepGap G (z n (dyadicOffset n + (m + 1) * ((2 : ℤ) ^ n) - 1))
      (z n (dyadicOffset n + (m + 1) * ((2 : ℤ) ^ n)))
    let γ : ℕ → ℤ → ℝ := fun n m ↦ raw n m + ε / ((2 : ℝ) ^ (n + 1))
    have hraw0 : ∀ n m, 0 ≤ raw n m := fun _ _ ↦ stepGap_nonneg _ _ _
    have hraw_le_γ : ∀ n m, raw n m ≤ γ n m := fun _ _ ↦ le_add_of_nonneg_right (by positivity)
    have hz_step_phi : ∀ n t, dist (z (n + 1) t) (z n t) ≤ φ (t - dyadicShift n t) *
        raw n (stepIndex n ((t - dyadicOffset (n + 1)) / ((2 : ℤ) ^ (n + 1)))) := by
      intro n t; let q := (t - dyadicOffset (n + 1)) / ((2 : ℤ) ^ (n + 1))
      obtain ⟨hlo, hhi⟩ := (int_ediv_eq_iff
        (by positivity : (0 : ℤ) < (2 : ℤ) ^ (n + 1))).mp (rfl : q = _)
      have hspec := (autonomousBlockGluing_spec hGne hGsurj hGclosed hA (hη n) n (pair n).1
        (pair n).2 q).2.1 t (by linarith) (by linarith)
      rw [show t - (dyadicOffset n + (stepIndex n q + 1) * ((2 : ℤ) ^ n) - 1 + 1) =
        t - dyadicShift n t by rw [sub_add_cancel, dyadicShift_eq_of_div (rfl : q = _)],
        sub_add_cancel] at hspec; exact hspec
    refine ⟨z, γ, rfl, fun n ↦ (pair n).2, fun m ↦ by simp [γ, raw, z, pair, dyadicOffset],
      fun n m ↦ add_nonneg (hraw0 n m) (by positivity), ?_,
      fun n t ↦ (hz_step_phi n t).trans
        (mul_le_mul (hφ_le_ψ _) (hraw_le_γ _ _) (hraw0 _ _) (hψ0 _)),
      fun n t h0 ↦ dist_le_zero.mp ((hz_step_phi n t).trans_eq (by rw [h0, zero_mul]))⟩
    intro n m; let t := dyadicOffset (n + 1) + (m + 1) * ((2 : ℤ) ^ (n + 1)) - 1
    have hd : (0 : ℤ) < (2 : ℤ) ^ (n + 1) := by positivity
    have hdiv1 : (t - dyadicOffset (n + 1)) / ((2 : ℤ) ^ (n + 1)) = m := by
      rw [int_ediv_eq_iff hd]; dsimp only [t]; constructor <;> nlinarith
    have hdiv2 : (t + 1 - dyadicOffset (n + 1)) / ((2 : ℤ) ^ (n + 1)) = m + 1 := by
      rw [int_ediv_eq_iff hd]; dsimp only [t]; constructor <;> nlinarith
    have hsucc : dyadicOffset (n + 1) + (m + 1) * ((2 : ℤ) ^ (n + 1)) =
        dyadicOffset n + (stepIndex n m + 2) * ((2 : ℤ) ^ n) := by
      rw [dyadicOffset_succ_add_mul]; dsimp only [stepIndex]; split_ifs <;> ring
    have hstep_succ : stepIndex n (m + 1) = stepIndex n m + 2 := by
      by_cases hn : Even n <;> simp [stepIndex, hn] <;> ring
    have hoff2 : (t + 1) - dyadicShift n (t + 1) = -((2 : ℤ) ^ n) := by
      rw [dyadicShift_eq_of_div hdiv2, hstep_succ]; dsimp only [t]; linarith
    have hs2 := hz_step_phi n (t + 1); rw [hdiv2, hoff2, dist_comm, hstep_succ] at hs2
    have hb_eq : dyadicOffset n + (stepIndex n m + 2) * ((2 : ℤ) ^ n) - 1 = t := by linarith
    have hb1_eq : dyadicOffset n + (stepIndex n m + 2) * ((2 : ℤ) ^ n) - 1 + 1 = t + 1 := by
      linarith
    have hzt : z (n + 1) t = autonomousBlockGluing hGne hGsurj hA (hη n) n (pair n).1
        (pair n).2 m t := by dsimp only [z, pair]; rw [hdiv1]
    have hright : stepGap G (z (n + 1) t) (z n (t + 1)) ≤ stepGap G (z n t) (z n (t + 1)) +
        φ ((2 : ℤ) ^ n) * raw n (stepIndex n m) + ε / ((2 : ℝ) ^ (n + 2)) := by
      have hr := (autonomousBlockGluing_spec hGne hGsurj hGclosed hA (hη n) n (pair n).1
        (pair n).2 m).2.2
      change stepGap G (autonomousBlockGluing hGne hGsurj hA (hη n) n (pair n).1 (pair n).2 m _)
        (z n _) ≤ stepGap G (z n _) (z n _) + φ ((2 : ℤ) ^ n) * stepGap G (z n _) (z n _) + _ at hr
      rwa [hb1_eq, hb_eq, ← hzt, show dyadicOffset n + (stepIndex n m + 1) * ((2 : ℤ) ^ n) - 1 + 1 =
        dyadicOffset n + (stepIndex n m + 1) * ((2 : ℤ) ^ n) by ring] at hr
    have hraw_rec : raw (n + 1) m ≤ raw n (stepIndex n m + 1) +
        φ ((2 : ℤ) ^ n) * raw n (stepIndex n m) + ε / ((2 : ℝ) ^ (n + 2)) +
        φ (-((2 : ℤ) ^ n)) * raw n (stepIndex n m + 2) := by
      have h1 : raw (n + 1) m = stepGap G (z (n + 1) t) (z (n + 1) (t + 1)) := by
        dsimp only [raw, t]; rw [sub_add_cancel]
      have h2 := stepGap_le_add_dist hGne (z (n + 1) t) (z (n + 1) (t + 1)) (z n (t + 1))
      have h3 : raw n (stepIndex n m + 1) = stepGap G (z n t) (z n (t + 1)) := by
        dsimp only [raw]; rw [show stepIndex n m + 1 + 1 = stepIndex n m + 2 by ring, hb_eq,
          ← hsucc]; dsimp only [t]; rw [sub_add_cancel]
      linarith
    have hpow_half : ε / ((2 : ℝ) ^ (n + 2)) + ε / ((2 : ℝ) ^ (n + 2)) =
        ε / ((2 : ℝ) ^ (n + 1)) := by rw [pow_succ _ (n + 1)]; ring
    have hm1 := mul_le_mul (hφ2n_le_ψ n) (hraw_le_γ n (stepIndex n m)) (hraw0 _ _) (hψ0 _)
    have hm2 := mul_le_mul (hφ_le_ψ (-((2 : ℤ) ^ n))) (hraw_le_γ n (stepIndex n m + 2))
      (hraw0 _ _) (hψ0 _)
    dsimp only [γ]; linarith
  have hbound_δ : ∀ δ > 0, Ψ * E * (2 * (δ / (2 * (Ψ * E + 1)))) ≤ δ := fun δ hδ ↦ by
    rw [← mul_assoc, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [mul_nonneg hΨ0 hE0]
  refine ⟨?_, ?_⟩
  · rw [hasShadowingProp_iff]; intro δ hδ; let ε := δ / (2 * (Ψ * E + 1))
    have hε : 0 < ε := by positivity
    refine ⟨ε, hε, fun y hy ↦ ?_⟩; rw [isPseudoTrajectory_uniform_iff] at hy
    obtain ⟨z, γ, hz0, hblk, hγ0_eq, hγ0, hγ_rec, hz_step, hz_eq⟩ := hbuild y hε
    have hγ_bdd : ∀ m, γ 0 m ≤ 2 * ε := fun m ↦ by rw [hγ0_eq]; linarith [hy m]
    obtain ⟨x, hx_lim, hunif, _⟩ := exists_dyadic_limit_shadowing (γ := γ) hψ0 hψsum
      (by positivity : 0 ≤ 2 * ε) hz0 hγ0 hγ_bdd hγ_rec hz_step
    exact ⟨x, hlim z x hblk hz_eq hx_lim, shadows_uniform_iff.mpr fun t ↦
      (shadows_uniform_iff.mp (hunif (2 * ε) hγ_bdd) t).trans (hbound_δ δ hδ)⟩
  · rw [hasShadowingProp_iff]; intro δ hδ; let ε := δ / (2 * (Ψ * E + 1))
    have hε : 0 < ε := by positivity
    refine ⟨ε, hε, fun y hy ↦ ?_⟩; rw [isPseudoTrajectory_average_iff] at hy
    rcases hasBoundedGaps_iff.mp hy.1 with ⟨B, hB0, hB⟩
    obtain ⟨z, γ, hz0, hblk, hγ0_eq, hγ0, hγ_rec, hz_step, hz_eq⟩ := hbuild y hε
    have hγ_bdd : ∀ m, γ 0 m ≤ B + ε / 2 := fun m ↦ by rw [hγ0_eq]; linarith [hB m]
    obtain ⟨x, hx_lim, _, havg⟩ := exists_dyadic_limit_shadowing (γ := γ) hψ0 hψsum
      (by positivity : 0 ≤ B + ε / 2) hz0 hγ0 hγ_bdd hγ_rec hz_step
    have hces : HasCesaroLimsupLe (γ 0) (2 * ε) := by
      rw [funext hγ0_eq]
      exact (hy.2.add (fun m ↦ stepGap_nonneg G (y m) (y (m + 1))) (fun _ ↦ by positivity)
        (hasCesaroLimsupLe_of_forall_le (fun _ ↦ by positivity) fun _ ↦ le_rfl)).mono_right
        (by linarith)
    exact ⟨x, hlim z x hblk hz_eq hx_lim, shadows_average_iff.mpr
      ((shadows_average_iff.mp (havg (2 * ε) hces)).mono_right (hbound_δ δ hδ))⟩

/-- If `G` is finite and consists of continuous self-maps, its step relation
`{(x, y) | y ∈ stepSet G x}` is closed in `X × X`. -/
theorem isClosed_stepRel_of_finite_continuous {G : Set (X → X)} (hGfin : G.Finite)
    (hGcont : ∀ g ∈ G, Continuous g) : IsClosed {p : X × X | p.2 ∈ stepSet G p.1} := by
  have heq : {p : X × X | p.2 ∈ stepSet G p.1} = ⋃ g ∈ G, {p : X × X | p.2 = g p.1} := by
    ext p; simp [mem_stepSet_iff, eq_comm]
  rw [heq]
  exact hGfin.isClosed_biUnion fun g hg ↦ isClosed_eq continuous_snd ((hGcont g hg).comp
    continuous_fst)

/-- Theorem `t:main`(b): strong single-perturbation approximation with summable `φ` on a
complete metric space implies both `(U, U)`-shadowing and `(A, A)`-shadowing for any nonempty
surjective collection `G` with closed step relation `{(x, y) | y ∈ stepSet G x}` (with no
Lipschitz or continuity assumptions on `G`). -/
theorem HasStrongSinglePerturbation.hasShadowingProp_uniform_and_average [CompleteSpace X]
    {G : Set (X → X)} {φ : ℤ → ℝ} (hGne : G.Nonempty) (hGsurj : ∀ x : X, ∃ y : X, x ∈ stepSet G y)
    (hGrel : IsClosed {p : X × X | p.2 ∈ stepSet G p.1})
    (hA : HasStrongSinglePerturbation G φ) (hφsum : Summable φ) :
    HasShadowingProp G .uniform .uniform ∧ HasShadowingProp G .average .average :=
  hasShadowingProp_uniform_and_average_core hGne hGsurj
    (fun x ↦ hGrel.preimage (continuous_const.prodMk continuous_id)) hA hφsum
    fun z x hblk _ hx_lim ↦ isTrajectory_iff.mpr fun t ↦
      hGrel.mem_of_tendsto ((hx_lim t).prodMk_nhds (hx_lim (t + 1)))
        ((eventually_ge_atTop (t.natAbs + 4)).mono fun n hn ↦ hblk n 0 t
          (by simpa using (dyadicOffset_covers n t hn).1)
          (by simpa using (dyadicOffset_covers n t hn).2))

/-- Strong single-perturbation approximation with summable `φ` implies `(U, U)`-shadowing. -/
theorem HasStrongSinglePerturbation.hasShadowingProp_uniform [CompleteSpace X] {G : Set (X → X)}
    {φ : ℤ → ℝ} (hGne : G.Nonempty) (hGsurj : ∀ x : X, ∃ y : X, x ∈ stepSet G y)
    (hGrel : IsClosed {p : X × X | p.2 ∈ stepSet G p.1}) (hA : HasStrongSinglePerturbation G φ)
    (hφsum : Summable φ) : HasShadowingProp G .uniform .uniform :=
  (hA.hasShadowingProp_uniform_and_average hGne hGsurj hGrel hφsum).1

/-- Strong single-perturbation approximation with summable `φ` implies `(A, A)`-shadowing. -/
theorem HasStrongSinglePerturbation.hasShadowingProp_average [CompleteSpace X] {G : Set (X → X)}
    {φ : ℤ → ℝ} (hGne : G.Nonempty) (hGsurj : ∀ x : X, ∃ y : X, x ∈ stepSet G y)
    (hGrel : IsClosed {p : X × X | p.2 ∈ stepSet G p.1}) (hA : HasStrongSinglePerturbation G φ)
    (hφsum : Summable φ) : HasShadowingProp G .average .average :=
  (hA.hasShadowingProp_uniform_and_average hGne hGsurj hGrel hφsum).2

/-- Disjunctive form of Theorem `t:main`(b) matching `G ∈ 𝒮(U, U) ∪ 𝒮(A, A)`. -/
theorem HasStrongSinglePerturbation.hasShadowingProp_uniform_or_average [CompleteSpace X]
    {G : Set (X → X)} {φ : ℤ → ℝ} (hGne : G.Nonempty) (hGsurj : ∀ x : X, ∃ y : X, x ∈ stepSet G y)
    (hGrel : IsClosed {p : X × X | p.2 ∈ stepSet G p.1}) (hA : HasStrongSinglePerturbation G φ)
    (hφsum : Summable φ) :
    HasShadowingProp G .uniform .uniform ∨ HasShadowingProp G .average .average :=
  Or.inl (hA.hasShadowingProp_uniform hGne hGsurj hGrel hφsum)

/-- Pointwise stabilization of dyadic approximants when `φ` has finite support. -/
lemma eventually_eq_of_finiteSupport_dyadicShift {φ : ℤ → ℝ} {z : ℕ → ℤ → X} {x : ℤ → X}
    (hφfin : (Function.support φ).Finite)
    (hz_eq : ∀ n t, φ (t - dyadicShift n t) = 0 → z (n + 1) t = z n t)
    (hx_lim : ∀ t : ℤ, Tendsto (fun n : ℕ ↦ z n t) atTop (nhds (x t))) (t : ℤ) :
    ∀ᶠ n : ℕ in atTop, z n t = x t := by
  obtain ⟨N, hN⟩ := (hφfin.preimage (f := fun n : ℕ ↦ t - dyadicShift n t) fun n₁ _ n₂ _ h ↦
    dyadicShift_injective t (sub_right_injective h)).bddAbove
  have hstab : ∀ n ≥ N + 1, z n t = z (N + 1) t := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      refine (hz_eq k t ?_).trans ih
      by_contra hne; exact absurd
        (hN (show k ∈ (fun n ↦ t - dyadicShift n t) ⁻¹' Function.support φ from hne)) (by omega)
  have hxt : x t = z (N + 1) t := tendsto_nhds_unique (hx_lim t)
    (tendsto_const_nhds.congr' ((eventually_ge_atTop (N + 1)).mono fun n hn ↦ (hstab n hn).symm))
  exact (eventually_ge_atTop (N + 1)).mono fun n hn ↦ (hstab n hn).trans hxt.symm

end Papers.arxiv_2501_00834
