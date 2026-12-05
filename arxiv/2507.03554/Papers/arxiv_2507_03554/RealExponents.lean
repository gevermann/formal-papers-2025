module
/- Source paper attribution (adapted work):
   Title: "On the weak uniform Diophantine exponent of a real number"
     (Russian original: "О слабой равномерной диофантовой экспоненте вещественного числа")
   Author: Oleg N. German (О. Н. Герман)
   Copyright © 2025 Oleg N. German
   Source: https://arxiv.org/abs/2507.03554 (arXiv:2507.03554v1, submitted 2025-07-04)
   License: Creative Commons Attribution 4.0 International (CC BY 4.0)
   License URL: https://creativecommons.org/licenses/by/4.0/
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer of warranties: Provided without warranties of any kind (see CC BY 4.0, Section 5).
   Adaptation notice: Adapted into an AI-generated Lean 4 formalization from the source preprint;
     no endorsement by the original author or licensor is implied. -/

public import Papers.arxiv_2507_03554.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import PaperLib.NumberTheory.DiophantineApproximation.BestApproximation.Lagrange
import TauCeti.NumberTheory.DiophantineApproximation.Dirichlet

/-!
# Properties of Diophantine Exponents of Real Numbers (`arXiv:2507.03554v1`, §§1–2, §4.1)

This module establishes the foundational inequalities, symmetries, rational evaluations, and
continued-fraction characterizations of the Diophantine exponents $\omega(\theta)$,
$\hat\omega(\theta)$, and $\hat{\hat\omega}(\theta)$ from Sections 1, 2, and 4.1 of
`arXiv:2507.03554v1`:

- `EReal` supremum comparison and affine-rescaling lemmas (`erealSup_eq_of_forall_lt`,
  `erealSup_eq_top_of_univ`).
- Rational evaluations $\omega(\theta) = \hat{\hat\omega}(\theta) = \hat\omega(\theta) = \infty$ for
  $\theta \in \mathbb{Q}$ (`regularDiophantineExponent_of_rat`,
  `weakUniformDiophantineExponent_of_rat`, `uniformDiophantineExponent_of_rat`).
- Fundamental chain $\omega(\theta) \ge \hat{\hat\omega}(\theta) \ge \hat\omega(\theta) \ge 1$
  (`one_le_uniformDiophantineExponent`, `uniformDiophantineExponent_le_weakUniform`,
  `weakUniformDiophantineExponent_le_regular`), proved via Dirichlet's approximation theorem.
- Degeneracy $\hat\omega(\theta) = 1$ for every irrational $\theta \in \mathbb{R}$
  (`uniformDiophantineExponent_eq_one_of_irrational`, `weak_exp_real_number.tex:L177-181`).
- Integer-shift and sign invariances (`weakUniformDiophantineExponent_add_intCast`,
  `weakUniformDiophantineExponent_neg`, `regularDiophantineExponent_add_intCast`,
  `regularDiophantineExponent_neg`).
- Section 4.1 bridge to `TauCeti.irrationalityExponent` and Equation (3):
  $\omega(\theta) = 1 + \limsup_{k \to +\infty} \frac{\ln a_{k+1}}{\ln q_k}$ for irrational
  $\theta$, and $\omega(\theta) = 1$ when $\theta$ has bounded partial quotients.
-/

@[expose] public section

namespace Papers.arxiv_2507_03554

open Filter Topology
open scoped ENNReal

/-! ### `EReal` supremum and integer helpers -/

theorem cast_natAbs_eq_abs (x : ℤ) : (x.natAbs : ℝ) = |(x : ℝ)| := by
  cases x with
  | ofNat n => simp
  | negSucc n =>
    simp only [Int.natAbs_negSucc, Nat.succ_eq_add_one, Int.cast_negSucc, Nat.cast_add,
      Nat.cast_one, abs_neg]
    exact (abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)).symm

private theorem mul_abs_sub_div {d a n : ℝ} (hd : 0 < d) : d * |a - n / d| = |d * a - n| := by
  calc d * |a - n / d| = |d| * |a - n / d| := by rw [abs_of_pos hd]
    _ = |d * (a - n / d)| := (abs_mul _ _).symm
    _ = |d * a - n| := by rw [mul_sub, mul_div_cancel₀ _ hd.ne']

theorem int_eq_zero_of_abs_cast_lt_one {y : ℤ} (hy : |(y : ℝ)| < 1) : y = 0 := by
  have hy_int : |y| < 1 := by exact_mod_cast hy
  rcases abs_lt.mp hy_int with ⟨h1, h2⟩
  omega

theorem prod_int_ne_zero_of_fst {x y : ℤ} (hx : x ≠ 0) : (x, y) ≠ (0 : ℤ × ℤ) := by
  intro h0
  exact hx (by simpa using congr_arg Prod.fst h0)

theorem le_erealSup_of_mem {S : Set ℝ} {γ : ℝ} (hγ : γ ∈ S) :
    (γ : EReal) ≤ sSup ((fun x : ℝ ↦ (x : EReal)) '' S) :=
  le_sSup ⟨γ, hγ, rfl⟩

theorem erealSup_le {S : Set ℝ} {b : EReal} (hb : ∀ γ ∈ S, (γ : EReal) ≤ b) :
    sSup ((fun x : ℝ ↦ (x : EReal)) '' S) ≤ b := by
  refine sSup_le ?_
  rintro _ ⟨γ, hγ, rfl⟩
  exact hb γ hγ

theorem erealSup_mono {S₁ S₂ : Set ℝ} (h : S₁ ⊆ S₂) :
    sSup ((fun x : ℝ ↦ (x : EReal)) '' S₁) ≤ sSup ((fun x : ℝ ↦ (x : EReal)) '' S₂) :=
  erealSup_le fun _ hγ ↦ le_erealSup_of_mem (h hγ)

theorem erealSup_le_of_forall_lt {S₁ S₂ : Set ℝ}
    (h : ∀ γ ∈ S₁, ∀ γ' < γ, γ' ∈ S₂) :
    sSup ((fun x : ℝ ↦ (x : EReal)) '' S₁) ≤ sSup ((fun x : ℝ ↦ (x : EReal)) '' S₂) := by
  refine erealSup_le fun γ hγ ↦ ?_
  by_contra! hlt
  induction hsup : sSup ((fun x : ℝ ↦ (x : EReal)) '' S₂) using EReal.rec with
  | bot =>
    have hmem : γ - 1 ∈ S₂ := h γ hγ (γ - 1) (by linarith)
    have hle : ((γ - 1 : ℝ) : EReal) ≤ ⊥ := hsup ▸ le_erealSup_of_mem hmem
    exact not_le_of_gt (EReal.bot_lt_coe (γ - 1)) hle
  | coe r =>
    rw [hsup] at hlt
    have hr : r < γ := EReal.coe_lt_coe_iff.mp hlt
    have hmem : (r + γ) / 2 ∈ S₂ := h γ hγ ((r + γ) / 2) (by linarith)
    have hle : (((r + γ) / 2 : ℝ) : EReal) ≤ (r : EReal) := hsup ▸ le_erealSup_of_mem hmem
    have hr2 : (r + γ) / 2 ≤ r := EReal.coe_le_coe_iff.mp hle
    linarith
  | top =>
    rw [hsup] at hlt
    exact not_top_lt hlt

theorem erealSup_eq_of_forall_lt {S₁ S₂ : Set ℝ}
    (h12 : ∀ γ ∈ S₁, ∀ γ' < γ, γ' ∈ S₂) (h21 : ∀ γ ∈ S₂, ∀ γ' < γ, γ' ∈ S₁) :
    sSup ((fun x : ℝ ↦ (x : EReal)) '' S₁) = sSup ((fun x : ℝ ↦ (x : EReal)) '' S₂) :=
  le_antisymm (erealSup_le_of_forall_lt h12) (erealSup_le_of_forall_lt h21)

theorem erealSup_eq_top_of_unbounded {S : Set ℝ} (h : ∀ R : ℝ, ∃ γ ∈ S, R ≤ γ) :
    sSup ((fun x : ℝ ↦ (x : EReal)) '' S) = ⊤ := by
  rw [eq_top_iff]
  by_contra! hlt
  induction hsup : sSup ((fun x : ℝ ↦ (x : EReal)) '' S) using EReal.rec with
  | bot =>
    obtain ⟨γ, hγ, -⟩ := h 0
    have hle : (γ : EReal) ≤ ⊥ := hsup ▸ le_erealSup_of_mem hγ
    exact not_le_of_gt (EReal.bot_lt_coe γ) hle
  | coe r =>
    obtain ⟨γ, hγ, hrγ⟩ := h (r + 1)
    have hle : (γ : EReal) ≤ (r : EReal) := hsup ▸ le_erealSup_of_mem hγ
    have hγr : γ ≤ r := EReal.coe_le_coe_iff.mp hle
    linarith
  | top =>
    rw [hsup] at hlt
    exact lt_irrefl ⊤ hlt

theorem erealSup_eq_top_of_univ {S : Set ℝ} (h : ∀ γ : ℝ, γ ∈ S) :
    sSup ((fun x : ℝ ↦ (x : EReal)) '' S) = ⊤ :=
  erealSup_eq_top_of_unbounded fun R ↦ ⟨R, h R, le_rfl⟩

/-! ### Rational evaluations (`weak_exp_real_number.tex:L177, L201, L210`) -/

/-- If $\theta \in \mathbb{Q}$, then $\hat\omega(\theta) = \infty$. -/
theorem uniformDiophantineExponent_of_rat {θ : ℝ} (hθ : ∃ r : ℚ, (r : ℝ) = θ) :
    uniformDiophantineExponent θ = ⊤ := by
  obtain ⟨r, rfl⟩ := hθ
  apply erealSup_eq_top_of_univ
  intro γ
  rw [Set.mem_ofPred, eventually_atTop]
  refine ⟨max (r.den : ℝ) 1, fun t ht ↦ ?_⟩
  have hden_pos : 0 < r.den := r.pos
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) ht)
  refine ⟨((r.den : ℤ), r.num), prod_int_ne_zero_of_fst (Int.natCast_ne_zero.mpr r.den_nz), ?_, ?_⟩
  · rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r.den)]
    exact le_trans (le_max_left _ _) ht
  · rw [Int.cast_natCast]
    have hzero' : (r : ℝ) * (r.den : ℝ) - (r.num : ℝ) = 0 := by
      have hden_ne : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
      rw [Rat.cast_def, div_mul_cancel₀ _ hden_ne, sub_self]
    rw [hzero', abs_zero]
    exact Real.rpow_nonneg ht_pos.le _

/-- **Theorem 1 (rational part)** (`\label{t:spectrum_of_the_weak_for_a_real_number}`,
`weak_exp_real_number.tex:L201, L210`): if $\theta \in \mathbb{Q}$, then
$\hat{\hat\omega}(\theta) = \infty$. -/
theorem weakUniformDiophantineExponent_of_rat {θ : ℝ} (hθ : ∃ r : ℚ, (r : ℝ) = θ) :
    weakUniformDiophantineExponent θ = ⊤ := by
  obtain ⟨r, rfl⟩ := hθ
  apply erealSup_eq_top_of_univ
  intro γ
  rw [Set.mem_ofPred, eventually_atTop]
  refine ⟨max (r.den : ℝ) 1, fun t ht ↦ ?_⟩
  have hden_pos : 1 ≤ r.den := r.pos
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) ht)
  refine ⟨r.num, (r.den : ℤ), ?_, ?_, ?_⟩
  · exact_mod_cast hden_pos
  · simpa using le_trans (le_max_left _ _) ht
  · have hzero : ((r.den : ℤ) : ℝ) * (r : ℝ) - (r.num : ℝ) = 0 := by
      have hden_ne : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Int.cast_natCast, Rat.cast_def, mul_div_cancel₀ _ hden_ne, sub_self]
    rw [hzero, abs_zero, mul_zero]
    exact Real.rpow_nonneg ht_pos.le _

/-- If $\theta \in \mathbb{Q}$, then $\omega(\theta) = \infty$. -/
theorem regularDiophantineExponent_of_rat {θ : ℝ} (hθ : ∃ r : ℚ, (r : ℝ) = θ) :
    regularDiophantineExponent θ = ⊤ := by
  obtain ⟨r, rfl⟩ := hθ
  apply erealSup_eq_top_of_univ
  intro γ
  rw [Set.mem_ofPred, frequently_atTop]
  intro T
  let t := max T (max (r.den : ℝ) 1)
  have ht_pos : 0 < t :=
    lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right T _))
  refine ⟨t, le_max_left _ _, ((r.den : ℤ), r.num),
    prod_int_ne_zero_of_fst (Int.natCast_ne_zero.mpr r.den_nz), ?_, ?_⟩
  · rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r.den)]
    exact le_trans (le_max_left _ _) (le_max_right T _)
  · have hzero : (r : ℝ) * (r.den : ℝ) - (r.num : ℝ) = 0 := by
      have hden_ne : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
      rw [Rat.cast_def, div_mul_cancel₀ _ hden_ne, sub_self]
    rw [Int.cast_natCast, hzero, abs_zero]
    exact Real.rpow_nonneg ht_pos.le _

/-! ### Dirichlet lower bounds and comparison chain (`weak_exp_real_number.tex:L175, L203-205`) -/

/-- Dirichlet's approximation theorem yields `HasDirichletApproxAt θ 1 t` and
`HasWeakUniformRealApproxAt θ 1 t` for every $t \ge 1$. -/
theorem dirichlet_approx_at_one (θ : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    HasDirichletApproxAt θ 1 t ∧ HasWeakUniformRealApproxAt θ 1 t := by
  let n : ℕ := ⌊t⌋₊
  have hn_pos : 0 < n := Nat.floor_pos.mpr ht
  have hn_le : (n : ℝ) ≤ t := Nat.floor_le (by linarith)
  have ht_lt : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
  obtain ⟨j, k, hk_pos, hk_le, herr⟩ := Real.exists_int_int_abs_mul_sub_le θ hn_pos
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
  have hkt : (k : ℝ) ≤ t := le_trans (by exact_mod_cast hk_le) hn_le
  have herr_t : |θ * (k : ℝ) - (j : ℝ)| ≤ t ^ (-(1 : ℝ)) := by
    rw [Real.rpow_neg_one, ← one_div, mul_comm]
    refine le_trans herr ?_
    exact one_div_le_one_div_of_le (by positivity) ht_lt.le
  constructor
  · refine ⟨(k, j), prod_int_ne_zero_of_fst (by omega), ?_, herr_t⟩
    rwa [abs_of_pos (by linarith)]
  · refine ⟨j, k, hk1, hkt, ?_⟩
    rw [sub_self, Real.rpow_zero]
    have hle1 : (k : ℝ) * |(k : ℝ) * θ - (j : ℝ)| ≤ (k : ℝ) * (1 / ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left herr (by positivity)
    have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le
    have hdiv : (k : ℝ) * (1 / ((n : ℝ) + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
    exact le_trans hle1 hdiv

/-- Trivial Dirichlet lower bound $\hat\omega(\theta) \ge 1$ (`weak_exp_real_number.tex:L175`). -/
theorem one_le_uniformDiophantineExponent (θ : ℝ) :
    (1 : EReal) ≤ uniformDiophantineExponent θ := by
  apply le_erealSup_of_mem
  rw [Set.mem_ofPred, eventually_atTop]
  exact ⟨1, fun t ht ↦ (dirichlet_approx_at_one θ ht).1⟩

/-- Trivial Dirichlet lower bound $\hat{\hat\omega}(\theta) \ge 1$
(`weak_exp_real_number.tex:L205`). -/
theorem one_le_weakUniformDiophantineExponent (θ : ℝ) :
    (1 : EReal) ≤ weakUniformDiophantineExponent θ := by
  apply le_erealSup_of_mem
  rw [Set.mem_ofPred, eventually_atTop]
  exact ⟨1, fun t ht ↦ (dirichlet_approx_at_one θ ht).2⟩

/-- Comparison $\hat\omega(\theta) \le \hat{\hat\omega}(\theta)$
(`weak_exp_real_number.tex:L204-205`). -/
theorem uniformDiophantineExponent_le_weakUniform (θ : ℝ) :
    uniformDiophantineExponent θ ≤ weakUniformDiophantineExponent θ := by
  refine erealSup_le fun γ hγ ↦ ?_
  by_cases hγ1 : γ ≤ 1
  · exact le_trans (EReal.coe_le_coe_iff.mpr hγ1) (one_le_weakUniformDiophantineExponent θ)
  · have hγ1' : 1 < γ := lt_of_not_ge hγ1
    apply le_erealSup_of_mem
    change ∀ᶠ t : ℝ in atTop, HasWeakUniformRealApproxAt θ γ t
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hγ
    rw [eventually_atTop]
    refine ⟨max T₀ 2, fun t ht ↦ ?_⟩
    have ht2 : 2 ≤ t := le_trans (le_max_right _ _) ht
    have ht_pos : 0 < t := by linarith
    obtain ⟨⟨x, y⟩, hne, hxt, herr⟩ := hT₀ t (le_trans (le_max_left _ _) ht)
    have hx_ne : x ≠ 0 := by
      intro hx0
      have ht_pow_lt : t ^ (-γ) < 1 := by
        calc t ^ (-γ) < t ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
          _ = 1 := Real.rpow_zero t
      have hy_lt : |(y : ℝ)| < 1 := by
        simpa [hx0] using lt_of_le_of_lt herr ht_pow_lt
      exact hne (Prod.ext hx0 (int_eq_zero_of_abs_cast_lt_one hy_lt))
    by_cases hx_pos : 0 < x
    · refine ⟨y, x, by exact_mod_cast hx_pos, ?_, ?_⟩
      · simpa [abs_of_pos (Int.cast_pos.mpr hx_pos)] using hxt
      · have hqx : (x : ℝ) ≤ t := by simpa [abs_of_pos (Int.cast_pos.mpr hx_pos)] using hxt
        calc (x : ℝ) * |(x : ℝ) * θ - (y : ℝ)|
            ≤ t * t ^ (-γ) := by
              rw [mul_comm (x : ℝ) θ]
              exact mul_le_mul hqx herr (abs_nonneg _) ht_pos.le
          _ = t ^ (1 : ℝ) * t ^ (-γ) := by rw [Real.rpow_one]
          _ = t ^ (1 - γ) := by rw [← Real.rpow_add ht_pos, sub_eq_add_neg]
    · have hx_neg : x < 0 := lt_of_le_of_ne (not_lt.mp hx_pos) hx_ne
      refine ⟨-y, -x, ?_, ?_, ?_⟩
      · have h1 : 1 ≤ -x := by omega
        exact_mod_cast h1
      · have hqx : ((-x : ℤ) : ℝ) = |(x : ℝ)| := by
          rw [Int.cast_neg, abs_of_neg (Int.cast_lt_zero.mpr hx_neg)]
        linarith
      · have hqx : ((-x : ℤ) : ℝ) ≤ t := by
          have heq : ((-x : ℤ) : ℝ) = |(x : ℝ)| := by
            rw [Int.cast_neg, abs_of_neg (Int.cast_lt_zero.mpr hx_neg)]
          linarith
        have habs : |((-x : ℤ) : ℝ) * θ - ((-y : ℤ) : ℝ)| = |θ * (x : ℝ) - (y : ℝ)| := by
          push_cast
          rw [show -↑x * θ - -↑y = -(θ * ↑x - ↑y) by ring, abs_neg]
        calc ((-x : ℤ) : ℝ) * |((-x : ℤ) : ℝ) * θ - ((-y : ℤ) : ℝ)|
            ≤ t * t ^ (-γ) := by
              rw [habs]
              exact mul_le_mul hqx herr (abs_nonneg _) ht_pos.le
          _ = t ^ (1 : ℝ) * t ^ (-γ) := by rw [Real.rpow_one]
          _ = t ^ (1 - γ) := by rw [← Real.rpow_add ht_pos, sub_eq_add_neg]

/-- Comparison $\hat\omega(\theta) \le \omega(\theta)$ (`weak_exp_real_number.tex:L175`). -/
theorem uniformDiophantineExponent_le_regular (θ : ℝ) :
    uniformDiophantineExponent θ ≤ regularDiophantineExponent θ :=
  erealSup_mono fun _ hγ ↦ hγ.frequently

/-- Comparison $\hat{\hat\omega}(\theta) \le \omega(\theta)$
(`weak_exp_real_number.tex:L203-204`). -/
theorem weakUniformDiophantineExponent_le_regular (θ : ℝ) :
    weakUniformDiophantineExponent θ ≤ regularDiophantineExponent θ := by
  by_cases hrat : ∃ r : ℚ, (r : ℝ) = θ
  · rw [regularDiophantineExponent_of_rat hrat]
    exact le_top
  · refine erealSup_le fun γ hγ ↦ ?_
    by_cases hγ1 : γ ≤ 1
    · exact le_trans (EReal.coe_le_coe_iff.mpr hγ1)
        (le_trans (one_le_uniformDiophantineExponent θ) (uniformDiophantineExponent_le_regular θ))
    · have hγ1' : 1 < γ := lt_of_not_ge hγ1
      apply le_erealSup_of_mem
      change ∃ᶠ t : ℝ in atTop, HasDirichletApproxAt θ γ t
      obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hγ
      rw [frequently_atTop]
      intro T
      let Q : ℕ := ⌊max T 1⌋₊
      have hpos_fin : ∀ q ∈ Finset.Icc 1 Q, 0 < (q : ℝ) * Real.distInt ((q : ℝ) * θ) := by
        intro q hq
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
        refine mul_pos (by positivity) ?_
        by_contra hle0
        have heq0 : Real.distInt ((q : ℝ) * θ) = 0 :=
          le_antisymm (not_lt.mp hle0) (Real.distInt_nonneg _)
        obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq ((q : ℝ) * θ)
        rw [heq0] at hm
        have hsub : (q : ℝ) * θ - (m : ℝ) = 0 := abs_eq_zero.mp hm.symm
        apply hrat
        refine ⟨(m : ℚ) / (q : ℚ), ?_⟩
        have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast
        rw [div_eq_iff hq_ne]
        linarith
      have hQ_pos : 1 ≤ Q := Nat.floor_pos.mpr (le_max_right T 1)
      have hne_fin : (Finset.Icc 1 Q).Nonempty := Finset.nonempty_Icc.mpr hQ_pos
      let δ : ℝ := (Finset.Icc 1 Q).inf' hne_fin (fun q ↦ (q : ℝ) * Real.distInt ((q : ℝ) * θ))
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne_fin).mpr hpos_fin
      have htend : Tendsto (fun t : ℝ ↦ t ^ (1 - γ)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by linarith : 0 < γ - 1)).congr fun t ↦ by
          rw [show -(γ - 1) = 1 - γ by ring]
      obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hδ_pos))
      let t := max (max T₀ T₁) 1
      have ht_lt_δ : t ^ (1 - γ) < δ := hT₁ t (le_trans (le_max_right T₀ T₁) (le_max_left _ _))
      obtain ⟨p, q, hq1, hqt, herr⟩ := hT₀ t (le_trans (le_max_left T₀ T₁) (le_max_left _ _))
      have hq_nat : 1 ≤ q.toNat := by
        have hq_int : 1 ≤ q := by exact_mod_cast hq1
        omega
      have hq_cast : ((q.toNat : ℕ) : ℝ) = (q : ℝ) := by
        have hq_int : 0 ≤ q := by exact_mod_cast (le_trans zero_le_one hq1)
        exact_mod_cast Int.toNat_of_nonneg hq_int
      have hq_gt_Q : Q < q.toNat := by
        by_contra! hleQ
        have hmem : q.toNat ∈ Finset.Icc 1 Q := Finset.mem_Icc.mpr ⟨hq_nat, hleQ⟩
        have hδ_le : δ ≤ (q : ℝ) * |(q : ℝ) * θ - (p : ℝ)| := by
          calc δ ≤ (q.toNat : ℝ) * Real.distInt ((q.toNat : ℝ) * θ) :=
                Finset.inf'_le _ hmem
            _ = (q : ℝ) * Real.distInt ((q : ℝ) * θ) := by rw [hq_cast]
            _ ≤ (q : ℝ) * |(q : ℝ) * θ - (p : ℝ)| :=
                mul_le_mul_of_nonneg_left (Real.distInt_le_abs_sub_int _ p) (by linarith)
        linarith
      have hT_le_q : T ≤ (q : ℝ) := by
        have hQ_lt : (Q : ℝ) + 1 ≤ (q.toNat : ℝ) := by exact_mod_cast hq_gt_Q
        have hT_lt : max T 1 < (Q : ℝ) + 1 := Nat.lt_floor_add_one (max T 1)
        rw [← hq_cast]
        linarith [le_max_left T 1]
      have hq_ne0 : q ≠ 0 := by
        intro hq0
        linarith [show (q : ℝ) = 0 by simp [hq0]]
      refine ⟨(q : ℝ), hT_le_q, (q, p), prod_int_ne_zero_of_fst hq_ne0,
        le_of_eq (abs_of_pos (by linarith)), ?_⟩
      have hq_pos : 0 < (q : ℝ) := by linarith
      have hrpow_le : t ^ (1 - γ) ≤ (q : ℝ) ^ (1 - γ) := by
        rw [show 1 - γ = -(γ - 1) by ring, Real.rpow_neg hq_pos.le,
          Real.rpow_neg (by linarith : (0 : ℝ) ≤ t)]
        exact inv_anti₀ (Real.rpow_pos_of_pos hq_pos _)
          (Real.rpow_le_rpow hq_pos.le hqt (by linarith))
      have hmul : (q : ℝ) * |θ * (q : ℝ) - (p : ℝ)| ≤ (q : ℝ) * (q : ℝ) ^ (-γ) := by
        calc (q : ℝ) * |θ * (q : ℝ) - (p : ℝ)|
            = (q : ℝ) * |(q : ℝ) * θ - (p : ℝ)| := by rw [mul_comm θ]
          _ ≤ t ^ (1 - γ) := herr
          _ ≤ (q : ℝ) ^ (1 - γ) := hrpow_le
          _ = (q : ℝ) ^ (1 : ℝ) * (q : ℝ) ^ (-γ) := by
            rw [← Real.rpow_add hq_pos, sub_eq_add_neg]
          _ = (q : ℝ) * (q : ℝ) ^ (-γ) := by rw [Real.rpow_one]
      exact le_of_mul_le_mul_left hmul hq_pos

/-- Degeneracy of the strong uniform Diophantine exponent (`weak_exp_real_number.tex:L177-181`,
`L205`): for every irrational $\theta \in \mathbb{R}$, $\hat\omega(\theta) = 1$. -/
theorem uniformDiophantineExponent_eq_one_of_irrational {θ : ℝ} (hθ : Irrational θ) :
    uniformDiophantineExponent θ = 1 := by
  apply le_antisymm _ (one_le_uniformDiophantineExponent θ)
  refine erealSup_le fun γ hγ ↦ ?_
  change (γ : EReal) ≤ ((1 : ℝ) : EReal)
  rw [EReal.coe_le_coe_iff]
  by_contra! hγ1
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hγ
  have hpow_lim : Tendsto (fun u : ℝ ↦ (u - 1 / 2) ^ (-γ) * (2 * u)) atTop (𝓝 0) := by
    have hshift : Tendsto (fun u : ℝ ↦ u - 1 / 2) atTop atTop := by
      have h1 := tendsto_atTop_add_const_right atTop (-(1 / 2 : ℝ)) tendsto_id
      exact h1.congr fun u ↦ (sub_eq_add_neg u (1 / 2)).symm
    have hbase : Tendsto (fun v : ℝ ↦ 2 * v ^ (-(γ - 1)) + v ^ (-γ)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < γ - 1)).const_mul 2).add
        (tendsto_rpow_neg_atTop (by linarith : 0 < γ))
    refine (hbase.comp hshift).congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
    have hv : 0 < u - 1 / 2 := by linarith
    simp only [Function.comp_apply]
    calc 2 * (u - 1 / 2) ^ (-(γ - 1)) + (u - 1 / 2) ^ (-γ)
        = 2 * ((u - 1 / 2) ^ (1 : ℝ) * (u - 1 / 2) ^ (-γ)) + (u - 1 / 2) ^ (-γ) := by
          rw [← Real.rpow_add hv, show -(γ - 1) = 1 + -γ by ring]
      _ = (u - 1 / 2) ^ (-γ) * (2 * u) := by
          rw [Real.rpow_one]
          ring
  obtain ⟨U₁, hU₁⟩ := eventually_atTop.mp (hpow_lim.eventually (gt_mem_nhds zero_lt_one))
  have hden_top := Real.tendsto_den_convergent hθ
  have hden_cast : Tendsto (fun k : ℕ ↦ ((θ.convergent (k + 1)).den : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hden_top.comp (tendsto_add_atTop_nat 1))
  obtain ⟨k, hk⟩ := eventually_atTop.mp
    (hden_cast.eventually (eventually_ge_atTop (max (T₀ + 1) (max U₁ 2))))
  set Q₁ : ℝ := ((θ.convergent (k + 1)).den : ℝ)
  have hk0 : max (T₀ + 1) (max U₁ 2) ≤ Q₁ := hk k le_rfl
  have hQ₁_ge_T₀ : T₀ + 1 ≤ Q₁ := le_trans (le_max_left _ _) hk0
  have hQ₁_ge_U₁ : U₁ ≤ Q₁ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk0
  have hQ₁_ge_2 : 2 ≤ Q₁ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk0
  let tk : ℝ := Q₁ - 1 / 2
  obtain ⟨⟨x, y⟩, hne, hxt, herr⟩ := hT₀ tk (by dsimp [tk]; linarith)
  have hprod_lt_one : tk ^ (-γ) * (2 * Q₁) < 1 := hU₁ Q₁ hQ₁_ge_U₁
  have herr_lt_half_inv : tk ^ (-γ) < 1 / (2 * Q₁) := by
    rw [lt_div_iff₀ (by linarith)]
    exact hprod_lt_one
  have hx_ne : x ≠ 0 := by
    intro hx0
    have hy_lt : |(y : ℝ)| < 1 := by
      have h1 : 1 / (2 * Q₁) < 1 := by
        rw [div_lt_one (by linarith)]
        linarith
      simpa [hx0] using lt_of_le_of_lt herr (lt_trans herr_lt_half_inv h1)
    exact hne (Prod.ext hx0 (int_eq_zero_of_abs_cast_lt_one hy_lt))
  let q : ℕ := x.natAbs
  have hq_pos : 1 ≤ q := Int.natAbs_pos.mpr hx_ne
  have hq_lt : q < (θ.convergent (k + 1)).den := by
    have hqR : (q : ℝ) ≤ tk := by rwa [cast_natAbs_eq_abs x]
    have hltR : (q : ℝ) < Q₁ := by
      dsimp [tk] at hqR
      linarith
    dsimp [Q₁] at hltR
    exact Nat.cast_lt.mp hltR
  have hdist_le : Real.distInt ((q : ℝ) * θ) ≤ |θ * (x : ℝ) - (y : ℝ)| := by
    by_cases hx_pos : 0 ≤ x
    · have hq_eq : (q : ℝ) = (x : ℝ) := by
        rw [cast_natAbs_eq_abs, abs_of_nonneg (Int.cast_nonneg hx_pos)]
      rw [hq_eq, mul_comm]
      exact Real.distInt_le_abs_sub_int _ y
    · have hx_neg : x < 0 := lt_of_not_ge hx_pos
      have hq_eq : (q : ℝ) = -(x : ℝ) := by
        rw [cast_natAbs_eq_abs, abs_of_neg (Int.cast_lt_zero.mpr hx_neg)]
      have habs : |θ * (x : ℝ) - (y : ℝ)| = |(q : ℝ) * θ - ((-y : ℤ) : ℝ)| := by
        rw [hq_eq, Int.cast_neg]
        rw [show -(x : ℝ) * θ - -(y : ℝ) = -(θ * (x : ℝ) - (y : ℝ)) by ring, abs_neg]
      rw [habs]
      exact Real.distInt_le_abs_sub_int _ (-y)
  have hconv_le :
      |((θ.convergent k).den : ℝ) * θ - ((θ.convergent k).num : ℝ)| ≤
        Real.distInt ((q : ℝ) * θ) :=
    Real.abs_den_convergent_mul_sub_num_le_distInt (hθ.not_of_terminatedAt k) hq_pos hq_lt
  have hconv_gt :
      1 / (2 * Q₁) < |((θ.convergent k).den : ℝ) * θ - ((θ.convergent k).num : ℝ)| := by
    have hgt := Real.one_div_lt_abs_sub_convergent hθ k
    have hq0_pos : 0 < ((θ.convergent k).den : ℝ) := Nat.cast_pos.mpr (θ.convergent k).pos
    have hmul :
        1 / (((θ.convergent k).den : ℝ) + Q₁) <
          |((θ.convergent k).den : ℝ) * θ - ((θ.convergent k).num : ℝ)| := by
      have hrew :
          ((θ.convergent k).den : ℝ) * |θ - (θ.convergent k : ℝ)| =
            |((θ.convergent k).den : ℝ) * θ - ((θ.convergent k).num : ℝ)| := by
        rw [Rat.cast_def, mul_abs_sub_div hq0_pos]
      rw [← hrew]
      have hgt' := mul_lt_mul_of_pos_left hgt hq0_pos
      have hsimp :
          ((θ.convergent k).den : ℝ) *
              (1 / (((θ.convergent k).den : ℝ) * (((θ.convergent k).den : ℝ) + Q₁))) =
            1 / (((θ.convergent k).den : ℝ) + Q₁) := by
        field_simp [hq0_pos.ne']
      rwa [hsimp] at hgt'
    have hmono : ((θ.convergent k).den : ℝ) ≤ Q₁ := by
      dsimp [Q₁]
      exact Nat.cast_le.mpr (Real.monotone_den_convergent θ (Nat.le_succ k))
    refine lt_of_le_of_lt ?_ hmul
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  linarith

/-! ### Shift and sign invariances -/

@[simp]
theorem weakUniformDiophantineExponent_add_intCast (θ : ℝ) (m : ℤ) :
    weakUniformDiophantineExponent (θ + (m : ℝ)) = weakUniformDiophantineExponent θ := by
  rw [weakUniformDiophantineExponent_def, weakUniformDiophantineExponent_def]
  congr 2
  ext γ
  change (∀ᶠ t : ℝ in atTop, HasWeakUniformRealApproxAt (θ + (m : ℝ)) γ t) ↔
    (∀ᶠ t : ℝ in atTop, HasWeakUniformRealApproxAt θ γ t)
  refine eventually_congr (Eventually.of_forall fun t ↦ ?_)
  constructor
  · rintro ⟨p, q, hq1, hqt, herr⟩
    refine ⟨p - q * m, q, hq1, hqt, ?_⟩
    push_cast
    rwa [show (q : ℝ) * θ - ((p : ℝ) - (q : ℝ) * (m : ℝ)) =
      (q : ℝ) * (θ + (m : ℝ)) - (p : ℝ) by ring]
  · rintro ⟨p, q, hq1, hqt, herr⟩
    refine ⟨p + q * m, q, hq1, hqt, ?_⟩
    push_cast
    rwa [show (q : ℝ) * (θ + (m : ℝ)) - ((p : ℝ) + (q : ℝ) * (m : ℝ)) =
      (q : ℝ) * θ - (p : ℝ) by ring]

@[simp]
theorem weakUniformDiophantineExponent_neg (θ : ℝ) :
    weakUniformDiophantineExponent (-θ) = weakUniformDiophantineExponent θ := by
  rw [weakUniformDiophantineExponent_def, weakUniformDiophantineExponent_def]
  congr 2
  ext γ
  change (∀ᶠ t : ℝ in atTop, HasWeakUniformRealApproxAt (-θ) γ t) ↔
    (∀ᶠ t : ℝ in atTop, HasWeakUniformRealApproxAt θ γ t)
  refine eventually_congr (Eventually.of_forall fun t ↦ ?_)
  constructor <;> rintro ⟨p, q, hq1, hqt, herr⟩ <;> refine ⟨-p, q, hq1, hqt, ?_⟩
  · push_cast
    rwa [show (q : ℝ) * θ - -(p : ℝ) = -((q : ℝ) * -θ - (p : ℝ)) by ring, abs_neg]
  · push_cast
    rwa [show (q : ℝ) * -θ - -(p : ℝ) = -((q : ℝ) * θ - (p : ℝ)) by ring, abs_neg]

@[simp]
theorem regularDiophantineExponent_add_intCast (θ : ℝ) (m : ℤ) :
    regularDiophantineExponent (θ + (m : ℝ)) = regularDiophantineExponent θ := by
  rw [regularDiophantineExponent_def, regularDiophantineExponent_def]
  congr 2
  ext γ
  change (∃ᶠ t : ℝ in atTop, HasDirichletApproxAt (θ + (m : ℝ)) γ t) ↔
    (∃ᶠ t : ℝ in atTop, HasDirichletApproxAt θ γ t)
  constructor <;> intro h <;> refine h.mono fun t ht ↦ ?_
  · obtain ⟨⟨x, y⟩, hne, hxt, herr⟩ := ht
    refine ⟨(x, y - m * x), ?_, hxt, ?_⟩
    · intro h0
      have hx0 : x = 0 := by simpa only [Prod.fst_zero] using congr_arg Prod.fst h0
      have hy0 : y - m * x = 0 := by simpa only [Prod.snd_zero] using congr_arg Prod.snd h0
      subst hx0
      have hy0' : y = 0 := by omega
      exact hne (Prod.ext rfl hy0')
    · push_cast
      rwa [show θ * (x : ℝ) - ((y : ℝ) - (m : ℝ) * (x : ℝ)) =
        (θ + (m : ℝ)) * (x : ℝ) - (y : ℝ) by ring]
  · obtain ⟨⟨x, y⟩, hne, hxt, herr⟩ := ht
    refine ⟨(x, y + m * x), ?_, hxt, ?_⟩
    · intro h0
      have hx0 : x = 0 := by simpa only [Prod.fst_zero] using congr_arg Prod.fst h0
      have hy0 : y + m * x = 0 := by simpa only [Prod.snd_zero] using congr_arg Prod.snd h0
      subst hx0
      have hy0' : y = 0 := by omega
      exact hne (Prod.ext rfl hy0')
    · push_cast
      rwa [show (θ + (m : ℝ)) * (x : ℝ) - ((y : ℝ) + (m : ℝ) * (x : ℝ)) =
        θ * (x : ℝ) - (y : ℝ) by ring]

@[simp]
theorem regularDiophantineExponent_neg (θ : ℝ) :
    regularDiophantineExponent (-θ) = regularDiophantineExponent θ := by
  rw [regularDiophantineExponent_def, regularDiophantineExponent_def]
  congr 2
  ext γ
  change (∃ᶠ t : ℝ in atTop, HasDirichletApproxAt (-θ) γ t) ↔
    (∃ᶠ t : ℝ in atTop, HasDirichletApproxAt θ γ t)
  constructor <;> intro h <;> refine h.mono fun t ⟨⟨x, y⟩, hne, hxt, herr⟩ ↦ ?_
  · refine ⟨(x, -y), ?_, hxt, ?_⟩
    · intro h0
      have hx0 : x = 0 := by simpa using congr_arg Prod.fst h0
      have hy0 : -y = 0 := by simpa using congr_arg Prod.snd h0
      exact hne (Prod.ext hx0 (neg_eq_zero.mp hy0))
    · push_cast
      rwa [show θ * (x : ℝ) - -(y : ℝ) = -(-θ * (x : ℝ) - (y : ℝ)) by ring, abs_neg]
  · refine ⟨(x, -y), ?_, hxt, ?_⟩
    · intro h0
      have hx0 : x = 0 := by simpa using congr_arg Prod.fst h0
      have hy0 : -y = 0 := by simpa using congr_arg Prod.snd h0
      exact hne (Prod.ext hx0 (neg_eq_zero.mp hy0))
    · push_cast
      rwa [show -θ * (x : ℝ) - -(y : ℝ) = -(θ * (x : ℝ) - (y : ℝ)) by ring, abs_neg]

/-! ### Section 4.1: Bridge to `TauCeti.irrationalityExponent` and continued fractions -/

/-- Section 4.1 (`weak_exp_real_number.tex:L292-296`): for irrational $\theta \in \mathbb{R}$,
$\omega(\theta)$ equals the supremum of $\gamma \in \mathbb{R}$ for which
$|\theta x - y| \le |x|^{-\gamma}$ has infinitely many nonzero integer solutions
$(x, y) \in \mathbb{Z}^2$. -/
theorem regularDiophantineExponent_eq_sSup_infinite {θ : ℝ} (hθ : Irrational θ) :
    regularDiophantineExponent θ =
      sSup ((fun γ : ℝ ↦ (γ : EReal)) '' { γ : ℝ |
        { p : ℤ × ℤ |
          p.1 ≠ 0 ∧ |θ * (p.1 : ℝ) - (p.2 : ℝ)| ≤ |(p.1 : ℝ)| ^ (-γ) }.Infinite }) := by
  have h1_inf : (1 : ℝ) ∈ { γ : ℝ |
      { p : ℤ × ℤ |
        p.1 ≠ 0 ∧ |θ * (p.1 : ℝ) - (p.2 : ℝ)| ≤ |(p.1 : ℝ)| ^ (-γ) }.Infinite } := by
    have hinf := Real.infinite_setOf_mul_abs_mul_sub_round_le_one θ
    refine (hinf.image (f := fun q : ℕ ↦ ((q : ℤ), round ((q : ℝ) * θ))) ?_).mono ?_
    · intro a _ b _ hab
      exact Int.ofNat.inj (congr_arg Prod.fst hab)
    · rintro _ ⟨q, ⟨hq_pos, hq_err⟩, rfl⟩
      refine ⟨Int.natCast_ne_zero.mpr hq_pos.ne', ?_⟩
      have hpos_q : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
      rw [Int.cast_natCast, abs_of_pos hpos_q, Real.rpow_neg_one, mul_comm θ, ← one_div,
        le_div_iff₀' hpos_q]
      exact hq_err
  rw [regularDiophantineExponent_def]
  apply le_antisymm
  · refine erealSup_le fun γ hγ ↦ ?_
    by_cases hγ1 : γ ≤ 1
    · exact le_trans (EReal.coe_le_coe_iff.mpr hγ1) (le_erealSup_of_mem h1_inf)
    · have hγ1' : 1 < γ := lt_of_not_ge hγ1
      apply le_erealSup_of_mem
      intro hfin
      have hfin_nat : ((fun p : ℤ × ℤ ↦ p.1.natAbs) '' { p : ℤ × ℤ |
          p.1 ≠ 0 ∧ |θ * (p.1 : ℝ) - (p.2 : ℝ)| ≤ |(p.1 : ℝ)| ^ (-γ) }).Finite :=
        hfin.image _
      obtain ⟨N, hN⟩ := hfin_nat.bddAbove
      let M : ℕ := max N 1
      have hM1 : 1 ≤ M := le_max_right N 1
      have hpos_fin : ∀ q ∈ Finset.Icc 1 M, 0 < Real.distInt ((q : ℝ) * θ) := by
        intro q hq
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
        by_contra hle0
        have heq0 : Real.distInt ((q : ℝ) * θ) = 0 :=
          le_antisymm (not_lt.mp hle0) (Real.distInt_nonneg _)
        obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq ((q : ℝ) * θ)
        rw [heq0] at hm
        have hsub : (q : ℝ) * θ - (m : ℝ) = 0 := abs_eq_zero.mp hm.symm
        refine hθ ⟨(m : ℚ) / (q : ℚ), ?_⟩
        have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast
        rw [div_eq_iff hq_ne]
        linarith
      let δ : ℝ := (Finset.Icc 1 M).inf' (Finset.nonempty_Icc.mpr hM1)
        (fun q ↦ Real.distInt ((q : ℝ) * θ))
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr hpos_fin
      have htend : Tendsto (fun t : ℝ ↦ t ^ (-γ)) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by linarith : 0 < γ)
      obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
        (htend.eventually (gt_mem_nhds (lt_min hδ_pos zero_lt_one)))
      obtain ⟨t, ht_ge, ⟨x, y⟩, hne, hxt, herr⟩ :=
        frequently_atTop.mp hγ (max T₁ 2)
      have ht2 : 2 ≤ t := le_trans (le_max_right _ _) ht_ge
      have hpow_lt : t ^ (-γ) < min δ 1 := hT₁ t (le_trans (le_max_left _ _) ht_ge)
      have hx_ne : x ≠ 0 := by
        intro hx0
        have hy_lt : |(y : ℝ)| < 1 :=
          by simpa [hx0] using lt_of_le_of_lt herr (lt_of_lt_of_le hpow_lt (min_le_right _ _))
        exact hne (Prod.ext hx0 (int_eq_zero_of_abs_cast_lt_one hy_lt))
      have hx_pos : 0 < |(x : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hx_ne)
      have hrpow_le : t ^ (-γ) ≤ |(x : ℝ)| ^ (-γ) := by
        rw [Real.rpow_neg hx_pos.le, Real.rpow_neg (by linarith : (0 : ℝ) ≤ t)]
        exact inv_anti₀ (Real.rpow_pos_of_pos hx_pos _)
          (Real.rpow_le_rpow hx_pos.le hxt (by linarith))
      have hmem_sol : (x, y) ∈ { p : ℤ × ℤ |
          p.1 ≠ 0 ∧ |θ * (p.1 : ℝ) - (p.2 : ℝ)| ≤ |(p.1 : ℝ)| ^ (-γ) } :=
        ⟨hx_ne, le_trans herr hrpow_le⟩
      have hx_le_N : x.natAbs ≤ N := hN ⟨(x, y), hmem_sol, rfl⟩
      have hx_mem_Icc : x.natAbs ∈ Finset.Icc 1 M :=
        Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr hx_ne, le_trans hx_le_N (le_max_left N 1)⟩
      have hdist_le : Real.distInt ((x.natAbs : ℝ) * θ) ≤ |θ * (x : ℝ) - (y : ℝ)| := by
        by_cases hxp : 0 ≤ x
        · have hcast : (x.natAbs : ℝ) = (x : ℝ) := by
            rw [cast_natAbs_eq_abs, abs_of_nonneg (Int.cast_nonneg hxp)]
          rw [hcast, mul_comm]
          exact Real.distInt_le_abs_sub_int _ y
        · have hx_neg : x < 0 := lt_of_not_ge hxp
          have hcast : (x.natAbs : ℝ) = -(x : ℝ) := by
            rw [cast_natAbs_eq_abs, abs_of_neg (Int.cast_lt_zero.mpr hx_neg)]
          have habs : |θ * (x : ℝ) - (y : ℝ)| = |(x.natAbs : ℝ) * θ - ((-y : ℤ) : ℝ)| := by
            rw [hcast, Int.cast_neg]
            rw [show -(x : ℝ) * θ - -(y : ℝ) = -(θ * (x : ℝ) - (y : ℝ)) by ring, abs_neg]
          rw [habs]
          exact Real.distInt_le_abs_sub_int _ (-y)
      have hδ_le : δ ≤ |θ * (x : ℝ) - (y : ℝ)| :=
        le_trans (Finset.inf'_le _ hx_mem_Icc) hdist_le
      linarith [lt_of_lt_of_le hpow_lt (min_le_left _ _)]
  · refine erealSup_le fun γ hγ ↦ ?_
    by_cases hγ0 : γ ≤ 1
    · exact le_trans (EReal.coe_le_coe_iff.mpr hγ0)
        (le_trans (one_le_uniformDiophantineExponent θ) (uniformDiophantineExponent_le_regular θ))
    · have hγ0' : 1 < γ := lt_of_not_ge hγ0
      apply le_erealSup_of_mem
      rw [Set.mem_ofPred, frequently_atTop]
      intro T
      let B : ℤ := ⌊max T 1⌋ + 1
      let Y : ℤ := ⌊|θ| * (B : ℝ) + 2⌋ + 1
      let boxSet : Set (ℤ × ℤ) := ↑(Finset.Icc (-B) B ×ˢ Finset.Icc (-Y) Y)
      have hbox_fin : boxSet.Finite := Finset.finite_toSet _
      obtain ⟨⟨x, y⟩, ⟨hx_ne, herr⟩, hnot_box⟩ := hγ.exists_notMem_finite hbox_fin
      have hx1 : (1 : ℝ) ≤ |(x : ℝ)| := by
        have h1 : 1 ≤ |x| := Int.one_le_abs hx_ne
        exact_mod_cast h1
      have herr_le1 : |θ * (x : ℝ) - (y : ℝ)| ≤ 1 := by
        refine le_trans herr ?_
        calc |(x : ℝ)| ^ (-γ) ≤ |(x : ℝ)| ^ (0 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
          _ = 1 := Real.rpow_zero _
      have hx_gt_B : (B : ℝ) < |(x : ℝ)| := by
        by_contra! hx_le_B
        apply hnot_box
        simp only [boxSet, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc]
        have hx_int : |x| ≤ B := by exact_mod_cast hx_le_B
        have hy_real : |(y : ℝ)| ≤ |θ| * (B : ℝ) + 1 := by
          have htri : |(y : ℝ)| - |θ * (x : ℝ)| ≤ |θ * (x : ℝ) - (y : ℝ)| := by
            rw [abs_sub_comm]
            exact abs_sub_abs_le_abs_sub _ _
          have hmul_le : |θ * (x : ℝ)| ≤ |θ| * (B : ℝ) := by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left hx_le_B (abs_nonneg θ)
          linarith
        have hy_lt_Y : |(y : ℝ)| < (Y : ℝ) := by
          have hfl : |θ| * (B : ℝ) + 2 < (Y : ℝ) := by
            dsimp [Y]
            push_cast
            exact Int.lt_floor_add_one _
          linarith
        have hy_int : |y| ≤ Y := le_of_lt (by exact_mod_cast hy_lt_Y)
        exact ⟨abs_le.mp hx_int, abs_le.mp hy_int⟩
      have hT_le_x : T ≤ |(x : ℝ)| := by
        have hfl : max T 1 < (B : ℝ) := by
          dsimp [B]
          push_cast
          exact Int.lt_floor_add_one _
        linarith [le_max_left T 1]
      exact ⟨|(x : ℝ)|, hT_le_x, (x, y), prod_int_ne_zero_of_fst hx_ne, le_rfl, herr⟩

/-- Bridge between $\omega(\theta)$ (`regularDiophantineExponent`) and
`TauCeti.irrationalityExponent` for irrational $\theta \in \mathbb{R}$:
$\omega(\theta) + 1 = \mu(\theta)$. -/
theorem regularDiophantineExponent_add_one_eq_irrationalityExponent {θ : ℝ}
    (hθ : Irrational θ) :
    regularDiophantineExponent θ + 1 = (TauCeti.irrationalityExponent θ).toEReal := by
  have h1_le : (1 : EReal) ≤ regularDiophantineExponent θ :=
    le_trans (one_le_uniformDiophantineExponent θ) (uniformDiophantineExponent_le_regular θ)
  have h2_le : (2 : ℝ≥0∞) ≤ TauCeti.irrationalityExponent θ :=
    (TauCeti.two_le_irrationalityExponent_iff θ).mpr hθ
  have h_fwd : ∀ γ : ℝ, 1 < γ →
      { p : ℤ × ℤ | p.1 ≠ 0 ∧ |θ * (p.1 : ℝ) - (p.2 : ℝ)| ≤ |(p.1 : ℝ)| ^ (-γ) }.Infinite →
      ∀ μ : ℝ, 2 < μ → μ < γ + 1 →
      { r : ℚ | |θ - (r : ℝ)| < (r.den : ℝ) ^ (-μ) }.Infinite := by
    intro γ hγ1 hinf μ _ hμlt hfin_rat
    have hpos_rat : ∀ r ∈ hfin_rat.toFinset, 0 < |θ - (r : ℝ)| := fun r _ ↦
      abs_pos.mpr (sub_ne_zero.mpr (hθ.ne_rat r))
    have hδ_int : 0 < Real.distInt θ := by
      by_contra hle0
      have heq0 : Real.distInt θ = 0 := le_antisymm (not_lt.mp hle0) (Real.distInt_nonneg θ)
      obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq θ
      rw [heq0] at hm
      exact hθ ⟨m, (sub_eq_zero.mp (abs_eq_zero.mp hm.symm)).symm⟩
    let vals : Finset ℝ :=
      insert (Real.distInt θ) (hfin_rat.toFinset.image fun r : ℚ ↦ |θ - (r : ℝ)|)
    let δ : ℝ := vals.min' (Finset.insert_nonempty _ _)
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_min'_iff]
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hδ_int
      · rcases Finset.mem_image.mp hz' with ⟨r, hr, rfl⟩
        exact hpos_rat r hr
    have htend : Tendsto (fun u : ℝ ↦ u ^ (-γ)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by linarith : 0 < γ)
    obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp
      (htend.eventually (gt_mem_nhds (lt_min hδ_pos zero_lt_one)))
    let B : ℤ := ⌊max U₀ 2⌋ + 1
    let Y : ℤ := ⌊|θ| * (B : ℝ) + 2⌋ + 1
    let boxSet : Set (ℤ × ℤ) := ↑(Finset.Icc (-B) B ×ˢ Finset.Icc (-Y) Y)
    have hbox_fin : boxSet.Finite := Finset.finite_toSet _
    obtain ⟨⟨x, y⟩, ⟨hx_ne, herr⟩, hnot_box⟩ := hinf.exists_notMem_finite hbox_fin
    have hx1 : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast (Int.one_le_abs hx_ne)
    have herr_le1 : |θ * (x : ℝ) - (y : ℝ)| ≤ 1 := by
      refine le_trans herr ?_
      calc |(x : ℝ)| ^ (-γ) ≤ |(x : ℝ)| ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        _ = 1 := Real.rpow_zero _
    have hx_gt_B : (B : ℝ) < |(x : ℝ)| := by
      by_contra! hx_le_B
      apply hnot_box
      simp only [boxSet, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc]
      have hx_int : |x| ≤ B := by exact_mod_cast hx_le_B
      have hy_real : |(y : ℝ)| ≤ |θ| * (B : ℝ) + 1 := by
        have htri : |(y : ℝ)| - |θ * (x : ℝ)| ≤ |θ * (x : ℝ) - (y : ℝ)| := by
          rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
        have hmul_le : |θ * (x : ℝ)| ≤ |θ| * (B : ℝ) := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx_le_B (abs_nonneg θ)
        linarith
      have hy_lt_Y : |(y : ℝ)| < (Y : ℝ) := by
        have hfl : |θ| * (B : ℝ) + 2 < (Y : ℝ) := by
          dsimp [Y]; push_cast; exact Int.lt_floor_add_one _
        linarith
      exact ⟨abs_le.mp hx_int, abs_le.mp (le_of_lt (by exact_mod_cast hy_lt_Y))⟩
    have hx_ge_U₀ : U₀ ≤ |(x : ℝ)| := by
      have hfl : max U₀ 2 < (B : ℝ) := by dsimp [B]; push_cast; exact Int.lt_floor_add_one _
      linarith [le_max_left U₀ 2]
    have hpow_lt : |(x : ℝ)| ^ (-γ) < min δ 1 := hU₀ |(x : ℝ)| hx_ge_U₀
    let r : ℚ := Rat.divInt y x
    have hr_div : r = (y : ℚ) / (x : ℚ) := Rat.divInt_eq_div y x
    have hxR_ne : (x : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hx_ne
    have hxR_pos : 0 < |(x : ℝ)| := abs_pos.mpr hxR_ne
    have hr_err : |θ - (r : ℝ)| = |θ * (x : ℝ) - (y : ℝ)| / |(x : ℝ)| := by
      have hr_cast : (r : ℝ) = (y : ℝ) / (x : ℝ) := by simp [hr_div]
      rw [hr_cast, ← abs_div]
      congr 1
      field_simp [hxR_ne]
    have hr_lt_δ : |θ - (r : ℝ)| < δ := by
      rw [hr_err]
      have hdiv_le : |θ * (x : ℝ) - (y : ℝ)| / |(x : ℝ)| ≤ |θ * (x : ℝ) - (y : ℝ)| :=
        div_le_self (abs_nonneg _) hx1
      have herr_lt_δ : |θ * (x : ℝ) - (y : ℝ)| < δ :=
        lt_of_le_of_lt herr (lt_of_lt_of_le hpow_lt (min_le_left _ _))
      exact lt_of_le_of_lt hdiv_le herr_lt_δ
    have hden_ge2 : 2 ≤ r.den := by
      by_contra! hden_lt
      have hden1 : r.den = 1 := by have := r.pos; omega
      have hr_int : (r : ℝ) = (r.num : ℝ) := by simp [Rat.cast_def, hden1]
      have hge_dist : Real.distInt θ ≤ |θ - (r : ℝ)| := by
        rw [hr_int]
        exact Real.distInt_le_abs_sub_int θ r.num
      have hδ_le_dist : δ ≤ Real.distInt θ :=
        Finset.min'_le vals _ (Finset.mem_insert_self _ _)
      linarith
    have hden_le_x : (r.den : ℝ) ≤ |(x : ℝ)| := by
      have hdvd : (r.den : ℤ) ∣ x := Rat.den_dvd y x
      have hle_nat : r.den ≤ x.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hx_ne)
        (Int.natAbs_dvd_natAbs.mpr hdvd)
      rw [← cast_natAbs_eq_abs x]
      exact_mod_cast hle_nat
    have hr_lt_pow : |θ - (r : ℝ)| < (r.den : ℝ) ^ (-μ) := by
      rw [hr_err]
      have hstep1 : |θ * (x : ℝ) - (y : ℝ)| / |(x : ℝ)| ≤ |(x : ℝ)| ^ (-(γ + 1)) := by
        rw [div_le_iff₀ hxR_pos]
        calc |θ * (x : ℝ) - (y : ℝ)| ≤ |(x : ℝ)| ^ (-γ) := herr
          _ = |(x : ℝ)| ^ (-(γ + 1)) * |(x : ℝ)| ^ (1 : ℝ) := by
            rw [← Real.rpow_add hxR_pos]
            congr 1
            ring
          _ = |(x : ℝ)| ^ (-(γ + 1)) * |(x : ℝ)| := by rw [Real.rpow_one]
      have hden_pos : 0 < (r.den : ℝ) := Nat.cast_pos.mpr r.pos
      have hstep2 : |(x : ℝ)| ^ (-(γ + 1)) ≤ (r.den : ℝ) ^ (-(γ + 1)) := by
        rw [Real.rpow_neg hxR_pos.le, Real.rpow_neg hden_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hden_pos _)
          (Real.rpow_le_rpow hden_pos.le hden_le_x (by linarith))
      have hstep3 : (r.den : ℝ) ^ (-(γ + 1)) < (r.den : ℝ) ^ (-μ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hden_ge2) (by linarith)
      exact lt_of_le_of_lt (le_trans hstep1 hstep2) hstep3
    have hr_mem : r ∈ hfin_rat.toFinset := hfin_rat.mem_toFinset.mpr hr_lt_pow
    have hδ_le_r : δ ≤ |θ - (r : ℝ)| :=
      Finset.min'_le vals _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hr_mem))
    linarith
  have h_rev : ∀ μ : ℝ, 2 < μ →
      { r : ℚ | |θ - (r : ℝ)| < (r.den : ℝ) ^ (-μ) }.Infinite →
      { p : ℤ × ℤ |
        p.1 ≠ 0 ∧ |θ * (p.1 : ℝ) - (p.2 : ℝ)| ≤ |(p.1 : ℝ)| ^ (-(μ - 1)) }.Infinite := by
    intro μ _ hinf
    refine (hinf.image (f := fun r : ℚ ↦ ((r.den : ℤ), r.num)) ?_).mono ?_
    · intro r₁ _ r₂ _ heq
      have hd : r₁.den = r₂.den := Int.ofNat.inj (congr_arg Prod.fst heq)
      have hn : r₁.num = r₂.num := congr_arg Prod.snd heq
      exact Rat.ext hn hd
    · rintro _ ⟨r, hr, rfl⟩
      refine ⟨Int.natCast_ne_zero.mpr r.den_nz, ?_⟩
      have hden_pos : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr r.pos
      rw [Int.cast_natCast, abs_of_pos hden_pos]
      have herr : |θ * (r.den : ℝ) - (r.num : ℝ)| = (r.den : ℝ) * |θ - (r : ℝ)| := by
        rw [Rat.cast_def, mul_abs_sub_div hden_pos, mul_comm θ]
      rw [herr]
      calc (r.den : ℝ) * |θ - (r : ℝ)|
          ≤ (r.den : ℝ) * (r.den : ℝ) ^ (-μ) :=
            mul_le_mul_of_nonneg_left (le_of_lt hr) hden_pos.le
        _ = (r.den : ℝ) ^ (1 : ℝ) * (r.den : ℝ) ^ (-μ) := by rw [Real.rpow_one]
        _ = (r.den : ℝ) ^ (-(μ - 1)) := by
          rw [← Real.rpow_add hden_pos]
          congr 1
          ring
  rw [regularDiophantineExponent_eq_sSup_infinite hθ]
  apply le_antisymm
  · induction hR : TauCeti.irrationalityExponent θ using ENNReal.recTopCoe with
    | top => exact le_top
    | coe x =>
      have hx2 : (2 : ℝ) ≤ (x : ℝ) := by
        have h2x : (2 : ℝ≥0∞) ≤ (x : ℝ≥0∞) := hR ▸ h2_le
        exact_mod_cast h2x
      have hcoe_R : ((x : ℝ≥0∞).toEReal) = ((x : ℝ) : EReal) := rfl
      rw [hcoe_R]
      suffices hs : sSup ((fun γ : ℝ ↦ (γ : EReal)) '' { γ : ℝ |
          { p : ℤ × ℤ |
            p.1 ≠ 0 ∧ |θ * (p.1 : ℝ) - (p.2 : ℝ)| ≤ |(p.1 : ℝ)| ^ (-γ) }.Infinite }) ≤
            (((x : ℝ) - 1 : ℝ) : EReal) by
        calc _ ≤ (((x : ℝ) - 1 : ℝ) : EReal) + 1 := add_le_add_left hs 1
          _ = ((x : ℝ) : EReal) := by
            change (((x : ℝ) - 1 : ℝ) : EReal) + ((1 : ℝ) : EReal) = _
            rw [← EReal.coe_add, sub_add_cancel]
      refine erealSup_le fun γ hγ ↦ EReal.coe_le_coe_iff.mpr ?_
      by_contra! hgt
      have hγ1 : 1 < γ := by linarith
      let μ : ℝ := ((x : ℝ) + (γ + 1)) / 2
      have hinf_μ : { r : ℚ | |θ - (r : ℝ)| < (r.den : ℝ) ^ (-μ) }.Infinite :=
        h_fwd γ hγ1 hγ μ (by dsimp [μ]; linarith) (by dsimp [μ]; linarith)
      have hle_exp : ENNReal.ofReal μ ≤ TauCeti.irrationalityExponent θ := by
        rw [TauCeti.irrationalityExponent_eq_iSup_infinite]
        exact le_iSup₂_of_le μ hinf_μ le_rfl
      rw [hR] at hle_exp
      have hμ_le : μ ≤ (x : ℝ) :=
        (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).mp hle_exp
      dsimp [μ] at hμ_le
      linarith
  · rw [TauCeti.irrationalityExponent_eq_iSup_infinite]
    induction hL : sSup ((fun γ : ℝ ↦ (γ : EReal)) '' { γ : ℝ |
        { p : ℤ × ℤ |
          p.1 ≠ 0 ∧ |θ * (p.1 : ℝ) - (p.2 : ℝ)| ≤ |(p.1 : ℝ)| ^ (-γ) }.Infinite })
        using EReal.rec with
    | bot =>
      rw [← regularDiophantineExponent_eq_sSup_infinite hθ] at hL
      have hbot : (1 : EReal) ≤ ⊥ := hL ▸ h1_le
      exact absurd hbot (not_le_of_gt (EReal.bot_lt_coe 1))
    | top =>
      change _ ≤ (⊤ : EReal) + ((1 : ℝ) : EReal)
      rw [EReal.top_add_coe]
      exact le_top
    | coe w =>
      have hw1 : 1 ≤ w := by
        rw [← regularDiophantineExponent_eq_sSup_infinite hθ] at hL
        exact EReal.coe_le_coe_iff.mp (hL ▸ h1_le)
      have hw_add : (w : EReal) + 1 = ((w + 1 : ℝ) : EReal) := by
        change (w : EReal) + ((1 : ℝ) : EReal) = _
        rw [← EReal.coe_add]
      rw [hw_add]
      suffices hsup_le : (⨆ (p : ℝ) (_ : { r : ℚ | |θ - (r : ℝ)| < (r.den : ℝ) ^ (-p) }.Infinite),
          ENNReal.ofReal p) ≤ ENNReal.ofReal (w + 1) by
        set A := ⨆ (p : ℝ) (_ : { r : ℚ | |θ - (r : ℝ)| < (r.den : ℝ) ^ (-p) }.Infinite),
          ENNReal.ofReal p
        induction hA : A using ENNReal.recTopCoe with
        | top =>
          rw [hA] at hsup_le
          exact absurd (top_le_iff.mp hsup_le) ENNReal.ofReal_ne_top
        | coe y =>
          rw [hA] at hsup_le
          have hy_le : (y : ℝ) ≤ w + 1 := by
            have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup_le
            rwa [ENNReal.toReal_ofReal (by linarith), ENNReal.coe_toReal] at h1
          exact EReal.coe_le_coe_iff.mpr hy_le
      refine iSup₂_le fun μ hμ_inf ↦ ?_
      by_cases hμ2 : μ ≤ 2
      · exact ENNReal.ofReal_le_ofReal (by linarith)
      · have hμ2' : 2 < μ := lt_of_not_ge hμ2
        have hmem_w : μ - 1 ∈ { γ : ℝ |
            { p : ℤ × ℤ |
              p.1 ≠ 0 ∧ |θ * (p.1 : ℝ) - (p.2 : ℝ)| ≤ |(p.1 : ℝ)| ^ (-γ) }.Infinite } :=
          h_rev μ hμ2' hμ_inf
        have hle_w : ((μ - 1 : ℝ) : EReal) ≤ (w : EReal) := hL ▸ le_erealSup_of_mem hmem_w
        have hμ_le : μ - 1 ≤ w := EReal.coe_le_coe_iff.mp hle_w
        exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Equation (3)** (`\label{eq:omega_of_a_number_vs_its_continued_fraction}`,
`weak_exp_real_number.tex:L300`): for every irrational $\theta \in \mathbb{R}$,
$\omega(\theta) + 1 = 2 + \limsup_{k \to +\infty} \frac{\ln a_{k+1}}{\ln q_k}$ (where
`θ.partialQuotient k` is $a_{k+1}$ and `(θ.convergent k).den` is $q_k$). -/
theorem regularDiophantineExponent_eq_one_add_limsup {θ : ℝ} (hθ : Irrational θ) :
    regularDiophantineExponent θ + 1 =
      (2 + limsup (fun k : ℕ ↦
        ENNReal.ofReal (Real.log (θ.partialQuotient k : ℝ) /
          Real.log ((θ.convergent k).den : ℝ))) atTop).toEReal := by
  rw [regularDiophantineExponent_add_one_eq_irrationalityExponent hθ,
    hθ.irrationalityExponent_eq_two_add_limsup]
  congr 3
  ext k
  rw [Real.cast_partialQuotient_of_not_terminatedAt (hθ.not_of_terminatedAt k)]
  cases hget : (GenContFract.of θ).partDens.get? k with
  | none =>
    exfalso
    have ht : (GenContFract.of θ).TerminatedAt k := by
      rw [GenContFract.TerminatedAt, Stream'.Seq.TerminatedAt]
      simpa [GenContFract.partDens] using hget
    exact hθ.not_of_terminatedAt k ht
  | some b => simp

/-- Section 6 (`weak_exp_real_number.tex:L897`): if an irrational real number $\theta$ has bounded
partial quotients, then $\omega(\theta) = 1$. -/
theorem regularDiophantineExponent_eq_one_of_hasBoundedPartialQuotients {θ : ℝ}
    (h : θ.HasBoundedPartialQuotients) :
    regularDiophantineExponent θ = 1 := by
  have hba : TauCeti.BadlyApproximable θ :=
    TauCeti.badlyApproximable_iff_hasBoundedPartialQuotients.mpr h
  have hirr_exp : TauCeti.irrationalityExponent θ = 2 := hba.irrationalityExponent_eq
  have hadd := regularDiophantineExponent_add_one_eq_irrationalityExponent h.irrational
  have h2_to : (2 : ℝ≥0∞).toEReal = ((2 : ℝ) : EReal) := rfl
  rw [hirr_exp, h2_to] at hadd
  have h1_le : (1 : EReal) ≤ regularDiophantineExponent θ :=
    le_trans (one_le_uniformDiophantineExponent θ) (uniformDiophantineExponent_le_regular θ)
  induction hreg : regularDiophantineExponent θ using EReal.rec with
  | bot =>
    rw [hreg] at h1_le
    exact absurd h1_le (not_le_of_gt (EReal.bot_lt_coe 1))
  | top =>
    rw [hreg] at hadd
    change (⊤ : EReal) + ((1 : ℝ) : EReal) = ((2 : ℝ) : EReal) at hadd
    rw [EReal.top_add_coe] at hadd
    exact absurd hadd (EReal.top_ne_coe 2)
  | coe r =>
    rw [hreg] at hadd
    change (r : EReal) + ((1 : ℝ) : EReal) = ((2 : ℝ) : EReal) at hadd
    rw [← EReal.coe_add, EReal.coe_eq_coe_iff] at hadd
    have hr_eq : r = 1 := by linarith
    simp [hr_eq]

end Papers.arxiv_2507_03554
