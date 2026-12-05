module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Babu G. V. R., Alemayehu Negash, Meaza
   Bogale, "Common Fixed Points of Cq-Commuting Maps via Generalized Gregus-Type Inequalities",
   arXiv:2507.02881 (v1), https://arxiv.org/abs/2507.02881v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02881.Defs

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Common Fixed Point Theorems for Four Maps under Quadratic Contraction Conditions

This module formalizes the four-map quadratic contraction framework of Taş, Telci, and Fisher
(1996, Theorem 1.3) and Kameswari (2008, Theorem 1.5; Babu and Kameswari, 2004), establishing
existence and uniqueness of a common fixed point for four self-mappings $A, B, S, T$ on a metric
space under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2507_02881.SatisfiesQuadraticContraction`: the quadratic contraction inequality
  with parameters $c_1, c_2, c_3 \ge 0$, $c_1 + 2 c_2 < 1$, and $c_1 + c_3 < 1$.
- `Papers.arxiv_2507_02881.kameswari_commonFixedPt`: Theorem 1.5 (Kameswari, 2008), proving
  existence and uniqueness of a common fixed point when $(A, S)$ and $(B, T)$ are weakly
  compatible and one of $A(Y), B(Y), S(Y), T(Y)$ is complete.
- `Papers.arxiv_2507_02881.tas_telci_fisher_commonFixedPt`: Theorem 1.3 (Taş, Telci, and
  Fisher, 1996), proving existence and uniqueness of a common fixed point on a complete metric
  space when $(A, S)$ and $(B, T)$ are sequentially compatible and one of $A, B, S, T$ is
  continuous.

## Source correspondence

- `Common_Fixed_Points_of_Cq-Commuting_Maps.tex`
  (`arXiv:2507.02881v1`), Section 1 (Theorem 1.3 and Theorem 1.5).

## Formalization Notes

- In Theorem 1.5, the paper prints "compatible" in condition (iii) while stating on the preceding
  line that compatibility is relaxed to weak compatibility and invoking Theorem 1.5 under weak
  compatibility in the proof of Theorem 2.1. Here Theorem 1.5 is formalized with the intended
  weak compatibility hypothesis, and Theorem 1.3 is derived under sequential compatibility.
-/

@[expose] public section

namespace Papers.arxiv_2507_02881

open Filter Function Set Topology

section QuadraticContraction

/-- The quadratic contraction condition of Taş, Telci, and Fisher (1996) and Kameswari (2008) for
four self-mappings $A, B, S, T$ on a pseudometric space $Y$. -/
def SatisfiesQuadraticContraction {Y : Type*} [PseudoMetricSpace Y]
    (A B S T : Y → Y) (c₁ c₂ c₃ : ℝ) : Prop :=
  0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃ ∧ c₁ + 2 * c₂ < 1 ∧ c₁ + c₃ < 1 ∧
    ∀ x y : Y,
      dist (A x) (B y) ^ 2 ≤
        c₁ * max (max (dist (S x) (A x) ^ 2) (dist (T y) (B y) ^ 2))
            (dist (S x) (T y) ^ 2) +
          c₂ * max (dist (S x) (A x) * dist (S x) (B y))
              (dist (T y) (B y) * dist (T y) (A x)) +
          c₃ * dist (S x) (B y) * dist (T y) (A x)

/-- Unfolding identity for `SatisfiesQuadraticContraction`. -/
lemma satisfiesQuadraticContraction_def {Y : Type*} [PseudoMetricSpace Y]
    (A B S T : Y → Y) (c₁ c₂ c₃ : ℝ) :
    SatisfiesQuadraticContraction A B S T c₁ c₂ c₃ =
      (0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃ ∧ c₁ + 2 * c₂ < 1 ∧ c₁ + c₃ < 1 ∧
        ∀ x y : Y,
          dist (A x) (B y) ^ 2 ≤
            c₁ * max (max (dist (S x) (A x) ^ 2) (dist (T y) (B y) ^ 2))
                (dist (S x) (T y) ^ 2) +
              c₂ * max (dist (S x) (A x) * dist (S x) (B y))
                  (dist (T y) (B y) * dist (T y) (A x)) +
              c₃ * dist (S x) (B y) * dist (T y) (A x)) :=
  rfl

/-- Symmetry of `SatisfiesQuadraticContraction` under swapping $(A, S)$ with $(B, T)$. -/
theorem SatisfiesQuadraticContraction.symm {Y : Type*} [PseudoMetricSpace Y]
    {A B S T : Y → Y} {c₁ c₂ c₃ : ℝ}
    (h : SatisfiesQuadraticContraction A B S T c₁ c₂ c₃) :
    SatisfiesQuadraticContraction B A T S c₁ c₂ c₃ := by
  rcases h with ⟨hc₁, hc₂, hc₃, h12, h13, hineq⟩
  refine ⟨hc₁, hc₂, hc₃, h12, h13, fun x y ↦ ?_⟩
  have hxy := hineq y x
  rw [dist_comm (A y) (B x), dist_comm (S y) (T x), max_comm (dist (S y) (A y) ^ 2),
    max_comm (dist (S y) (A y) * dist (S y) (B x)), mul_assoc c₃, mul_comm (dist (S y) (B x)),
    ← mul_assoc c₃] at hxy
  exact hxy

private lemma sq_le_of_quad_step {c₁ c₂ d₀ d₁ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (h12 : c₁ + 2 * c₂ < 1) (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁)
    (hstep : d₁ ^ 2 ≤ c₁ * max (d₁ ^ 2) (d₀ ^ 2) + c₂ * (d₀ * (d₀ + d₁))) :
    d₁ ≤ Real.sqrt (c₁ + 2 * c₂) * d₀ := by
  have hle : d₁ ≤ d₀ := by
    by_contra! hgt
    have hd₁_pos : 0 < d₁ := lt_of_le_of_lt hd₀ hgt
    have hmax : max (d₁ ^ 2) (d₀ ^ 2) = d₁ ^ 2 := max_eq_left (by nlinarith)
    have hprod : d₀ * (d₀ + d₁) ≤ 2 * d₁ ^ 2 := by nlinarith
    rw [hmax] at hstep
    have hlt : (c₁ + 2 * c₂) * d₁ ^ 2 < 1 * d₁ ^ 2 :=
      mul_lt_mul_of_pos_right h12 (sq_pos_of_pos hd₁_pos)
    nlinarith
  have hmax : max (d₁ ^ 2) (d₀ ^ 2) = d₀ ^ 2 := max_eq_right (by nlinarith)
  have hprod : d₀ * (d₀ + d₁) ≤ 2 * d₀ ^ 2 := by nlinarith
  rw [hmax] at hstep
  have hsq : d₁ ^ 2 ≤ (Real.sqrt (c₁ + 2 * c₂) * d₀) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    nlinarith
  by_contra! hgt
  have hsq_lt : (Real.sqrt (c₁ + 2 * c₂) * d₀) ^ 2 < d₁ ^ 2 := by
    have hr_nonneg : 0 ≤ Real.sqrt (c₁ + 2 * c₂) * d₀ :=
      mul_nonneg (Real.sqrt_nonneg _) hd₀
    nlinarith
  linarith

private noncomputable def jungckPair {Y : Type*} {A B S T : Y → Y}
    (hAT : range A ⊆ range T) (hBS : range B ⊆ range S) (x₀ : Y) : ℕ → Y × Y
  | 0 => (x₀, A x₀)
  | n + 1 =>
    if Even (n + 1) then
      let prev := jungckPair hAT hBS x₀ n
      let xNext := Classical.choose (hBS ⟨prev.1, rfl⟩)
      (xNext, A xNext)
    else
      let prev := jungckPair hAT hBS x₀ n
      let xNext := Classical.choose (hAT ⟨prev.1, rfl⟩)
      (xNext, B xNext)

private lemma jungckPair_even {Y : Type*} {A B S T : Y → Y}
    (hAT : range A ⊆ range T) (hBS : range B ⊆ range S) (x₀ : Y) (k : ℕ) :
    (jungckPair hAT hBS x₀ (2 * k)).2 = A (jungckPair hAT hBS x₀ (2 * k)).1 := by
  cases k with
  | zero => rfl
  | succ k =>
    have heq : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
    have hev : Even ((2 * k + 1) + 1) := ⟨k + 1, by ring⟩
    rw [heq]
    simp [jungckPair, hev]

private lemma jungckPair_odd {Y : Type*} {A B S T : Y → Y}
    (hAT : range A ⊆ range T) (hBS : range B ⊆ range S) (x₀ : Y) (k : ℕ) :
    (jungckPair hAT hBS x₀ (2 * k + 1)).2 = B (jungckPair hAT hBS x₀ (2 * k + 1)).1 := by
  have hodd : ¬ Even (2 * k + 1) := by rintro ⟨r, hr⟩; omega
  simp [jungckPair, hodd]

private lemma jungckPair_T_odd {Y : Type*} {A B S T : Y → Y}
    (hAT : range A ⊆ range T) (hBS : range B ⊆ range S) (x₀ : Y) (k : ℕ) :
    T (jungckPair hAT hBS x₀ (2 * k + 1)).1 = (jungckPair hAT hBS x₀ (2 * k)).2 := by
  have hodd : ¬ Even (2 * k + 1) := by rintro ⟨r, hr⟩; omega
  have hspec := Classical.choose_spec (hAT ⟨(jungckPair hAT hBS x₀ (2 * k)).1, rfl⟩)
  simpa [jungckPair, hodd, jungckPair_even] using hspec

private lemma jungckPair_S_even_succ {Y : Type*} {A B S T : Y → Y}
    (hAT : range A ⊆ range T) (hBS : range B ⊆ range S) (x₀ : Y) (k : ℕ) :
    S (jungckPair hAT hBS x₀ (2 * k + 2)).1 = (jungckPair hAT hBS x₀ (2 * k + 1)).2 := by
  have hev : Even (2 * k + 1 + 1) := ⟨k + 1, by ring⟩
  have hspec := Classical.choose_spec (hBS ⟨(jungckPair hAT hBS x₀ (2 * k + 1)).1, rfl⟩)
  simpa [jungckPair, hev, jungckPair_odd] using hspec

private lemma jungckPair_step_odd {Y : Type*} [PseudoMetricSpace Y] {A B S T : Y → Y}
    {c₁ c₂ c₃ : ℝ} (hAT : range A ⊆ range T) (hBS : range B ⊆ range S)
    (hcontr : SatisfiesQuadraticContraction A B S T c₁ c₂ c₃) (x₀ : Y) (k : ℕ) :
    dist (jungckPair hAT hBS x₀ (2 * k + 1)).2 (jungckPair hAT hBS x₀ (2 * k + 2)).2 ≤
      Real.sqrt (c₁ + 2 * c₂) *
        dist (jungckPair hAT hBS x₀ (2 * k)).2 (jungckPair hAT hBS x₀ (2 * k + 1)).2 := by
  rcases hcontr with ⟨hc₁, hc₂, hc₃, h12, _, hineq⟩
  set y₀ := (jungckPair hAT hBS x₀ (2 * k)).2
  set y₁ := (jungckPair hAT hBS x₀ (2 * k + 1)).2
  set y₂ := (jungckPair hAT hBS x₀ (2 * k + 2)).2
  have heq2 : 2 * k + 2 = 2 * (k + 1) := by ring
  have hSx : S (jungckPair hAT hBS x₀ (2 * k + 2)).1 = y₁ := jungckPair_S_even_succ hAT hBS x₀ k
  have hAx : A (jungckPair hAT hBS x₀ (2 * k + 2)).1 = y₂ := by
    simpa [y₂, heq2] using (jungckPair_even hAT hBS x₀ (k + 1)).symm
  have hTy : T (jungckPair hAT hBS x₀ (2 * k + 1)).1 = y₀ := jungckPair_T_odd hAT hBS x₀ k
  have hBy : B (jungckPair hAT hBS x₀ (2 * k + 1)).1 = y₁ :=
    (jungckPair_odd hAT hBS x₀ k).symm
  have hraw := hineq (jungckPair hAT hBS x₀ (2 * k + 2)).1 (jungckPair hAT hBS x₀ (2 * k + 1)).1
  simp only [hSx, hAx, hTy, hBy, dist_self, mul_zero, zero_mul, add_zero] at hraw
  rw [dist_comm y₂ y₁, dist_comm y₁ y₀] at hraw
  have hmax0 : max (0 : ℝ) (dist y₀ y₁ * dist y₀ y₂) = dist y₀ y₁ * dist y₀ y₂ :=
    max_eq_right (mul_nonneg dist_nonneg dist_nonneg)
  have hmax1 : max (max (dist y₁ y₂ ^ 2) (dist y₀ y₁ ^ 2)) (dist y₀ y₁ ^ 2) =
      max (dist y₁ y₂ ^ 2) (dist y₀ y₁ ^ 2) := max_eq_left (le_max_right _ _)
  rw [hmax0, hmax1] at hraw
  have htri : dist y₀ y₂ ≤ dist y₀ y₁ + dist y₁ y₂ := dist_triangle y₀ y₁ y₂
  have hmul : c₂ * (dist y₀ y₁ * dist y₀ y₂) ≤ c₂ * (dist y₀ y₁ * (dist y₀ y₁ + dist y₁ y₂)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htri dist_nonneg) hc₂
  have hstep : dist y₁ y₂ ^ 2 ≤
      c₁ * max (dist y₁ y₂ ^ 2) (dist y₀ y₁ ^ 2) + c₂ * (dist y₀ y₁ * (dist y₀ y₁ + dist y₁ y₂)) :=
    hraw.trans (add_le_add_right hmul _)
  exact sq_le_of_quad_step hc₁ hc₂ h12 dist_nonneg dist_nonneg hstep

private lemma jungckPair_step_even {Y : Type*} [PseudoMetricSpace Y] {A B S T : Y → Y}
    {c₁ c₂ c₃ : ℝ} (hAT : range A ⊆ range T) (hBS : range B ⊆ range S)
    (hcontr : SatisfiesQuadraticContraction A B S T c₁ c₂ c₃) (x₀ : Y) (k : ℕ) :
    dist (jungckPair hAT hBS x₀ (2 * k + 2)).2 (jungckPair hAT hBS x₀ (2 * k + 3)).2 ≤
      Real.sqrt (c₁ + 2 * c₂) *
        dist (jungckPair hAT hBS x₀ (2 * k + 1)).2 (jungckPair hAT hBS x₀ (2 * k + 2)).2 := by
  rcases hcontr with ⟨hc₁, hc₂, hc₃, h12, _, hineq⟩
  set y₁ := (jungckPair hAT hBS x₀ (2 * k + 1)).2
  set y₂ := (jungckPair hAT hBS x₀ (2 * k + 2)).2
  set y₃ := (jungckPair hAT hBS x₀ (2 * k + 3)).2
  have heq2 : 2 * k + 2 = 2 * (k + 1) := by ring
  have heq3 : 2 * k + 3 = 2 * (k + 1) + 1 := by ring
  have hSx : S (jungckPair hAT hBS x₀ (2 * k + 2)).1 = y₁ := jungckPair_S_even_succ hAT hBS x₀ k
  have hAx : A (jungckPair hAT hBS x₀ (2 * k + 2)).1 = y₂ := by
    simpa [y₂, heq2] using (jungckPair_even hAT hBS x₀ (k + 1)).symm
  have hTy : T (jungckPair hAT hBS x₀ (2 * k + 3)).1 = y₂ := by
    simpa [y₂, heq2, heq3] using jungckPair_T_odd hAT hBS x₀ (k + 1)
  have hBy : B (jungckPair hAT hBS x₀ (2 * k + 3)).1 = y₃ := by
    simpa [y₃, heq3] using (jungckPair_odd hAT hBS x₀ (k + 1)).symm
  have hraw := hineq (jungckPair hAT hBS x₀ (2 * k + 2)).1 (jungckPair hAT hBS x₀ (2 * k + 3)).1
  simp only [hSx, hAx, hTy, hBy, dist_self, mul_zero, add_zero] at hraw
  have hmax0 : max (dist y₁ y₂ * dist y₁ y₃) 0 = dist y₁ y₂ * dist y₁ y₃ :=
    max_eq_left (mul_nonneg dist_nonneg dist_nonneg)
  have hmax1 : max (max (dist y₁ y₂ ^ 2) (dist y₂ y₃ ^ 2)) (dist y₁ y₂ ^ 2) =
      max (dist y₂ y₃ ^ 2) (dist y₁ y₂ ^ 2) := by
    rw [max_eq_left (le_max_left _ _), max_comm]
  rw [hmax0, hmax1] at hraw
  have htri : dist y₁ y₃ ≤ dist y₁ y₂ + dist y₂ y₃ := dist_triangle y₁ y₂ y₃
  have hmul : c₂ * (dist y₁ y₂ * dist y₁ y₃) ≤ c₂ * (dist y₁ y₂ * (dist y₁ y₂ + dist y₂ y₃)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htri dist_nonneg) hc₂
  have hstep : dist y₂ y₃ ^ 2 ≤
      c₁ * max (dist y₂ y₃ ^ 2) (dist y₁ y₂ ^ 2) + c₂ * (dist y₁ y₂ * (dist y₁ y₂ + dist y₂ y₃)) :=
    hraw.trans (add_le_add_right hmul _)
  exact sq_le_of_quad_step hc₁ hc₂ h12 dist_nonneg dist_nonneg hstep

private lemma cauchySeq_jungckPair {Y : Type*} [PseudoMetricSpace Y] {A B S T : Y → Y}
    {c₁ c₂ c₃ : ℝ} (hAT : range A ⊆ range T) (hBS : range B ⊆ range S)
    (hcontr : SatisfiesQuadraticContraction A B S T c₁ c₂ c₃) (x₀ : Y) :
    CauchySeq (fun n ↦ (jungckPair hAT hBS x₀ n).2) := by
  let y : ℕ → Y := fun n ↦ (jungckPair hAT hBS x₀ n).2
  let r : ℝ := Real.sqrt (c₁ + 2 * c₂)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_lt_one : r < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith [hcontr.2.2.2.1])
  have hstep : ∀ n : ℕ, dist (y (n + 2)) (y (n + 3)) ≤ r * dist (y (n + 1)) (y (n + 2)) := by
    intro n
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · simpa [y, r, two_mul] using jungckPair_step_even hAT hBS hcontr x₀ k
    · have heq1 : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
      have heq2 : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by ring
      have heq3 : 2 * k + 1 + 3 = 2 * (k + 1) + 2 := by ring
      rw [heq1, heq2, heq3]
      exact jungckPair_step_odd hAT hBS hcontr x₀ (k + 1)
  have hcauchy_shift : CauchySeq (fun n ↦ y (n + 1)) := by
    refine cauchySeq_of_le_geometric r (dist (y 1) (y 2)) hr_lt_one fun n ↦ ?_
    induction n with
    | zero => simp
    | succ n ih =>
      calc dist (y (n + 1 + 1)) (y (n + 1 + 2))
          ≤ r * dist (y (n + 1)) (y (n + 2)) := hstep n
        _ ≤ r * (dist (y 1) (y 2) * r ^ n) := mul_le_mul_of_nonneg_left ih hr_nonneg
        _ = dist (y 1) (y 2) * r ^ (n + 1) := by ring
  rw [Metric.cauchySeq_iff] at hcauchy_shift ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hcauchy_shift ε hε
  refine ⟨N + 1, fun m hm n hn ↦ ?_⟩
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ m)
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ n)
  rw [add_comm 1 m', add_comm 1 n']
  exact hN m' (by omega) n' (by omega)

private lemma commonFixedPt_unique {Y : Type*} [MetricSpace Y] {A B S T : Y → Y}
    {c₁ c₂ c₃ : ℝ} (hcontr : SatisfiesQuadraticContraction A B S T c₁ c₂ c₃)
    {z w : Y} (hz : A z = z ∧ B z = z ∧ S z = z ∧ T z = z)
    (hw : A w = w ∧ B w = w ∧ S w = w ∧ T w = w) : z = w := by
  rcases hcontr with ⟨hc₁, hc₂, hc₃, _, h13, hineq⟩
  rcases hz with ⟨hAz, _, hSz, _⟩
  rcases hw with ⟨_, hBw, _, hTw⟩
  have hraw := hineq z w
  rw [hAz, hSz, hBw, hTw, dist_self, zero_mul, dist_comm w z, dist_self, zero_mul, max_self,
    max_self, mul_zero, add_zero] at hraw
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    max_eq_right (sq_nonneg _)] at hraw
  have hsq_zero : dist z w ^ 2 = 0 := by
    by_contra hne
    have hpos : 0 < dist z w ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
    have hstrict : (c₁ + c₃) * dist z w ^ 2 < 1 * dist z w ^ 2 :=
      mul_lt_mul_of_pos_right h13 hpos
    nlinarith [sq_nonneg (dist z w)]
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)

private lemma tendsto_two_mul : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
  Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) (fun b ↦ ⟨b, by omega⟩)

private lemma tendsto_two_mul_add_one : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
  Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) (fun b ↦ ⟨b, by omega⟩)

private lemma exists_commonFixedPt_of_tendsto_range_S {Y : Type*} [MetricSpace Y]
    {A B S T : Y → Y} {c₁ c₂ c₃ : ℝ}
    (hAT : range A ⊆ range T) (hBS : range B ⊆ range S)
    (hcontr : SatisfiesQuadraticContraction A B S T c₁ c₂ c₃)
    (hwAS : Function.WeaklyCompatible A S) (hwBT : Function.WeaklyCompatible B T)
    (x₀ : Y) {z : Y} (hzS : z ∈ range S)
    (hlim : Tendsto (fun n ↦ (jungckPair hAT hBS x₀ n).2) atTop (𝓝 z)) :
    ∃ w : Y, A w = w ∧ B w = w ∧ S w = w ∧ T w = w := by
  rcases hcontr with ⟨hc₁, hc₂, hc₃, h12, h13, hineq⟩
  rcases hzS with ⟨u, hu⟩
  let y : ℕ → Y := fun n ↦ (jungckPair hAT hBS x₀ n).2
  have hlim_even : Tendsto (fun k ↦ y (2 * k)) atTop (𝓝 z) := hlim.comp tendsto_two_mul
  have hlim_odd : Tendsto (fun k ↦ y (2 * k + 1)) atTop (𝓝 z) := hlim.comp tendsto_two_mul_add_one
  have hAu : A u = z := by
    have hbound : ∀ k : ℕ,
        dist (A u) (y (2 * k + 1)) ^ 2 ≤
          c₁ * max (max (dist z (A u) ^ 2) (dist (y (2 * k)) (y (2 * k + 1)) ^ 2))
              (dist z (y (2 * k)) ^ 2) +
            c₂ * max (dist z (A u) * dist z (y (2 * k + 1)))
                (dist (y (2 * k)) (y (2 * k + 1)) * dist (y (2 * k)) (A u)) +
            c₃ * dist z (y (2 * k + 1)) * dist (y (2 * k)) (A u) := by
      intro k
      have hraw := hineq u (jungckPair hAT hBS x₀ (2 * k + 1)).1
      dsimp only [y]
      rw [hu, jungckPair_T_odd hAT hBS x₀ k, ← jungckPair_odd hAT hBS x₀ k] at hraw
      exact hraw
    have hlhs : Tendsto (fun k ↦ dist (A u) (y (2 * k + 1)) ^ 2) atTop (𝓝 (dist (A u) z ^ 2)) :=
      (((tendsto_const_nhds (x := A u)).dist hlim_odd).pow 2)
    have hrhs : Tendsto (fun k ↦
        c₁ * max (max (dist z (A u) ^ 2) (dist (y (2 * k)) (y (2 * k + 1)) ^ 2))
            (dist z (y (2 * k)) ^ 2) +
          c₂ * max (dist z (A u) * dist z (y (2 * k + 1)))
              (dist (y (2 * k)) (y (2 * k + 1)) * dist (y (2 * k)) (A u)) +
          c₃ * dist z (y (2 * k + 1)) * dist (y (2 * k)) (A u))
        atTop (𝓝 (c₁ * dist z (A u) ^ 2)) := by
      have hd0 : Tendsto (fun k ↦ dist (y (2 * k)) (y (2 * k + 1))) atTop (𝓝 0) := by
        simpa using hlim_even.dist hlim_odd
      have hdz0 : Tendsto (fun k ↦ dist z (y (2 * k))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := z)).dist hlim_even
      have hdz1 : Tendsto (fun k ↦ dist z (y (2 * k + 1))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := z)).dist hlim_odd
      have hdA0 : Tendsto (fun k ↦ dist (y (2 * k)) (A u)) atTop (𝓝 (dist z (A u))) :=
        hlim_even.dist (tendsto_const_nhds (x := A u))
      have hlim_rhs :=
        (((tendsto_const_nhds (x := c₁)).mul
            (((tendsto_const_nhds (x := dist z (A u) ^ 2)).max (hd0.pow 2)).max
              (hdz0.pow 2))).add
          ((tendsto_const_nhds (x := c₂)).mul
            (((tendsto_const_nhds (x := dist z (A u))).mul hdz1).max (hd0.mul hdA0)))).add
          (((tendsto_const_nhds (x := c₃)).mul hdz1).mul hdA0)
      have hlim_val :
          c₁ * max (max (dist z (A u) ^ 2) (0 ^ 2)) (0 ^ 2) +
            c₂ * max (dist z (A u) * 0) (0 * dist z (A u)) +
            c₃ * 0 * dist z (A u) = c₁ * dist z (A u) ^ 2 := by
        simp
      rwa [hlim_val] at hlim_rhs
    have hlim_le : dist (A u) z ^ 2 ≤ c₁ * dist z (A u) ^ 2 :=
      le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hbound)
    rw [dist_comm z (A u)] at hlim_le
    have hc₁_lt : c₁ < 1 := by linarith
    have hsq_zero : dist (A u) z ^ 2 = 0 := by
      by_contra hne
      have hpos : 0 < dist (A u) z ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
      nlinarith [mul_lt_mul_of_pos_right hc₁_lt hpos]
    exact dist_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
  have hASz : A z = S z := by
    calc A z = A (S u) := by rw [hu]
      _ = S (A u) := hwAS u (hAu.trans hu.symm)
      _ = S z := by rw [hAu]
  obtain ⟨v, hv⟩ : z ∈ range T := hAT ⟨u, hAu⟩
  have hBv : B v = z := by
    have hraw := hineq u v
    rw [hAu, hu, hv, dist_self, zero_mul, mul_zero] at hraw
    have hmax1 : max (max (0 ^ 2 : ℝ) (dist z (B v) ^ 2)) (0 ^ 2) = dist z (B v) ^ 2 := by simp
    simp only [hmax1, max_self, mul_zero, add_zero] at hraw
    have hc₁_lt : c₁ < 1 := by linarith
    have hsq_zero : dist z (B v) ^ 2 = 0 := by
      by_contra hne
      have hpos : 0 < dist z (B v) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
      nlinarith [mul_lt_mul_of_pos_right hc₁_lt hpos]
    exact (dist_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)).symm
  have hBTz : B z = T z := by
    calc B z = B (T v) := by rw [hv]
      _ = T (B v) := hwBT v (hBv.trans hv.symm)
      _ = T z := by rw [hBv]
  have hAz : A z = z := by
    have hraw := hineq z v
    simp only [← hASz, hBv, hv, dist_self, zero_mul, max_self, mul_zero, add_zero,
      dist_comm z (A z), ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      max_eq_right (sq_nonneg _)] at hraw
    have hsq_zero : dist (A z) z ^ 2 = 0 := by
      by_contra hne
      have hpos : 0 < dist (A z) z ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
      have hstrict : (c₁ + c₃) * dist (A z) z ^ 2 < 1 * dist (A z) z ^ 2 :=
        mul_lt_mul_of_pos_right h13 hpos
      nlinarith [sq_nonneg (dist (A z) z)]
    exact dist_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
  have hBz : B z = z := by
    have hraw := hineq u z
    simp only [hAu, hu, ← hBTz, dist_self, zero_mul, max_self, mul_zero, add_zero,
      dist_comm (B z) z, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      max_eq_right (sq_nonneg _)] at hraw
    have hsq_zero : dist z (B z) ^ 2 = 0 := by
      by_contra hne
      have hpos : 0 < dist z (B z) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
      have hstrict : (c₁ + c₃) * dist z (B z) ^ 2 < 1 * dist z (B z) ^ 2 :=
        mul_lt_mul_of_pos_right h13 hpos
      nlinarith [sq_nonneg (dist z (B z))]
    exact (dist_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)).symm
  exact ⟨z, hAz, hBz, hASz.symm.trans hAz, hBTz.symm.trans hBz⟩

/-- **Theorem 1.5 (Kameswari, 2008; Babu and Kameswari, 2004)**:
Let $A, B, S, T : Y \to Y$ be four self-mappings on a nonempty metric space $(Y, d)$ satisfying
$A(Y) \subseteq T(Y)$, $B(Y) \subseteq S(Y)$, the quadratic contraction inequality with
$c_1, c_2, c_3 \ge 0$, $c_1 + 2 c_2 < 1$, $c_1 + c_3 < 1$, and weak compatibility of $(A, S)$ and
$(B, T)$. If at least one of $A(Y), B(Y), S(Y), T(Y)$ is complete, then $A, B, S, T$ have a unique
common fixed point in $Y$. -/
theorem kameswari_commonFixedPt {Y : Type*} [MetricSpace Y] [Nonempty Y]
    {A B S T : Y → Y} {c₁ c₂ c₃ : ℝ}
    (hAT : range A ⊆ range T) (hBS : range B ⊆ range S)
    (hcontr : SatisfiesQuadraticContraction A B S T c₁ c₂ c₃)
    (hwAS : Function.WeaklyCompatible A S) (hwBT : Function.WeaklyCompatible B T)
    (hcomp : IsComplete (range A) ∨ IsComplete (range B) ∨
      IsComplete (range S) ∨ IsComplete (range T)) :
    ∃! z : Y, A z = z ∧ B z = z ∧ S z = z ∧ T z = z := by
  obtain ⟨x₀⟩ := ‹Nonempty Y›
  have hex : ∃ z : Y, A z = z ∧ B z = z ∧ S z = z ∧ T z = z := by
    rcases hcomp with hA | hB | hS | hT
    · have hcauchy := cauchySeq_jungckPair hBS hAT hcontr.symm x₀
      have hcauchy_odd : CauchySeq (fun k ↦ (jungckPair hBS hAT x₀ (2 * k + 1)).2) :=
        hcauchy.comp_tendsto tendsto_two_mul_add_one
      obtain ⟨z, hzA, hlim_odd⟩ := cauchySeq_tendsto_of_isComplete hA (fun k ↦ by
        rw [jungckPair_odd]
        exact mem_range_self (jungckPair hBS hAT x₀ (2 * k + 1)).1) hcauchy_odd
      have hlim : Tendsto (fun n ↦ (jungckPair hBS hAT x₀ n).2) atTop (𝓝 z) :=
        tendsto_nhds_of_cauchySeq_of_subseq hcauchy tendsto_two_mul_add_one hlim_odd
      obtain ⟨w, hwB, hwA, hwT, hwS⟩ :=
        exists_commonFixedPt_of_tendsto_range_S hBS hAT hcontr.symm hwBT hwAS x₀ (hAT hzA) hlim
      exact ⟨w, hwA, hwB, hwS, hwT⟩
    · have hcauchy := cauchySeq_jungckPair hAT hBS hcontr x₀
      have hcauchy_odd : CauchySeq (fun k ↦ (jungckPair hAT hBS x₀ (2 * k + 1)).2) :=
        hcauchy.comp_tendsto tendsto_two_mul_add_one
      obtain ⟨z, hzB, hlim_odd⟩ := cauchySeq_tendsto_of_isComplete hB (fun k ↦ by
        rw [jungckPair_odd]
        exact mem_range_self (jungckPair hAT hBS x₀ (2 * k + 1)).1) hcauchy_odd
      have hlim : Tendsto (fun n ↦ (jungckPair hAT hBS x₀ n).2) atTop (𝓝 z) :=
        tendsto_nhds_of_cauchySeq_of_subseq hcauchy tendsto_two_mul_add_one hlim_odd
      exact exists_commonFixedPt_of_tendsto_range_S hAT hBS hcontr hwAS hwBT x₀ (hBS hzB) hlim
    · have hcauchy := cauchySeq_jungckPair hAT hBS hcontr x₀
      have hcauchy_odd : CauchySeq (fun k ↦ (jungckPair hAT hBS x₀ (2 * k + 1)).2) :=
        hcauchy.comp_tendsto tendsto_two_mul_add_one
      obtain ⟨z, hzS, hlim_odd⟩ := cauchySeq_tendsto_of_isComplete hS (fun k ↦ by
        rw [jungckPair_odd]
        exact hBS (mem_range_self (jungckPair hAT hBS x₀ (2 * k + 1)).1)) hcauchy_odd
      have hlim : Tendsto (fun n ↦ (jungckPair hAT hBS x₀ n).2) atTop (𝓝 z) :=
        tendsto_nhds_of_cauchySeq_of_subseq hcauchy tendsto_two_mul_add_one hlim_odd
      exact exists_commonFixedPt_of_tendsto_range_S hAT hBS hcontr hwAS hwBT x₀ hzS hlim
    · have hcauchy := cauchySeq_jungckPair hBS hAT hcontr.symm x₀
      have hcauchy_odd : CauchySeq (fun k ↦ (jungckPair hBS hAT x₀ (2 * k + 1)).2) :=
        hcauchy.comp_tendsto tendsto_two_mul_add_one
      obtain ⟨z, hzT, hlim_odd⟩ := cauchySeq_tendsto_of_isComplete hT (fun k ↦ by
        rw [jungckPair_odd]
        exact hAT (mem_range_self (jungckPair hBS hAT x₀ (2 * k + 1)).1)) hcauchy_odd
      have hlim : Tendsto (fun n ↦ (jungckPair hBS hAT x₀ n).2) atTop (𝓝 z) :=
        tendsto_nhds_of_cauchySeq_of_subseq hcauchy tendsto_two_mul_add_one hlim_odd
      obtain ⟨w, hwB, hwA, hwT, hwS⟩ :=
        exists_commonFixedPt_of_tendsto_range_S hBS hAT hcontr.symm hwBT hwAS x₀ hzT hlim
      exact ⟨w, hwA, hwB, hwS, hwT⟩
  rcases hex with ⟨z, hz⟩
  exact ⟨z, hz, fun w hw ↦ commonFixedPt_unique hcontr hw hz⟩

private lemma exists_commonFixedPt_of_continuous_S {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    {A B S T : Y → Y} {c₁ c₂ c₃ : ℝ}
    (hAT : range A ⊆ range T) (hBS : range B ⊆ range S)
    (hcontr : SatisfiesQuadraticContraction A B S T c₁ c₂ c₃)
    (hmAS : Function.MetricCompatible A S) (hmBT : Function.MetricCompatible B T)
    (hS : Continuous S) (x₀ : Y) :
    ∃ w : Y, A w = w ∧ B w = w ∧ S w = w ∧ T w = w := by
  have hcontr' := hcontr
  rcases hcontr with ⟨hc₁, hc₂, hc₃, h12, h13, hineq⟩
  let y : ℕ → Y := fun n ↦ (jungckPair hAT hBS x₀ n).2
  obtain ⟨z, hlim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_jungckPair hAT hBS hcontr' x₀)
  have hlim_even : Tendsto (fun k ↦ y (2 * k)) atTop (𝓝 z) := hlim.comp tendsto_two_mul
  have hlim_odd : Tendsto (fun k ↦ y (2 * k + 1)) atTop (𝓝 z) := hlim.comp tendsto_two_mul_add_one
  have hSA_lim : Tendsto (fun k ↦ S (A (jungckPair hAT hBS x₀ (2 * k)).1)) atTop (𝓝 (S z)) := by
    have hcomp := (hS.tendsto z).comp hlim_even
    simpa only [Function.comp_def, y, jungckPair_even] using hcomp
  have hSS_lim : Tendsto (fun k ↦ S (S (jungckPair hAT hBS x₀ (2 * k + 2)).1)) atTop (𝓝 (S z)) := by
    have hcomp := (hS.tendsto z).comp hlim_odd
    simpa only [Function.comp_def, y, jungckPair_S_even_succ] using hcomp
  have hS_lim : Tendsto (fun k ↦ S (jungckPair hAT hBS x₀ (2 * k + 2)).1) atTop (𝓝 z) := by
    simpa only [y, jungckPair_S_even_succ] using hlim_odd
  have hA_lim : Tendsto (fun k ↦ A (jungckPair hAT hBS x₀ (2 * k + 2)).1) atTop (𝓝 z) := by
    have h1 := hlim_even.comp (tendsto_add_atTop_nat 1)
    have heq2 : ∀ k : ℕ, 2 * (k + 1) = 2 * k + 2 := fun k ↦ by ring
    simpa only [Function.comp_def, y, jungckPair_even, heq2] using h1
  have hAS_lim :
      Tendsto (fun k ↦ A (S (jungckPair hAT hBS x₀ (2 * k + 2)).1)) atTop (𝓝 (S z)) := by
    have hdist0 := hmAS (fun k ↦ (jungckPair hAT hBS x₀ (2 * k + 2)).1) z hA_lim hS_lim
    have heq2 : ∀ k : ℕ, 2 * (k + 1) = 2 * k + 2 := fun k ↦ by ring
    have hSA_lim' :
        Tendsto (fun k ↦ S (A (jungckPair hAT hBS x₀ (2 * k + 2)).1)) atTop (𝓝 (S z)) := by
      simpa only [Function.comp_def, heq2] using hSA_lim.comp (tendsto_add_atTop_nat 1)
    exact (Metric.EquivSeq.tendsto_iff hdist0).mpr hSA_lim'
  have hSz : S z = z := by
    have hbound : ∀ k : ℕ,
        dist (A (S (jungckPair hAT hBS x₀ (2 * k + 2)).1)) (y (2 * k + 1)) ^ 2 ≤
          c₁ * max (max
              (dist (S (S (jungckPair hAT hBS x₀ (2 * k + 2)).1))
                (A (S (jungckPair hAT hBS x₀ (2 * k + 2)).1)) ^ 2)
              (dist (y (2 * k)) (y (2 * k + 1)) ^ 2))
            (dist (S (S (jungckPair hAT hBS x₀ (2 * k + 2)).1)) (y (2 * k)) ^ 2) +
          c₂ * max
            (dist (S (S (jungckPair hAT hBS x₀ (2 * k + 2)).1))
                (A (S (jungckPair hAT hBS x₀ (2 * k + 2)).1)) *
              dist (S (S (jungckPair hAT hBS x₀ (2 * k + 2)).1)) (y (2 * k + 1)))
            (dist (y (2 * k)) (y (2 * k + 1)) *
              dist (y (2 * k)) (A (S (jungckPair hAT hBS x₀ (2 * k + 2)).1))) +
          c₃ * dist (S (S (jungckPair hAT hBS x₀ (2 * k + 2)).1)) (y (2 * k + 1)) *
            dist (y (2 * k)) (A (S (jungckPair hAT hBS x₀ (2 * k + 2)).1)) := by
      intro k
      have hraw := hineq (S (jungckPair hAT hBS x₀ (2 * k + 2)).1)
        (jungckPair hAT hBS x₀ (2 * k + 1)).1
      dsimp only [y]
      rw [jungckPair_T_odd hAT hBS x₀ k, ← jungckPair_odd hAT hBS x₀ k] at hraw
      exact hraw
    have hd1 : Tendsto (fun k ↦
        dist (S (S (jungckPair hAT hBS x₀ (2 * k + 2)).1))
          (A (S (jungckPair hAT hBS x₀ (2 * k + 2)).1))) atTop (𝓝 0) := by
      simpa using hSS_lim.dist hAS_lim
    have hd2 : Tendsto (fun k ↦ dist (y (2 * k)) (y (2 * k + 1))) atTop (𝓝 0) := by
      simpa using hlim_even.dist hlim_odd
    have hrhs :=
      (((tendsto_const_nhds (x := c₁)).mul
          (((hd1.pow 2).max (hd2.pow 2)).max ((hSS_lim.dist hlim_even).pow 2))).add
        ((tendsto_const_nhds (x := c₂)).mul
          ((hd1.mul (hSS_lim.dist hlim_odd)).max (hd2.mul (hlim_even.dist hAS_lim))))).add
        (((tendsto_const_nhds (x := c₃)).mul (hSS_lim.dist hlim_odd)).mul (hlim_even.dist hAS_lim))
    have hlim_val :
        c₁ * max (max ((0 : ℝ) ^ 2) (0 ^ 2)) (dist (S z) z ^ 2) +
          c₂ * max (0 * dist (S z) z) (0 * dist z (S z)) +
          c₃ * dist (S z) z * dist z (S z) = (c₁ + c₃) * dist (S z) z ^ 2 := by
      have hmax1 : max (max ((0 : ℝ) ^ 2) (0 ^ 2)) (dist (S z) z ^ 2) = dist (S z) z ^ 2 := by
        simp
      have hmax2 : max ((0 : ℝ) * dist (S z) z) (0 * dist z (S z)) = 0 := by simp
      rw [hmax1, hmax2, dist_comm z (S z)]
      ring
    rw [hlim_val] at hrhs
    have hlim_le := le_of_tendsto_of_tendsto ((hAS_lim.dist hlim_odd).pow 2) hrhs
      (Eventually.of_forall hbound)
    have hsq_zero : dist (S z) z ^ 2 = 0 := by
      by_contra hne
      have hpos : 0 < dist (S z) z ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
      nlinarith [mul_lt_mul_of_pos_right h13 hpos]
    exact dist_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
  exact exists_commonFixedPt_of_tendsto_range_S hAT hBS
    ⟨hc₁, hc₂, hc₃, h12, h13, hineq⟩ hmAS.weaklyCompatible hmBT.weaklyCompatible
    x₀ ⟨z, hSz⟩ hlim

private lemma exists_commonFixedPt_of_continuous_A {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    {A B S T : Y → Y} {c₁ c₂ c₃ : ℝ}
    (hAT : range A ⊆ range T) (hBS : range B ⊆ range S)
    (hcontr : SatisfiesQuadraticContraction A B S T c₁ c₂ c₃)
    (hmAS : Function.MetricCompatible A S) (hmBT : Function.MetricCompatible B T)
    (hA : Continuous A) (x₀ : Y) :
    ∃ w : Y, A w = w ∧ B w = w ∧ S w = w ∧ T w = w := by
  have hcontr' := hcontr
  rcases hcontr with ⟨hc₁, hc₂, hc₃, h12, h13, hineq⟩
  let y : ℕ → Y := fun n ↦ (jungckPair hAT hBS x₀ n).2
  obtain ⟨z, hlim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_jungckPair hAT hBS hcontr' x₀)
  have hlim_even : Tendsto (fun k ↦ y (2 * k)) atTop (𝓝 z) := hlim.comp tendsto_two_mul
  have hlim_odd : Tendsto (fun k ↦ y (2 * k + 1)) atTop (𝓝 z) := hlim.comp tendsto_two_mul_add_one
  have hS_lim : Tendsto (fun k ↦ S (jungckPair hAT hBS x₀ (2 * k + 2)).1) atTop (𝓝 z) := by
    simpa only [y, jungckPair_S_even_succ] using hlim_odd
  have hA_lim : Tendsto (fun k ↦ A (jungckPair hAT hBS x₀ (2 * k + 2)).1) atTop (𝓝 z) := by
    have h1 := hlim_even.comp (tendsto_add_atTop_nat 1)
    have heq2 : ∀ k : ℕ, 2 * (k + 1) = 2 * k + 2 := fun k ↦ by ring
    simpa only [Function.comp_def, y, jungckPair_even, heq2] using h1
  have hAA_lim : Tendsto (fun k ↦ A (A (jungckPair hAT hBS x₀ (2 * k + 2)).1)) atTop (𝓝 (A z)) :=
    (hA.tendsto z).comp hA_lim
  have hAS_lim : Tendsto (fun k ↦ A (S (jungckPair hAT hBS x₀ (2 * k + 2)).1)) atTop (𝓝 (A z)) :=
    (hA.tendsto z).comp hS_lim
  have hSA_lim : Tendsto (fun k ↦ S (A (jungckPair hAT hBS x₀ (2 * k + 2)).1)) atTop (𝓝 (A z)) := by
    have hdist0 := hmAS (fun k ↦ (jungckPair hAT hBS x₀ (2 * k + 2)).1) z hA_lim hS_lim
    exact (Metric.EquivSeq.tendsto_iff (Metric.EquivSeq.symm hdist0)).mpr hAS_lim
  have hAz : A z = z := by
    have hbound : ∀ k : ℕ,
        dist (A (A (jungckPair hAT hBS x₀ (2 * k + 2)).1)) (y (2 * k + 1)) ^ 2 ≤
          c₁ * max (max
              (dist (S (A (jungckPair hAT hBS x₀ (2 * k + 2)).1))
                (A (A (jungckPair hAT hBS x₀ (2 * k + 2)).1)) ^ 2)
              (dist (y (2 * k)) (y (2 * k + 1)) ^ 2))
            (dist (S (A (jungckPair hAT hBS x₀ (2 * k + 2)).1)) (y (2 * k)) ^ 2) +
          c₂ * max
            (dist (S (A (jungckPair hAT hBS x₀ (2 * k + 2)).1))
                (A (A (jungckPair hAT hBS x₀ (2 * k + 2)).1)) *
              dist (S (A (jungckPair hAT hBS x₀ (2 * k + 2)).1)) (y (2 * k + 1)))
            (dist (y (2 * k)) (y (2 * k + 1)) *
              dist (y (2 * k)) (A (A (jungckPair hAT hBS x₀ (2 * k + 2)).1))) +
          c₃ * dist (S (A (jungckPair hAT hBS x₀ (2 * k + 2)).1)) (y (2 * k + 1)) *
            dist (y (2 * k)) (A (A (jungckPair hAT hBS x₀ (2 * k + 2)).1)) := by
      intro k
      have hraw := hineq (A (jungckPair hAT hBS x₀ (2 * k + 2)).1)
        (jungckPair hAT hBS x₀ (2 * k + 1)).1
      dsimp only [y]
      rw [jungckPair_T_odd hAT hBS x₀ k, ← jungckPair_odd hAT hBS x₀ k] at hraw
      exact hraw
    have hlhs :
        Tendsto (fun k ↦ dist (A (A (jungckPair hAT hBS x₀ (2 * k + 2)).1)) (y (2 * k + 1)) ^ 2)
          atTop (𝓝 (dist (A z) z ^ 2)) :=
      ((hAA_lim.dist hlim_odd).pow 2)
    have hrhs : Tendsto (fun k ↦
        c₁ * max (max
            (dist (S (A (jungckPair hAT hBS x₀ (2 * k + 2)).1))
              (A (A (jungckPair hAT hBS x₀ (2 * k + 2)).1)) ^ 2)
            (dist (y (2 * k)) (y (2 * k + 1)) ^ 2))
          (dist (S (A (jungckPair hAT hBS x₀ (2 * k + 2)).1)) (y (2 * k)) ^ 2) +
        c₂ * max
          (dist (S (A (jungckPair hAT hBS x₀ (2 * k + 2)).1))
              (A (A (jungckPair hAT hBS x₀ (2 * k + 2)).1)) *
            dist (S (A (jungckPair hAT hBS x₀ (2 * k + 2)).1)) (y (2 * k + 1)))
          (dist (y (2 * k)) (y (2 * k + 1)) *
            dist (y (2 * k)) (A (A (jungckPair hAT hBS x₀ (2 * k + 2)).1))) +
        c₃ * dist (S (A (jungckPair hAT hBS x₀ (2 * k + 2)).1)) (y (2 * k + 1)) *
          dist (y (2 * k)) (A (A (jungckPair hAT hBS x₀ (2 * k + 2)).1)))
        atTop (𝓝 ((c₁ + c₃) * dist (A z) z ^ 2)) := by
      have hd1 : Tendsto (fun k ↦
          dist (S (A (jungckPair hAT hBS x₀ (2 * k + 2)).1))
            (A (A (jungckPair hAT hBS x₀ (2 * k + 2)).1))) atTop (𝓝 0) := by
        simpa using hSA_lim.dist hAA_lim
      have hd2 : Tendsto (fun k ↦ dist (y (2 * k)) (y (2 * k + 1))) atTop (𝓝 0) := by
        simpa using hlim_even.dist hlim_odd
      have hd3 : Tendsto (fun k ↦
          dist (S (A (jungckPair hAT hBS x₀ (2 * k + 2)).1)) (y (2 * k)))
          atTop (𝓝 (dist (A z) z)) :=
        hSA_lim.dist hlim_even
      have hd4 : Tendsto (fun k ↦
          dist (S (A (jungckPair hAT hBS x₀ (2 * k + 2)).1)) (y (2 * k + 1)))
          atTop (𝓝 (dist (A z) z)) :=
        hSA_lim.dist hlim_odd
      have hd5 : Tendsto (fun k ↦
          dist (y (2 * k)) (A (A (jungckPair hAT hBS x₀ (2 * k + 2)).1)))
          atTop (𝓝 (dist z (A z))) :=
        hlim_even.dist hAA_lim
      have hlim_rhs :=
        (((tendsto_const_nhds (x := c₁)).mul
            (((hd1.pow 2).max (hd2.pow 2)).max (hd3.pow 2))).add
          ((tendsto_const_nhds (x := c₂)).mul
            ((hd1.mul hd4).max (hd2.mul hd5)))).add
          (((tendsto_const_nhds (x := c₃)).mul hd4).mul hd5)
      have hlim_val :
          c₁ * max (max (0 ^ 2) (0 ^ 2)) (dist (A z) z ^ 2) +
            c₂ * max (0 * dist (A z) z) (0 * dist z (A z)) +
            c₃ * dist (A z) z * dist z (A z) = (c₁ + c₃) * dist (A z) z ^ 2 := by
        have hmax1 : max (max ((0 : ℝ) ^ 2) (0 ^ 2)) (dist (A z) z ^ 2) = dist (A z) z ^ 2 := by
          simp
        have hmax2 : max ((0 : ℝ) * dist (A z) z) (0 * dist z (A z)) = 0 := by simp
        rw [hmax1, hmax2, dist_comm z (A z)]
        ring
      rwa [hlim_val] at hlim_rhs
    have hlim_le : dist (A z) z ^ 2 ≤ (c₁ + c₃) * dist (A z) z ^ 2 :=
      le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hbound)
    have hsq_zero : dist (A z) z ^ 2 = 0 := by
      by_contra hne
      have hpos : 0 < dist (A z) z ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
      nlinarith [mul_lt_mul_of_pos_right h13 hpos]
    exact dist_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
  obtain ⟨v, hv⟩ : z ∈ range T := hAT ⟨z, hAz⟩
  have hBv : B v = z := by
    have hbound : ∀ k : ℕ,
        dist (A (jungckPair hAT hBS x₀ (2 * k + 2)).1) (B v) ^ 2 ≤
          c₁ * max (max
              (dist (S (jungckPair hAT hBS x₀ (2 * k + 2)).1)
                (A (jungckPair hAT hBS x₀ (2 * k + 2)).1) ^ 2)
              (dist z (B v) ^ 2))
            (dist (S (jungckPair hAT hBS x₀ (2 * k + 2)).1) z ^ 2) +
          c₂ * max
            (dist (S (jungckPair hAT hBS x₀ (2 * k + 2)).1)
                (A (jungckPair hAT hBS x₀ (2 * k + 2)).1) *
              dist (S (jungckPair hAT hBS x₀ (2 * k + 2)).1) (B v))
            (dist z (B v) *
              dist z (A (jungckPair hAT hBS x₀ (2 * k + 2)).1)) +
          c₃ * dist (S (jungckPair hAT hBS x₀ (2 * k + 2)).1) (B v) *
            dist z (A (jungckPair hAT hBS x₀ (2 * k + 2)).1) := by
      intro k
      have hraw := hineq (jungckPair hAT hBS x₀ (2 * k + 2)).1 v
      rwa [hv] at hraw
    have hlhs : Tendsto (fun k ↦ dist (A (jungckPair hAT hBS x₀ (2 * k + 2)).1) (B v) ^ 2)
        atTop (𝓝 (dist z (B v) ^ 2)) :=
      ((hA_lim.dist tendsto_const_nhds).pow 2)
    have hrhs : Tendsto (fun k ↦
        c₁ * max (max
            (dist (S (jungckPair hAT hBS x₀ (2 * k + 2)).1)
              (A (jungckPair hAT hBS x₀ (2 * k + 2)).1) ^ 2)
            (dist z (B v) ^ 2))
          (dist (S (jungckPair hAT hBS x₀ (2 * k + 2)).1) z ^ 2) +
        c₂ * max
          (dist (S (jungckPair hAT hBS x₀ (2 * k + 2)).1)
              (A (jungckPair hAT hBS x₀ (2 * k + 2)).1) *
            dist (S (jungckPair hAT hBS x₀ (2 * k + 2)).1) (B v))
          (dist z (B v) *
            dist z (A (jungckPair hAT hBS x₀ (2 * k + 2)).1)) +
        c₃ * dist (S (jungckPair hAT hBS x₀ (2 * k + 2)).1) (B v) *
          dist z (A (jungckPair hAT hBS x₀ (2 * k + 2)).1))
        atTop (𝓝 (c₁ * dist z (B v) ^ 2)) := by
      have hd1 : Tendsto (fun k ↦
          dist (S (jungckPair hAT hBS x₀ (2 * k + 2)).1)
            (A (jungckPair hAT hBS x₀ (2 * k + 2)).1)) atTop (𝓝 0) := by
        simpa using hS_lim.dist hA_lim
      have hd2 : Tendsto (fun k ↦
          dist (S (jungckPair hAT hBS x₀ (2 * k + 2)).1) z) atTop (𝓝 0) := by
        simpa using hS_lim.dist (tendsto_const_nhds (x := z))
      have hd3 : Tendsto (fun k ↦
          dist (S (jungckPair hAT hBS x₀ (2 * k + 2)).1) (B v)) atTop (𝓝 (dist z (B v))) :=
        hS_lim.dist tendsto_const_nhds
      have hd4 : Tendsto (fun k ↦
          dist z (A (jungckPair hAT hBS x₀ (2 * k + 2)).1)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := z)).dist hA_lim
      have hlim_rhs :=
        (((tendsto_const_nhds (x := c₁)).mul
            (((hd1.pow 2).max (tendsto_const_nhds (x := dist z (B v) ^ 2))).max (hd2.pow 2))).add
          ((tendsto_const_nhds (x := c₂)).mul
            ((hd1.mul hd3).max ((tendsto_const_nhds (x := dist z (B v))).mul hd4)))).add
          (((tendsto_const_nhds (x := c₃)).mul hd3).mul hd4)
      have hlim_val :
          c₁ * max (max ((0 : ℝ) ^ 2) (dist z (B v) ^ 2)) (0 ^ 2) +
            c₂ * max (0 * dist z (B v)) (dist z (B v) * 0) +
            c₃ * dist z (B v) * 0 = c₁ * dist z (B v) ^ 2 := by
        have hmax1 : max (max ((0 : ℝ) ^ 2) (dist z (B v) ^ 2)) (0 ^ 2) = dist z (B v) ^ 2 := by
          simp
        have hmax2 : max ((0 : ℝ) * dist z (B v)) (dist z (B v) * 0) = 0 := by simp
        rw [hmax1, hmax2]
        ring
      rwa [hlim_val] at hlim_rhs
    have hlim_le : dist z (B v) ^ 2 ≤ c₁ * dist z (B v) ^ 2 :=
      le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hbound)
    have hc₁_lt : c₁ < 1 := by linarith
    have hsq_zero : dist z (B v) ^ 2 = 0 := by
      by_contra hne
      have hpos : 0 < dist z (B v) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
      nlinarith [mul_lt_mul_of_pos_right hc₁_lt hpos]
    exact (dist_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)).symm
  have hBTz : B z = T z := by
    calc B z = B (T v) := by rw [hv]
      _ = T (B v) := hmBT.weaklyCompatible v (hBv.trans hv.symm)
      _ = T z := by rw [hBv]
  have hBz : B z = z := by
    have hbound : ∀ k : ℕ,
        dist (A (jungckPair hAT hBS x₀ (2 * k + 2)).1) (B z) ^ 2 ≤
          c₁ * max (max
              (dist (S (jungckPair hAT hBS x₀ (2 * k + 2)).1)
                (A (jungckPair hAT hBS x₀ (2 * k + 2)).1) ^ 2)
              (0 ^ 2))
            (dist (S (jungckPair hAT hBS x₀ (2 * k + 2)).1) (B z) ^ 2) +
          c₂ * max
            (dist (S (jungckPair hAT hBS x₀ (2 * k + 2)).1)
                (A (jungckPair hAT hBS x₀ (2 * k + 2)).1) *
              dist (S (jungckPair hAT hBS x₀ (2 * k + 2)).1) (B z))
            (0 * dist (B z) (A (jungckPair hAT hBS x₀ (2 * k + 2)).1)) +
          c₃ * dist (S (jungckPair hAT hBS x₀ (2 * k + 2)).1) (B z) *
            dist (B z) (A (jungckPair hAT hBS x₀ (2 * k + 2)).1) := by
      intro k
      have hraw := hineq (jungckPair hAT hBS x₀ (2 * k + 2)).1 z
      rwa [← hBTz, dist_self] at hraw
    have hlhs : Tendsto (fun k ↦ dist (A (jungckPair hAT hBS x₀ (2 * k + 2)).1) (B z) ^ 2)
        atTop (𝓝 (dist z (B z) ^ 2)) :=
      ((hA_lim.dist tendsto_const_nhds).pow 2)
    have hrhs : Tendsto (fun k ↦
        c₁ * max (max
            (dist (S (jungckPair hAT hBS x₀ (2 * k + 2)).1)
              (A (jungckPair hAT hBS x₀ (2 * k + 2)).1) ^ 2)
            (0 ^ 2))
          (dist (S (jungckPair hAT hBS x₀ (2 * k + 2)).1) (B z) ^ 2) +
        c₂ * max
          (dist (S (jungckPair hAT hBS x₀ (2 * k + 2)).1)
              (A (jungckPair hAT hBS x₀ (2 * k + 2)).1) *
            dist (S (jungckPair hAT hBS x₀ (2 * k + 2)).1) (B z))
          (0 * dist (B z) (A (jungckPair hAT hBS x₀ (2 * k + 2)).1)) +
        c₃ * dist (S (jungckPair hAT hBS x₀ (2 * k + 2)).1) (B z) *
          dist (B z) (A (jungckPair hAT hBS x₀ (2 * k + 2)).1))
        atTop (𝓝 ((c₁ + c₃) * dist z (B z) ^ 2)) := by
      have hd1 : Tendsto (fun k ↦
          dist (S (jungckPair hAT hBS x₀ (2 * k + 2)).1)
            (A (jungckPair hAT hBS x₀ (2 * k + 2)).1)) atTop (𝓝 0) := by
        simpa using hS_lim.dist hA_lim
      have hd3 : Tendsto (fun k ↦
          dist (S (jungckPair hAT hBS x₀ (2 * k + 2)).1) (B z)) atTop (𝓝 (dist z (B z))) :=
        hS_lim.dist tendsto_const_nhds
      have hd4 : Tendsto (fun k ↦
          dist (B z) (A (jungckPair hAT hBS x₀ (2 * k + 2)).1)) atTop (𝓝 (dist (B z) z)) :=
        tendsto_const_nhds.dist hA_lim
      have hlim_rhs :=
        (((tendsto_const_nhds (x := c₁)).mul
            (((hd1.pow 2).max (tendsto_const_nhds (x := (0 : ℝ) ^ 2))).max (hd3.pow 2))).add
          ((tendsto_const_nhds (x := c₂)).mul
            ((hd1.mul hd3).max ((tendsto_const_nhds (x := (0 : ℝ))).mul hd4)))).add
          (((tendsto_const_nhds (x := c₃)).mul hd3).mul hd4)
      have hlim_val :
          c₁ * max (max ((0 : ℝ) ^ 2) (0 ^ 2)) (dist z (B z) ^ 2) +
            c₂ * max (0 * dist z (B z)) (0 * dist (B z) z) +
            c₃ * dist z (B z) * dist (B z) z = (c₁ + c₃) * dist z (B z) ^ 2 := by
        have hmax1 : max (max ((0 : ℝ) ^ 2) (0 ^ 2)) (dist z (B z) ^ 2) = dist z (B z) ^ 2 := by
          simp
        have hmax2 : max ((0 : ℝ) * dist z (B z)) (0 * dist (B z) z) = 0 := by simp
        rw [hmax1, hmax2, dist_comm (B z) z]
        ring
      rwa [hlim_val] at hlim_rhs
    have hlim_le : dist z (B z) ^ 2 ≤ (c₁ + c₃) * dist z (B z) ^ 2 :=
      le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hbound)
    have hsq_zero : dist z (B z) ^ 2 = 0 := by
      by_contra hne
      have hpos : 0 < dist z (B z) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
      nlinarith [mul_lt_mul_of_pos_right h13 hpos]
    exact (dist_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)).symm
  obtain ⟨u, hu⟩ : z ∈ range S := hBS ⟨z, hBz⟩
  have hAu : A u = z := by
    have hraw := hineq u z
    rw [hu, hBz, ← hBTz, hBz, dist_self, zero_mul, mul_zero] at hraw
    have hmax1 : max (max (dist z (A u) ^ 2) (0 ^ 2)) (0 ^ 2) = dist z (A u) ^ 2 := by simp
    simp only [hmax1, max_self, mul_zero, zero_mul, add_zero, dist_comm (A u) z] at hraw
    have hc₁_lt : c₁ < 1 := by linarith
    have hsq_zero : dist z (A u) ^ 2 = 0 := by
      by_contra hne
      have hpos : 0 < dist z (A u) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
      nlinarith [mul_lt_mul_of_pos_right hc₁_lt hpos]
    exact (dist_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)).symm
  have hSz : S z = z := by
    calc S z = S (A u) := by rw [hAu]
      _ = A (S u) := (hmAS.weaklyCompatible u (hAu.trans hu.symm)).symm
      _ = A z := by rw [hu]
      _ = z := hAz
  exact ⟨z, hAz, hBz, hSz, hBTz.symm.trans hBz⟩

/-- **Theorem 1.3 (Taş, Telci, and Fisher, 1996)**:
Let $A, B, S, T : Y \to Y$ be four self-mappings on a nonempty complete metric space $(Y, d)$
satisfying $A(Y) \subseteq T(Y)$, $B(Y) \subseteq S(Y)$, the quadratic contraction inequality with
$c_1, c_2, c_3 \ge 0$, $c_1 + 2 c_2 < 1$, $c_1 + c_3 < 1$, and sequential compatibility of
$(A, S)$ and $(B, T)$. If at least one of $A, B, S, T$ is continuous, then $A, B, S, T$ have a
unique common fixed point in $Y$. -/
theorem tas_telci_fisher_commonFixedPt {Y : Type*} [MetricSpace Y] [CompleteSpace Y] [Nonempty Y]
    {A B S T : Y → Y} {c₁ c₂ c₃ : ℝ}
    (hAT : range A ⊆ range T) (hBS : range B ⊆ range S)
    (hcontr : SatisfiesQuadraticContraction A B S T c₁ c₂ c₃)
    (hmAS : Function.MetricCompatible A S) (hmBT : Function.MetricCompatible B T)
    (hcont : Continuous A ∨ Continuous B ∨ Continuous S ∨ Continuous T) :
    ∃! z : Y, A z = z ∧ B z = z ∧ S z = z ∧ T z = z := by
  obtain ⟨x₀⟩ := ‹Nonempty Y›
  have hex : ∃ z : Y, A z = z ∧ B z = z ∧ S z = z ∧ T z = z := by
    rcases hcont with hA | hB | hS | hT
    · exact exists_commonFixedPt_of_continuous_A hAT hBS hcontr hmAS hmBT hA x₀
    · obtain ⟨w, hwB, hwA, hwT, hwS⟩ :=
        exists_commonFixedPt_of_continuous_A hBS hAT hcontr.symm hmBT hmAS hB x₀
      exact ⟨w, hwA, hwB, hwS, hwT⟩
    · exact exists_commonFixedPt_of_continuous_S hAT hBS hcontr hmAS hmBT hS x₀
    · obtain ⟨w, hwB, hwA, hwT, hwS⟩ :=
        exists_commonFixedPt_of_continuous_S hBS hAT hcontr.symm hmBT hmAS hT x₀
      exact ⟨w, hwA, hwB, hwS, hwT⟩
  rcases hex with ⟨z, hz⟩
  exact ⟨z, hz, fun w hw ↦ commonFixedPt_unique hcontr hw hz⟩

end QuadraticContraction

end Papers.arxiv_2507_02881
