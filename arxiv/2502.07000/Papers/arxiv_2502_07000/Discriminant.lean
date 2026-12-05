module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Coleman, Dmitry Ivanov, Evangelos
   Kranakis, Danny Krizanc, Oscar Morales Ponce, "Multimodal Search on a Line",
   arXiv:2502.07000, https://arxiv.org/abs/2502.07000. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discriminant Analysis, Explicit Even-Mode Bounds, and Generalized Beck–Newman Lemma

Pure real-algebraic and analytic results from Sections 2.3 and 3 of
Coleman–Ivanov–Kranakis–Krizanc–Morales Ponce (`arXiv:2502.07000`).

## Main definitions

- `discrimPoly`: the quartic discriminant polynomial `D_p(c) = (c - 1)^4 - 4p(c + 1)^2(c - p - 1)`.
- `evenOptCR`: the unique root `c^*` of `D_p(c) = 0` in `[2p + 1 + √(8p), ∞)` for even `p ≥ 2`.
- `evenOptA`, `evenOptR`: the optimal growth factor `a` and thorough-search fraction `r` of
  Theorem `thm:even_upbound`.
- `oddOptCR`, `oddOptA`: the optimal competitive ratio `2p + 3 + √(8(p + 1))` and growth factor
  `1 + √(2 / (p + 1))` for odd `p`.

## Main results

- `discrim_behavior` (Lemma 1, `lem:discrim_behavior`): for even `p ≥ 2`, `D_p(c)` transitions from
  negative to positive exactly once on `[2p + 1 + √(8p), ∞)`.
- `even_cr_bounds` (Theorem 5, `thm:even_cr_bounds`):
  `2p + 3 + √(8(p - 1)) ≤ evenOptCR p ≤ 2p + 3 + √(8p)`.
- `general_becknewman` (Lemma 2, `lem:general_becknewman`): for `a > 0`, `b > 0`, and
  `a^2 - 4b < 0`, no positive sequence `(y_i)` satisfies `y_{i+2} ≤ a y_{i+1} - b y_i` for all `i`.
-/

public section

namespace Papers.arxiv_2502_07000

/-- Optimal competitive ratio for odd `p`: `2p + 3 + √(8(p + 1))`. -/
@[expose]
noncomputable def oddOptCR (p : ℕ) : ℝ :=
  2 * (p : ℝ) + 3 + Real.sqrt (8 * ((p : ℝ) + 1))

/-- Optimal growth factor for odd `p` (Algorithm 4 / Theorem 1): `1 + √(2 / (p + 1))`. -/
@[expose]
noncomputable def oddOptA (p : ℕ) : ℝ :=
  1 + Real.sqrt (2 / ((p : ℝ) + 1))

/-- The optimal odd growth factor satisfies `1 < oddOptA p`. -/
lemma one_lt_oddOptA (p : ℕ) : 1 < oddOptA p := by
  unfold oddOptA
  have hpos : 0 < 2 / ((p : ℝ) + 1) := by positivity
  linarith [Real.sqrt_pos.mpr hpos]

/-- For `2 ≤ p`, `oddOptA p < 2`. -/
lemma oddOptA_lt_two {p : ℕ} (hp2 : 2 ≤ p) : oddOptA p < 2 := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  unfold oddOptA
  have hq : 2 / ((p : ℝ) + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hsq : Real.sqrt (2 / ((p : ℝ) + 1)) < Real.sqrt 1 :=
    Real.sqrt_lt_sqrt (by positivity) hq
  rw [Real.sqrt_one] at hsq
  linarith

/-- Lower bound `2p + 3 ≤ oddOptCR p` for all `p : ℕ`. -/
lemma oddOptCR_ge_two_mul_add_three (p : ℕ) : 2 * (p : ℝ) + 3 ≤ oddOptCR p := by
  unfold oddOptCR
  linarith [Real.sqrt_nonneg (8 * ((p : ℝ) + 1))]

/-- Strict lower bound `2p + 3 + √(p + 1) < oddOptCR p` for all `p : ℕ`. -/
lemma oddOptCR_gt_add_sqrt (p : ℕ) :
    2 * (p : ℝ) + 3 + Real.sqrt ((p : ℝ) + 1) < oddOptCR p := by
  unfold oddOptCR
  have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hsqrt_lt : Real.sqrt ((p : ℝ) + 1) < Real.sqrt (8 * ((p : ℝ) + 1)) :=
    Real.sqrt_lt_sqrt hp1.le (by linarith)
  linarith

/-- If `c < oddOptCR p`, then `(c - (2p + 3)) / √(p + 1) < √8`. -/
lemma sub_div_sqrt_lt_sqrt_eight_of_lt_oddOptCR {p : ℕ} {c : ℝ} (hlt : c < oddOptCR p) :
    (c - (2 * (p : ℝ) + 3)) / Real.sqrt ((p : ℝ) + 1) < Real.sqrt 8 := by
  have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hs_pos : 0 < Real.sqrt ((p : ℝ) + 1) := Real.sqrt_pos.mpr hp1
  have hsqrt8 : Real.sqrt (8 * ((p : ℝ) + 1)) = Real.sqrt 8 * Real.sqrt ((p : ℝ) + 1) :=
    Real.sqrt_mul (by norm_num) ((p : ℝ) + 1)
  rw [div_lt_iff₀ hs_pos]
  unfold oddOptCR at hlt
  linarith

/-- Upper bound `oddOptCR p - p ≤ 6 * p` for `3 ≤ p`. -/
lemma oddOptCR_sub_le_six_mul {p : ℕ} (hp3 : 3 ≤ p) : oddOptCR p - (p : ℝ) ≤ 6 * (p : ℝ) := by
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hsqrt_le : Real.sqrt (8 * ((p : ℝ) + 1)) ≤ 3 * ((p : ℝ) + 1) := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 3 * ((p : ℝ) + 1) by linarith)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  unfold oddOptCR
  linarith

/-- Exact value `oddOptA 1 = 2`. -/
lemma oddOptA_one : oddOptA 1 = 2 := by
  unfold oddOptA
  have h1 : (2 : ℝ) / ((1 : ℝ) + 1) = 1 := by norm_num
  rw [Nat.cast_one, h1, Real.sqrt_one]
  norm_num

/-- Exact value `oddOptCR 1 = 9`. -/
lemma oddOptCR_one : oddOptCR 1 = 9 := by
  unfold oddOptCR
  have h16 : (8 : ℝ) * ((1 : ℝ) + 1) = 4 ^ 2 := by norm_num
  rw [Nat.cast_one, h16, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Exact value `oddOptA 7 = 3 / 2`. -/
lemma oddOptA_seven : oddOptA 7 = 3 / 2 := by
  unfold oddOptA
  have hq : (2 : ℝ) / (((7 : ℕ) : ℝ) + 1) = (1 / 2 : ℝ) ^ 2 := by norm_num
  rw [hq, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Exact value `oddOptCR 7 = 25`. -/
lemma oddOptCR_seven : oddOptCR 7 = 25 := by
  unfold oddOptCR
  have h64 : (8 : ℝ) * (((7 : ℕ) : ℝ) + 1) = 8 ^ 2 := by norm_num
  rw [h64, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Lower bound `3 / 2 < oddOptA 3`. -/
lemma three_halves_lt_oddOptA_three : (3 / 2 : ℝ) < oddOptA 3 := by
  unfold oddOptA
  have hsq : (1 / 2 : ℝ) < Real.sqrt (2 / (((3 : ℕ) : ℝ) + 1)) := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  linarith

/-- Exact competitive-ratio formula for Algorithm 4 with `a = oddOptA p` (proof of Theorem 1). -/
lemma oddOptA_cr_formula (p : ℕ) :
    1 + ((p : ℝ) + 1) * ((oddOptA p) ^ 2 - 1) / (oddOptA p - 1) + 2 / (oddOptA p - 1) =
      oddOptCR p := by
  unfold oddOptA oddOptCR
  set u : ℝ := Real.sqrt (2 / ((p : ℝ) + 1))
  have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hu_sq : u ^ 2 = 2 / ((p : ℝ) + 1) := Real.sq_sqrt (by positivity)
  have hsqrt8 : Real.sqrt (8 * ((p : ℝ) + 1)) = 2 * ((p : ℝ) + 1) * u := by
    have hmul : (2 * ((p : ℝ) + 1) * u) ^ 2 = 8 * ((p : ℝ) + 1) := by
      calc
        (2 * ((p : ℝ) + 1) * u) ^ 2 = 4 * ((p : ℝ) + 1) ^ 2 * u ^ 2 := by ring
        _ = 4 * ((p : ℝ) + 1) ^ 2 * (2 / ((p : ℝ) + 1)) := by rw [hu_sq]
        _ = 8 * ((p : ℝ) + 1) := by field_simp [hp1.ne']; ring
    rw [← hmul, Real.sqrt_sq (by positivity)]
  rw [hsqrt8]
  have hsub : 1 + u - 1 = u := by ring
  rw [hsub]
  field_simp [hu_pos.ne', hp1.ne']
  have hu_eq : u ^ 2 * ((p : ℝ) + 1) = 2 := by
    rw [hu_sq]
    field_simp [hp1.ne']
  linear_combination -hu_eq

/-- The quartic discriminant polynomial `D_p(c) = (c - 1)^4 - 4p(c + 1)^2(c - p - 1)` from
Section 2.3 (`lem:discrim_behavior`). -/
@[expose]
def discrimPoly (p : ℕ) (c : ℝ) : ℝ :=
  (c - 1) ^ 4 - 4 * (p : ℝ) * (c + 1) ^ 2 * (c - (p : ℝ) - 1)

/-- Expanded form of `discrimPoly` matching the proof of Lemma 1 (`main.tex:440`). -/
lemma discrimPoly_expanded (p : ℕ) (c : ℝ) :
    discrimPoly p c =
      c ^ 4 - 4 * ((p : ℝ) + 1) * c ^ 3 + (4 * (p : ℝ) * ((p : ℝ) - 1) + 6) * c ^ 2 +
        4 * (2 * (p : ℝ) - 1) * ((p : ℝ) + 1) * c + (2 * (p : ℝ) + 1) ^ 2 := by
  unfold discrimPoly
  ring

/-- Normalized recurrence discriminant identity matching the proof of Theorem 4
(`thm:even_lowbound`). -/
lemma discrimPoly_div_sq {p : ℕ} (hp : 0 < p) {c : ℝ} (hc1 : c + 1 ≠ 0) :
    ((c - 1) ^ 2 / ((p : ℝ) * (c + 1))) ^ 2 - 4 * ((c - 1 - (p : ℝ)) / (p : ℝ)) =
      discrimPoly p c / ((p : ℝ) * (c + 1)) ^ 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hpc : (p : ℝ) * (c + 1) ≠ 0 := mul_ne_zero hp_pos.ne' hc1
  unfold discrimPoly
  field_simp [hp_pos.ne', hpc]
  ring

/-- Helper: `√(8 * x) = 2 * √(2 * x)` for `0 ≤ x`. -/
private lemma sqrt_eight_mul {x : ℝ} :
    Real.sqrt (8 * x) = 2 * Real.sqrt (2 * x) := by
  have h : 8 * x = (2 : ℝ) ^ 2 * (2 * x) := by ring
  rw [h, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- Exact evaluation of `D_p` at the left endpoint `2p + 1 + √(8p)` (`main.tex:447-449`). -/
lemma discrimPoly_at_lower_neg {p : ℕ} (hp : 1 ≤ p) :
    discrimPoly p (2 * (p : ℝ) + 1 + Real.sqrt (8 * (p : ℝ))) < 0 := by
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  set s : ℝ := Real.sqrt (2 * (p : ℝ))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 2 * (p : ℝ) := Real.sq_sqrt (by positivity)
  have hp_eq : (p : ℝ) = s ^ 2 / 2 := by linarith
  have h8 : Real.sqrt (8 * (p : ℝ)) = 2 * s := sqrt_eight_mul
  rw [h8]
  have hid :
      discrimPoly p (2 * (p : ℝ) + 1 + 2 * s) = -4 * s ^ 3 * (2 * s ^ 2 + 5 * s + 4) := by
    unfold discrimPoly
    rw [hp_eq]
    ring
  rw [hid]
  have hpos : 0 < 4 * s ^ 3 * (2 * s ^ 2 + 5 * s + 4) := by positivity
  linarith

/-- Exact evaluation of `D_p` at `2p + 3 + √(8p)` (`main.tex:795`). -/
lemma discrimPoly_at_even_upper (p : ℕ) :
    discrimPoly p (2 * (p : ℝ) + 3 + Real.sqrt (8 * (p : ℝ))) =
      16 * (1 + 4 * Real.sqrt (2 * (p : ℝ)) + 8 * (p : ℝ) +
        4 * (p : ℝ) * Real.sqrt (2 * (p : ℝ)) + 2 * (p : ℝ) ^ 2) := by
  set s : ℝ := Real.sqrt (2 * (p : ℝ))
  have hs_sq : s ^ 2 = 2 * (p : ℝ) := Real.sq_sqrt (by positivity)
  have hp_eq : (p : ℝ) = s ^ 2 / 2 := by linarith
  have h8 : Real.sqrt (8 * (p : ℝ)) = 2 * s := sqrt_eight_mul
  rw [h8]
  unfold discrimPoly
  rw [hp_eq]
  ring

/-- `D_p(2p + 3 + √(8p)) > 0` for all `p`. -/
lemma discrimPoly_at_even_upper_pos (p : ℕ) :
    0 < discrimPoly p (2 * (p : ℝ) + 3 + Real.sqrt (8 * (p : ℝ))) := by
  rw [discrimPoly_at_even_upper]
  positivity

/-- Exact evaluation of `D_p` at `2p + 3 + √(8(p - 1))` (`main.tex:797`). -/
lemma discrimPoly_at_even_lower {p : ℕ} (hp : 1 ≤ p) :
    discrimPoly p (2 * (p : ℝ) + 3 + Real.sqrt (8 * ((p : ℝ) - 1))) =
      -16 * (7 + 4 * Real.sqrt (2 * ((p : ℝ) - 1)) + 4 * (p : ℝ)) := by
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  set t : ℝ := Real.sqrt (2 * ((p : ℝ) - 1))
  have ht_sq : t ^ 2 = 2 * ((p : ℝ) - 1) := Real.sq_sqrt (by linarith)
  have hp_eq : (p : ℝ) = t ^ 2 / 2 + 1 := by linarith
  have h8 : Real.sqrt (8 * ((p : ℝ) - 1)) = 2 * t := sqrt_eight_mul
  rw [h8]
  unfold discrimPoly
  rw [hp_eq]
  ring

/-- `D_p(2p + 3 + √(8(p - 1))) < 0` for all `p ≥ 1`. -/
lemma discrimPoly_at_even_lower_neg {p : ℕ} (hp : 1 ≤ p) :
    discrimPoly p (2 * (p : ℝ) + 3 + Real.sqrt (8 * ((p : ℝ) - 1))) < 0 := by
  rw [discrimPoly_at_even_lower hp]
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hpos : 0 < 16 * (7 + 4 * Real.sqrt (2 * ((p : ℝ) - 1)) + 4 * (p : ℝ)) := by positivity
  linarith

/-- Explicit Taylor expansion shows `D_p` is strictly increasing on `[2p + 1 + √(8p), ∞)` for all
`p ≥ 1`. -/
lemma discrimPoly_strictMonoOn {p : ℕ} (hp : 1 ≤ p) :
    StrictMonoOn (discrimPoly p) (Set.Ici (2 * (p : ℝ) + 1 + Real.sqrt (8 * (p : ℝ)))) := by
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  set L : ℝ := 2 * (p : ℝ) + 1 + Real.sqrt (8 * (p : ℝ))
  set s : ℝ := Real.sqrt (2 * (p : ℝ))
  have hs_sq : s ^ 2 = 2 * (p : ℝ) := Real.sq_sqrt (by positivity)
  have hs_gt1 : 1 < s := by
    have h1 : (1 : ℝ) ^ 2 < 2 * (p : ℝ) := by linarith
    have h2 := Real.sqrt_lt_sqrt (by positivity) h1
    simpa [s] using h2
  have h8 : Real.sqrt (8 * (p : ℝ)) = 2 * s := sqrt_eight_mul
  have hL_eq : L = s ^ 2 + 2 * s + 1 := by
    dsimp only [L]
    rw [h8, ← hs_sq]
    ring
  -- Derivative polynomials `d1`, `d2`, `d3` of `discrimPoly p`.
  let d1 : ℝ → ℝ := fun x ↦ 4 * (x - 1) ^ 3 - 4 * (p : ℝ) * (x + 1) * (3 * x - 2 * (p : ℝ) - 1)
  let d2 : ℝ → ℝ := fun x ↦ 12 * x * (x - 2 * ((p : ℝ) + 1)) + 2 * (4 * (p : ℝ) * ((p : ℝ) - 1) + 6)
  let d3 : ℝ → ℝ := fun x ↦ 24 * (x - ((p : ℝ) + 1))
  have hd3_pos : ∀ x, L ≤ x → 0 < d3 x := fun x hx ↦ by
    dsimp only [d3]
    have : (p : ℝ) + 1 < L := by nlinarith [hs_sq, hs_gt1, hL_eq]
    linarith
  have hd2_pos : ∀ x, L ≤ x → 0 < d2 x := fun x hx ↦ by
    dsimp only [d2]
    have hL2 : 2 * ((p : ℝ) + 1) < L := by nlinarith [hs_sq, hs_gt1, hL_eq]
    have hx_pos : 0 < x := by linarith
    have hsub : 0 < x - 2 * ((p : ℝ) + 1) := by linarith
    nlinarith
  have hd1_L_pos : 0 < d1 L := by
    dsimp only [d1]
    have hp_eq : (p : ℝ) = s ^ 2 / 2 := by linarith
    have hid :
        4 * (L - 1) ^ 3 - 4 * (p : ℝ) * (L + 1) * (3 * L - 2 * (p : ℝ) - 1) =
          4 * s ^ 2 * (s ^ 3 + 3 * s ^ 2 - 2) := by
      rw [hL_eq, hp_eq]
      ring
    rw [hid]
    have h1 : 0 < s ^ 3 + 3 * s ^ 2 - 2 := by nlinarith
    positivity
  have hd1_pos : ∀ x, L ≤ x → 0 < d1 x := fun x hx ↦ by
    set δ : ℝ := x - L
    have hδ : 0 ≤ δ := sub_nonneg.mpr hx
    have hTaylor1 : d1 x = d1 L + δ * d2 L + δ ^ 2 / 2 * d3 L + 4 * δ ^ 3 := by
      dsimp only [d1, d2, d3, δ]
      ring
    rw [hTaylor1]
    have h2 : 0 < d2 L := hd2_pos L le_rfl
    have h3 : 0 < d3 L := hd3_pos L le_rfl
    nlinarith [sq_nonneg δ, mul_nonneg hδ (sq_nonneg δ)]
  intro x hx y hy hxy
  set h : ℝ := y - x
  have hh : 0 < h := sub_pos.mpr hxy
  have hTaylor :
      discrimPoly p y - discrimPoly p x =
        h * d1 x + h ^ 2 / 2 * d2 x + h ^ 3 / 6 * d3 x + h ^ 4 := by
    unfold discrimPoly
    dsimp only [d1, d2, d3, h]
    ring
  have h1 : 0 < d1 x := hd1_pos x hx
  have h2 : 0 < d2 x := hd2_pos x hx
  have h3 : 0 < d3 x := hd3_pos x hx
  have hdiff : 0 < discrimPoly p y - discrimPoly p x := by
    rw [hTaylor]
    positivity
  linarith

/-- **Lemma 1** (`lem:discrim_behavior`, `main.tex:431-433`): for even `p ≥ 2` (in fact all
`p ≥ 1`), `D_p(c) = (c - 1)^4 - 4p(c + 1)^2(c - p - 1)` transitions from negative to positive
exactly once within `[2p + 1 + √(8p), ∞)`. -/
theorem discrim_behavior {p : ℕ} (hp : Even p) (hpos : 0 < p) :
    ∃! cStar : ℝ, cStar ∈ Set.Ici (2 * (p : ℝ) + 1 + Real.sqrt (8 * (p : ℝ))) ∧
      discrimPoly p cStar = 0 ∧
      (∀ c, 2 * (p : ℝ) + 1 + Real.sqrt (8 * (p : ℝ)) ≤ c → c < cStar → discrimPoly p c < 0) ∧
      (∀ c, cStar < c → 0 < discrimPoly p c) := by
  have hp1 : 1 ≤ p := hpos
  have hp2 : 2 ≤ p := by
    obtain ⟨k, rfl⟩ := hp
    omega
  set L : ℝ := 2 * (p : ℝ) + 1 + Real.sqrt (8 * (p : ℝ))
  set U : ℝ := 2 * (p : ℝ) + 3 + Real.sqrt (8 * (p : ℝ))
  have hLU : L ≤ U := by dsimp only [L, U]; linarith
  have hcont : ContinuousOn (discrimPoly p) (Set.Icc L U) := by
    unfold discrimPoly
    fun_prop
  have hneg : discrimPoly p L < 0 := discrimPoly_at_lower_neg hp1
  have hposU : 0 < discrimPoly p U := discrimPoly_at_even_upper_pos p
  have hmem : (0 : ℝ) ∈ Set.Icc (discrimPoly p L) (discrimPoly p U) := ⟨hneg.le, hposU.le⟩
  obtain ⟨cStar, hcIcc, hcZero⟩ := intermediate_value_Icc hLU hcont hmem
  have hmono := discrimPoly_strictMonoOn hp1
  refine ⟨cStar, ⟨hcIcc.1, hcZero, ?_, ?_⟩, ?_⟩
  · intro c hcL hclt
    rw [← hcZero]
    exact hmono hcL hcIcc.1 hclt
  · intro c hclt
    rw [← hcZero]
    exact hmono hcIcc.1 (le_trans hcIcc.1 hclt.le) hclt
  · rintro c' ⟨hc'L, hc'Zero, _, _⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hmono hc'L hcIcc.1 hlt
      linarith
    · have := hmono hcIcc.1 hc'L hgt
      linarith

/-- Existence of a root of `D_p(c) = 0` in `[2p + 1 + √(8p), ∞)` for `p ≥ 1`. -/
private lemma exists_evenOptCR {p : ℕ} (hp : 1 ≤ p) :
    ∃ cStar : ℝ, 2 * (p : ℝ) + 1 + Real.sqrt (8 * (p : ℝ)) ≤ cStar ∧ discrimPoly p cStar = 0 := by
  set L : ℝ := 2 * (p : ℝ) + 1 + Real.sqrt (8 * (p : ℝ))
  set U : ℝ := 2 * (p : ℝ) + 3 + Real.sqrt (8 * (p : ℝ))
  have hcont : ContinuousOn (discrimPoly p) (Set.Icc L U) := by unfold discrimPoly; fun_prop
  obtain ⟨c, hc, h0⟩ := intermediate_value_Icc (show L ≤ U by dsimp only [L, U]; linarith)
    hcont ⟨(discrimPoly_at_lower_neg hp).le, (discrimPoly_at_even_upper_pos p).le⟩
  exact ⟨c, hc.1, h0⟩

/-- The unique root `c^*` of `D_p(c) = 0` in `[2p + 1 + √(8p), ∞)` for `p ≥ 1` (used for even
`p ≥ 2`). -/
noncomputable def evenOptCR (p : ℕ) : ℝ := by
  classical
  exact if h : 1 ≤ p then Classical.choose (exists_evenOptCR h) else 0

/-- Lower bound `2p + 1 + √(8p) ≤ evenOptCR p` for `p ≥ 1`. -/
lemma evenOptCR_ge_lower {p : ℕ} (hp : 1 ≤ p) :
    2 * (p : ℝ) + 1 + Real.sqrt (8 * (p : ℝ)) ≤ evenOptCR p := by
  classical
  unfold evenOptCR
  simp only [hp, ↓reduceDIte]
  exact (Classical.choose_spec (exists_evenOptCR hp)).1

/-- Root property `discrimPoly p (evenOptCR p) = 0` for `p ≥ 1`. -/
lemma discrimPoly_evenOptCR {p : ℕ} (hp : 1 ≤ p) :
    discrimPoly p (evenOptCR p) = 0 := by
  classical
  unfold evenOptCR
  simp only [hp, ↓reduceDIte]
  exact (Classical.choose_spec (exists_evenOptCR hp)).2

/-- Uniqueness characterization of `evenOptCR p` on `[2p + 1 + √(8p), ∞)`. -/
lemma eq_evenOptCR_of_discrimPoly_eq_zero {p : ℕ} (hp : 1 ≤ p) {c : ℝ}
    (hcL : 2 * (p : ℝ) + 1 + Real.sqrt (8 * (p : ℝ)) ≤ c) (hc0 : discrimPoly p c = 0) :
    c = evenOptCR p := by
  have hmono := discrimPoly_strictMonoOn hp
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hmono hcL (evenOptCR_ge_lower hp) hlt
    rw [hc0, discrimPoly_evenOptCR hp] at this
    exact lt_irrefl _ this
  · have := hmono (evenOptCR_ge_lower hp) hcL hgt
    rw [hc0, discrimPoly_evenOptCR hp] at this
    exact lt_irrefl _ this

/-- For `2p + 1 + √(8p) ≤ c < evenOptCR p`, `D_p(c) < 0`. -/
lemma discrimPoly_neg_of_lt_evenOptCR {p : ℕ} (hp : 1 ≤ p) {c : ℝ}
    (hcL : 2 * (p : ℝ) + 1 + Real.sqrt (8 * (p : ℝ)) ≤ c) (hlt : c < evenOptCR p) :
    discrimPoly p c < 0 := by
  rw [← discrimPoly_evenOptCR hp]
  exact discrimPoly_strictMonoOn hp hcL (evenOptCR_ge_lower hp) hlt

/-- **Theorem 5** (`thm:even_cr_bounds`, `main.tex:785-787`): for `p ≥ 2` (in particular all even
`p ≥ 2`), the unique root `c^* = evenOptCR p` of `D_p(c) = 0` in `[2p + 1 + √(8p), ∞)` satisfies
`2p + 3 + √(8(p - 1)) ≤ c^* ≤ 2p + 3 + √(8p)`. -/
theorem even_cr_bounds {p : ℕ} (hp : 2 ≤ p) :
    2 * (p : ℝ) + 3 + Real.sqrt (8 * ((p : ℝ) - 1)) ≤ evenOptCR p ∧
      evenOptCR p ≤ 2 * (p : ℝ) + 3 + Real.sqrt (8 * (p : ℝ)) := by
  have hp1 : 1 ≤ p := by omega
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hmono := discrimPoly_strictMonoOn hp1
  have hlow_in :
      2 * (p : ℝ) + 1 + Real.sqrt (8 * (p : ℝ)) ≤
        2 * (p : ℝ) + 3 + Real.sqrt (8 * ((p : ℝ) - 1)) := by
    have hsq : Real.sqrt (8 * (p : ℝ)) ≤ 2 + Real.sqrt (8 * ((p : ℝ) - 1)) := by
      have h1 : 8 * (p : ℝ) ≤ (2 + Real.sqrt (8 * ((p : ℝ) - 1))) ^ 2 := by
        have hs : (Real.sqrt (8 * ((p : ℝ) - 1))) ^ 2 = 8 * ((p : ℝ) - 1) :=
          Real.sq_sqrt (by linarith)
        have hge2 : 2 ≤ Real.sqrt (8 * ((p : ℝ) - 1)) := by
          have : (2 : ℝ) ^ 2 ≤ 8 * ((p : ℝ) - 1) := by linarith
          simpa using Real.sqrt_le_sqrt this
        nlinarith
      calc
        Real.sqrt (8 * (p : ℝ)) ≤ Real.sqrt ((2 + Real.sqrt (8 * ((p : ℝ) - 1))) ^ 2) :=
          Real.sqrt_le_sqrt h1
        _ = 2 + Real.sqrt (8 * ((p : ℝ) - 1)) := Real.sqrt_sq (by positivity)
    linarith
  have hup_in :
      2 * (p : ℝ) + 1 + Real.sqrt (8 * (p : ℝ)) ≤ 2 * (p : ℝ) + 3 + Real.sqrt (8 * (p : ℝ)) := by
    linarith
  constructor
  · by_contra hlt
    push Not at hlt
    have h1 := hmono (evenOptCR_ge_lower hp1) hlow_in hlt
    rw [discrimPoly_evenOptCR hp1] at h1
    linarith [discrimPoly_at_even_lower_neg hp1]
  · by_contra hgt
    push Not at hgt
    have h1 := hmono hup_in (evenOptCR_ge_lower hp1) hgt
    rw [discrimPoly_evenOptCR hp1] at h1
    linarith [discrimPoly_at_even_upper_pos p]

/-! ### Optimal Even-Mode Parameters `a` and `r` (Theorem 2) -/

/-- Optimal growth factor `a = (c^* - 1)^2 / (2p(c^* + 1))` for Algorithm 5 (`thm:even_upbound`). -/
noncomputable def evenOptA (p : ℕ) : ℝ :=
  (evenOptCR p - 1) ^ 2 / (2 * (p : ℝ) * (evenOptCR p + 1))

/-- Optimal thorough-search fraction `r` for Algorithm 5 (`thm:even_upbound`). -/
noncomputable def evenOptR (p : ℕ) : ℝ :=
  let a := evenOptA p
  (Real.sqrt ((p * (a ^ 2 - 1) + 2) ^ 2 + 8 * p * (a ^ 2 - 1) * (a - 1)) - 2) /
      (4 * (a ^ 2 - 1)) - (p : ℝ) / 4

/-- Key identity relating `evenOptA p` and `evenOptCR p`: `p * a^2 = c^* - p - 1`. -/
lemma evenOptA_sq_identity {p : ℕ} (hp : 2 ≤ p) :
    (p : ℝ) * (evenOptA p) ^ 2 = evenOptCR p - (p : ℝ) - 1 := by
  have hp1 : 1 ≤ p := by omega
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hc_lo := (even_cr_bounds hp).1
  have hc_pos : 0 < evenOptCR p + 1 := by linarith [Real.sqrt_nonneg (8 * ((p : ℝ) - 1))]
  have hD : (evenOptCR p - 1) ^ 4 =
      4 * (p : ℝ) * (evenOptCR p + 1) ^ 2 * (evenOptCR p - (p : ℝ) - 1) := by
    have h0 := discrimPoly_evenOptCR hp1
    unfold discrimPoly at h0
    linarith
  unfold evenOptA
  have hpne : (p : ℝ) ≠ 0 := by linarith
  have hcne : evenOptCR p + 1 ≠ 0 := hc_pos.ne'
  field_simp [hpne, hcne]
  linarith

/-- For `p ≥ 2`, `1 < evenOptA p`. -/
lemma one_lt_evenOptA {p : ℕ} (hp : 2 ≤ p) : 1 < evenOptA p := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hc_lo := (even_cr_bounds hp).1
  have hc_ge : 2 * (p : ℝ) + 3 ≤ evenOptCR p := by
    linarith [Real.sqrt_nonneg (8 * ((p : ℝ) - 1))]
  have ha_pos : 0 < evenOptA p := by
    unfold evenOptA
    have h1 : 0 < evenOptCR p - 1 := by linarith
    have h2 : 0 < evenOptCR p + 1 := by linarith
    positivity
  have hsq : (p : ℝ) < (p : ℝ) * (evenOptA p) ^ 2 := by
    rw [evenOptA_sq_identity hp]
    linarith
  have ha2 : 1 < (evenOptA p) ^ 2 := by nlinarith
  nlinarith

/-- For `p ≥ 2`, `evenOptA p ≤ 9` (bound used in the proof of Theorem 7, `main.tex:897-898`). -/
lemma evenOptA_le_nine {p : ℕ} (hp : 2 ≤ p) : evenOptA p ≤ 9 := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  obtain ⟨hc_lo, hc_hi⟩ := even_cr_bounds hp
  have hsqrt8p : Real.sqrt (8 * (p : ℝ)) ≤ 3 * (p : ℝ) := by
    have h1 : 8 * (p : ℝ) ≤ (3 * (p : ℝ)) ^ 2 := by nlinarith
    calc
      Real.sqrt (8 * (p : ℝ)) ≤ Real.sqrt ((3 * (p : ℝ)) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 3 * (p : ℝ) := Real.sqrt_sq (by positivity)
  have hnum : evenOptCR p - 1 ≤ 6 * (p : ℝ) := by linarith
  have hnum0 : 0 ≤ evenOptCR p - 1 := by linarith [Real.sqrt_nonneg (8 * ((p : ℝ) - 1))]
  have hden : 2 * (p : ℝ) ≤ evenOptCR p + 1 := by linarith [Real.sqrt_nonneg (8 * ((p : ℝ) - 1))]
  have hden_pos : 0 < 2 * (p : ℝ) * (evenOptCR p + 1) := by nlinarith
  unfold evenOptA
  rw [div_le_iff₀ hden_pos]
  nlinarith

/-- `evenOptR p` satisfies the quadratic equation `2(a^2 - 1)r^2 + (p(a^2 - 1) + 2)r + p(1 - a) = 0`
(`main.tex:526`). -/
lemma evenOptR_quad {p : ℕ} (hp : 2 ≤ p) :
    let a := evenOptA p
    let r := evenOptR p
    2 * (a ^ 2 - 1) * r ^ 2 + ((p : ℝ) * (a ^ 2 - 1) + 2) * r + (p : ℝ) * (1 - a) = 0 := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  set a := evenOptA p
  have ha : 1 < a := one_lt_evenOptA hp
  have ha2 : 0 < a ^ 2 - 1 := by nlinarith
  set disc := ((p : ℝ) * (a ^ 2 - 1) + 2) ^ 2 + 8 * (p : ℝ) * (a ^ 2 - 1) * (a - 1)
  have hdisc_nonneg : 0 ≤ disc := by
    dsimp only [disc]
    have hprod : 0 ≤ 8 * (p : ℝ) * (a ^ 2 - 1) * (a - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith)) ha2.le) (by linarith)
    nlinarith [sq_nonneg ((p : ℝ) * (a ^ 2 - 1) + 2)]
  set s := Real.sqrt disc
  have hs_sq : s ^ 2 = disc := Real.sq_sqrt hdisc_nonneg
  dsimp only
  change 2 * (a ^ 2 - 1) * ((s - 2) / (4 * (a ^ 2 - 1)) - (p : ℝ) / 4) ^ 2 +
      ((p : ℝ) * (a ^ 2 - 1) + 2) * ((s - 2) / (4 * (a ^ 2 - 1)) - (p : ℝ) / 4) +
      (p : ℝ) * (1 - a) = 0
  have hne : a ^ 2 - 1 ≠ 0 := ha2.ne'
  field_simp [hne]
  linear_combination 2 * hs_sq

/-- For `p ≥ 2`, `0 < evenOptR p` and `evenOptR p < 1`. -/
lemma evenOptR_mem_Ioo {p : ℕ} (hp : 2 ≤ p) : 0 < evenOptR p ∧ evenOptR p < 1 := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  set a := evenOptA p
  set r := evenOptR p
  have ha : 1 < a := one_lt_evenOptA hp
  have ha2 : 0 < a ^ 2 - 1 := by nlinarith
  have hq := evenOptR_quad hp
  dsimp only at hq
  have hr_pos : 0 < r := by
    unfold evenOptR at *
    set disc := ((p : ℝ) * (a ^ 2 - 1) + 2) ^ 2 + 8 * (p : ℝ) * (a ^ 2 - 1) * (a - 1)
    have hgt : ((p : ℝ) * (a ^ 2 - 1) + 2) ^ 2 < disc := by
      dsimp only [disc]
      have hprod : 0 < 8 * (p : ℝ) * (a ^ 2 - 1) * (a - 1) :=
        mul_pos (mul_pos (mul_pos (by positivity) (by linarith)) ha2) (by linarith)
      linarith
    have hsqrt : (p : ℝ) * (a ^ 2 - 1) + 2 < Real.sqrt disc := by
      calc
        (p : ℝ) * (a ^ 2 - 1) + 2 = Real.sqrt (((p : ℝ) * (a ^ 2 - 1) + 2) ^ 2) :=
          (Real.sqrt_sq (by nlinarith)).symm
        _ < Real.sqrt disc := Real.sqrt_lt_sqrt (sq_nonneg _) hgt
    have hdiv : (p : ℝ) / 4 < (Real.sqrt disc - 2) / (4 * (a ^ 2 - 1)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    change 0 < (Real.sqrt disc - 2) / (4 * (a ^ 2 - 1)) - (p : ℝ) / 4
    linarith
  have hr_lt1 : r < 1 := by
    by_contra hge
    push Not at hge
    have h1 : 2 * (a ^ 2 - 1) ≤ 2 * (a ^ 2 - 1) * r ^ 2 := by
      have : 1 ≤ r ^ 2 := by nlinarith
      nlinarith
    have h2 : (p : ℝ) * (a ^ 2 - 1) + 2 ≤ ((p : ℝ) * (a ^ 2 - 1) + 2) * r := by nlinarith
    have h3 : 0 < 2 * (a ^ 2 - 1) + ((p : ℝ) * (a ^ 2 - 1) + 2) + (p : ℝ) * (1 - a) := by
      have hpa : 0 < (p : ℝ) * (a ^ 2 - a) := mul_pos (by linarith) (by nlinarith)
      nlinarith
    linarith
  exact ⟨hr_pos, hr_lt1⟩

/-- Phase-1 competitive ratio limit for Algorithm 5 equals `evenOptCR p` (`main.tex:531-550`). -/
lemma evenOpt_phase1_eq_cr {p : ℕ} (hp : 2 ≤ p) :
    let a := evenOptA p
    let r := evenOptR p
    1 + 2 / (a - 1) + ((p : ℝ) + 2 * r) * (a + 1) = evenOptCR p := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  set c := evenOptCR p
  set a := evenOptA p
  set r := evenOptR p
  have ha : 1 < a := one_lt_evenOptA hp
  have ha2 : 0 < a ^ 2 - 1 := by nlinarith
  have hsq_id : (p : ℝ) * a ^ 2 = c - (p : ℝ) - 1 := evenOptA_sq_identity hp
  set f : ℝ := (p : ℝ) * (a ^ 2 - 1) + 2
  set disc := f ^ 2 + 8 * (p : ℝ) * (a ^ 2 - 1) * (a - 1)
  have hdisc_nn : 0 ≤ disc := by
    dsimp only [disc]
    have hprod : 0 ≤ 8 * (p : ℝ) * (a ^ 2 - 1) * (a - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith)) ha2.le) (by linarith)
    nlinarith [sq_nonneg f]
  have hpos_lhs : 0 ≤ 2 * (c - 1) * (a - 1) - f := by
    have hc_lo := (even_cr_bounds hp).1
    have hc_gt : 2 * (p : ℝ) + 3 < c := by
      have hs : 0 < Real.sqrt (8 * ((p : ℝ) - 1)) := Real.sqrt_pos.mpr (by linarith)
      linarith
    have hcm1 : c - 1 = (p : ℝ) * (a ^ 2 + 1) := by linarith
    have hid : 2 * (c - 1) * (a - 1) - f = (p : ℝ) * (a - 1) * (2 * a ^ 2 - a + 1) - 2 := by
      dsimp only [f]
      rw [hcm1]
      ring
    rw [hid]
    have hpa : 2 < (p : ℝ) * (a ^ 2 - 1) := by linarith
    have hpoly : a + 1 < 2 * a ^ 2 - a + 1 := by nlinarith
    have hmul : (p : ℝ) * (a ^ 2 - 1) < (p : ℝ) * (a - 1) * (2 * a ^ 2 - a + 1) := by
      have hfactor : (p : ℝ) * (a ^ 2 - 1) = (p : ℝ) * (a - 1) * (a + 1) := by ring
      rw [hfactor]
      exact mul_lt_mul_of_pos_left hpoly (mul_pos (by linarith) (by linarith))
    linarith
  have hquad_a : (p : ℝ) * (c + 1) * a ^ 2 - (c - 1) ^ 2 * a +
      (c + 1) * (c - 1 - (p : ℝ)) = 0 := by
    have ha_def : 2 * (p : ℝ) * (c + 1) * a = (c - 1) ^ 2 := by
      have hc_lo := (even_cr_bounds hp).1
      have hc_pos : 0 < c + 1 := by linarith [Real.sqrt_nonneg (8 * ((p : ℝ) - 1))]
      have ha_eq : a = (c - 1) ^ 2 / (2 * (p : ℝ) * (c + 1)) := rfl
      rw [ha_eq]
      field_simp [(show (p : ℝ) ≠ 0 by linarith), hc_pos.ne']
    linear_combination -(c + 1) * hsq_id + a * ha_def
  have hsq_eq : (2 * (c - 1) * (a - 1) - f) ^ 2 = disc := by
    dsimp only [disc, f]
    linear_combination -4 * (a - 1) * hquad_a
  have hsqrt_eq : Real.sqrt disc = 2 * (c - 1) * (a - 1) - f := by
    rw [← hsq_eq, Real.sqrt_sq hpos_lhs]
  have hr_eq : r = (Real.sqrt disc - 2) / (4 * (a ^ 2 - 1)) - (p : ℝ) / 4 := rfl
  dsimp only
  change 1 + 2 / (a - 1) + ((p : ℝ) + 2 * r) * (a + 1) = c
  rw [hr_eq, hsqrt_eq]
  dsimp only [f]
  have hne1 : a - 1 ≠ 0 := by linarith
  have hne2 : a ^ 2 - 1 ≠ 0 := ha2.ne'
  field_simp [hne1, hne2]
  ring

/-- Phase-2 competitive ratio limit for Algorithm 5 equals the Phase-1 limit `evenOptCR p`
(`main.tex:523-526`). -/
lemma evenOpt_phase2_eq_cr {p : ℕ} (hp : 2 ≤ p) :
    let a := evenOptA p
    let r := evenOptR p
    (a / (a - 1)) * (2 + ((p : ℝ) + 2 * r) * (a ^ 2 - 1)) / (r * (a ^ 2 - 1) + 1) - 1 =
      evenOptCR p := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  set a := evenOptA p
  set r := evenOptR p
  have ha : 1 < a := one_lt_evenOptA hp
  have hr : 0 < r := (evenOptR_mem_Ioo hp).1
  have hden : 0 < r * (a ^ 2 - 1) + 1 := by
    have : 0 < r * (a ^ 2 - 1) := mul_pos hr (by nlinarith)
    linarith
  have hq : 2 * (a ^ 2 - 1) * r ^ 2 + ((p : ℝ) * (a ^ 2 - 1) + 2) * r + (p : ℝ) * (1 - a) = 0 :=
    evenOptR_quad hp
  have hph1 : 1 + 2 / (a - 1) + ((p : ℝ) + 2 * r) * (a + 1) = evenOptCR p :=
    evenOpt_phase1_eq_cr hp
  dsimp only
  change (a / (a - 1)) * (2 + ((p : ℝ) + 2 * r) * (a ^ 2 - 1)) / (r * (a ^ 2 - 1) + 1) - 1 =
    evenOptCR p
  rw [← hph1]
  have hne1 : a - 1 ≠ 0 := by linarith
  have hne2 : r * (a ^ 2 - 1) + 1 ≠ 0 := hden.ne'
  field_simp [hne1, hne2]
  linear_combination -(a ^ 2 - 1) * hq

/-! ### Generalized Beck–Newman Impossibility Lemma (Lemma 2) -/

/-- **Lemma 2** (`lem:general_becknewman`, `main.tex:589-591`): for `a > 0`, `b > 0`, and
`a^2 - 4b < 0`, no strictly positive infinite sequence `(y_i)_{i=0}^∞` satisfies
`y_{i+2} ≤ a * y_{i+1} - b * y_i` for all `i`. -/
theorem general_becknewman {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hdisc : a ^ 2 - 4 * b < 0)
    (y : ℕ → ℝ) (hy_pos : ∀ i, 0 < y i) (hrec : ∀ i, y (i + 2) ≤ a * y (i + 1) - b * y i) :
    False := by
  set r : ℝ := a / (2 * b)
  have hr_pos : 0 < r := by positivity
  let z : ℕ → ℝ := fun i ↦ r ^ i * y i
  have hz_pos : ∀ i, 0 < z i := fun i ↦ mul_pos (pow_pos hr_pos i) (hy_pos i)
  set δ : ℝ := (4 * b - a ^ 2) / a ^ 2
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    have hnum : 0 < 4 * b - a ^ 2 := by linarith
    positivity
  -- Second difference bound (Equation `eq:general_becknewman_max_concav`, `main.tex:606`).
  have hdiff2 : ∀ i, z (i + 2) - 2 * z (i + 1) + z i ≤ -δ * z (i + 2) := by
    intro i
    have hri : 0 < r ^ (i + 2) := pow_pos hr_pos (i + 2)
    have h1 : a * y (i + 1) - b * y i ≥ y (i + 2) := hrec i
    have hscale : 4 * b / a ^ 2 > 1 := by
      rw [gt_iff_lt, one_lt_div (by positivity)]
      linarith
    have hid :
        z (i + 2) - 2 * z (i + 1) + z i =
          r ^ (i + 2) * (y (i + 2) - (4 * b / a ^ 2) * (a * y (i + 1) - b * y i)) := by
      dsimp only [z, r]
      have hane : a ≠ 0 := ha.ne'
      have hbne : b ≠ 0 := hb.ne'
      have hp1 : (a / (2 * b)) ^ (i + 1) = (a / (2 * b)) ^ i * (a / (2 * b)) := pow_succ _ i
      have hp2 : (a / (2 * b)) ^ (i + 2) = (a / (2 * b)) ^ i * (a / (2 * b)) ^ 2 := by
        rw [pow_add]
      rw [hp1, hp2]
      field_simp [hane, hbne]
      ring
    have hineq :
        y (i + 2) - (4 * b / a ^ 2) * (a * y (i + 1) - b * y i) ≤ -δ * y (i + 2) := by
      have hstep1 :
          y (i + 2) - (4 * b / a ^ 2) * (a * y (i + 1) - b * y i) ≤
            (1 - 4 * b / a ^ 2) * (a * y (i + 1) - b * y i) := by
        linarith
      have hstep2 :
          (1 - 4 * b / a ^ 2) * (a * y (i + 1) - b * y i) ≤
            (1 - 4 * b / a ^ 2) * y (i + 2) := by
        have hneg : 1 - 4 * b / a ^ 2 ≤ 0 := by linarith
        exact mul_le_mul_of_nonpos_left h1 hneg
      have hcoef : 1 - 4 * b / a ^ 2 = -δ := by
        dsimp only [δ]
        field_simp [ha.ne']
        ring
      rw [hcoef] at hstep1 hstep2
      linarith
    rw [hid]
    calc
      r ^ (i + 2) * (y (i + 2) - (4 * b / a ^ 2) * (a * y (i + 1) - b * y i))
          ≤ r ^ (i + 2) * (-δ * y (i + 2)) := mul_le_mul_of_nonneg_left hineq hri.le
      _ = -δ * z (i + 2) := by dsimp only [z]; ring
  -- Define slopes `d i = z (i + 1) - z i`; they strictly decrease.
  let d : ℕ → ℝ := fun i ↦ z (i + 1) - z i
  have hd_step : ∀ i, d (i + 1) ≤ d i - δ * z (i + 2) := fun i ↦ by
    dsimp only [d]
    linarith [hdiff2 i]
  have hd_strict : ∀ i, d (i + 1) < d i := fun i ↦ by
    have := mul_pos hδ_pos (hz_pos (i + 2))
    linarith [hd_step i]
  -- Every slope must remain strictly positive (else `z` eventually turns negative).
  have hd_pos : ∀ i, 0 < d i := by
    intro i
    by_contra hle
    push Not at hle
    have hneg : d (i + 1) < 0 := lt_of_lt_of_le (hd_strict i) hle
    have hd_le_all : ∀ m, d (i + 1 + m) ≤ d (i + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [show i + 1 + (m + 1) = (i + 1 + m) + 1 by omega]
        exact le_trans (hd_strict _).le ihm
    have hz_lin : ∀ m : ℕ, z (i + 1 + m) ≤ z (i + 1) + (m : ℝ) * d (i + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [show i + 1 + (m + 1) = (i + 1 + m) + 1 by omega]
        have hstep : z ((i + 1 + m) + 1) = z (i + 1 + m) + d (i + 1 + m) := by dsimp only [d]; ring
        rw [hstep]
        have hm := hd_le_all m
        push_cast
        linarith
    obtain ⟨m, hm⟩ := exists_nat_gt (z (i + 1) / (-d (i + 1)))
    have hneg_pos : 0 < -d (i + 1) := by linarith
    have hm' : z (i + 1) < (m : ℝ) * (-d (i + 1)) := (div_lt_iff₀ hneg_pos).mp hm
    linarith [hz_lin m, hz_pos (i + 1 + m)]
  -- Since `d i > 0` for all `i`, `z` is increasing, so `z (i + 2) ≥ z 0`, forcing `d N < 0`.
  have hz_ge0 : ∀ i, z 0 ≤ z i := by
    intro i
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      have : 0 < z (i + 1) - z i := hd_pos i
      linarith
  have hd_drop : ∀ n : ℕ, d n ≤ d 0 - (n : ℝ) * (δ * z 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : d (n + 1) ≤ d n - δ * z (n + 2) := hd_step n
      have h2 : δ * z 0 ≤ δ * z (n + 2) := mul_le_mul_of_nonneg_left (hz_ge0 (n + 2)) hδ_pos.le
      push_cast
      linarith
  have hstep_pos : 0 < δ * z 0 := mul_pos hδ_pos (hz_pos 0)
  obtain ⟨N, hN⟩ := exists_nat_gt (d 0 / (δ * z 0))
  have hN' : d 0 < (N : ℝ) * (δ * z 0) := (div_lt_iff₀ hstep_pos).mp hN
  linarith [hd_drop N, hd_pos N]

end Papers.arxiv_2502_07000
