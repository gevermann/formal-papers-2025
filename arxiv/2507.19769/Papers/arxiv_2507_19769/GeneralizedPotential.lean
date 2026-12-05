module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Khare, Avadh Saxena, "Solitons of
   the Symmetric $ϕ^4$-$ϕ^2 |ϕ|$-$ϕ^2$ Triple Well Model", arXiv:2507.19769 (v1),
   https://arxiv.org/abs/2507.19769v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Order.LocalExtr
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Generalized Symmetric Triple-Well Potential, Rescaling, and Field Equations

Formalization of Eq. `(2a)` and Eqs. `(2.1)`–`(2.8)` of Khare and Saxena, covering the
generalized one-parameter family of triple-well potentials `ϕ^(4n) - ϕ^(2n)|ϕ| - ϕ^2`,
complete extrema and global/local regime classification across `c^2 < 4ab`,
`4ab < c^2 < (2n+1)^2 ab / (2n)`, `c^2 = (2n+1)^2 ab / (2n)`, and `c^2 > (2n+1)^2 ab / (2n)`,
dimensional rescaling of the free-energy density, and the rescaled field equations. All proofs
use standard Lean axioms.

## Formalization Notes

* `asphi8.tex`, line 547 prints exponent $1/(2n+1)$ in the local maximum $|\phi_+|$ formula in
  place of $1/(2n-1)$ (`genPotential_line547_exponent_counterexample`).
* `asphi8.tex`, line 568 states $g = G / (2 F_R)$ for Eq. `(2.5)` in place of
  $(G / (2 F_R)) (c / b)^{2 / (2n - 1)}$ (`genGinzburgLandauEnergy_rescaling` and
  `genGinzburgLandauEnergy_line568_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_19769

/-! ### 1. Generalized Potential, Derivative, and Extrema (Eqs. `(2a)`, `(2.1)`–`(2.2)`) -/

/-- Generalized symmetric triple-well potential `V(ϕ)` of Eq. `(2a)`. -/
@[expose] def genPotential (n : ℕ) (a b c d ϕ : ℝ) : ℝ :=
  (a / 2) * ϕ ^ 2 - (|c| / (2 * n + 1 : ℝ)) * ϕ ^ (2 * n) * |ϕ| +
    (b / (4 * n : ℝ)) * ϕ ^ (4 * n) + d

/-- Defining formula for `genPotential`. -/
theorem genPotential_def (n : ℕ) (a b c d : ℝ) :
    genPotential n a b c d = fun ϕ ↦
      (a / 2) * ϕ ^ 2 - (|c| / (2 * n + 1 : ℝ)) * ϕ ^ (2 * n) * |ϕ| +
        (b / (4 * n : ℝ)) * ϕ ^ (4 * n) + d := rfl

/-- Pointwise evaluation of `genPotential`. -/
@[simp]
theorem genPotential_apply (n : ℕ) (a b c d ϕ : ℝ) :
    genPotential n a b c d ϕ =
      (a / 2) * ϕ ^ 2 - (|c| / (2 * n + 1 : ℝ)) * ϕ ^ (2 * n) * |ϕ| +
        (b / (4 * n : ℝ)) * ϕ ^ (4 * n) + d := rfl

/-- First derivative `dV/dϕ` of the generalized potential, Eq. `(2.1)`. -/
@[expose] def genPotentialDeriv (n : ℕ) (a b c ϕ : ℝ) : ℝ :=
  ϕ * (a - |c| * |ϕ| ^ (2 * n - 1) + b * |ϕ| ^ (4 * n - 2))

/-- Defining formula for `genPotentialDeriv`. -/
theorem genPotentialDeriv_def (n : ℕ) (a b c : ℝ) :
    genPotentialDeriv n a b c = fun ϕ ↦
      ϕ * (a - |c| * |ϕ| ^ (2 * n - 1) + b * |ϕ| ^ (4 * n - 2)) := rfl

/-- Pointwise evaluation of `genPotentialDeriv`. -/
@[simp]
theorem genPotentialDeriv_apply (n : ℕ) (a b c ϕ : ℝ) :
    genPotentialDeriv n a b c ϕ =
      ϕ * (a - |c| * |ϕ| ^ (2 * n - 1) + b * |ϕ| ^ (4 * n - 2)) := rfl

private lemma gen_two_mul_sub_one_add_one {n : ℕ} (hn : 1 ≤ n) :
    (2 * n - 1) + 1 = 2 * n := by omega

private lemma gen_abs_pow_even (k : ℕ) (ϕ : ℝ) : |ϕ| ^ (2 * k) = ϕ ^ (2 * k) := by
  rw [pow_mul, sq_abs, ← pow_mul]

private lemma gen_abs_pow_four_mul (n : ℕ) (ϕ : ℝ) : |ϕ| ^ (4 * n) = ϕ ^ (4 * n) := by
  have h : 4 * n = 2 * (2 * n) := by omega
  rw [h, gen_abs_pow_even]

private lemma gen_even_pow_mul_abs_eq_abs_pow (n : ℕ) (ϕ : ℝ) :
    ϕ ^ (2 * n) * |ϕ| = |ϕ| ^ (2 * n + 1) := by
  rw [← gen_abs_pow_even n ϕ, pow_succ]

private lemma gen_hasDerivAt_even_pow_mul_abs {n : ℕ} (hn : 1 ≤ n) (ϕ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x ^ (2 * n) * |x|)
      ((2 * n + 1 : ℝ) * ϕ * |ϕ| ^ (2 * n - 1)) ϕ := by
  rcases lt_trichotomy ϕ 0 with hneg | rfl | hpos
  · have hEq : (fun x : ℝ ↦ x ^ (2 * n) * |x|) =ᶠ[nhds ϕ]
        fun x : ℝ ↦ -(x ^ (2 * n + 1)) := by
      filter_upwards [Iio_mem_nhds hneg] with x hx
      rw [abs_of_neg hx, mul_neg, ← pow_succ]
    have hd : HasDerivAt (fun x : ℝ ↦ -(x ^ (2 * n + 1)))
        (-(((2 * n + 1 : ℕ) : ℝ) * ϕ ^ (2 * n))) ϕ :=
      (hasDerivAt_pow (2 * n + 1) ϕ).neg
    have hval : -(((2 * n + 1 : ℕ) : ℝ) * ϕ ^ (2 * n)) =
        (2 * n + 1 : ℝ) * ϕ * |ϕ| ^ (2 * n - 1) := by
      have hodd : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
      have hpow : ϕ ^ (2 * n) = -(ϕ * |ϕ| ^ (2 * n - 1)) := by
        rw [abs_of_neg hneg, hodd.neg_pow, mul_neg, neg_neg, ← pow_succ',
          gen_two_mul_sub_one_add_one hn]
      push_cast
      rw [hpow]
      ring
    rw [hval] at hd
    exact hd.congr_of_eventuallyEq hEq
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have hslope :
        (fun t : ℝ ↦ t⁻¹ • ((t ^ (2 * n) * |t|) - 0 ^ (2 * n) * |0|)) =ᶠ[nhdsWithin 0 {0}ᶜ]
        fun t : ℝ ↦ t ^ (2 * n - 1) * |t| := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t ≠ 0 := ht
      have h0 : (0 : ℝ) ^ (2 * n) = 0 := zero_pow (by omega)
      rw [h0, zero_mul, sub_zero, smul_eq_mul]
      conv_lhs => rw [← gen_two_mul_sub_one_add_one hn, pow_succ']
      field_simp [ht0]
    have htend : Filter.Tendsto (fun t : ℝ ↦ t ^ (2 * n - 1) * |t|)
        (nhdsWithin 0 {0}ᶜ) (nhds (0 ^ (2 * n - 1) * |0|)) :=
      ((continuous_pow _).mul continuous_abs).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [zero_pow (by omega), zero_mul] at htend
    simpa using htend.congr' hslope.symm
  · have hEq : (fun x : ℝ ↦ x ^ (2 * n) * |x|) =ᶠ[nhds ϕ]
        fun x : ℝ ↦ x ^ (2 * n + 1) := by
      filter_upwards [Ioi_mem_nhds hpos] with x hx
      rw [abs_of_pos hx, ← pow_succ]
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ (2 * n + 1))
        (((2 * n + 1 : ℕ) : ℝ) * ϕ ^ (2 * n)) ϕ :=
      hasDerivAt_pow (2 * n + 1) ϕ
    have hval : (((2 * n + 1 : ℕ) : ℝ) * ϕ ^ (2 * n)) =
        (2 * n + 1 : ℝ) * ϕ * |ϕ| ^ (2 * n - 1) := by
      have hpow : ϕ ^ (2 * n) = ϕ * |ϕ| ^ (2 * n - 1) := by
        rw [abs_of_pos hpos, ← pow_succ', gen_two_mul_sub_one_add_one hn]
      push_cast
      rw [hpow]
      ring
    rw [hval] at hd
    exact hd.congr_of_eventuallyEq hEq

/-- Differentiation of the generalized potential `genPotential` at every `ϕ : ℝ`, Eq. `(2.1)`. -/
theorem hasDerivAt_genPotential {n : ℕ} (hn : 1 ≤ n) (a b c d ϕ : ℝ) :
    HasDerivAt (genPotential n a b c d) (genPotentialDeriv n a b c ϕ) ϕ := by
  have hd1 : HasDerivAt (fun x : ℝ ↦ (a / 2) * x ^ 2) (a * ϕ) ϕ := by
    have h := (hasDerivAt_pow 2 ϕ).const_mul (a / 2)
    convert h using 1
    push_cast
    ring
  have h2n1 : (2 * n + 1 : ℝ) ≠ 0 := by positivity
  have hd2 : HasDerivAt (fun x : ℝ ↦ (|c| / (2 * n + 1 : ℝ)) * (x ^ (2 * n) * |x|))
      (|c| * ϕ * |ϕ| ^ (2 * n - 1)) ϕ := by
    have h := (gen_hasDerivAt_even_pow_mul_abs hn ϕ).const_mul (|c| / (2 * n + 1 : ℝ))
    convert h using 1
    field_simp [h2n1]
  have h4n : (4 * n : ℝ) ≠ 0 := by positivity
  have hd3 : HasDerivAt (fun x : ℝ ↦ (b / (4 * n : ℝ)) * x ^ (4 * n))
      (b * ϕ * |ϕ| ^ (4 * n - 2)) ϕ := by
    have h := (hasDerivAt_pow (4 * n) ϕ).const_mul (b / (4 * n : ℝ))
    convert h using 1
    have hpow : ϕ ^ (4 * n - 1) = ϕ * |ϕ| ^ (4 * n - 2) := by
      have hexp : 4 * n - 1 = 1 + 2 * (2 * n - 1) := by omega
      have hexp2 : 4 * n - 2 = 2 * (2 * n - 1) := by omega
      rw [hexp, pow_add, pow_one, hexp2, gen_abs_pow_even]
    push_cast
    rw [hpow]
    field_simp [h4n]
  have hd := ((hd1.sub hd2).add hd3).add_const d
  convert hd using 1
  · ext x
    dsimp only [Pi.sub_apply, Pi.add_apply]
    simp only [genPotential]
    ring
  · simp only [genPotentialDeriv]
    ring

/-- Even symmetry of the generalized potential: `V(-ϕ) = V(ϕ)`. -/
theorem genPotential_neg (n : ℕ) (a b c d ϕ : ℝ) :
    genPotential n a b c d (-ϕ) = genPotential n a b c d ϕ := by
  have he1 : Even (2 * n) := ⟨n, by omega⟩
  have he2 : Even (4 * n) := ⟨2 * n, by omega⟩
  simp only [genPotential, abs_neg, he1.neg_pow, he2.neg_pow]
  ring

/-- Value of the generalized potential at the origin (`n ≥ 1`): `V(0) = d`. -/
theorem genPotential_zero {n : ℕ} (hn : 1 ≤ n) (a b c d : ℝ) :
    genPotential n a b c d 0 = d := by
  have h2n : (0 : ℝ) ^ (2 * n) = 0 := zero_pow (by omega)
  have h4n : (0 : ℝ) ^ (4 * n) = 0 := zero_pow (by omega)
  simp [genPotential, h2n, h4n]

/-- Extrema characterization of Eq. `(2.2)`: `dV/dϕ = 0` iff `ϕ = 0` or `u = |ϕ|^(2n - 1)`
    solves `b u^2 - |c| u + a = 0`. -/
theorem genPotentialDeriv_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) (a b c ϕ : ℝ) :
    genPotentialDeriv n a b c ϕ = 0 ↔
      ϕ = 0 ∨ b * (|ϕ| ^ (2 * n - 1)) ^ 2 - |c| * |ϕ| ^ (2 * n - 1) + a = 0 := by
  have hexp : 4 * n - 2 = 2 * (2 * n - 1) := by omega
  simp only [genPotentialDeriv, mul_eq_zero, hexp, pow_mul']
  constructor
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr (by linarith)
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr (by linarith)

private lemma genPotential_sub_const_eq {n : ℕ} (hn : 1 ≤ n) (a b c d ϕ : ℝ) :
    genPotential n a b c d ϕ - d =
      |ϕ| ^ 2 * (a / 2 - (|c| / (2 * n + 1 : ℝ)) * |ϕ| ^ (2 * n - 1) +
        (b / (4 * n : ℝ)) * (|ϕ| ^ (2 * n - 1)) ^ 2) := by
  let u := |ϕ| ^ (2 * n - 1)
  have h1 : ϕ ^ 2 = |ϕ| ^ 2 := (sq_abs ϕ).symm
  have h2 : ϕ ^ (2 * n) * |ϕ| = |ϕ| ^ 2 * u := by
    rw [gen_even_pow_mul_abs_eq_abs_pow, ← pow_add]; congr 1; omega
  have h3 : ϕ ^ (4 * n) = |ϕ| ^ 2 * u ^ 2 := by
    have hexp : 4 * n = 2 + 2 * (2 * n - 1) := by omega
    rw [← gen_abs_pow_four_mul n ϕ, hexp, pow_add, pow_mul']
  simp only [genPotential]
  rw [mul_assoc (|c| / (2 * n + 1 : ℝ)), h1, h2, h3]
  change (a / 2) * |ϕ| ^ 2 - (|c| / (2 * n + 1 : ℝ)) * (|ϕ| ^ 2 * u) +
    (b / (4 * n : ℝ)) * (|ϕ| ^ 2 * u ^ 2) + d - d = _
  ring

/-- When `c^2 < 4 a b` with `a, b > 0` and `n ≥ 1`, `ϕ = 0` is the unique global minimum. -/
theorem genPotential_unique_min_of_lt {n : ℕ} (hn : 1 ≤ n) {a b c d ϕ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : c ^ 2 < 4 * a * b) (hϕ : ϕ ≠ 0) :
    genPotential n a b c d 0 < genPotential n a b c d ϕ := by
  rw [genPotential_zero hn]
  have hpos_abs : 0 < |ϕ| := abs_pos.mpr hϕ
  have hsq_c : |c| ^ 2 < 4 * a * b := by simpa [sq_abs] using hc
  let u := |ϕ| ^ (2 * n - 1)
  have hV : genPotential n a b c d ϕ - d =
      |ϕ| ^ 2 * (a / 2 - (|c| / (2 * n + 1 : ℝ)) * u + (b / (4 * n : ℝ)) * u ^ 2) :=
    genPotential_sub_const_eq hn a b c d ϕ
  have h2n1 : (0 : ℝ) < 2 * n + 1 := by positivity
  have h4n : (0 : ℝ) < 4 * n := by positivity
  have hab_pos : 0 < a * b := mul_pos ha hb
  have hquad : 0 < a / 2 - (|c| / (2 * n + 1 : ℝ)) * u + (b / (4 * n : ℝ)) * u ^ 2 := by
    have hdisc : |c| ^ 2 / (2 * n + 1 : ℝ) ^ 2 < (b * a) / (2 * n : ℝ) := by
      have hcmp : 4 * (2 * n : ℝ) ≤ (2 * n + 1 : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (2 * (n : ℝ) - 1)]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hab_pos, sq_nonneg |c|]
    have hsq : 0 ≤ (b / (4 * n : ℝ) * u - |c| / (2 * (2 * n + 1 : ℝ))) ^ 2 := sq_nonneg _
    have hid : b / (4 * n : ℝ) *
        (a / 2 - (|c| / (2 * n + 1 : ℝ)) * u + (b / (4 * n : ℝ)) * u ^ 2) =
        (b / (4 * n : ℝ) * u - |c| / (2 * (2 * n + 1 : ℝ))) ^ 2 +
          ((b * a) / (2 * n : ℝ) - |c| ^ 2 / (2 * n + 1 : ℝ) ^ 2) / 4 := by
      field_simp [h4n.ne', h2n1.ne']
      ring
    have hpos_prod : 0 < b / (4 * n : ℝ) *
        (a / 2 - (|c| / (2 * n + 1 : ℝ)) * u + (b / (4 * n : ℝ)) * u ^ 2) := by
      linarith
    exact pos_of_mul_pos_right hpos_prod (by positivity)
  have hdiff : 0 < genPotential n a b c d ϕ - d := by
    rw [hV]
    exact mul_pos (sq_pos_of_pos hpos_abs) hquad
  linarith

/-- Energy difference `V(ϕ) - V(0)` at any nonzero extremum
    `b |ϕ|^(4n-2) - |c| |ϕ|^(2n-1) + a = 0`. -/
theorem genPotential_extremum_sub_zero {n : ℕ} (hn : 1 ≤ n) {a b c d ϕ : ℝ}
    (hext : b * (|ϕ| ^ (2 * n - 1)) ^ 2 - |c| * |ϕ| ^ (2 * n - 1) + a = 0) :
    genPotential n a b c d ϕ - genPotential n a b c d 0 =
      ((2 * n - 1 : ℝ) * |ϕ| ^ 2 / (4 * n * (2 * n + 1 : ℝ))) *
        ((2 * n + 1 : ℝ) * a - |c| * |ϕ| ^ (2 * n - 1)) := by
  rw [genPotential_zero hn]
  let u := |ϕ| ^ (2 * n - 1)
  have hbu2 : b * u ^ 2 = |c| * u - a := by
    change b * (|ϕ| ^ (2 * n - 1)) ^ 2 = |c| * |ϕ| ^ (2 * n - 1) - a
    linarith
  have h1 : ϕ ^ 2 = |ϕ| ^ 2 := (sq_abs ϕ).symm
  have h2 : ϕ ^ (2 * n) * |ϕ| = |ϕ| ^ 2 * u := by
    rw [gen_even_pow_mul_abs_eq_abs_pow, ← pow_add]
    congr 1; omega
  have h3 : ϕ ^ (4 * n) = |ϕ| ^ 2 * u ^ 2 := by
    have hexp : 4 * n = 2 + 2 * (2 * n - 1) := by omega
    rw [← gen_abs_pow_four_mul n ϕ, hexp, pow_add, pow_mul']
  have h4n : (4 * n : ℝ) ≠ 0 := by positivity
  have h2n1 : (2 * n + 1 : ℝ) ≠ 0 := by positivity
  simp only [genPotential]
  rw [mul_assoc (|c| / (2 * n + 1 : ℝ)), h1, h2, h3]
  change (a / 2) * |ϕ| ^ 2 - |c| / (2 * n + 1 : ℝ) * (|ϕ| ^ 2 * u) +
    b / (4 * n : ℝ) * (|ϕ| ^ 2 * u ^ 2) + d - d = _
  calc (a / 2) * |ϕ| ^ 2 - |c| / (2 * n + 1 : ℝ) * (|ϕ| ^ 2 * u) +
        b / (4 * n : ℝ) * (|ϕ| ^ 2 * u ^ 2) + d - d
      = |ϕ| ^ 2 * (a / 2 - (|c| / (2 * n + 1 : ℝ)) * u + (b * u ^ 2) / (4 * n : ℝ)) := by ring
    _ = |ϕ| ^ 2 * (a / 2 - (|c| / (2 * n + 1 : ℝ)) * u + (|c| * u - a) / (4 * n : ℝ)) := by
        rw [hbu2]
    _ = ((2 * n - 1 : ℝ) * |ϕ| ^ 2 / (4 * n * (2 * n + 1 : ℝ))) *
          ((2 * n + 1 : ℝ) * a - |c| * u) := by
        field_simp [h4n, h2n1]
        ring

/-- Degenerate-minima threshold `c^2 = (2n + 1)^2 a b / (2n)` for the outer extrema
    `|ϕ_-|^(2n - 1) = (|c| + √(c^2 - 4ab)) / (2b)`. -/
theorem genPotential_degenerate_minima_iff {n : ℕ} (hn : 1 ≤ n) {a b c d ϕ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 4 * a * b < c ^ 2)
    (hϕ : |ϕ| ^ (2 * n - 1) = (|c| + √(c ^ 2 - 4 * a * b)) / (2 * b)) :
    genPotential n a b c d ϕ = genPotential n a b c d 0 ↔
      c ^ 2 = ((2 * n + 1 : ℝ) ^ 2 * a * b) / (2 * n) := by
  have hdisc : 0 < c ^ 2 - 4 * a * b := sub_pos.mpr hc
  have hsqrt : √(c ^ 2 - 4 * a * b) ^ 2 = c ^ 2 - 4 * a * b := Real.sq_sqrt hdisc.le
  have hsq_c : |c| ^ 2 = c ^ 2 := sq_abs c
  have hext : b * (|ϕ| ^ (2 * n - 1)) ^ 2 - |c| * |ϕ| ^ (2 * n - 1) + a = 0 := by
    rw [hϕ]
    have h4b : (2 * b) ^ 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ h4b
    let s := √(c ^ 2 - 4 * a * b)
    have hsimp : (2 * b) ^ 2 *
        (b * ((|c| + s) / (2 * b)) ^ 2 - |c| * ((|c| + s) / (2 * b)) + a) =
        b * (|c| + s) ^ 2 - 2 * b * |c| * (|c| + s) + 4 * a * b ^ 2 := by
      field_simp [hb.ne']
      ring
    rw [mul_zero, hsimp]
    dsimp only [s]
    nlinarith [hsqrt, hsq_c]
  rw [sub_eq_zero.symm, genPotential_extremum_sub_zero hn hext, mul_eq_zero]
  have hϕ_ne : ϕ ≠ 0 := by
    intro h0
    rw [h0, abs_zero, zero_pow (by omega)] at hϕ
    have hpos_num : 0 < (|c| + √(c ^ 2 - 4 * a * b)) / (2 * b) := by
      have : 0 ≤ |c| := abs_nonneg c
      have : 0 < √(c ^ 2 - 4 * a * b) := Real.sqrt_pos.mpr hdisc
      positivity
    linarith
  have hpref_ne : (2 * n - 1 : ℝ) * |ϕ| ^ 2 / (4 * n * (2 * n + 1 : ℝ)) ≠ 0 := by
    have : (0 : ℝ) < 2 * n - 1 := by
      have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      linarith
    have : 0 < |ϕ| := abs_pos.mpr hϕ_ne
    positivity
  simp only [hpref_ne, false_or, sub_eq_zero]
  rw [hϕ]
  have h2n_ne : (2 * n : ℝ) ≠ 0 := by positivity
  constructor
  · intro h
    have h1 : |c| * √(c ^ 2 - 4 * a * b) = 2 * (2 * n + 1 : ℝ) * a * b - c ^ 2 := by
      have h' : (2 * n + 1 : ℝ) * a * (2 * b) = |c| * (|c| + √(c ^ 2 - 4 * a * b)) := by
        have h'' := congrArg (· * (2 * b)) h
        rw [mul_assoc |c|, div_mul_cancel₀ _ (by positivity)] at h''
        linarith
      nlinarith [hsq_c]
    have h2 : (|c| * √(c ^ 2 - 4 * a * b)) ^ 2 = (2 * (2 * n + 1 : ℝ) * a * b - c ^ 2) ^ 2 := by
      rw [h1]
    have h3 : (|c| * √(c ^ 2 - 4 * a * b)) ^ 2 = c ^ 2 * (c ^ 2 - 4 * a * b) := by
      calc (|c| * √(c ^ 2 - 4 * a * b)) ^ 2
          = |c| ^ 2 * √(c ^ 2 - 4 * a * b) ^ 2 := by ring
        _ = c ^ 2 * (c ^ 2 - 4 * a * b) := by rw [hsq_c, hsqrt]
    rw [h3] at h2
    have h4 : 2 * (n : ℝ) * c ^ 2 = (2 * n + 1 : ℝ) ^ 2 * a * b := by
      have h4' : 4 * (2 * n : ℝ) * a * b * c ^ 2 =
          4 * (2 * n + 1 : ℝ) ^ 2 * a ^ 2 * b ^ 2 := by linarith
      have hab : 4 * a * b ≠ 0 := by positivity
      apply mul_left_cancel₀ hab
      linarith
    rw [eq_div_iff h2n_ne]
    linarith
  · intro hcsq
    have hcsq' : 2 * (n : ℝ) * c ^ 2 = (2 * n + 1 : ℝ) ^ 2 * a * b := by
      have h'' := congrArg (· * (2 * n : ℝ)) hcsq
      rw [div_mul_cancel₀ _ h2n_ne] at h''
      linarith
    have hsab : √(a * b) ^ 2 = a * b := Real.sq_sqrt (mul_pos ha hb).le
    have h1 : (2 * n : ℝ) * (c ^ 2 - 4 * a * b) = ((2 * n - 1 : ℝ) * √(a * b)) ^ 2 := by
      nlinarith [hsab]
    have h2 : √((2 * n : ℝ) * (c ^ 2 - 4 * a * b)) = (2 * n - 1 : ℝ) * √(a * b) := by
      rw [h1, Real.sqrt_sq]
      have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      have : 0 ≤ √(a * b) := Real.sqrt_nonneg _
      nlinarith
    have h3 : (2 * n : ℝ) * |c| ^ 2 = ((2 * n + 1 : ℝ) * √(a * b)) ^ 2 := by
      nlinarith [hsq_c, hsab]
    have h4 : √((2 * n : ℝ) * |c| ^ 2) = (2 * n + 1 : ℝ) * √(a * b) := by
      rw [h3, Real.sqrt_sq (by positivity)]
    have h5 : √(2 * n : ℝ) * (|c| + √(c ^ 2 - 4 * a * b)) = 4 * n * √(a * b) := by
      have hr1 : √(2 * n : ℝ) * |c| = √((2 * n : ℝ) * |c| ^ 2) := by
        calc √(2 * n : ℝ) * |c|
            = √(2 * n : ℝ) * √(|c| ^ 2) := by rw [Real.sqrt_sq (abs_nonneg c)]
          _ = √((2 * n : ℝ) * |c| ^ 2) := (Real.sqrt_mul (by positivity) _).symm
      have hr2 : √(2 * n : ℝ) * √(c ^ 2 - 4 * a * b) = √((2 * n : ℝ) * (c ^ 2 - 4 * a * b)) :=
        (Real.sqrt_mul (by positivity) _).symm
      linarith
    have hsq2n : √(2 * n : ℝ) ^ 2 = 2 * n := Real.sq_sqrt (by positivity)
    have h6 : |c| + √(c ^ 2 - 4 * a * b) = 2 * √(2 * n : ℝ) * √(a * b) := by
      have hsq2n_ne : √(2 * n : ℝ) ≠ 0 := by
        intro hz
        have : √(2 * n : ℝ) ^ 2 = 0 := by rw [hz]; ring
        linarith [show (0 : ℝ) < 2 * n by positivity]
      apply mul_left_cancel₀ hsq2n_ne
      calc √(2 * n : ℝ) * (|c| + √(c ^ 2 - 4 * a * b))
          = 4 * n * √(a * b) := h5
        _ = 2 * √(2 * n : ℝ) ^ 2 * √(a * b) := by rw [hsq2n]; ring
        _ = √(2 * n : ℝ) * (2 * √(2 * n : ℝ) * √(a * b)) := by ring
    have h7 : |c| * (|c| + √(c ^ 2 - 4 * a * b)) = 2 * (2 * n + 1 : ℝ) * a * b := by
      rw [h6]
      have hr1 : √(2 * n : ℝ) * |c| = (2 * n + 1 : ℝ) * √(a * b) := by
        calc √(2 * n : ℝ) * |c|
            = √(2 * n : ℝ) * √(|c| ^ 2) := by rw [Real.sqrt_sq (abs_nonneg c)]
          _ = √((2 * n : ℝ) * |c| ^ 2) := (Real.sqrt_mul (by positivity) _).symm
          _ = (2 * n + 1 : ℝ) * √(a * b) := h4
      calc |c| * (2 * √(2 * n : ℝ) * √(a * b))
          = 2 * (√(2 * n : ℝ) * |c|) * √(a * b) := by ring
        _ = 2 * ((2 * n + 1 : ℝ) * √(a * b)) * √(a * b) := by rw [hr1]
        _ = 2 * (2 * n + 1 : ℝ) * √(a * b) ^ 2 := by ring
        _ = 2 * (2 * n + 1 : ℝ) * a * b := by rw [hsab]; ring
    rw [mul_div_assoc', eq_div_iff (by positivity)]
    linarith

/-- Inner nonzero positive critical radius `|ϕ_+|` of Eq. `(2.2)` (lines 540–541). -/
@[expose] def genRootPlus (n : ℕ) (a b c : ℝ) : ℝ :=
  ((|c| - √(c ^ 2 - 4 * a * b)) / (2 * b)) ^ (1 / (2 * n - 1 : ℝ))

theorem genRootPlus_def (n : ℕ) (a b c : ℝ) :
    genRootPlus n a b c =
      ((|c| - √(c ^ 2 - 4 * a * b)) / (2 * b)) ^ (1 / (2 * n - 1 : ℝ)) := rfl

/-- Outer nonzero positive critical radius `|ϕ_-|` of Eq. `(2.2)` (lines 539–540). -/
@[expose] def genRootMinus (n : ℕ) (a b c : ℝ) : ℝ :=
  ((|c| + √(c ^ 2 - 4 * a * b)) / (2 * b)) ^ (1 / (2 * n - 1 : ℝ))

theorem genRootMinus_def (n : ℕ) (a b c : ℝ) :
    genRootMinus n a b c =
      ((|c| + √(c ^ 2 - 4 * a * b)) / (2 * b)) ^ (1 / (2 * n - 1 : ℝ)) := rfl

private lemma gen_pow_two_mul_sub_one_rootPlus {n : ℕ} (hn : 1 ≤ n) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 4 * a * b < c ^ 2) :
    genRootPlus n a b c ^ (2 * n - 1) = (|c| - √(c ^ 2 - 4 * a * b)) / (2 * b) := by
  have h2n1 : (2 * n - 1 : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; linarith
  have hsq : √(c ^ 2 - 4 * a * b) < |c| := by
    rw [← Real.sqrt_sq (abs_nonneg c), sq_abs]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith [mul_pos ha hb])
  have hbase : 0 ≤ (|c| - √(c ^ 2 - 4 * a * b)) / (2 * b) := by
    exact div_nonneg (sub_nonneg.mpr hsq.le) (by positivity)
  rw [genRootPlus_def, ← Real.rpow_natCast _ (2 * n - 1), ← Real.rpow_mul hbase]
  rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    one_div_mul_cancel h2n1, Real.rpow_one]

private lemma gen_pow_two_mul_sub_one_rootMinus {n : ℕ} (hn : 1 ≤ n) {a b c : ℝ}
    (hb : 0 < b) :
    genRootMinus n a b c ^ (2 * n - 1) = (|c| + √(c ^ 2 - 4 * a * b)) / (2 * b) := by
  have h2n1 : (2 * n - 1 : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; linarith
  have hbase : 0 ≤ (|c| + √(c ^ 2 - 4 * a * b)) / (2 * b) := by positivity
  rw [genRootMinus_def, ← Real.rpow_natCast _ (2 * n - 1), ← Real.rpow_mul hbase]
  rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    one_div_mul_cancel h2n1, Real.rpow_one]

private lemma genRootPlus_pos {n : ℕ} {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 4 * a * b < c ^ 2) :
    0 < genRootPlus n a b c := by
  have hsq : √(c ^ 2 - 4 * a * b) < |c| := by
    rw [← Real.sqrt_sq (abs_nonneg c), sq_abs]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith [mul_pos ha hb])
  exact Real.rpow_pos_of_pos (div_pos (sub_pos.mpr hsq) (by positivity)) _

private lemma genRootPlus_lt_genRootMinus {n : ℕ} (hn : 1 ≤ n) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 4 * a * b < c ^ 2) :
    genRootPlus n a b c < genRootMinus n a b c := by
  have h1 : (|c| - √(c ^ 2 - 4 * a * b)) / (2 * b) <
      (|c| + √(c ^ 2 - 4 * a * b)) / (2 * b) := by
    apply div_lt_div_of_pos_right _ (by positivity)
    linarith [Real.sqrt_pos.mpr (by linarith : 0 < c ^ 2 - 4 * a * b)]
  have h2n1 : (0 : ℝ) < 1 / (2 * n - 1 : ℝ) := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    exact one_div_pos.mpr (by linarith)
  have hbase : 0 ≤ (|c| - √(c ^ 2 - 4 * a * b)) / (2 * b) := by
    have hsq : √(c ^ 2 - 4 * a * b) < |c| := by
      rw [← Real.sqrt_sq (abs_nonneg c), sq_abs]
      exact Real.sqrt_lt_sqrt (by linarith) (by linarith [mul_pos ha hb])
    exact div_nonneg (sub_nonneg.mpr hsq.le) (by positivity)
  exact Real.rpow_lt_rpow hbase h1 h2n1

private lemma gen_deriv_factor {n : ℕ} (hn : 1 ≤ n) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 4 * a * b < c ^ 2) {r : ℝ} (hr : 0 ≤ r) :
    genPotentialDeriv n a b c r =
      r * b * (r ^ (2 * n - 1) - genRootPlus n a b c ^ (2 * n - 1)) *
        (r ^ (2 * n - 1) - genRootMinus n a b c ^ (2 * n - 1)) := by
  have hexp : 4 * n - 2 = 2 * (2 * n - 1) := by omega
  have hsq : √(c ^ 2 - 4 * a * b) ^ 2 = c ^ 2 - 4 * a * b := Real.sq_sqrt (by linarith)
  have hcsq : |c| ^ 2 = c ^ 2 := sq_abs c
  rw [genPotentialDeriv_apply, abs_of_nonneg hr, hexp, pow_mul',
    gen_pow_two_mul_sub_one_rootPlus hn ha hb hc,
    gen_pow_two_mul_sub_one_rootMinus hn hb]
  have hsum : (|c| - √(c ^ 2 - 4 * a * b)) / (2 * b) +
      (|c| + √(c ^ 2 - 4 * a * b)) / (2 * b) = |c| / b := by
    field_simp [hb.ne']; ring
  have hprod : ((|c| - √(c ^ 2 - 4 * a * b)) / (2 * b)) *
      ((|c| + √(c ^ 2 - 4 * a * b)) / (2 * b)) = a / b := by
    field_simp [hb.ne']
    linear_combination hcsq - hsq
  calc r * (a - |c| * r ^ (2 * n - 1) + b * (r ^ (2 * n - 1)) ^ 2)
      = r * b * ((r ^ (2 * n - 1)) ^ 2 - (|c| / b) * r ^ (2 * n - 1) + a / b) := by
        field_simp [hb.ne']; ring
    _ = r * b * ((r ^ (2 * n - 1)) ^ 2 -
          (((|c| - √(c ^ 2 - 4 * a * b)) / (2 * b) +
            (|c| + √(c ^ 2 - 4 * a * b)) / (2 * b)) * r ^ (2 * n - 1)) +
          (((|c| - √(c ^ 2 - 4 * a * b)) / (2 * b)) *
            ((|c| + √(c ^ 2 - 4 * a * b)) / (2 * b)))) := by rw [hsum, hprod]
    _ = r * b * (r ^ (2 * n - 1) - (|c| - √(c ^ 2 - 4 * a * b)) / (2 * b)) *
          (r ^ (2 * n - 1) - (|c| + √(c ^ 2 - 4 * a * b)) / (2 * b)) := by ring

private lemma gen_localMin_of_deriv_sign {f f' : ℝ → ℝ} {l u x₀ : ℝ}
    (hl : l < x₀) (hu : x₀ < u) (hd : ∀ x, HasDerivAt f (f' x) x)
    (hleft : ∀ x ∈ Set.Ioo l x₀, f' x ≤ 0) (hright : ∀ x ∈ Set.Ioo x₀ u, 0 ≤ f' x) :
    IsLocalMin f x₀ := by
  have hanti : AntitoneOn f (Set.Icc l x₀) :=
    antitoneOn_of_deriv_nonpos (convex_Icc l x₀)
      (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by rw [interior_Icc] at hx; rw [(hd x).deriv]; exact hleft x hx)
  have hmono : MonotoneOn f (Set.Icc x₀ u) :=
    monotoneOn_of_deriv_nonneg (convex_Icc x₀ u)
      (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by rw [interior_Icc] at hx; rw [(hd x).deriv]; exact hright x hx)
  rw [IsLocalMin, IsMinFilter, eventually_nhds_iff]
  refine ⟨Set.Ioo l u, fun x hx ↦ ?_, isOpen_Ioo, ⟨hl, hu⟩⟩
  rcases le_or_gt x x₀ with hle | hgt
  · exact hanti ⟨le_of_lt hx.1, hle⟩ ⟨le_of_lt hl, le_rfl⟩ hle
  · exact hmono ⟨le_rfl, le_of_lt hu⟩ ⟨le_of_lt hgt, le_of_lt hx.2⟩ (le_of_lt hgt)

private lemma gen_localMax_of_deriv_sign {f f' : ℝ → ℝ} {l u x₀ : ℝ}
    (hl : l < x₀) (hu : x₀ < u) (hd : ∀ x, HasDerivAt f (f' x) x)
    (hleft : ∀ x ∈ Set.Ioo l x₀, 0 ≤ f' x) (hright : ∀ x ∈ Set.Ioo x₀ u, f' x ≤ 0) :
    IsLocalMax f x₀ := by
  have hmin : IsLocalMin (fun x ↦ -f x) x₀ :=
    gen_localMin_of_deriv_sign hl hu (fun x ↦ (hd x).neg)
      (fun x hx ↦ neg_nonpos.mpr (hleft x hx)) (fun x hx ↦ neg_nonneg.mpr (hright x hx))
  simpa [IsLocalMin, IsLocalMax, IsMinFilter, IsMaxFilter] using hmin

private lemma gen_isLocalMin_neg_of_even {f : ℝ → ℝ} {x₀ : ℝ}
    (heven : ∀ x, f (-x) = f x) (hmin : IsLocalMin f x₀) : IsLocalMin f (-x₀) := by
  rw [IsLocalMin, IsMinFilter, eventually_nhds_iff] at hmin ⊢
  obtain ⟨U, hU, hopen, hx₀⟩ := hmin
  refine ⟨Neg.neg ⁻¹' U, fun x hx ↦ ?_, hopen.preimage continuous_neg, by simpa using hx₀⟩
  rw [← heven x, heven x₀]; exact hU (-x) hx

private lemma gen_isLocalMax_neg_of_even {f : ℝ → ℝ} {x₀ : ℝ}
    (heven : ∀ x, f (-x) = f x) (hmax : IsLocalMax f x₀) : IsLocalMax f (-x₀) := by
  rw [IsLocalMax, IsMaxFilter, eventually_nhds_iff] at hmax ⊢
  obtain ⟨U, hU, hopen, hx₀⟩ := hmax
  refine ⟨Neg.neg ⁻¹' U, fun x hx ↦ ?_, hopen.preimage continuous_neg, by simpa using hx₀⟩
  rw [← heven x, heven x₀]; exact hU (-x) hx

private lemma gen_pow_lt_pow_of_nonneg {x y : ℝ} {k : ℕ} (hk : 1 ≤ k) (hx : 0 ≤ x) (hxy : x < y) :
    x ^ k < y ^ k := by
  have hne : k ≠ 0 := by omega
  exact pow_lt_pow_left₀ hxy hx hne

/-- Metastable regime `4ab < c^2 < (2n + 1)^2 ab / (2n)` for `n ≥ 1`, `a, b > 0` (lines 538–541):
    `ϕ = 0` is the unique global minimum, `ϕ = ± |ϕ_-|` are strict local minima, and
    `ϕ = ± |ϕ_+|` are strict local maxima. -/
theorem genPotential_metastable {n : ℕ} (hn : 1 ≤ n) {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc1 : 4 * a * b < c ^ 2)
    (hc2 : c ^ 2 < ((2 * n + 1 : ℝ) ^ 2 * a * b) / (2 * n)) :
    (∀ ϕ : ℝ, ϕ ≠ 0 → genPotential n a b c d 0 < genPotential n a b c d ϕ) ∧
      IsLocalMin (genPotential n a b c d) (genRootMinus n a b c) ∧
      IsLocalMin (genPotential n a b c d) (-genRootMinus n a b c) ∧
      IsLocalMax (genPotential n a b c d) (genRootPlus n a b c) ∧
      IsLocalMax (genPotential n a b c d) (-genRootPlus n a b c) := by
  have h2n1_ne0 : 2 * n - 1 ≠ 0 := by omega
  have hrp_pos : 0 < genRootPlus n a b c := genRootPlus_pos ha hb hc1
  have hrp_lt : genRootPlus n a b c < genRootMinus n a b c :=
    genRootPlus_lt_genRootMinus hn ha hb hc1
  have hrm_pos : 0 < genRootMinus n a b c := lt_trans hrp_pos hrp_lt
  have h2n : (0 : ℝ) < 2 * n := by positivity
  have h2n1 : (0 : ℝ) < 2 * n + 1 := by positivity
  have h4n : (0 : ℝ) < 4 * n := by positivity
  have hglobal :
      ∀ ϕ : ℝ, ϕ ≠ 0 → genPotential n a b c d 0 < genPotential n a b c d ϕ := by
    intro ϕ hϕ
    rw [genPotential_zero hn]
    have hpos_abs : 0 < |ϕ| := abs_pos.mpr hϕ
    let u := |ϕ| ^ (2 * n - 1)
    have hV : genPotential n a b c d ϕ - d =
        |ϕ| ^ 2 * (a / 2 - (|c| / (2 * n + 1 : ℝ)) * u + (b / (4 * n : ℝ)) * u ^ 2) :=
      genPotential_sub_const_eq hn a b c d ϕ
    have hdisc : |c| ^ 2 / (2 * n + 1 : ℝ) ^ 2 < (b * a) / (2 * n : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) h2n, sq_abs]
      have hmul := (lt_div_iff₀ h2n).mp hc2
      nlinarith
    have hsq : 0 ≤ (b / (4 * n : ℝ) * u - |c| / (2 * (2 * n + 1 : ℝ))) ^ 2 := sq_nonneg _
    have hid : b / (4 * n : ℝ) *
        (a / 2 - (|c| / (2 * n + 1 : ℝ)) * u + (b / (4 * n : ℝ)) * u ^ 2) =
        (b / (4 * n : ℝ) * u - |c| / (2 * (2 * n + 1 : ℝ))) ^ 2 +
          ((b * a) / (2 * n : ℝ) - |c| ^ 2 / (2 * n + 1 : ℝ) ^ 2) / 4 := by
      field_simp [h4n.ne', h2n1.ne']; ring
    have hquad : 0 < a / 2 - (|c| / (2 * n + 1 : ℝ)) * u + (b / (4 * n : ℝ)) * u ^ 2 := by
      have hprod : 0 < b / (4 * n : ℝ) *
          (a / 2 - (|c| / (2 * n + 1 : ℝ)) * u + (b / (4 * n : ℝ)) * u ^ 2) := by linarith
      exact pos_of_mul_pos_right hprod (by positivity)
    linarith [mul_pos (sq_pos_of_pos hpos_abs) hquad]
  have hmin_pos : IsLocalMin (genPotential n a b c d) (genRootMinus n a b c) := by
    refine gen_localMin_of_deriv_sign hrp_lt (lt_add_one (genRootMinus n a b c))
      (hasDerivAt_genPotential hn a b c d) ?_ ?_
    · intro x hx
      have hx0 : 0 < x := lt_trans hrp_pos hx.1
      rw [gen_deriv_factor hn ha hb hc1 hx0.le]
      have h1 : 0 < x ^ (2 * n - 1) - genRootPlus n a b c ^ (2 * n - 1) :=
        sub_pos.mpr (pow_lt_pow_left₀ hx.1 hrp_pos.le h2n1_ne0)
      have h2 : x ^ (2 * n - 1) - genRootMinus n a b c ^ (2 * n - 1) < 0 :=
        sub_neg.mpr (pow_lt_pow_left₀ hx.2 hx0.le h2n1_ne0)
      exact (mul_neg_of_pos_of_neg (mul_pos (mul_pos hx0 hb) h1) h2).le
    · intro x hx
      have hx0 : 0 < x := lt_trans hrm_pos hx.1
      rw [gen_deriv_factor hn ha hb hc1 hx0.le]
      have h1 : 0 < x ^ (2 * n - 1) - genRootPlus n a b c ^ (2 * n - 1) :=
        sub_pos.mpr (pow_lt_pow_left₀ (lt_trans hrp_lt hx.1) hrp_pos.le h2n1_ne0)
      have h2 : 0 < x ^ (2 * n - 1) - genRootMinus n a b c ^ (2 * n - 1) :=
        sub_pos.mpr (pow_lt_pow_left₀ hx.1 hrm_pos.le h2n1_ne0)
      positivity
  have hmax_pos : IsLocalMax (genPotential n a b c d) (genRootPlus n a b c) := by
    refine gen_localMax_of_deriv_sign hrp_pos hrp_lt (hasDerivAt_genPotential hn a b c d) ?_ ?_
    · intro x hx
      rw [gen_deriv_factor hn ha hb hc1 hx.1.le]
      have h1 : x ^ (2 * n - 1) - genRootPlus n a b c ^ (2 * n - 1) < 0 :=
        sub_neg.mpr (pow_lt_pow_left₀ hx.2 hx.1.le h2n1_ne0)
      have h2 : x ^ (2 * n - 1) - genRootMinus n a b c ^ (2 * n - 1) < 0 :=
        sub_neg.mpr (pow_lt_pow_left₀ (lt_trans hx.2 hrp_lt) hx.1.le h2n1_ne0)
      exact (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos hx.1 hb) h1) h2).le
    · intro x hx
      have hx0 : 0 < x := lt_trans hrp_pos hx.1
      rw [gen_deriv_factor hn ha hb hc1 hx0.le]
      have h1 : 0 < x ^ (2 * n - 1) - genRootPlus n a b c ^ (2 * n - 1) :=
        sub_pos.mpr (pow_lt_pow_left₀ hx.1 hrp_pos.le h2n1_ne0)
      have h2 : x ^ (2 * n - 1) - genRootMinus n a b c ^ (2 * n - 1) < 0 :=
        sub_neg.mpr (pow_lt_pow_left₀ hx.2 hx0.le h2n1_ne0)
      exact (mul_neg_of_pos_of_neg (mul_pos (mul_pos hx0 hb) h1) h2).le
  exact ⟨hglobal, hmin_pos, gen_isLocalMin_neg_of_even (genPotential_neg n a b c d) hmin_pos,
    hmax_pos, gen_isLocalMax_neg_of_even (genPotential_neg n a b c d) hmax_pos⟩

/-- Degenerate regime `2 n c^2 = (2n + 1)^2 ab` (`c ≠ 0`) for `n ≥ 1`, `a, b > 0` (lines 542–545):
    three degenerate global minima at `ϕ = 0` and `ϕ = ± |ϕ_-|` with common value `d`. -/
theorem genPotential_degenerate {n : ℕ} (hn : 1 ≤ n) {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : c ≠ 0)
    (hdeg : 2 * (n : ℝ) * c ^ 2 = (2 * n + 1 : ℝ) ^ 2 * a * b) :
    genPotential n a b c d (genRootMinus n a b c) = d ∧
      genPotential n a b c d (-genRootMinus n a b c) = d ∧
      (∀ ϕ : ℝ, d ≤ genPotential n a b c d ϕ) ∧
      (∀ ϕ : ℝ, genPotential n a b c d ϕ = d ↔
        ϕ = 0 ∨ ϕ = genRootMinus n a b c ∨ ϕ = -genRootMinus n a b c) := by
  have h2n : (0 : ℝ) < 2 * n := by positivity
  have h2n1 : (0 : ℝ) < 2 * n + 1 := by positivity
  have h4n : (0 : ℝ) < 4 * n := by positivity
  have hc4 : 4 * a * b < c ^ 2 := by
    have hdiff : (2 * n : ℝ) * (c ^ 2 - 4 * a * b) = (2 * n - 1 : ℝ) ^ 2 * a * b := by
      linarith
    have h1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hpos : 0 < (2 * n - 1 : ℝ) ^ 2 * a * b := mul_pos (mul_pos (by nlinarith) ha) hb
    nlinarith
  have hcsq_eq : c ^ 2 = ((2 * n + 1 : ℝ) ^ 2 * a * b) / (2 * n) := by
    rw [eq_div_iff h2n.ne']; linarith
  have hrm_pow : |genRootMinus n a b c| ^ (2 * n - 1) =
      (|c| + √(c ^ 2 - 4 * a * b)) / (2 * b) := by
    have hrm_pos : 0 < genRootMinus n a b c := by
      rw [genRootMinus_def]; exact Real.rpow_pos_of_pos (by positivity) _
    rw [abs_of_pos hrm_pos, gen_pow_two_mul_sub_one_rootMinus hn hb]
  have hval : genPotential n a b c d (genRootMinus n a b c) = d := by
    have hiff := genPotential_degenerate_minima_iff (d := d) hn ha hb hc4 hrm_pow
    rw [genPotential_zero hn] at hiff
    exact hiff.mpr hcsq_eq
  have hval_neg : genPotential n a b c d (-genRootMinus n a b c) = d := by
    rw [genPotential_neg, hval]
  have hrm_val : genRootMinus n a b c ^ (2 * n - 1) =
      (2 * n : ℝ) * |c| / ((2 * n + 1 : ℝ) * b) := by
    have hsab : √(a * b) ^ 2 = a * b := Real.sq_sqrt (mul_pos ha hb).le
    have hsq_c : |c| ^ 2 = c ^ 2 := sq_abs c
    have h1 : (2 * n : ℝ) * (c ^ 2 - 4 * a * b) = ((2 * n - 1 : ℝ) * √(a * b)) ^ 2 := by
      nlinarith [hsab]
    have h2 : √((2 * n : ℝ) * (c ^ 2 - 4 * a * b)) = (2 * n - 1 : ℝ) * √(a * b) := by
      have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      rw [h1, Real.sqrt_sq (mul_nonneg (by linarith) (Real.sqrt_nonneg _))]
    have h3 : (2 * n : ℝ) * |c| ^ 2 = ((2 * n + 1 : ℝ) * √(a * b)) ^ 2 := by
      nlinarith [hsq_c, hsab]
    have h4 : √((2 * n : ℝ) * |c| ^ 2) = (2 * n + 1 : ℝ) * √(a * b) := by
      rw [h3, Real.sqrt_sq (by positivity)]
    have hr1 : √(2 * n : ℝ) * |c| = (2 * n + 1 : ℝ) * √(a * b) := by
      rw [← Real.sqrt_sq (abs_nonneg c), ← Real.sqrt_mul h2n.le, h4]
    have hr2 : √(2 * n : ℝ) * √(c ^ 2 - 4 * a * b) = (2 * n - 1 : ℝ) * √(a * b) := by
      rw [← Real.sqrt_mul h2n.le, h2]
    have hlin : √(2 * n : ℝ) * (|c| + √(c ^ 2 - 4 * a * b)) = 4 * n * √(a * b) := by linarith
    have hroot_sum : (2 * n + 1 : ℝ) * (|c| + √(c ^ 2 - 4 * a * b)) = 4 * n * |c| := by
      have hsq2n : √(2 * n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr h2n).ne'
      apply mul_left_cancel₀ hsq2n
      calc √(2 * n : ℝ) * ((2 * n + 1 : ℝ) * (|c| + √(c ^ 2 - 4 * a * b)))
          = (2 * n + 1 : ℝ) * (√(2 * n : ℝ) * (|c| + √(c ^ 2 - 4 * a * b))) := by ring
        _ = (2 * n + 1 : ℝ) * (4 * n * √(a * b)) := by rw [hlin]
        _ = 4 * n * ((2 * n + 1 : ℝ) * √(a * b)) := by ring
        _ = 4 * n * (√(2 * n : ℝ) * |c|) := by rw [hr1]
        _ = √(2 * n : ℝ) * (4 * n * |c|) := by ring
    rw [gen_pow_two_mul_sub_one_rootMinus hn hb, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination b * hroot_sum
  have hfact : ∀ ϕ : ℝ, genPotential n a b c d ϕ - d =
      (4 * n : ℝ) / b * |ϕ| ^ 2 *
        (b / (4 * n : ℝ) * |ϕ| ^ (2 * n - 1) - |c| / (2 * (2 * n + 1 : ℝ))) ^ 2 := by
    intro ϕ
    let u := |ϕ| ^ (2 * n - 1)
    have hV : genPotential n a b c d ϕ - d =
        |ϕ| ^ 2 * (a / 2 - (|c| / (2 * n + 1 : ℝ)) * u + (b / (4 * n : ℝ)) * u ^ 2) :=
      genPotential_sub_const_eq hn a b c d ϕ
    have hzero : (b * a) / (2 * n : ℝ) - |c| ^ 2 / (2 * n + 1 : ℝ) ^ 2 = 0 := by
      rw [sub_eq_zero, div_eq_div_iff h2n.ne' (by positivity), sq_abs]
      linarith
    have hid : b / (4 * n : ℝ) *
        (a / 2 - (|c| / (2 * n + 1 : ℝ)) * u + (b / (4 * n : ℝ)) * u ^ 2) =
        (b / (4 * n : ℝ) * u - |c| / (2 * (2 * n + 1 : ℝ))) ^ 2 := by
      have hsub : b / (4 * n : ℝ) *
          (a / 2 - (|c| / (2 * n + 1 : ℝ)) * u + (b / (4 * n : ℝ)) * u ^ 2) -
          (b / (4 * n : ℝ) * u - |c| / (2 * (2 * n + 1 : ℝ))) ^ 2 =
          ((b * a) / (2 * n : ℝ) - |c| ^ 2 / (2 * n + 1 : ℝ) ^ 2) / 4 := by
        field_simp [h4n.ne', h2n1.ne']; ring
      rw [hzero, zero_div] at hsub; linarith
    calc genPotential n a b c d ϕ - d
        = |ϕ| ^ 2 * (a / 2 - (|c| / (2 * n + 1 : ℝ)) * u + (b / (4 * n : ℝ)) * u ^ 2) := hV
      _ = (4 * n : ℝ) / b * |ϕ| ^ 2 * (b / (4 * n : ℝ) *
            (a / 2 - (|c| / (2 * n + 1 : ℝ)) * u + (b / (4 * n : ℝ)) * u ^ 2)) := by
          field_simp [h4n.ne', hb.ne']
      _ = (4 * n : ℝ) / b * |ϕ| ^ 2 *
            (b / (4 * n : ℝ) * |ϕ| ^ (2 * n - 1) - |c| / (2 * (2 * n + 1 : ℝ))) ^ 2 := by
          rw [hid]
  refine ⟨hval, hval_neg, fun ϕ ↦ ?_, fun ϕ ↦ ?_⟩
  · have hnonneg : 0 ≤ (4 * n : ℝ) / b * |ϕ| ^ 2 *
        (b / (4 * n : ℝ) * |ϕ| ^ (2 * n - 1) - |c| / (2 * (2 * n + 1 : ℝ))) ^ 2 := by
      positivity
    linarith [hfact ϕ]
  · rw [← sub_eq_zero, hfact, mul_eq_zero, mul_eq_zero, sq_eq_zero_iff, sq_eq_zero_iff,
      abs_eq_zero, sub_eq_zero]
    have hpref : (4 * n : ℝ) / b ≠ 0 := by positivity
    simp only [hpref, false_or]
    have hrm_pos : 0 < genRootMinus n a b c := by
      rw [genRootMinus_def]; exact Real.rpow_pos_of_pos (by positivity) _
    constructor
    · rintro (rfl | hu)
      · exact Or.inl rfl
      · have hu' : |ϕ| ^ (2 * n - 1) = genRootMinus n a b c ^ (2 * n - 1) := by
          rw [hrm_val]
          have heq := congrArg (· * (4 * n : ℝ) / b) hu
          field_simp [h4n.ne', h2n1.ne', hb.ne'] at heq ⊢
          linarith
        have h2n1_ne0 : 2 * n - 1 ≠ 0 := by omega
        have habs_eq : |ϕ| = genRootMinus n a b c := by
          rcases lt_trichotomy |ϕ| (genRootMinus n a b c) with hlt | heq | hgt
          · exact absurd hu' (ne_of_lt (pow_lt_pow_left₀ hlt (abs_nonneg ϕ) h2n1_ne0))
          · exact heq
          · exact absurd hu' (ne_of_gt (pow_lt_pow_left₀ hgt hrm_pos.le h2n1_ne0))
        rcases abs_cases ϕ with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inr (Or.inl (by linarith))
        · exact Or.inr (Or.inr (by linarith))
    · rintro (rfl | rfl | rfl)
      · exact Or.inl rfl
      · right; rw [abs_of_pos hrm_pos, hrm_val]; field_simp [h4n.ne', h2n1.ne', hb.ne']; ring
      · right; rw [abs_neg, abs_of_pos hrm_pos, hrm_val]
        field_simp [h4n.ne', h2n1.ne', hb.ne']; ring

/-- Symmetry-broken regime `c^2 > (2n + 1)^2 ab / (2n)` for `n ≥ 1`, `a, b > 0` (lines 545–548):
    `ϕ = ± |ϕ_-|` are degenerate global minima strictly below `V(0) = d`, `ϕ = 0` is a strict
    local minimum, and `ϕ = ± |ϕ_+|` are strict local maxima. -/
theorem genPotential_broken {n : ℕ} (hn : 1 ≤ n) {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : ((2 * n + 1 : ℝ) ^ 2 * a * b) / (2 * n) < c ^ 2) :
    genPotential n a b c d (genRootMinus n a b c) < d ∧
      genPotential n a b c d (-genRootMinus n a b c) =
        genPotential n a b c d (genRootMinus n a b c) ∧
      (∀ ϕ : ℝ, genPotential n a b c d (genRootMinus n a b c) ≤ genPotential n a b c d ϕ) ∧
      IsLocalMin (genPotential n a b c d) 0 ∧
      IsLocalMax (genPotential n a b c d) (genRootPlus n a b c) ∧
      IsLocalMax (genPotential n a b c d) (-genRootPlus n a b c) := by
  have h2n : (0 : ℝ) < 2 * n := by positivity
  have h2n1 : (0 : ℝ) < 2 * n + 1 := by positivity
  have h2n1_ne0 : 2 * n - 1 ≠ 0 := by omega
  have h1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hge4 : 4 * (2 * n : ℝ) ≤ (2 * n + 1 : ℝ) ^ 2 := by nlinarith [sq_nonneg (2 * (n : ℝ) - 1)]
  have hc4 : 4 * a * b < c ^ 2 := by
    have hmul := (div_lt_iff₀ h2n).mp hc
    nlinarith [mul_pos ha hb]
  have hdisc : 0 < c ^ 2 - 4 * a * b := sub_pos.mpr hc4
  have hrp_pos : 0 < genRootPlus n a b c := genRootPlus_pos ha hb hc4
  have hrp_lt : genRootPlus n a b c < genRootMinus n a b c :=
    genRootPlus_lt_genRootMinus hn ha hb hc4
  have hrm_pos : 0 < genRootMinus n a b c := lt_trans hrp_pos hrp_lt
  have hlt_d : genPotential n a b c d (genRootMinus n a b c) < d := by
    have hsq : √(c ^ 2 - 4 * a * b) ^ 2 = c ^ 2 - 4 * a * b := Real.sq_sqrt hdisc.le
    have hcsq : |c| ^ 2 = c ^ 2 := sq_abs c
    have hext : b * (|genRootMinus n a b c| ^ (2 * n - 1)) ^ 2 -
        |c| * |genRootMinus n a b c| ^ (2 * n - 1) + a = 0 := by
      rw [abs_of_pos hrm_pos, gen_pow_two_mul_sub_one_rootMinus hn hb]
      let s := √(c ^ 2 - 4 * a * b)
      change b * ((|c| + s) / (2 * b)) ^ 2 - |c| * ((|c| + s) / (2 * b)) + a = 0
      have hmul : (2 * b) ^ 2 *
          (b * ((|c| + s) / (2 * b)) ^ 2 - |c| * ((|c| + s) / (2 * b)) + a) =
          b * (s ^ 2 - |c| ^ 2 + 4 * a * b) := by
        field_simp [hb.ne']; ring
      have hzero : b * (s ^ 2 - |c| ^ 2 + 4 * a * b) = 0 := by
        dsimp only [s]; rw [hsq, hcsq]; ring
      exact mul_left_cancel₀ (by positivity : (2 * b) ^ 2 ≠ 0) (by rw [hmul, hzero, mul_zero])
    have hsub := genPotential_extremum_sub_zero (d := d) hn hext
    rw [genPotential_zero hn, abs_of_pos hrm_pos, gen_pow_two_mul_sub_one_rootMinus hn hb] at hsub
    rw [← sub_neg, hsub]
    have hpref : 0 < (2 * n - 1 : ℝ) * genRootMinus n a b c ^ 2 / (4 * n * (2 * n + 1 : ℝ)) := by
      have : (0 : ℝ) < 2 * n - 1 := by linarith
      positivity
    have hnum : (2 * n + 1 : ℝ) * a - |c| * ((|c| + √(c ^ 2 - 4 * a * b)) / (2 * b)) < 0 := by
      have hcsq_gt : (2 * n + 1 : ℝ) ^ 2 * a * b < 2 * n * c ^ 2 := by
        have hmul := (div_lt_iff₀ h2n).mp hc
        linarith
      have hc0 : c ≠ 0 := by
        intro h0; rw [h0] at hc4; nlinarith [mul_pos ha hb]
      have hpos_prod : 0 < |c| * √(c ^ 2 - 4 * a * b) :=
        mul_pos (abs_pos.mpr hc0) (Real.sqrt_pos.mpr hdisc)
      have hlt_num : 2 * (2 * n + 1 : ℝ) * a * b - c ^ 2 < |c| * √(c ^ 2 - 4 * a * b) := by
        by_cases hsign : 2 * (2 * n + 1 : ℝ) * a * b - c ^ 2 ≤ 0
        · linarith
        · push Not at hsign
          have hsq_lt : (2 * (2 * n + 1 : ℝ) * a * b - c ^ 2) ^ 2 <
              (|c| * √(c ^ 2 - 4 * a * b)) ^ 2 := by
            rw [mul_pow, hcsq, hsq]
            have hid : c ^ 2 * (c ^ 2 - 4 * a * b) -
                (2 * (2 * n + 1 : ℝ) * a * b - c ^ 2) ^ 2 =
                4 * a * b * (2 * n * c ^ 2 - (2 * n + 1 : ℝ) ^ 2 * a * b) := by ring
            have hpos : 0 < 4 * a * b * (2 * n * c ^ 2 - (2 * n + 1 : ℝ) ^ 2 * a * b) :=
              mul_pos (by positivity) (by linarith)
            linarith
          exact lt_of_pow_lt_pow_left₀ 2 hpos_prod.le hsq_lt
      rw [sub_neg]
      have hid : 2 * b * (|c| * ((|c| + √(c ^ 2 - 4 * a * b)) / (2 * b))) =
          |c| ^ 2 + |c| * √(c ^ 2 - 4 * a * b) := by
        let s := √(c ^ 2 - 4 * a * b)
        change 2 * b * (|c| * ((|c| + s) / (2 * b))) = |c| ^ 2 + |c| * s
        field_simp [hb.ne']
      have hmul : 2 * b * ((2 * n + 1 : ℝ) * a) <
          2 * b * (|c| * ((|c| + √(c ^ 2 - 4 * a * b)) / (2 * b))) := by
        rw [hid, hcsq]
        linarith
      exact lt_of_mul_lt_mul_left hmul (by positivity)
    exact mul_neg_of_pos_of_neg hpref hnum
  have hderiv_rp : ∀ r : ℝ, 0 ≤ r → r ≤ genRootPlus n a b c → 0 ≤ genPotentialDeriv n a b c r := by
    intro r hr0 hr1
    rw [gen_deriv_factor hn ha hb hc4 hr0]
    have h1 : r ^ (2 * n - 1) - genRootPlus n a b c ^ (2 * n - 1) ≤ 0 :=
      sub_nonpos.mpr (pow_le_pow_left₀ hr0 hr1 _)
    have h2 : r ^ (2 * n - 1) - genRootMinus n a b c ^ (2 * n - 1) ≤ 0 :=
      sub_nonpos.mpr (pow_le_pow_left₀ hr0 (hr1.trans hrp_lt.le) _)
    rw [mul_assoc]
    exact mul_nonneg (mul_nonneg hr0 hb.le) (mul_nonneg_of_nonpos_of_nonpos h1 h2)
  have hderiv_mid : ∀ r : ℝ, genRootPlus n a b c ≤ r → r ≤ genRootMinus n a b c →
      genPotentialDeriv n a b c r ≤ 0 := by
    intro r hr1 hr2
    have hr0 : 0 ≤ r := hrp_pos.le.trans hr1
    rw [gen_deriv_factor hn ha hb hc4 hr0]
    have h1 : 0 ≤ r ^ (2 * n - 1) - genRootPlus n a b c ^ (2 * n - 1) :=
      sub_nonneg.mpr (pow_le_pow_left₀ hrp_pos.le hr1 _)
    have h2 : r ^ (2 * n - 1) - genRootMinus n a b c ^ (2 * n - 1) ≤ 0 :=
      sub_nonpos.mpr (pow_le_pow_left₀ hr0 hr2 _)
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg hr0 hb.le) h1) h2
  have hderiv_hi : ∀ r : ℝ, genRootMinus n a b c ≤ r → 0 ≤ genPotentialDeriv n a b c r := by
    intro r hr
    have hr0 : 0 ≤ r := hrm_pos.le.trans hr
    rw [gen_deriv_factor hn ha hb hc4 hr0]
    have h1 : 0 ≤ r ^ (2 * n - 1) - genRootPlus n a b c ^ (2 * n - 1) :=
      sub_nonneg.mpr (pow_le_pow_left₀ hrp_pos.le (hrp_lt.le.trans hr) _)
    have h2 : 0 ≤ r ^ (2 * n - 1) - genRootMinus n a b c ^ (2 * n - 1) :=
      sub_nonneg.mpr (pow_le_pow_left₀ hrm_pos.le hr _)
    positivity
  have hmono_lo : MonotoneOn (genPotential n a b c d) (Set.Icc 0 (genRootPlus n a b c)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x _ ↦ (hasDerivAt_genPotential hn a b c d x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hasDerivAt_genPotential hn a b c d x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        rw [(hasDerivAt_genPotential hn a b c d x).deriv]
        exact hderiv_rp x hx.1.le hx.2.le)
  have hanti_mid : AntitoneOn (genPotential n a b c d)
      (Set.Icc (genRootPlus n a b c) (genRootMinus n a b c)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x _ ↦ (hasDerivAt_genPotential hn a b c d x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hasDerivAt_genPotential hn a b c d x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        rw [(hasDerivAt_genPotential hn a b c d x).deriv]
        exact hderiv_mid x hx.1.le hx.2.le)
  have hmono_hi : MonotoneOn (genPotential n a b c d) (Set.Ici (genRootMinus n a b c)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x _ ↦ (hasDerivAt_genPotential hn a b c d x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hasDerivAt_genPotential hn a b c d x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [interior_Ici] at hx
        rw [(hasDerivAt_genPotential hn a b c d x).deriv]
        exact hderiv_hi x hx.le)
  have hglobal : ∀ ϕ : ℝ,
      genPotential n a b c d (genRootMinus n a b c) ≤ genPotential n a b c d ϕ := by
    intro ϕ
    have hnonneg : ∀ r : ℝ, 0 ≤ r →
        genPotential n a b c d (genRootMinus n a b c) ≤ genPotential n a b c d r := by
      intro r hr0
      by_cases hr1 : r ≤ genRootPlus n a b c
      · have hd_le := hmono_lo ⟨le_rfl, hrp_pos.le⟩ ⟨hr0, hr1⟩ hr0
        rw [genPotential_zero hn] at hd_le
        linarith
      · push Not at hr1
        by_cases hr2 : r ≤ genRootMinus n a b c
        · exact hanti_mid ⟨hr1.le, hr2⟩ ⟨hrp_lt.le, le_rfl⟩ hr2
        · push Not at hr2
          exact hmono_hi le_rfl hr2.le hr2.le
    rcases le_or_gt 0 ϕ with hpos | hneg
    · exact hnonneg ϕ hpos
    · rw [← genPotential_neg n a b c d ϕ]; exact hnonneg (-ϕ) (by linarith)
  have hmin0 : IsLocalMin (genPotential n a b c d) 0 := by
    rw [IsLocalMin, IsMinFilter, eventually_nhds_iff]
    refine ⟨Set.Ioo (-genRootPlus n a b c) (genRootPlus n a b c), fun x hx ↦ ?_, isOpen_Ioo,
      ⟨neg_lt_zero.mpr hrp_pos, hrp_pos⟩⟩
    have hxabs : |x| < genRootPlus n a b c := abs_lt.mpr hx
    have hle := hmono_lo ⟨le_rfl, hrp_pos.le⟩ ⟨abs_nonneg x, hxabs.le⟩ (abs_nonneg x)
    rw [genPotential_zero hn] at hle ⊢
    rcases le_or_gt 0 x with hx0 | hx0
    · rwa [abs_of_nonneg hx0] at hle
    · rw [abs_of_neg hx0, genPotential_neg] at hle
      exact hle
  have hmax_pos : IsLocalMax (genPotential n a b c d) (genRootPlus n a b c) := by
    refine gen_localMax_of_deriv_sign hrp_pos hrp_lt (hasDerivAt_genPotential hn a b c d) ?_ ?_
    · intro x hx; exact hderiv_rp x hx.1.le hx.2.le
    · intro x hx; exact hderiv_mid x hx.1.le hx.2.le
  exact ⟨hlt_d, genPotential_neg n a b c d _, hglobal, hmin0, hmax_pos,
    gen_isLocalMax_neg_of_even (genPotential_neg n a b c d) hmax_pos⟩

/-- Counterexample at `n = 2, a = 1, b = 1, c = 4` showing that line 547's exponent
    `1 / (2n + 1)` does not yield a critical point of `genPotential`, whereas `1 / (2n - 1)`
    (`genRootPlus 2 1 1 4`) does. -/
theorem genPotential_line547_exponent_counterexample :
    let u := (|(4 : ℝ)| - √(4 ^ 2 - 4 * 1 * 1)) / (2 * 1)
    genPotentialDeriv 2 1 1 4 (genRootPlus 2 1 1 4) = 0 ∧
      genPotentialDeriv 2 1 1 4 (u ^ (1 / (2 * (2 : ℕ) + 1 : ℝ))) ≠ 0 := by
  intro u
  have hu_pos : 0 < u := by
    dsimp only [u]; rw [abs_of_pos (by norm_num)]
    have hlt : √((4 : ℝ) ^ 2 - 4 * 1 * 1) < 4 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact div_pos (sub_pos.mpr hlt) (by norm_num)
  have hquad : u ^ 2 - 4 * u + 1 = 0 := by
    have hsq : √((4 : ℝ) ^ 2 - 4 * 1 * 1) ^ 2 = 12 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    dsimp only [u]; rw [abs_of_pos (by norm_num)]
    linear_combination (1 / 4 : ℝ) * hsq
  refine ⟨?_, ?_⟩
  · rw [genPotentialDeriv_eq_zero_iff (by decide : 1 ≤ 2),
      abs_of_pos (genRootPlus_pos one_pos one_pos (by norm_num)),
      gen_pow_two_mul_sub_one_rootPlus (by decide) one_pos one_pos (by norm_num)]
    exact Or.inr (by
      change 1 * u ^ 2 - |(4 : ℝ)| * u + 1 = 0
      rw [abs_of_pos (by norm_num)]
      linarith)
  · intro hz
    rw [genPotentialDeriv_eq_zero_iff (by decide : 1 ≤ 2)] at hz
    set t := u ^ (1 / (2 * (2 : ℕ) + 1 : ℝ))
    have ht_pos : 0 < t := Real.rpow_pos_of_pos hu_pos _
    rcases hz with hz0 | hquad2
    · exact absurd hz0 ht_pos.ne'
    · have hu_lt1 : u < 1 := by
        dsimp only [u]; rw [abs_of_pos (by norm_num)]
        have h3 : 2 < √((4 : ℝ) ^ 2 - 4 * 1 * 1) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        exact (div_lt_one (by norm_num : (0 : ℝ) < 2 * 1)).mpr (by linarith)
      have ht5 : t ^ 5 = u := by
        dsimp only [t]
        rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul hu_pos.le]
        norm_num
      have ht_lt1 : t < 1 := by
        by_contra hge; push Not at hge
        have : 1 ≤ t ^ 5 := one_le_pow₀ hge
        linarith
      have ht3_gt : u < t ^ 3 := by
        have hdiff : t ^ 3 - u = t ^ 3 * (1 - t ^ 2) := by rw [← ht5]; ring
        have hpos : 0 < t ^ 3 * (1 - t ^ 2) := mul_pos (by positivity) (by nlinarith)
        linarith
      have ht3_lt1 : t ^ 3 < 1 := pow_lt_one₀ ht_pos.le ht_lt1 (by norm_num)
      have habs_t3 : |t| ^ (2 * 2 - 1) = t ^ 3 := by rw [abs_of_pos ht_pos]
      rw [habs_t3, abs_of_pos (by norm_num)] at hquad2
      nlinarith [show ((t ^ 3) ^ 2 - 4 * t ^ 3 + 1) - (u ^ 2 - 4 * u + 1) =
        (t ^ 3 - u) * (t ^ 3 + u - 4) by ring]

/-! ### 2. Dimensional Rescaling and Field Equations (Eqs. `(2.3)`–`(2.8)`) -/

/-- Free-energy density `F_T` of the generalized model, Eq. `(2.3)`. -/
@[expose] def genGinzburgLandauEnergy (n : ℕ) (G a b c ϕ dϕ : ℝ) : ℝ :=
  (G / 2) * dϕ ^ 2 + genPotential n a b c 0 ϕ

/-- Pointwise evaluation of `genGinzburgLandauEnergy`. -/
@[simp]
theorem genGinzburgLandauEnergy_apply (n : ℕ) (G a b c ϕ dϕ : ℝ) :
    genGinzburgLandauEnergy n G a b c ϕ dϕ =
      (G / 2) * dϕ ^ 2 + genPotential n a b c 0 ϕ := rfl

/-- Energy scale `F_R` of Eq. `(2.4)`. -/
@[expose] def genEnergyScale (n : ℕ) (b c : ℝ) : ℝ :=
  c ^ ((4 * n : ℝ) / (2 * n - 1 : ℝ)) / b ^ ((2 * n + 1 : ℝ) / (2 * n - 1 : ℝ))

/-- Pointwise evaluation of `genEnergyScale`. -/
@[simp]
theorem genEnergyScale_apply (n : ℕ) (b c : ℝ) :
    genEnergyScale n b c =
      c ^ ((4 * n : ℝ) / (2 * n - 1 : ℝ)) / b ^ ((2 * n + 1 : ℝ) / (2 * n - 1 : ℝ)) := rfl

/-- Field rescaling factor `(b / |c|)^(1 / (2n - 1))` of Eq. `(2.4)`. -/
@[expose] def genFieldScale (n : ℕ) (b c : ℝ) : ℝ :=
  (b / |c|) ^ (1 / (2 * n - 1 : ℝ))

/-- Pointwise evaluation of `genFieldScale`. -/
@[simp]
theorem genFieldScale_apply (n : ℕ) (b c : ℝ) :
    genFieldScale n b c = (b / |c|) ^ (1 / (2 * n - 1 : ℝ)) := rfl

/-- Dimensionless rescaled potential `V(ϕ)` of Eq. `(2.6)`. -/
@[expose] def genRescaledPotential (n : ℕ) (μ ϕ : ℝ) : ℝ :=
  genPotential n μ 1 1 0 ϕ

/-- Pointwise evaluation of `genRescaledPotential`. -/
@[simp]
theorem genRescaledPotential_apply (n : ℕ) (μ ϕ : ℝ) :
    genRescaledPotential n μ ϕ = genPotential n μ 1 1 0 ϕ := rfl

/-- Potential rescaling identity between Eqs. `(2a)` and `(2.6)` for `a, b, c > 0`. -/
theorem genPotential_rescaling {n : ℕ} (hn : 1 ≤ n) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ϕ : ℝ) :
    genPotential n a b c 0 ϕ / genEnergyScale n b c =
      genRescaledPotential n (a * b / c ^ 2) (genFieldScale n b c * ϕ) := by
  have h2n1_pos : (0 : ℝ) < 2 * n - 1 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  have h2n1_ne : (2 * n - 1 : ℝ) ≠ 0 := h2n1_pos.ne'
  let s := genFieldScale n b c
  have hs_pos : 0 < s := Real.rpow_pos_of_pos (div_pos hb (abs_pos.mpr hc.ne')) _
  have hs_pow : s ^ (2 * n - 1) = b / c := by
    have hr : s ^ (2 * n - 1) = s ^ ((2 * n - 1 : ℕ) : ℝ) := (Real.rpow_natCast s _).symm
    rw [hr]
    simp only [s, genFieldScale, abs_of_pos hc, ← Real.rpow_mul (div_pos hb hc).le]
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      one_div_mul_cancel h2n1_ne, Real.rpow_one]
  have hFR_pos : 0 < genEnergyScale n b c :=
    div_pos (Real.rpow_pos_of_pos hc _) (Real.rpow_pos_of_pos hb _)
  have hFR_s2 : genEnergyScale n b c * s ^ 2 = c ^ 2 / b := by
    have hs2 : s ^ 2 = b ^ (2 / (2 * n - 1 : ℝ)) / c ^ (2 / (2 * n - 1 : ℝ)) := by
      have hexp2 : (1 / (2 * n - 1 : ℝ)) * 2 = 2 / (2 * n - 1 : ℝ) := by ring
      dsimp only [s, genFieldScale]
      rw [abs_of_pos hc, Real.div_rpow hb.le hc.le, div_pow,
        ← Real.rpow_natCast (b ^ _) 2, ← Real.rpow_natCast (c ^ _) 2,
        ← Real.rpow_mul hb.le, ← Real.rpow_mul hc.le, Nat.cast_ofNat, hexp2]
    simp only [genEnergyScale, hs2]
    have hc_exp : (4 * n : ℝ) / (2 * n - 1 : ℝ) = 2 + 2 / (2 * n - 1 : ℝ) := by
      rw [div_eq_iff h2n1_ne, add_mul, div_mul_cancel₀ _ h2n1_ne]
      ring
    have hc_rel : c ^ ((4 * n : ℝ) / (2 * n - 1 : ℝ)) =
        c ^ (2 : ℝ) * c ^ (2 / (2 * n - 1 : ℝ)) := by
      rw [hc_exp, Real.rpow_add hc]
    have hb_exp : (2 * n + 1 : ℝ) / (2 * n - 1 : ℝ) = 1 + 2 / (2 * n - 1 : ℝ) := by
      rw [div_eq_iff h2n1_ne, add_mul, div_mul_cancel₀ _ h2n1_ne]
      ring
    have hb_rel : b ^ ((2 * n + 1 : ℝ) / (2 * n - 1 : ℝ)) =
        b ^ (1 : ℝ) * b ^ (2 / (2 * n - 1 : ℝ)) := by
      rw [hb_exp, Real.rpow_add hb]
    rw [hc_rel, hb_rel, Real.rpow_two, Real.rpow_one]
    have hc2_ne : c ^ (2 / (2 * n - 1 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
    have hb2_ne : b ^ (2 / (2 * n - 1 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
    field_simp [hc2_ne, hb2_ne, hb.ne']
  have hFR_s2n1 : genEnergyScale n b c * s ^ (2 * n + 1) = c := by
    have hexp : 2 * n + 1 = 2 + (2 * n - 1) := by omega
    rw [hexp, pow_add, ← mul_assoc, hFR_s2, hs_pow]
    field_simp [hb.ne', hc.ne']
  have hFR_s4n : genEnergyScale n b c * s ^ (4 * n) = b := by
    have hexp : 4 * n = (2 * n + 1) + (2 * n - 1) := by omega
    rw [hexp, pow_add, ← mul_assoc, hFR_s2n1, hs_pow]
    field_simp [hc.ne']
  rw [div_eq_iff hFR_pos.ne']
  simp only [genRescaledPotential, genPotential, abs_one, abs_of_pos hc, abs_mul, mul_pow]
  rw [abs_of_pos hs_pos]
  have hterm1 : (a * b / c ^ 2) / 2 * (s ^ 2 * ϕ ^ 2) * genEnergyScale n b c =
      (a / 2) * ϕ ^ 2 := by
    calc (a * b / c ^ 2) / 2 * (s ^ 2 * ϕ ^ 2) * genEnergyScale n b c
        = (a * b / c ^ 2) / 2 * (genEnergyScale n b c * s ^ 2) * ϕ ^ 2 := by ring
      _ = (a * b / c ^ 2) / 2 * (c ^ 2 / b) * ϕ ^ 2 := by rw [hFR_s2]
      _ = (a / 2) * ϕ ^ 2 := by field_simp [hb.ne', hc.ne']
  have hterm2 : 1 / (2 * n + 1 : ℝ) * (s ^ (2 * n) * ϕ ^ (2 * n)) * (s * |ϕ|) *
      genEnergyScale n b c = c / (2 * n + 1 : ℝ) * ϕ ^ (2 * n) * |ϕ| := by
    calc 1 / (2 * n + 1 : ℝ) * (s ^ (2 * n) * ϕ ^ (2 * n)) * (s * |ϕ|) * genEnergyScale n b c
        = 1 / (2 * n + 1 : ℝ) * (genEnergyScale n b c * (s ^ (2 * n) * s)) *
            ϕ ^ (2 * n) * |ϕ| := by ring
      _ = 1 / (2 * n + 1 : ℝ) * (genEnergyScale n b c * s ^ (2 * n + 1)) *
            ϕ ^ (2 * n) * |ϕ| := by rw [← pow_succ]
      _ = c / (2 * n + 1 : ℝ) * ϕ ^ (2 * n) * |ϕ| := by rw [hFR_s2n1]; ring
  have hterm3 : 1 / (4 * n : ℝ) * (s ^ (4 * n) * ϕ ^ (4 * n)) * genEnergyScale n b c =
      b / (4 * n : ℝ) * ϕ ^ (4 * n) := by
    calc 1 / (4 * n : ℝ) * (s ^ (4 * n) * ϕ ^ (4 * n)) * genEnergyScale n b c
        = 1 / (4 * n : ℝ) * (genEnergyScale n b c * s ^ (4 * n)) * ϕ ^ (4 * n) := by ring
      _ = b / (4 * n : ℝ) * ϕ ^ (4 * n) := by rw [hFR_s4n]; ring
  change (a / 2) * ϕ ^ 2 - c / (2 * n + 1 : ℝ) * ϕ ^ (2 * n) * |ϕ| +
    b / (4 * n : ℝ) * ϕ ^ (4 * n) + 0 =
    ((a * b / c ^ 2) / 2 * (s ^ 2 * ϕ ^ 2) -
      1 / (2 * n + 1 : ℝ) * (s ^ (2 * n) * ϕ ^ (2 * n)) * (s * |ϕ|) +
      1 / (4 * n : ℝ) * (s ^ (4 * n) * ϕ ^ (4 * n)) + 0) * genEnergyScale n b c
  linarith

/-- Full free-energy rescaling identity for Eq. `(2.5)` with `μ = a b / c^2` and
    dimensionless gradient stiffness `g = (G / (2 F_R)) * (c / b)^(2 / (2n - 1))`. -/
theorem genGinzburgLandauEnergy_rescaling {n : ℕ} (hn : 1 ≤ n) {G a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ϕ dϕ : ℝ) :
    genGinzburgLandauEnergy n G a b c ϕ dϕ / genEnergyScale n b c =
      ((G / (2 * genEnergyScale n b c)) * (c / b) ^ (2 / (2 * n - 1 : ℝ))) *
        (genFieldScale n b c * dϕ) ^ 2 +
        genRescaledPotential n (a * b / c ^ 2) (genFieldScale n b c * ϕ) := by
  have h2n1_ne : (2 * n - 1 : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  have hFR_ne : genEnergyScale n b c ≠ 0 :=
    (div_pos (Real.rpow_pos_of_pos hc _) (Real.rpow_pos_of_pos hb _)).ne'
  have hs_sq : (c / b) ^ (2 / (2 * n - 1 : ℝ)) * genFieldScale n b c ^ 2 = 1 := by
    have hnat : genFieldScale n b c ^ 2 = genFieldScale n b c ^ (2 : ℝ) :=
      (Real.rpow_two _).symm
    rw [hnat]
    simp only [genFieldScale, abs_of_pos hc, ← Real.rpow_mul (div_pos hb hc).le]
    have hinv : (b / c) ^ (1 / (2 * n - 1 : ℝ) * (2 : ℝ)) =
        (c / b) ^ (-(2 / (2 * n - 1 : ℝ))) := by
      rw [← inv_div b c, Real.inv_rpow (div_pos hb hc).le, ← Real.rpow_neg (div_pos hb hc).le]
      congr 1; ring
    rw [hinv, ← Real.rpow_add (div_pos hc hb), add_neg_cancel, Real.rpow_zero]
  simp only [genGinzburgLandauEnergy]
  rw [add_div, genPotential_rescaling hn ha hb hc ϕ]
  congr 1
  calc (G / 2) * dϕ ^ 2 / genEnergyScale n b c
      = (G / (2 * genEnergyScale n b c)) *
          ((c / b) ^ (2 / (2 * n - 1 : ℝ)) * genFieldScale n b c ^ 2) * dϕ ^ 2 := by
        rw [hs_sq]; field_simp [hFR_ne]
    _ = (G / (2 * genEnergyScale n b c)) * (c / b) ^ (2 / (2 * n - 1 : ℝ)) *
          (genFieldScale n b c * dϕ) ^ 2 := by ring

/-- Concrete counterexample at `n = 1, G = 2, a = 1, b = 1, c = 2, ϕ = 0, dϕ = 1` refuting
`asphi8.tex`, line 568's formula $g = G / (2 F_R)$ for Eq. `(2.5)`: `F_T / F_R = 1/16` whereas the
printed expression evaluates to `1/64`. -/
theorem genGinzburgLandauEnergy_line568_counterexample :
    genGinzburgLandauEnergy 1 2 1 1 2 0 1 / genEnergyScale 1 1 2 ≠
      (2 / (2 * genEnergyScale 1 1 2)) * (genFieldScale 1 1 2 * 1) ^ 2 +
        genRescaledPotential 1 (1 * 1 / 2 ^ 2) (genFieldScale 1 1 2 * 0) := by
  have hFR : genEnergyScale 1 1 2 = 16 := by
    simp only [genEnergyScale_apply]
    norm_num
  have hs : genFieldScale 1 1 2 = 1 / 2 := by
    simp only [genFieldScale_apply]
    norm_num
  have hFT : genGinzburgLandauEnergy 1 2 1 1 2 0 1 = 1 := by
    simp only [genGinzburgLandauEnergy_apply, genPotential_apply]
    norm_num
  have hV : genRescaledPotential 1 (1 * 1 / 2 ^ 2) (genFieldScale 1 1 2 * 0) = 0 := by
    simp only [genRescaledPotential_apply, genPotential_apply]
    norm_num
  rw [hFT, hFR, hV, hs]
  norm_num

/-- Predicate that `ϕ` satisfies the rescaled field equation `(2.7)` with first derivative
    `dϕ` and second derivative `d2ϕ`. -/
@[expose] def IsGenFieldEqSolution (n : ℕ) (μ : ℝ) (ϕ dϕ d2ϕ : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, HasDerivAt ϕ (dϕ x) x ∧ HasDerivAt dϕ (d2ϕ x) x ∧
    d2ϕ x = ϕ x ^ (4 * n - 1) - ϕ x ^ (2 * n - 1) * |ϕ x| + μ * ϕ x

/-- Characterization of `IsGenFieldEqSolution`. -/
@[simp]
theorem isGenFieldEqSolution_iff (n : ℕ) (μ : ℝ) (ϕ dϕ d2ϕ : ℝ → ℝ) :
    IsGenFieldEqSolution n μ ϕ dϕ d2ϕ ↔
      ∀ x : ℝ, HasDerivAt ϕ (dϕ x) x ∧ HasDerivAt dϕ (d2ϕ x) x ∧
        d2ϕ x = ϕ x ^ (4 * n - 1) - ϕ x ^ (2 * n - 1) * |ϕ x| + μ * ϕ x := Iff.rfl

/-- Predicate that `ϕ` satisfies the positive-branch polynomial field equation `(2.8)` with
    first derivative `dϕ` and second derivative `d2ϕ`. -/
@[expose] def IsGenSmoothFieldEqSolution (n : ℕ) (μ : ℝ) (ϕ dϕ d2ϕ : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, HasDerivAt ϕ (dϕ x) x ∧ HasDerivAt dϕ (d2ϕ x) x ∧
    d2ϕ x = ϕ x ^ (4 * n - 1) - ϕ x ^ (2 * n) + μ * ϕ x

/-- Characterization of `IsGenSmoothFieldEqSolution`. -/
@[simp]
theorem isGenSmoothFieldEqSolution_iff (n : ℕ) (μ : ℝ) (ϕ dϕ d2ϕ : ℝ → ℝ) :
    IsGenSmoothFieldEqSolution n μ ϕ dϕ d2ϕ ↔
      ∀ x : ℝ, HasDerivAt ϕ (dϕ x) x ∧ HasDerivAt dϕ (d2ϕ x) x ∧
        d2ϕ x = ϕ x ^ (4 * n - 1) - ϕ x ^ (2 * n) + μ * ϕ x := Iff.rfl

/-- Equivalence of Eqs. `(2.7)` and `(2.8)` for everywhere nonnegative fields `ϕ ≥ 0`. -/
theorem isGenSmoothFieldEqSolution_iff_of_nonneg {n : ℕ} (hn : 1 ≤ n) (μ : ℝ)
    {ϕ dϕ d2ϕ : ℝ → ℝ} (hnonneg : ∀ x : ℝ, 0 ≤ ϕ x) :
    IsGenSmoothFieldEqSolution n μ ϕ dϕ d2ϕ ↔ IsGenFieldEqSolution n μ ϕ dϕ d2ϕ := by
  simp only [isGenSmoothFieldEqSolution_iff, isGenFieldEqSolution_iff]
  refine forall_congr' fun x ↦ ?_
  have habs : ϕ x ^ (2 * n - 1) * |ϕ x| = ϕ x ^ (2 * n) := by
    rw [abs_of_nonneg (hnonneg x), ← pow_succ, gen_two_mul_sub_one_add_one hn]
  rw [habs]

/-- Negation reduction: if `ϕ ≤ 0`, then `ϕ` solves Eq. `(2.7)` iff `-ϕ` solves Eq. `(2.8)`. -/
theorem isGenSmoothFieldEqSolution_neg_iff_of_nonpos {n : ℕ} (hn : 1 ≤ n) (μ : ℝ)
    {ϕ dϕ d2ϕ : ℝ → ℝ} (hnonpos : ∀ x : ℝ, ϕ x ≤ 0) :
    IsGenSmoothFieldEqSolution n μ (fun x ↦ -ϕ x) (fun x ↦ -dϕ x) (fun x ↦ -d2ϕ x) ↔
      IsGenFieldEqSolution n μ ϕ dϕ d2ϕ := by
  simp only [isGenSmoothFieldEqSolution_iff, isGenFieldEqSolution_iff]
  have hodd4 : Odd (4 * n - 1) := ⟨2 * n - 1, by omega⟩
  refine forall_congr' fun x ↦ ?_
  have hd1 : HasDerivAt (fun y ↦ -ϕ y) (-dϕ x) x ↔ HasDerivAt ϕ (dϕ x) x := by
    refine ⟨fun h ↦ ?_, fun h ↦ h.neg⟩
    simpa only [neg_neg] using
      h.neg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ (neg_neg (ϕ y)).symm)
  have hd2 : HasDerivAt (fun y ↦ -dϕ y) (-d2ϕ x) x ↔ HasDerivAt dϕ (d2ϕ x) x := by
    refine ⟨fun h ↦ ?_, fun h ↦ h.neg⟩
    simpa only [neg_neg] using
      h.neg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ (neg_neg (dϕ y)).symm)
  have heq : (-d2ϕ x = (-ϕ x) ^ (4 * n - 1) - (-ϕ x) ^ (2 * n) + μ * (-ϕ x)) ↔
      (d2ϕ x = ϕ x ^ (4 * n - 1) - ϕ x ^ (2 * n - 1) * |ϕ x| + μ * ϕ x) := by
    have h1 : (-ϕ x) ^ (4 * n - 1) = -(ϕ x ^ (4 * n - 1)) := hodd4.neg_pow (ϕ x)
    have h2 : (-ϕ x) ^ (2 * n) = ϕ x ^ (2 * n) := by
      have he : Even (2 * n) := ⟨n, by omega⟩
      exact he.neg_pow (ϕ x)
    have h3 : ϕ x ^ (2 * n - 1) * |ϕ x| = -(ϕ x ^ (2 * n)) := by
      rw [abs_of_nonpos (hnonpos x), mul_neg, ← pow_succ, gen_two_mul_sub_one_add_one hn]
    rw [h1, h2, h3]
    constructor <;> intro h <;> linarith
  simp only [hd1, hd2, heq]

end Papers.arxiv_2507_19769
