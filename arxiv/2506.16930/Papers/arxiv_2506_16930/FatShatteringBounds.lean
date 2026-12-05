module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ariel Elperin and Aryeh Kontorovich,
"Bounded variation separates weak and strong average Lipschitz", arXiv:2506.16930 (v1),
https://arxiv.org/abs/2506.16930v1. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2506_16930/README.md.
-/

public import Papers.arxiv_2506_16930.Defs

/-!
# Fat-Shattering Complexity of Smoothness Balls on $[0, 1]$

This module formalizes the background bounded-variation and Lipschitz $\gamma$-fat-shattering
complexity formulas and Theorem 1.3 of Ariel Elperin and Aryeh
Kontorovich, *"Bounded variation separates weak and strong average Lipschitz"*
(`arXiv:2506.16930v1`), under standard Lean axioms.

## Main declarations

* `fatShatteringDim_variationBall_eq`, `supFatShatteringDim_variationBall_eq`,
  `fatShatteringDim_lipschitzBall_eq`, `supFatShatteringDim_lipschitzBall_eq`: exact
  $\gamma$-fat-shattering dimension $1 + \lfloor L / (2\gamma) \rfloor$ of the $L$-bounded-variation
  and $L$-Lipschitz balls on $[0, 1]$ for $L > 0$ and $\gamma > 0$.
* `dyadicPoint`, `dyadicShatterSet`, `dyadicPiecewise`: the infinite dyadic shattering set
  $\{2^{-(n+1)} : n \in \mathbb{N}\} \subset [0, 1]$ and piecewise-linear sign-interpolating
  functions on dyadic segments $[2^{-(n+2)}, 2^{-(n+1)}]$.
* `weakAvgSmoothness_dyadicPiecewise_le`, `fatShattersInfinite_weakAvgSmoothnessBall`,
  `fatShatteringDim_weakAvgSmoothnessBall_eq_top`,
  `supFatShatteringDim_weakAvgSmoothnessBall_eq_top`: Theorem 1.3(1), showing that the weak average
  smoothness ball $F_{\mathrm{W}}(L)$ infinitely $\gamma$-fat-shatters $\{2^{-n} : n \ge 1\}$ and
  hence satisfies $\mathrm{fat}_\gamma(F_{\mathrm{W}}(L)) =
  \overline{\mathrm{fat}}_\gamma(F_{\mathrm{W}}(L)) = \infty$ whenever $0 < \gamma \le L / 6$.
* `natCast_le_fatShatteringDim_strongAvgSmoothnessBall`,
  `natCast_le_supFatShatteringDim_strongAvgSmoothnessBall`,
  `fatShatteringDim_strongAvgSmoothnessBall_eq_of_le`,
  `supFatShatteringDim_strongAvgSmoothnessBall_eq_of_le`: Theorem 1.3(2), establishing the
  Lipschitz packing lower bound and exact evaluation
  $\mathrm{fat}_\gamma(F_{\mathrm{S}}(L)) = \overline{\mathrm{fat}}_\gamma(F_{\mathrm{S}}(L))
  = 1 + \lfloor L / (2\gamma) \rfloor$ for $\gamma > 0$ from the variation bound
  $V(f) \le \|f\|_{\mathrm{S}}$.

## Source correspondence

Corresponds to `Ariel-aa.tex` (`arXiv:2506.16930v1`):

* Lines 425–429 (BV and Lipschitz $\gamma$-fat-shattering dimension $1 + \lfloor L / (2\gamma)
  \rfloor$): `fatShatteringDim_variationBall_eq`, `supFatShatteringDim_variationBall_eq`,
  `fatShatteringDim_lipschitzBall_eq`, `supFatShatteringDim_lipschitzBall_eq`.
* Theorem 1.3(1) (`\label{thm:averages-fat}`, lines 451 and 610–616):
  `dyadicPoint`, `dyadicShatterSet`, `dyadicPiecewise`,
  `weakAvgSmoothness_dyadicPiecewise_le`, `fatShattersInfinite_weakAvgSmoothnessBall`,
  `fatShatteringDim_weakAvgSmoothnessBall_eq_top`,
  `supFatShatteringDim_weakAvgSmoothnessBall_eq_top`.
* Theorem 1.3(2) (`\label{thm:averages-fat}`, lines 452–453 and 617–627):
  `natCast_le_fatShatteringDim_strongAvgSmoothnessBall`,
  `natCast_le_supFatShatteringDim_strongAvgSmoothnessBall`,
  `fatShatteringDim_strongAvgSmoothnessBall_eq_of_le`,
  `supFatShatteringDim_strongAvgSmoothnessBall_eq_of_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2506_16930

/-! ### 1. Background Bounded-Variation and Lipschitz Fat-Shattering Formulas -/

section BackgroundComplexity

/-- For $L > 0$ and $\gamma > 0$, the bounded-variation ball $\{f : [0, 1] \to \mathbb{R} \mid
V(f) \le L\}$ has witness $\gamma$-fat-shattering dimension $1 + \lfloor L / (2\gamma) \rfloor$. -/
theorem fatShatteringDim_variationBall_eq {L γ : ℝ} (hL : 0 < L) (hγ : 0 < γ) :
    ProbabilityTheory.fatShatteringDim γ {f : I → ℝ | variation f ≤ ENNReal.ofReal L} =
      ((1 + ⌊L / (2 * γ)⌋₊ : ℕ) : ℕ∞) := by
  have heq : {f : I → ℝ | variation f ≤ ENNReal.ofReal L} =
      {f : I → ℝ | eVariationOn f Set.univ ≤ ENNReal.ofReal L} := by
    ext f; rw [mem_ofPred_eq, mem_ofPred_eq, variation_def]
  rw [heq]
  exact ProbabilityTheory.fatShatteringDim_eVariationOn_unitInterval_eq hL.le hγ

/-- For $L > 0$ and $\gamma > 0$, the bounded-variation ball $\{f : [0, 1] \to \mathbb{R} \mid
V(f) \le L\}$ has supremum $\gamma$-fat-shattering dimension
$1 + \lfloor L / (2\gamma) \rfloor$. -/
theorem supFatShatteringDim_variationBall_eq {L γ : ℝ} (hL : 0 < L) (hγ : 0 < γ) :
    ProbabilityTheory.supFatShatteringDim γ {f : I → ℝ | variation f ≤ ENNReal.ofReal L} =
      ((1 + ⌊L / (2 * γ)⌋₊ : ℕ) : ℕ∞) := by
  have heq : {f : I → ℝ | variation f ≤ ENNReal.ofReal L} =
      {f : I → ℝ | eVariationOn f Set.univ ≤ ENNReal.ofReal L} := by
    ext f; rw [mem_ofPred_eq, mem_ofPred_eq, variation_def]
  rw [heq]
  exact ProbabilityTheory.supFatShatteringDim_eVariationOn_unitInterval_eq hL.le hγ

/-- For $L > 0$ and $\gamma > 0$, the Lipschitz ball $\{f : [0, 1] \to \mathbb{R} \mid
\|f\|_{\mathrm{Lip}} \le L\}$ has witness $\gamma$-fat-shattering dimension
$1 + \lfloor L / (2\gamma) \rfloor$. -/
theorem fatShatteringDim_lipschitzBall_eq {L γ : ℝ} (hL : 0 < L) (hγ : 0 < γ) :
    ProbabilityTheory.fatShatteringDim γ {f : I → ℝ | lipschitzConst f ≤ ENNReal.ofReal L} =
      ((1 + ⌊L / (2 * γ)⌋₊ : ℕ) : ℕ∞) := by
  have heq : {f : I → ℝ | lipschitzConst f ≤ ENNReal.ofReal L} =
      {f : I → ℝ | LipschitzWith ⟨L, hL.le⟩ f} := by
    ext f
    rw [mem_ofPred_eq, mem_ofPred_eq, ENNReal.ofReal_eq_coe_nnreal hL.le]
    exact lipschitzWith_iff_lipschitzConst_le.symm
  rw [heq]
  exact ProbabilityTheory.fatShatteringDim_lipschitzWith_unitInterval_eq hL.le hγ

/-- For $L > 0$ and $\gamma > 0$, the Lipschitz ball $\{f : [0, 1] \to \mathbb{R} \mid
\|f\|_{\mathrm{Lip}} \le L\}$ has supremum $\gamma$-fat-shattering dimension
$1 + \lfloor L / (2\gamma) \rfloor$. -/
theorem supFatShatteringDim_lipschitzBall_eq {L γ : ℝ} (hL : 0 < L) (hγ : 0 < γ) :
    ProbabilityTheory.supFatShatteringDim γ {f : I → ℝ | lipschitzConst f ≤ ENNReal.ofReal L} =
      ((1 + ⌊L / (2 * γ)⌋₊ : ℕ) : ℕ∞) := by
  have heq : {f : I → ℝ | lipschitzConst f ≤ ENNReal.ofReal L} =
      {f : I → ℝ | LipschitzWith ⟨L, hL.le⟩ f} := by
    ext f
    rw [mem_ofPred_eq, mem_ofPred_eq, ENNReal.ofReal_eq_coe_nnreal hL.le]
    exact lipschitzWith_iff_lipschitzConst_le.symm
  rw [heq]
  exact ProbabilityTheory.supFatShatteringDim_lipschitzWith_unitInterval_eq hL.le hγ

end BackgroundComplexity

/-! ### 2. Theorem 1.3(1): Infinite Fat-Shattering of Weak Average Smoothness Balls -/

section WeakAvgSmoothnessFatShattering

private lemma abs_units_int_cast (u : ℤˣ) : |((u : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

private lemma abs_units_int_cast_mul (u : ℤˣ) (a : ℝ) : |((u : ℤ) : ℝ) * a| = |a| := by
  rw [abs_mul, abs_units_int_cast, one_mul]

private lemma units_int_cast_mul_self (u : ℤˣ) : ((u : ℤ) : ℝ) * ((u : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

private lemma two_pow_mul_half_pow_sub (n : ℕ) :
    (2 : ℝ) ^ (n + 2) * ((1 / 2 : ℝ) ^ (n + 1) - (1 / 2 : ℝ) ^ (n + 2)) = 1 := by
  have h1 : (2 : ℝ) ^ (n + 2) * (1 / 2 : ℝ) ^ (n + 1) = 2 := by
    rw [pow_succ' (2 : ℝ) (n + 1), mul_assoc, ← mul_pow]
    norm_num
  have h2 : (2 : ℝ) ^ (n + 2) * (1 / 2 : ℝ) ^ (n + 2) = 1 := by
    rw [← mul_pow]
    norm_num
  linarith

/-- For every strictly positive real $x > 0$, there exists $n \in \mathbb{N}$ with
$2^{-(n+2)} < x$. -/
theorem exists_half_pow_add_two_lt {x : ℝ} (hx : 0 < x) :
    ∃ n : ℕ, (1 / 2 : ℝ) ^ (n + 2) < x := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hx (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨k, lt_of_le_of_lt ?_ hk⟩
  exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)

/-- The $n$-th dyadic shattering point $2^{-(n+1)} \in [0, 1]$ ($n \in \mathbb{N}$). -/
def dyadicPoint (n : ℕ) : I :=
  ⟨(1 / 2 : ℝ) ^ (n + 1), ⟨by positivity, pow_le_one₀ (by positivity) (by norm_num)⟩⟩

lemma dyadicPoint_def (n : ℕ) :
    dyadicPoint n =
      ⟨(1 / 2 : ℝ) ^ (n + 1), ⟨by positivity, pow_le_one₀ (by positivity) (by norm_num)⟩⟩ := rfl

@[simp] theorem coe_dyadicPoint (n : ℕ) :
    (dyadicPoint n : ℝ) = (1 / 2 : ℝ) ^ (n + 1) := rfl

/-- The sequence $n \mapsto 2^{-(n+1)}$ is strictly decreasing. -/
theorem strictAnti_coe_dyadicPoint : StrictAnti (fun n : ℕ ↦ (dyadicPoint n : ℝ)) :=
  strictAnti_nat_of_succ_lt fun n ↦ by
    simp only [coe_dyadicPoint, pow_succ]
    have hpos : 0 < (1 / 2 : ℝ) ^ n * (1 / 2) := by positivity
    linarith

/-- The map $n \mapsto 2^{-(n+1)} \in [0, 1]$ is injective. -/
theorem injective_dyadicPoint : Function.Injective dyadicPoint := fun _ _ hmn ↦
  strictAnti_coe_dyadicPoint.injective (congrArg Subtype.val hmn)

/-- The infinite dyadic shattering set $\{2^{-n} : n \ge 1\} \subset [0, 1]$. -/
def dyadicShatterSet : Set I :=
  Set.range dyadicPoint

lemma dyadicShatterSet_def :
    dyadicShatterSet = Set.range dyadicPoint := rfl

/-- The dyadic shattering set $\{2^{-n} : n \ge 1\} \subset [0, 1]$ is infinite. -/
theorem dyadicShatterSet_infinite : dyadicShatterSet.Infinite :=
  Set.infinite_range_of_injective injective_dyadicPoint

/-- The piecewise-linear dyadic interpolating function $f : [0, 1] \to \mathbb{R}$ taking values
$f(2^{-(n+1)}) = y_n \gamma$ for all $n \in \mathbb{N}$, affine on each dyadic segment
$[2^{-(n+2)}, 2^{-(n+1)}]$, constant $y_0 \gamma$ on $[1/2, 1]$, and $0$ at $0$. -/
def dyadicPiecewise (γ : ℝ) (y : ℕ → ℤˣ) (x : I) : ℝ :=
  if hx0 : (x : ℝ) = 0 then 0
  else if (1 / 2 : ℝ) ≤ (x : ℝ) then ((y 0 : ℤ) : ℝ) * γ
  else
    let n : ℕ := Nat.find (exists_half_pow_add_two_lt (lt_of_le_of_ne x.2.1 (Ne.symm hx0)))
    ((y (n + 1) : ℤ) : ℝ) * γ +
      (((y n : ℤ) : ℝ) - ((y (n + 1) : ℤ) : ℝ)) * γ * (2 : ℝ) ^ (n + 2) *
        ((x : ℝ) - (1 / 2 : ℝ) ^ (n + 2))

lemma dyadicPiecewise_def (γ : ℝ) (y : ℕ → ℤˣ) (x : I) :
    dyadicPiecewise γ y x =
      if hx0 : (x : ℝ) = 0 then 0
      else if (1 / 2 : ℝ) ≤ (x : ℝ) then ((y 0 : ℤ) : ℝ) * γ
      else
        let n : ℕ := Nat.find (exists_half_pow_add_two_lt (lt_of_le_of_ne x.2.1 (Ne.symm hx0)))
        ((y (n + 1) : ℤ) : ℝ) * γ +
          (((y n : ℤ) : ℝ) - ((y (n + 1) : ℤ) : ℝ)) * γ * (2 : ℝ) ^ (n + 2) *
            ((x : ℝ) - (1 / 2 : ℝ) ^ (n + 2)) := rfl

@[simp] theorem dyadicPiecewise_zero (γ : ℝ) (y : ℕ → ℤˣ) :
    dyadicPiecewise γ y 0 = 0 := by
  rw [dyadicPiecewise_def]
  split_ifs with h0
  · rfl
  · exact (h0 rfl).elim
  · exact (h0 rfl).elim

/-- `dyadicPiecewise γ y` equals the constant $y_0 \gamma$ on $[1/2, 1]$. -/
theorem dyadicPiecewise_of_half_le {γ : ℝ} {y : ℕ → ℤˣ} {x : I} (hx : (1 / 2 : ℝ) ≤ (x : ℝ)) :
    dyadicPiecewise γ y x = ((y 0 : ℤ) : ℝ) * γ := by
  have hx0 : (x : ℝ) ≠ 0 := by linarith
  rw [dyadicPiecewise_def]
  split_ifs with h0
  · contradiction
  · rfl

/-- On each closed dyadic segment $[2^{-(n+2)}, 2^{-(n+1)}]$, `dyadicPiecewise γ y` agrees with the
affine interpolant between $(2^{-(n+2)}, y_{n+1}\gamma)$ and $(2^{-(n+1)}, y_n\gamma)$. -/
theorem dyadicPiecewise_eq_of_mem_Icc {γ : ℝ} {y : ℕ → ℤˣ} {n : ℕ} {x : I}
    (hlo : (1 / 2 : ℝ) ^ (n + 2) ≤ (x : ℝ)) (hhi : (x : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1)) :
    dyadicPiecewise γ y x =
      ((y (n + 1) : ℤ) : ℝ) * γ +
        (((y n : ℤ) : ℝ) - ((y (n + 1) : ℤ) : ℝ)) * γ * (2 : ℝ) ^ (n + 2) *
          ((x : ℝ) - (1 / 2 : ℝ) ^ (n + 2)) := by
  have hx0 : (x : ℝ) ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) hlo)
  rcases eq_or_lt_of_le hlo with heq_lo | hlt_lo
  · have hhalf_le : ¬ ((1 / 2 : ℝ) ≤ (x : ℝ)) := by
      rw [← heq_lo, not_le]
      have h1 : (1 / 2 : ℝ) ^ (n + 2) ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      linarith [show (1 / 2 : ℝ) ^ 2 < 1 / 2 by norm_num]
    have hbin : (1 / 2 : ℝ) ^ ((n + 1) + 2) < (x : ℝ) := by
      rw [← heq_lo, pow_succ]
      have hpos : 0 < (1 / 2 : ℝ) ^ (n + 2) := by positivity
      linarith
    have hfind : Nat.find (exists_half_pow_add_two_lt (lt_of_le_of_ne x.2.1 (Ne.symm hx0))) =
        n + 1 := by
      refine le_antisymm (Nat.find_min' _ hbin) (le_of_not_gt fun hlt ↦ ?_)
      have hspec :=
        Nat.find_spec (exists_half_pow_add_two_lt (lt_of_le_of_ne x.2.1 (Ne.symm hx0)))
      have hpow : (1 / 2 : ℝ) ^ (n + 2) ≤
          (1 / 2 : ℝ) ^
            (Nat.find (exists_half_pow_add_two_lt (lt_of_le_of_ne x.2.1 (Ne.symm hx0))) + 2) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      linarith
    rw [dyadicPiecewise_def]
    split_ifs with h0
    · contradiction
    · dsimp only
      rw [hfind, ← heq_lo, mul_assoc, two_pow_mul_half_pow_sub (n + 1)]
      ring
  · by_cases hx1 : (1 / 2 : ℝ) ≤ (x : ℝ)
    · have hn0 : n = 0 := by
        by_contra hne
        have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ 2 :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        linarith [show (1 / 2 : ℝ) ^ 2 < 1 / 2 by norm_num]
      subst hn0
      have hxeq : (x : ℝ) = 1 / 2 := le_antisymm (by simpa using hhi) hx1
      rw [dyadicPiecewise_of_half_le hx1, hxeq]
      have h1 : (2 : ℝ) ^ 2 * ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 2) = 1 := by norm_num
      calc ((y 0 : ℤ) : ℝ) * γ
          = ((y 1 : ℤ) : ℝ) * γ + (((y 0 : ℤ) : ℝ) - ((y 1 : ℤ) : ℝ)) * γ * 1 := by ring
        _ = ((y 1 : ℤ) : ℝ) * γ +
              (((y 0 : ℤ) : ℝ) - ((y 1 : ℤ) : ℝ)) * γ * (2 : ℝ) ^ 2 *
                ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 2) := by
            rw [← h1]; ring
    · have hfind : Nat.find (exists_half_pow_add_two_lt (lt_of_le_of_ne x.2.1 (Ne.symm hx0))) =
          n := by
        refine le_antisymm (Nat.find_min' _ hlt_lo) (le_of_not_gt fun hlt ↦ ?_)
        have hspec :=
          Nat.find_spec (exists_half_pow_add_two_lt (lt_of_le_of_ne x.2.1 (Ne.symm hx0)))
        have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤
            (1 / 2 : ℝ) ^
              (Nat.find (exists_half_pow_add_two_lt (lt_of_le_of_ne x.2.1 (Ne.symm hx0))) + 2) :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        linarith
      rw [dyadicPiecewise_def]
      split_ifs with h0
      · contradiction
      · rw [hfind]

@[simp] theorem dyadicPiecewise_dyadicPoint (γ : ℝ) (y : ℕ → ℤˣ) (n : ℕ) :
    dyadicPiecewise γ y (dyadicPoint n) = ((y n : ℤ) : ℝ) * γ := by
  have hlo : (1 / 2 : ℝ) ^ (n + 2) ≤ (dyadicPoint n : ℝ) := by
    rw [coe_dyadicPoint, pow_succ]
    have hpos : 0 < (1 / 2 : ℝ) ^ (n + 1) := by positivity
    linarith
  rw [dyadicPiecewise_eq_of_mem_Icc hlo le_rfl, coe_dyadicPoint, mul_assoc,
    two_pow_mul_half_pow_sub]
  ring

/-- Every `dyadicPiecewise γ y` ($\gamma \ge 0$) is globally bounded by $\gamma$ on $[0, 1]$. -/
theorem abs_dyadicPiecewise_le {γ : ℝ} (hγ : 0 ≤ γ) (y : ℕ → ℤˣ) (x : I) :
    |dyadicPiecewise γ y x| ≤ γ := by
  by_cases hx0 : (x : ℝ) = 0
  · have hx_eq : x = 0 := Subtype.ext hx0
    rw [hx_eq, dyadicPiecewise_zero, abs_zero]
    exact hγ
  · by_cases hx1 : (1 / 2 : ℝ) ≤ (x : ℝ)
    · rw [dyadicPiecewise_of_half_le hx1, abs_units_int_cast_mul, abs_of_nonneg hγ]
    · let n : ℕ := Nat.find (exists_half_pow_add_two_lt (lt_of_le_of_ne x.2.1 (Ne.symm hx0)))
      have hlo : (1 / 2 : ℝ) ^ (n + 2) < (x : ℝ) :=
        Nat.find_spec (exists_half_pow_add_two_lt (lt_of_le_of_ne x.2.1 (Ne.symm hx0)))
      have hhi : (x : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := by
        cases h : n with
        | zero => simpa using (lt_of_not_ge hx1).le
        | succ m =>
          rw [h] at hlo
          dsimp only [n] at h
          have hlt_find : m <
              Nat.find (exists_half_pow_add_two_lt (lt_of_le_of_ne x.2.1 (Ne.symm hx0))) :=
            h ▸ Nat.lt_succ_self m
          have hnot := Nat.find_min
            (exists_half_pow_add_two_lt (lt_of_le_of_ne x.2.1 (Ne.symm hx0))) hlt_find
          exact le_of_not_gt hnot
      rw [dyadicPiecewise_eq_of_mem_Icc hlo.le hhi]
      let t : ℝ := (2 : ℝ) ^ (n + 2) * ((x : ℝ) - (1 / 2 : ℝ) ^ (n + 2))
      have ht0 : 0 ≤ t := mul_nonneg (by positivity) (sub_nonneg.mpr hlo.le)
      have ht1 : t ≤ 1 := by
        calc t ≤ (2 : ℝ) ^ (n + 2) * ((1 / 2 : ℝ) ^ (n + 1) - (1 / 2 : ℝ) ^ (n + 2)) :=
              mul_le_mul_of_nonneg_left (sub_le_sub_right hhi _) (by positivity)
          _ = 1 := two_pow_mul_half_pow_sub n
      have hconv : ((y (n + 1) : ℤ) : ℝ) * γ +
            (((y n : ℤ) : ℝ) - ((y (n + 1) : ℤ) : ℝ)) * γ * (2 : ℝ) ^ (n + 2) *
              ((x : ℝ) - (1 / 2 : ℝ) ^ (n + 2)) =
            (1 - t) * (((y (n + 1) : ℤ) : ℝ) * γ) + t * (((y n : ℤ) : ℝ) * γ) := by
        dsimp [t]; ring
      rw [hconv]
      calc |(1 - t) * (((y (n + 1) : ℤ) : ℝ) * γ) + t * (((y n : ℤ) : ℝ) * γ)|
          ≤ |(1 - t) * (((y (n + 1) : ℤ) : ℝ) * γ)| + |t * (((y n : ℤ) : ℝ) * γ)| :=
            abs_add_le _ _
        _ = (1 - t) * γ + t * γ := by
            simp only [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0,
              abs_units_int_cast, abs_of_nonneg hγ, one_mul]
        _ = γ := by ring

private lemma dyadicPiecewise_lipschitz_segment {γ : ℝ} (hγ : 0 ≤ γ) (y : ℕ → ℤˣ) (n : ℕ)
    {u v : I} (hu_lo : (1 / 2 : ℝ) ^ (n + 2) ≤ (u : ℝ)) (hu_hi : (u : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1))
    (hv_lo : (1 / 2 : ℝ) ^ (n + 2) ≤ (v : ℝ)) (hv_hi : (v : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1)) :
    |dyadicPiecewise γ y u - dyadicPiecewise γ y v| ≤
      4 * γ * (2 : ℝ) ^ (n + 1) * |(u : ℝ) - (v : ℝ)| := by
  rw [dyadicPiecewise_eq_of_mem_Icc hu_lo hu_hi, dyadicPiecewise_eq_of_mem_Icc hv_lo hv_hi]
  let s : ℝ := (((y n : ℤ) : ℝ) - ((y (n + 1) : ℤ) : ℝ)) * γ * (2 : ℝ) ^ (n + 2)
  have hdiff : (((y (n + 1) : ℤ) : ℝ) * γ + s * ((u : ℝ) - (1 / 2 : ℝ) ^ (n + 2))) -
      (((y (n + 1) : ℤ) : ℝ) * γ + s * ((v : ℝ) - (1 / 2 : ℝ) ^ (n + 2))) =
      s * ((u : ℝ) - (v : ℝ)) := by ring
  rw [hdiff, abs_mul]
  have hs_le : |s| ≤ 4 * γ * (2 : ℝ) ^ (n + 1) := by
    have hy_diff : |((y n : ℤ) : ℝ) - ((y (n + 1) : ℤ) : ℝ)| ≤ 2 := by
      calc |((y n : ℤ) : ℝ) - ((y (n + 1) : ℤ) : ℝ)|
          ≤ |((y n : ℤ) : ℝ)| + |((y (n + 1) : ℤ) : ℝ)| := abs_sub _ _
        _ = 2 := by rw [abs_units_int_cast, abs_units_int_cast]; norm_num
    calc |s| = |((y n : ℤ) : ℝ) - ((y (n + 1) : ℤ) : ℝ)| * γ * (2 : ℝ) ^ (n + 2) := by
          dsimp [s]
          rw [abs_mul, abs_mul, abs_of_nonneg hγ,
            abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n + 2))]
      _ ≤ 2 * γ * (2 : ℝ) ^ (n + 2) := by gcongr
      _ = 4 * γ * (2 : ℝ) ^ (n + 1) := by rw [pow_succ' (2 : ℝ) (n + 1)]; ring
  exact mul_le_mul_of_nonneg_right hs_le (abs_nonneg _)

private lemma dyadicPiecewise_lipschitz_tail {γ : ℝ} (hγ : 0 ≤ γ) (y : ℕ → ℤˣ) :
    ∀ k : ℕ, ∀ u v : I, (1 / 2 : ℝ) ^ (k + 1) ≤ (u : ℝ) → (1 / 2 : ℝ) ^ (k + 1) ≤ (v : ℝ) →
      |dyadicPiecewise γ y u - dyadicPiecewise γ y v| ≤
        4 * γ * (2 : ℝ) ^ k * |(u : ℝ) - (v : ℝ)| := by
  intro k
  induction k with
  | zero =>
    intro u v hu hv
    rw [pow_one] at hu hv
    rw [dyadicPiecewise_of_half_le hu, dyadicPiecewise_of_half_le hv, sub_self, abs_zero]
    positivity
  | succ m ih =>
    have haux : ∀ u v : I, (1 / 2 : ℝ) ^ (m + 2) ≤ (u : ℝ) → (u : ℝ) ≤ (v : ℝ) →
        |dyadicPiecewise γ y u - dyadicPiecewise γ y v| ≤
          4 * γ * (2 : ℝ) ^ (m + 1) * |(u : ℝ) - (v : ℝ)| := by
      intro u v hu huv
      let mid : I := dyadicPoint m
      have hmid_val : (mid : ℝ) = (1 / 2 : ℝ) ^ (m + 1) := rfl
      have hL_mono : 4 * γ * (2 : ℝ) ^ m ≤ 4 * γ * (2 : ℝ) ^ (m + 1) := by
        have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) :=
          pow_le_pow_right₀ (by norm_num) (Nat.le_succ m)
        gcongr
      rcases le_or_gt ((1 / 2 : ℝ) ^ (m + 1)) (u : ℝ) with hu_ge | hu_lt
      · exact (ih u v hu_ge (hu_ge.trans huv)).trans
          (mul_le_mul_of_nonneg_right hL_mono (abs_nonneg _))
      · rcases le_or_gt (v : ℝ) ((1 / 2 : ℝ) ^ (m + 1)) with hv_le | hv_gt
        · exact dyadicPiecewise_lipschitz_segment hγ y m hu hu_lt.le (hu.trans huv) hv_le
        · have hmid_lo : (1 / 2 : ℝ) ^ (m + 2) ≤ (mid : ℝ) := by
            rw [hmid_val, pow_succ']
            have : 0 < (1 / 2 : ℝ) ^ (m + 1) := by positivity
            linarith
          have h1 := dyadicPiecewise_lipschitz_segment hγ y m hu hu_lt.le hmid_lo
            (by rw [hmid_val])
          have h2 := (ih mid v (by rw [hmid_val]) hv_gt.le).trans
            (mul_le_mul_of_nonneg_right hL_mono (abs_nonneg _))
          have habs1 : |(u : ℝ) - (mid : ℝ)| = (1 / 2 : ℝ) ^ (m + 1) - (u : ℝ) := by
            rw [hmid_val, abs_of_nonpos (sub_nonpos.mpr hu_lt.le), neg_sub]
          have habs2 : |(mid : ℝ) - (v : ℝ)| = (v : ℝ) - (1 / 2 : ℝ) ^ (m + 1) := by
            rw [hmid_val, abs_of_nonpos (sub_nonpos.mpr hv_gt.le), neg_sub]
          have habs12 : |(u : ℝ) - (v : ℝ)| = (v : ℝ) - (u : ℝ) := by
            rw [abs_of_nonpos (sub_nonpos.mpr huv), neg_sub]
          rw [habs1] at h1
          rw [habs2] at h2
          rw [habs12]
          calc |dyadicPiecewise γ y u - dyadicPiecewise γ y v|
              ≤ |dyadicPiecewise γ y u - dyadicPiecewise γ y mid| +
                  |dyadicPiecewise γ y mid - dyadicPiecewise γ y v| := abs_sub_le _ _ _
            _ ≤ 4 * γ * (2 : ℝ) ^ (m + 1) * ((1 / 2 : ℝ) ^ (m + 1) - (u : ℝ)) +
                  4 * γ * (2 : ℝ) ^ (m + 1) * ((v : ℝ) - (1 / 2 : ℝ) ^ (m + 1)) := by linarith
            _ = 4 * γ * (2 : ℝ) ^ (m + 1) * ((v : ℝ) - (u : ℝ)) := by ring
    intro u v hu hv
    rcases le_total (u : ℝ) (v : ℝ) with huv | hvu
    · exact haux u v hu huv
    · rw [abs_sub_comm (dyadicPiecewise γ y u), abs_sub_comm (u : ℝ)]
      exact haux v u hv hvu

/-- **Theorem 1.3(1) weak-$L^1$ slope bound**: for $\gamma > 0$ and any sign labeling
$y : \mathbb{N} \to \{\pm 1\}$, the dyadic piecewise-linear interpolant satisfies
$\|f\|_{\mathrm{W}} \le 6\gamma$. -/
theorem weakAvgSmoothness_dyadicPiecewise_le {γ : ℝ} (hγ : 0 < γ) (y : ℕ → ℤˣ) :
    weakAvgSmoothness (dyadicPiecewise γ y) ≤ ENNReal.ofReal (6 * γ) := by
  let f : I → ℝ := dyadicPiecewise γ y
  refine weakAvgSmoothness_le_iff.mpr fun t ht ↦ ?_
  rcases le_or_gt t (6 * γ) with ht_le | ht_gt
  · calc ENNReal.ofReal t * volume {x : I | ENNReal.ofReal t ≤ localSlope f x}
        ≤ ENNReal.ofReal t * volume (Set.univ : Set I) :=
          mul_le_mul_right (measure_mono (subset_univ _)) _
      _ = ENNReal.ofReal t := by simp
      _ ≤ ENNReal.ofReal (6 * γ) := ENNReal.ofReal_le_ofReal ht_le
  · have hex_pow : ∃ n : ℕ, t ≤ 4 * γ * (2 : ℝ) ^ n := by
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (t / (4 * γ)) one_lt_two
      have hmul := (div_lt_iff₀ (by positivity : 0 < 4 * γ)).mp hn
      exact ⟨n, by linarith⟩
    let N : ℕ := Nat.find hex_pow
    have hN_spec : t ≤ 4 * γ * (2 : ℝ) ^ N := Nat.find_spec hex_pow
    have hN_ne : N ≠ 0 := by
      intro h0
      have h4 : t ≤ 4 * γ := by simpa [h0] using hN_spec
      linarith
    obtain ⟨k, hkN⟩ := Nat.exists_eq_succ_of_ne_zero hN_ne
    have hkN' : N = k + 1 := hkN
    have hN_spec' : t ≤ 4 * γ * (2 : ℝ) ^ (k + 1) := hkN' ▸ hN_spec
    dsimp only [N] at hkN'
    have hlt_N : k < Nat.find hex_pow := hkN' ▸ Nat.lt_succ_self k
    have hN_min : 4 * γ * (2 : ℝ) ^ k < t :=
      lt_of_not_ge (Nat.find_min hex_pow hlt_N)
    have hhalfN_le : (1 / 2 : ℝ) ^ (k + 1) ≤ 4 * γ / t := by
      have hpow_eq : (1 / 2 : ℝ) ^ (k + 1) * (4 * γ * (2 : ℝ) ^ (k + 1)) = 4 * γ := by
        calc (1 / 2 : ℝ) ^ (k + 1) * (4 * γ * (2 : ℝ) ^ (k + 1))
            = ((1 / 2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1)) * (4 * γ) := by ring
          _ = 4 * γ := by rw [← mul_pow]; norm_num
      have hmul := mul_le_mul_of_nonneg_left hN_spec' (by positivity : 0 ≤ (1 / 2 : ℝ) ^ (k + 1))
      rw [hpow_eq] at hmul
      exact (le_div_iff₀ ht).mpr hmul
    let u : I := ⟨6 * γ / t, ⟨by positivity, (div_le_one ht).mpr ht_gt.le⟩⟩
    have hsub : {x : I | ENNReal.ofReal t ≤ localSlope f x} ⊆ Set.Iic u := by
      intro x hx
      rw [mem_ofPred_eq] at hx
      change (x : ℝ) ≤ 6 * γ / t
      by_contra hgt_u
      push Not at hgt_u
      let L_k : ℝ := 4 * γ * (2 : ℝ) ^ k
      have hLk_pos : 0 < L_k := by dsimp [L_k]; positivity
      have hhalf_le_x : (1 / 2 : ℝ) ^ (k + 1) ≤ (x : ℝ) := by
        have h4le6 : 4 * γ / t ≤ 6 * γ / t :=
          div_le_div_of_nonneg_right (by linarith) ht.le
        linarith
      have hx_sub_pos : 0 < (x : ℝ) - 4 * γ / t := by
        have h4le6 : 4 * γ / t ≤ 6 * γ / t :=
          div_le_div_of_nonneg_right (by linarith) ht.le
        linarith
      let c : ℝ := max L_k (2 * γ / ((x : ℝ) - 4 * γ / t))
      have hc_nonneg : 0 ≤ c := le_trans hLk_pos.le (le_max_left _ _)
      have hc_lt : c < t := by
        refine max_lt hN_min ?_
        rw [div_lt_iff₀ hx_sub_pos]
        have h2gt : 2 * γ / t < (x : ℝ) - 4 * γ / t := by
          have h6eq : 6 * γ / t - 4 * γ / t = 2 * γ / t := by ring
          linarith
        calc 2 * γ = t * (2 * γ / t) := by field_simp
          _ < t * ((x : ℝ) - 4 * γ / t) := mul_lt_mul_of_pos_left h2gt ht
      have hslope_le : localSlope f x ≤ ENNReal.ofReal c := by
        refine localSlope_le_iff.mpr fun x' ↦ ?_
        rw [edist_dist, Real.dist_eq, edist_dist, Subtype.dist_eq, Real.dist_eq,
          ← ENNReal.ofReal_mul hc_nonneg]
        refine ENNReal.ofReal_le_ofReal ?_
        rcases le_or_gt ((1 / 2 : ℝ) ^ (k + 1)) (x' : ℝ) with hx'_ge | hx'_lt
        · exact (dyadicPiecewise_lipschitz_tail hγ.le y k x x' hhalf_le_x hx'_ge).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
        · have hdist_gt : (x : ℝ) - 4 * γ / t ≤ |(x : ℝ) - (x' : ℝ)| := by
            have hpos_diff : 0 < (x : ℝ) - (x' : ℝ) := by linarith
            rw [abs_of_pos hpos_diff]
            linarith
          have hf_diff : |f x - f x'| ≤ 2 * γ := by
            calc |f x - f x'| ≤ |f x| + |f x'| := abs_sub _ _
              _ ≤ γ + γ := add_le_add (abs_dyadicPiecewise_le hγ.le y x)
                    (abs_dyadicPiecewise_le hγ.le y x')
              _ = 2 * γ := by ring
          have h2γ_le : 2 * γ ≤ c * |(x : ℝ) - (x' : ℝ)| := by
            calc 2 * γ = (2 * γ / ((x : ℝ) - 4 * γ / t)) * ((x : ℝ) - 4 * γ / t) :=
                  (div_mul_cancel₀ (2 * γ) hx_sub_pos.ne').symm
              _ ≤ c * |(x : ℝ) - (x' : ℝ)| := by
                  gcongr
                  exact le_max_right _ _
          exact hf_diff.trans h2γ_le
      have hlt_enn : ENNReal.ofReal c < ENNReal.ofReal t :=
        (ENNReal.ofReal_lt_ofReal_iff ht).mpr hc_lt
      exact not_lt_of_ge (hx.trans hslope_le) hlt_enn
    calc ENNReal.ofReal t * volume {x : I | ENNReal.ofReal t ≤ localSlope f x}
        ≤ ENNReal.ofReal t * volume (Set.Iic u) :=
          mul_le_mul_right (measure_mono hsub) _
      _ = ENNReal.ofReal (6 * γ) := by
          rw [unitInterval.volume_Iic, ← ENNReal.ofReal_mul ht.le]
          dsimp [u]
          congr 1
          field_simp

/-- **Theorem 1.3(1) infinite shattering**: for $0 < \gamma \le L / 6$, the weak average
smoothness ball $F_{\mathrm{W}}(L)$ infinitely $\gamma$-fat-shatters $\{2^{-n} : n \ge 1\}$. -/
theorem fatShattersInfinite_weakAvgSmoothnessBall {L γ : ℝ} (hγ_pos : 0 < γ) (hγ_le : γ ≤ L / 6) :
    ProbabilityTheory.FatShattersInfinite (weakAvgSmoothnessBall L) γ dyadicShatterSet := by
  refine ⟨dyadicShatterSet_infinite, fun _ ↦ 0, fun y ↦ ?_⟩
  let ySeq : ℕ → ℤˣ := fun n ↦ y ⟨dyadicPoint n, ⟨n, rfl⟩⟩
  refine ⟨dyadicPiecewise γ ySeq, ?_, fun x ↦ ?_⟩
  · rw [mem_weakAvgSmoothnessBall_iff]
    exact (weakAvgSmoothness_dyadicPiecewise_le hγ_pos ySeq).trans
      (ENNReal.ofReal_le_ofReal (by linarith))
  · obtain ⟨n, hn⟩ := x.2
    have hx_eq : x = ⟨dyadicPoint n, ⟨n, rfl⟩⟩ := Subtype.ext hn.symm
    have hval : dyadicPiecewise γ ySeq x.1 = ((y x : ℤ) : ℝ) * γ := by
      have hx1 : x.1 = dyadicPoint n := hn.symm
      rw [hx1, dyadicPiecewise_dyadicPoint]
      dsimp [ySeq]
      rw [← hx_eq]
    rw [hval, sub_zero, ← mul_assoc, units_int_cast_mul_self, one_mul]

/-- **Theorem 1.3(1)**: for $0 < \gamma \le L / 6$, the weak average smoothness ball
$F_{\mathrm{W}}(L)$ has infinite witness $\gamma$-fat-shattering dimension
$\mathrm{fat}_\gamma(F_{\mathrm{W}}(L)) = \infty$. -/
theorem fatShatteringDim_weakAvgSmoothnessBall_eq_top {L γ : ℝ}
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ L / 6) :
    ProbabilityTheory.fatShatteringDim γ (weakAvgSmoothnessBall L) = ⊤ :=
  (fatShattersInfinite_weakAvgSmoothnessBall hγ_pos hγ_le).fatShatteringDim_eq_top

/-- **Theorem 1.3(1) (supremum variant)**: for $0 < \gamma \le L / 6$, the weak average smoothness
ball $F_{\mathrm{W}}(L)$ has infinite supremum $\gamma$-fat-shattering dimension
$\overline{\mathrm{fat}}_\gamma(F_{\mathrm{W}}(L)) = \infty$. -/
theorem supFatShatteringDim_weakAvgSmoothnessBall_eq_top {L γ : ℝ}
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ L / 6) :
    ProbabilityTheory.supFatShatteringDim γ (weakAvgSmoothnessBall L) = ⊤ :=
  (fatShattersInfinite_weakAvgSmoothnessBall hγ_pos hγ_le).supFatShatteringDim_eq_top

end WeakAvgSmoothnessFatShattering

/-! ### 3. Theorem 1.3(2): Fat-Shattering Complexity of Strong Average Smoothness Balls -/

section StrongAvgSmoothnessFatShattering

/-- **Theorem 1.3(2) packing lower bound**: for $L > 0$ and $\gamma > 0$, the witness
$\gamma$-fat-shattering dimension of the strong average smoothness ball $F_{\mathrm{S}}(L)$ is at
least $1 + \lfloor L / (2\gamma) \rfloor$. -/
theorem natCast_le_fatShatteringDim_strongAvgSmoothnessBall {L γ : ℝ} (hL : 0 < L) (hγ : 0 < γ) :
    ((1 + ⌊L / (2 * γ)⌋₊ : ℕ) : ℕ∞) ≤
      ProbabilityTheory.fatShatteringDim γ (strongAvgSmoothnessBall L) := by
  have hsub : {f : I → ℝ | lipschitzConst f ≤ ENNReal.ofReal L} ⊆ strongAvgSmoothnessBall L :=
    fun f hf ↦ (strongAvgSmoothness_le_lipschitzConst f).trans hf
  exact (fatShatteringDim_lipschitzBall_eq hL hγ).symm.trans_le
    (ProbabilityTheory.fatShatteringDim_mono hsub)

/-- **Theorem 1.3(2) packing lower bound (supremum variant)**: for $L > 0$ and $\gamma > 0$, the
supremum $\gamma$-fat-shattering dimension of $F_{\mathrm{S}}(L)$ is at least
$1 + \lfloor L / (2\gamma) \rfloor$. -/
theorem natCast_le_supFatShatteringDim_strongAvgSmoothnessBall {L γ : ℝ}
    (hL : 0 < L) (hγ : 0 < γ) :
    ((1 + ⌊L / (2 * γ)⌋₊ : ℕ) : ℕ∞) ≤
      ProbabilityTheory.supFatShatteringDim γ (strongAvgSmoothnessBall L) :=
  (natCast_le_fatShatteringDim_strongAvgSmoothnessBall hL hγ).trans
    (ProbabilityTheory.fatShatteringDim_le_supFatShatteringDim γ _)

/-- **Theorem 1.3(2)**: assuming the variation bound $V(f) \le \|f\|_{\mathrm{S}}$ on $[0, 1]$,
for $L > 0$ and $\gamma > 0$ the strong average smoothness ball $F_{\mathrm{S}}(L)$ has witness
$\gamma$-fat-shattering dimension
$\mathrm{fat}_\gamma(F_{\mathrm{S}}(L)) = 1 + \lfloor L / (2\gamma) \rfloor$. -/
theorem fatShatteringDim_strongAvgSmoothnessBall_eq_of_le
    (h_var : ∀ f : I → ℝ, variation f ≤ strongAvgSmoothness f)
    {L γ : ℝ} (hL : 0 < L) (hγ : 0 < γ) :
    ProbabilityTheory.fatShatteringDim γ (strongAvgSmoothnessBall L) =
      ((1 + ⌊L / (2 * γ)⌋₊ : ℕ) : ℕ∞) := by
  have hsub : strongAvgSmoothnessBall L ⊆ {f : I → ℝ | variation f ≤ ENNReal.ofReal L} :=
    fun f hf ↦ (h_var f).trans hf
  refine le_antisymm ?_ (natCast_le_fatShatteringDim_strongAvgSmoothnessBall hL hγ)
  exact (ProbabilityTheory.fatShatteringDim_mono hsub).trans_eq
    (fatShatteringDim_variationBall_eq hL hγ)

/-- **Theorem 1.3(2) (supremum variant)**: assuming the variation bound
$V(f) \le \|f\|_{\mathrm{S}}$ on $[0, 1]$, for $L > 0$ and $\gamma > 0$ the strong average
smoothness ball $F_{\mathrm{S}}(L)$ has supremum $\gamma$-fat-shattering dimension
$\overline{\mathrm{fat}}_\gamma(F_{\mathrm{S}}(L)) = 1 + \lfloor L / (2\gamma) \rfloor$. -/
theorem supFatShatteringDim_strongAvgSmoothnessBall_eq_of_le
    (h_var : ∀ f : I → ℝ, variation f ≤ strongAvgSmoothness f)
    {L γ : ℝ} (hL : 0 < L) (hγ : 0 < γ) :
    ProbabilityTheory.supFatShatteringDim γ (strongAvgSmoothnessBall L) =
      ((1 + ⌊L / (2 * γ)⌋₊ : ℕ) : ℕ∞) := by
  have hsub : strongAvgSmoothnessBall L ⊆ {f : I → ℝ | variation f ≤ ENNReal.ofReal L} :=
    fun f hf ↦ (h_var f).trans hf
  refine le_antisymm ?_ (natCast_le_supFatShatteringDim_strongAvgSmoothnessBall hL hγ)
  exact (ProbabilityTheory.supFatShatteringDim_mono hsub).trans_eq
    (supFatShatteringDim_variationBall_eq hL hγ)

end StrongAvgSmoothnessFatShattering

end Papers.arxiv_2506_16930
