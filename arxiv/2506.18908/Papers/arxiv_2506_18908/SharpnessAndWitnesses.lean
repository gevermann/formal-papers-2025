module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Yu, "Proof of admissible weights",
   arXiv:2506.18908 (v1), https://arxiv.org/abs/2506.18908. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18908.Defs
public import Papers.arxiv_2506_18908.WeightFunctions

import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Analysis.PSeries
import Papers.arxiv_2506_18908.DyadicAndRowCol
import Papers.arxiv_2506_18908.LpAndAdmissibility
import Papers.arxiv_2506_18908.PolynomialAdmissibility
import Papers.arxiv_2506_18908.PolynomialGrowth

/-!
# Threshold Sharpness Counterexamples and Intended-Domain Witnesses (`arXiv:2506.18908v1`)

Sharpness counterexamples on `Multiplicative ℤ` showing that the exponent threshold
$s > (p')^{-1} d(G, \rho_l)$ cannot be omitted from Theorem `\label{poly}` (`main.tex`
lines 133–137), together with concrete admissibility benchmarks on `Multiplicative ℤ`,
`HeisenbergWordGroup`, and `TauCeti.HeisenbergGroup ℤ` equipped with `wordLengthGroupNorm`
(`l.toNormedGroup`).

## Main declarations

- **Sharpness on `Multiplicative ℤ`**:
  `not_isAdmissibleWeight_polynomialWeight_multiplicative_int_of_le`,
  `not_isAdmissibleWeight_polynomialWeight_zero_multiplicative_int`,
  `isAdmissibleWeight_polynomialWeight_multiplicative_int_iff`,
  `counterexample_polynomialWeight_multiplicative_int_of_le`,
  `counterexample_polynomialWeight_zero_multiplicative_int`,
  `not_forall_isAdmissibleWeight_polynomialWeight_of_nonneg`,
  `isAdmissibleWeight_polynomialWeight_one_multiplicative_int`,
  `not_isAdmissibleWeight_polynomialWeight_half_multiplicative_int`.
- **Non-abelian Heisenberg witnesses**:
  `isAdmissibleWeight_polynomialWeight_heisenbergWordGroup`,
  `isAdmissibleWeight_polynomialWeight_three_heisenbergWordGroup`,
  `isAdmissibleWeight_polynomialWeight_heisenberg_groupNorm`.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology Papers.arxiv_2506_18908

namespace Papers.arxiv_2506_18908

/-! ### Sharpness Counterexamples on `Multiplicative ℤ` -/

section MultiplicativeIntSharpness

private lemma dist_one_ofAdd_nat (n : ℕ) :
    dist (1 : Multiplicative ℤ) (Multiplicative.ofAdd (n : ℤ)) = n := by
  rw [← dist_toAdd]
  change dist (0 : ℤ) (n : ℤ) = n
  rw [Int.dist_eq, Int.cast_zero, zero_sub, abs_neg, Int.cast_natCast,
    abs_of_nonneg (Nat.cast_nonneg n)]

private lemma inv_conjExponent_two_toReal :
    ((ENNReal.conjExponent (2 : ℝ≥0∞))⁻¹).toReal = 1 / 2 := by
  have h2 : ENNReal.conjExponent (2 : ℝ≥0∞) = 2 := by
    rw [← ENNReal.coe_two, ← ENNReal.coe_conjExponent (by norm_num : (1 : ℝ≥0) < 2),
      NNReal.conjExponent]
    norm_cast
    norm_num
  rw [h2, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]

/-- Sharpness for $1 < p \le \infty$: on `Multiplicative ℤ`, `polynomialWeight s` fails to be
$(p, r)$-admissible whenever $s \le (p')^{-1}$. -/
theorem not_isAdmissibleWeight_polynomialWeight_multiplicative_int_of_le
    {p r : ℝ≥0∞} {s : ℝ} (hp : 1 < p) (hs : s ≤ ((ENNReal.conjExponent p)⁻¹).toReal) :
    ¬ IsAdmissibleWeight p r (polynomialWeight (X := Multiplicative ℤ) s) := by
  intro hadm
  rcases lt_or_ge s 0 with hs_neg | hs_nonneg
  · refine not_isKernelWeight_polynomialWeight_of_neg hs_neg
      ⟨1, Multiplicative.ofAdd 1, ?_⟩ (isAdmissibleWeight_iff.mp hadm).2.2.1
    rw [show Multiplicative.ofAdd (1 : ℤ) = Multiplicative.ofAdd ((1 : ℕ) : ℤ) from rfl,
      dist_one_ofAdd_nat 1]
    norm_num
  · obtain ⟨_, _, _, v, D, θ, hwit⟩ := isAdmissibleWeight_iff.mp hadm
    have hp'_pos : 0 < (ENNReal.conjExponent p).toReal := conjExponent_toReal_pos hp
    have hmem : Memℓp (fun z : Multiplicative ℤ ↦
        v 1 z * (polynomialWeight (X := Multiplicative ℤ) s 1 z)⁻¹)
        (ENNReal.conjExponent p) := hwit.memℓp_row 1
    have hsum_Z : Summable (fun z : Multiplicative ℤ ↦
        ‖v 1 z * (polynomialWeight (X := Multiplicative ℤ) s 1 z)⁻¹‖ ^
          (ENNReal.conjExponent p).toReal) :=
      hmem.summable hp'_pos
    have hinj : Function.Injective (fun n : ℕ ↦ Multiplicative.ofAdd (n : ℤ)) :=
      fun _ _ h ↦ Int.ofNat.inj (Multiplicative.ofAdd.injective h)
    have hsum_N : Summable (fun n : ℕ ↦
        ‖v 1 (Multiplicative.ofAdd (n : ℤ)) *
          (polynomialWeight (X := Multiplicative ℤ) s 1
            (Multiplicative.ofAdd (n : ℤ)))⁻¹‖ ^
          (ENNReal.conjExponent p).toReal) :=
      hsum_Z.comp_injective hinj
    have hs_mul : s * (ENNReal.conjExponent p).toReal ≤ 1 := by
      rw [ENNReal.toReal_inv, ← one_div] at hs
      exact (le_div_iff₀ hp'_pos).mp hs
    have hdom : ∀ n : ℕ, 1 / ((n + 1 : ℕ) : ℝ) ≤
        ‖v 1 (Multiplicative.ofAdd (n : ℤ)) *
          (polynomialWeight (X := Multiplicative ℤ) s 1
            (Multiplicative.ofAdd (n : ℤ)))⁻¹‖ ^
          (ENNReal.conjExponent p).toReal := by
      intro n
      have hbase_pos : (0 : ℝ) < 1 + (n : ℝ) := by positivity
      have hbase_ge : (1 : ℝ) ≤ 1 + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hw_eq : polynomialWeight (X := Multiplicative ℤ) s 1
          (Multiplicative.ofAdd (n : ℤ)) = (1 + (n : ℝ)) ^ s := by
        rw [polynomialWeight_apply, dist_one_ofAdd_nat]
      have hw_pos : 0 < polynomialWeight (X := Multiplicative ℤ) s 1
          (Multiplicative.ofAdd (n : ℤ)) := by
        rw [hw_eq]; exact Real.rpow_pos_of_pos hbase_pos s
      have hv_ge : 1 ≤ v 1 (Multiplicative.ofAdd (n : ℤ)) :=
        hwit.isKernelWeight_aux.one_le 1 (Multiplicative.ofAdd (n : ℤ))
      have hval_ge : (1 + (n : ℝ)) ^ (-s) ≤
          ‖v 1 (Multiplicative.ofAdd (n : ℤ)) *
            (polynomialWeight (X := Multiplicative ℤ) s 1
              (Multiplicative.ofAdd (n : ℤ)))⁻¹‖ := by
        rw [Real.norm_eq_abs, abs_of_pos (mul_pos (by linarith) (inv_pos.mpr hw_pos)),
          hw_eq, Real.rpow_neg hbase_pos.le]
        exact le_mul_of_one_le_left (inv_nonneg.mpr (Real.rpow_nonneg hbase_pos.le s)) hv_ge
      have hrpow_ge : ((1 + (n : ℝ)) ^ (-s)) ^ (ENNReal.conjExponent p).toReal ≤
          ‖v 1 (Multiplicative.ofAdd (n : ℤ)) *
            (polynomialWeight (X := Multiplicative ℤ) s 1
              (Multiplicative.ofAdd (n : ℤ)))⁻¹‖ ^
            (ENNReal.conjExponent p).toReal :=
        Real.rpow_le_rpow (Real.rpow_nonneg hbase_pos.le _) hval_ge hp'_pos.le
      have hcomp : 1 / ((n + 1 : ℕ) : ℝ) ≤
          ((1 + (n : ℝ)) ^ (-s)) ^ (ENNReal.conjExponent p).toReal := by
        rw [← Real.rpow_mul hbase_pos.le, neg_mul,
          show (1 / ((n + 1 : ℕ) : ℝ)) = (1 + (n : ℝ)) ^ (-1 : ℝ) by
            rw [Real.rpow_neg_one, one_div]; push_cast; ring]
        exact Real.rpow_le_rpow_of_exponent_le hbase_ge (by linarith)
      exact hcomp.trans hrpow_ge
    have hharm_shift : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) :=
      Summable.of_nonneg_of_le (fun n ↦ by positivity) hdom hsum_N
    have hharm : Summable (fun n : ℕ ↦ 1 / (n : ℝ)) := (summable_nat_add_iff 1).mp hharm_shift
    exact Real.not_summable_one_div_natCast hharm

/-- Sharpness at the $p = 1$, $s = 0$ endpoint: on `Multiplicative ℤ`, `polynomialWeight 0`
fails to be $(1, r)$-admissible for every $r$. -/
theorem not_isAdmissibleWeight_polynomialWeight_zero_multiplicative_int (r : ℝ≥0∞) :
    ¬ IsAdmissibleWeight 1 r (polynomialWeight (X := Multiplicative ℤ) 0) := by
  intro hadm
  obtain ⟨_, _, _, v, D, θ, hwit⟩ := isAdmissibleWeight_iff.mp hadm
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hwit.θ_lt_one
  let t : ℝ := max 1 ((D + 1) ^ (1 / (1 - θ)))
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  have hD_lt_rpow : D < t ^ (1 - θ) := by
    have hD1_nn : 0 ≤ D + 1 := by linarith [hwit.D_pos]
    have hpow_le : (D + 1) ^ (1 / (1 - θ)) ≤ t := le_max_right _ _
    have h1 : D + 1 ≤ t ^ (1 - θ) := by
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hD1_nn _) hpow_le h1θ_pos.le
      rw [← Real.rpow_mul hD1_nn, one_div_mul_cancel h1θ_pos.ne', Real.rpow_one] at hpow
      exact hpow
    linarith
  have hD_lt_t : D * t ^ θ < t := by
    have htθ_pos : 0 < t ^ θ := Real.rpow_pos_of_pos ht_pos θ
    have hmul : D * t ^ θ < t ^ (1 - θ) * t ^ θ := mul_lt_mul_of_pos_right hD_lt_rpow htθ_pos
    rwa [← Real.rpow_add ht_pos, sub_add_cancel, Real.rpow_one] at hmul
  have hinf_ge : ENNReal.ofReal t ≤
      ⨅ (τ : ℝ) (_ : 0 < τ), admissibleBallTerm (ENNReal.conjExponent r) v τ +
        admissibleTailTerm (ENNReal.conjExponent 1) (polynomialWeight 0) v τ *
          ENNReal.ofReal t := by
    refine le_iInf fun τ ↦ le_iInf fun hτ ↦ ?_
    let n : ℕ := ⌈τ⌉₊ + 1
    let z : Multiplicative ℤ := Multiplicative.ofAdd (n : ℤ)
    have hz_mem : z ∈ (Metric.ball (1 : Multiplicative ℤ) τ)ᶜ := by
      rw [Set.mem_compl_iff, Metric.mem_ball, dist_comm, dist_one_ofAdd_nat]
      have hn_gt : τ < (n : ℝ) := by
        have h1 : τ ≤ (⌈τ⌉₊ : ℝ) := Nat.le_ceil τ
        push_cast [n]
        linarith
      exact not_lt.mpr hn_gt.le
    have hv_ge : 1 ≤ v 1 z := hwit.isKernelWeight_aux.one_le 1 z
    have htail_ge : 1 ≤
        admissibleTailTerm (ENNReal.conjExponent 1)
          (polynomialWeight (X := Multiplicative ℤ) 0) v τ := by
      rw [admissibleTailTerm_def, conjExponent_one_eq_top]
      refine le_trans ?_ (le_self_add)
      refine le_trans ?_
        (le_iSup (fun x : Multiplicative ℤ ↦ ellpNorm ∞ ((Metric.ball x τ)ᶜ.indicator
          fun w ↦ v x w * (polynomialWeight 0 x w)⁻¹)) 1)
      rw [ellpNorm_infty]
      refine le_trans ?_
        (le_iSup (fun w : Multiplicative ℤ ↦
          ‖(Metric.ball (1 : Multiplicative ℤ) τ)ᶜ.indicator
            (fun y ↦ v 1 y * (polynomialWeight 0 1 y)⁻¹) w‖ₑ) z)
      rw [Set.indicator_of_mem hz_mem, polynomialWeight_zero, constKernelWeight_apply,
        inv_one, mul_one, Real.eNorm_eq_ofReal_abs, abs_of_pos (by linarith)]
      exact ENNReal.one_le_ofReal.mpr hv_ge
    calc ENNReal.ofReal t = 1 * ENNReal.ofReal t := (one_mul _).symm
      _ ≤ admissibleTailTerm (ENNReal.conjExponent 1) (polynomialWeight 0) v τ *
            ENNReal.ofReal t := by gcongr
      _ ≤ admissibleBallTerm (ENNReal.conjExponent r) v τ +
            admissibleTailTerm (ENNReal.conjExponent 1) (polynomialWeight 0) v τ *
              ENNReal.ofReal t := le_add_self
  have hle := hinf_ge.trans (hwit.inf_bound t ht1)
  rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg hwit.D_pos.le (Real.rpow_nonneg ht_pos.le θ))]
    at hle
  exact hD_lt_t.not_ge hle

/-- Exact threshold characterization on `Multiplicative ℤ`: for all $1 \le p, r \le \infty$ and
$s \ge 0$, `polynomialWeight s` is $(p, r)$-admissible if and only if $(p')^{-1} < s$. -/
theorem isAdmissibleWeight_polynomialWeight_multiplicative_int_iff
    {p r : ℝ≥0∞} {s : ℝ} (hp : 1 ≤ p) (hr : 1 ≤ r) (hs : 0 ≤ s) :
    IsAdmissibleWeight p r (polynomialWeight (X := Multiplicative ℤ) s) ↔
      ((ENNReal.conjExponent p)⁻¹).toReal < s := by
  refine ⟨fun hadm ↦ ?_, fun hlt ↦ ?_⟩
  · by_contra! hle
    rcases eq_or_lt_of_le hp with rfl | hp_lt
    · rw [conjExponent_one_eq_top, ENNReal.inv_top, ENNReal.toReal_zero] at hle
      have hs0 : s = 0 := le_antisymm hle hs
      subst hs0
      exact not_isAdmissibleWeight_polynomialWeight_zero_multiplicative_int r hadm
    · exact not_isAdmissibleWeight_polynomialWeight_multiplicative_int_of_le hp_lt hle hadm
  · have hrate : ((ENNReal.conjExponent p)⁻¹).toReal *
        polynomialGrowthRate (Multiplicative ℤ) < s := by
      rwa [polynomialGrowthRate_multiplicative_int, mul_one]
    exact isAdmissibleWeight_polynomialWeight hasPolynomialGrowth_multiplicative_int hp hr hrate

/-- Joint counterexample at $1 < p \le \infty$ and $0 \le s \le (p')^{-1}$: `Multiplicative ℤ`
satisfies all standing hypotheses of Theorem `\label{poly}` yet `polynomialWeight s` is not
$(p, r)$-admissible. -/
theorem counterexample_polynomialWeight_multiplicative_int_of_le
    {p r : ℝ≥0∞} {s : ℝ} (hp : 1 < p) (hr : 1 ≤ r) (hs0 : 0 ≤ s)
    (hs : s ≤ ((ENNReal.conjExponent p)⁻¹).toReal) :
    Countable (Multiplicative ℤ) ∧ DiscreteTopology (Multiplicative ℤ) ∧
      IsIsometricSMul (Multiplicative ℤ) (Multiplicative ℤ) ∧ 1 ≤ r ∧
      HasPolynomialGrowth (Multiplicative ℤ) ∧
      IsKernelWeight (polynomialWeight (X := Multiplicative ℤ) s) ∧
      IsLeftInvariant (polynomialWeight (X := Multiplicative ℤ) s) ∧
      ¬ IsAdmissibleWeight p r (polynomialWeight (X := Multiplicative ℤ) s) :=
  ⟨hasPolynomialGrowth_multiplicative_int.countable,
    hasPolynomialGrowth_multiplicative_int.discreteTopology,
    inferInstance, hr, hasPolynomialGrowth_multiplicative_int,
    isKernelWeight_polynomialWeight hs0, isLeftInvariant_polynomialWeight s,
    not_isAdmissibleWeight_polynomialWeight_multiplicative_int_of_le hp hs⟩

/-- Joint counterexample at the $p = 1$, $s = 0$ endpoint: `Multiplicative ℤ` satisfies all
standing hypotheses of Theorem `\label{poly}` yet `polynomialWeight 0` is not
$(1, r)$-admissible. -/
theorem counterexample_polynomialWeight_zero_multiplicative_int
    {r : ℝ≥0∞} (hr : 1 ≤ r) :
    Countable (Multiplicative ℤ) ∧ DiscreteTopology (Multiplicative ℤ) ∧
      IsIsometricSMul (Multiplicative ℤ) (Multiplicative ℤ) ∧ 1 ≤ r ∧
      HasPolynomialGrowth (Multiplicative ℤ) ∧
      IsKernelWeight (polynomialWeight (X := Multiplicative ℤ) 0) ∧
      IsLeftInvariant (polynomialWeight (X := Multiplicative ℤ) 0) ∧
      ¬ IsAdmissibleWeight 1 r (polynomialWeight (X := Multiplicative ℤ) 0) :=
  ⟨hasPolynomialGrowth_multiplicative_int.countable,
    hasPolynomialGrowth_multiplicative_int.discreteTopology,
    inferInstance, hr, hasPolynomialGrowth_multiplicative_int,
    isKernelWeight_polynomialWeight le_rfl, isLeftInvariant_polynomialWeight 0,
    not_isAdmissibleWeight_polynomialWeight_zero_multiplicative_int r⟩

/-- Concrete positive benchmark on `Multiplicative ℤ`: `polynomialWeight 1` is $(2, 2)$-admissible
since $(2')^{-1} = 1/2 < 1$. -/
theorem isAdmissibleWeight_polynomialWeight_one_multiplicative_int :
    IsAdmissibleWeight 2 2 (polynomialWeight (X := Multiplicative ℤ) 1) := by
  refine (isAdmissibleWeight_polynomialWeight_multiplicative_int_iff
    (by norm_num) (by norm_num) zero_le_one).mpr ?_
  rw [inv_conjExponent_two_toReal]
  norm_num

/-- Concrete threshold counterexample on `Multiplicative ℤ`: `polynomialWeight (1 / 2)` is not
$(2, 2)$-admissible since $(2')^{-1} = 1/2$. -/
theorem not_isAdmissibleWeight_polynomialWeight_half_multiplicative_int :
    ¬ IsAdmissibleWeight 2 2 (polynomialWeight (X := Multiplicative ℤ) (1 / 2)) :=
  not_isAdmissibleWeight_polynomialWeight_multiplicative_int_of_le (by norm_num)
    (by rw [inv_conjExponent_two_toReal])

/-- Explicit refutation of the unguarded statement of Theorem `\label{poly}` (`main.tex`
lines 133–137): omitting the exponent threshold $s > (p')^{-1} d(G, \rho_l)$ fails on
`Multiplicative ℤ` at $p = r = 2$ and $s = 1/2$. -/
theorem not_forall_isAdmissibleWeight_polynomialWeight_of_nonneg :
    ¬ (∀ (G : Type) [Group G] [Countable G] [MetricSpace G] [DiscreteTopology G]
      [IsIsometricSMul G G], HasPolynomialGrowth G → ∀ (p r : ℝ≥0∞), 1 ≤ p → 1 ≤ r →
      ∀ s : ℝ, 0 ≤ s → IsAdmissibleWeight p r (polynomialWeight (X := G) s)) := by
  intro hall
  have _ : Countable (Multiplicative ℤ) := hasPolynomialGrowth_multiplicative_int.countable
  have hbad := @hall (Multiplicative ℤ) _ _ _
    hasPolynomialGrowth_multiplicative_int.discreteTopology inferInstance
    hasPolynomialGrowth_multiplicative_int 2 2 (by norm_num) (by norm_num) (1 / 2) (by norm_num)
  exact not_isAdmissibleWeight_polynomialWeight_half_multiplicative_int hbad

end MultiplicativeIntSharpness

/-! ### Non-Abelian Heisenberg Witnesses -/

section HeisenbergWitnesses

/-- Non-abelian benchmark on `HeisenbergWordGroup`: since $d(\mathrm{Heis}(\mathbb{Z})) = 4$,
`polynomialWeight s` is left-invariant and $(p, r)$-admissible whenever $4 (p')^{-1} < s$. -/
theorem isAdmissibleWeight_polynomialWeight_heisenbergWordGroup
    {p r : ℝ≥0∞} {s : ℝ} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hs : 4 * ((ENNReal.conjExponent p)⁻¹).toReal < s) :
    (∃ g h : HeisenbergWordGroup, g.toGroup * h.toGroup ≠ h.toGroup * g.toGroup) ∧
      HasPolynomialGrowth HeisenbergWordGroup ∧
      IsLeftInvariant (fun x y : TauCeti.HeisenbergGroup ℤ ↦
        polynomialWeight (X := HeisenbergWordGroup) s (.ofGroup x) (.ofGroup y)) ∧
      IsAdmissibleWeight p r (polynomialWeight (X := HeisenbergWordGroup) s) := by
  have hrate : ((ENNReal.conjExponent p)⁻¹).toReal *
      polynomialGrowthRate HeisenbergWordGroup < s := by
    rw [polynomialGrowthRate_heisenbergWordGroup, mul_comm]
    exact hs
  obtain ⟨_, hinv, hadm⟩ := isAdmissibleWeight_polynomialWeight_withWordDist
    (TauCeti.HeisenbergGroup.stdGenFinset : Set (TauCeti.HeisenbergGroup ℤ))
    hasPolynomialGrowth_heisenbergWordGroup hp hr hrate
  exact ⟨heisenbergWordGroup_nonabelian, hasPolynomialGrowth_heisenbergWordGroup, hinv, hadm⟩

/-- Concrete non-abelian witness on `HeisenbergWordGroup`: `polynomialWeight 3` is
$(2, 2)$-admissible since $4 \cdot (2')^{-1} = 2 < 3$. -/
theorem isAdmissibleWeight_polynomialWeight_three_heisenbergWordGroup :
    IsAdmissibleWeight 2 2 (polynomialWeight (X := HeisenbergWordGroup) 3) := by
  refine (isAdmissibleWeight_polynomialWeight_heisenbergWordGroup
    (by norm_num) (by norm_num) ?_).2.2.2
  rw [inv_conjExponent_two_toReal]
  norm_num

/-- Full intended-domain witness on `TauCeti.HeisenbergGroup ℤ` equipped with the `GroupNorm`
metric `l.toNormedGroup` induced by `wordLengthGroupNorm`: countable, discrete, left-isometric,
non-abelian, polynomial growth with minimal rate $4$, and `polynomialWeight s` is a
left-invariant $(p, r)$-admissible kernel weight for all $4 (p')^{-1} < s$. -/
theorem isAdmissibleWeight_polynomialWeight_heisenberg_groupNorm
    {p r : ℝ≥0∞} {s : ℝ} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hs : 4 * ((ENNReal.conjExponent p)⁻¹).toReal < s) :
    let l := wordLengthGroupNorm (G := TauCeti.HeisenbergGroup ℤ)
      TauCeti.HeisenbergGroup.stdGenFinset TauCeti.HeisenbergGroup.closure_stdGenFinset_eq_top
    let _ : NormedGroup (TauCeti.HeisenbergGroup ℤ) := l.toNormedGroup
    Countable (TauCeti.HeisenbergGroup ℤ) ∧
      DiscreteTopology (TauCeti.HeisenbergGroup ℤ) ∧
      IsIsometricSMul (TauCeti.HeisenbergGroup ℤ) (TauCeti.HeisenbergGroup ℤ) ∧
      (∃ g h : TauCeti.HeisenbergGroup ℤ, g * h ≠ h * g) ∧
      HasPolynomialGrowth (TauCeti.HeisenbergGroup ℤ) ∧
      polynomialGrowthRate (TauCeti.HeisenbergGroup ℤ) = 4 ∧
      IsKernelWeight (polynomialWeight (X := TauCeti.HeisenbergGroup ℤ) s) ∧
      IsLeftInvariant (polynomialWeight (X := TauCeti.HeisenbergGroup ℤ) s) ∧
      IsAdmissibleWeight p r (polynomialWeight (X := TauCeti.HeisenbergGroup ℤ) s) := by
  intro l _
  let e : TauCeti.HeisenbergGroup ℤ ≃ᵢ HeisenbergWordGroup :=
    normedGroupWordLengthEquiv
      (TauCeti.HeisenbergGroup.stdGenFinset : Set (TauCeti.HeisenbergGroup ℤ))
  have hpoly : HasPolynomialGrowth (TauCeti.HeisenbergGroup ℤ) :=
    IsometryEquiv.hasPolynomialGrowth e.symm hasPolynomialGrowth_heisenbergWordGroup
  have hrate : polynomialGrowthRate (TauCeti.HeisenbergGroup ℤ) = 4 :=
    (IsometryEquiv.polynomialGrowthRate_eq e).trans polynomialGrowthRate_heisenbergWordGroup
  have hs' : ((ENNReal.conjExponent p)⁻¹).toReal *
      polynomialGrowthRate (TauCeti.HeisenbergGroup ℤ) < s := by
    rw [hrate, mul_comm]; exact hs
  obtain ⟨hkw, hinv, hadm⟩ := isAdmissibleWeight_polynomialWeight_groupNorm l hpoly hp hr hs'
  exact ⟨hpoly.countable, discreteTopology_wordLengthGroupNorm _ _,
    isIsometricSMul_of_groupNorm l, heisenbergGroup_int_nonabelian,
    hpoly, hrate, hkw, hinv, hadm⟩

/-- Concrete witness instantiating `isAdmissibleWeight_polynomialWeight_of_fg_isNilpotent` on the
finitely generated non-abelian nilpotent group `TauCeti.HeisenbergGroup ℤ`. -/
theorem isAdmissibleWeight_polynomialWeight_heisenberg_fg_isNilpotent :
    IsAdmissibleWeight 2 2 (polynomialWeight (X := HeisenbergWordGroup) 3) := by
  have hrate : ((ENNReal.conjExponent (2 : ℝ≥0∞))⁻¹).toReal *
      polynomialGrowthRate
        (Group.WithWordDist (TauCeti.HeisenbergGroup.stdGenFinset :
          Set (TauCeti.HeisenbergGroup ℤ))) < 3 := by
    change ((ENNReal.conjExponent (2 : ℝ≥0∞))⁻¹).toReal *
      polynomialGrowthRate HeisenbergWordGroup < 3
    rw [polynomialGrowthRate_heisenbergWordGroup, inv_conjExponent_two_toReal]
    norm_num
  exact (isAdmissibleWeight_polynomialWeight_of_fg_isNilpotent
    TauCeti.HeisenbergGroup.stdGenFinset (by norm_num) (by norm_num) hrate).2.2

/-- Concrete finite-space witness instantiating `isAdmissibleWeight_polynomialWeight_of_finite` at
the boundary exponent $s = 0$ on `Unit`. -/
theorem isAdmissibleWeight_polynomialWeight_unit_zero :
    IsAdmissibleWeight 1 1 (polynomialWeight (X := Unit) 0) :=
  isAdmissibleWeight_polynomialWeight_of_finite le_rfl le_rfl le_rfl

end HeisenbergWitnesses

end Papers.arxiv_2506_18908

end
