module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nges Brian Njungle, Michel A. Kinsy,
   "Activate Me!: Designing Efficient Activation Functions for Privacy-Preserving Machine
   Learning with Fully Homomorphic Encryption", arXiv:2508.11575,
   https://arxiv.org/abs/2508.11575. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Papers.arxiv_2508_11575.Defs
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Papers.arxiv_2508_11575.Activations
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Measure
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Parseval

/-!
# Chebyshev Polynomial Approximation of ReLU and Formalization Repairs

Formalizes Section 4.2.1 (`main.tex:245-295`) of Njungle and Kinsy (`arXiv:2508.11575`):
Chebyshev polynomials of the first kind (Equations (4)–(6)), orthogonality on `[-1, 1]`,
refutation and sharp repair of Equation (7) (`eq:cheroots`), refutation and sharp repair of
Algorithm 2 line 4 scaling (`alg:secure_relu`, Equation (8)), and an explicit uniform `O(1 / D)`
Chebyshev polynomial approximation theorem for ReLU on `[-β, β]` using
`TauCeti.hasSum_chebyshevT_expansion`.

## Main results

* `chebyshevT_zero_eval`, `chebyshevT_one_eval`, `chebyshevT_recurrence_eval`,
  `chebyshevT_orthogonal`: Equations (4)–(6) and Chebyshev orthogonality on `[-1, 1]`.
* `chebyshev_eq7_not_root`, `chebyshev_eq7_isExtrOn`, `chebyshev_eq7_counterexample`:
  refutes literal Equation (7) (`cos(k π / n)` are extrema with value `(-1)^k ≠ 0`, not roots).
* `eval_chebyshevT_root`, `chebyshevRoot_mem_Ioo`, `chebyshevRoot_strictAntiOn`,
  `roots_chebyshevT_eq_image`, `card_roots_chebyshevT`: sharp repair showing
  `cos((2k + 1) π / (2n))` (`0 ≤ k < n`) are all `n` distinct simple roots of `T_n` in `(-1, 1)`.
* `algo2LiteralExact_ne_relu`, `algo2Literal_counterexample`, `algo2RepairedExact_eq_relu`,
  `scaledReluTarget_scaleInput`: refutes literal Algorithm 2 line 4 (`v ← β * x`) and verifies
  the Equation (8) repair (`v ← (1 / β) * x`).
* `abs_eval_chebyshevReluPoly_sub_relu_le`, `abs_eval_scaledChebyshevReluPoly_sub_relu_le`,
  `chebyshevRelu_uniform_approx`, `abs_eval_scaledChebyshevReluPoly_50_le`: explicit uniform
  error bound `β / (π * (2 * (D / 2) + 1))` and concrete bound at `D = 50`.
-/

public section

namespace Papers.arxiv_2508_11575

open Filter MeasureTheory Polynomial Polynomial.Chebyshev

/-! ### Equations (4)–(6): Chebyshev Polynomials and Orthogonality -/

/-- Equation (4) (`main.tex:250`): `T_0(x) = 1`. -/
theorem chebyshevT_zero_eval (x : ℝ) : (T ℝ 0).eval x = 1 := by
  simp [T_zero]

/-- Equation (5) (`main.tex:251`): `T_1(x) = x`. -/
theorem chebyshevT_one_eval (x : ℝ) : (T ℝ 1).eval x = x := by
  simp [T_one]

/-- Equation (6) (`main.tex:252`): `T_n(x) = 2x T_{n-1}(x) - T_{n-2}(x)` for `n ≥ 2`. -/
theorem chebyshevT_recurrence_eval {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    (T ℝ n).eval x =
      2 * x * (T ℝ (n - 1 : ℕ)).eval x - (T ℝ (n - 2 : ℕ)).eval x := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
  have h1 : (k + 2 - 1 : ℕ) = k + 1 := by omega
  have h2 : (k + 2 - 2 : ℕ) = k := by omega
  rw [h1, h2]
  have hrec := T_add_two ℝ (k : ℤ)
  have hev := congrArg (fun p : Polynomial ℝ => p.eval x) hrec
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    at hev
  rw [Nat.cast_add, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  exact hev

/-- Orthogonality of Chebyshev polynomials `T_m` and `T_n` (`m ≠ n`) on `[-1, 1]` with respect
to the Chebyshev weight measure `Polynomial.Chebyshev.measureT` (`main.tex:248`). -/
theorem chebyshevT_orthogonal {m n : ℕ} (hmn : m ≠ n) :
    ∫ x, (T ℝ m).eval x * (T ℝ n).eval x ∂measureT = 0 :=
  integral_eval_T_real_mul_eval_T_real_measureT_of_ne hmn

/-! ### Equation (7) (`eq:cheroots`): Refutation and Sharp Repair -/

/-- Exact value `(T ℝ n).eval (cos (k * π / n)) = (-1)^k` at the points written in Equation (7)
(`main.tex:257`). -/
theorem eval_chebyshevT_extremum {n k : ℕ} (hn : n ≠ 0) :
    (T ℝ n).eval (chebyshevExtremum n k) = (-1 : ℝ) ^ k := by
  rw [chebyshevExtremum_eq, eval_T_real_cos_int_mul_pi_div hn]
  simp

/-- Refutation of literal Equation (7) (`main.tex:257`): for every `n ≥ 1` and every `k`,
`x_k = cos(k π / n)` is never a root of `T_n`. -/
theorem chebyshev_eq7_not_root {n k : ℕ} (hn : n ≠ 0) :
    (T ℝ n).eval (chebyshevExtremum n k) ≠ 0 := by
  rw [eval_chebyshevT_extremum hn]
  exact pow_ne_zero k (by norm_num)

/-- The points `cos(k π / n)` (`0 ≤ k ≤ n`) written in Equation (7) are extrema of `T_n` on
`[-1, 1]`, not roots (`main.tex:257`). -/
theorem chebyshev_eq7_isExtrOn {n k : ℕ} (hk : k ≤ n) :
    IsExtrOn (T ℝ n).eval (Set.Icc (-1) 1) (chebyshevExtremum n k) := by
  rw [chebyshevExtremum_eq]
  exact isExtrOn_T_real hk

/-- Concrete counterexample to literal Equation (7) (`main.tex:257`) at `n = 1, k = 0`:
`T_1(cos(0 · π / 1)) = 1 ≠ 0`. -/
theorem chebyshev_eq7_counterexample :
    (T ℝ 1).eval (chebyshevExtremum 1 0) = 1 ∧ (T ℝ 1).eval (chebyshevExtremum 1 0) ≠ 0 := by
  have h : (T ℝ 1).eval (chebyshevExtremum 1 0) = 1 := by
    have h0 := eval_chebyshevT_extremum (n := 1) (k := 0) one_ne_zero
    simpa only [Nat.cast_one, pow_zero] using h0
  exact ⟨h, by rw [h]; norm_num⟩

/-- Sharp repair of Equation (7): every `chebyshevRoot n k = cos((2k + 1) π / (2n))` is a
root of `T_n` for `n ≠ 0`. -/
theorem eval_chebyshevT_root {n k : ℕ} (hn : n ≠ 0) :
    (T ℝ n).eval (chebyshevRoot n k) = 0 := by
  rw [chebyshevRoot_eq, T_real_cos, Real.cos_eq_zero_iff]
  refine ⟨k, ?_⟩
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  push_cast
  field_simp [hn']

/-- Every true Chebyshev root `chebyshevRoot n k` (`k < n`) lies strictly inside `(-1, 1)`. -/
theorem chebyshevRoot_mem_Ioo {n k : ℕ} (hk : k < n) :
    chebyshevRoot n k ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [chebyshevRoot_eq]
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
  have hpos : 0 < (2 * (k : ℝ) + 1) * Real.pi / (2 * n) := by positivity
  have hlt : (2 * (k : ℝ) + 1) * Real.pi / (2 * n) < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]
    have hk' : (2 * (k : ℝ) + 1) < 2 * n := by exact_mod_cast (by omega : 2 * k + 1 < 2 * n)
    nlinarith [Real.pi_pos]
  constructor
  · calc
      (-1 : ℝ) = Real.cos Real.pi := Real.cos_pi.symm
      _ < Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (2 * n)) :=
        Real.cos_lt_cos_of_nonneg_of_le_pi (le_of_lt hpos) le_rfl hlt
  · calc
      Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (2 * n)) < Real.cos 0 :=
        Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (le_of_lt hlt) hpos
      _ = 1 := Real.cos_zero

/-- Every true Chebyshev root `chebyshevRoot n k` (`k < n`) lies in `[-1, 1]`. -/
theorem chebyshevRoot_mem_Icc {n k : ℕ} (hk : k < n) :
    chebyshevRoot n k ∈ Set.Icc (-1 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (chebyshevRoot_mem_Ioo hk)

/-- The `n` true Chebyshev roots `chebyshevRoot n k` (`0 ≤ k < n`) are strictly decreasing
in `k`, hence pairwise distinct. -/
theorem chebyshevRoot_strictAntiOn (n : ℕ) :
    StrictAntiOn (chebyshevRoot n) {k : ℕ | k < n} := by
  intro i _ j hj hij
  have hj_lt : j < n := hj
  rw [chebyshevRoot_eq, chebyshevRoot_eq]
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hj_lt)
  have h0 : 0 ≤ (2 * (i : ℝ) + 1) * Real.pi / (2 * n) := by positivity
  have hpi : (2 * (j : ℝ) + 1) * Real.pi / (2 * n) ≤ Real.pi := by
    rw [div_le_iff₀ (by positivity)]
    have hj' : (2 * (j : ℝ) + 1) ≤ 2 * n := by exact_mod_cast (by omega : 2 * j + 1 ≤ 2 * n)
    nlinarith [Real.pi_pos]
  have hlt : (2 * (i : ℝ) + 1) * Real.pi / (2 * n) <
      (2 * (j : ℝ) + 1) * Real.pi / (2 * n) := by
    gcongr
  exact Real.cos_lt_cos_of_nonneg_of_le_pi h0 hpi hlt

/-- The complete multiset of real roots of `T_n` consists of the `n` true Chebyshev roots
`chebyshevRoot n k` for `0 ≤ k < n`. -/
theorem roots_chebyshevT_eq_image (n : ℕ) :
    (T ℝ n).roots = ((Finset.range n).image (chebyshevRoot n)).val := by
  have hfun : chebyshevRoot n = fun k : ℕ => Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (2 * n)) :=
    funext (chebyshevRoot_eq n)
  rw [hfun]
  exact roots_T_real n

/-- `T_n` has exactly `n` real roots (counting multiplicity; each is simple) (`main.tex:255`). -/
theorem card_roots_chebyshevT (n : ℕ) : (T ℝ n).roots.card = n := by
  rw [roots_chebyshevT_eq_image, Finset.card_val, Finset.card_image_of_injOn, Finset.card_range]
  exact (chebyshevRoot_strictAntiOn n).injOn.mono (fun k hk => Finset.mem_range.mp hk)

/-- Every real root of `T_n` lies in `[-1, 1]` (`main.tex:255`). -/
theorem mem_Icc_of_isRoot_chebyshevT {n : ℕ} {x : ℝ} (hx : (T ℝ n).IsRoot x) :
    x ∈ Set.Icc (-1 : ℝ) 1 := by
  have hmem : x ∈ (T ℝ n).roots := (Polynomial.mem_roots (T_ne_zero ℝ n)).mpr hx
  rw [roots_chebyshevT_eq_image, Finset.mem_val, Finset.mem_image] at hmem
  rcases hmem with ⟨k, hk, rfl⟩
  exact chebyshevRoot_mem_Icc (Finset.mem_range.mp hk)

/-! ### Equation (8) (`eq:scale_relu`) & Algorithm 2 (`alg:secure_relu`): Refutation and Repair -/

/-- Equation (8) (`main.tex:265`): normalizing by `1 / β` maps `[-β, β]` into `[-1, 1]`. -/
theorem scaleInput_mem_Icc {β x : ℝ} (hβ : 0 < β) (hx : |x| ≤ β) :
    scaleInput β x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [scaleInput_eq, one_div_mul_eq_div, Set.mem_Icc]
  have habs := abs_le.mp hx
  constructor
  · rw [le_div_iff₀ hβ]
    linarith
  · rw [div_le_iff₀ hβ]
    linarith

/-- Scaling recovery: for every `β > 0` and `x ∈ ℝ`, evaluating the Algorithm 2 target
`f(z) = β · ReLU(z)` on `x_s = (1 / β) · x` recovers `ReLU(x)` exactly (`main.tex:265-285`). -/
theorem scaledReluTarget_scaleInput {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    scaledReluTarget β (scaleInput β x) = relu x := by
  rw [scaledReluTarget_eq_mul_relu, scaleInput_eq, relu_mul_of_nonneg (by positivity)]
  have hne : β ≠ 0 := ne_of_gt hβ
  field_simp [hne]

/-- Literal Algorithm 2 line 4 (`main.tex:282`, multiplying by `β` instead of `1 / β` when
`β > 1`) computes `β^2 · ReLU(x)` rather than `ReLU(x)`. -/
theorem algo2LiteralExact_of_one_lt {β x : ℝ} (hβ : 1 < β) :
    algo2LiteralExact β x = β ^ 2 * relu x := by
  rw [algo2LiteralExact_eq, ite_eq_left hβ, scaledReluTarget_eq_mul_relu,
    relu_mul_of_nonneg (by linarith)]
  ring

/-- Refutation of literal Algorithm 2 line 4 (`main.tex:282`): for every `β > 1` and `x > 0`,
`algo2LiteralExact β x ≠ relu x`. -/
theorem algo2LiteralExact_ne_relu {β x : ℝ} (hβ : 1 < β) (hx : 0 < x) :
    algo2LiteralExact β x ≠ relu x := by
  rw [algo2LiteralExact_of_one_lt hβ, relu_eq_self_of_nonneg (le_of_lt hx)]
  have hsq : 1 < β ^ 2 := by nlinarith
  nlinarith

/-- Concrete counterexample to literal Algorithm 2 line 4 (`main.tex:282`) at `β = 2, x = 1`:
literal Algorithm 2 produces `4` instead of `ReLU(1) = 1`, and maps `v = 2 ∉ [-1, 1]`. -/
theorem algo2Literal_counterexample :
    algo2LiteralExact 2 1 = 4 ∧ relu 1 = 1 ∧ algo2LiteralExact 2 1 ≠ relu 1 ∧
      (2 : ℝ) * 1 ∉ Set.Icc (-1 : ℝ) 1 := by
  have h1 : algo2LiteralExact 2 1 = 4 := by
    rw [algo2LiteralExact_of_one_lt (by norm_num : (1 : ℝ) < 2),
      relu_eq_self_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num
  have h2 : relu 1 = 1 := relu_eq_self_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)
  refine ⟨h1, h2, by rw [h1, h2]; norm_num, ?_⟩
  simp only [Set.mem_Icc]
  norm_num

/-- Sharp repair of Algorithm 2 (`main.tex:265, 281-285`): replacing `β * x` with
`scaleInput β x = (1 / β) * x` recovers `relu x` for every `β ≥ 1` and `x ∈ ℝ`. -/
theorem algo2RepairedExact_eq_relu {β : ℝ} (hβ : 1 ≤ β) (x : ℝ) :
    algo2RepairedExact β x = relu x := by
  rw [algo2RepairedExact_eq]
  by_cases hgt : 1 < β
  · rw [ite_eq_left hgt]
    exact scaledReluTarget_scaleInput (by linarith) x
  · have heq : β = 1 := le_antisymm (le_of_not_gt hgt) hβ
    rw [ite_eq_right hgt, heq, scaledReluTarget_eq_mul_relu, one_mul]

/-- The repaired Algorithm 2 scaled input lies in `[-1, 1]` whenever `β ≥ 1` and `|x| ≤ β`. -/
theorem algo2Repaired_arg_mem_Icc {β x : ℝ} (hβ : 1 ≤ β) (hx : |x| ≤ β) :
    (if 1 < β then scaleInput β x else x) ∈ Set.Icc (-1 : ℝ) 1 := by
  by_cases hgt : 1 < β
  · rw [ite_eq_left hgt]
    exact scaleInput_mem_Icc (by linarith) hx
  · have heq : β = 1 := le_antisymm (le_of_not_gt hgt) hβ
    rw [ite_eq_right hgt, Set.mem_Icc]
    exact abs_le.mp (heq ▸ hx)

/-! ### Explicit Chebyshev Polynomial Approximation of ReLU and Uniform Convergence -/

/-- The degree of `chebyshevReluPoly D` is at most `D`. -/
theorem natDegree_chebyshevReluPoly_le (D : ℕ) : (chebyshevReluPoly D).natDegree ≤ D := by
  by_cases hD : D = 0
  · subst hD
    simp [chebyshevReluPoly_zero]
  · rw [chebyshevReluPoly_of_ne_zero hD]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · simp
      · refine (Polynomial.natDegree_mul_le).trans ?_
        simp only [Polynomial.natDegree_C, zero_add, natDegree_T, Int.natAbs_one]
        omega
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
      refine (Polynomial.natDegree_mul_le).trans ?_
      simp only [Polynomial.natDegree_C, zero_add, natDegree_T, Int.natAbs_natCast]
      have hk' := (Finset.mem_Icc.mp hk).2
      omega

/-- The degree of `scaledChebyshevReluPoly β D` is at most `D`. -/
theorem natDegree_scaledChebyshevReluPoly_le (β : ℝ) (D : ℕ) :
    (scaledChebyshevReluPoly β D).natDegree ≤ D := by
  rw [scaledChebyshevReluPoly_eq]
  exact (Polynomial.natDegree_mul_le).trans
    (by simpa [Polynomial.natDegree_C] using natDegree_chebyshevReluPoly_le D)

/-- Partial-fraction identity for the telescoping Chebyshev-ReLU coefficient denominators. -/
private lemma inv_four_sq_sub_one (k : ℕ) (hk : 1 ≤ k) :
    (1 : ℝ) / (4 * (k : ℝ) ^ 2 - 1) =
      (1 / 2 : ℝ) * (1 / (2 * (k : ℝ) - 1) - 1 / (2 * (k : ℝ) + 1)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (2 * (k : ℝ) - 1) ≠ 0 := by linarith
  have h2 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have hprod : 4 * (k : ℝ) ^ 2 - 1 = (2 * (k : ℝ) - 1) * (2 * (k : ℝ) + 1) := by ring
  rw [hprod]
  field_simp [h1, h2]
  ring

/-- Finite telescoping sum of `1 / (4k^2 - 1)` from `k = N + 1` to `N + m`. -/
private lemma sum_inv_four_sq_sub_one (N m : ℕ) :
    ∑ j ∈ Finset.range m, (1 : ℝ) / (4 * ((N + 1 + j : ℕ) : ℝ) ^ 2 - 1) =
      (1 / 2 : ℝ) * (1 / (2 * (N : ℝ) + 1) - 1 / (2 * ((N + m : ℕ) : ℝ) + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, inv_four_sq_sub_one (N + 1 + m) (by omega)]
    push_cast
    ring

/-- Exact infinite tail sum `∑' j, 1 / (4 * (N + 1 + j)^2 - 1) = 1 / (2 * (2N + 1))`. -/
private lemma hasSum_tail_inv_four_sq_sub_one (N : ℕ) :
    HasSum (fun j : ℕ => (1 : ℝ) / (4 * ((N + 1 + j : ℕ) : ℝ) ^ 2 - 1))
      (1 / (2 * (2 * (N : ℝ) + 1))) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · simp_rw [sum_inv_four_sq_sub_one]
    have h0 : Tendsto (fun m : ℕ => (1 : ℝ) / (2 * ((N + m : ℕ) : ℝ) + 1)) atTop (nhds 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      refine tendsto_atTop_add_const_right atTop 1 ?_
      refine Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) ?_
      have hadd : Tendsto (fun m : ℕ => N + m) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm => by omega⟩
      exact tendsto_natCast_atTop_atTop.comp hadd
    have hlim : Tendsto
        (fun m : ℕ => (1 / 2 : ℝ) * (1 / (2 * (N : ℝ) + 1) -
          1 / (2 * ((N + m : ℕ) : ℝ) + 1)))
        atTop (nhds ((1 / 2 : ℝ) * (1 / (2 * (N : ℝ) + 1) - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub h0)
    have heq : (1 / 2 : ℝ) * (1 / (2 * (N : ℝ) + 1) - 0) = 1 / (2 * (2 * (N : ℝ) + 1)) := by
      have hne : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hne]
      ring
    rwa [heq] at hlim
  · intro j
    have hge : (1 : ℝ) ≤ (N + 1 + j : ℕ) := by exact_mod_cast (by omega : 1 ≤ N + 1 + j)
    have hpos : (0 : ℝ) < 4 * ((N + 1 + j : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
    exact div_nonneg zero_le_one (le_of_lt hpos)

/-- Exact integral
`∫ θ in 0..π, |cos θ| * cos(n θ) = (1 + (-1)^n) * ∫ θ in 0..π/2, cos θ * cos(n θ)`. -/
private lemma integral_abs_cos_mul_cos_eq (n : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, |Real.cos θ| * Real.cos (n * θ) =
      (1 + (-1 : ℝ) ^ n) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ * Real.cos (n * θ) := by
  have hcont : Continuous (fun θ : ℝ => |Real.cos θ| * Real.cos (n * θ)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 (Real.pi / 2))
    (hcont.intervalIntegrable (Real.pi / 2) Real.pi)]
  have hleft : ∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ| * Real.cos (n * θ) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ * Real.cos (n * θ) := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
    rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)]
  have hright : ∫ θ in (Real.pi / 2)..Real.pi, |Real.cos θ| * Real.cos (n * θ) =
      (-1 : ℝ) ^ n * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ * Real.cos (n * θ) := by
    have hneg : ∫ θ in (Real.pi / 2)..Real.pi, |Real.cos θ| * Real.cos (n * θ) =
        ∫ θ in (Real.pi / 2)..Real.pi, (-Real.cos θ) * Real.cos (n * θ) := by
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : Real.pi / 2 ≤ Real.pi)] at hθ
      have hcos : Real.cos θ ≤ 0 := by
        have hsub : Real.pi - θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [hθ.2, Real.pi_pos], by linarith [hθ.1]⟩
        have := Real.cos_nonneg_of_mem_Icc hsub
        rw [Real.cos_pi_sub] at this
        linarith
      rw [abs_of_nonpos hcos]
    rw [hneg]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ => (-Real.cos u) * Real.cos (n * u)) Real.pi (a := 0) (b := Real.pi / 2)
    have hsub1 : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    have hsub2 : Real.pi - 0 = Real.pi := sub_zero _
    rw [hsub1, hsub2] at hcomp
    rw [← hcomp]
    have htrig : ∀ θ : ℝ,
        (-Real.cos (Real.pi - θ)) * Real.cos (n * (Real.pi - θ)) =
          (-1 : ℝ) ^ n * (Real.cos θ * Real.cos (n * θ)) := by
      intro θ
      rw [Real.cos_pi_sub, neg_neg]
      have harg : (n : ℝ) * (Real.pi - θ) = (n : ℝ) * Real.pi - (n : ℝ) * θ := by ring
      rw [harg, Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
      ring
    simp_rw [htrig]
    rw [intervalIntegral.integral_const_mul]
  rw [hleft, hright]
  ring

/-- Chebyshev integral of `|x| * T_0(x)` against `measureT` equals `2`. -/
private lemma integral_abs_mul_eval_T_measureT_zero :
    ∫ x, |x| * (T ℝ 0).eval x ∂measureT = 2 := by
  rw [integral_measureT_eq_integral_cos]
  simp_rw [T_real_cos, Int.cast_zero, zero_mul, Real.cos_zero]
  have h := integral_abs_cos_mul_cos_eq 0
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, pow_zero, mul_one] at h
  rw [show (∫ θ in (0 : ℝ)..Real.pi, |Real.cos θ| * 1) =
      ∫ θ in (0 : ℝ)..Real.pi, |Real.cos θ| by simp]
  rw [show (∫ θ in (0 : ℝ)..Real.pi, |Real.cos θ|) =
      (1 + 1) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ by simpa using h]
  rw [integral_cos, Real.sin_pi_div_two, Real.sin_zero]
  ring

/-- Chebyshev integral of `|x| * T_{2k + 1}(x)` against `measureT` vanishes by parity. -/
private lemma integral_abs_mul_eval_T_measureT_odd (k : ℕ) :
    ∫ x, |x| * (T ℝ (2 * k + 1 : ℕ)).eval x ∂measureT = 0 := by
  rw [integral_measureT_eq_integral_cos]
  simp_rw [T_real_cos, Int.cast_natCast]
  rw [integral_abs_cos_mul_cos_eq (2 * k + 1)]
  have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
    rw [pow_succ, pow_mul]
    norm_num
  rw [hpow]
  ring

/-- Chebyshev integral of `|x| * T_{2k}(x)` (`k ≥ 1`) against `measureT`. -/
private lemma integral_abs_mul_eval_T_measureT_even (k : ℕ) (hk : 1 ≤ k) :
    ∫ x, |x| * (T ℝ (2 * k : ℕ)).eval x ∂measureT =
      2 * (-1 : ℝ) ^ (k + 1) / (4 * (k : ℝ) ^ 2 - 1) := by
  rw [integral_measureT_eq_integral_cos]
  simp_rw [T_real_cos, Int.cast_natCast]
  rw [integral_abs_cos_mul_cos_eq (2 * k)]
  have hpow : (-1 : ℝ) ^ (2 * k) = 1 := by
    rw [pow_mul]
    norm_num
  rw [hpow]
  have h1 : (1 + (1 : ℝ)) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
      Real.cos θ * Real.cos ((2 * k : ℕ) * θ) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (Real.cos ((2 * (k : ℝ) + 1) * θ) + Real.cos ((2 * (k : ℝ) - 1) * θ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hadd := Real.cos_add ((2 * (k : ℝ)) * θ) θ
    have hsub := Real.cos_sub ((2 * (k : ℝ)) * θ) θ
    push_cast
    have ha : (2 * (k : ℝ) + 1) * θ = 2 * (k : ℝ) * θ + θ := by ring
    have hb : (2 * (k : ℝ) - 1) * θ = 2 * (k : ℝ) * θ - θ := by ring
    rw [ha, hb, hadd, hsub]
    ring
  rw [h1]
  set a : ℝ := 2 * (k : ℝ) + 1
  set b : ℝ := 2 * (k : ℝ) - 1
  have ha0 : a ≠ 0 := by positivity
  have hb0 : b ≠ 0 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    dsimp [b]
    linarith
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun t : ℝ => Real.sin (a * t) / a + Real.sin (b * t) / b)
        (Real.cos (a * θ) + Real.cos (b * θ)) θ := by
    intro θ _
    have hd1 : HasDerivAt (fun t : ℝ => Real.sin (a * t) / a) (Real.cos (a * θ)) θ := by
      have hinner : HasDerivAt (fun t : ℝ => a * t) a θ := by
        simpa using (hasDerivAt_id θ).const_mul a
      have hsin : HasDerivAt (fun t : ℝ => Real.sin (a * t)) (Real.cos (a * θ) * a) θ :=
        (Real.hasDerivAt_sin (a * θ)).comp θ hinner
      simpa [mul_div_cancel_right₀ _ ha0] using hsin.div_const a
    have hd2 : HasDerivAt (fun t : ℝ => Real.sin (b * t) / b) (Real.cos (b * θ)) θ := by
      have hinner : HasDerivAt (fun t : ℝ => b * t) b θ := by
        simpa using (hasDerivAt_id θ).const_mul b
      have hsin : HasDerivAt (fun t : ℝ => Real.sin (b * t)) (Real.cos (b * θ) * b) θ :=
        (Real.hasDerivAt_sin (b * θ)).comp θ hinner
      simpa [mul_div_cancel_right₀ _ hb0] using hsin.div_const b
    exact hd1.add hd2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Continuous.add (Real.continuous_cos.comp (continuous_const.mul continuous_id))
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
  rw [hftc]
  simp only [mul_zero, Real.sin_zero, zero_div, add_zero, sub_zero]
  have hsin_a : Real.sin (a * (Real.pi / 2)) = (-1 : ℝ) ^ k := by
    have : a * (Real.pi / 2) = (k : ℝ) * Real.pi + Real.pi / 2 := by dsimp [a]; ring
    rw [this, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
  have hsin_b : Real.sin (b * (Real.pi / 2)) = (-1 : ℝ) ^ (k - 1) := by
    have hk' : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simp [Nat.cast_sub hk]
    have : b * (Real.pi / 2) = ((k - 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2 := by
      rw [hk']
      dsimp [b]
      ring
    rw [this, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
  rw [hsin_a, hsin_b]
  have hsign1 : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by rw [pow_succ]; ring
  have hsign2 : (-1 : ℝ) ^ (k - 1) = -((-1 : ℝ) ^ k) := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp [pow_succ]
  rw [hsign1, hsign2]
  have hprod : 4 * (k : ℝ) ^ 2 - 1 = a * b := by dsimp [a, b]; ring
  rw [hprod]
  field_simp [ha0, hb0]
  dsimp [a, b]
  ring

/-- The `j`-th term (`k = j + 1`) of the Chebyshev cosine series of `|x|` on `[-1, 1]`. -/
private noncomputable def absChebTerm (j : ℕ) (x : ℝ) : ℝ :=
  2 * chebyshevReluEvenCoeff (j + 1) * (T ℝ (2 * (j + 1) : ℕ)).eval x

/-- Pointwise bound `|absChebTerm j x| ≤ (4 / π) / (4 * (j + 1)^2 - 1)` for `x ∈ [-1, 1]`. -/
private lemma abs_absChebTerm_le (j : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |absChebTerm j x| ≤ (4 / Real.pi) * ((1 : ℝ) / (4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 1)) := by
  unfold absChebTerm
  rw [chebyshevReluEvenCoeff_eq]
  have hge : (1 : ℝ) ≤ (j + 1 : ℕ) := by exact_mod_cast (Nat.succ_pos j)
  have hden : 0 < 4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
  have hT : |(T ℝ (2 * (j + 1) : ℕ)).eval x| ≤ 1 :=
    abs_eval_T_real_le_one (2 * (j + 1) : ℕ) (abs_le.mpr hx)
  calc
    |2 * (2 * (-1 : ℝ) ^ (j + 1 + 1) / (Real.pi * (4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 1))) *
        (T ℝ (2 * (j + 1) : ℕ)).eval x|
      = (4 / (Real.pi * (4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 1))) *
          |(T ℝ (2 * (j + 1) : ℕ)).eval x| := by
        rw [abs_mul, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
          abs_of_pos (by positivity : (0 : ℝ) < 2),
          abs_of_pos (mul_pos Real.pi_pos hden)]
        ring
    _ ≤ (4 / (Real.pi * (4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 1))) * 1 := by
        gcongr
    _ = (4 / Real.pi) * ((1 : ℝ) / (4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 1)) := by
        have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        have hden' : (4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 1) ≠ 0 := ne_of_gt hden
        field_simp [hpi, hden']

/-- Coercion of a finite sum in `Lp ℝ 2 μ` agrees a.e. with the pointwise finite sum. -/
private lemma lp_coeFn_sum {ι : Type*} {μ : Measure ℝ} (s : Finset ι)
    (f : ι → Lp ℝ 2 μ) :
    ⇑(∑ i ∈ s, f i) =ᵐ[μ] fun y => ∑ i ∈ s, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with y hy
    simpa using hy
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with y hadd hih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, Pi.add_apply, hih]

/-- Summability of the Chebyshev-ReLU majorant sequence `(4 / π) / (4 * (j + 1)^2 - 1)`. -/
private lemma summable_absChebMajorant :
    Summable (fun j : ℕ => (4 / Real.pi) * ((1 : ℝ) / (4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 1))) := by
  have hbase := (hasSum_tail_inv_four_sq_sub_one 0).summable
  have hfun : (fun j : ℕ => (1 : ℝ) / (4 * ((0 + 1 + j : ℕ) : ℝ) ^ 2 - 1)) =
      (fun j : ℕ => (1 : ℝ) / (4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 1)) := by
    funext j
    have hidx : 0 + 1 + j = j + 1 := by omega
    rw [hidx]
  rw [hfun] at hbase
  exact hbase.mul_left (4 / Real.pi)

/-- Pointwise identity `|x| = 2 / π + ∑' j, absChebTerm j x` for every `x ∈ [-1, 1]`,
proved by combining `TauCeti.hasSum_chebyshevT_expansion` with uniform convergence. -/
private lemma abs_eq_chebyshev_tsum {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |x| = 2 / Real.pi + ∑' j : ℕ, absChebTerm j x := by
  set u : ℕ → ℝ := fun j => (4 / Real.pi) * ((1 : ℝ) / (4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 1))
  have hu_sum : Summable u := summable_absChebMajorant
  have hbound : ∀ j : ℕ, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ‖absChebTerm j y‖ ≤ u j := by
    intro j y hy
    rw [Real.norm_eq_abs]
    exact abs_absChebTerm_le j hy
  have hunif : TendstoUniformlyOn
      (fun N : ℕ => fun y : ℝ => ∑ j ∈ Finset.range N, absChebTerm j y)
      (fun y : ℝ => ∑' j : ℕ, absChebTerm j y) atTop (Set.Icc (-1 : ℝ) 1) :=
    tendstoUniformlyOn_tsum_nat hu_sum hbound
  set S : ℝ → ℝ := fun y => 2 / Real.pi + ∑' j : ℕ, absChebTerm j y
  set SN : ℕ → ℝ → ℝ := fun N y => 2 / Real.pi + ∑ j ∈ Finset.range N, absChebTerm j y
  have hterm_cont : ∀ j : ℕ, Continuous (absChebTerm j) := fun j =>
    continuous_const.mul (Polynomial.continuous (T ℝ (2 * (j + 1) : ℕ)))
  have hsum_cont : ∀ N : ℕ, Continuous (fun y : ℝ => ∑ j ∈ Finset.range N, absChebTerm j y) :=
    fun N => by fun_prop
  have hSN_cont : ∀ N : ℕ, Continuous (SN N) := fun N =>
    continuous_const.add (hsum_cont N)
  have hS_contOn : ContinuousOn S (Set.Icc (-1 : ℝ) 1) :=
    continuousOn_const.add (hunif.continuousOn (Frequently.of_forall fun N =>
      (hsum_cont N).continuousOn))
  -- Step 1: Identify `SN N` in `L²(measureT)` with the `(2 * N + 1)`-th partial sum of
  -- `TauCeti.hasSum_chebyshevT_expansion` applied to `|·|`.
  have habs_memLp : MemLp (fun y : ℝ => |y|) 2 measureT := by
    refine MemLp.of_bound (continuous_abs.aestronglyMeasurable) 1 ?_
    filter_upwards [TauCeti.ae_mem_Icc_measureT] with y hy
    simpa [Real.norm_eq_abs] using abs_le.mpr hy
  set absLp : Lp ℝ 2 measureT := habs_memLp.toLp (fun y : ℝ => |y|)
  have hLp_hasSum := TauCeti.hasSum_chebyshevT_expansion (𝕜 := ℝ) absLp
  have hLp_tendsto : Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.range (2 * N + 1),
        (∫ y : ℝ, TauCeti.normalizedChebyshevT n y * absLp y ∂measureT) •
          TauCeti.normalizedChebyshevTLp ℝ n)
      atTop (nhds absLp) := by
    have hnat := hLp_hasSum.tendsto_sum_nat
    have hsub : Tendsto (fun N : ℕ => 2 * N + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b, fun N hN => by omega⟩
    exact hnat.comp hsub
  have hcoeff_eq : ∀ n : ℕ,
      ∫ y : ℝ, TauCeti.normalizedChebyshevT n y * absLp y ∂measureT =
        (∫ y : ℝ, |y| * (T ℝ n).eval y ∂measureT) / Real.sqrt (TauCeti.chebyshevTNormSq n) := by
    intro n
    have hae : (fun y : ℝ => TauCeti.normalizedChebyshevT n y * absLp y) =ᵐ[measureT]
        (fun y : ℝ => (|y| * (T ℝ n).eval y) / Real.sqrt (TauCeti.chebyshevTNormSq n)) := by
      filter_upwards [habs_memLp.coeFn_toLp] with y hy
      rw [hy, TauCeti.normalizedChebyshevT_def]
      ring
    rw [integral_congr_ae hae, integral_div]
  have hSN_memLp : ∀ N : ℕ, MemLp (SN N) 2 measureT := fun N => by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hSN_cont N).continuousOn
    refine MemLp.of_bound (hSN_cont N).aestronglyMeasurable C ?_
    filter_upwards [TauCeti.ae_mem_Icc_measureT] with y hy
    exact hC y hy
  have hpt : ∀ (N : ℕ) (y : ℝ),
      SN N y = ∑ n ∈ Finset.range (2 * N + 1),
        (∫ z : ℝ, |z| * (T ℝ n).eval z ∂measureT) / TauCeti.chebyshevTNormSq n *
          (T ℝ n).eval y := by
    intro N y
    induction N with
    | zero =>
      have h0 : ∫ z : ℝ, |z| ∂measureT = 2 := by
        simpa only [T_zero, Polynomial.eval_one, mul_one] using
          integral_abs_mul_eval_T_measureT_zero
      simp only [SN, Finset.range_zero, Finset.sum_empty, add_zero, mul_zero, zero_add,
        Finset.range_one, Finset.sum_singleton, Nat.cast_zero, TauCeti.chebyshevTNormSq_zero,
        T_zero, Polynomial.eval_one, mul_one, h0]
    | succ M ih =>
      have hsplit : Finset.range (2 * (M + 1) + 1) =
          insert (2 * (M + 1)) (insert (2 * M + 1) (Finset.range (2 * M + 1))) := by
        rw [show 2 * (M + 1) + 1 = (2 * M + 1) + 2 by omega, Finset.range_add_one,
          Finset.range_add_one]
        rfl
      rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
      have hodd := integral_abs_mul_eval_T_measureT_odd M
      have heven := integral_abs_mul_eval_T_measureT_even (M + 1) (Nat.succ_pos M)
      rw [hodd, zero_div, zero_mul, zero_add, ← ih]
      simp only [SN, Finset.sum_range_succ]
      rw [heven, TauCeti.chebyshevTNormSq_of_ne_zero (by omega)]
      unfold absChebTerm
      rw [chebyshevReluEvenCoeff_eq]
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      have hge : (1 : ℝ) ≤ (M + 1 : ℕ) := by exact_mod_cast (Nat.succ_pos M)
      have hden : (4 * ((M + 1 : ℕ) : ℝ) ^ 2 - 1) ≠ 0 := by nlinarith
      field_simp [hpi, hden]
      ring
  have hSN_eq_sum : ∀ N : ℕ,
      (hSN_memLp N).toLp (SN N) =
        ∑ n ∈ Finset.range (2 * N + 1),
          (∫ y : ℝ, TauCeti.normalizedChebyshevT n y * absLp y ∂measureT) •
            TauCeti.normalizedChebyshevTLp ℝ n := by
    intro N
    apply Lp.ext
    have hcoe_sum :
        ⇑(∑ n ∈ Finset.range (2 * N + 1),
          (∫ y : ℝ, TauCeti.normalizedChebyshevT n y * absLp y ∂measureT) •
            TauCeti.normalizedChebyshevTLp ℝ n) =ᵐ[measureT]
        fun y : ℝ => ∑ n ∈ Finset.range (2 * N + 1),
          (∫ z : ℝ, TauCeti.normalizedChebyshevT n z * absLp z ∂measureT) *
            TauCeti.normalizedChebyshevT n y := by
      have h1 := lp_coeFn_sum (Finset.range (2 * N + 1))
        (fun n => (∫ z : ℝ, TauCeti.normalizedChebyshevT n z * absLp z ∂measureT) •
          TauCeti.normalizedChebyshevTLp ℝ n)
      have h2 : ∀ n ∈ Finset.range (2 * N + 1),
          ⇑((∫ z : ℝ, TauCeti.normalizedChebyshevT n z * absLp z ∂measureT) •
            TauCeti.normalizedChebyshevTLp ℝ n) =ᵐ[measureT]
          fun y : ℝ => (∫ z : ℝ, TauCeti.normalizedChebyshevT n z * absLp z ∂measureT) *
            TauCeti.normalizedChebyshevT n y := by
        intro n _
        filter_upwards [Lp.coeFn_smul
          (∫ z : ℝ, TauCeti.normalizedChebyshevT n z * absLp z ∂measureT)
          (TauCeti.normalizedChebyshevTLp ℝ n),
          TauCeti.coeFn_normalizedChebyshevTLp (𝕜 := ℝ) n] with y hy1 hy2
        rw [hy1, Pi.smul_apply, smul_eq_mul, hy2]
        simp only [Algebra.algebraMap_self, RingHom.id_apply]
      have h2_all : ∀ᵐ y ∂measureT, ∀ n ∈ Finset.range (2 * N + 1),
          ⇑((∫ z : ℝ, TauCeti.normalizedChebyshevT n z * absLp z ∂measureT) •
            TauCeti.normalizedChebyshevTLp ℝ n) y =
          (∫ z : ℝ, TauCeti.normalizedChebyshevT n z * absLp z ∂measureT) *
            TauCeti.normalizedChebyshevT n y :=
        (ae_ball_iff (Set.to_countable _)).mpr h2
      filter_upwards [h1, h2_all] with y hy1 hy2
      rw [hy1]
      exact Finset.sum_congr rfl fun n hn => hy2 n hn
    filter_upwards [(hSN_memLp N).coeFn_toLp, hcoe_sum] with y hy1 hy2
    rw [hy1, hy2, hpt N y]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hcoeff_eq n, TauCeti.normalizedChebyshevT_def]
    have hpos : 0 ≤ TauCeti.chebyshevTNormSq n := le_of_lt (TauCeti.chebyshevTNormSq_pos n)
    have hsq : Real.sqrt (TauCeti.chebyshevTNormSq n) *
        Real.sqrt (TauCeti.chebyshevTNormSq n) = TauCeti.chebyshevTNormSq n :=
      Real.mul_self_sqrt hpos
    calc
      ((∫ z : ℝ, |z| * (T ℝ n).eval z ∂measureT) / TauCeti.chebyshevTNormSq n) *
          (T ℝ n).eval y
        = ((∫ z : ℝ, |z| * (T ℝ n).eval z ∂measureT) * (T ℝ n).eval y) /
            (Real.sqrt (TauCeti.chebyshevTNormSq n) *
              Real.sqrt (TauCeti.chebyshevTNormSq n)) := by rw [hsq]; ring
      _ = ((∫ z : ℝ, |z| * (T ℝ n).eval z ∂measureT) /
            Real.sqrt (TauCeti.chebyshevTNormSq n)) *
            ((T ℝ n).eval y / Real.sqrt (TauCeti.chebyshevTNormSq n)) := by ring
  -- Step 2: Uniform convergence `SN N → S` on `[-1, 1]` implies `L²(measureT)` convergence.
  have hS_aestronglyMeas : AEStronglyMeasurable S measureT := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun N => (hSN_cont N).aestronglyMeasurable) ?_
    filter_upwards [TauCeti.ae_mem_Icc_measureT] with y hy
    exact tendsto_const_nhds.add (hunif.tendsto_at hy)
  have hS_memLp : MemLp S 2 measureT := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hS_contOn
    refine MemLp.of_bound hS_aestronglyMeas C ?_
    filter_upwards [TauCeti.ae_mem_Icc_measureT] with y hy
    exact hC y hy
  set SLp : Lp ℝ 2 measureT := hS_memLp.toLp S
  have hSN_tendsto_SLp : Tendsto (fun N : ℕ => (hSN_memLp N).toLp (SN N)) atTop (nhds SLp) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hM_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hδ : 0 < ε / (2 * Real.sqrt Real.pi) := by positivity
    rw [Metric.tendstoUniformlyOn_iff] at hunif
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hunif (ε / (2 * Real.sqrt Real.pi)) hδ)
    refine ⟨N₀, fun N hN => ?_⟩
    rw [dist_eq_norm, Lp.norm_def]
    have hsub_ae : (⇑((hSN_memLp N).toLp (SN N) - SLp)) =ᵐ[measureT]
        fun y : ℝ => SN N y - S y := by
      filter_upwards [Lp.coeFn_sub ((hSN_memLp N).toLp (SN N)) SLp,
        (hSN_memLp N).coeFn_toLp, hS_memLp.coeFn_toLp] with y hy1 hy2 hy3
      rw [hy1, Pi.sub_apply, hy2, hy3]
    have hbound_ae : ∀ᵐ y ∂measureT, ‖((hSN_memLp N).toLp (SN N) - SLp) y‖ ≤
        ε / (2 * Real.sqrt Real.pi) := by
      filter_upwards [hsub_ae, TauCeti.ae_mem_Icc_measureT] with y hy1 hy2
      rw [hy1]
      have hdist := hN₀ N hN y hy2
      rw [Real.dist_eq] at hdist
      have hdiff : SN N y - S y =
          (∑ j ∈ Finset.range N, absChebTerm j y) - (∑' j : ℕ, absChebTerm j y) := by
        dsimp [SN, S]
        ring
      rw [Real.norm_eq_abs, hdiff, abs_sub_comm]
      exact le_of_lt hdist
    have heLp := MeasureTheory.eLpNorm_le_of_ae_bound (p := 2)
      ((Lp.aestronglyMeasurable _)) hbound_ae
    rw [TauCeti.chebyshevMeasureT_univ] at heLp
    have htwo : (2 : ENNReal).toReal⁻¹ = (1 / 2 : ℝ) := by norm_num
    have hrpow : ENNReal.ofReal Real.pi ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt Real.pi) := by
      rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_pos Real.pi_pos]
    rw [htwo, hrpow, ← ENNReal.ofReal_mul (le_of_lt hM_pos)] at heLp
    have htoReal : (eLpNorm (⇑((hSN_memLp N).toLp (SN N) - SLp)) 2 measureT).toReal ≤
        Real.sqrt Real.pi * (ε / (2 * Real.sqrt Real.pi)) := by
      calc
        (eLpNorm (⇑((hSN_memLp N).toLp (SN N) - SLp)) 2 measureT).toReal
          ≤ (ENNReal.ofReal (Real.sqrt Real.pi * (ε / (2 * Real.sqrt Real.pi)))).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp
        _ = Real.sqrt Real.pi * (ε / (2 * Real.sqrt Real.pi)) :=
            ENNReal.toReal_ofReal (by positivity)
    have hsimp : Real.sqrt Real.pi * (ε / (2 * Real.sqrt Real.pi)) = ε / 2 := by
      field_simp [ne_of_gt hM_pos]
    linarith
  -- Step 3: Uniqueness of limits in `L²(measureT)` gives `S = |·|` a.e. on `Ioc (-1) 1`,
  -- hence everywhere on `[-1, 1]` by continuity.
  have hEqLp : SLp = absLp := by
    refine tendsto_nhds_unique hSN_tendsto_SLp ?_
    simpa only [hSN_eq_sum] using hLp_tendsto
  have hae_measureT : S =ᵐ[measureT] fun y : ℝ => |y| := by
    have hcoe : (⇑SLp : ℝ → ℝ) =ᵐ[measureT] (⇑absLp : ℝ → ℝ) := by rw [hEqLp]
    exact (hS_memLp.coeFn_toLp.symm.trans hcoe).trans habs_memLp.coeFn_toLp
  have hae_vol : S =ᵐ[volume.restrict (Set.Ioc (-1 : ℝ) 1)] fun y : ℝ => |y| :=
    TauCeti.volume_restrict_absolutelyContinuous_measureT hae_measureT
  by_contra hne
  have hdiff_cont : ContinuousOn (fun y : ℝ => |y| - S y) (Set.Icc (-1 : ℝ) 1) :=
    continuous_abs.continuousOn.sub hS_contOn
  have hpos : 0 < |(|x| - S x)| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hdiff_cont x hx (|(|x| - S x)| / 2)
    (half_pos hpos)
  set a : ℝ := max (-1 : ℝ) (x - δ)
  set b : ℝ := min (1 : ℝ) (x + δ)
  have hab : a < b := by
    simp only [a, b, max_lt_iff, lt_min_iff]
    exact ⟨⟨by norm_num, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
  have hsub_Ioc : Set.Ioo a b ⊆ Set.Ioc (-1 : ℝ) 1 := by
    intro y hy
    exact ⟨lt_of_le_of_lt (le_max_left _ _) hy.1, le_of_lt (lt_of_lt_of_le hy.2 (min_le_left _ _))⟩
  have hvol_pos : 0 < (volume.restrict (Set.Ioc (-1 : ℝ) 1)) (Set.Ioo a b) := by
    rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub_Ioc, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have hzero : (volume.restrict (Set.Ioc (-1 : ℝ) 1)) (Set.Ioo a b) = 0 := by
    refine measure_mono_null (fun y hy => ?_) hae_vol
    change S y ≠ |y|
    have hyIcc : y ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioc_subset_Icc_self (hsub_Ioc hy)
    have hdist : dist y x < δ := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor
      · linarith [hy.2, min_le_right (1 : ℝ) (x + δ)]
      · linarith [hy.1, le_max_right (-1 : ℝ) (x - δ)]
    have hclose := hball y hyIcc hdist
    rw [Real.dist_eq] at hclose
    intro heq
    rw [heq, sub_self, zero_sub, abs_neg] at hclose
    linarith
  exact (ne_of_gt hvol_pos) hzero

/-- Uniform Chebyshev polynomial approximation error bound for `relu` on `[-1, 1]`:
for every degree `D ≥ 1` and every `x ∈ [-1, 1]`,
`|(chebyshevReluPoly D).eval x - relu x| ≤ 1 / (π * (2 * (D / 2) + 1))`. -/
theorem abs_eval_chebyshevReluPoly_sub_relu_le {D : ℕ} (hD : 1 ≤ D)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(chebyshevReluPoly D).eval x - relu x| ≤ 1 / (Real.pi * (2 * ((D / 2 : ℕ) : ℝ) + 1)) := by
  set N : ℕ := D / 2
  have hDne : D ≠ 0 := by omega
  have heval : (chebyshevReluPoly D).eval x =
      1 / Real.pi + x / 2 +
        ∑ j ∈ Finset.range N, (1 / 2 : ℝ) * absChebTerm j x := by
    rw [chebyshevReluPoly_of_ne_zero hDne]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      T_one, Polynomial.eval_X]
    have hsum_eval :
        (∑ k ∈ Finset.Icc 1 N,
          Polynomial.C (chebyshevReluEvenCoeff k) * T ℝ (2 * k : ℕ)).eval x =
        ∑ k ∈ Finset.Icc 1 N, chebyshevReluEvenCoeff k * (T ℝ (2 * k : ℕ)).eval x := by
      simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C] using
        map_sum (Polynomial.evalRingHom x)
          (fun k => Polynomial.C (chebyshevReluEvenCoeff k) * T ℝ (2 * k : ℕ)) (Finset.Icc 1 N)
    rw [hsum_eval]
    have hsum : ∑ k ∈ Finset.Icc 1 N, chebyshevReluEvenCoeff k * (T ℝ (2 * k : ℕ)).eval x =
        ∑ j ∈ Finset.range N, (1 / 2 : ℝ) * absChebTerm j x := by
      refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_range]
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        rw [Finset.mem_Icc] at hk₁ hk₂
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        have hsucc : k - 1 + 1 = k := by omega
        unfold absChebTerm
        rw [hsucc]
        ring
    rw [hsum]
    ring
  rw [heval, relu_eq_half_add_abs, abs_eq_chebyshev_tsum hx]
  have hu_sum : Summable (fun j : ℕ =>
      (4 / Real.pi) * ((1 : ℝ) / (4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 1))) :=
    summable_absChebMajorant
  have hterm_sum : Summable (fun j : ℕ => absChebTerm j x) :=
    Summable.of_norm_bounded hu_sum (fun j => by
      rw [Real.norm_eq_abs]
      exact abs_absChebTerm_le j hx)
  have hsplit := hterm_sum.sum_add_tsum_nat_add N
  have hdiff : (1 / Real.pi + x / 2 + ∑ j ∈ Finset.range N, (1 / 2 : ℝ) * absChebTerm j x) -
      (x + (2 / Real.pi + ∑' j : ℕ, absChebTerm j x)) / 2 =
      -((1 / 2 : ℝ) * ∑' j : ℕ, absChebTerm (j + N) x) := by
    rw [← hsplit, ← Finset.mul_sum]
    ring
  rw [hdiff, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
  have htail_bound : |∑' j : ℕ, absChebTerm (j + N) x| ≤
      ∑' j : ℕ, (4 / Real.pi) * ((1 : ℝ) / (4 * ((N + 1 + j : ℕ) : ℝ) ^ 2 - 1)) := by
    have hshift_sum : Summable (fun j : ℕ =>
        (4 / Real.pi) * ((1 : ℝ) / (4 * ((N + 1 + j : ℕ) : ℝ) ^ 2 - 1))) :=
      (hasSum_tail_inv_four_sq_sub_one N).summable.mul_left (4 / Real.pi)
    have hcomp_norm : Summable (fun j : ℕ => ‖absChebTerm (j + N) x‖) :=
      (hterm_sum.comp_injective (add_left_injective N)).norm
    have hle : ∀ j : ℕ, ‖absChebTerm (j + N) x‖ ≤
        (4 / Real.pi) * ((1 : ℝ) / (4 * ((N + 1 + j : ℕ) : ℝ) ^ 2 - 1)) := by
      intro j
      have hidx : j + N + 1 = N + 1 + j := by omega
      rw [Real.norm_eq_abs]
      simpa only [hidx] using abs_absChebTerm_le (j + N) hx
    simpa [Real.norm_eq_abs] using
      (norm_tsum_le_tsum_norm hcomp_norm).trans (hcomp_norm.tsum_le_tsum hle hshift_sum)
  have htail_val :
      (∑' j : ℕ, (4 / Real.pi) * ((1 : ℝ) / (4 * ((N + 1 + j : ℕ) : ℝ) ^ 2 - 1))) =
        2 / (Real.pi * (2 * (N : ℝ) + 1)) := by
    rw [tsum_mul_left, (hasSum_tail_inv_four_sq_sub_one N).tsum_eq]
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hN : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hpi, hN]
    ring
  rw [htail_val] at htail_bound
  have hfinal : (1 / 2 : ℝ) * |∑' j : ℕ, absChebTerm (j + N) x| ≤
      (1 / 2 : ℝ) * (2 / (Real.pi * (2 * (N : ℝ) + 1))) := by gcongr
  have hsimp : (1 / 2 : ℝ) * (2 / (Real.pi * (2 * (N : ℝ) + 1))) =
      1 / (Real.pi * (2 * (N : ℝ) + 1)) := by ring
  linarith

/-- Scaled uniform Chebyshev approximation error bound on `[-β, β]` for Algorithm 2
(`main.tex:265-294`): for `β > 0`, `D ≥ 1`, and `|x| ≤ β`,
`|(scaledChebyshevReluPoly β D).eval (scaleInput β x) - relu x| ≤ β / (π * (2 * (D / 2) + 1))`. -/
theorem abs_eval_scaledChebyshevReluPoly_sub_relu_le {β : ℝ} (hβ : 0 < β)
    {D : ℕ} (hD : 1 ≤ D) {x : ℝ} (hx : |x| ≤ β) :
    |(scaledChebyshevReluPoly β D).eval (scaleInput β x) - relu x| ≤
      β / (Real.pi * (2 * ((D / 2 : ℕ) : ℝ) + 1)) := by
  have hxs : scaleInput β x ∈ Set.Icc (-1 : ℝ) 1 := scaleInput_mem_Icc hβ hx
  have hrec := scaledReluTarget_scaleInput hβ x
  rw [scaledReluTarget_eq_mul_relu] at hrec
  rw [scaledChebyshevReluPoly_eq, Polynomial.eval_mul, Polynomial.eval_C, ← hrec, ← mul_sub,
    abs_mul, abs_of_pos hβ]
  calc
    β * |(chebyshevReluPoly D).eval (scaleInput β x) - relu (scaleInput β x)|
      ≤ β * (1 / (Real.pi * (2 * ((D / 2 : ℕ) : ℝ) + 1))) := by
        gcongr
        exact abs_eval_chebyshevReluPoly_sub_relu_le hD hxs
    _ = β / (Real.pi * (2 * ((D / 2 : ℕ) : ℝ) + 1)) := by ring

/-- Uniform convergence as `D → ∞` (`main.tex:294`): for any `β > 0` and tolerance `ε > 0`,
sufficiently high Chebyshev degree `D` approximates `relu` within `ε` uniformly on `[-β, β]`. -/
theorem chebyshevRelu_uniform_approx {β : ℝ} (hβ : 0 < β) {ε : ℝ} (hε : 0 < ε) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ x : ℝ, |x| ≤ β →
      |(scaledChebyshevReluPoly β D).eval (scaleInput β x) - relu x| < ε := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (β / (Real.pi * ε))
  refine ⟨2 * N₀ + 2, fun D hD x hx => ?_⟩
  have hD1 : 1 ≤ D := by omega
  have hle := abs_eval_scaledChebyshevReluPoly_sub_relu_le hβ hD1 hx
  refine lt_of_le_of_lt hle ?_
  have hN : (N₀ : ℝ) < 2 * ((D / 2 : ℕ) : ℝ) + 1 := by
    have : N₀ < 2 * (D / 2) + 1 := by omega
    exact_mod_cast this
  have hpos : 0 < Real.pi * (2 * ((D / 2 : ℕ) : ℝ) + 1) := by positivity
  rw [div_lt_iff₀ hpos]
  have h1 : β < (N₀ : ℝ) * (Real.pi * ε) := by
    rwa [div_lt_iff₀ (mul_pos Real.pi_pos hε)] at hN₀
  nlinarith [Real.pi_pos, hε]

/-- Concrete quantitative error bound at the paper's chosen Chebyshev degree `D = 50`
(`main.tex:295`): `|(scaledChebyshevReluPoly β 50).eval (scaleInput β x) - relu x| ≤ β / (51 π)`
and strictly `< 0.0063 * β` on `[-β, β]`. -/
theorem abs_eval_scaledChebyshevReluPoly_50_le {β : ℝ} (hβ : 0 < β) {x : ℝ} (hx : |x| ≤ β) :
    |(scaledChebyshevReluPoly β 50).eval (scaleInput β x) - relu x| ≤ β / (51 * Real.pi) ∧
      |(scaledChebyshevReluPoly β 50).eval (scaleInput β x) - relu x| < (63 / 10000 : ℝ) * β := by
  have h1 := abs_eval_scaledChebyshevReluPoly_sub_relu_le hβ (by omega : 1 ≤ 50) hx
  have h1' : |(scaledChebyshevReluPoly β 50).eval (scaleInput β x) - relu x| ≤
      β / (51 * Real.pi) := by
    have hden : Real.pi * (2 * ((50 / 2 : ℕ) : ℝ) + 1) = 51 * Real.pi := by
      norm_num
      ring
    rwa [hden] at h1
  refine ⟨h1', lt_of_le_of_lt h1' ?_⟩
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 51 * Real.pi)]
  nlinarith

end Papers.arxiv_2508_11575
