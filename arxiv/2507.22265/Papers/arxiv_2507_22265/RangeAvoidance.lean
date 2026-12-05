module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkatesan Guruswami, Xin Lyu, Weiqiang
   Yuan, "Cell-Probe Lower Bounds via Semi-Random CSP Refutation: Simplified and the
   Odd-Locality Case", arXiv:2507.22265, https://arxiv.org/abs/2507.22265. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.PolyTime.BitString.SmallBias
public import CslibFrontier.Probability.KWiseIndependent.Polynomial
public import Papers.arxiv_2507_22265.BitProbe

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Algorithms for `NC^0_t`-Range Avoidance (Section 6: Theorems 5 and 6)

Formalizes the two deterministic `NC^0_t`-Avoid results from Section 6 (`main.tex:202-214,
834-884`):
- **Theorem 5 (`thm: poly_algo_for_Avoid`, `main.tex:202-205, 838-869`)**: instantiating the
  deterministic certification version of Theorem 10 (`thm_nonadaptive_bit_probe_cert`) on the
  uniform polynomial-time small-bias powering family `Cslib.BitString.poweringMasks`
  (`Cslib.BitString.poweringMasks_polyTime`, `poweringMasks_size`, `isSmallBias_poweringMasks`),
  yielding an explicit certified output `y ∈ {0,1}^m \ Set.range C.eval` from a list of size at
  most `4 * (m * K + 1) ^ 2` (`K ≤ 2 * (cBias * n) ^ (if t = 3 then 3 else 2 * t)`), whenever
  `m ≥ cAvoid ^ t * n ^ ((t - 1) / 2) * log n`.
- **Theorem 6 (`thm_subexp_algo_for_Avoid`, `main.tex:212-214, 873-884`)**: explicit `ℓ`-wise
  independent Boolean polynomial hash family `polyBoolHash` built from
  `Cslib.Probability.polynomialHash` (`isKWiseIndependentHash_polynomialHash`) over
  `Cslib.BinaryField (polyFieldDeg m)`, with seed-space cardinality at most `(2 * (m + 1)) ^ ℓ`
  and `ℓ = O_t(n ^ (1 - 2 * ε / (t - 3)) * (log n) ^ (1 + 2 / (t - 3)))`, certifying an output
  outside `Set.range C.eval` for every `NC^0_t` circuit (`t ≥ 4`, `0 < ε`, `m ≥ n ^ (1 + ε)`).
-/

public section

namespace Papers.arxiv_2507_22265

open Finset Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF
open Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators

/-! ### Theorem 5 (`thm: poly_algo_for_Avoid`, `main.tex:202-205, 838-869`) -/

/-- Universal stretch base constant `c_avoid = cNonAdaptive` for Theorem 5 (`main.tex:204`). -/
noncomputable def cAvoid : ℝ := cNonAdaptive

/-- Explicit value of `cAvoid`. -/
theorem cAvoid_eq : cAvoid = cNonAdaptive := by rfl

/-- Reciprocal small-bias parameter `K = ⌈(cBias * n) ^ (if t = 3 then 3 else 2 * t)⌉₊`
used to instantiate `Cslib.BitString.poweringMasks m K` in Theorem 5. -/
noncomputable def avoidBiasRecip (t n : ℕ) : ℕ :=
  ⌈(cBias * (n : ℝ)) ^ (if t = 3 then 3 else 2 * t)⌉₊

/-- `avoidBiasRecip t n` is strictly positive whenever `1 ≤ n`. -/
theorem avoidBiasRecip_pos {t n : ℕ} (hn : 1 ≤ n) : 0 < avoidBiasRecip t n := by
  unfold avoidBiasRecip
  apply Nat.ceil_pos.mpr
  rw [cBias_eq]
  positivity

/-- Reciprocal bias bound `1 / avoidBiasRecip t n ≤ (cBias * n) ^ (-e)` for `1 ≤ n`. -/
theorem inv_avoidBiasRecip_le {t n : ℕ} (hn : 1 ≤ n) :
    1 / (avoidBiasRecip t n : ℝ) ≤
      (cBias * (n : ℝ)) ^ (-(if t = 3 then (3 : ℤ) else (2 * (t : ℤ)))) := by
  have hcb_pos : 0 < cBias * (n : ℝ) := by rw [cBias_eq]; positivity
  have hceil : (cBias * (n : ℝ)) ^ (if t = 3 then 3 else 2 * t) ≤ (avoidBiasRecip t n : ℝ) :=
    Nat.le_ceil _
  have heq : (cBias * (n : ℝ)) ^ (-(if t = 3 then (3 : ℤ) else (2 * (t : ℤ)))) =
      1 / (cBias * (n : ℝ)) ^ (if t = 3 then 3 else 2 * t) := by
    split_ifs <;>
      simp only [show -(2 * (t : ℤ)) = -((2 * t : ℕ) : ℤ) by push_cast; ring,
        show -(3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, _root_.zpow_neg, zpow_natCast, one_div]
  rw [heq]
  exact div_le_div_of_nonneg_left zero_le_one (pow_pos hcb_pos _) hceil

/-- Upper bound `avoidBiasRecip t n ≤ 2 * (cBias * n) ^ e` for `1 ≤ n`. -/
theorem avoidBiasRecip_le {t n : ℕ} (hn : 1 ≤ n) :
    (avoidBiasRecip t n : ℝ) ≤ 2 * (cBias * (n : ℝ)) ^ (if t = 3 then 3 else 2 * t) := by
  have hbase1 : (1 : ℝ) ≤ cBias * (n : ℝ) := by
    rw [cBias_eq]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith only [h1, h2]
  have hpow1 : (1 : ℝ) ≤ (cBias * (n : ℝ)) ^ (if t = 3 then 3 else 2 * t) := one_le_pow₀ hbase1
  have hlt := Nat.ceil_lt_add_one (show 0 ≤ (cBias * (n : ℝ)) ^ (if t = 3 then 3 else 2 * t) by
    linarith only [hpow1])
  unfold avoidBiasRecip
  linarith only [hlt, hpow1]

/-- **Theorem 5 (`thm: poly_algo_for_Avoid`, `main.tex:202-205, 838-869`)**:
For every `t ≥ 3`, `n ≥ 2`, `0 < m`, and every `NC^0_t` circuit `C : NC0Circuit t n m`
with stretch `m ≥ cAvoid ^ t * n ^ ((t - 1) / 2) * log n`, letting `K := avoidBiasRecip t n` and
`masks := poweringMasks m K`:
1. `masks` is constructed in uniform polynomial time (`Cslib.BitString.poweringMasks_polyTime`) on
   unary `(m, K)` and has length at most `4 * (m * K + 1) ^ 2` (with `K ≤ 2 * (cBias * n) ^ e`),
2. there exists a deterministic certificate `cert : (Fin m → Bool) → Prop` (Gaussian elimination or
   Kikuchi trace-power refutation) such that `∀ b, cert b → b ∉ Set.range C.eval`, and
3. there exists an explicit entry `i : Fin masks.length` whose bitstring
   `y := ofList m (masks.getD i [])` satisfies both `cert y` and `y ∉ Set.range C.eval`. -/
theorem thm_poly_algo_for_Avoid {t n m : ℕ}
    (ht : 3 ≤ t) (hn : 2 ≤ n) (hm : 0 < m)
    (C : NC0Circuit t n m)
    (hm_ge : cAvoid ^ t * (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) * Real.log n ≤ m) :
    let K := avoidBiasRecip t n
    let masks := poweringMasks m K
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ poweringMasks p.1 p.2)
      (encPair encUnary encUnary) (encList encBits) ∧
    masks.length ≤ 4 * (m * K + 1) ^ 2 ∧
    (K : ℝ) ≤ 2 * (cBias * (n : ℝ)) ^ (if t = 3 then 3 else 2 * t) ∧
    ∃ cert : (Fin m → Bool) → Prop,
      (∀ b, cert b → b ∉ Set.range C.eval) ∧
      ∃ i : Fin masks.length,
        cert (ofList m (masks.getD i [])) ∧
        ofList m (masks.getD i []) ∉ Set.range C.eval := by
  classical
  intro K masks
  have hK_pos : 0 < K := avoidBiasRecip_pos (by omega)
  refine ⟨poweringMasks_polyTime, (poweringMasks_size m K).2.1, avoidBiasRecip_le (by omega), ?_⟩
  let f : Fin masks.length → Fin m → Bool := fun i ↦ ofList m (masks.getD i [])
  let D : PMF (Fin m → Bool) := (uniformOfFintype (Fin masks.length)).map f
  have hD : IsSmallBias (1 / (K : ℝ)) D := isSmallBias_poweringMasks m hK_pos
  have hm_ge' : cNonAdaptive ^ t * (n : ℝ) ^ (((t - 1 : ℕ) : ℝ) / 2) * Real.log n ≤ m := by
    simpa only [cAvoid_eq] using hm_ge
  obtain ⟨cert, hsound, hprob⟩ := thm_nonadaptive_bit_probe_cert ht hn hm (by positivity)
    (inv_avoidBiasRecip_le (by omega)) hD C hm_ge'
  refine ⟨cert, hsound, ?_⟩
  by_contra hnone
  push Not at hnone
  have hzero : (D.toOuterMeasure {b | cert b}).toReal = 0 := by
    rw [toOuterMeasure_toReal_eq_sum_ite]
    dsimp only [D]
    rw [sum_map_mul]
    refine sum_eq_zero fun i _ ↦ ?_
    have hnc : ¬cert (f i) := fun hc ↦ hsound _ hc (hnone i hc)
    simp [hnc]
  linarith only [hprob, hzero]

/-- **Flagship `t = 3` Case of Theorem 5 (`main.tex:209`)**:
With super-linear stretch `m ≥ cAvoid ^ 3 * n * log n` and `K = ⌈(cBias * n) ^ 3⌉₊`, the uniform
polynomial-time powering family `poweringMasks m K` of size `≤ 4 * (m * K + 1) ^ 2` contains a
deterministically certified string outside `Set.range C.eval`. -/
theorem thm_poly_algo_for_Avoid_t3 {n m : ℕ}
    (hn : 2 ≤ n) (hm : 0 < m)
    (C : NC0Circuit 3 n m)
    (hm_ge : cAvoid ^ 3 * (n : ℝ) * Real.log n ≤ m) :
    let K := avoidBiasRecip 3 n
    let masks := poweringMasks m K
    masks.length ≤ 4 * (m * K + 1) ^ 2 ∧
    (K : ℝ) ≤ 2 * (cBias * (n : ℝ)) ^ 3 ∧
    ∃ i : Fin masks.length, ofList m (masks.getD i []) ∉ Set.range C.eval := by
  have hm_ge' : cAvoid ^ 3 * (n : ℝ) ^ (((3 - 1 : ℕ) : ℝ) / 2) * Real.log n ≤ m := by
    have h1 : (((3 - 1 : ℕ) : ℝ) / 2) = (1 : ℝ) := by norm_num
    rwa [h1, Real.rpow_one]
  obtain ⟨_, hlen, hK, _, _, i, _, hout⟩ := thm_poly_algo_for_Avoid le_rfl hn hm C hm_ge'
  exact ⟨hlen, by simpa using hK, i, hout⟩

/-! ### Explicit `ℓ`-Wise Independent Boolean Polynomial Hash Family (`polyBoolHash`) -/

/-- Binary-field degree `w = ⌊log₂(max 1 m)⌋ + 1` ensuring `m < 2 ^ w ≤ 2 * (m + 1)`. -/
def polyFieldDeg (m : ℕ) : ℕ := Nat.log 2 (max 1 m) + 1

/-- `polyFieldDeg m` is always nonzero. -/
theorem polyFieldDeg_ne_zero (m : ℕ) : polyFieldDeg m ≠ 0 := by
  unfold polyFieldDeg; omega

/-- Strict field-size lower bound `m < 2 ^ polyFieldDeg m`. -/
theorem lt_two_pow_polyFieldDeg (m : ℕ) : m < 2 ^ polyFieldDeg m := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (max 1 m)
  unfold polyFieldDeg
  omega

/-- Field-size upper bound `2 ^ polyFieldDeg m ≤ 2 * (m + 1)`. -/
theorem two_pow_polyFieldDeg_le (m : ℕ) : 2 ^ polyFieldDeg m ≤ 2 * (m + 1) := by
  have h := Nat.pow_log_le_self 2 (by omega : max 1 m ≠ 0)
  unfold polyFieldDeg
  rw [pow_succ']
  omega

/-- Explicit `ℓ`-wise independent Boolean hash family over `Cslib.BinaryField (polyFieldDeg m)`
defined by evaluating degree-`< ℓ` polynomials `Cslib.Probability.polynomialHash` at the
embedded coordinates `Fin m ↪ BinaryField (polyFieldDeg m)` and projecting onto coordinate `0`. -/
noncomputable def polyBoolHash (m ℓ : ℕ)
    (c : Fin ℓ → BinaryField (polyFieldDeg m)) (i : Fin m) : Bool :=
  bitEquiv ((BinaryField.basis (polyFieldDeg_ne_zero m)).coord
    ⟨0, Nat.pos_of_ne_zero (polyFieldDeg_ne_zero m)⟩
    (polynomialHash c ((BinaryField.equivFin (polyFieldDeg_ne_zero m)).symm
      ⟨i.val, lt_trans i.isLt (lt_two_pow_polyFieldDeg m)⟩)))

/-- Seed-space cardinality of `polyBoolHash m ℓ` is at most `(2 * (m + 1)) ^ ℓ`. -/
theorem card_polyBoolHash_seed_le (m ℓ : ℕ) :
    Fintype.card (Fin ℓ → BinaryField (polyFieldDeg m)) ≤ (2 * (m + 1)) ^ ℓ := by
  rw [Fintype.card_fun, Fintype.card_fin, BinaryField.card (polyFieldDeg_ne_zero m)]
  exact Nat.pow_le_pow_left (two_pow_polyFieldDeg_le m) ℓ

/-- `polyBoolHash m ℓ` is an `ℓ`-wise independent hash family (`IsKWiseIndependentHash ℓ`). -/
theorem isKWiseIndependentHash_polyBoolHash (m ℓ : ℕ) :
    IsKWiseIndependentHash ℓ (polyBoolHash m ℓ) := by
  have hw := polyFieldDeg_ne_zero m
  have h1 : IsKWiseIndependentHash ℓ
      (polynomialHash : (Fin ℓ → BinaryField (polyFieldDeg m)) →
        BinaryField (polyFieldDeg m) → BinaryField (polyFieldDeg m)) :=
    isKWiseIndependentHash_polynomialHash ℓ
  let emb : Fin m → BinaryField (polyFieldDeg m) :=
    fun i ↦ (BinaryField.equivFin hw).symm ⟨i.val, lt_trans i.isLt (lt_two_pow_polyFieldDeg m)⟩
  have hemb : Function.Injective emb := by
    intro a b hab
    have hfin := (BinaryField.equivFin hw).symm.injective hab
    have hv : a.val = b.val := congrArg (fun x : Fin (2 ^ polyFieldDeg m) ↦ x.val) hfin
    exact Fin.ext hv
  have h2 := h1.comp hemb
  let i0 : Fin (polyFieldDeg m) := ⟨0, Nat.pos_of_ne_zero hw⟩
  let π : BinaryField (polyFieldDeg m) →+ ZMod 2 :=
    ((BinaryField.basis hw).coord i0).toAddMonoidHom
  have hπ : Function.Surjective π := by
    intro z
    refine ⟨z • BinaryField.basis hw i0, ?_⟩
    change (BinaryField.basis hw).coord i0 (z • BinaryField.basis hw i0) = z
    rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      smul_eq_mul, mul_one]
  have h3 := h2.comp_surjective_addMonoidHom π hπ
  exact h3.map_equiv bitEquiv.toEquiv

/-- Pushing forward the uniform distribution on seeds through any `ℓ`-wise independent Boolean
hash family produces an `ℓ`-wise independent `PMF (Fin m → Bool)` (`IsKWiseIndependent ℓ`). -/
theorem isKWiseIndependent_uniformOfFintype_map {ι : Type*} [Fintype ι] [Nonempty ι]
    {m ℓ : ℕ} {h : ι → Fin m → Bool} (hh : IsKWiseIndependentHash ℓ h) :
    IsKWiseIndependent ℓ ((uniformOfFintype ι).map h) := by
  intro S hSne hSle
  change |∑ b : Fin m → Bool, (((uniformOfFintype ι).map h) b).toReal * chi ℝ S b| ≤ 0
  rw [sum_map_mul]
  have hunif : ∀ i : ι, ((uniformOfFintype ι) i).toReal = (Fintype.card ι : ℝ)⁻¹ := fun i ↦ by
    simp [uniformOfFintype_apply]
  simp_rw [hunif, ← mul_sum, inv_mul_eq_div, ← Fintype.expect_eq_sum_div_card]
  have hprod : (𝔼 i : ι, chi ℝ S (h i)) = ∏ u ∈ S, 𝔼 b : Bool, signVal b := by
    simp_rw [chi_eq_prod_signVal]
    exact hh.expect_prod hSle (fun _ b ↦ signVal b)
  have hzero : 𝔼 b : Bool, signVal b = 0 := by
    rw [Fintype.expect_eq_sum_div_card]
    simp [signVal]
  obtain ⟨u₀, hu₀⟩ := hSne
  rw [hprod, prod_eq_zero hu₀ hzero, abs_zero]

/-- Uniform distribution over seeds of `polyBoolHash m ℓ` is `ℓ`-wise independent. -/
theorem isKWiseIndependent_polyBoolHash (m ℓ : ℕ) :
    IsKWiseIndependent ℓ
      ((uniformOfFintype (Fin ℓ → BinaryField (polyFieldDeg m))).map (polyBoolHash m ℓ)) :=
  isKWiseIndependent_uniformOfFintype_map (isKWiseIndependentHash_polyBoolHash m ℓ)

/-! ### Theorem 6 (`thm_subexp_algo_for_Avoid`, `main.tex:212-214, 873-884`) -/

/-- Universal `t`-dependent constant `cSubexp t` for Theorem 6 (`main.tex:880`). -/
noncomputable def cSubexp (t : ℕ) : ℝ := (2 : ℝ) ^ (100 * t + 200) * cRefute ^ t

/-- Explicit value of `cSubexp`. -/
theorem cSubexp_eq (t : ℕ) : cSubexp t = (2 : ℝ) ^ (100 * t + 200) * cRefute ^ t := by rfl

/-- Kikuchi refutation level
`r = max t ⌈(cSubexp t * log n) ^ (2 / (t - 3)) * n ^ (1 - 2 * ε / (t - 3))⌉₊`
for Theorem 6 (`main.tex:876`). -/
noncomputable def subexpLevelR (t n : ℕ) (ε : ℝ) : ℕ :=
  max t ⌈(cSubexp t * Real.log n) ^ (2 / ((t - 3 : ℕ) : ℝ)) *
    (n : ℝ) ^ (1 - 2 * ε / ((t - 3 : ℕ) : ℝ))⌉₊

/-- Independence parameter `ℓ = 2 * ⌈r * log n⌉₊` in the asymptotic Kikuchi regime and `n + 1`
in the bounded-`n` regime. -/
noncomputable def subexpIndep (t n : ℕ) (ε : ℝ) : ℕ :=
  let r := subexpLevelR t n ε
  if 8 * r ≤ n ∧ 6 * t * 2 ^ t ≤ n ^ 90 then 2 * ⌈(r : ℝ) * Real.log n⌉₊ else n + 1

/-- Universal bound on the independence parameter `subexpIndep t n ε = O_t(r * log n + 2 ^ t)`. -/
theorem subexpIndep_le {t n : ℕ} {ε : ℝ} (ht : 4 ≤ t) (hn : 2 ≤ n) :
    (subexpIndep t n ε : ℝ) ≤
      (4 * Real.log n + 8) * ((subexpLevelR t n ε : ℝ) + (2 : ℝ) ^ t) := by
  unfold subexpIndep
  dsimp only
  have hlogn_ge : (1 / 2 : ℝ) ≤ Real.log n :=
    (by linarith only [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hr_ge : t ≤ subexpLevelR t n ε := le_max_left _ _
  have hr_ge4 : (4 : ℝ) ≤ subexpLevelR t n ε := by
    exact_mod_cast (show 4 ≤ subexpLevelR t n ε by omega)
  split_ifs with hcond
  · have h1 : (1 : ℝ) ≤ (subexpLevelR t n ε : ℝ) * Real.log n := by
      nlinarith only [hr_ge4, hlogn_ge]
    have hceil : (⌈(subexpLevelR t n ε : ℝ) * Real.log n⌉₊ : ℝ) ≤
        2 * ((subexpLevelR t n ε : ℝ) * Real.log n) := by
      have h0 : (0 : ℝ) ≤ (subexpLevelR t n ε : ℝ) * Real.log n := by linarith only [h1]
      have hlt := Nat.ceil_lt_add_one h0
      linarith only [hlt, h1]
    push_cast
    have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
    nlinarith only [hceil, hr_ge4, hlogn_ge, h2t_pos]
  · rw [not_and_or] at hcond
    have hn1_le : n + 1 ≤ 8 * subexpLevelR t n ε + 8 * 2 ^ t := by
      rcases hcond with h1 | h2
      · omega
      · push Not at h2
        have hlt2t : n < 2 ^ t := by
          by_contra hge
          push Not at hge
          have hpow1 : (2 ^ t) ^ 90 ≤ n ^ 90 := Nat.pow_le_pow_left hge 90
          have hpow2 : 6 * t * 2 ^ t ≤ (2 ^ t) ^ 90 := by
            have ht2 : t ≤ 2 ^ t := Nat.lt_two_pow_self.le
            have h6 : 6 ≤ 2 ^ 3 := by norm_num
            calc 6 * t * 2 ^ t ≤ 2 ^ 3 * 2 ^ t * 2 ^ t := by
                  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h6 ht2)
              _ = 2 ^ (3 + t + t) := by rw [← pow_add, ← pow_add]
              _ ≤ 2 ^ (t * 90) := Nat.pow_le_pow_right (by norm_num) (by omega)
              _ = (2 ^ t) ^ 90 := by rw [pow_mul]
          omega
        omega
    have hn1R : ((n + 1 : ℕ) : ℝ) ≤ 8 * ((subexpLevelR t n ε : ℝ) + (2 : ℝ) ^ t) := by
      have hR : ((n + 1 : ℕ) : ℝ) ≤ ((8 * subexpLevelR t n ε + 8 * 2 ^ t : ℕ) : ℝ) := by
        exact_mod_cast hn1_le
      push_cast at hR ⊢
      linarith only [hR]
    have hsum_nn : (0 : ℝ) ≤ (subexpLevelR t n ε : ℝ) + (2 : ℝ) ^ t := by positivity
    nlinarith only [hn1R, hlogn_ge, hsum_nn]

/-- **Theorem 6 (`thm_subexp_algo_for_Avoid`, `main.tex:212-214, 873-884`)**:
For every `t ≥ 4`, `n ≥ 2`, `0 < ε`, and every `NC^0_t` circuit `C : NC0Circuit t n m`
with stretch `m ≥ n ^ (1 + ε)`, letting `ℓ := subexpIndep t n ε`:
- **Either** `C` has at least `n + 1` XOR/NXOR outputs, so Gaussian elimination produces a linear
  parity certificate `(J, cStar)` and an explicit 1-hot bitstring `y ∉ Set.range C.eval` in `O(m)`
  time (zero hash search),
- **Or** enumerating seeds of the explicit `ℓ`-wise independent polynomial hash family
  `polyBoolHash m ℓ` — with seed-space cardinality at most `(2 * (m + 1)) ^ ℓ` and
  `ℓ ≤ (4 * log n + 8) * (subexpLevelR t n ε + 2 ^ t)` — finds a string
  `polyBoolHash m ℓ seed ∉ Set.range C.eval` (deterministically certified by Kikuchi trace-power
  refutation in the asymptotic regime `8 * subexpLevelR t n ε ≤ n ∧ 6 * t * 2 ^ t ≤ n ^ 90`). -/
theorem thm_subexp_algo_for_Avoid {t n m : ℕ} {ε : ℝ}
    (ht : 4 ≤ t) (hn : 2 ≤ n) (hε : 0 < ε)
    (C : NC0Circuit t n m)
    (hm_ge : (n : ℝ) ^ (1 + ε) ≤ m) :
    let ℓ := subexpIndep t n ε
    Fintype.card (Fin ℓ → BinaryField (polyFieldDeg m)) ≤ (2 * (m + 1)) ^ ℓ ∧
    (ℓ : ℝ) ≤ (4 * Real.log n + 8) * ((subexpLevelR t n ε : ℝ) + (2 : ℝ) ^ t) ∧
    ((∃ (J : Finset (Fin m)) (cStar : Bool) (y : Fin m → Bool),
        J.Nonempty ∧ (∀ x, parityOn J (C.eval x) = cStar) ∧ parityOn J y ≠ cStar ∧
        y ∉ Set.range C.eval) ∨
     (∃ seed : Fin ℓ → BinaryField (polyFieldDeg m),
        polyBoolHash m ℓ seed ∉ Set.range C.eval)) := by
  classical
  intro ℓ
  refine ⟨card_polyBoolHash_seed_le m ℓ, subexpIndep_le ht hn, ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn_ge1 : (1 : ℝ) ≤ n := by linarith only [hn_gt1]
  have hlogn_ge : (1 / 2 : ℝ) ≤ Real.log n :=
    (by linarith only [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hlogn_pos : 0 < Real.log n := by linarith only [hlogn_ge]
  have hn_lt_m : n < m := by
    have hlt : (n : ℝ) < (n : ℝ) ^ (1 + ε) := by
      conv_lhs => rw [← Real.rpow_one (n : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt hn_gt1 (by linarith only [hε])
    exact_mod_cast hlt.trans_le hm_ge
  have hm_pos : 0 < m := by omega
  let X : Finset (Fin m) := univ.filter (fun i : Fin m ↦ IsXorOrNxorAt C i)
  by_cases hmany : n + 1 ≤ #X
  · -- Parity branch: Gaussian elimination yields a 1-hot non-range string `y` directly
    left
    obtain ⟨J, cStar, hJne, _, hrel⟩ := exists_parity_relation_of_many_parities
      (fun i x ↦ C.eval x i) X (by omega) (fun i hi ↦ isXorOrNxorAt_iff.mp (mem_filter.mp hi).2)
    obtain ⟨j₀, hj₀⟩ := hJne
    let y : Fin m → Bool := fun j ↦ if j = j₀ then !cStar else false
    have hne_par : parityOn J y ≠ cStar := by
      intro heq
      have hsign : signVal (parityOn J y) = -signVal cStar := by
        rw [← chi_eq_signVal_parityOn, chi_eq_prod_signVal]
        rw [prod_eq_single j₀]
        · dsimp only [y]; rw [ite_eq_left rfl]; cases cStar <;> simp [signVal]
        · intro j _ hne; dsimp only [y]; rw [ite_eq_right hne]; simp [signVal]
        · intro h; exact absurd hj₀ h
      rw [heq] at hsign
      cases cStar <;> norm_num [signVal] at hsign
    exact ⟨J, cStar, y, ⟨j₀, hj₀⟩, hrel, hne_par, fun ⟨x, hx⟩ ↦ hne_par (hx ▸ hrel x)⟩
  · -- Hash-enumeration branch: `#X ≤ n`
    right
    push Not at hmany
    let D : PMF (Fin m → Bool) :=
      (uniformOfFintype (Fin ℓ → BinaryField (polyFieldDeg m))).map (polyBoolHash m ℓ)
    have hD : IsKWiseIndependent ℓ D := isKWiseIndependent_polyBoolHash m ℓ
    let r := subexpLevelR t n ε
    by_cases hcond : 8 * r ≤ n ∧ 6 * t * 2 ^ t ≤ n ^ 90
    · -- Asymptotic Kikuchi regime: `ℓ = 2 * ⌈r * log n⌉₊`
      have hℓ_eq : ℓ = 2 * ⌈(r : ℝ) * Real.log n⌉₊ := by
        dsimp only [ℓ, subexpIndep, r]; rw [ite_eq_left hcond]
      have hD_r : IsKWiseIndependent (2 * ⌈(r : ℝ) * Real.log n⌉₊) D := hℓ_eq ▸ hD
      have h8rn : 8 * r ≤ n := hcond.1
      have h6t : 6 * t * 2 ^ t ≤ n ^ 90 := hcond.2
      have hr_ge_t : t ≤ r := le_max_left _ _
      have hr_pos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
      -- Show `cSubexp t * n * log n * (n / r) ^ ((t - 3) / 2) ≤ n ^ (1 + ε) ≤ m`
      have hm_subexp : cSubexp t * (n : ℝ) * Real.log n *
          ((n : ℝ) / r) ^ (((t - 3 : ℕ) : ℝ) / 2) ≤ m := by
        have ht3_pos : (0 : ℝ) < ((t - 3 : ℕ) : ℝ) := by exact_mod_cast (show 0 < t - 3 by omega)
        have hc_pos : 0 < cSubexp t := by rw [cSubexp_eq, cRefute_eq]; positivity
        have hr_ge_ceil : (cSubexp t * Real.log n) ^ (2 / ((t - 3 : ℕ) : ℝ)) *
            (n : ℝ) ^ (1 - 2 * ε / ((t - 3 : ℕ) : ℝ)) ≤ r :=
          (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right t _))
        have hnr_le : (n : ℝ) / r ≤
            (n : ℝ) ^ (2 * ε / ((t - 3 : ℕ) : ℝ)) /
              (cSubexp t * Real.log n) ^ (2 / ((t - 3 : ℕ) : ℝ)) := by
          have hdiv := div_le_div_of_nonneg_left hn_pos.le (by positivity) hr_ge_ceil
          refine hdiv.trans_eq ?_
          rw [div_mul_eq_div_div_swap, Real.rpow_sub hn_pos, Real.rpow_one, div_div_eq_mul_div,
            mul_div_cancel_left₀ _ hn_pos.ne']
        have hpow_le : ((n : ℝ) / r) ^ (((t - 3 : ℕ) : ℝ) / 2) ≤
            (n : ℝ) ^ ε / (cSubexp t * Real.log n) := by
          calc ((n : ℝ) / r) ^ (((t - 3 : ℕ) : ℝ) / 2)
              ≤ ((n : ℝ) ^ (2 * ε / ((t - 3 : ℕ) : ℝ)) /
                  (cSubexp t * Real.log n) ^ (2 / ((t - 3 : ℕ) : ℝ))) ^
                    (((t - 3 : ℕ) : ℝ) / 2) :=
                Real.rpow_le_rpow (by positivity) hnr_le (by positivity)
            _ = ((n : ℝ) ^ (2 * ε / ((t - 3 : ℕ) : ℝ))) ^ (((t - 3 : ℕ) : ℝ) / 2) /
                  ((cSubexp t * Real.log n) ^ (2 / ((t - 3 : ℕ) : ℝ))) ^
                    (((t - 3 : ℕ) : ℝ) / 2) :=
                Real.div_rpow (by positivity) (by positivity) _
            _ = (n : ℝ) ^ ε / (cSubexp t * Real.log n) := by
                rw [← Real.rpow_mul hn_pos.le, ← Real.rpow_mul (by positivity)]
                have he1 : 2 * ε / ((t - 3 : ℕ) : ℝ) * (((t - 3 : ℕ) : ℝ) / 2) = ε := by field_simp
                have he2 : 2 / ((t - 3 : ℕ) : ℝ) * (((t - 3 : ℕ) : ℝ) / 2) = 1 := by field_simp
                rw [he1, he2, Real.rpow_one]
        have hmul : cSubexp t * (n : ℝ) * Real.log n *
            ((n : ℝ) / r) ^ (((t - 3 : ℕ) : ℝ) / 2) ≤ (n : ℝ) ^ (1 + ε) := by
          calc _ ≤ cSubexp t * (n : ℝ) * Real.log n * ((n : ℝ) ^ ε / (cSubexp t * Real.log n)) := by
                gcongr
            _ = (n : ℝ) * (n : ℝ) ^ ε := by
                have h1 : cSubexp t ≠ 0 := hc_pos.ne'
                have h2 : Real.log n ≠ 0 := hlogn_pos.ne'
                field_simp
            _ = (n : ℝ) ^ (1 + ε) := by
                conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
                rw [← Real.rpow_add hn_pos]
        exact hmul.trans hm_ge
      have hnr_ge1 : (1 : ℝ) ≤ (n : ℝ) / r :=
        (one_le_div hr_pos).mpr (by exact_mod_cast (show r ≤ n by omega))
      have h2n_le_m : 2 * n ≤ m := by
        have hcR1 : (1 : ℝ) ≤ cRefute ^ t := by rw [cRefute_eq]; exact one_le_pow₀ (by norm_num)
        have h1 : 2 * (n : ℝ) ≤ cSubexp t * (n : ℝ) * Real.log n *
            ((n : ℝ) / r) ^ (((t - 3 : ℕ) : ℝ) / 2) := by
          have hc4 : (4 : ℝ) ≤ cSubexp t := by
            rw [cSubexp_eq]
            calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
              _ ≤ (2 : ℝ) ^ (100 * t + 200) := pow_le_pow_right₀ (by norm_num) (by omega)
              _ ≤ (2 : ℝ) ^ (100 * t + 200) * cRefute ^ t :=
                  le_mul_of_one_le_right (by positivity) hcR1
          have hrp1 : (1 : ℝ) ≤ ((n : ℝ) / r) ^ (((t - 3 : ℕ) : ℝ) / 2) :=
            Real.one_le_rpow hnr_ge1 (by positivity)
          calc 2 * (n : ℝ) = 4 * (n : ℝ) * (1 / 2 : ℝ) * 1 := by ring
            _ ≤ cSubexp t * (n : ℝ) * Real.log n * ((n : ℝ) / r) ^ (((t - 3 : ℕ) : ℝ) / 2) := by
                gcongr
        exact_mod_cast h1.trans hm_subexp
      let I : Finset (Fin m) := univ \ X
      let m' : ℕ := #I
      have hm'_eq : m' = m - #X := by
        dsimp only [m', I]; rw [card_sdiff_of_subset (subset_univ X), card_univ, Fintype.card_fin]
      have hm'_pos : 0 < m' := by omega
      have hm'_ge_half : (m : ℝ) / 2 ≤ m' := by
        have hnat : m ≤ 2 * m' := by omega
        have hR : (m : ℝ) ≤ 2 * (m' : ℝ) := by exact_mod_cast hnat
        linarith only [hR]
      have hm'_ge : (1 / 2 : ℝ) * cSubexp t * (n : ℝ) * Real.log n *
          ((n : ℝ) / r) ^ (((t - 3 : ℕ) : ℝ) / 2) ≤ m' := by
        calc _ = (cSubexp t * (n : ℝ) * Real.log n *
              ((n : ℝ) / r) ^ (((t - 3 : ℕ) : ℝ) / 2)) / 2 := by ring
          _ ≤ (m : ℝ) / 2 := div_le_div_of_nonneg_right hm_subexp (by norm_num)
          _ ≤ m' := hm'_ge_half
      let eI : Fin m' ≃ I := (Finset.equivFin I).symm
      let proj (b : Fin m → Bool) : Fin m' → Bool := fun j ↦ b (eI j).1
      let D' : PMF (Fin m' → Bool) := D.map proj
      have hD' : IsKWiseIndependent (2 * ⌈(r : ℝ) * Real.log n⌉₊) D' := by
        intro S hSne hSle
        change |∑ y : Fin m' → Bool, (D' y).toReal * chi ℝ S y| ≤ 0
        dsimp only [D']
        rw [sum_map_mul]
        let S' : Finset (Fin m) := S.image (fun j ↦ (eI j).1)
        have hS'ne : S'.Nonempty := hSne.image _
        have hS'le : #S' ≤ 2 * ⌈(r : ℝ) * Real.log n⌉₊ := card_image_le.trans hSle
        have hchi_eq : ∀ b : Fin m → Bool, chi ℝ S (proj b) = chi ℝ S' b := fun b ↦ by
          rw [chi_eq_prod_signVal, chi_eq_prod_signVal]
          dsimp only [S']
          rw [prod_image (fun a _ c _ h ↦ eI.injective (Subtype.ext h))]
        simp_rw [hchi_eq]
        exact hD_r S' hS'ne hS'le
      let C' : NC0Circuit t n m' :=
        { vars := fun j ↦ C.vars (eI j).1
          pred := fun j ↦ C.pred (eI j).1 }
      have hno' : ∀ j : Fin m', ¬IsXorOrNxorAt C' j := by
        intro j hxor'
        obtain ⟨S, c, h⟩ := isXorOrNxorAt_iff.mp hxor'
        have hxorC : IsXorOrNxorAt C (eI j).1 := isXorOrNxorAt_iff.mpr ⟨S, c, fun x ↦ by
          have hx := h x; simpa [C', NC0Circuit.eval_apply] using hx⟩
        exact (mem_sdiff.mp (eI j).2).2 (mem_filter.mpr ⟨mem_univ _, hxorC⟩)
      obtain ⟨schemes, hschemes⟩ := exists_nonadaptive_xor_schemes (by omega) (by omega) hm'_pos
        C' hno'
      let ε_na : ℝ := 1 / ((t : ℝ) * (2 : ℝ) ^ (2 * t))
      have hε_pos : 0 < ε_na := by dsimp only [ε_na]; positivity
      have hε_le1 : ε_na ≤ 1 := by
        dsimp only [ε_na]
        have h1 : (1 : ℝ) ≤ (t : ℝ) * (2 : ℝ) ^ (2 * t) := by
          have : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
          have : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * t) := one_le_pow₀ (by norm_num)
          nlinarith only [‹(1 : ℝ) ≤ t›, ‹(1 : ℝ) ≤ (2 : ℝ) ^ (2 * t)›]
        exact div_le_one_of_le₀ h1 (by positivity)
      have hinv_ε_le : 1 / ε_na ≤ (2 : ℝ) ^ (3 * t) := by
        dsimp only [ε_na]; rw [one_div_one_div]
        have ht_le : (t : ℝ) ≤ (2 : ℝ) ^ t := by exact_mod_cast Nat.lt_two_pow_self.le
        calc (t : ℝ) * (2 : ℝ) ^ (2 * t) ≤ (2 : ℝ) ^ t * (2 : ℝ) ^ (2 * t) := by gcongr
          _ = (2 : ℝ) ^ (3 * t) := by rw [← pow_add]; congr 1; ring
      -- Refute each of the `t * 2 ^ t` schemes to accuracy `ε_na` with failure prob `≤ 1 / n ^ 90`
      have hex_cert : ∀ (s : Fin t) (α : Finset (Fin t)),
          ∃ cert : (Fin m' → Bool) → Prop,
            (∀ y, cert y → (schemes s α).val y ≤ ε_na) ∧
            (D'.toOuterMeasure {y | ¬cert y}).toReal ≤ 1 / (n : ℝ) ^ 90 := by
        intro s α
        have hrp1 : (1 : ℝ) ≤ ((n : ℝ) / r) ^ (((t - 3 : ℕ) : ℝ) / 2) :=
          Real.one_le_rpow hnr_ge1 (by positivity)
        have hcR1 : (1 : ℝ) ≤ cRefute ^ t := by rw [cRefute_eq]; exact one_le_pow₀ (by norm_num)
        have hm'_base : (2 : ℝ) ^ (100 * t + 199) * cRefute ^ t * (n : ℝ) * Real.log n *
            ((n : ℝ) / r) ^ (((t - 3 : ℕ) : ℝ) / 2) ≤ m' := by
          rw [cSubexp_eq] at hm'_ge
          have hpow : (1 / 2 : ℝ) * (2 : ℝ) ^ (100 * t + 200) = (2 : ℝ) ^ (100 * t + 199) := by
            rw [show 100 * t + 200 = (100 * t + 199) + 1 by omega, pow_succ]; ring
          linarith only [hm'_ge,
            show (1 / 2 : ℝ) * ((2 : ℝ) ^ (100 * t + 200) * cRefute ^ t) * (n : ℝ) * Real.log n *
                ((n : ℝ) / r) ^ (((t - 3 : ℕ) : ℝ) / 2) =
              (2 : ℝ) ^ (100 * t + 199) * cRefute ^ t * (n : ℝ) * Real.log n *
                ((n : ℝ) / r) ^ (((t - 3 : ℕ) : ℝ) / 2) by rw [← hpow]; ring]
        have he100 : Real.exp 100 ≤ (2 : ℝ) ^ (160 : ℕ) := by
          have he : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
          have h35 : (3 : ℝ) ^ (5 : ℕ) ≤ (2 : ℝ) ^ (8 : ℕ) := by norm_num
          calc Real.exp 100 = Real.exp ((100 : ℕ) * (1 : ℝ)) := by norm_num
            _ = (Real.exp 1) ^ (100 : ℕ) := Real.exp_nat_mul 1 100
            _ ≤ (3 : ℝ) ^ (100 : ℕ) := pow_le_pow_left₀ (Real.exp_pos 1).le he 100
            _ = ((3 : ℝ) ^ (5 : ℕ)) ^ (20 : ℕ) := by rw [← pow_mul]
            _ ≤ ((2 : ℝ) ^ (8 : ℕ)) ^ (20 : ℕ) := pow_le_pow_left₀ (by norm_num) h35 20
            _ = (2 : ℝ) ^ (160 : ℕ) := by rw [← pow_mul]
        by_cases hs2 : 2 ≤ s.val
        · have hm_s : cRefute ^ s.val * (n : ℝ) * Real.log n *
              ((n : ℝ) / r) ^ ((s.val : ℝ) / 2 - 1) / ε_na ^ (if Even s.val then 2 else 4) ≤
                m' := by
            have hnr_s : ((n : ℝ) / r) ^ ((s.val : ℝ) / 2 - 1) ≤
                ((n : ℝ) / r) ^ (((t - 3 : ℕ) : ℝ) / 2) := by
              apply Real.rpow_le_rpow_of_exponent_le hnr_ge1
              have hs_le : (s.val : ℝ) ≤ (t : ℝ) - 1 := by
                have hR : (s.val : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by
                  exact_mod_cast (show s.val ≤ t - 1 by omega)
                rw [Nat.cast_sub (by omega), Nat.cast_one] at hR
                exact hR
              rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
              linarith only [hs_le]
            have hε_pow : 1 / ε_na ^ (if Even s.val then 2 else 4) ≤ (2 : ℝ) ^ (12 * t) := by
              have hinv1 : (1 : ℝ) ≤ 1 / ε_na := (one_le_div hε_pos).mpr hε_le1
              have hle4 : (1 / ε_na) ^ (if Even s.val then 2 else 4) ≤ (1 / ε_na) ^ 4 :=
                pow_le_pow_right₀ hinv1 (by split_ifs <;> omega)
              rw [← one_div_pow]
              calc (1 / ε_na) ^ (if Even s.val then 2 else 4) ≤ (1 / ε_na) ^ 4 := hle4
                _ ≤ ((2 : ℝ) ^ (3 * t)) ^ 4 := pow_le_pow_left₀ (by positivity) hinv_ε_le 4
                _ = (2 : ℝ) ^ (12 * t) := by rw [← pow_mul]; congr 1; ring
            have hcR_s : cRefute ^ s.val ≤ cRefute ^ t := by
              rw [cRefute_eq]; exact pow_le_pow_right₀ (by norm_num) (by omega)
            have hdiv : cRefute ^ s.val * (n : ℝ) * Real.log n *
                  ((n : ℝ) / r) ^ ((s.val : ℝ) / 2 - 1) / ε_na ^ (if Even s.val then 2 else 4) =
                (1 / ε_na ^ (if Even s.val then 2 else 4)) * cRefute ^ s.val * (n : ℝ) *
                  Real.log n * ((n : ℝ) / r) ^ ((s.val : ℝ) / 2 - 1) := by ring
            have hcR_s_nn : (0 : ℝ) ≤ cRefute ^ s.val := by rw [cRefute_eq]; positivity
            rw [hdiv]
            calc (1 / ε_na ^ (if Even s.val then 2 else 4)) * cRefute ^ s.val * (n : ℝ) *
                  Real.log n * ((n : ℝ) / r) ^ ((s.val : ℝ) / 2 - 1)
                ≤ (2 : ℝ) ^ (12 * t) * cRefute ^ t * (n : ℝ) * Real.log n *
                    ((n : ℝ) / r) ^ (((t - 3 : ℕ) : ℝ) / 2) := by gcongr
              _ ≤ (2 : ℝ) ^ (100 * t + 199) * cRefute ^ t * (n : ℝ) * Real.log n *
                    ((n : ℝ) / r) ^ (((t - 3 : ℕ) : ℝ) / 2) := by
                  have hpow : (2 : ℝ) ^ (12 * t) ≤ (2 : ℝ) ^ (100 * t + 199) :=
                    pow_le_pow_right₀ (by norm_num) (by omega)
                  gcongr
              _ ≤ m' := hm'_base
          obtain ⟨cert, hsound, hprob⟩ := thm_refute_semi_random_xor hn hs2 (by omega) h8rn
            hε_pos hε_le1 hm_s hD' (schemes s α)
          refine ⟨cert, hsound, ?_⟩
          have hcomp := toOuterMeasure_toReal_add_compl D' {y : Fin m' → Bool | cert y}
          have heq : {y : Fin m' → Bool | ¬cert y} = {y | cert y}ᶜ := rfl
          rw [heq]
          linarith only [hcomp, hprob]
        · -- `s = 0` or `s = 1`: use `p₁ = ⌈Real.log n⌉₊` (`2 * p₁ ≤ 2 * ⌈r * log n⌉₊`)
          let p₁ : ℕ := ⌈Real.log n⌉₊
          have hp₁_pos : 0 < p₁ := Nat.ceil_pos.mpr hlogn_pos
          have hp₁_le : (p₁ : ℝ) ≤ 4 * Real.log n := by
            have hlt := Nat.ceil_lt_add_one hlogn_pos.le
            linarith only [hlt, hlogn_ge]
          have h2p₁_le : 2 * p₁ ≤ 2 * ⌈(r : ℝ) * Real.log n⌉₊ := by
            have h1 : Real.log n ≤ (r : ℝ) * Real.log n :=
              le_mul_of_one_le_left hlogn_pos.le (by exact_mod_cast (show 1 ≤ r by omega))
            have h2 : p₁ ≤ ⌈(r : ℝ) * Real.log n⌉₊ := Nat.ceil_mono h1
            omega
          have hD'_p₁ : IsKWiseSmallBias (2 * p₁) 0 D' :=
            fun S hSne hSle ↦ hD' S hSne (hSle.trans h2p₁_le)
          have hnum16 : 16 * (p₁ : ℝ) * (n : ℝ) * (1 / ε_na) ^ 2 * Real.exp 100 ≤ m' := by
            calc 16 * (p₁ : ℝ) * (n : ℝ) * (1 / ε_na) ^ 2 * Real.exp 100
                ≤ 16 * (4 * Real.log n) * (n : ℝ) * ((2 : ℝ) ^ (3 * t)) ^ 2 * (2 : ℝ) ^ (160 : ℕ)
                  := by
                  gcongr
              _ = (2 : ℝ) ^ (6 * t + 166) * 1 * (n : ℝ) * Real.log n * 1 := by
                  rw [← pow_mul, show (6 * t + 166) = 6 + 3 * t * 2 + 160 by omega, pow_add,
                    pow_add]
                  norm_num; ring
              _ ≤ (2 : ℝ) ^ (100 * t + 199) * cRefute ^ t * (n : ℝ) * Real.log n *
                    ((n : ℝ) / r) ^ (((t - 3 : ℕ) : ℝ) / 2) := by
                  have hpow : (2 : ℝ) ^ (6 * t + 166) ≤ (2 : ℝ) ^ (100 * t + 199) :=
                    pow_le_pow_right₀ (by norm_num) (by omega)
                  gcongr
              _ ≤ m' := hm'_base
          have hexp100 : (Real.exp (-100)) ^ p₁ ≤ 1 / (n : ℝ) ^ 100 := by
            calc (Real.exp (-100)) ^ p₁
                ≤ (n : ℝ) ^ (-(100 * ((1 : ℕ) : ℝ))) :=
                  exp_neg_mul_pow_le_rpow hn (a :=
                    100) (by norm_num) (by simpa using Nat.le_ceil (Real.log n))
              _ = 1 / (n : ℝ) ^ 100 := by
                  rw [Nat.cast_one, mul_one, Real.rpow_neg hn_pos.le, one_div,
                    show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          have hs_cases : s.val = 0 ∨ s.val = 1 := by omega
          rcases hs_cases with hs0 | hs1
          · refine ⟨fun y ↦ (schemes s α).val y ≤ ε_na, fun _ h ↦ h, ?_⟩
            have hset : {y : Fin m' → Bool | ¬((schemes s α).val y ≤ ε_na)} =
                {y | ε_na < (schemes s α).val y} := by ext y; simp [not_le]
            rw [hset]
            let ψ0 : WeightedKXORScheme 0 n m' :=
              { hypergraph := { edges := fun _ ↦ ∅, card_eq := fun _ ↦ card_empty }
                weights := (schemes s α).weights
                abs_weight_le_one := (schemes s α).abs_weight_le_one }
            have hval_eq : ∀ y, (schemes s α).val y = ψ0.val y := fun y ↦ by
              have heval : ∀ x, (schemes s α).eval y x = ψ0.eval y x := fun x ↦ by
                rw [WeightedKXORScheme.eval_eq_sum_div, WeightedKXORScheme.eval_eq_sum_div]
                congr 1; refine sum_congr rfl fun j _ ↦ ?_
                have hemp : (schemes s α).hypergraph.edges j = ∅ :=
                  card_eq_zero.mp (((schemes s α).hypergraph.card_eq j).trans hs0)
                simp [ψ0, hemp]
              exact le_antisymm
                ((WeightedKXORScheme.val_le_iff _ _ _).mpr fun x ↦ by
                  rw [heval x]; exact ψ0.abs_eval_le_val y x)
                ((WeightedKXORScheme.val_le_iff _ _ _).mpr fun x ↦ by
                  rw [← heval x]; exact (schemes s α).abs_eval_le_val y x)
            simp_rw [hval_eq]
            have hprob := refute_zero_xor_prob hm'_pos hp₁_pos hε_pos le_rfl hD'_p₁ ψ0
            rw [zero_div, add_zero] at hprob
            have hrat : 4 * (p₁ : ℝ) / (ε_na ^ 2 * (m' : ℝ)) ≤ Real.exp (-100) := by
              have h4le : 4 * (p₁ : ℝ) * (1 / ε_na) ^ 2 * Real.exp 100 ≤ m' := by
                have h1 : 4 * (p₁ : ℝ) ≤ 16 * (p₁ : ℝ) * (n : ℝ) := by
                  have : (1 : ℝ) ≤ n := hn_ge1
                  have : (0 : ℝ) ≤ p₁ := Nat.cast_nonneg _
                  nlinarith only [‹(1 : ℝ) ≤ n›, ‹(0 : ℝ) ≤ p₁›]
                exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity))
                  (by positivity)).trans hnum16
              rw [Real.exp_neg, div_le_iff₀ (by positivity), inv_mul_eq_div,
                le_div_iff₀ (Real.exp_pos 100)]
              have heq : 4 * (p₁ : ℝ) * (1 / ε_na) ^ 2 * Real.exp 100 =
                  (4 * (p₁ : ℝ) * Real.exp 100) / ε_na ^ 2 := by field_simp
              rw [heq, div_le_iff₀ (pow_pos hε_pos 2)] at h4le
              linarith only [h4le]
            have h100_90 : 1 / (n : ℝ) ^ 100 ≤ 1 / (n : ℝ) ^ 90 :=
              div_le_div_of_nonneg_left zero_le_one (by positivity)
                (pow_le_pow_right₀ hn_ge1 (by norm_num))
            exact hprob.trans ((pow_le_pow_left₀ (by positivity) hrat p₁).trans
              (hexp100.trans h100_90))
          · refine ⟨fun y ↦ (schemes s α).val y ≤ ε_na, fun _ h ↦ h, ?_⟩
            have hset : {y : Fin m' → Bool | ¬((schemes s α).val y ≤ ε_na)} =
                {y | ε_na < (schemes s α).val y} := by ext y; simp [not_le]
            rw [hset]
            let ψ1 : WeightedKXORScheme 1 n m' :=
              { hypergraph :=
                  { edges := (schemes s α).hypergraph.edges
                    card_eq := fun j ↦ ((schemes s α).hypergraph.card_eq j).trans hs1 }
                weights := (schemes s α).weights
                abs_weight_le_one := (schemes s α).abs_weight_le_one }
            have hval_eq : ∀ y, (schemes s α).val y = ψ1.val y := fun y ↦ by
              have heval : ∀ x, (schemes s α).eval y x = ψ1.eval y x := fun x ↦ by
                rw [WeightedKXORScheme.eval_eq_sum_div, WeightedKXORScheme.eval_eq_sum_div]
              exact le_antisymm
                ((WeightedKXORScheme.val_le_iff _ _ _).mpr fun x ↦ by
                  rw [heval x]; exact ψ1.abs_eval_le_val y x)
                ((WeightedKXORScheme.val_le_iff _ _ _).mpr fun x ↦ by
                  rw [← heval x]; exact (schemes s α).abs_eval_le_val y x)
            simp_rw [hval_eq]
            have hprob := refute_one_xor_prob (by omega) hm'_pos hp₁_pos hε_pos le_rfl hD'_p₁ ψ1
            rw [zero_mul, add_zero] at hprob
            have hrat : 16 * (p₁ : ℝ) * (n : ℝ) / (ε_na ^ 2 * (m' : ℝ)) ≤ Real.exp (-100) := by
              rw [Real.exp_neg, div_le_iff₀ (by positivity), inv_mul_eq_div,
                le_div_iff₀ (Real.exp_pos 100)]
              have heq : 16 * (p₁ : ℝ) * (n : ℝ) * (1 / ε_na) ^ 2 * Real.exp 100 =
                  (16 * (p₁ : ℝ) * (n : ℝ) * Real.exp 100) / ε_na ^ 2 := by field_simp
              rw [heq, div_le_iff₀ (pow_pos hε_pos 2)] at hnum16
              linarith only [hnum16]
            have h99_90 : (n : ℝ) * (1 / (n : ℝ) ^ 100) ≤ 1 / (n : ℝ) ^ 90 := by
              rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
              have hpow : (n : ℝ) * (n : ℝ) ^ 90 = (n : ℝ) ^ 91 := by ring
              rw [hpow]
              exact pow_le_pow_right₀ hn_ge1 (by norm_num)
            exact hprob.trans ((mul_le_mul_of_nonneg_left
              ((pow_le_pow_left₀ (by positivity) hrat p₁).trans hexp100) hn_pos.le).trans h99_90)
      choose cert_sa hsound_sa hfail_sa using hex_cert
      let cert (b : Fin m → Bool) : Prop := ∀ (s : Fin t) (α : Finset (Fin t)), cert_sa s α (proj b)
      have hsound_tot : ∀ b, cert b → b ∉ Set.range C.eval := by
        intro b hcert ⟨x, hx⟩
        apply hschemes (proj b) (fun s α ↦ hsound_sa s α (proj b) (hcert s α))
        refine ⟨x, funext fun j ↦ ?_⟩
        rw [NC0Circuit.eval_apply]; dsimp only [C', proj]; rw [← NC0Circuit.eval_apply, hx]
      have hmap_prob : ∀ (s : Fin t) (α : Finset (Fin t)),
          (D.toOuterMeasure {b : Fin m → Bool | ¬cert_sa s α (proj b)}).toReal =
            (D'.toOuterMeasure {y : Fin m' → Bool | ¬cert_sa s α y}).toReal := fun s α ↦ by
        rw [toOuterMeasure_toReal_eq_sum_ite, toOuterMeasure_toReal_eq_sum_ite]
        exact (sum_map_mul D proj (fun y ↦ if y ∈ {y | ¬cert_sa s α y} then (1 : ℝ) else 0)).symm
      have hfail_tot : (D.toOuterMeasure {b | ¬cert b}).toReal ≤ 1 / 6 := by
        have hbad_sub : {b : Fin m → Bool | ¬cert b} ⊆
            ⋃ p ∈ (univ : Finset (Fin t × Finset (Fin t))),
              {b : Fin m → Bool | ¬cert_sa p.1 p.2 (proj b)} := by
          intro b hb
          simp only [Set.mem_ofPred_eq, cert, not_forall] at hb
          obtain ⟨s, α, hf⟩ := hb
          exact Set.mem_biUnion (mem_univ (s, α)) hf
        have hmono : (D.toOuterMeasure {b | ¬cert b}).toReal ≤
            (D.toOuterMeasure (⋃ p ∈ (univ : Finset (Fin t × Finset (Fin t))),
              {b | ¬cert_sa p.1 p.2 (proj b)})).toReal :=
          ENNReal.toReal_mono (toOuterMeasure_ne_top D _) (D.toOuterMeasure.mono hbad_sub)
        have hunion := pmf_prob_biUnion_le D (univ : Finset (Fin t × Finset (Fin t)))
          (fun p ↦ {b | ¬cert_sa p.1 p.2 (proj b)})
        have h6tR : 6 * (t : ℝ) * (2 : ℝ) ^ t ≤ (n : ℝ) ^ 90 := by exact_mod_cast h6t
        calc (D.toOuterMeasure {b | ¬cert b}).toReal
            ≤ ∑ p : Fin t × Finset (Fin t),
                (D.toOuterMeasure {b | ¬cert_sa p.1 p.2 (proj b)}).toReal := hmono.trans hunion
          _ = ∑ p : Fin t × Finset (Fin t),
                (D'.toOuterMeasure {y | ¬cert_sa p.1 p.2 y}).toReal :=
              sum_congr rfl fun p _ ↦ hmap_prob p.1 p.2
          _ ≤ ∑ _p : Fin t × Finset (Fin t), (1 / (n : ℝ) ^ 90) :=
              sum_le_sum fun p _ ↦ hfail_sa p.1 p.2
          _ = (t : ℝ) * (2 : ℝ) ^ t / (n : ℝ) ^ 90 := by
              simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_finset,
                Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
              ring
          _ ≤ 1 / 6 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              linarith only [h6tR]
      have hcomp := toOuterMeasure_toReal_add_compl D {b : Fin m → Bool | cert b}
      have hcert_pos : 0 < (D.toOuterMeasure {b : Fin m → Bool | cert b}).toReal := by
        have heq : {b : Fin m → Bool | cert b}ᶜ = {b : Fin m → Bool | ¬cert b} := rfl
        rw [heq] at hcomp
        linarith only [hcomp, hfail_tot]
      by_contra hnone
      push Not at hnone
      have hzero : (D.toOuterMeasure {b : Fin m → Bool | cert b}).toReal = 0 := by
        rw [toOuterMeasure_toReal_eq_sum_ite]
        dsimp only [D]
        rw [sum_map_mul]
        refine sum_eq_zero fun seed _ ↦ ?_
        have hnc : ¬cert (polyBoolHash m ℓ seed) := fun hc ↦ hsound_tot _ hc (hnone seed)
        simp [hnc]
      linarith only [hcert_pos, hzero]
    · -- Bounded-`n` regime: `ℓ = n + 1`, projection onto first `n + 1` coordinates is uniform!
      have hℓ_eq : ℓ = n + 1 := by
        dsimp only [ℓ, subexpIndep, r]; rw [ite_eq_right hcond]
      have hD_n1 : IsKWiseIndependent (n + 1) D := hℓ_eq ▸ hD
      let proj0 (b : Fin m → Bool) : Fin (n + 1) → Bool := fun j ↦ b ⟨j.val, by omega⟩
      let D0 : PMF (Fin (n + 1) → Bool) := D.map proj0
      have hD0 : IsSmallBias 0 D0 := by
        intro S hSne
        change |∑ y : Fin (n + 1) → Bool, (D0 y).toReal * chi ℝ S y| ≤ 0
        dsimp only [D0]
        rw [sum_map_mul]
        let S' : Finset (Fin m) := S.image (fun j : Fin (n + 1) ↦ (⟨j.val, by omega⟩ : Fin m))
        have hS'ne : S'.Nonempty := hSne.image _
        have hS'le : #S' ≤ n + 1 :=
          card_image_le.trans ((card_le_univ S).trans_eq (by simp))
        have hchi_eq : ∀ b : Fin m → Bool, chi ℝ S (proj0 b) = chi ℝ S' b := fun b ↦ by
          rw [chi_eq_prod_signVal, chi_eq_prod_signVal]
          dsimp only [S']
          have hinj : Set.InjOn (fun j : Fin (n + 1) ↦ (⟨j.val, by omega⟩ : Fin m)) S :=
            fun a _ c _ h ↦ Fin.ext (congrArg (fun x : Fin m ↦ x.val) h)
          rw [prod_image hinj]
        simp_rw [hchi_eq]
        exact hD_n1 S' hS'ne hS'le
      have hrange := prob_mem_range_le_two_pow_mul (fun x ↦ proj0 (C.eval x)) le_rfl hD0
      have hle_half : (D0.toOuterMeasure {y | y ∈ Set.range (fun x ↦ proj0 (C.eval x))}).toReal ≤
          1 / 2 := by
        refine hrange.trans ?_
        rw [add_zero, pow_succ, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
        norm_num
      have hsub : {b : Fin m → Bool | b ∈ Set.range C.eval} ⊆
          {b : Fin m → Bool | proj0 b ∈ Set.range (fun x ↦ proj0 (C.eval x))} := by
        rintro b ⟨x, rfl⟩
        exact ⟨x, rfl⟩
      have hmap_eq :
          (D.toOuterMeasure {b | proj0 b ∈ Set.range (fun x ↦ proj0 (C.eval x))}).toReal =
          (D0.toOuterMeasure {y | y ∈ Set.range (fun x ↦ proj0 (C.eval x))}).toReal := by
        rw [toOuterMeasure_toReal_eq_sum_ite, toOuterMeasure_toReal_eq_sum_ite]
        exact (sum_map_mul D proj0
          (fun y ↦ if y ∈ {y | y ∈ Set.range (fun x ↦ proj0 (C.eval x))} then (1 : ℝ) else 0)).symm
      have hprob_le : (D.toOuterMeasure {b | b ∈ Set.range C.eval}).toReal ≤ 1 / 2 :=
        (ENNReal.toReal_mono (toOuterMeasure_ne_top D _) (D.toOuterMeasure.mono hsub)).trans
          (hmap_eq ▸ hle_half)
      by_contra hnone
      push Not at hnone
      have hone : (D.toOuterMeasure {b | b ∈ Set.range C.eval}).toReal = 1 := by
        rw [toOuterMeasure_toReal_eq_sum_ite]
        dsimp only [D]
        rw [sum_map_mul]
        have h1 : ∀ seed : Fin ℓ → BinaryField (polyFieldDeg m),
            ((uniformOfFintype (Fin ℓ → BinaryField (polyFieldDeg m))) seed).toReal *
              (if polyBoolHash m ℓ seed ∈ {b | b ∈ Set.range C.eval} then (1 : ℝ) else 0) =
            ((uniformOfFintype (Fin ℓ → BinaryField (polyFieldDeg m))) seed).toReal := fun seed ↦ by
          rw [ite_eq_left (show polyBoolHash m ℓ seed ∈ {b | b ∈ Set.range C.eval} from hnone seed),
            mul_one]
        simp_rw [h1, sum_toReal]
      linarith only [hone, hprob_le]

end Papers.arxiv_2507_22265
