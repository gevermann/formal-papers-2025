module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paata Ivanisvili, Xinyuan Xie,
   "Counterexample to majority optimality in NICD with erasures", arXiv:2510.20013,
   https://arxiv.org/abs/2510.20013. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2510_20013.Defs
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases

/-!
# Explicit Five-Bit Counterexample to Majority Optimality at $p = 2/5$

Formalization of Section 2, Section 3 (the $L_1$/$L_2$ Cauchy--Schwarz inequality and the
two-heavy/three-light LTF equivalence), and Appendix A of Ivanisvili and Xie
(`arXiv:2510.20013`), proving under standard Lean axioms that majority is not optimal for
$\Phi_p$ on $5$ bits at $p = 2/5$.

## Main declarations

- `Papers.arxiv_2510_20013.erasureObj_le_sqrt_noiseStab`: Cauchy--Schwarz bound
  $\Phi_p(f) \le \sqrt{\mathrm{Stab}_p(f)}$ for $p \in [0, 1]$.
- `Papers.arxiv_2510_20013.counterexampleFn`: the $5$-bit LTF
  $f(x) = \sgn(x_1 - 3x_2 + x_3 - x_4 + 3x_5)$, shown to be Boolean-valued, odd, and unbiased.
- `Papers.arxiv_2510_20013.multilinearExt_majorityBool_three`,
  `Papers.arxiv_2510_20013.multilinearExt_majorityBool_five`: exact multilinear expansions of
  $\Maj_3$ and $\Maj_5$.
- `Papers.arxiv_2510_20013.counterexampleFn_eq_composed_majorityBool_three`,
  `Papers.arxiv_2510_20013.multilinearExt_counterexampleFn`,
  `Papers.arxiv_2510_20013.exists_perm_xorVec_jainCounterexampleFn_eq_counterexampleFn`:
  composed-majority form, factorized multilinear expansion, and equivalence with
  $\sgn(2y_1 + 2y_2 + y_3 + y_4 + y_5)$.
- `Papers.arxiv_2510_20013.erasureObj_majorityBool_five`,
  `Papers.arxiv_2510_20013.erasureObj_counterexampleFn`: exact degree-$5$ polynomials for
  $\Phi_p(\Maj_5)$ and $\Phi_p(f)$.
- `Papers.arxiv_2510_20013.theorem_counterexample_at_two_fifths`,
  `Papers.arxiv_2510_20013.not_majorityBool_optimal_five_two_fifths`,
  `Papers.arxiv_2510_20013.not_signedMajorityBool_optimal_five_two_fifths`,
  `Papers.arxiv_2510_20013.not_isSignedMajorityBool_counterexampleFn`: exact evaluation at
  $p = 2/5$ showing $\Phi_{2/5}(f) = 2689/6250 > 5363/12500 = \Phi_{2/5}(\Maj_5)$.

## Source correspondence

- `Version4-3.tex` (`arXiv:2510.20013`, Section 2, lines 77--96;
  Section 3, lines 104--106; Appendix A, lines 229--309).
-/

public section
noncomputable section

namespace Papers.arxiv_2510_20013

open scoped BigOperators BooleanFunction
open BooleanFunction (antipodal antipodal_apply IsBoolValued isBoolValued_iff noiseStab)
open CommunicationComplexity (abs_boolSign boolSign boolSign_eq_one_or_neg_one boolSign_false
  boolSign_not boolSign_true Hypercube xorVec xorVec_apply)

/-! ### Section 3: Cauchy--Schwarz Upper Bound $\Phi_p(f) \le \sqrt{\mathrm{Stab}_p(f)}$ -/

section CauchySchwarzBound

/-- For $p \in [0, 1]$, the erasure NICD objective is bounded above by the square root of the
noise stability: $\Phi_p(f) = \mathbb{E}_z[|f(z)|] \le \sqrt{\mathbb{E}_z[f(z)^2]} =
\sqrt{\mathrm{Stab}_p(f)}$. -/
theorem erasureObj_le_sqrt_noiseStab {ι : Type*} [Fintype ι] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : (ι → Bool) → ℝ) :
    erasureObj p f ≤ Real.sqrt (noiseStab p f) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [erasureObj_eq_pmf_expect hp0 hp1 f, ← erasureNoiseStab_eq_noiseStab p f]
  have hterm :
      (∑ z : ι → SignType,
        (erasurePMF p hp0 hp1 z).toReal * |multilinearExt f (fun i ↦ (z i : ℝ))|) =
        ∑ z : ι → SignType,
          Real.sqrt (erasurePMF p hp0 hp1 z).toReal *
            (Real.sqrt (erasurePMF p hp0 hp1 z).toReal *
              |multilinearExt f (fun i ↦ (z i : ℝ))|) := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
  rw [hterm]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι → SignType))
    (fun z ↦ Real.sqrt (erasurePMF p hp0 hp1 z).toReal)
    (fun z ↦ Real.sqrt (erasurePMF p hp0 hp1 z).toReal *
      |multilinearExt f (fun i ↦ (z i : ℝ))|)
  have hsum1 :
      (∑ z : ι → SignType, (Real.sqrt (erasurePMF p hp0 hp1 z).toReal) ^ 2) = 1 := by
    have hsq : ∀ z : ι → SignType,
        (Real.sqrt (erasurePMF p hp0 hp1 z).toReal) ^ 2 = erasureWeight p z := by
      intro z
      rw [Real.sq_sqrt ENNReal.toReal_nonneg, erasurePMF_toReal]
    simp_rw [hsq, sum_erasureWeight_eq_one]
  have hsum2 :
      (∑ z : ι → SignType,
        (Real.sqrt (erasurePMF p hp0 hp1 z).toReal *
          |multilinearExt f (fun i ↦ (z i : ℝ))|) ^ 2) =
        ∑ z : ι → SignType, erasureWeight p z * (multilinearExt f (fun i ↦ (z i : ℝ))) ^ 2 := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, sq_abs, erasurePMF_toReal]
  rw [hsum1, hsum2, one_mul] at hcs
  exact hcs

end CauchySchwarzBound

/-! ### Explicit Counterexample Function on Five Bits -/

section CounterexampleDef

/-- The $5$-bit linear threshold function
$f(x_1,\dots,x_5) = \sgn(x_1 - 3x_2 + x_3 - x_4 + 3x_5)$, taking values $+1$ and $-1$. -/
def counterexampleFn (x : Hypercube 5) : ℝ :=
  if 0 ≤ boolSign (x 0) - 3 * boolSign (x 1) + boolSign (x 2) - boolSign (x 3) +
      3 * boolSign (x 4) then 1 else -1

/-- Definitional unfolding of `counterexampleFn`. -/
lemma counterexampleFn_def (x : Hypercube 5) :
    counterexampleFn x =
      if 0 ≤ boolSign (x 0) - 3 * boolSign (x 1) + boolSign (x 2) - boolSign (x 3) +
          3 * boolSign (x 4) then 1 else -1 := by rfl

/-- The linear form defining `counterexampleFn` is an odd integer on $\{-1, 1\}^5$ and hence
never vanishes. -/
theorem counterexampleFn_linear_ne_zero (x : Hypercube 5) :
    boolSign (x 0) - 3 * boolSign (x 1) + boolSign (x 2) - boolSign (x 3) +
      3 * boolSign (x 4) ≠ 0 := by
  let s : Bool → ℤ := fun b ↦ if b then -1 else 1
  have hs : ∀ b : Bool, boolSign b = (s b : ℝ) := by
    intro b
    cases b <;> simp [s, boolSign_true, boolSign_false]
  have hodd : ∀ b : Bool, Odd (s b) := by
    intro b
    cases b <;> decide
  let m : ℤ := s (x 0) - 3 * s (x 1) + s (x 2) - s (x 3) + 3 * s (x 4)
  have hm_cast :
      boolSign (x 0) - 3 * boolSign (x 1) + boolSign (x 2) - boolSign (x 3) +
        3 * boolSign (x 4) = (m : ℝ) := by
    simp only [m, hs]
    push_cast
    ring
  have hm_odd : Odd m := by
    obtain ⟨k0, hk0⟩ := hodd (x 0)
    obtain ⟨k1, hk1⟩ := hodd (x 1)
    obtain ⟨k2, hk2⟩ := hodd (x 2)
    obtain ⟨k3, hk3⟩ := hodd (x 3)
    obtain ⟨k4, hk4⟩ := hodd (x 4)
    refine ⟨k0 - 3 * k1 + k2 - k3 + 3 * k4, ?_⟩
    dsimp [m]
    omega
  rw [hm_cast]
  intro h0
  have hm0 : m = 0 := Int.cast_eq_zero.mp h0
  rw [hm0] at hm_odd
  exact (by decide : ¬ Odd (0 : ℤ)) hm_odd

/-- `counterexampleFn` takes values in $\{\pm 1\}$. -/
theorem isBoolValued_counterexampleFn : IsBoolValued counterexampleFn := by
  rw [isBoolValued_iff]
  intro x
  rw [counterexampleFn_def]
  split_ifs <;> simp

/-- `counterexampleFn` is odd under antipodal negation: $f(\bar{x}) = -f(x)$. -/
theorem counterexampleFn_antipodal (x : Hypercube 5) :
    counterexampleFn (antipodal x) = -counterexampleFn x := by
  have hlin :
      boolSign (antipodal x 0) - 3 * boolSign (antipodal x 1) + boolSign (antipodal x 2) -
        boolSign (antipodal x 3) + 3 * boolSign (antipodal x 4) =
        -(boolSign (x 0) - 3 * boolSign (x 1) + boolSign (x 2) - boolSign (x 3) +
          3 * boolSign (x 4)) := by
    simp_rw [antipodal_apply, boolSign_not]
    ring
  have hne := counterexampleFn_linear_ne_zero x
  rw [counterexampleFn_def, counterexampleFn_def, hlin]
  split_ifs with h1 h2
  · exact absurd (le_antisymm (by linarith) h2) hne
  · norm_num
  · norm_num
  · exact absurd (le_antisymm (by linarith) (by linarith)) hne

/-- `counterexampleFn` is unbiased: $\mathbb{E}_x[f(x)] = 0$. -/
theorem isUnbiased_counterexampleFn : isUnbiased counterexampleFn :=
  isUnbiased_of_antipodal_neg counterexampleFn_antipodal

end CounterexampleDef

/-! ### Multilinear Expansions of $\Maj_3$, $\Maj_5$, and $f$, and LTF Equivalence -/

section MultilinearExpansions

private lemma fin5_powersetCard_three :
    (Finset.univ : Finset (Fin 5)).powersetCard 3 =
      {{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 2, 3}, {0, 2, 4},
        {0, 3, 4}, {1, 2, 3}, {1, 2, 4}, {1, 3, 4}, {2, 3, 4}} := by
  decide

private lemma sum_powersetCard_three_mul_six (a : Fin 5 → ℝ) :
    (∑ S ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3, ∏ i ∈ S, a i) * 6 =
      (∑ i : Fin 5, a i) ^ 3 - 3 * (∑ i : Fin 5, a i ^ 2) * (∑ i : Fin 5, a i) +
        2 * (∑ i : Fin 5, a i ^ 3) := by
  rw [fin5_powersetCard_three]
  simp (discharger := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.prod_insert,
    Finset.prod_singleton, Fin.sum_univ_five]
  ring

/-- Unique multilinear expansion of $\Maj_3$:
$\Maj_3(z_1, z_2, z_3) = \frac{1}{2}(z_1 + z_2 + z_3) - \frac{1}{2} z_1 z_2 z_3$. -/
theorem multilinearExt_majorityBool_three (z : Fin 3 → ℝ) :
    multilinearExt (majorityBool 3) z =
      (1 / 2 : ℝ) * (z 0 + z 1 + z 2) - (1 / 2 : ℝ) * (z 0 * z 1 * z 2) := by
  let c : Finset (Fin 3) → ℝ := fun S ↦
    (if S = {0} then 1 / 2 else 0) +
    (if S = {1} then 1 / 2 else 0) +
    (if S = {2} then 1 / 2 else 0) +
    (if S = {0, 1, 2} then -1 / 2 else 0)
  have heval : ∀ w : Fin 3 → ℝ,
      (∑ S : Finset (Fin 3), c S * ∏ i ∈ S, w i) =
        (1 / 2 : ℝ) * (w 0 + w 1 + w 2) - (1 / 2 : ℝ) * (w 0 * w 1 * w 2) := by
    intro w
    simp only [c, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finset.prod_singleton]
    have h012 : (∏ i ∈ ({0, 1, 2} : Finset (Fin 3)), w i) = w 0 * w 1 * w 2 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rw [h012]
    ring
  have huniq : ∀ S : Finset (Fin 3), c S = BooleanFunction.fourierCoeff (majorityBool 3) S := by
    refine multilinearExt_unique c (majorityBool 3) fun x ↦ ?_
    rw [heval (fun i ↦ boolSign (x i)), majorityBool_def, Fin.sum_univ_three]
    cases x 0 <;> cases x 1 <;> cases x 2 <;>
      simp [boolSign_true, boolSign_false] <;> norm_num
  rw [multilinearExt_def]
  simp_rw [← huniq]
  exact heval z

/-- Unique multilinear expansion of $\Maj_5$:
$\Maj_5(z) = \frac{3}{8} \sum_{i=1}^5 z_i - \frac{1}{8} \sum_{1 \le i < j < k \le 5} z_i z_j z_k +
\frac{3}{8} z_1 z_2 z_3 z_4 z_5$. -/
theorem multilinearExt_majorityBool_five (z : Fin 5 → ℝ) :
    multilinearExt (majorityBool 5) z =
      (3 / 8 : ℝ) * (∑ i : Fin 5, z i) -
        (1 / 8 : ℝ) * (∑ S ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3, ∏ i ∈ S, z i) +
        (3 / 8 : ℝ) * (∏ i : Fin 5, z i) := by
  let c : Finset (Fin 5) → ℝ := fun S ↦
    (∑ i : Fin 5, if S = {i} then (3 / 8 : ℝ) else 0) +
    (∑ T ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3,
      if S = T then (-1 / 8 : ℝ) else 0) +
    (if S = Finset.univ then (3 / 8 : ℝ) else 0)
  have heval : ∀ w : Fin 5 → ℝ,
      (∑ S : Finset (Fin 5), c S * ∏ i ∈ S, w i) =
        (3 / 8 : ℝ) * (∑ i : Fin 5, w i) -
          (1 / 8 : ℝ) * (∑ T ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3, ∏ i ∈ T, w i) +
          (3 / 8 : ℝ) * (∏ i : Fin 5, w i) := by
    intro w
    simp only [c, add_mul, Finset.sum_add_distrib, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    have h1 : (∑ i : Fin 5, ∑ S : Finset (Fin 5),
        if S = {i} then (3 / 8 : ℝ) * ∏ j ∈ S, w j else 0) =
        (3 / 8 : ℝ) * (∑ i : Fin 5, w i) := by
      simp [Finset.mul_sum]
    have h3 : (∑ S : Finset (Fin 5),
        ∑ T ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3,
          if S = T then (-1 / 8 : ℝ) * ∏ i ∈ S, w i else 0) =
        -(1 / 8 : ℝ) * (∑ T ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3, ∏ i ∈ T, w i) := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
      ring
    have h5 : (∑ S : Finset (Fin 5),
        if S = Finset.univ then (3 / 8 : ℝ) * ∏ i ∈ S, w i else 0) =
        (3 / 8 : ℝ) * (∏ i : Fin 5, w i) := by
      simp
    rw [h1, h3, h5]
    ring
  have huniq : ∀ S : Finset (Fin 5), c S = BooleanFunction.fourierCoeff (majorityBool 5) S := by
    refine multilinearExt_unique c (majorityBool 5) fun x ↦ ?_
    rw [heval (fun i ↦ boolSign (x i))]
    let T : Finset (Fin 5) := Finset.univ.filter (fun i ↦ x i = true)
    let t : ℕ := T.card
    have ht_le : t ≤ 5 := by
      simpa [t] using (Finset.card_filter_le (Finset.univ : Finset (Fin 5)) (fun i ↦ x i = true))
    have hs1 : (∑ i : Fin 5, boolSign (x i)) = 5 - 2 * (t : ℝ) := by
      have hterm : ∀ i : Fin 5, boolSign (x i) = 1 - 2 * (if x i = true then (1 : ℝ) else 0) := by
        intro i
        cases x i <;> simp [boolSign_false, boolSign_true]; norm_num
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_boole]
      simp only [t, T]
      ring
    have hs2 : (∑ i : Fin 5, boolSign (x i) ^ 2) = 5 := by
      simp [CommunicationComplexity.boolSign_sq]
    have hs3 : (∑ i : Fin 5, boolSign (x i) ^ 3) = 5 - 2 * (t : ℝ) := by
      have hcube : ∀ i : Fin 5, boolSign (x i) ^ 3 = boolSign (x i) := by
        intro i
        cases x i <;> simp [boolSign_false, boolSign_true]; norm_num
      simp_rw [hcube, hs1]
    have he3 : (∑ S ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3, ∏ i ∈ S, boolSign (x i)) =
        ((5 - 2 * (t : ℝ)) ^ 3 - 15 * (5 - 2 * (t : ℝ)) + 2 * (5 - 2 * (t : ℝ))) / 6 := by
      have hnewt := sum_powersetCard_three_mul_six (fun i ↦ boolSign (x i))
      rw [hs1, hs2, hs3] at hnewt
      linarith
    have he5 : (∏ i : Fin 5, boolSign (x i)) = (-1 : ℝ) ^ t := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ x i = true)]
      have hp1 : (∏ i ∈ T, boolSign (x i)) = (-1 : ℝ) ^ t := by
        have htr : ∀ i ∈ T, boolSign (x i) = -1 := by
          intro i hi
          rw [(Finset.mem_filter.mp hi).2, boolSign_true]
        rw [Finset.prod_congr rfl htr, Finset.prod_const]
      have hp2 : (∏ i ∈ Finset.univ.filter (fun i ↦ ¬ x i = true), boolSign (x i)) = 1 := by
        have hfl : ∀ i ∈ Finset.univ.filter (fun i ↦ ¬ x i = true), boolSign (x i) = 1 := by
          intro i hi
          have hf : x i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
          rw [hf, boolSign_false]
        rw [Finset.prod_congr rfl hfl, Finset.prod_const_one]
      rw [hp1, hp2, mul_one]
    rw [he3, hs1, he5, majorityBool_def, hs1]
    have hif : (if (0 : ℝ) ≤ 5 - 2 * (t : ℝ) then (1 : ℝ) else -1) =
        if t ≤ 2 then 1 else -1 := by
      by_cases ht : t ≤ 2
      · have hr : (0 : ℝ) ≤ 5 - 2 * (t : ℝ) := by
          have : (t : ℝ) ≤ 2 := by exact_mod_cast ht
          linarith
        simp [ht, hr]
      · have hr : ¬ (0 : ℝ) ≤ 5 - 2 * (t : ℝ) := by
          have : (3 : ℝ) ≤ (t : ℝ) := by
            exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_of_not_ge ht))
          linarith
        simp [ht, hr]
    rw [hif]
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5) with
        ht | ht | ht | ht | ht | ht <;> rw [ht] <;> norm_num
  rw [multilinearExt_def]
  simp_rw [← huniq]
  exact heval z

/-- Composed-$3$-bit-majority representation of `counterexampleFn`:
$f(x) = \Maj_3(-x_2, x_5, \Maj_3(x_1, x_3, -x_4))$. -/
theorem counterexampleFn_eq_composed_majorityBool_three (x : Hypercube 5) :
    counterexampleFn x =
      multilinearExt (majorityBool 3)
        ![boolSign (!x 1), boolSign (x 4), majorityBool 3 ![x 0, x 2, !x 3]] := by
  have hbound : |boolSign (x 0) + boolSign (x 2) - boolSign (x 3)| ≤ 3 := by
    calc |boolSign (x 0) + boolSign (x 2) - boolSign (x 3)|
        ≤ |boolSign (x 0) + boolSign (x 2)| + |boolSign (x 3)| := abs_sub _ _
      _ ≤ (|boolSign (x 0)| + |boolSign (x 2)|) + |boolSign (x 3)| := by
          gcongr; exact abs_add_le _ _
      _ = 3 := by rw [abs_boolSign, abs_boolSign, abs_boolSign]; norm_num
  have hm3 : majorityBool 3 ![x 0, x 2, !x 3] =
      if 0 ≤ boolSign (x 0) + boolSign (x 2) - boolSign (x 3) then 1 else -1 := by
    rw [majorityBool_def, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, boolSign_not]
    ring_nf
  rw [multilinearExt_majorityBool_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, boolSign_not]
  rw [counterexampleFn_def, hm3]
  rcases boolSign_eq_one_or_neg_one (x 1) with h1 | h1 <;>
    rcases boolSign_eq_one_or_neg_one (x 4) with h4 | h4 <;>
    rw [h1, h4]
  · split_ifs with hlin hm <;> norm_num at hlin ⊢ <;> linarith
  · have hlin_pos : 0 ≤ boolSign (x 0) - 3 * (-1) + boolSign (x 2) - boolSign (x 3) +
        3 * (-1 : ℝ) ↔ 0 ≤ boolSign (x 0) + boolSign (x 2) - boolSign (x 3) := by
      constructor <;> intro h <;> linarith
    have hgt : ¬ 0 ≤ boolSign (x 0) - 3 * (1 : ℝ) + boolSign (x 2) - boolSign (x 3) +
        3 * (-1 : ℝ) := by
      have := le_abs_self (boolSign (x 0) + boolSign (x 2) - boolSign (x 3))
      linarith
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hgt)]
    split_ifs <;> norm_num
  · have hge : 0 ≤ boolSign (x 0) - 3 * (-1 : ℝ) + boolSign (x 2) - boolSign (x 3) +
        3 * (1 : ℝ) := by
      have := neg_abs_le (boolSign (x 0) + boolSign (x 2) - boolSign (x 3))
      linarith
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hge h)]
    split_ifs <;> norm_num
  · split_ifs with hlin hm <;> norm_num at hlin ⊢ <;> linarith

/-- Factorized multilinear expansion of `counterexampleFn`:
$f(z) = \frac{1}{4}\bigl(2(-z_2 + z_5) + (1 + z_2 z_5)(z_1 + z_3 - z_4 + z_1 z_3 z_4)\bigr)$. -/
theorem multilinearExt_counterexampleFn (z : Fin 5 → ℝ) :
    multilinearExt counterexampleFn z =
      (1 / 4 : ℝ) *
        (2 * (-z 1 + z 4) + (1 + z 1 * z 4) * (z 0 + z 2 - z 3 + z 0 * z 2 * z 3)) := by
  let c : Finset (Fin 5) → ℝ := fun S ↦
    (if S = {0} then 1 / 4 else 0) +
    (if S = {1} then -1 / 2 else 0) +
    (if S = {2} then 1 / 4 else 0) +
    (if S = {3} then -1 / 4 else 0) +
    (if S = {4} then 1 / 2 else 0) +
    (if S = {0, 2, 3} then 1 / 4 else 0) +
    (if S = {0, 1, 4} then 1 / 4 else 0) +
    (if S = {1, 2, 4} then 1 / 4 else 0) +
    (if S = {1, 3, 4} then -1 / 4 else 0) +
    (if S = {0, 1, 2, 3, 4} then 1 / 4 else 0)
  have heval : ∀ w : Fin 5 → ℝ,
      (∑ S : Finset (Fin 5), c S * ∏ i ∈ S, w i) =
        (1 / 4 : ℝ) *
          (2 * (-w 1 + w 4) + (1 + w 1 * w 4) * (w 0 + w 2 - w 3 + w 0 * w 2 * w 3)) := by
    intro w
    simp only [c, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finset.prod_singleton]
    have h023 : (∏ i ∈ ({0, 2, 3} : Finset (Fin 5)), w i) = w 0 * w 2 * w 3 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    have h014 : (∏ i ∈ ({0, 1, 4} : Finset (Fin 5)), w i) = w 0 * w 1 * w 4 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    have h124 : (∏ i ∈ ({1, 2, 4} : Finset (Fin 5)), w i) = w 1 * w 2 * w 4 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    have h134 : (∏ i ∈ ({1, 3, 4} : Finset (Fin 5)), w i) = w 1 * w 3 * w 4 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    have h01234 : (∏ i ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), w i) =
        w 0 * w 1 * w 2 * w 3 * w 4 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rw [h023, h014, h124, h134, h01234]
    ring
  have huniq : ∀ S : Finset (Fin 5), c S = BooleanFunction.fourierCoeff counterexampleFn S := by
    refine multilinearExt_unique c counterexampleFn fun x ↦ ?_
    rw [heval (fun i ↦ boolSign (x i)), counterexampleFn_eq_composed_majorityBool_three,
      multilinearExt_majorityBool_three]
    have hinner : majorityBool 3 ![x 0, x 2, !x 3] =
        (1 / 2 : ℝ) * (boolSign (x 0) + boolSign (x 2) - boolSign (x 3) +
          boolSign (x 0) * boolSign (x 2) * boolSign (x 3)) := by
      rw [← multilinearExt_boolSign (majorityBool 3) ![x 0, x 2, !x 3],
        multilinearExt_majorityBool_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, boolSign_not]
      ring
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, boolSign_not, hinner]
    ring
  rw [multilinearExt_def]
  simp_rw [← huniq]
  exact heval z

/-- The two-heavy, three-light linear threshold function
$\sgn(2y_1 + 2y_2 + y_3 + y_4 + y_5)$, taking values $+1$ and $-1$. -/
def jainCounterexampleFn (y : Hypercube 5) : ℝ :=
  if 0 ≤ 2 * boolSign (y 0) + 2 * boolSign (y 1) + boolSign (y 2) + boolSign (y 3) +
      boolSign (y 4) then 1 else -1

/-- Definitional unfolding of `jainCounterexampleFn`. -/
lemma jainCounterexampleFn_def (y : Hypercube 5) :
    jainCounterexampleFn y =
      if 0 ≤ 2 * boolSign (y 0) + 2 * boolSign (y 1) + boolSign (y 2) + boolSign (y 3) +
          boolSign (y 4) then 1 else -1 := by rfl

/-- `jainCounterexampleFn` agrees with `counterexampleFn` up to a coordinate permutation
`σ : Equiv.Perm (Fin 5)` and coordinate sign flips `ε : Hypercube 5`. -/
theorem exists_perm_xorVec_jainCounterexampleFn_eq_counterexampleFn :
    ∃ (σ : Equiv.Perm (Fin 5)) (ε : Hypercube 5), ∀ x : Hypercube 5,
      jainCounterexampleFn (xorVec ε (fun i ↦ x (σ i))) = counterexampleFn x := by
  let σ : Equiv.Perm (Fin 5) :=
    { toFun := ![1, 4, 0, 2, 3]
      invFun := ![2, 0, 3, 4, 1]
      left_inv := by decide
      right_inv := by decide }
  let ε : Hypercube 5 := ![true, false, false, false, true]
  refine ⟨σ, ε, fun x ↦ ?_⟩
  rw [jainCounterexampleFn_def, counterexampleFn_def]
  have h0 : boolSign (xorVec ε (fun i ↦ x (σ i)) 0) = -boolSign (x 1) := by
    rw [xorVec_apply]
    simp [ε, σ, boolSign_not]
  have h1 : boolSign (xorVec ε (fun i ↦ x (σ i)) 1) = boolSign (x 4) := by
    rw [xorVec_apply]
    simp [ε, σ]
  have h2 : boolSign (xorVec ε (fun i ↦ x (σ i)) 2) = boolSign (x 0) := by
    rw [xorVec_apply]
    simp [ε, σ]
  have h3 : boolSign (xorVec ε (fun i ↦ x (σ i)) 3) = boolSign (x 2) := by
    rw [xorVec_apply]
    simp [ε, σ]
  have h4 : boolSign (xorVec ε (fun i ↦ x (σ i)) 4) = -boolSign (x 3) := by
    rw [xorVec_apply]
    simp [ε, σ, boolSign_not]
  rw [h0, h1, h2, h3, h4]
  have hbound : |boolSign (x 0) + boolSign (x 2) - boolSign (x 3)| ≤ 3 := by
    calc |boolSign (x 0) + boolSign (x 2) - boolSign (x 3)|
        ≤ |boolSign (x 0) + boolSign (x 2)| + |boolSign (x 3)| := abs_sub _ _
      _ ≤ (|boolSign (x 0)| + |boolSign (x 2)|) + |boolSign (x 3)| := by
          gcongr; exact abs_add_le _ _
      _ = 3 := by rw [abs_boolSign, abs_boolSign, abs_boolSign]; norm_num
  rcases boolSign_eq_one_or_neg_one (x 1) with hx1 | hx1 <;>
    rcases boolSign_eq_one_or_neg_one (x 4) with hx4 | hx4 <;>
    rw [hx1, hx4]
  · have hiff :
        (0 ≤ 2 * (-1 : ℝ) + 2 * 1 + boolSign (x 0) + boolSign (x 2) + -boolSign (x 3)) ↔
          (0 ≤ boolSign (x 0) - 3 * 1 + boolSign (x 2) - boolSign (x 3) + 3 * 1) := by
      constructor <;> intro h <;> linarith
    by_cases hL :
        0 ≤ 2 * (-1 : ℝ) + 2 * 1 + boolSign (x 0) + boolSign (x 2) + -boolSign (x 3)
    · have hR := hiff.mp hL
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hL h), ite_eq_left_iff.mpr (fun h ↦ absurd hR h)]
    · have hR : ¬ 0 ≤ boolSign (x 0) - 3 * 1 + boolSign (x 2) - boolSign (x 3) + 3 * 1 :=
        fun h ↦ hL (hiff.mpr h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hL),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hR)]
  · have hL :
        ¬ 0 ≤ 2 * (-1 : ℝ) + 2 * (-1) + boolSign (x 0) + boolSign (x 2) + -boolSign (x 3) := by
      have := le_abs_self (boolSign (x 0) + boolSign (x 2) - boolSign (x 3))
      linarith
    have hR :
        ¬ 0 ≤ boolSign (x 0) - 3 * (1 : ℝ) + boolSign (x 2) - boolSign (x 3) + 3 * (-1) := by
      have := le_abs_self (boolSign (x 0) + boolSign (x 2) - boolSign (x 3))
      linarith
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hL),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hR)]
  · have hL :
        0 ≤ 2 * (-(-1 : ℝ)) + 2 * 1 + boolSign (x 0) + boolSign (x 2) + -boolSign (x 3) := by
      have := neg_abs_le (boolSign (x 0) + boolSign (x 2) - boolSign (x 3))
      linarith
    have hR : 0 ≤ boolSign (x 0) - 3 * (-1 : ℝ) + boolSign (x 2) - boolSign (x 3) + 3 * 1 := by
      have := neg_abs_le (boolSign (x 0) + boolSign (x 2) - boolSign (x 3))
      linarith
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hL h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hR h)]
  · have hiff :
        (0 ≤ 2 * (-(-1 : ℝ)) + 2 * (-1) + boolSign (x 0) + boolSign (x 2) + -boolSign (x 3)) ↔
          (0 ≤ boolSign (x 0) - 3 * (-1) + boolSign (x 2) - boolSign (x 3) + 3 * (-1)) := by
      constructor <;> intro h <;> linarith
    by_cases hL :
        0 ≤ 2 * (-(-1 : ℝ)) + 2 * (-1) + boolSign (x 0) + boolSign (x 2) + -boolSign (x 3)
    · have hR := hiff.mp hL
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hL h), ite_eq_left_iff.mpr (fun h ↦ absurd hR h)]
    · have hR : ¬ 0 ≤ boolSign (x 0) - 3 * (-1) + boolSign (x 2) - boolSign (x 3) + 3 * (-1) :=
        fun h ↦ hL (hiff.mpr h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hL),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hR)]

end MultilinearExpansions

/-! ### Exact Polynomial for $\Phi_p(\Maj_5)$ (Appendix A) -/

section MajorityFivePolynomial

private def maj5Val (k t : ℕ) : ℝ :=
  let s : ℝ := (k : ℝ) - 2 * (t : ℝ)
  (3 / 8 : ℝ) * s - (1 / 48 : ℝ) * (s ^ 3 - (3 * (k : ℝ) - 2) * s) +
    (3 / 8 : ℝ) * (if k = 5 then (-1 : ℝ) ^ t else 0)

private lemma multilinearExt_majorityBool_five_sign (z : Fin 5 → SignType) :
    multilinearExt (majorityBool 5) (fun i ↦ (z i : ℝ)) =
      maj5Val (erasureSupport z).card (Finset.univ.filter (fun i : Fin 5 ↦ z i = -1)).card := by
  let S : Finset (Fin 5) := erasureSupport z
  let T : Finset (Fin 5) := Finset.univ.filter (fun i : Fin 5 ↦ z i = -1)
  have hTS : T ⊆ S := by
    intro i hi
    rw [mem_erasureSupport_iff]
    rw [Finset.mem_filter] at hi
    rw [hi.2]
    decide
  have hs : (∑ i : Fin 5, (z i : ℝ)) = (S.card : ℝ) - 2 * (T.card : ℝ) := by
    have hsplit1 : (∑ i : Fin 5, (z i : ℝ)) = ∑ i ∈ S, (z i : ℝ) := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro i _ hiS
      rw [mem_erasureSupport_iff, not_ne_iff] at hiS
      simp [hiS]
    have hsplit2 : (∑ i ∈ S, (z i : ℝ)) =
        (∑ i ∈ T, (z i : ℝ)) + (∑ i ∈ S \ T, (z i : ℝ)) := by
      rw [← Finset.sum_sdiff hTS, add_comm]
    have hTsum : (∑ i ∈ T, (z i : ℝ)) = -(T.card : ℝ) := by
      have hterm : ∀ i ∈ T, (z i : ℝ) = -1 := by
        intro i hi
        rw [(Finset.mem_filter.mp hi).2, SignType.coe_neg_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    have hSTsum : (∑ i ∈ S \ T, (z i : ℝ)) = ((S \ T).card : ℝ) := by
      have hterm : ∀ i ∈ S \ T, (z i : ℝ) = 1 := by
        intro i hi
        rcases Finset.mem_sdiff.mp hi with ⟨hiS, hiT⟩
        rw [mem_erasureSupport_iff] at hiS
        have hne : z i ≠ -1 := fun heq ↦ hiT (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)
        cases hz : z i with
        | zero => exact absurd hz hiS
        | neg => exact absurd hz hne
        | pos => rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : ((S \ T).card : ℝ) = (S.card : ℝ) - (T.card : ℝ) := by
      have hc := Finset.card_sdiff_of_subset hTS
      have hle : T.card ≤ S.card := Finset.card_le_card hTS
      rw [hc]
      exact Nat.cast_sub hle
    rw [hsplit1, hsplit2, hTsum, hSTsum, hcard]
    ring
  have hs2 : (∑ i : Fin 5, (z i : ℝ) ^ 2) = (S.card : ℝ) := by
    have hterm : ∀ i : Fin 5, (z i : ℝ) ^ 2 = if i ∈ S then 1 else 0 := by
      intro i
      cases hz : z i with
      | zero =>
        have hi : i ∉ S := by simp [S, mem_erasureSupport_iff, hz]
        simp [hi]
      | neg =>
        have hi : i ∈ S := by simp [S, mem_erasureSupport_iff, hz]
        simp [hi]
      | pos =>
        have hi : i ∈ S := by simp [S, mem_erasureSupport_iff, hz]
        simp [hi]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hs3 : (∑ i : Fin 5, (z i : ℝ) ^ 3) = (S.card : ℝ) - 2 * (T.card : ℝ) := by
    have hcube : ∀ i : Fin 5, (z i : ℝ) ^ 3 = (z i : ℝ) := by
      intro i
      cases z i <;> norm_num
    simp_rw [hcube, hs]
  have he3 : (∑ U ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3, ∏ i ∈ U, (z i : ℝ)) =
      (((S.card : ℝ) - 2 * (T.card : ℝ)) ^ 3 -
        (3 * (S.card : ℝ) - 2) * ((S.card : ℝ) - 2 * (T.card : ℝ))) / 6 := by
    have hnewt := sum_powersetCard_three_mul_six (fun i ↦ (z i : ℝ))
    rw [hs, hs2, hs3] at hnewt
    linarith
  have he5 : (∏ i : Fin 5, (z i : ℝ)) = if S.card = 5 then (-1 : ℝ) ^ T.card else 0 := by
    by_cases hfull : S.card = 5
    · have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hfull)
      have hterm : ∀ i : Fin 5, (z i : ℝ) = if i ∈ T then -1 else 1 := by
        intro i
        have hiS : i ∈ S := hSuniv ▸ Finset.mem_univ i
        rw [mem_erasureSupport_iff] at hiS
        by_cases hiT : i ∈ T
        · have hz : z i = -1 := (Finset.mem_filter.mp hiT).2
          simp [hiT, hz]
        · have hz : z i = 1 := by
            cases hzi : z i with
            | zero => exact absurd hzi hiS
            | neg => exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzi⟩) hiT
            | pos => rfl
          simp [hiT, hz]
      simp only [hterm, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, hfull,
        ↓reduceIte]
    · have hne_univ : S ≠ Finset.univ := by
        intro heq
        apply hfull
        rw [heq, Finset.card_univ, Fintype.card_fin]
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 5, i₀ ∉ S := by
        by_contra hall
        push Not at hall
        exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
      have hz0 : (z i₀ : ℝ) = 0 := by
        rw [mem_erasureSupport_iff, not_ne_iff] at hi₀
        rw [hi₀, SignType.coe_zero]
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hz0,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hfull)]
  rw [multilinearExt_majorityBool_five, hs, he3, he5]
  dsimp [maj5Val]
  ring

/-- Exact degree-$5$ polynomial for $\Phi_p(\Maj_5)$:
$\Phi_p(\Maj_5) = \frac{15}{8}p - \frac{15}{4}p^2 + \frac{25}{4}p^3 - \frac{45}{8}p^4 +
\frac{9}{4}p^5$. -/
theorem erasureObj_majorityBool_five (p : ℝ) :
    erasureObj p (majorityBool 5) =
      15 / 8 * p - 15 / 4 * p ^ 2 + 25 / 4 * p ^ 3 - 45 / 8 * p ^ 4 + 9 / 4 * p ^ 5 := by
  rw [erasureObj_eq_pi_sum p (majorityBool 5)]
  have hterm : ∀ z : Fin 5 → SignType,
      erasureWeight p z * |multilinearExt (majorityBool 5) (fun i ↦ (z i : ℝ))| =
        (p / 2) ^ (erasureSupport z).card * (1 - p) ^ (5 - (erasureSupport z).card) *
          |maj5Val (erasureSupport z).card
            (Finset.univ.filter (fun i : Fin 5 ↦ z i = -1)).card| := by
    intro z
    rw [erasureWeight_eq_pow, Fintype.card_fin, multilinearExt_majorityBool_five_sign]
  simp_rw [hterm]
  let sigSet : Finset (Sigma fun _ : Finset (Fin 5) ↦ Finset (Fin 5)) :=
    (Finset.univ : Finset (Finset (Fin 5))).sigma Finset.powerset
  have hbij :
      (∑ z : Fin 5 → SignType,
        (p / 2) ^ (erasureSupport z).card * (1 - p) ^ (5 - (erasureSupport z).card) *
          |maj5Val (erasureSupport z).card
            (Finset.univ.filter (fun i : Fin 5 ↦ z i = -1)).card|) =
        ∑ q ∈ sigSet,
          (p / 2) ^ q.1.card * (1 - p) ^ (5 - q.1.card) * |maj5Val q.1.card q.2.card| := by
    refine Finset.sum_bij
      (fun z _ ↦ ⟨erasureSupport z, Finset.univ.filter (fun i : Fin 5 ↦ z i = -1)⟩)
      ?_ ?_ ?_ ?_
    · intro z _
      simp only [sigSet, Finset.mem_sigma, Finset.mem_univ, Finset.mem_powerset, true_and]
      intro i hi
      rw [mem_erasureSupport_iff]
      rw [(Finset.mem_filter.mp hi).2]
      decide
    · intro z₁ _ z₂ _ heq
      have hS : erasureSupport z₁ = erasureSupport z₂ := congrArg Sigma.fst heq
      have hT : Finset.univ.filter (fun i : Fin 5 ↦ z₁ i = -1) =
          Finset.univ.filter (fun i : Fin 5 ↦ z₂ i = -1) :=
        eq_of_heq (Sigma.ext_iff.mp heq).2
      ext i
      have hiS : i ∈ erasureSupport z₁ ↔ i ∈ erasureSupport z₂ := by rw [hS]
      have hiT : i ∈ Finset.univ.filter (fun i : Fin 5 ↦ z₁ i = -1) ↔
          i ∈ Finset.univ.filter (fun i : Fin 5 ↦ z₂ i = -1) := by rw [hT]
      simp only [mem_erasureSupport_iff, Finset.mem_filter, Finset.mem_univ, true_and] at hiS hiT
      cases hz1 : z₁ i <;> cases hz2 : z₂ i <;> simp_all
    · intro ⟨S, T⟩ hST
      simp only [sigSet, Finset.mem_sigma, Finset.mem_univ, Finset.mem_powerset, true_and] at hST
      let z : Fin 5 → SignType := fun i ↦ if i ∈ T then -1 else if i ∈ S then 1 else 0
      refine ⟨z, Finset.mem_univ z, ?_⟩
      have hSz : erasureSupport z = S := by
        ext i
        rw [mem_erasureSupport_iff]
        by_cases hiT : i ∈ T
        · have hiS : i ∈ S := hST hiT
          simp [z, hiT, hiS]
        · by_cases hiS : i ∈ S
          · simp [z, hiT, hiS]
          · simp [z, hiT, hiS]
      have hTz : Finset.univ.filter (fun i : Fin 5 ↦ z i = -1) = T := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hiT : i ∈ T
        · simp [z, hiT]
        · by_cases hiS : i ∈ S <;> simp [z, hiT, hiS]
      exact Sigma.ext hSz (heq_of_eq hTz)
    · intro z _
      rfl
  rw [hbij, Finset.sum_sigma]
  have hinner : ∀ S : Finset (Fin 5),
      (∑ T ∈ S.powerset,
        (p / 2) ^ S.card * (1 - p) ^ (5 - S.card) * |maj5Val S.card T.card|) =
        (p / 2) ^ S.card * (1 - p) ^ (5 - S.card) *
          ∑ t ∈ Finset.range (S.card + 1), (Nat.choose S.card t : ℝ) * |maj5Val S.card t| := by
    intro S
    rw [← Finset.mul_sum]
    congr 1
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := S.powerset) (t := Finset.range (S.card + 1)) (g := Finset.card)
      (fun T hT ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hT))))
      (fun T ↦ |maj5Val S.card T.card|)
    rw [← hfib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hflt : S.powerset.filter (fun T ↦ T.card = t) = S.powersetCard t := by
      ext T
      simp [Finset.mem_powersetCard, Finset.mem_powerset, and_comm]
    have hcongr : (∑ T ∈ S.powerset.filter (fun T ↦ T.card = t), |maj5Val S.card T.card|) =
        ∑ _T ∈ S.powersetCard t, |maj5Val S.card t| := by
      rw [hflt]
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      rw [(Finset.mem_powersetCard.mp hT).2]
    rw [hcongr, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
  simp_rw [hinner]
  have houter := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Finset (Fin 5)))) (t := Finset.range 6) (g := Finset.card)
    (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)))
    (fun S ↦ (p / 2) ^ S.card * (1 - p) ^ (5 - S.card) *
      ∑ t ∈ Finset.range (S.card + 1), (Nat.choose S.card t : ℝ) * |maj5Val S.card t|)
  rw [← houter]
  have hk_congr : ∀ k ∈ Finset.range 6,
      (∑ S ∈ (Finset.univ : Finset (Finset (Fin 5))).filter (fun S ↦ S.card = k),
        (p / 2) ^ S.card * (1 - p) ^ (5 - S.card) *
          ∑ t ∈ Finset.range (S.card + 1), (Nat.choose S.card t : ℝ) * |maj5Val S.card t|) =
        (Nat.choose 5 k : ℝ) * ((p / 2) ^ k * (1 - p) ^ (5 - k) *
          ∑ t ∈ Finset.range (k + 1), (Nat.choose k t : ℝ) * |maj5Val k t|) := by
    intro k _
    have hflt : (Finset.univ : Finset (Finset (Fin 5))).filter (fun S ↦ S.card = k) =
        (Finset.univ : Finset (Fin 5)).powersetCard k := by
      ext S
      simp [Finset.mem_powersetCard]
    rw [hflt]
    have hconst :
        (∑ S ∈ (Finset.univ : Finset (Fin 5)).powersetCard k,
          (p / 2) ^ S.card * (1 - p) ^ (5 - S.card) *
            ∑ t ∈ Finset.range (S.card + 1), (Nat.choose S.card t : ℝ) * |maj5Val S.card t|) =
          ∑ _S ∈ (Finset.univ : Finset (Fin 5)).powersetCard k,
            ((p / 2) ^ k * (1 - p) ^ (5 - k) *
              ∑ t ∈ Finset.range (k + 1), (Nat.choose k t : ℝ) * |maj5Val k t|) := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [(Finset.mem_powersetCard.mp hS).2]
    rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [Finset.sum_congr rfl hk_congr]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, maj5Val,
    Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_zero_succ, Nat.cast_add,
    Nat.cast_one, Nat.cast_zero]
  norm_num
  ring

end MajorityFivePolynomial

/-! ### Exact Polynomial for $\Phi_p(f)$ via the $M$-Factorization (Appendix A) -/

section CounterexamplePolynomial

/-- Auxiliary sub-expression $M(z) = \frac{1}{2}(z_1 + z_3 - z_4 + z_1 z_3 z_4)$
(0-indexed as `z 0, z 2, z 3`). -/
def counterexampleM (z : Fin 5 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (z 0 + z 2 - z 3 + z 0 * z 2 * z 3)

/-- Definitional unfolding of `counterexampleM`. -/
lemma counterexampleM_def (z : Fin 5 → ℝ) :
    counterexampleM z = (1 / 2 : ℝ) * (z 0 + z 2 - z 3 + z 0 * z 2 * z 3) := by rfl

/-- On $[-1, 1]^5$, `counterexampleM` takes values in $[-1, 1]$ (since it equals the
multilinear extension of $\Maj_3(z_0, z_2, -z_3)$). -/
theorem abs_counterexampleM_le_one {z : Fin 5 → ℝ} (hz : ∀ i : Fin 5, |z i| ≤ 1) :
    |counterexampleM z| ≤ 1 := by
  have heq : counterexampleM z = multilinearExt (majorityBool 3) ![z 0, z 2, -z 3] := by
    rw [multilinearExt_majorityBool_three, counterexampleM_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [heq]
  refine abs_multilinearExt_le_one_of_isBoolValued (isBoolValued_majorityBool 3) fun i ↦ ?_
  fin_cases i
  · exact hz 0
  · exact hz 2
  · simpa using hz 3

/-- Two-coordinate erasure expectation identity: for any $p \in \mathbb{R}$ and $|m| \le 1$,
$\mathbb{E}_{z_2, z_5}\bigl[\bigl|\frac{1}{2}(-z_2 + z_5) + \frac{1}{2}(1 + z_2 z_5)m\bigr|\bigr] =
\frac{1 - 2p + 2p^2}{2} |m| + p - \frac{p^2}{2}$. -/
theorem sum_pair_factor_counterexample (p m : ℝ) (hm : |m| ≤ 1) :
    (∑ a : SignType, ∑ b : SignType,
      erasureCoordWeight p a * erasureCoordWeight p b *
        |(1 / 2 : ℝ) * (-(a : ℝ) + (b : ℝ)) + (1 / 2 : ℝ) * (1 + (a : ℝ) * (b : ℝ)) * m|) =
      (1 - 2 * p + 2 * p ^ 2) / 2 * |m| + p - p ^ 2 / 2 := by
  have h1m : 0 ≤ 1 + m := by linarith [neg_abs_le m]
  have hm1 : 0 ≤ 1 - m := by linarith [le_abs_self m]
  have ha_sum : ∀ f : SignType → ℝ, (∑ a : SignType, f a) = f 0 + f (-1) + f 1 := by
    intro f
    rw [SignType.univ_eq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    ring
  simp_rw [ha_sum]
  simp only [erasureCoordWeight_zero, erasureCoordWeight_neg, erasureCoordWeight_pos,
    SignType.coe_zero, SignType.coe_neg_one, SignType.coe_one]
  have h00 : |(1 / 2 : ℝ) * (-0 + 0) + (1 / 2 : ℝ) * (1 + 0 * 0) * m| = (1 / 2 : ℝ) * |m| := by
    have : (1 / 2 : ℝ) * (-0 + 0) + (1 / 2 : ℝ) * (1 + 0 * 0) * m = (1 / 2 : ℝ) * m := by ring
    rw [this, abs_mul, abs_of_nonneg (by norm_num)]
  have h0m1 : |(1 / 2 : ℝ) * (-0 + -1) + (1 / 2 : ℝ) * (1 + 0 * -1) * m| =
      (1 / 2 : ℝ) * (1 - m) := by
    have : (1 / 2 : ℝ) * (-0 + -1) + (1 / 2 : ℝ) * (1 + 0 * -1) * m =
        -((1 / 2 : ℝ) * (1 - m)) := by ring
    rw [this, abs_neg, abs_of_nonneg (by linarith)]
  have h0p1 : |(1 / 2 : ℝ) * (-0 + 1) + (1 / 2 : ℝ) * (1 + 0 * 1) * m| =
      (1 / 2 : ℝ) * (1 + m) := by
    have : (1 / 2 : ℝ) * (-0 + 1) + (1 / 2 : ℝ) * (1 + 0 * 1) * m =
        (1 / 2 : ℝ) * (1 + m) := by ring
    rw [this, abs_of_nonneg (by linarith)]
  have hm10 : |(1 / 2 : ℝ) * (-(-1) + 0) + (1 / 2 : ℝ) * (1 + -1 * 0) * m| =
      (1 / 2 : ℝ) * (1 + m) := by
    have : (1 / 2 : ℝ) * (-(-1) + 0) + (1 / 2 : ℝ) * (1 + -1 * 0) * m =
        (1 / 2 : ℝ) * (1 + m) := by ring
    rw [this, abs_of_nonneg (by linarith)]
  have hm1m1 : |(1 / 2 : ℝ) * (-(-1) + -1) + (1 / 2 : ℝ) * (1 + -1 * -1) * m| = |m| := by
    have : (1 / 2 : ℝ) * (-(-1) + -1) + (1 / 2 : ℝ) * (1 + -1 * -1) * m = m := by ring
    rw [this]
  have hm1p1 : |(1 / 2 : ℝ) * (-(-1) + 1) + (1 / 2 : ℝ) * (1 + -1 * 1) * m| = 1 := by
    norm_num
  have hp10 : |(1 / 2 : ℝ) * (-1 + 0) + (1 / 2 : ℝ) * (1 + 1 * 0) * m| =
      (1 / 2 : ℝ) * (1 - m) := by
    have : (1 / 2 : ℝ) * (-1 + 0) + (1 / 2 : ℝ) * (1 + 1 * 0) * m =
        -((1 / 2 : ℝ) * (1 - m)) := by ring
    rw [this, abs_neg, abs_of_nonneg (by linarith)]
  have hp1m1 : |(1 / 2 : ℝ) * (-1 + -1) + (1 / 2 : ℝ) * (1 + 1 * -1) * m| = 1 := by
    norm_num
  have hp1p1 : |(1 / 2 : ℝ) * (-1 + 1) + (1 / 2 : ℝ) * (1 + 1 * 1) * m| = |m| := by
    have : (1 / 2 : ℝ) * (-1 + 1) + (1 / 2 : ℝ) * (1 + 1 * 1) * m = m := by ring
    rw [this]
  rw [h00, h0m1, h0p1, hm10, hm1m1, hm1p1, hp10, hp1m1, hp1p1]
  ring

private lemma triple_expect_abs_m (p : ℝ) :
    (∑ c₀ : SignType, ∑ c₂ : SignType, ∑ c₃ : SignType,
      erasureCoordWeight p c₀ * erasureCoordWeight p c₂ * erasureCoordWeight p c₃ *
        |(1 / 2 : ℝ) * ((c₀ : ℝ) + (c₂ : ℝ) - (c₃ : ℝ) + (c₀ : ℝ) * (c₂ : ℝ) * (c₃ : ℝ))|) =
      3 / 2 * p - 3 / 2 * p ^ 2 + p ^ 3 := by
  have hs : ∀ f : SignType → ℝ, (∑ s : SignType, f s) = f 0 + f (-1) + f 1 := by
    intro f
    rw [SignType.univ_eq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    ring
  simp_rw [hs]
  simp only [erasureCoordWeight_zero, erasureCoordWeight_neg, erasureCoordWeight_pos,
    SignType.coe_zero, SignType.coe_neg_one, SignType.coe_one]
  norm_num
  ring

private def signFiveSplitEquiv :
    (Fin 5 → SignType) ≃ (SignType × SignType) × (SignType × SignType × SignType) where
  toFun z := ((z 1, z 4), (z 0, z 2, z 3))
  invFun q i := match i with
    | 0 => q.2.1
    | 1 => q.1.1
    | 2 => q.2.2.1
    | 3 => q.2.2.2
    | 4 => q.1.2
  left_inv z := by
    ext i
    fin_cases i <;> rfl
  right_inv q := by
    rcases q with ⟨⟨a, b⟩, ⟨c₀, c₂, c₃⟩⟩
    rfl

private lemma erasureWeight_signFiveSplit (p : ℝ) (z : Fin 5 → SignType) :
    erasureWeight p z =
      (erasureCoordWeight p (z 1) * erasureCoordWeight p (z 4)) *
        (erasureCoordWeight p (z 0) * erasureCoordWeight p (z 2) * erasureCoordWeight p (z 3)) := by
  rw [erasureWeight_def, Fin.prod_univ_five]
  ring

/-- Expectation of $|M(z)|$ over the binary erasure model:
$\mathbb{E}_z[|M(z)|] = \frac{3}{2} p - \frac{3}{2} p^2 + p^3$. -/
theorem expect_abs_counterexampleM (p : ℝ) :
    (∑ z : Fin 5 → SignType,
      erasureWeight p z * |counterexampleM (fun i ↦ (z i : ℝ))|) =
      3 / 2 * p - 3 / 2 * p ^ 2 + p ^ 3 := by
  have heq :
      (∑ z : Fin 5 → SignType, erasureWeight p z * |counterexampleM (fun i ↦ (z i : ℝ))|) =
        ∑ q : (SignType × SignType) × (SignType × SignType × SignType),
          (erasureCoordWeight p q.1.1 * erasureCoordWeight p q.1.2) *
            (erasureCoordWeight p q.2.1 * erasureCoordWeight p q.2.2.1 *
              erasureCoordWeight p q.2.2.2 *
              |(1 / 2 : ℝ) * ((q.2.1 : ℝ) + (q.2.2.1 : ℝ) - (q.2.2.2 : ℝ) +
                (q.2.1 : ℝ) * (q.2.2.1 : ℝ) * (q.2.2.2 : ℝ))|) := by
    refine Fintype.sum_equiv signFiveSplitEquiv _ _ fun z ↦ ?_
    dsimp only [signFiveSplitEquiv, Equiv.coe_fn_mk]
    rw [erasureWeight_signFiveSplit, counterexampleM_def]
    ring
  rw [heq, Fintype.sum_prod_type]
  have hswap :
      (∑ a : SignType × SignType, ∑ b : SignType × SignType × SignType,
        (erasureCoordWeight p a.1 * erasureCoordWeight p a.2) *
          (erasureCoordWeight p b.1 * erasureCoordWeight p b.2.1 * erasureCoordWeight p b.2.2 *
            |(1 / 2 : ℝ) * ((b.1 : ℝ) + (b.2.1 : ℝ) - (b.2.2 : ℝ) +
              (b.1 : ℝ) * (b.2.1 : ℝ) * (b.2.2 : ℝ))|)) =
        (∑ a : SignType × SignType, erasureCoordWeight p a.1 * erasureCoordWeight p a.2) *
          (∑ b : SignType × SignType × SignType,
            erasureCoordWeight p b.1 * erasureCoordWeight p b.2.1 * erasureCoordWeight p b.2.2 *
              |(1 / 2 : ℝ) * ((b.1 : ℝ) + (b.2.1 : ℝ) - (b.2.2 : ℝ) +
                (b.1 : ℝ) * (b.2.1 : ℝ) * (b.2.2 : ℝ))|) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have h1 :
      (∑ a : SignType × SignType, erasureCoordWeight p a.1 * erasureCoordWeight p a.2) = 1 := by
    rw [Fintype.sum_prod_type]
    simp [← Finset.mul_sum, sum_erasureCoordWeight]
  rw [hswap, h1, one_mul, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  exact triple_expect_abs_m p

/-- Exact degree-$5$ polynomial for $\Phi_p(f)$ (`counterexampleFn`):
$\Phi_p(f) = \frac{7}{4} p - \frac{11}{4} p^2 + \frac{7}{2} p^3 - \frac{5}{2} p^4 + p^5$. -/
theorem erasureObj_counterexampleFn (p : ℝ) :
    erasureObj p counterexampleFn =
      7 / 4 * p - 11 / 4 * p ^ 2 + 7 / 2 * p ^ 3 - 5 / 2 * p ^ 4 + p ^ 5 := by
  rw [erasureObj_eq_pi_sum p counterexampleFn]
  have heq :
      (∑ z : Fin 5 → SignType,
        erasureWeight p z * |multilinearExt counterexampleFn (fun i ↦ (z i : ℝ))|) =
        ∑ q : (SignType × SignType) × (SignType × SignType × SignType),
          (erasureCoordWeight p q.2.1 * erasureCoordWeight p q.2.2.1 *
            erasureCoordWeight p q.2.2.2) *
            (erasureCoordWeight p q.1.1 * erasureCoordWeight p q.1.2 *
              |(1 / 2 : ℝ) * (-(q.1.1 : ℝ) + (q.1.2 : ℝ)) +
                (1 / 2 : ℝ) * (1 + (q.1.1 : ℝ) * (q.1.2 : ℝ)) *
                  ((1 / 2 : ℝ) * ((q.2.1 : ℝ) + (q.2.2.1 : ℝ) - (q.2.2.2 : ℝ) +
                    (q.2.1 : ℝ) * (q.2.2.1 : ℝ) * (q.2.2.2 : ℝ)))|) := by
    refine Fintype.sum_equiv signFiveSplitEquiv _ _ fun z ↦ ?_
    dsimp only [signFiveSplitEquiv, Equiv.coe_fn_mk]
    rw [erasureWeight_signFiveSplit, multilinearExt_counterexampleFn]
    ring_nf
  rw [heq, Fintype.sum_prod_type, Finset.sum_comm]
  have hinner : ∀ b : SignType × SignType × SignType,
      (∑ a : SignType × SignType,
        (erasureCoordWeight p b.1 * erasureCoordWeight p b.2.1 * erasureCoordWeight p b.2.2) *
          (erasureCoordWeight p a.1 * erasureCoordWeight p a.2 *
            |(1 / 2 : ℝ) * (-(a.1 : ℝ) + (a.2 : ℝ)) +
              (1 / 2 : ℝ) * (1 + (a.1 : ℝ) * (a.2 : ℝ)) *
                ((1 / 2 : ℝ) * ((b.1 : ℝ) + (b.2.1 : ℝ) - (b.2.2 : ℝ) +
                  (b.1 : ℝ) * (b.2.1 : ℝ) * (b.2.2 : ℝ)))|)) =
        (erasureCoordWeight p b.1 * erasureCoordWeight p b.2.1 * erasureCoordWeight p b.2.2) *
          ((1 - 2 * p + 2 * p ^ 2) / 2 *
            |(1 / 2 : ℝ) * ((b.1 : ℝ) + (b.2.1 : ℝ) - (b.2.2 : ℝ) +
              (b.1 : ℝ) * (b.2.1 : ℝ) * (b.2.2 : ℝ))| +
            p - p ^ 2 / 2) := by
    intro b
    rw [← Finset.mul_sum]
    congr 1
    let z : Fin 5 → ℝ := ![b.1, 0, b.2.1, b.2.2, 0]
    have hm : |counterexampleM z| ≤ 1 := by
      refine abs_counterexampleM_le_one fun i ↦ ?_
      fin_cases i
      · dsimp [z]; cases b.1 <;> norm_num
      · dsimp [z]; norm_num
      · dsimp [z]; cases b.2.1 <;> norm_num
      · dsimp [z]; cases b.2.2 <;> norm_num
      · dsimp [z]; norm_num
    have hmz : counterexampleM z =
        (1 / 2 : ℝ) * ((b.1 : ℝ) + (b.2.1 : ℝ) - (b.2.2 : ℝ) +
          (b.1 : ℝ) * (b.2.1 : ℝ) * (b.2.2 : ℝ)) := by
      simp [counterexampleM_def, z]
    rw [hmz] at hm
    rw [Fintype.sum_prod_type]
    exact sum_pair_factor_counterexample p _ hm
  simp_rw [hinner]
  have hsplit :
      (∑ b : SignType × SignType × SignType,
        (erasureCoordWeight p b.1 * erasureCoordWeight p b.2.1 * erasureCoordWeight p b.2.2) *
          ((1 - 2 * p + 2 * p ^ 2) / 2 *
            |(1 / 2 : ℝ) * ((b.1 : ℝ) + (b.2.1 : ℝ) - (b.2.2 : ℝ) +
              (b.1 : ℝ) * (b.2.1 : ℝ) * (b.2.2 : ℝ))| +
            p - p ^ 2 / 2)) =
        (1 - 2 * p + 2 * p ^ 2) / 2 *
          (∑ b : SignType × SignType × SignType,
            erasureCoordWeight p b.1 * erasureCoordWeight p b.2.1 * erasureCoordWeight p b.2.2 *
              |(1 / 2 : ℝ) * ((b.1 : ℝ) + (b.2.1 : ℝ) - (b.2.2 : ℝ) +
                (b.1 : ℝ) * (b.2.1 : ℝ) * (b.2.2 : ℝ))|) +
          (p - p ^ 2 / 2) *
            (∑ b : SignType × SignType × SignType,
              erasureCoordWeight p b.1 * erasureCoordWeight p b.2.1 *
                erasureCoordWeight p b.2.2) := by
    have hterm : ∀ b : SignType × SignType × SignType,
        (erasureCoordWeight p b.1 * erasureCoordWeight p b.2.1 * erasureCoordWeight p b.2.2) *
          ((1 - 2 * p + 2 * p ^ 2) / 2 *
            |(1 / 2 : ℝ) * ((b.1 : ℝ) + (b.2.1 : ℝ) - (b.2.2 : ℝ) +
              (b.1 : ℝ) * (b.2.1 : ℝ) * (b.2.2 : ℝ))| +
            p - p ^ 2 / 2) =
          (1 - 2 * p + 2 * p ^ 2) / 2 *
            (erasureCoordWeight p b.1 * erasureCoordWeight p b.2.1 * erasureCoordWeight p b.2.2 *
              |(1 / 2 : ℝ) * ((b.1 : ℝ) + (b.2.1 : ℝ) - (b.2.2 : ℝ) +
                (b.1 : ℝ) * (b.2.1 : ℝ) * (b.2.2 : ℝ))|) +
            (p - p ^ 2 / 2) *
              (erasureCoordWeight p b.1 * erasureCoordWeight p b.2.1 *
                erasureCoordWeight p b.2.2) := by
      intro b
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hwt1 :
      (∑ b : SignType × SignType × SignType,
        erasureCoordWeight p b.1 * erasureCoordWeight p b.2.1 *
          erasureCoordWeight p b.2.2) = 1 := by
    simp [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum, sum_erasureCoordWeight]
  rw [hsplit, hwt1, mul_one, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [triple_expect_abs_m]
  ring

end CounterexamplePolynomial

/-! ### Main Counterexample Theorem at $p = 2/5$ (Section 2) -/

section MainCounterexample

/-- Exact evaluation $\Phi_{2/5}(f) = \frac{2689}{6250} = 0.43024$. -/
theorem erasureObj_counterexampleFn_two_fifths :
    erasureObj (2 / 5 : ℝ) counterexampleFn = 2689 / 6250 := by
  rw [erasureObj_counterexampleFn]
  norm_num

/-- Exact evaluation $\Phi_{2/5}(\Maj_5) = \frac{5363}{12500} = 0.42904$. -/
theorem erasureObj_majorityBool_five_two_fifths :
    erasureObj (2 / 5 : ℝ) (majorityBool 5) = 5363 / 12500 := by
  rw [erasureObj_majorityBool_five]
  norm_num

/-- Exact objective comparison at $p = 2/5$:
$\Phi_{2/5}(f) = 2689/6250 > 5363/12500 = \Phi_{2/5}(\Maj_5)$. -/
theorem theorem_counterexample_at_two_fifths :
    erasureObj (2 / 5 : ℝ) counterexampleFn = 2689 / 6250 ∧
      erasureObj (2 / 5 : ℝ) (majorityBool 5) = 5363 / 12500 ∧
      erasureObj (2 / 5 : ℝ) (majorityBool 5) < erasureObj (2 / 5 : ℝ) counterexampleFn := by
  refine ⟨erasureObj_counterexampleFn_two_fifths, erasureObj_majorityBool_five_two_fifths, ?_⟩
  rw [erasureObj_counterexampleFn_two_fifths, erasureObj_majorityBool_five_two_fifths]
  norm_num

/-- Majority on $5$ bits does not maximize $\Phi_{2/5}$ among unbiased Boolean functions. -/
theorem not_majorityBool_optimal_five_two_fifths :
    ¬ ∀ f : Hypercube 5 → ℝ, IsBoolValued f → isUnbiased f →
      erasureObj (2 / 5 : ℝ) f ≤ erasureObj (2 / 5 : ℝ) (majorityBool 5) := by
  intro hopt
  have hle := hopt counterexampleFn isBoolValued_counterexampleFn isUnbiased_counterexampleFn
  linarith [theorem_counterexample_at_two_fifths.2.2]

/-- No signed majority function on $5$ bits maximizes $\Phi_{2/5}$ among unbiased Boolean
functions. -/
theorem not_signedMajorityBool_optimal_five_two_fifths (ε : Hypercube 5) :
    erasureObj (2 / 5 : ℝ) (signedMajorityBool 5 ε) <
      erasureObj (2 / 5 : ℝ) counterexampleFn := by
  rw [erasureObj_signedMajorityBool]
  exact theorem_counterexample_at_two_fifths.2.2

/-- The $5$-bit counterexample function `counterexampleFn` is not a signed majority function. -/
theorem not_isSignedMajorityBool_counterexampleFn :
    ¬ isSignedMajorityBool 5 counterexampleFn := by
  intro h
  obtain ⟨ε, hε⟩ := isSignedMajorityBool_iff.mp h
  have hlt := not_signedMajorityBool_optimal_five_two_fifths ε
  rw [← hε] at hlt
  exact lt_irrefl _ hlt

end MainCounterexample

end Papers.arxiv_2510_20013
