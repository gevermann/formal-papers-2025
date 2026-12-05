module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Honghao Fu, Minglong Qin, Haochen Xu,
   Penghui Yao, "Nonlocal Games in the High-Noise Regime: Optimal Quantum Values and Rigidity",
   arXiv:2509.20350, https://arxiv.org/abs/2509.20350. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_20350/README.md.
-/

public import Papers.arxiv_2509_20350.CHSHSelfTest
public import Papers.arxiv_2509_20350.FourPOVMComm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2-out-of-`n` CHSH Game Under Noise (`arXiv:2509.20350`, §3.3)

This module formalizes Section 3.3 of Fu, Qin, Xu, and Yao (`arXiv:2509.20350`), establishing the
optimal noisy winning probability and `n`-register rigidity for the 2-out-of-`n` CHSH protocol
(`multiple-single-test`):

* `thm_two_of_n_chsh_value_upper_bound`: under `ChshNoiseModel ρ Ψ` and trace error `≤ ε_tr`,
  `S.winProb Ψ ≤ 1/2 + √2 ρ / 4 + √2 ε_tr² / (8 ρ)`.
* `lem_two_of_n_chsh_pair_violation`: conditioning on any ordered pair `(i, j)` (`i ≠ j`) and
  `z : Bool` yields an induced noisy CHSH violation `≥ 2 √2 ρ - 32 n² ε_v - 4 √2 n² ε_tr² / ρ`.
* `lem_two_of_n_chsh_cross_comm`: observables from distinct indices `i ≠ j` approximately commute,
  `‖[P_{i,u}, P_{j,v}]‖_2 ≤ 2272 n √ε`.
* `thm_two_of_n_chsh_self_test` (`thm-multiple-self-test`): full 2-out-of-`n` CHSH rigidity with
  pairwise distinct registers `s : Fin n → Fin n'` (`Function.Injective s`), single-register
  traceless binary localization, and single-qubit Pauli-extracting unitaries `U_i ∈ U(2)`.
-/

public section

namespace Papers.arxiv_2509_20350

open Matrix Finset Cslib.Quantum
open scoped BigOperators Kronecker ComplexOrder MatrixOrder

/-! ### Pair-POVM marginals, value upper bound, and conditional pair violation -/

section TwoOfNCHSHValue

/-- Marginalizing a 4-outcome pair POVM on its first coordinate yields a valid `IsObservable`. -/
theorem isObservable_pairFirstObs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : POVM (Bool × Bool) ι) : IsObservable (pairFirstObs M) := by
  let M1 : POVM Bool ι :=
    { effect := fun a => M.effect (a, false) + M.effect (a, true)
      posSemidef := fun a => (M.posSemidef (a, false)).add (M.posSemidef (a, true))
      sum_effect := by
        have hsum := M.sum_effect
        rw [Fintype.sum_prod_type] at hsum
        simp only [Fintype.sum_bool] at hsum ⊢
        rw [← hsum]; abel }
  have heq : M1.observable = pairFirstObs M := by
    rw [POVM.observable, pairFirstObs_eq]
    simp only [M1]
    abel
  rw [← heq]
  exact POVM.isObservable_observable M1

/-- Marginalizing a 4-outcome pair POVM on its second coordinate yields a valid `IsObservable`. -/
theorem isObservable_pairSecondObs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : POVM (Bool × Bool) ι) : IsObservable (pairSecondObs M) := by
  let M2 : POVM Bool ι :=
    { effect := fun b => M.effect (false, b) + M.effect (true, b)
      posSemidef := fun b => (M.posSemidef (false, b)).add (M.posSemidef (true, b))
      sum_effect := by
        have hsum := M.sum_effect
        rw [Fintype.sum_prod_type, Finset.sum_comm] at hsum
        simp only [Fintype.sum_bool] at hsum ⊢
        rw [← hsum]; abel }
  have heq : M2.observable = pairSecondObs M := by
    rw [POVM.observable, pairSecondObs_eq]
    simp only [M2]
    abel
  rw [← heq]
  exact POVM.isObservable_observable M2

private theorem TwoOfNChshStrategy.isObservable_aliceMargObs {n n' : ℕ}
    (S : TwoOfNChshStrategy n n') (i j : Fin n) (hij : i ≠ j) (x z : Bool) :
    IsObservable (S.aliceMargObs i j hij x z) := by
  rw [S.aliceMargObs_eq]; exact isObservable_pairFirstObs _

private theorem TwoOfNChshStrategy.isObservable_bobMargObs {n n' : ℕ}
    (S : TwoOfNChshStrategy n n') (i j : Fin n) (hij : i ≠ j) (y z : Bool) :
    IsObservable (S.bobMargObs i j hij y z) := by
  rw [S.bobMargObs_eq]; exact isObservable_pairFirstObs _

/-- By pair symmetry, the second marginal of `S.bobPair i j hij y z` equals
`S.bobMargObs j i hij.symm z y`. -/
theorem TwoOfNChshStrategy.pairSecondObs_bobPair {n n' : ℕ} (S : TwoOfNChshStrategy n n')
    (i j : Fin n) (hij : i ≠ j) (y z : Bool) :
    pairSecondObs (S.bobPair i j hij y z) = S.bobMargObs j i hij.symm z y := by
  rw [pairSecondObs_eq, S.bobMargObs_eq, pairFirstObs_eq,
    S.bobPair_symm i j hij y z false false, S.bobPair_symm i j hij y z true false,
    S.bobPair_symm i j hij y z false true, S.bobPair_symm i j hij y z true true]

/-- Helper: for `2 ≤ n`, the set of ordered distinct pairs in `Fin n × Fin n` is nonempty and has
cardinality at most `n²`. -/
private theorem distinctPairs_card_bounds {n : ℕ} (hn : 2 ≤ n) :
    let pairs := Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2
    0 < pairs.card ∧ pairs.card ≤ n * n := by
  intro pairs
  constructor
  · refine Finset.card_pos.mpr ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
    simp [pairs]
  · calc pairs.card ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_filter_le _ _
      _ = n * n := by simp [Fintype.card_prod]

private noncomputable def twoOfNChshPairSummand {n n' : ℕ}
    (Ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (S : TwoOfNChshStrategy n n')
    (p : Fin n × Fin n) (z : Bool) : ℝ :=
  if h : p.1 ≠ p.2 then
    (1 / 2 + chshViolation (bipartiteTensorPower n' Ψ)
      (fun x => (S.aliceSingle p.1 x).observable)
      (fun y => S.bobMargObs p.1 p.2 h y z) / 8) +
    (1 / 2 + chshViolation (bipartiteTensorPower n' Ψ)
      (fun x => S.aliceMargObs p.1 p.2 h x z)
      (fun y => (S.bobSingle p.1 y).observable) / 8)
  else 0

private theorem twoOfNChsh_winProb_eq_sum {n n' : ℕ}
    (Ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (S : TwoOfNChshStrategy n n') :
    S.winProb Ψ =
      1 / (4 * ((Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2).card : ℝ)) *
        ∑ p ∈ Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2,
          ∑ z : Bool, twoOfNChshPairSummand Ψ S p z :=
  S.winProb_eq Ψ

private theorem twoOfNChsh_winProb_le_of_summand_le {n n' : ℕ} (hn : 2 ≤ n)
    (Ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (S : TwoOfNChshStrategy n n') (M : ℝ)
    (hbound : ∀ p ∈ Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2,
      ∀ z : Bool, twoOfNChshPairSummand Ψ S p z ≤ 2 * M) :
    S.winProb Ψ ≤ M := by
  set pairs := Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2
  have hcard_pos : (0 : ℝ) < (pairs.card : ℝ) :=
    Nat.cast_pos.mpr (distinctPairs_card_bounds hn).1
  rw [twoOfNChsh_winProb_eq_sum]
  have hsum_le : ∑ p ∈ pairs, ∑ z : Bool, twoOfNChshPairSummand Ψ S p z ≤
      4 * (pairs.card : ℝ) * M := by
    calc ∑ p ∈ pairs, ∑ z : Bool, twoOfNChshPairSummand Ψ S p z
        ≤ ∑ _p ∈ pairs, ∑ _z : Bool, (2 * M) :=
          Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun z _ => hbound p hp z
      _ = 4 * (pairs.card : ℝ) * M := by simp; ring
  have h1 := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤
    1 / (4 * (pairs.card : ℝ)))
  have hrhs : 1 / (4 * (pairs.card : ℝ)) * (4 * (pairs.card : ℝ) * M) = M := by
    field_simp [hcard_pos.ne']
  linarith

private theorem twoOfNChsh_pair_branch_le {n n' : ℕ} {ρ ε_tr : ℝ}
    {Ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hΨ : ChshNoiseModel ρ Ψ)
    (S : TwoOfNChshStrategy n n') (htr : S.HasTraceBound ε_tr)
    {i j : Fin n} (hij : i ≠ j) (z : Bool) :
    (1 / 2 + chshViolation (bipartiteTensorPower n' Ψ)
      (fun x => (S.aliceSingle i x).observable)
      (fun y => S.bobMargObs i j hij y z) / 8) ≤
      1 / 2 + Real.sqrt 2 * ρ / 4 + Real.sqrt 2 * ε_tr ^ 2 / (8 * ρ) ∧
    (1 / 2 + chshViolation (bipartiteTensorPower n' Ψ)
      (fun x => S.aliceMargObs i j hij x z)
      (fun y => (S.bobSingle i y).observable) / 8) ≤
      1 / 2 + Real.sqrt 2 * ρ / 4 + Real.sqrt 2 * ε_tr ^ 2 / (8 * ρ) := by
  have htr1 : chshTraceError (fun x => (S.aliceSingle i x).observable)
      (fun y => S.bobMargObs i j hij y z) ≤ ε_tr :=
    (chshTraceError_le_iff _ _ _).mpr
      ⟨⟨htr.aliceSingle_le i false, htr.aliceSingle_le i true⟩,
       ⟨htr.bobMarg_le i j hij false z, htr.bobMarg_le i j hij true z⟩⟩
  have htr2 : chshTraceError (fun x => S.aliceMargObs i j hij x z)
      (fun y => (S.bobSingle i y).observable) ≤ ε_tr :=
    (chshTraceError_le_iff _ _ _).mpr
      ⟨⟨htr.aliceMarg_le i j hij false z, htr.aliceMarg_le i j hij true z⟩,
       ⟨htr.bobSingle_le i false, htr.bobSingle_le i true⟩⟩
  have h1 := thm_chsh_violation_upper_bound hΨ
    (fun x => POVM.isObservable_observable (S.aliceSingle i x))
    (fun y => S.isObservable_bobMargObs i j hij y z) htr1
  have h2 := thm_chsh_violation_upper_bound hΨ
    (fun x => S.isObservable_aliceMargObs i j hij x z)
    (fun y => POVM.isObservable_observable (S.bobSingle i y)) htr2
  have hdiv : (2 * Real.sqrt 2 * ρ + Real.sqrt 2 * ε_tr ^ 2 / ρ) / 8 =
      Real.sqrt 2 * ρ / 4 + Real.sqrt 2 * ε_tr ^ 2 / (8 * ρ) := by ring
  exact ⟨by linarith, by linarith⟩

/-- **Separable upper bound for 2-out-of-`n` CHSH**: if `Ψ` is separable and `2 ≤ n`, then
`S.winProb Ψ ≤ 3 / 4`. -/
theorem two_of_n_chsh_winProb_le_three_fourths_of_separable {n n' : ℕ} (hn : 2 ≤ n)
    {Ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hsep : IsSeparableState Ψ)
    (S : TwoOfNChshStrategy n n') :
    S.winProb Ψ ≤ 3 / 4 := by
  have hsep_n : IsSeparableState (bipartiteTensorPower n' Ψ) :=
    isSeparableState_bipartiteTensorPower hsep
  refine twoOfNChsh_winProb_le_of_summand_le hn Ψ S (3 / 4) fun p hp z => ?_
  have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
  simp only [twoOfNChshPairSummand]
  split_ifs
  have h1 := chshViolation_le_two_of_isSeparableState hsep_n
    (fun x => POVM.isObservable_observable (S.aliceSingle p.1 x))
    (fun y => S.isObservable_bobMargObs p.1 p.2 hne y z)
  have h2 := chshViolation_le_two_of_isSeparableState hsep_n
    (fun x => S.isObservable_aliceMargObs p.1 p.2 hne x z)
    (fun y => POVM.isObservable_observable (S.bobSingle p.1 y))
  linarith

/-- **Upper bound on 2-out-of-`n` noisy CHSH winning probability** (Section 3.3):
for `2 ≤ n`, `ChshNoiseModel ρ Ψ`, and trace error bound `≤ ε_tr`,
`S.winProb Ψ ≤ 1/2 + √2 ρ / 4 + √2 ε_tr² / (8 ρ)`. -/
theorem thm_two_of_n_chsh_value_upper_bound {n n' : ℕ} (hn : 2 ≤ n) {ρ ε_tr : ℝ}
    {Ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hΨ : ChshNoiseModel ρ Ψ)
    (S : TwoOfNChshStrategy n n') (htr : S.HasTraceBound ε_tr) :
    S.winProb Ψ ≤ 1 / 2 + Real.sqrt 2 * ρ / 4 + Real.sqrt 2 * ε_tr ^ 2 / (8 * ρ) := by
  refine twoOfNChsh_winProb_le_of_summand_le hn Ψ S _ fun p hp z => ?_
  have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
  simp only [twoOfNChshPairSummand]
  split_ifs
  have hb := twoOfNChsh_pair_branch_le hΨ S htr hne z
  linarith [hb.1, hb.2]

/-- **Conditional single-pair CHSH violation lower bound** (Section 3.3):
if `S.winProb Ψ ≥ 1/2 + √2 ρ / 4 - ε_v` (`0 ≤ ε_v`, `2 ≤ n`), then for every ordered distinct
pair `(i, j)` and `z : Bool`, the induced single CHSH violation between Alice's single observables
at index `i` and Bob's pair-marginal observables `R^{iy | (iy, jz)}` is at least
`2 √2 ρ - (32 n² ε_v + 4 √2 n² ε_tr² / ρ)`. -/
theorem lem_two_of_n_chsh_pair_violation {n n' : ℕ} (hn : 2 ≤ n) {ρ ε_v ε_tr : ℝ}
    {Ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hΨ : ChshNoiseModel ρ Ψ)
    (S : TwoOfNChshStrategy n n') (htr : S.HasTraceBound ε_tr) (hε_v : 0 ≤ ε_v)
    (hwin : 1 / 2 + Real.sqrt 2 * ρ / 4 - ε_v ≤ S.winProb Ψ)
    (i j : Fin n) (hij : i ≠ j) (z₀ : Bool) :
    let ε_v' : ℝ := 32 * (n : ℝ) ^ 2 * ε_v + 4 * Real.sqrt 2 * (n : ℝ) ^ 2 * ε_tr ^ 2 / ρ
    0 ≤ ε_v' ∧
    2 * Real.sqrt 2 * ρ - ε_v' ≤
      chshViolation (bipartiteTensorPower n' Ψ)
        (fun x => (S.aliceSingle i x).observable)
        (fun y => S.bobMargObs i j hij y z₀) := by
  intro ε_v'
  have hε_v'_nn : 0 ≤ ε_v' := by
    have hρ := hΨ.rho_pos; positivity
  refine ⟨hε_v'_nn, ?_⟩
  set pairs := Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2
  have hcard_pos : (0 : ℝ) < (pairs.card : ℝ) :=
    Nat.cast_pos.mpr (distinctPairs_card_bounds hn).1
  have hcard_le : (pairs.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h := (distinctPairs_card_bounds hn).2
    have hcast : (pairs.card : ℝ) ≤ ((n * n : ℕ) : ℝ) := Nat.cast_le.mpr h
    simpa [sq] using hcast
  set M := 1 / 2 + Real.sqrt 2 * ρ / 4 + Real.sqrt 2 * ε_tr ^ 2 / (8 * ρ)
  let f : Fin n × Fin n → Bool → ℝ := twoOfNChshPairSummand Ψ S
  have hpair_le (p : Fin n × Fin n) (hp : p ∈ pairs) (z : Bool) :=
    twoOfNChsh_pair_branch_le hΨ S htr (Finset.mem_filter.mp hp).2 z
  have hf_le (p : Fin n × Fin n) (hp : p ∈ pairs) (z : Bool) : f p z ≤ 2 * M := by
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    simp only [f, twoOfNChshPairSummand]
    split_ifs
    have h1 := (hpair_le p hp z).1
    have h2 := (hpair_le p hp z).2
    simp only [M]
    linarith
  have hsum_ge : 4 * (pairs.card : ℝ) * (1 / 2 + Real.sqrt 2 * ρ / 4 - ε_v) ≤
      ∑ p ∈ pairs, ∑ z : Bool, f p z := by
    rw [twoOfNChsh_winProb_eq_sum] at hwin
    have h1 := mul_le_mul_of_nonneg_left hwin (by positivity : (0 : ℝ) ≤ 4 * (pairs.card : ℝ))
    have hcancel : 4 * (pairs.card : ℝ) * (1 / (4 * (pairs.card : ℝ)) *
        ∑ p ∈ pairs, ∑ z : Bool, f p z) = ∑ p ∈ pairs, ∑ z : Bool, f p z := by
      field_simp [hcard_pos.ne']
    linarith
  have hij_mem : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
  have hrest_le : ∑ p ∈ pairs, ∑ z : Bool, f p z ≤
      f (i, j) z₀ + (2 * (pairs.card : ℝ) - 1) * (2 * M) := by
    rw [← Finset.add_sum_erase _ _ hij_mem]
    have h1 : ∑ z : Bool, f (i, j) z ≤ f (i, j) z₀ + 2 * M := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₀)]
      have hcard_er : (Finset.univ.erase z₀).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_bool]
      have h2 : ∑ z ∈ Finset.univ.erase z₀, f (i, j) z ≤ (Finset.univ.erase z₀).card • (2 * M) :=
        Finset.sum_le_card_nsmul _ _ _ fun z _ => hf_le (i, j) hij_mem z
      rw [hcard_er, one_nsmul] at h2; linarith
    have h2 : ∑ p ∈ pairs.erase (i, j), ∑ z : Bool, f p z ≤
        ((pairs.card : ℝ) - 1) * (4 * M) := by
      have h3 : ∑ p ∈ pairs.erase (i, j), ∑ z : Bool, f p z ≤
          ∑ _p ∈ pairs.erase (i, j), (4 * M) :=
        Finset.sum_le_sum fun p hp => by
          have hp' : p ∈ pairs := (Finset.mem_erase.mp hp).2
          rw [Fintype.sum_bool]
          linarith [hf_le p hp' true, hf_le p hp' false]
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hij_mem,
        Nat.cast_sub (distinctPairs_card_bounds hn).1, Nat.cast_one] at h3
      exact h3
    linarith
  have hB_le : (1 / 2 + chshViolation (bipartiteTensorPower n' Ψ)
      (fun x => S.aliceMargObs i j hij x z₀)
      (fun y => (S.bobSingle i y).observable) / 8) ≤ M := (hpair_le (i, j) hij_mem z₀).2
  have hf_def : f (i, j) z₀ =
      (1 / 2 + chshViolation (bipartiteTensorPower n' Ψ)
        (fun x => (S.aliceSingle i x).observable)
        (fun y => S.bobMargObs i j hij y z₀) / 8) +
      (1 / 2 + chshViolation (bipartiteTensorPower n' Ψ)
        (fun x => S.aliceMargObs i j hij x z₀)
        (fun y => (S.bobSingle i y).observable) / 8) := by
    simp only [f, twoOfNChshPairSummand]; split_ifs; rfl
  have hgap : M - (1 / 2 + chshViolation (bipartiteTensorPower n' Ψ)
      (fun x => (S.aliceSingle i x).observable)
      (fun y => S.bobMargObs i j hij y z₀) / 8) ≤
      4 * (pairs.card : ℝ) * (ε_v + Real.sqrt 2 * ε_tr ^ 2 / (8 * ρ)) := by
    have hM_diff : M - (1 / 2 + Real.sqrt 2 * ρ / 4 - ε_v) =
        ε_v + Real.sqrt 2 * ε_tr ^ 2 / (8 * ρ) := by simp only [M]; ring
    have h4 : 4 * (pairs.card : ℝ) * (M - (1 / 2 + Real.sqrt 2 * ρ / 4 - ε_v)) =
        4 * (pairs.card : ℝ) * (ε_v + Real.sqrt 2 * ε_tr ^ 2 / (8 * ρ)) := by rw [hM_diff]
    linarith
  have hgap_n : M - (1 / 2 + chshViolation (bipartiteTensorPower n' Ψ)
      (fun x => (S.aliceSingle i x).observable)
      (fun y => S.bobMargObs i j hij y z₀) / 8) ≤
      4 * (n : ℝ) ^ 2 * (ε_v + Real.sqrt 2 * ε_tr ^ 2 / (8 * ρ)) := by
    have hnn : 0 ≤ ε_v + Real.sqrt 2 * ε_tr ^ 2 / (8 * ρ) := by
      have hρ := hΨ.rho_pos; positivity
    exact hgap.trans (by nlinarith)
  have htr_nn : 0 ≤ Real.sqrt 2 * ε_tr ^ 2 / ρ := by
    have hρ := hΨ.rho_pos; positivity
  have h8 : 8 * (4 * (n : ℝ) ^ 2 * (ε_v + Real.sqrt 2 * ε_tr ^ 2 / (8 * ρ))) = ε_v' := by
    simp only [ε_v']; ring
  have hM8 : 8 * M - 4 = 2 * Real.sqrt 2 * ρ + Real.sqrt 2 * ε_tr ^ 2 / ρ := by
    simp only [M]; ring
  linarith

end TwoOfNCHSHValue

/-! ### Cross-commutation and `n`-register rigidity (`thm-multiple-self-test`) -/

section TwoOfNCHSHRigidity

/-- Helper: `ε_pair = (√2 / ρ) ε_v' + (2 / ρ²) ε_tr² ≤ 46 n² ε` for `n ≥ 2` and
`ε = ε_v / ρ + ε_tr² / ρ²`, hence `√ε_pair ≤ 7 n √ε`. -/
private theorem sqrt_eps_pair_le {n : ℕ} (hn : 2 ≤ n) {ρ ε_v ε_tr : ℝ}
    (hρ : 0 < ρ) (hε_v : 0 ≤ ε_v) :
    let ε := ε_v / ρ + ε_tr ^ 2 / ρ ^ 2
    let ε_v' := 32 * (n : ℝ) ^ 2 * ε_v + 4 * Real.sqrt 2 * (n : ℝ) ^ 2 * ε_tr ^ 2 / ρ
    let ε_pair := Real.sqrt 2 / ρ * ε_v' + 2 / ρ ^ 2 * ε_tr ^ 2
    0 ≤ ε ∧ ε_pair ≤ 46 * (n : ℝ) ^ 2 * ε ∧
    Real.sqrt ε_pair ≤ 7 * (n : ℝ) * Real.sqrt ε ∧
    Real.sqrt (2 * ε_pair) ≤ 10 * (n : ℝ) * Real.sqrt ε := by
  intro ε ε_v' ε_pair
  have hε_nn : 0 ≤ ε := by positivity
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_le : Real.sqrt 2 ≤ 23 / 16 := by nlinarith [hs2, hs2_sq]
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn2_ge4 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hpair_eq : ε_pair = 32 * Real.sqrt 2 * (n : ℝ) ^ 2 * (ε_v / ρ) +
      (8 * (n : ℝ) ^ 2 + 2) * (ε_tr ^ 2 / ρ ^ 2) := by
    simp only [ε_pair, ε_v']
    field_simp [hρ.ne']
    linear_combination 4 * (n : ℝ) ^ 2 * ε_tr ^ 2 * hs2_sq
  have hpair_le : ε_pair ≤ 46 * (n : ℝ) ^ 2 * ε := by
    rw [hpair_eq]
    have h1 : 32 * Real.sqrt 2 * (n : ℝ) ^ 2 ≤ 46 * (n : ℝ) ^ 2 := by nlinarith
    have h2 : 8 * (n : ℝ) ^ 2 + 2 ≤ 46 * (n : ℝ) ^ 2 := by nlinarith
    have hv : 0 ≤ ε_v / ρ := div_nonneg hε_v hρ.le
    have ht : 0 ≤ ε_tr ^ 2 / ρ ^ 2 := by positivity
    simp only [ε]
    nlinarith
  have hsq7 : Real.sqrt ε_pair ≤ 7 * (n : ℝ) * Real.sqrt ε := by
    rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)]
    have hpair_nn : 0 ≤ ε_pair := by positivity
    rw [Real.sq_sqrt hpair_nn, mul_pow, mul_pow, Real.sq_sqrt hε_nn]
    nlinarith
  have hsq10 : Real.sqrt (2 * ε_pair) ≤ 10 * (n : ℝ) * Real.sqrt ε := by
    rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)]
    have hpair_nn : 0 ≤ ε_pair := by positivity
    rw [Real.sq_sqrt (by positivity), mul_pow, mul_pow, Real.sq_sqrt hε_nn]
    nlinarith
  exact ⟨hε_nn, hpair_le, hsq7, hsq10⟩

/-- Helper: approximate commutation between the rotated combinations `X_y, Y_z` for distinct
indices `i ≠ j` in a near-optimal 2-out-of-`n` CHSH strategy. -/
private theorem two_of_n_chsh_XY_comm {n n' : ℕ} (hn : 2 ≤ n) {ρ ε_v ε_tr : ℝ}
    {Ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hΨ : ChshNoiseModel ρ Ψ)
    (S : TwoOfNChshStrategy n n') (htr : S.HasTraceBound ε_tr) (hε_v : 0 ≤ ε_v)
    (hwin : 1 / 2 + Real.sqrt 2 * ρ / 4 - ε_v ≤ S.winProb Ψ)
    (U V : Matrix (Fin 2) (Fin 2) ℂ) (c : Fin 4 → ℝ)
    (hU : U ∈ unitaryGroup (Fin 2) ℂ) (hV : V ∈ unitaryGroup (Fin 2) ℂ)
    (hc0 : c 0 = 1) (hc_nn : ∀ t : Fin 4, 0 ≤ c t) (hci : ∀ t : Fin 4, t ≠ 0 → c t ≤ ρ)
    (hrep : (U ⊗ₖ V) * Ψ * (U ⊗ₖ V)ᴴ =
      ((4 : ℂ)⁻¹) • ∑ t : Fin 4, (c t : ℂ) • (pauliBasis.elem t ⊗ₖ pauliConjBasis.elem t))
    {i j : Fin n} (hij : i ≠ j) (y z : Bool) :
    let ε := ε_v / ρ + ε_tr ^ 2 / ρ ^ 2
    let Un := tensorProd (fun _ : Fin n' => U)
    let Ai : Bool → Matrix (Fin n' → Fin 2) (Fin n' → Fin 2) ℂ :=
      fun x => Un * (S.aliceSingle i x).observable * Unᴴ
    let Aj : Bool → Matrix (Fin n' → Fin 2) (Fin n' → Fin 2) ℂ :=
      fun x => Un * (S.aliceSingle j x).observable * Unᴴ
    let X := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (Ai false + if y then -Ai true else Ai true)
    let Y := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (Aj false + if z then -Aj true else Aj true)
    normFrob (matComm X Y) ≤ 1136 * (n : ℝ) * Real.sqrt ε := by
  intro ε Un Ai Aj X Y
  obtain ⟨hε_nn, _, hsqrt7, hsqrt10⟩ := sqrt_eps_pair_le (ε_tr := ε_tr) hn hΨ.rho_pos hε_v
  set Vn := tensorProd (fun _ : Fin n' => V)
  have hUn : Un ∈ unitaryGroup (Fin n' → Fin 2) ℂ := tensorProd_mem_unitaryGroup fun _ => hU
  have hVn : Vn ∈ unitaryGroup (Fin n' → Fin 2) ℂ := tensorProd_mem_unitaryGroup fun _ => hV
  have hAi_obs (x : Bool) : IsObservable (Ai x) :=
    (POVM.isObservable_observable (S.aliceSingle i x)).conj_unitary hUn
  have hAj_obs (x : Bool) : IsObservable (Aj x) :=
    (POVM.isObservable_observable (S.aliceSingle j x)).conj_unitary hUn
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  obtain ⟨hε_v'_nn, hvio_i⟩ := lem_two_of_n_chsh_pair_violation hn hΨ S htr hε_v hwin i j hij z
  obtain ⟨_, hvio_j⟩ := lem_two_of_n_chsh_pair_violation hn hΨ S htr hε_v hwin j i hij.symm y
  have htr_i : chshTraceError (fun x => (S.aliceSingle i x).observable)
      (fun y' => S.bobMargObs i j hij y' z) ≤ ε_tr :=
    (chshTraceError_le_iff _ _ _).mpr
      ⟨⟨htr.aliceSingle_le i false, htr.aliceSingle_le i true⟩,
       ⟨htr.bobMarg_le i j hij false z, htr.bobMarg_le i j hij true z⟩⟩
  have htr_j : chshTraceError (fun x => (S.aliceSingle j x).observable)
      (fun z' => S.bobMargObs j i hij.symm z' y) ≤ ε_tr :=
    (chshTraceError_le_iff _ _ _).mpr
      ⟨⟨htr.aliceSingle_le j false, htr.aliceSingle_le j true⟩,
       ⟨htr.bobMarg_le j i hij.symm false y, htr.bobMarg_le j i hij.symm true y⟩⟩
  have hsc_i := prop_chsh_observable_scaling hΨ
    (fun x => POVM.isObservable_observable (S.aliceSingle i x))
    (fun y' => S.isObservable_bobMargObs i j hij y' z)
    htr_i hε_v'_nn hvio_i U V c hU hV hc0 hc_nn hci hrep
  have hsc_j := prop_chsh_observable_scaling hΨ
    (fun x => POVM.isObservable_observable (S.aliceSingle j x))
    (fun z' => S.isObservable_bobMargObs j i hij.symm z' y)
    htr_j hε_v'_nn hvio_j U V c hU hV hc0 hc_nn hci hrep
  have hanti_i := prop_chsh_almost_anticommute hΨ
    (fun x => POVM.isObservable_observable (S.aliceSingle i x))
    (fun y' => S.isObservable_bobMargObs i j hij y' z)
    htr_i hε_v'_nn hvio_i U V c hU hV hc0 hc_nn hci hrep
  have hanti_j := prop_chsh_almost_anticommute hΨ
    (fun x => POVM.isObservable_observable (S.aliceSingle j x))
    (fun z' => S.isObservable_bobMargObs j i hij.symm z' y)
    htr_j hε_v'_nn hvio_j U V c hU hV hc0 hc_nn hci hrep
  set M := S.bobPair i j hij y z
  set R₁ := S.bobMargObs i j hij y z
  set R₂ := S.bobMargObs j i hij.symm z y
  set B₁ := (Vn * R₁ * Vnᴴ)ᵀ
  set B₂ := (Vn * R₂ * Vnᴴ)ᵀ
  have hB₁_obs : IsObservable B₁ :=
    (S.isObservable_bobMargObs i j hij y z).conj_unitary hVn |>.transpose
  have hB₂_obs : IsObservable B₂ :=
    (S.isObservable_bobMargObs j i hij.symm z y).conj_unitary hVn |>.transpose
  have hVn' : Vnᴴ * Vn = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hVn
  have hVnV : Vn * Vnᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff).mp hVn
  have hR1_sq : normFrob (R₁ * R₁ - 1) ≤ 10 * (n : ℝ) * Real.sqrt ε := by
    have h1 := hsc_i.2.2.2.2.1 y
    have heq : B₁ * B₁ - 1 = (Vn * (R₁ * R₁ - 1) * Vnᴴ)ᵀ := by
      simp only [B₁, mul_sub, sub_mul, Matrix.mul_one, hVnV, transpose_sub, transpose_one,
        ← transpose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Vnᴴ Vn, hVn', Matrix.one_mul]
    rw [heq, normFrob_transpose, normFrob_conj_unitary hVn] at h1
    exact h1.trans hsqrt10
  have hR2_sq : normFrob (R₂ * R₂ - 1) ≤ 10 * (n : ℝ) * Real.sqrt ε := by
    have h1 := hsc_j.2.2.2.2.1 z
    have heq : B₂ * B₂ - 1 = (Vn * (R₂ * R₂ - 1) * Vnᴴ)ᵀ := by
      simp only [B₂, mul_sub, sub_mul, Matrix.mul_one, hVnV, transpose_sub, transpose_one,
        ← transpose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Vnᴴ Vn, hVn', Matrix.one_mul]
    rw [heq, normFrob_transpose, normFrob_conj_unitary hVn] at h1
    exact h1.trans hsqrt10
  obtain ⟨Q₁, Q₁', hQ₁, _, hQ₁_sum, _, _, hR₁_cl⟩ :=
    fact_sqrt_approx_project (S.isObservable_bobMargObs i j hij y z).isHermitian
  obtain ⟨Q₂, Q₂', hQ₂, _, hQ₂_sum, _, _, hR₂_cl⟩ :=
    fact_sqrt_approx_project (S.isObservable_bobMargObs j i hij.symm z y).isHermitian
  set E00 := M.effect (false, false)
  set E01 := M.effect (false, true)
  set E10 := M.effect (true, false)
  set E11 := M.effect (true, true)
  have hsumE : E00 + E01 + E10 + E11 = 1 := by
    have hs := M.sum_effect
    rw [Fintype.sum_prod_type] at hs
    simp only [Fintype.sum_bool] at hs
    rw [← hs]; abel
  have hR1_eq : R₁ = (E00 + E01) - (E10 + E11) := by
    simp only [R₁, S.bobMargObs_eq, pairFirstObs_eq, E00, E01, E10, E11]; abel
  have hR2_eq : R₂ = (E00 + E10) - (E01 + E11) := by
    simp only [R₂]
    rw [← S.pairSecondObs_bobPair i j hij y z, pairSecondObs_eq]
    simp only [M, E00, E01, E10, E11]; abel
  have hcl1 : normFrob (E00 + E01 - Q₁) ≤ 5 * (n : ℝ) * Real.sqrt ε := by
    have h2 : (2 : ℂ) • (E00 + E01 - Q₁) = R₁ - (Q₁ - Q₁') := by
      have h1 : E10 + E11 = 1 - (E00 + E01) := by rw [← hsumE]; abel
      have h2' : Q₁' = 1 - Q₁ := by rw [← hQ₁_sum]; abel
      rw [hR1_eq, h1, h2']
      ext a b; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
        smul_eq_mul]; ring
    have hnf := congrArg normFrob h2
    rw [normFrob_smul, show ‖(2 : ℂ)‖ = 2 by norm_num] at hnf
    have hle : normFrob (R₁ - (Q₁ - Q₁')) ≤ 10 * (n : ℝ) * Real.sqrt ε :=
      hR₁_cl.trans hR1_sq
    linarith
  have hcl2 : normFrob (E00 + E10 - Q₂) ≤ 5 * (n : ℝ) * Real.sqrt ε := by
    have h2 : (2 : ℂ) • (E00 + E10 - Q₂) = R₂ - (Q₂ - Q₂') := by
      have h1 : E01 + E11 = 1 - (E00 + E10) := by rw [← hsumE]; abel
      have h2' : Q₂' = 1 - Q₂ := by rw [← hQ₂_sum]; abel
      rw [hR2_eq, h1, h2']
      ext a b; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
        smul_eq_mul]; ring
    have hnf := congrArg normFrob h2
    rw [normFrob_smul, show ‖(2 : ℂ)‖ = 2 by norm_num] at hnf
    have hle : normFrob (R₂ - (Q₂ - Q₂')) ≤ 10 * (n : ℝ) * Real.sqrt ε :=
      hR₂_cl.trans hR2_sq
    linarith
  have hR_comm : normFrob (matComm R₁ R₂) ≤ 1000 * (n : ℝ) * Real.sqrt ε := by
    rw [hR1_eq, hR2_eq]
    have h := four_povm_marginals_comm_bound (by positivity : (0 : ℝ) ≤ 5 * (n : ℝ) * Real.sqrt ε)
      (M.posSemidef (false, false)) (M.posSemidef (false, true))
      (M.posSemidef (true, false)) (M.posSemidef (true, true))
      hsumE hQ₁ hQ₂ hcl1 hcl2
    linarith
  have hB_comm : normFrob (matComm B₁ B₂) ≤ 1000 * (n : ℝ) * Real.sqrt ε := by
    have hVnT : Vnᵀ * Vnᴴᵀ = 1 := by rw [← transpose_mul, hVn', transpose_one]
    have heq : matComm B₁ B₂ = -(Vn * matComm R₁ R₂ * Vnᴴ)ᵀ := by
      simp only [matComm_eq, B₁, B₂, transpose_sub, transpose_mul, mul_sub, sub_mul,
        Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Vnᵀ Vnᴴᵀ, hVnT, Matrix.one_mul,
        ← Matrix.mul_assoc Vnᵀ Vnᴴᵀ, hVnT, Matrix.one_mul]
      abel
    rw [heq, normFrob_neg, normFrob_transpose, normFrob_conj_unitary hVn]
    exact hR_comm
  have hB1_X : normFrob (B₁ - X) ≤ 28 * (n : ℝ) * Real.sqrt ε :=
    (hanti_i.2.2.1 y).trans (by nlinarith [hsqrt7])
  have hB2_Y : normFrob (B₂ - Y) ≤ 28 * (n : ℝ) * Real.sqrt ε :=
    (hanti_j.2.2.1 z).trans (by nlinarith [hsqrt7])
  have hmul_X (W : Matrix (Fin n' → Fin 2) (Fin n' → Fin 2) ℂ) :
      normFrob (X * W) ≤ Real.sqrt 2 * normFrob W := by
    simp only [X, Matrix.smul_mul, normFrob_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hs2), add_mul]
    have hsum : normFrob (Ai false * W + (if y then -Ai true else Ai true) * W) ≤
        2 * normFrob W := by
      calc normFrob (Ai false * W + (if y then -Ai true else Ai true) * W)
          ≤ normFrob (Ai false * W) + normFrob ((if y then -Ai true else Ai true) * W) :=
            normFrob_add_le _ _
        _ ≤ normFrob W + normFrob W := by
            refine add_le_add (normFrob_mul_le_of_isObservable_left (hAi_obs false) W) ?_
            cases y
            · simpa using normFrob_mul_le_of_isObservable_left (hAi_obs true) W
            · simpa [Matrix.neg_mul, normFrob_neg] using
                normFrob_mul_le_of_isObservable_left (hAi_obs true) W
        _ = 2 * normFrob W := by ring
    have hs2_inv2 : (Real.sqrt 2)⁻¹ * 2 = Real.sqrt 2 := by
      calc (Real.sqrt 2)⁻¹ * 2 = (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * Real.sqrt 2) := by
            rw [← sq, hs2_sq]
        _ = Real.sqrt 2 := by rw [← mul_assoc, inv_mul_cancel₀ hs2.ne', one_mul]
    calc (Real.sqrt 2)⁻¹ * normFrob (Ai false * W + (if y then -Ai true else Ai true) * W)
        ≤ (Real.sqrt 2)⁻¹ * (2 * normFrob W) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hs2.le)
      _ = Real.sqrt 2 * normFrob W := by rw [← mul_assoc, hs2_inv2]
  have hmul_Y (W : Matrix (Fin n' → Fin 2) (Fin n' → Fin 2) ℂ) :
      normFrob (Y * W) ≤ Real.sqrt 2 * normFrob W := by
    simp only [Y, Matrix.smul_mul, normFrob_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hs2), add_mul]
    have hsum : normFrob (Aj false * W + (if z then -Aj true else Aj true) * W) ≤
        2 * normFrob W := by
      calc normFrob (Aj false * W + (if z then -Aj true else Aj true) * W)
          ≤ normFrob (Aj false * W) + normFrob ((if z then -Aj true else Aj true) * W) :=
            normFrob_add_le _ _
        _ ≤ normFrob W + normFrob W := by
            refine add_le_add (normFrob_mul_le_of_isObservable_left (hAj_obs false) W) ?_
            cases z
            · simpa using normFrob_mul_le_of_isObservable_left (hAj_obs true) W
            · simpa [Matrix.neg_mul, normFrob_neg] using
                normFrob_mul_le_of_isObservable_left (hAj_obs true) W
        _ = 2 * normFrob W := by ring
    have hs2_inv2 : (Real.sqrt 2)⁻¹ * 2 = Real.sqrt 2 := by
      calc (Real.sqrt 2)⁻¹ * 2 = (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * Real.sqrt 2) := by
            rw [← sq, hs2_sq]
        _ = Real.sqrt 2 := by rw [← mul_assoc, inv_mul_cancel₀ hs2.ne', one_mul]
    calc (Real.sqrt 2)⁻¹ * normFrob (Aj false * W + (if z then -Aj true else Aj true) * W)
        ≤ (Real.sqrt 2)⁻¹ * (2 * normFrob W) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hs2.le)
      _ = Real.sqrt 2 * normFrob W := by rw [← mul_assoc, hs2_inv2]
  have hs2_le : Real.sqrt 2 ≤ 10 / 7 := by nlinarith only [hs2, hs2_sq]
  have hB1_X' : normFrob (X - B₁) ≤ 28 * (n : ℝ) * Real.sqrt ε := by
    rw [normFrob_sub_comm]; exact hB1_X
  have hB2_Y' : normFrob (Y - B₂) ≤ 28 * (n : ℝ) * Real.sqrt ε := by
    rw [normFrob_sub_comm]; exact hB2_Y
  have hp1 : normFrob (X * Y - B₁ * B₂) ≤ 68 * (n : ℝ) * Real.sqrt ε := by
    have hsplit : X * Y - B₁ * B₂ = X * (Y - B₂) + (X - B₁) * B₂ := by
      simp only [mul_sub, sub_mul]; abel
    rw [hsplit]
    have h1 : normFrob (X * (Y - B₂)) ≤ 40 * (n : ℝ) * Real.sqrt ε := by
      have h := (hmul_X (Y - B₂)).trans (mul_le_mul_of_nonneg_left hB2_Y' hs2.le)
      have hnn : 0 ≤ (n : ℝ) * Real.sqrt ε := by positivity
      nlinarith only [h, hs2_le, hnn]
    have h2 : normFrob ((X - B₁) * B₂) ≤ 28 * (n : ℝ) * Real.sqrt ε :=
      (normFrob_mul_le_of_isObservable_right hB₂_obs _).trans hB1_X'
    exact (normFrob_add_le _ _).trans (by linarith only [h1, h2])
  have hp2 : normFrob (Y * X - B₂ * B₁) ≤ 68 * (n : ℝ) * Real.sqrt ε := by
    have hsplit : Y * X - B₂ * B₁ = Y * (X - B₁) + (Y - B₂) * B₁ := by
      simp only [mul_sub, sub_mul]; abel
    rw [hsplit]
    have h1 : normFrob (Y * (X - B₁)) ≤ 40 * (n : ℝ) * Real.sqrt ε := by
      have h := (hmul_Y (X - B₁)).trans (mul_le_mul_of_nonneg_left hB1_X' hs2.le)
      have hnn : 0 ≤ (n : ℝ) * Real.sqrt ε := by positivity
      nlinarith only [h, hs2_le, hnn]
    have h2 : normFrob ((Y - B₂) * B₁) ≤ 28 * (n : ℝ) * Real.sqrt ε :=
      (normFrob_mul_le_of_isObservable_right hB₁_obs _).trans hB2_Y'
    exact (normFrob_add_le _ _).trans (by linarith only [h1, h2])
  have hsplit : matComm X Y = (X * Y - B₁ * B₂) - (Y * X - B₂ * B₁) + matComm B₁ B₂ := by
    rw [matComm_eq, matComm_eq]; abel
  rw [hsplit]
  calc normFrob ((X * Y - B₁ * B₂) - (Y * X - B₂ * B₁) + matComm B₁ B₂)
      ≤ normFrob ((X * Y - B₁ * B₂) - (Y * X - B₂ * B₁)) +
          normFrob (matComm B₁ B₂) := normFrob_add_le _ _
    _ ≤ normFrob (X * Y - B₁ * B₂) + normFrob (-(Y * X - B₂ * B₁)) +
          normFrob (matComm B₁ B₂) := by
          rw [sub_eq_add_neg]; exact add_le_add (normFrob_add_le _ _) le_rfl
    _ = normFrob (X * Y - B₁ * B₂) + normFrob (Y * X - B₂ * B₁) +
          normFrob (matComm B₁ B₂) := by rw [normFrob_neg]
    _ ≤ 1136 * (n : ℝ) * Real.sqrt ε := by linarith only [hp1, hp2, hB_comm]

/-- **Cross-commutation of observables from distinct indices** (Section 3.3, `main.tex:2900–2918`):
in a near-optimal 2-out-of-`n` CHSH strategy (`2 ≤ n`, `S.winProb Ψ ≥ 1/2 + √2 ρ / 4 - ε_v > 3/4`),
Alice's single-index observables from distinct indices `i ≠ j` approximately commute:
`‖[P_{i,u}, P_{j,v}]‖_2 ≤ 2272 n √ε`. -/
theorem lem_two_of_n_chsh_cross_comm {n n' : ℕ} (hn : 2 ≤ n) {ρ ε_v ε_tr : ℝ}
    {Ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hΨ : ChshNoiseModel ρ Ψ)
    (S : TwoOfNChshStrategy n n') (htr : S.HasTraceBound ε_tr) (hε_v : 0 ≤ ε_v)
    (hwin : 1 / 2 + Real.sqrt 2 * ρ / 4 - ε_v ≤ S.winProb Ψ)
    (hgt : 3 / 4 < 1 / 2 + Real.sqrt 2 * ρ / 4 - ε_v)
    {i j : Fin n} (hij : i ≠ j) (u v : Bool) :
    let ε := ε_v / ρ + ε_tr ^ 2 / ρ ^ 2
    normFrob (matComm (S.aliceSingle i u).observable (S.aliceSingle j v).observable) ≤
      2272 * (n : ℝ) * Real.sqrt ε := by
  intro ε
  have hnotsep : ¬ IsSeparableState Ψ := fun hsep => by
    have hle := two_of_n_chsh_winProb_le_three_fourths_of_separable hn hsep S
    linarith
  obtain ⟨U, V, c, hU, hV, hc0, _, hc1_nn, hc1_le, hc2_le, hc3_nn, hc3_le, hns_c2, hrep⟩ :=
    chshNoiseModel_epr_rep hΨ
  have hc2_nn : 0 ≤ c 2 := hns_c2 hnotsep
  rw [abs_of_nonneg hc2_nn] at hc2_le hc3_le
  have hc_nn : ∀ t : Fin 4, 0 ≤ c t := fun t => by
    fin_cases t <;> dsimp only
    · change 0 ≤ c 0; rw [hc0]; exact zero_le_one
    · exact hc1_nn
    · exact hc2_nn
    · exact hc3_nn
  have hci : ∀ t : Fin 4, t ≠ 0 → c t ≤ ρ := fun t ht => by
    fin_cases t <;> dsimp only at ht ⊢
    · exact absurd rfl ht
    · exact hc1_le
    · change c 2 ≤ ρ; linarith
    · change c 3 ≤ ρ; linarith
  set Un := tensorProd (fun _ : Fin n' => U)
  have hUn : Un ∈ unitaryGroup (Fin n' → Fin 2) ℂ := tensorProd_mem_unitaryGroup fun _ => hU
  let Ai : Bool → Matrix (Fin n' → Fin 2) (Fin n' → Fin 2) ℂ :=
    fun x => Un * (S.aliceSingle i x).observable * Unᴴ
  let Aj : Bool → Matrix (Fin n' → Fin 2) (Fin n' → Fin 2) ℂ :=
    fun x => Un * (S.aliceSingle j x).observable * Unᴴ
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let X : Bool → Matrix (Fin n' → Fin 2) (Fin n' → Fin 2) ℂ :=
    fun y => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (Ai false + if y then -Ai true else Ai true)
  let Y : Bool → Matrix (Fin n' → Fin 2) (Fin n' → Fin 2) ℂ :=
    fun z => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (Aj false + if z then -Aj true else Aj true)
  have hXY_comm (y z : Bool) : normFrob (matComm (X y) (Y z)) ≤ 1136 * (n : ℝ) * Real.sqrt ε :=
    two_of_n_chsh_XY_comm hn hΨ S htr hε_v hwin U V c hU hV hc0 hc_nn hci hrep hij y z
  -- Step 2: invert the orthogonal combinations `X_±, Y_±` to recover `[Ai u, Aj v]`.
  have hinv_A (x : Bool) : Ai x =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (X false + if x then -X true else X true) := by
    have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
      rw [← Complex.ofReal_mul]
      have : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
        field_simp [hs2.ne']; nlinarith [hs2_sq]
      rw [this]; norm_num
    cases x <;> ext a b <;>
      simp only [X, ite_true, Bool.false_eq_true, ite_false, Matrix.smul_apply, Matrix.add_apply,
        Matrix.neg_apply, smul_eq_mul]
    · linear_combination (2 * Ai false a b) * h2.symm
    · linear_combination (2 * Ai true a b) * h2.symm
  have hinv_B (x : Bool) : Aj x =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (Y false + if x then -Y true else Y true) := by
    have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
      rw [← Complex.ofReal_mul]
      have : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
        field_simp [hs2.ne']; nlinarith [hs2_sq]
      rw [this]; norm_num
    cases x <;> ext a b <;>
      simp only [Y, ite_true, Bool.false_eq_true, ite_false, Matrix.smul_apply, Matrix.add_apply,
        Matrix.neg_apply, smul_eq_mul]
    · linear_combination (2 * Aj false a b) * h2.symm
    · linear_combination (2 * Aj true a b) * h2.symm
  have hAiAj_comm : normFrob (matComm (Ai u) (Aj v)) ≤ 2272 * (n : ℝ) * Real.sqrt ε := by
    have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
      rw [sq, ← Complex.ofReal_mul]
      have : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
        field_simp [hs2.ne']; nlinarith [hs2_sq]
      rw [this]; norm_num
    let sgn (b : Bool) : ℂ := if b then -1 else 1
    have hcomm_exp : matComm (Ai u) (Aj v) =
        ((2 : ℂ)⁻¹) • ((matComm (X false) (Y false) + sgn v • matComm (X false) (Y true)) +
          (sgn u • matComm (X true) (Y false) + (sgn u * sgn v) • matComm (X true) (Y true))) := by
      rw [hinv_A u, hinv_B v, matComm_eq, matComm_eq, matComm_eq, matComm_eq, matComm_eq]
      cases u <;> cases v <;>
        simp only [sgn, ite_true, Bool.false_eq_true, ite_false, one_smul, neg_smul, mul_one,
          one_mul, neg_mul_neg, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add,
          Matrix.neg_mul, Matrix.mul_neg] <;>
        (ext a b; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
          Matrix.neg_apply, smul_eq_mul]; ring_nf; rw [h2]; ring)
    have hsgn_norm (b : Bool) : ‖sgn b‖ = 1 := by cases b <;> simp [sgn]
    rw [hcomm_exp, normFrob_smul, show ‖((2 : ℂ)⁻¹)‖ = (2 : ℝ)⁻¹ by norm_num]
    have hsum4 : normFrob ((matComm (X false) (Y false) + sgn v • matComm (X false) (Y true)) +
        (sgn u • matComm (X true) (Y false) + (sgn u * sgn v) • matComm (X true) (Y true))) ≤
        4 * (1136 * (n : ℝ) * Real.sqrt ε) := by
      calc normFrob _
          ≤ normFrob (matComm (X false) (Y false) + sgn v • matComm (X false) (Y true)) +
              normFrob (sgn u • matComm (X true) (Y false) +
                (sgn u * sgn v) • matComm (X true) (Y true)) := normFrob_add_le _ _
        _ ≤ (normFrob (matComm (X false) (Y false)) +
              normFrob (sgn v • matComm (X false) (Y true))) +
            (normFrob (sgn u • matComm (X true) (Y false)) +
              normFrob ((sgn u * sgn v) • matComm (X true) (Y true))) :=
            add_le_add (normFrob_add_le _ _) (normFrob_add_le _ _)
        _ = normFrob (matComm (X false) (Y false)) + normFrob (matComm (X false) (Y true)) +
            normFrob (matComm (X true) (Y false)) + normFrob (matComm (X true) (Y true)) := by
            simp only [normFrob_smul, norm_mul, hsgn_norm, mul_one, one_mul]; ring
        _ ≤ 4 * (1136 * (n : ℝ) * Real.sqrt ε) := by
            linarith [hXY_comm false false, hXY_comm false true, hXY_comm true false,
              hXY_comm true true]
    linarith
  have hUn' : Unᴴ * Un = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hUn
  have heq : matComm (Ai u) (Aj v) =
      Un * matComm (S.aliceSingle i u).observable (S.aliceSingle j v).observable * Unᴴ := by
    simp only [matComm_eq, Ai, Aj, mul_sub, sub_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Unᴴ Un, hUn', Matrix.one_mul,
      ← Matrix.mul_assoc Unᴴ Un, hUn', Matrix.one_mul]
  rw [heq, normFrob_conj_unitary hUn] at hAiAj_comm
  exact hAiAj_comm

/-- Quantitative qubit commutation–anti-commutation obstruction (`commute-anticommute`):
no three traceless binary `2 × 2` observables `A, B, C` can simultaneously satisfy
`‖[A, C]‖_2 ≤ η`, `‖[B, C]‖_2 ≤ η`, and `‖{A, B}‖_2 ≤ η` with `η < 1 / 2`. -/
private theorem qubit_no_simultaneous_comm_anticomm {A B C : Matrix (Fin 2) (Fin 2) ℂ} {η : ℝ}
    (hA : IsTracelessBinary A) (hB : IsTracelessBinary B) (hC : IsTracelessBinary C)
    (hAC : normFrob (matComm A C) ≤ η) (hBC : normFrob (matComm B C) ≤ η)
    (hAB : normFrob (matAnticomm A B) ≤ η) (hη : η < 1 / 2) : False := by
  have hη_nn : 0 ≤ η := (normFrob_nonneg _).trans hAB
  set a := TauCeti.pauliCoord A
  set b := TauCeti.pauliCoord B
  set c := TauCeti.pauliCoord C
  have hAp : A = TauCeti.pauli a :=
    (TauCeti.pauli_pauliCoord hA.isBinary.isHermitian hA.trace_eq_zero).symm
  have hBp : B = TauCeti.pauli b :=
    (TauCeti.pauli_pauliCoord hB.isBinary.isHermitian hB.trace_eq_zero).symm
  have hCp : C = TauCeti.pauli c :=
    (TauCeti.pauli_pauliCoord hC.isBinary.isHermitian hC.trace_eq_zero).symm
  have hunit (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : IsTracelessBinary M)
      (v : Fin 3 → ℝ) (hv : M = TauCeti.pauli v) : v ⬝ᵥ v = 1 := by
    have hnf : normFrob M ^ 2 = 1 := by
      rw [normFrob_sq, hsInner_eq, hM.isBinary.isHermitian.eq, hM.isBinary.mul_self,
        normTrace_one, Complex.one_re]
    rwa [hv, normFrob_pauli_sq] at hnf
  have ha1 : a ⬝ᵥ a = 1 := hunit A hA a hAp
  have hb1 : b ⬝ᵥ b = 1 := hunit B hB b hBp
  have hc1 : c ⬝ᵥ c = 1 := hunit C hC c hCp
  have hcomm_sq (u w : Fin 3 → ℝ) (hu : u ⬝ᵥ u = 1) (hw : w ⬝ᵥ w = 1) :
      normFrob (matComm (TauCeti.pauli u) (TauCeti.pauli w)) ^ 2 = 4 * (1 - (u ⬝ᵥ w) ^ 2) := by
    rw [matComm_pauli, normFrob_smul, mul_pow, normFrob_pauli_sq]
    have h2i : ‖(2 : ℂ) * Complex.I‖ = 2 := by simp
    have hlag : (u ⨯₃ w) ⬝ᵥ (u ⨯₃ w) = (u ⬝ᵥ u) * (w ⬝ᵥ w) - (u ⬝ᵥ w) ^ 2 := by
      simp only [crossProduct, LinearMap.mk₂_apply, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      ring
    rw [h2i, hlag, hu, hw]; ring
  have hac_sq : 1 - (a ⬝ᵥ c) ^ 2 ≤ η ^ 2 / 4 := by
    have h := (sq_le_sq₀ (normFrob_nonneg _) hη_nn).mpr hAC
    rw [hAp, hCp, hcomm_sq a c ha1 hc1] at h; linarith
  have hbc_sq : 1 - (b ⬝ᵥ c) ^ 2 ≤ η ^ 2 / 4 := by
    have h := (sq_le_sq₀ (normFrob_nonneg _) hη_nn).mpr hBC
    rw [hBp, hCp, hcomm_sq b c hb1 hc1] at h; linarith
  have hab_le : |a ⬝ᵥ b| ≤ η / 2 := by
    rw [hAp, hBp, normFrob_matAnticomm_pauli] at hAB; linarith
  let ap : Fin 3 → ℝ := a - (a ⬝ᵥ c) • c
  let bp : Fin 3 → ℝ := b - (b ⬝ᵥ c) • c
  have hap_sq : ap ⬝ᵥ ap = 1 - (a ⬝ᵥ c) ^ 2 := by
    have h : ap ⬝ᵥ ap = a ⬝ᵥ a - 2 * (a ⬝ᵥ c) * (a ⬝ᵥ c) + (a ⬝ᵥ c) ^ 2 * (c ⬝ᵥ c) := by
      simp only [ap, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [h, ha1, hc1]; ring
  have hbp_sq : bp ⬝ᵥ bp = 1 - (b ⬝ᵥ c) ^ 2 := by
    have h : bp ⬝ᵥ bp = b ⬝ᵥ b - 2 * (b ⬝ᵥ c) * (b ⬝ᵥ c) + (b ⬝ᵥ c) ^ 2 * (c ⬝ᵥ c) := by
      simp only [bp, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [h, hb1, hc1]; ring
  have hdot_split : a ⬝ᵥ b = (a ⬝ᵥ c) * (b ⬝ᵥ c) + ap ⬝ᵥ bp := by
    have h : ap ⬝ᵥ bp = a ⬝ᵥ b - (a ⬝ᵥ c) * (b ⬝ᵥ c) - (b ⬝ᵥ c) * (a ⬝ᵥ c) +
        (a ⬝ᵥ c) * (b ⬝ᵥ c) * (c ⬝ᵥ c) := by
      simp only [ap, bp, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      ring
    rw [h, hc1]; ring
  have hab_perp : |ap ⬝ᵥ bp| ≤ η ^ 2 / 4 := by
    have h1 : |ap ⬝ᵥ bp| ≤ (ap ⬝ᵥ ap + bp ⬝ᵥ bp) / 2 := by
      simp only [dotProduct, Fin.sum_univ_three]
      have htri : |ap 0 * bp 0 + ap 1 * bp 1 + ap 2 * bp 2| ≤
          |ap 0 * bp 0| + |ap 1 * bp 1| + |ap 2 * bp 2| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      have h0 : |ap 0 * bp 0| ≤ (ap 0 ^ 2 + bp 0 ^ 2) / 2 := by
        rw [abs_mul]; nlinarith [sq_nonneg (|ap 0| - |bp 0|), sq_abs (ap 0), sq_abs (bp 0)]
      have h1' : |ap 1 * bp 1| ≤ (ap 1 ^ 2 + bp 1 ^ 2) / 2 := by
        rw [abs_mul]; nlinarith [sq_nonneg (|ap 1| - |bp 1|), sq_abs (ap 1), sq_abs (bp 1)]
      have h2' : |ap 2 * bp 2| ≤ (ap 2 ^ 2 + bp 2 ^ 2) / 2 := by
        rw [abs_mul]; nlinarith [sq_nonneg (|ap 2| - |bp 2|), sq_abs (ap 2), sq_abs (bp 2)]
      linarith
    linarith [hap_sq, hbp_sq]
  have hprod_ge : 1 - η ^ 2 / 4 ≤ |(a ⬝ᵥ c) * (b ⬝ᵥ c)| := by
    have h1 : 0 ≤ 1 - η ^ 2 / 4 := by nlinarith
    have hsq : (1 - η ^ 2 / 4) ^ 2 ≤ |(a ⬝ᵥ c) * (b ⬝ᵥ c)| ^ 2 := by
      rw [sq_abs, mul_pow, sq]
      exact mul_le_mul (by linarith) (by linarith) h1 (sq_nonneg _)
    nlinarith [abs_nonneg ((a ⬝ᵥ c) * (b ⬝ᵥ c))]
  have hdot_ge : 1 - η ^ 2 / 2 ≤ |a ⬝ᵥ b| := by
    rw [hdot_split]
    have htri := abs_sub_abs_le_abs_sub ((a ⬝ᵥ c) * (b ⬝ᵥ c)) (-(ap ⬝ᵥ bp))
    rw [sub_neg_eq_add, abs_neg] at htri
    linarith
  nlinarith

/-- Helper: localize a single index `i : Fin n` of a near-optimal 2-out-of-`n` CHSH strategy to a
register `si : Fin n'` with traceless binary observables `Pl` and Pauli-aligning unitary `Ui`. -/
private theorem two_of_n_chsh_localize_index {n n' : ℕ} [NeZero n'] (hn : 2 ≤ n) {ρ ε_v ε_tr : ℝ}
    {Ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hΨ : ChshNoiseModel ρ Ψ)
    (S : TwoOfNChshStrategy n n') (htr : S.HasTraceBound ε_tr) (hε_v : 0 ≤ ε_v)
    (hwin : 1 / 2 + Real.sqrt 2 * ρ / 4 - ε_v ≤ S.winProb Ψ)
    (hsmall : (n : ℝ) * Real.sqrt (ε_v / ρ + ε_tr ^ 2 / ρ ^ 2) * (1 - ρ)⁻¹ ≤ 1 / 70000)
    (U0 V0 : Matrix (Fin 2) (Fin 2) ℂ) (c0 : Fin 4 → ℝ)
    (hU0 : U0 ∈ unitaryGroup (Fin 2) ℂ) (hV0 : V0 ∈ unitaryGroup (Fin 2) ℂ)
    (hc0_0 : c0 0 = 1) (hc_nn : ∀ t : Fin 4, 0 ≤ c0 t) (hci : ∀ t : Fin 4, t ≠ 0 → c0 t ≤ ρ)
    (hrep0 : (U0 ⊗ₖ V0) * Ψ * (U0 ⊗ₖ V0)ᴴ =
      ((4 : ℂ)⁻¹) • ∑ t : Fin 4, (c0 t : ℂ) • (pauliBasis.elem t ⊗ₖ pauliConjBasis.elem t))
    (i : Fin n) :
    let γ := (1 - ρ)⁻¹
    let ε := ε_v / ρ + ε_tr ^ 2 / ρ ^ 2
    ∃ (si : Fin n') (Pl : Bool → Matrix (Fin 2) (Fin 2) ℂ) (Ui : Matrix (Fin 2) (Fin 2) ℂ),
      (∀ x, IsTracelessBinary (Pl x)) ∧
      (∀ x, normFrob ((S.aliceSingle i x).observable - embedAt si (Pl x)) ≤
        7301 * (n : ℝ) * Real.sqrt ε * γ) ∧
      normFrob (matAnticomm (Pl false) (Pl true)) ≤ 29365 * (n : ℝ) * Real.sqrt ε * γ ∧
      Ui ∈ unitaryGroup (Fin 2) ℂ ∧
      Ui * Pl false * Uiᴴ = pauliZ₂ ∧
      normFrob (Ui * Pl true * Uiᴴ - pauliX₂) ≤ 29365 * (n : ℝ) * Real.sqrt ε * γ ∧
      normFrob (embedAt si Ui * (S.aliceSingle i false).observable * (embedAt si Ui)ᴴ -
        embedAt si pauliZ₂) ≤ 7301 * (n : ℝ) * Real.sqrt ε * γ ∧
      normFrob (embedAt si Ui * (S.aliceSingle i true).observable * (embedAt si Ui)ᴴ -
        embedAt si pauliX₂) ≤ 36666 * (n : ℝ) * Real.sqrt ε * γ := by
  intro γ ε
  have h1mρ : 0 < 1 - ρ := by linarith [hΨ.rho_lt_one]
  have hγ_ge1 : 1 ≤ γ := (one_le_inv₀ h1mρ).mpr (by linarith [hΨ.rho_pos])
  set c' : Fin (Fintype.card (Fin 2) ^ 2) → ℝ := fun t => c0 t
  have hc0' : c' StandardONB.zeroIdx = 1 := by
    have h0 : (⟨(StandardONB.zeroIdx (ι := Fin 2)).val,
        by rw [StandardONB.zeroIdx_val]; omega⟩ : Fin 4) = 0 := Fin.ext StandardONB.zeroIdx_val
    change c0 (StandardONB.zeroIdx (ι := Fin 2)) = 1
    exact (congrArg c0 h0).trans hc0_0
  have hc_nn' (t : Fin (Fintype.card (Fin 2) ^ 2)) : 0 ≤ c' t := hc_nn _
  have hci' (t : Fin (Fintype.card (Fin 2) ^ 2)) (ht : t ≠ StandardONB.zeroIdx) : c' t ≤ ρ := by
    have hval : t.val ≠ 0 := fun h0 => ht (Fin.ext (by rw [h0, StandardONB.zeroIdx_val]))
    have hlt : t.val < 4 := by simpa [Fintype.card_fin] using t.isLt
    exact hci ⟨t.val, hlt⟩ fun h => hval (congrArg Fin.val h)
  obtain ⟨hε_nn, _, hsqrt7, _⟩ := sqrt_eps_pair_le (ε_tr := ε_tr) hn hΨ.rho_pos hε_v
  set Un := tensorProd (fun _ : Fin n' => U0)
  have hUn : Un ∈ unitaryGroup (Fin n' → Fin 2) ℂ := tensorProd_mem_unitaryGroup fun _ => hU0
  have hU0' : U0ᴴ ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact (mem_unitaryGroup_iff').mp hU0
  have hUn' : Unᴴ ∈ unitaryGroup (Fin n' → Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact (mem_unitaryGroup_iff').mp hUn
  obtain ⟨j, hij⟩ : ∃ j : Fin n, i ≠ j := by
    by_cases hi0 : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
  obtain ⟨hε_v'_nn, hvio_i⟩ :=
    lem_two_of_n_chsh_pair_violation hn hΨ S htr hε_v hwin i j hij false
  have htr_i : chshTraceError (fun x => (S.aliceSingle i x).observable)
      (fun y => S.bobMargObs i j hij y false) ≤ ε_tr :=
    (chshTraceError_le_iff _ _ _).mpr
      ⟨⟨htr.aliceSingle_le i false, htr.aliceSingle_le i true⟩,
       ⟨htr.bobMarg_le i j hij false false, htr.bobMarg_le i j hij true false⟩⟩
  obtain ⟨hεp_nn, hA_sc, _, hA_bin, _, _, _⟩ := prop_chsh_observable_scaling hΨ
    (fun x => POVM.isObservable_observable (S.aliceSingle i x))
    (fun y => S.isObservable_bobMargObs i j hij y false)
    htr_i hε_v'_nn hvio_i U0 V0 c0 hU0 hV0 hc0_0 hc_nn hci hrep0
  obtain ⟨_, _, _, hP_anti, _⟩ := prop_chsh_almost_anticommute hΨ
    (fun x => POVM.isObservable_observable (S.aliceSingle i x))
    (fun y => S.isObservable_bobMargObs i j hij y false)
    htr_i hε_v'_nn hvio_i U0 V0 c0 hU0 hV0 hc0_0 hc_nn hci hrep0
  let A : Bool → Matrix (Fin n' → Fin 2) (Fin n' → Fin 2) ℂ :=
    fun x => Un * (S.aliceSingle i x).observable * Unᴴ
  have hA_obs (x : Bool) : IsObservable (A x) :=
    (POVM.isObservable_observable (S.aliceSingle i x)).conj_unitary hUn
  have htrA (x : Bool) : |(normTrace (A x)).re| ≤ ε_tr := by
    rw [normTrace_conj_unitary hUn]; exact htr.aliceSingle_le i x
  have hε_tr_le : 2 * ε_tr ^ 2 ≤ ρ ^ 2 *
      (Real.sqrt 2 / ρ * (32 * (n : ℝ) ^ 2 * ε_v + 4 * Real.sqrt 2 * (n : ℝ) ^ 2 * ε_tr ^ 2 / ρ) +
        2 / ρ ^ 2 * ε_tr ^ 2) := by
    have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h1 : ρ ^ 2 * (Real.sqrt 2 / ρ *
          (32 * (n : ℝ) ^ 2 * ε_v + 4 * Real.sqrt 2 * (n : ℝ) ^ 2 * ε_tr ^ 2 / ρ) +
          2 / ρ ^ 2 * ε_tr ^ 2) =
        Real.sqrt 2 * ρ * (32 * (n : ℝ) ^ 2 * ε_v +
          4 * Real.sqrt 2 * (n : ℝ) ^ 2 * ε_tr ^ 2 / ρ) +
        2 * ε_tr ^ 2 := by
      field_simp [hΨ.rho_pos.ne']
    have h2 : 0 ≤ Real.sqrt 2 * ρ *
        (32 * (n : ℝ) ^ 2 * ε_v + 4 * Real.sqrt 2 * (n : ℝ) ^ 2 * ε_tr ^ 2 / ρ) :=
      mul_nonneg (mul_pos hs2 hΨ.rho_pos).le hε_v'_nn
    linarith
  obtain ⟨k0, M0, hM0, hcl0⟩ := lem_chsh_single_observable_localization hΨ.rho_pos hΨ.rho_lt_one
    hεp_nn c' hc0' hc_nn' hci' (hA_obs false) (htrA false) hε_tr_le (hA_sc false) (hA_bin false)
  obtain ⟨k1, M1, hM1, hcl1⟩ := lem_chsh_single_observable_localization hΨ.rho_pos hΨ.rho_lt_one
    hεp_nn c' hc0' hc_nn' hci' (hA_obs true) (htrA true) hε_tr_le (hA_sc true) (hA_bin true)
  have hcl0' : normFrob (A false - embedAt k0 M0) ≤ 7301 * (n : ℝ) * Real.sqrt ε * γ :=
    hcl0.trans (by
      have h := mul_le_mul_of_nonneg_right hsqrt7 (inv_pos.mpr h1mρ).le
      linarith)
  have hcl1' : normFrob (A true - embedAt k1 M1) ≤ 7301 * (n : ℝ) * Real.sqrt ε * γ :=
    hcl1.trans (by
      have h := mul_le_mul_of_nonneg_right hsqrt7 (inv_pos.mpr h1mρ).le
      linarith)
  have hUn1 : Unᴴ * Un = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hUn
  have hA_anti : normFrob (matAnticomm (A false) (A true)) ≤ 161 * (n : ℝ) * Real.sqrt ε := by
    have heq : matAnticomm (A false) (A true) =
        Un * matAnticomm (S.aliceSingle i false).observable (S.aliceSingle i true).observable *
          Unᴴ := by
      simp only [matAnticomm_eq, A, mul_add, add_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Unᴴ Un, hUn1, Matrix.one_mul,
        ← Matrix.mul_assoc Unᴴ Un, hUn1, Matrix.one_mul]
    rw [heq, normFrob_conj_unitary hUn]
    exact hP_anti.trans (by linarith [hsqrt7])
  have hn_le_γ : (n : ℝ) * Real.sqrt ε ≤ (n : ℝ) * Real.sqrt ε * γ := by
    have hnn : 0 ≤ (n : ℝ) * Real.sqrt ε := by positivity
    nlinarith
  have hk_eq : k0 = k1 := lem_chsh_same_register (hA_obs false) (hA_obs true)
    hM0.isBinary hM1.isBinary hcl0' hcl1' hA_anti (by linarith)
  subst hk_eq
  let Pl : Bool → Matrix (Fin 2) (Fin 2) ℂ := fun x => U0ᴴ * (if x then M1 else M0) * U0
  have hPl_tb (x : Bool) : IsTracelessBinary (Pl x) := by
    cases x
    · simpa only [Pl, Bool.false_eq_true, ite_false, conjTranspose_conjTranspose] using
        hM0.conj_unitary hU0'
    · simpa only [Pl, ite_true, conjTranspose_conjTranspose] using hM1.conj_unitary hU0'
  have hPl_cl (x : Bool) : normFrob ((S.aliceSingle i x).observable - embedAt k0 (Pl x)) ≤
      7301 * (n : ℝ) * Real.sqrt ε * γ := by
    have hconj_emb : Unᴴ * embedAt k0 (if x then M1 else M0) * Un = embedAt k0 (Pl x) := by
      have hU01 : U0ᴴ * U0 = 1 := by
        simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hU0
      rw [embedAt_eq, embedAt_eq]
      simp only [Un, tensorProd_conjTranspose, tensorProd_mul]
      congr 1; funext t
      by_cases ht : t = k0
      · subst ht; simp [Pl]
      · simp [ht, hU01]
    have hUn_id : Unᴴ * A x * Un = (S.aliceSingle i x).observable := by
      simp only [A, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Unᴴ Un, hUn1, Matrix.one_mul, Matrix.mul_one]
    have hdiff : (S.aliceSingle i x).observable - embedAt k0 (Pl x) =
        Unᴴ * (A x - embedAt k0 (if x then M1 else M0)) * Un := by
      rw [mul_sub, sub_mul, hUn_id, hconj_emb]
    rw [hdiff]
    have hnf := normFrob_conj_unitary hUn' (A x - embedAt k0 (if x then M1 else M0))
    rw [conjTranspose_conjTranspose] at hnf
    rw [hnf]
    cases x
    · exact hcl0'
    · exact hcl1'
  have hPl_anti : normFrob (matAnticomm (Pl false) (Pl true)) ≤
      29365 * (n : ℝ) * Real.sqrt ε * γ := by
    have hE0 := isObservable_embedAt_of_isBinary k0 (hPl_tb false).isBinary
    have hE1 := isObservable_embedAt_of_isBinary k0 (hPl_tb true).isBinary
    have hm1 : normFrob ((S.aliceSingle i false).observable * (S.aliceSingle i true).observable -
        embedAt k0 (Pl false) * embedAt k0 (Pl true)) ≤
        2 * (7301 * (n : ℝ) * Real.sqrt ε * γ) :=
      (fact_approx_multiply (POVM.isObservable_observable (S.aliceSingle i false)) hE1).trans
        (by linarith [hPl_cl false, hPl_cl true])
    have hm2 : normFrob ((S.aliceSingle i true).observable * (S.aliceSingle i false).observable -
        embedAt k0 (Pl true) * embedAt k0 (Pl false)) ≤
        2 * (7301 * (n : ℝ) * Real.sqrt ε * γ) :=
      (fact_approx_multiply (POVM.isObservable_observable (S.aliceSingle i true)) hE0).trans
        (by linarith [hPl_cl false, hPl_cl true])
    have hdiff : normFrob (matAnticomm (S.aliceSingle i false).observable
          (S.aliceSingle i true).observable - embedAt k0 (matAnticomm (Pl false) (Pl true))) ≤
        4 * (7301 * (n : ℝ) * Real.sqrt ε * γ) := by
      have heq : matAnticomm (S.aliceSingle i false).observable
            (S.aliceSingle i true).observable - embedAt k0 (matAnticomm (Pl false) (Pl true)) =
          ((S.aliceSingle i false).observable * (S.aliceSingle i true).observable -
            embedAt k0 (Pl false) * embedAt k0 (Pl true)) +
          ((S.aliceSingle i true).observable * (S.aliceSingle i false).observable -
            embedAt k0 (Pl true) * embedAt k0 (Pl false)) := by
        rw [matAnticomm_eq, matAnticomm_eq, embedAt_add, embedAt_mul_same, embedAt_mul_same]; abel
      rw [heq]; exact (normFrob_add_le _ _).trans (by linarith)
    have htri : normFrob (embedAt k0 (matAnticomm (Pl false) (Pl true))) ≤
        normFrob (matAnticomm (S.aliceSingle i false).observable
          (S.aliceSingle i true).observable) +
        normFrob (matAnticomm (S.aliceSingle i false).observable
          (S.aliceSingle i true).observable - embedAt k0 (matAnticomm (Pl false) (Pl true))) := by
      have heq : embedAt k0 (matAnticomm (Pl false) (Pl true)) =
          matAnticomm (S.aliceSingle i false).observable (S.aliceSingle i true).observable +
            -(matAnticomm (S.aliceSingle i false).observable (S.aliceSingle i true).observable -
              embedAt k0 (matAnticomm (Pl false) (Pl true))) := by abel
      have h := normFrob_add_le
        (matAnticomm (S.aliceSingle i false).observable (S.aliceSingle i true).observable)
        (-(matAnticomm (S.aliceSingle i false).observable (S.aliceSingle i true).observable -
          embedAt k0 (matAnticomm (Pl false) (Pl true))))
      rw [← heq, normFrob_neg] at h
      exact h
    rw [normFrob_embedAt] at htri
    have hP_anti' : normFrob (matAnticomm (S.aliceSingle i false).observable
        (S.aliceSingle i true).observable) ≤ 161 * (n : ℝ) * Real.sqrt ε :=
      hP_anti.trans (by linarith [hsqrt7])
    linarith
  obtain ⟨Ui, hUi, hUiZ, hUiX⟩ := fact_anti_commute_to_ZX (hPl_tb false) (hPl_tb true)
  have hUik : embedAt k0 Ui ∈ unitaryGroup (Fin n' → Fin 2) ℂ := by
    rw [embedAt_eq]
    exact tensorProd_mem_unitaryGroup fun t => by
      by_cases ht : t = k0
      · subst ht; simpa using hUi
      · simp [ht, one_mem]
  refine ⟨k0, Pl, Ui, hPl_tb, hPl_cl, hPl_anti, hUi, hUiZ, hUiX.trans hPl_anti, ?_, ?_⟩
  · have heq : embedAt k0 Ui * (S.aliceSingle i false).observable * (embedAt k0 Ui)ᴴ -
        embedAt k0 pauliZ₂ =
        embedAt k0 Ui * ((S.aliceSingle i false).observable - embedAt k0 (Pl false)) *
          (embedAt k0 Ui)ᴴ := by
      rw [mul_sub, sub_mul, embedAt_conjTranspose, embedAt_mul_same, embedAt_mul_same, hUiZ]
    rw [heq, normFrob_conj_unitary hUik]; exact hPl_cl false
  · have htri := normFrob_sub_le
      (embedAt k0 Ui * (S.aliceSingle i true).observable * (embedAt k0 Ui)ᴴ)
      (embedAt k0 (Ui * Pl true * Uiᴴ)) (embedAt k0 pauliX₂)
    have h1 : normFrob (embedAt k0 Ui * (S.aliceSingle i true).observable * (embedAt k0 Ui)ᴴ -
        embedAt k0 (Ui * Pl true * Uiᴴ)) =
        normFrob ((S.aliceSingle i true).observable - embedAt k0 (Pl true)) := by
      have heq : embedAt k0 Ui * (S.aliceSingle i true).observable * (embedAt k0 Ui)ᴴ -
          embedAt k0 (Ui * Pl true * Uiᴴ) =
          embedAt k0 Ui * ((S.aliceSingle i true).observable - embedAt k0 (Pl true)) *
            (embedAt k0 Ui)ᴴ := by
        rw [mul_sub, sub_mul, embedAt_conjTranspose, embedAt_mul_same, embedAt_mul_same]
      rw [heq, normFrob_conj_unitary hUik]
    have h2 : normFrob (embedAt k0 (Ui * Pl true * Uiᴴ) - embedAt k0 pauliX₂) =
        normFrob (Ui * Pl true * Uiᴴ - pauliX₂) := by
      rw [← embedAt_sub, normFrob_embedAt]
    rw [h1, h2] at htri
    linarith [hPl_cl true, hUiX, hPl_anti]

/-- **2-out-of-`n` CHSH rigidity theorem** (`thm-multiple-self-test`, Theorem 3.3):
if Alice and Bob share `n'` copies of `Ψ` (`ChshNoiseModel ρ Ψ`, `2 ≤ n`, `1 ≤ n'`) and win the
2-out-of-`n` CHSH game with probability at least `1/2 + √2 ρ / 4 - ε_v > 3/4` (`0 ≤ ε_v`) and
trace error `≤ ε_tr`, setting `γ = (1 - ρ)⁻¹` and `ε = ε_v / ρ + ε_tr² / ρ²`, whenever
`n · √ε · γ ≤ 1 / 70000`, there exist:
1. Pairwise distinct register indices `s : Fin n → Fin n'` (`Function.Injective s`) and traceless
   binary single-qubit observables `P_loc : Fin n → Bool → Matrix (Fin 2) (Fin 2) ℂ` such that
   `‖P_{i,x} - P_loc(i, x)^{(s i)}‖_2 ≤ 7301 n √ε γ` for all `i : Fin n`, `x : Bool`;
2. Single-qubit unitaries `U : Fin n → Matrix (Fin 2) (Fin 2) ℂ` (`U i ∈ U(2)`) such that
   `U i * P_loc i false * (U i)ᴴ = Z`,
   `‖U i * P_loc i true * (U i)ᴴ - X‖_2 ≤ 29365 n √ε γ`,
   `‖U_i^{(s i)} P_{i,0} (U_i^{(s i)})ᴴ - Z^{(s i)}‖_2 ≤ 7301 n √ε γ`, and
   `‖U_i^{(s i)} P_{i,1} (U_i^{(s i)})ᴴ - X^{(s i)}‖_2 ≤ 36666 n √ε γ`. -/
theorem thm_two_of_n_chsh_self_test {n n' : ℕ} [NeZero n'] (hn : 2 ≤ n) {ρ ε_v ε_tr : ℝ}
    {Ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hΨ : ChshNoiseModel ρ Ψ)
    (S : TwoOfNChshStrategy n n') (htr : S.HasTraceBound ε_tr) (hε_v : 0 ≤ ε_v)
    (hwin : 1 / 2 + Real.sqrt 2 * ρ / 4 - ε_v ≤ S.winProb Ψ)
    (hgt : 3 / 4 < 1 / 2 + Real.sqrt 2 * ρ / 4 - ε_v)
    (hsmall : (n : ℝ) * Real.sqrt (ε_v / ρ + ε_tr ^ 2 / ρ ^ 2) * (1 - ρ)⁻¹ ≤ 1 / 70000) :
    let γ := (1 - ρ)⁻¹
    let ε := ε_v / ρ + ε_tr ^ 2 / ρ ^ 2
    ∃ (s : Fin n → Fin n')
      (P_loc : Fin n → Bool → Matrix (Fin 2) (Fin 2) ℂ)
      (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ),
      Function.Injective s ∧
      (∀ i x, IsTracelessBinary (P_loc i x)) ∧
      (∀ i x, normFrob ((S.aliceSingle i x).observable - embedAt (s i) (P_loc i x)) ≤
        7301 * (n : ℝ) * Real.sqrt ε * γ) ∧
      (∀ i, U i ∈ unitaryGroup (Fin 2) ℂ) ∧
      (∀ i, U i * P_loc i false * (U i)ᴴ = pauliZ₂) ∧
      (∀ i, normFrob (U i * P_loc i true * (U i)ᴴ - pauliX₂) ≤
        29365 * (n : ℝ) * Real.sqrt ε * γ) ∧
      (∀ i, normFrob (embedAt (s i) (U i) * (S.aliceSingle i false).observable *
          (embedAt (s i) (U i))ᴴ - embedAt (s i) pauliZ₂) ≤ 7301 * (n : ℝ) * Real.sqrt ε * γ) ∧
      (∀ i, normFrob (embedAt (s i) (U i) * (S.aliceSingle i true).observable *
          (embedAt (s i) (U i))ᴴ - embedAt (s i) pauliX₂) ≤
        36666 * (n : ℝ) * Real.sqrt ε * γ) := by
  intro γ ε
  have h1mρ : 0 < 1 - ρ := by linarith [hΨ.rho_lt_one]
  have hγ_ge1 : 1 ≤ γ := (one_le_inv₀ h1mρ).mpr (by linarith [hΨ.rho_pos])
  have hnotsep : ¬ IsSeparableState Ψ := fun hsep => by
    have hle := two_of_n_chsh_winProb_le_three_fourths_of_separable hn hsep S
    linarith
  obtain ⟨U0, V0, c0, hU0, hV0, hc0_0, _, hc1_nn, hc1_le, hc2_le, hc3_nn, hc3_le, hns_c2, hrep0⟩ :=
    chshNoiseModel_epr_rep hΨ
  have hc2_nn : 0 ≤ c0 2 := hns_c2 hnotsep
  rw [abs_of_nonneg hc2_nn] at hc2_le hc3_le
  have hc_nn : ∀ t : Fin 4, 0 ≤ c0 t := fun t => by
    fin_cases t <;> dsimp only
    · change 0 ≤ c0 0; rw [hc0_0]; exact zero_le_one
    · exact hc1_nn
    · exact hc2_nn
    · exact hc3_nn
  have hci : ∀ t : Fin 4, t ≠ 0 → c0 t ≤ ρ := fun t ht => by
    fin_cases t <;> dsimp only at ht ⊢
    · exact absurd rfl ht
    · exact hc1_le
    · change c0 2 ≤ ρ; linarith
    · change c0 3 ≤ ρ; linarith
  have hloc_each (i : Fin n) :=
    two_of_n_chsh_localize_index hn hΨ S htr hε_v hwin hsmall U0 V0 c0 hU0 hV0 hc0_0 hc_nn hci
      hrep0 i
  choose s P_loc U hP_tb hP_cl hP_anti hU_mem hUZ hUX hGlobZ hGlobX using hloc_each
  -- Step 2: prove `Function.Injective s` using cross-commutation + qubit obstruction.
  have hs_inj : Function.Injective s := by
    intro i j hsij
    by_contra hij
    have hloc_comm (u : Bool) : normFrob (matComm (P_loc i u) (P_loc j false)) ≤
        31476 * (n : ℝ) * Real.sqrt ε * γ := by
      have hglob := lem_two_of_n_chsh_cross_comm hn hΨ S htr hε_v hwin hgt hij u false
      have hEi := isObservable_embedAt_of_isBinary (s i) (hP_tb i u).isBinary
      have hEj := isObservable_embedAt_of_isBinary (s i) (hP_tb j false).isBinary
      have hcl_j : normFrob ((S.aliceSingle j false).observable - embedAt (s i) (P_loc j false)) ≤
          7301 * (n : ℝ) * Real.sqrt ε * γ := hsij ▸ hP_cl j false
      have hm1 : normFrob ((S.aliceSingle i u).observable * (S.aliceSingle j false).observable -
          embedAt (s i) (P_loc i u) * embedAt (s i) (P_loc j false)) ≤
          2 * (7301 * (n : ℝ) * Real.sqrt ε * γ) :=
        (fact_approx_multiply (POVM.isObservable_observable (S.aliceSingle i u)) hEj).trans
          (by linarith [hP_cl i u, hcl_j])
      have hm2 : normFrob ((S.aliceSingle j false).observable * (S.aliceSingle i u).observable -
          embedAt (s i) (P_loc j false) * embedAt (s i) (P_loc i u)) ≤
          2 * (7301 * (n : ℝ) * Real.sqrt ε * γ) :=
        (fact_approx_multiply (POVM.isObservable_observable (S.aliceSingle j false)) hEi).trans
          (by linarith [hP_cl i u, hcl_j])
      have hdiff : normFrob (matComm (S.aliceSingle i u).observable
            (S.aliceSingle j false).observable -
            embedAt (s i) (matComm (P_loc i u) (P_loc j false))) ≤
          4 * (7301 * (n : ℝ) * Real.sqrt ε * γ) := by
        have heq : matComm (S.aliceSingle i u).observable (S.aliceSingle j false).observable -
              embedAt (s i) (matComm (P_loc i u) (P_loc j false)) =
            ((S.aliceSingle i u).observable * (S.aliceSingle j false).observable -
              embedAt (s i) (P_loc i u) * embedAt (s i) (P_loc j false)) -
            ((S.aliceSingle j false).observable * (S.aliceSingle i u).observable -
              embedAt (s i) (P_loc j false) * embedAt (s i) (P_loc i u)) := by
          rw [matComm_eq, matComm_eq, embedAt_sub, embedAt_mul_same, embedAt_mul_same]; abel
        rw [heq, sub_eq_add_neg]
        exact (normFrob_add_le _ _).trans (by rw [normFrob_neg]; linarith)
      have htri : normFrob (embedAt (s i) (matComm (P_loc i u) (P_loc j false))) ≤
          normFrob (matComm (S.aliceSingle i u).observable (S.aliceSingle j false).observable) +
          normFrob (matComm (S.aliceSingle i u).observable (S.aliceSingle j false).observable -
            embedAt (s i) (matComm (P_loc i u) (P_loc j false))) := by
        have heq : embedAt (s i) (matComm (P_loc i u) (P_loc j false)) =
            matComm (S.aliceSingle i u).observable (S.aliceSingle j false).observable +
              -(matComm (S.aliceSingle i u).observable (S.aliceSingle j false).observable -
                embedAt (s i) (matComm (P_loc i u) (P_loc j false))) := by abel
        have h := normFrob_add_le
          (matComm (S.aliceSingle i u).observable (S.aliceSingle j false).observable)
          (-(matComm (S.aliceSingle i u).observable (S.aliceSingle j false).observable -
            embedAt (s i) (matComm (P_loc i u) (P_loc j false))))
        rw [← heq, normFrob_neg] at h
        exact h
      rw [normFrob_embedAt] at htri
      have h1 : (n : ℝ) * Real.sqrt ε ≤ (n : ℝ) * Real.sqrt ε * γ := by
        have hnn : 0 ≤ (n : ℝ) * Real.sqrt ε := by positivity
        nlinarith
      linarith
    exact qubit_no_simultaneous_comm_anticomm (hP_tb i false) (hP_tb i true) (hP_tb j false)
      (hloc_comm false) (hloc_comm true)
      ((hP_anti i).trans (by
        have hnn : 0 ≤ (n : ℝ) * Real.sqrt ε * γ := by
          have := inv_pos.mpr h1mρ; positivity
        linarith))
      (by linarith)
  exact ⟨s, P_loc, U, hs_inj, hP_tb, hP_cl, hU_mem, hUZ, hUX, hGlobZ, hGlobX⟩

end TwoOfNCHSHRigidity

end Papers.arxiv_2509_20350
