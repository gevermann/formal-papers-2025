module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia G. Berloff, "Exact Spin Elimination
   for Quadratic and k-Local Ising Optimization", arXiv:2505.07163,
   https://arxiv.org/abs/2505.07163. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_07163.Defs
public import PaperLib.LinearAlgebra.Matrix.WalshHadamard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# General Exact Spin Elimination Theory and the Fast Walsh–Hadamard Transform

This module formalizes Section 1 (Eq. `ising`), Section 2 (Eqs. `eq:H_general`,
`eq:H_alternative`, `eq:local-block`, `WH`, locality preservation/reduction, ground-state
recovery, degeneracy, and order independence from Section 6 `main.tex:781`), and Appendix A.1
(Fast Walsh–Hadamard Transform butterfly algorithm and worked `3`-spin example, Eq. `p3`,
`main.tex:817-823`) of Natalia G. Berloff, *Exact Spin Elimination for Quadratic and k-Local
Ising Optimization* (`arXiv:2505.07163`).

## Main results

* `Papers.arxiv_2505_07163.existsUnique_hamiltonian_eval`: unique multilinear representation of
  any real function on `{±1}^ι` (Section 2, `main.tex:158-172`).
* `Papers.arxiv_2505_07163.neg_abs_eq_walsh_expansion`: Walsh–Hadamard expansion of `-|P(s)|`
  (Section 2, Eq. `WH`).
* `Papers.arxiv_2505_07163.IsingHamiltonian.groundEnergy_eliminate`,
  `groundEnergy_eliminateSub`, `isGroundState_backMap_of_isGroundState_eliminate`,
  `isGroundState_eliminate_of_isGroundState`, `spin_eq_optimalSpin_of_isGroundState_of_ne_zero`,
  `isGroundState_update_both_of_localPoly_eq_zero`: exact ground-state preservation, back-mapping,
  and degeneracy characterization under spin elimination.
* `Papers.arxiv_2505_07163.IsingHamiltonian.eliminate_comm`, `eliminateSet_insert`,
  `groundEnergy_eliminateSet`: order independence and exact multi-spin elimination.
* `Papers.arxiv_2505_07163.IsingHamiltonian.isKLocal_eliminate`,
  `isKLocal_eliminate_of_even_localPoly`, `locality_reduction_k_local_subgraph`: exact locality
  preservation and locality-reduction theorems.
* `Papers.arxiv_2505_07163.fwht_eq_sylvesterHadamard_mulVec` and
  `fwht_div_two_pow_eq_fourierCoeff`: correctness of the recursive butterfly FWHT via
  `Matrix.sylvesterHadamard` (`PaperLib.LinearAlgebra.Matrix.WalshHadamard`), plus the worked
  `3`-spin example in Appendix A.1 (Eq. `p3`).
-/

public section

namespace Papers.arxiv_2505_07163

open Cslib.BitString

/-! ### Representation equivalences (Eqs. `ising`, `eq:H_general`, `eq:H_alternative`) -/

/-- Conventional 2-local Ising Hamiltonian `H(s) = ∑_{i, j < i} J_{ij} s_i s_j + ∑_i χ_i s_i`
(Section 1, Eq. `ising`, `main.tex:70-72`). -/
noncomputable def conventionalTwoLocalHamiltonian (N : ℕ) (J : Fin N → Fin N → ℝ)
    (χ : Fin N → ℝ) : IsingHamiltonian (Fin N) :=
  IsingHamiltonian.ofFun fun s =>
    (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => j < i),
      J i j * signVal (s i) * signVal (s j)) +
    ∑ i : Fin N, χ i * signVal (s i)

/-- The conventional 2-local Ising Hamiltonian evaluates to Eq. `ising`. -/
theorem conventionalTwoLocalHamiltonian_eval (N : ℕ) (J : Fin N → Fin N → ℝ) (χ : Fin N → ℝ)
    (s : Fin N → Bool) :
    (conventionalTwoLocalHamiltonian N J χ).eval s =
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => j < i),
        J i j * signVal (s i) * signVal (s j)) +
      ∑ i : Fin N, χ i * signVal (s i) :=
  IsingHamiltonian.eval_ofFun _ s

/-- The conventional 2-local Ising Hamiltonian is strictly 2-local. -/
theorem conventionalTwoLocalHamiltonian_isTwoLocal (N : ℕ) (J : Fin N → Fin N → ℝ)
    (χ : Fin N → ℝ) :
    (conventionalTwoLocalHamiltonian N J χ).IsKLocal 2 := by
  rw [IsingHamiltonian.isKLocal_iff]
  intro S hS
  rw [conventionalTwoLocalHamiltonian, IsingHamiltonian.ofFun_coeff, fourierCoeff_add] at hS
  have hterm1 : fourierCoeff
      (fun s : Fin N → Bool =>
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => j < i),
          J i j * signVal (s i) * signVal (s j)) S =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => j < i),
        J i j * (if ({i, j} : Finset (Fin N)) = S then 1 else 0) := by
    have hrew : (fun s : Fin N → Bool =>
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => j < i),
          J i j * signVal (s i) * signVal (s j)) =
        fun s : Fin N → Bool =>
          ∑ i : Fin N, (1 : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Fin N => j < i),
            J i j * chi ℝ {i, j} s := by
      funext s
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [one_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : i ≠ j := ne_of_gt (Finset.mem_filter.mp hj).2
      rw [chi_eq_prod_signVal, Finset.prod_pair hne, mul_assoc]
    rw [hrew, fourierCoeff_sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_mul]
    have hsub : (fun s : Fin N → Bool =>
        ∑ j ∈ Finset.univ.filter (fun j : Fin N => j < i), J i j * chi ℝ {i, j} s) =
        fun s : Fin N → Bool =>
          ∑ j : Fin N, (if j < i then J i j else 0) * chi ℝ {i, j} s := by
      funext s
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    rw [hsub, fourierCoeff_sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => by by_cases hji : j < i <;> simp [hji, fourierCoeff_chi]
  have hterm2 : fourierCoeff
      (fun s : Fin N → Bool => ∑ i : Fin N, χ i * signVal (s i)) S =
      ∑ i : Fin N, χ i * (if ({i} : Finset (Fin N)) = S then 1 else 0) := by
    have hrew : (fun s : Fin N → Bool => ∑ i : Fin N, χ i * signVal (s i)) =
        fun s : Fin N → Bool => ∑ i : Fin N, χ i * chi ℝ {i} s := by
      funext s
      refine Finset.sum_congr rfl fun i _ => by rw [chi_singleton]
    rw [hrew, fourierCoeff_sum_mul]
    refine Finset.sum_congr rfl fun i _ => by rw [fourierCoeff_chi]
  rw [hterm1, hterm2] at hS
  by_contra hgt
  have hlt : 2 < S.card := Nat.lt_of_not_le hgt
  have h1 : (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => j < i),
      J i j * (if ({i, j} : Finset (Fin N)) = S then (1 : ℝ) else 0)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    have hne : ({i, j} : Finset (Fin N)) ≠ S := by
      intro heq
      rw [← heq] at hlt
      have hcard : ({i, j} : Finset (Fin N)).card ≤ 2 := Finset.card_le_two
      omega
    simp [hne]
  have h2 : (∑ i : Fin N, χ i * (if ({i} : Finset (Fin N)) = S then (1 : ℝ) else 0)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : ({i} : Finset (Fin N)) ≠ S := by
      intro heq
      rw [← heq] at hlt
      have hcard : ({i} : Finset (Fin N)).card = 1 := Finset.card_singleton i
      omega
    simp [hne]
  rw [h1, h2, add_zero] at hS
  exact hS rfl

/-- Term-indexed Hamiltonian `H(s) = ∑_{m=1}^M c_m ∏_{j ∈ S_m} s_j`
(Section 2, Eq. `eq:H_alternative`, `main.tex:128-138`). -/
def termIndexedHamiltonian {ι : Type*} [DecidableEq ι] {M : ℕ}
    (c : Fin M → ℝ) (S : Fin M → Finset ι) : IsingHamiltonian ι where
  coeff T := ∑ m ∈ Finset.univ.filter (fun m : Fin M => S m = T), c m

/-- Equivalence between `termIndexedHamiltonian` and the explicit term sum
(Section 2, Eq. `eq:H_alternative`). -/
theorem termIndexedHamiltonian_eval {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (c : Fin M → ℝ) (S : Fin M → Finset ι) (s : ι → Bool) :
    (termIndexedHamiltonian c S).eval s =
      ∑ m : Fin M, c m * ∏ j ∈ S m, signVal (s j) := by
  rw [IsingHamiltonian.eval_eq_sum_chi]
  unfold termIndexedHamiltonian
  simp only [Finset.sum_mul]
  have hcongr :
      ∑ T : Finset ι, ∑ m ∈ Finset.univ.filter (fun m : Fin M => S m = T), c m * chi ℝ T s =
      ∑ T : Finset ι, ∑ m ∈ Finset.univ.filter (fun m : Fin M => S m = T),
        c m * ∏ j ∈ S m, signVal (s j) := by
    refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun m hm => ?_
    rw [← (Finset.mem_filter.mp hm).2, chi_eq_prod_signVal]
  rw [hcongr]
  exact Finset.sum_fiberwise_of_maps_to (g := S) (fun _ _ => Finset.mem_univ _)
    (fun m => c m * ∏ j ∈ S m, signVal (s j))

/-- If every indexed subset has cardinality at most `k`, then `termIndexedHamiltonian` is
`k`-local. -/
theorem termIndexedHamiltonian_isKLocal {ι : Type*} [DecidableEq ι] {M k : ℕ}
    (c : Fin M → ℝ) (S : Fin M → Finset ι) (hk : ∀ m : Fin M, (S m).card ≤ k) :
    (termIndexedHamiltonian c S).IsKLocal k := by
  rw [IsingHamiltonian.isKLocal_iff]
  intro T hT
  by_contra hgt
  have hempty : Finset.univ.filter (fun m : Fin M => S m = T) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro m _ hEq
    exact hgt (hEq ▸ hk m)
  apply hT
  simp [termIndexedHamiltonian, hempty]

/-! ### Unique multilinear representation and Walsh–Hadamard expansion (Eq. `WH`) -/

section Multilinear

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Every real-valued function `F` on `{±1}^ι` admits a unique multilinear representation
(Section 2, `main.tex:158-172`). -/
theorem existsUnique_hamiltonian_eval (F : (ι → Bool) → ℝ) :
    ∃! H : IsingHamiltonian ι, H.eval = F := by
  classical
  refine ⟨IsingHamiltonian.ofFun F, funext (IsingHamiltonian.eval_ofFun F), ?_⟩
  intro H hH
  exact IsingHamiltonian.eq_of_eval_eq fun s => by
    rw [congrFun hH s, IsingHamiltonian.eval_ofFun]

/-- Explicit Walsh–Hadamard expansion of `-|P(s)|` (Section 2, Eq. `WH`, `main.tex:176-187`). -/
theorem neg_abs_eq_walsh_expansion (P : (ι → Bool) → ℝ) (s : ι → Bool) :
    -|P s| = -(1 / (2 : ℝ) ^ Fintype.card ι) *
      ∑ S : Finset ι, (∑ σ : ι → Bool, |P σ| * chi ℝ S σ) * chi ℝ S s := by
  have h := sum_fourierCoeff_mul_chi (fun σ : ι → Bool => -|P σ|) s
  rw [← h]
  simp only [fourierCoeff_eq_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hneg : ∑ x : ι → Bool, -|P x| * chi ℝ S x = -∑ x : ι → Bool, |P x| * chi ℝ S x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hneg]
  ring

/-- If `P` is either even or odd under global spin flip `s ↦ !s`, then `-|P|` has zero
Walsh–Hadamard coefficient on every subset of odd cardinality (Section 2, `main.tex:192,223`). -/
theorem fourierCoeff_neg_abs_eq_zero_of_odd_card {P : (ι → Bool) → ℝ}
    (hP : (∀ s, P (fun i => !s i) = P s) ∨ (∀ s, P (fun i => !s i) = -P s))
    {S : Finset ι} (hS : Odd S.card) :
    fourierCoeff (fun s => -|P s|) S = 0 := by
  refine fourierCoeff_eq_zero_of_odd_card (fun s => ?_) hS
  rcases hP with heven | hodd
  · rw [heven]
  · rw [hodd, abs_neg]

end Multilinear

/-! ### Exact single-spin and multi-spin elimination theorems -/

namespace IsingHamiltonian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Updating spin `a` does not change `(H.eliminate a).eval`. -/
theorem eliminate_eval_update (H : IsingHamiltonian ι) (a : ι) (s : ι → Bool) (b : Bool) :
    (H.eliminate a).eval (Function.update s a b) = (H.eliminate a).eval s := by
  simp only [eliminate_eval, remEval_update, localPoly_update]

/-- Pointwise minimization characterization: `(H.eliminate a).eval s` is the minimum of `H.eval`
over the two choices `s_a = +1` (`false`) and `s_a = -1` (`true`). -/
theorem eliminate_eval_eq_min (H : IsingHamiltonian ι) (a : ι) (s : ι → Bool) :
    (H.eliminate a).eval s =
      min (H.eval (Function.update s a false)) (H.eval (Function.update s a true)) := by
  rw [eliminate_eval, eval_eq_remEval_add_localPoly H a, eval_eq_remEval_add_localPoly H a]
  simp only [remEval_update, localPoly_update, Function.update_self, signVal_false, signVal_true,
    one_mul, neg_one_mul]
  rcases le_total 0 (H.localPoly a s) with h | h
  · rw [abs_of_nonneg h, min_eq_right (by linarith)]
    ring
  · rw [abs_of_nonpos h, min_eq_left (by linarith)]
    ring

/-- The reduced Hamiltonian is a pointwise lower bound on `H`. -/
theorem eliminate_eval_le (H : IsingHamiltonian ι) (a : ι) (s : ι → Bool) :
    (H.eliminate a).eval s ≤ H.eval s := by
  rw [eliminate_eval, eval_eq_remEval_add_localPoly H a, sub_eq_add_neg]
  exact add_le_add_right ((isSpin_signVal (s a)).neg_abs_le_mul (H.localPoly a s)) _

/-- `(H.eliminate a).eval s` equals `H.eval (H.backMap a s)`. -/
theorem eliminate_eval_eq_eval_backMap (H : IsingHamiltonian ι) (a : ι) (s : ι → Bool) :
    (H.eliminate a).eval s = H.eval (H.backMap a s) := by
  rw [eliminate_eval, eval_backMap]

/-- Any function independent of coordinate `a` has zero Fourier coefficient on every subset
containing `a`. -/
private theorem fourierCoeff_eq_zero_of_mem_of_update_eq {F : (ι → Bool) → ℝ} {a : ι}
    (hF : ∀ s b, F (Function.update s a b) = F s) {S : Finset ι} (ha : a ∈ S) :
    fourierCoeff F S = 0 := by
  rw [fourierCoeff_eq_sum]
  have hsum : ∑ x : ι → Bool, F x * chi ℝ S x = 0 := by
    refine Finset.sum_involution (fun x _ => Function.update x a (!x a)) ?_ ?_ ?_ ?_
    · intro x _
      rw [hF x (!x a), chi_update_of_mem ha]
      have horig : chi ℝ S x = (-1 : ℝ) ^ (x a).toNat * chi ℝ (S.erase a) x := by
        simpa [Function.update_eq_self] using chi_update_of_mem (R := ℝ) ha x (x a)
      rw [horig]
      cases x a <;> simp
    · intro x _ _ heq
      have hx := congrFun heq a
      simp at hx
    · intro x _
      exact Finset.mem_univ _
    · intro x _
      funext i
      by_cases hi : i = a
      · subst hi; simp
      · simp [hi]
  rw [hsum, zero_div]

/-- Eliminating spin `a` annihilates every coupling coefficient whose subset contains `a`. -/
theorem eliminate_coeff_of_mem (H : IsingHamiltonian ι) {a : ι} {S : Finset ι} (ha : a ∈ S) :
    (H.eliminate a).coeff S = 0 := by
  rw [eliminate_coeff]
  exact fourierCoeff_eq_zero_of_mem_of_update_eq (fun s b => by
    simp only [remEval_update, localPoly_update]) ha

/-- Exact ground-state energy preservation under single-spin elimination
(Section 2, `main.tex:152-155`). -/
theorem groundEnergy_eliminate (H : IsingHamiltonian ι) (a : ι) :
    (H.eliminate a).groundEnergy = H.groundEnergy := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := H.exists_eval_eq_groundEnergy
    calc (H.eliminate a).groundEnergy ≤ (H.eliminate a).eval s := (H.eliminate a).groundEnergy_le s
      _ ≤ H.eval s := H.eliminate_eval_le a s
      _ = H.groundEnergy := hs
  · obtain ⟨s, hs⟩ := (H.eliminate a).exists_eval_eq_groundEnergy
    calc H.groundEnergy ≤ H.eval (H.backMap a s) := H.groundEnergy_le _
      _ = (H.eliminate a).eval s := (H.eliminate_eval_eq_eval_backMap a s).symm
      _ = (H.eliminate a).groundEnergy := hs

/-- Exact ground-state energy preservation for the `(N - 1)`-spin restriction `H.eliminateSub a`. -/
theorem groundEnergy_eliminateSub (H : IsingHamiltonian ι) (a : ι) :
    (H.eliminateSub a).groundEnergy = H.groundEnergy := by
  rw [← H.groundEnergy_eliminate a]
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := (H.eliminate a).exists_eval_eq_groundEnergy
    let s' : {i : ι // i ≠ a} → Bool := fun x => s x.1
    have hEq : (fun i => if h : i = a then false else s' ⟨i, h⟩) = Function.update s a false := by
      funext i
      by_cases hi : i = a
      · subst hi; simp
      · simp [hi, s']
    calc (H.eliminateSub a).groundEnergy ≤ (H.eliminateSub a).eval s' :=
          (H.eliminateSub a).groundEnergy_le s'
      _ = (H.eliminate a).eval (Function.update s a false) := by rw [eliminateSub_eval, hEq]
      _ = (H.eliminate a).eval s := H.eliminate_eval_update a s false
      _ = (H.eliminate a).groundEnergy := hs
  · obtain ⟨s', hs'⟩ := (H.eliminateSub a).exists_eval_eq_groundEnergy
    calc (H.eliminate a).groundEnergy
        ≤ (H.eliminate a).eval (fun i => if h : i = a then false else s' ⟨i, h⟩) :=
          (H.eliminate a).groundEnergy_le _
      _ = (H.eliminateSub a).eval s' := (H.eliminateSub_eval a s').symm
      _ = (H.eliminateSub a).groundEnergy := hs'

/-- Forward ground-state preservation: every ground state of `H` is a ground state of
`H.eliminate a`. -/
theorem isGroundState_eliminate_of_isGroundState {H : IsingHamiltonian ι} {a : ι}
    {s : ι → Bool} (hs : H.IsGroundState s) :
    (H.eliminate a).IsGroundState s := by
  rw [isGroundState_iff_eval_eq_groundEnergy] at hs ⊢
  rw [groundEnergy_eliminate]
  refine le_antisymm ?_ ?_
  · exact (H.eliminate_eval_le a s).trans_eq hs
  · rw [← groundEnergy_eliminate H a]
    exact (H.eliminate a).groundEnergy_le s

/-- At any ground state `s` of `H`, the local block attains its minimum `-|P(s_nbr)|`. -/
theorem signVal_mul_localPoly_eq_neg_abs_of_isGroundState {H : IsingHamiltonian ι} {a : ι}
    {s : ι → Bool} (hs : H.IsGroundState s) :
    signVal (s a) * H.localPoly a s = -|H.localPoly a s| := by
  have hle : H.eval s ≤ H.eval (H.backMap a s) := (isGroundState_iff _ _).mp hs (H.backMap a s)
  have hge : H.eval (H.backMap a s) ≤ H.eval s := by
    rw [← eliminate_eval_eq_eval_backMap]
    exact H.eliminate_eval_le a s
  have heq : H.eval s = H.eval (H.backMap a s) := le_antisymm hle hge
  rw [eval_eq_remEval_add_localPoly H a s, eval_backMap] at heq
  linarith

/-- Whenever `P(s_nbr) ≠ 0`, any ground state `s` of `H` must satisfy `s_a = -sgn(P(s_nbr))`
(Section 2, `main.tex:153-154`). -/
theorem spin_eq_optimalSpin_of_isGroundState_of_ne_zero {H : IsingHamiltonian ι} {a : ι}
    {s : ι → Bool} (hs : H.IsGroundState s) (hne : H.localPoly a s ≠ 0) :
    s a = H.optimalSpin a s := by
  have hmin := signVal_mul_localPoly_eq_neg_abs_of_isGroundState (a := a) hs
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hopt : H.optimalSpin a s = false := (H.optimalSpin_eq_false_iff a s).mpr hlt.le
    rw [hopt]
    cases hsa : s a
    · rfl
    · rw [hsa, signVal_true, neg_one_mul, abs_of_neg hlt] at hmin
      linarith
  · have hopt : H.optimalSpin a s = true := (H.optimalSpin_eq_true_iff a s).mpr hgt
    rw [hopt]
    cases hsa : s a
    · rw [hsa, signVal_false, one_mul, abs_of_pos hgt] at hmin
      linarith
    · rfl

/-- Exact backward ground-state recovery: if `s` is a ground state of `H.eliminate a`, then
`H.backMap a s` is a ground state of `H` (Section 2, `main.tex:153-154`). -/
theorem isGroundState_backMap_of_isGroundState_eliminate {H : IsingHamiltonian ι} {a : ι}
    {s : ι → Bool} (hs : (H.eliminate a).IsGroundState s) :
    H.IsGroundState (H.backMap a s) := by
  rw [isGroundState_iff_eval_eq_groundEnergy] at hs ⊢
  rw [← eliminate_eval_eq_eval_backMap, hs, groundEnergy_eliminate]

/-- Degeneracy characterization: if `s` is a ground state of `H.eliminate a` and
`P(s_nbr) = 0`, then both orientations `s_a = ±1` yield ground states of `H`
(Section 2, `main.tex:154`). -/
theorem isGroundState_update_both_of_localPoly_eq_zero {H : IsingHamiltonian ι} {a : ι}
    {s : ι → Bool} (hs : (H.eliminate a).IsGroundState s) (hzero : H.localPoly a s = 0)
    (b : Bool) :
    H.IsGroundState (Function.update s a b) := by
  rw [isGroundState_iff_eval_eq_groundEnergy] at hs ⊢
  rw [eval_eq_remEval_add_localPoly H a, remEval_update, localPoly_update, hzero, mul_zero,
    add_zero, ← groundEnergy_eliminate H a, ← hs, eliminate_eval, hzero, abs_zero, sub_zero]

/-- Order independence of exact spin elimination (Section 6, `main.tex:781`): eliminating `a`
then `b` yields the exact same Hamiltonian as eliminating `b` then `a`. -/
theorem eliminate_comm (H : IsingHamiltonian ι) (a b : ι) :
    (H.eliminate a).eliminate b = (H.eliminate b).eliminate a := by
  apply eq_of_eval_eq
  intro s
  simp only [eliminate_eval_eq_min]
  by_cases hab : a = b
  · subst hab
    simp only [Function.update_idem]
  · have hcomm : ∀ x y : Bool,
        Function.update (Function.update s a x) b y =
          Function.update (Function.update s b y) a x := fun x y =>
      Function.update_comm hab x y s
    simp only [hcomm]
    -- `min (min u v) (min w z) = min (min u w) (min v z)`
    exact le_antisymm
      (le_min
        (le_min (min_le_of_left_le (min_le_left _ _)) (min_le_of_right_le (min_le_left _ _)))
        (le_min (min_le_of_left_le (min_le_right _ _)) (min_le_of_right_le (min_le_right _ _))))
      (le_min
        (le_min (min_le_of_left_le (min_le_left _ _)) (min_le_of_right_le (min_le_left _ _)))
        (le_min (min_le_of_left_le (min_le_right _ _)) (min_le_of_right_le (min_le_right _ _))))

/-! ### Multi-spin exact elimination (`eliminateSet`) -/

/-- Eliminating the empty set of spins leaves `H` unchanged. -/
theorem eliminateSet_empty (H : IsingHamiltonian ι) :
    H.eliminateSet ∅ = H := by
  apply eq_of_eval_eq
  intro s
  rw [eliminateSet_eval]
  have hconst : ∀ t : {x : ι // x ∈ (∅ : Finset ι)} → Bool,
      H.eval (fun i => if hi : i ∈ (∅ : Finset ι) then t ⟨i, hi⟩ else s i) = H.eval s := by
    intro t
    congr 1
  refine le_antisymm ?_ ?_
  · let t0 : {x : ι // x ∈ (∅ : Finset ι)} → Bool :=
      fun x => False.elim (Finset.notMem_empty x.1 x.2)
    have hle := Finset.inf'_le
      (f := fun t : {x : ι // x ∈ (∅ : Finset ι)} → Bool =>
        H.eval (fun i => if hi : i ∈ (∅ : Finset ι) then t ⟨i, hi⟩ else s i))
      (Finset.mem_univ t0)
    exact hle.trans_eq (hconst t0)
  · exact Finset.le_inf' Finset.univ_nonempty _ fun t _ => (hconst t).ge

/-- Eliminating `insert a I` equals eliminating `I` followed by eliminating `a`. -/
theorem eliminateSet_insert (H : IsingHamiltonian ι) (a : ι) (I : Finset ι) :
    H.eliminateSet (insert a I) = (H.eliminateSet I).eliminate a := by
  apply eq_of_eval_eq
  intro s
  rw [eliminateSet_eval, eliminate_eval_eq_min, eliminateSet_eval, eliminateSet_eval]
  refine le_antisymm ?_ ?_
  · refine le_min ?_ ?_
    · refine Finset.le_inf' Finset.univ_nonempty _ fun t _ => ?_
      let t' : {x : ι // x ∈ insert a I} → Bool := fun x =>
        if hx : x.1 ∈ I then t ⟨x.1, hx⟩ else false
      have hle : Finset.univ.inf' Finset.univ_nonempty
          (fun u : {x : ι // x ∈ insert a I} → Bool =>
            H.eval (fun i => if hi : i ∈ insert a I then u ⟨i, hi⟩ else s i)) ≤
          H.eval (fun i => if hi : i ∈ insert a I then t' ⟨i, hi⟩ else s i) :=
        Finset.inf'_le _ (Finset.mem_univ t')
      refine hle.trans_eq (congrArg H.eval ?_)
      funext i
      by_cases hiI : i ∈ I
      · simp [t', hiI]
      · by_cases hia : i = a
        · subst hia; simp [t', hiI]
        · simp [hiI, hia]
    · refine Finset.le_inf' Finset.univ_nonempty _ fun t _ => ?_
      let t' : {x : ι // x ∈ insert a I} → Bool := fun x =>
        if hx : x.1 ∈ I then t ⟨x.1, hx⟩ else true
      have hle : Finset.univ.inf' Finset.univ_nonempty
          (fun u : {x : ι // x ∈ insert a I} → Bool =>
            H.eval (fun i => if hi : i ∈ insert a I then u ⟨i, hi⟩ else s i)) ≤
          H.eval (fun i => if hi : i ∈ insert a I then t' ⟨i, hi⟩ else s i) :=
        Finset.inf'_le _ (Finset.mem_univ t')
      refine hle.trans_eq (congrArg H.eval ?_)
      funext i
      by_cases hiI : i ∈ I
      · simp [t', hiI]
      · by_cases hia : i = a
        · subst hia; simp [t', hiI]
        · simp [hiI, hia]
  · refine Finset.le_inf' Finset.univ_nonempty _ fun t _ => ?_
    let tI : {x : ι // x ∈ I} → Bool := fun x => t ⟨x.1, Finset.mem_insert_of_mem x.2⟩
    cases hta : t ⟨a, Finset.mem_insert_self a I⟩
    · refine (min_le_left _ _).trans ?_
      refine (Finset.inf'_le _ (Finset.mem_univ tI)).trans_eq (congrArg H.eval ?_)
      funext i
      by_cases hia : i = a
      · subst hia
        by_cases hiI : i ∈ I <;> simp [tI, hiI, hta]
      · by_cases hiI : i ∈ I <;> simp [tI, hia, hiI]
    · refine (min_le_right _ _).trans ?_
      refine (Finset.inf'_le _ (Finset.mem_univ tI)).trans_eq (congrArg H.eval ?_)
      funext i
      by_cases hia : i = a
      · subst hia
        by_cases hiI : i ∈ I <;> simp [tI, hiI, hta]
      · by_cases hiI : i ∈ I <;> simp [tI, hia, hiI]

/-- Exact ground-state energy preservation under eliminating any subset `I` of spins. -/
theorem groundEnergy_eliminateSet (H : IsingHamiltonian ι) (I : Finset ι) :
    (H.eliminateSet I).groundEnergy = H.groundEnergy := by
  induction I using Finset.induction_on with
  | empty => rw [eliminateSet_empty]
  | insert a I _ ih => rw [eliminateSet_insert, groundEnergy_eliminate, ih]

/-- Every eliminated spin `a ∈ I` has zero coupling in `H.eliminateSet I`. -/
theorem eliminateSet_coeff_of_mem (H : IsingHamiltonian ι) {I : Finset ι} {a : ι}
    (ha : a ∈ I) {S : Finset ι} (haS : a ∈ S) :
    (H.eliminateSet I).coeff S = 0 := by
  have hins : insert a I = I := Finset.insert_eq_of_mem ha
  rw [← hins, eliminateSet_insert]
  exact eliminate_coeff_of_mem _ haS

/-! ### Neighborhood support and locality preservation / reduction -/

/-- If `F` depends only on coordinates in `N : Finset ι`, then `fourierCoeff F S = 0`
whenever `¬(S ⊆ N)`. -/
theorem fourierCoeff_eq_zero_of_not_subset {F : (ι → Bool) → ℝ} {N : Finset ι}
    (hF : ∀ s₁ s₂ : ι → Bool, (∀ j ∈ N, s₁ j = s₂ j) → F s₁ = F s₂)
    {S : Finset ι} (hnot : ¬(S ⊆ N)) :
    fourierCoeff F S = 0 := by
  obtain ⟨a, haS, haN⟩ := Finset.not_subset.mp hnot
  refine fourierCoeff_eq_zero_of_mem_of_update_eq (a := a) (fun s b => ?_) haS
  exact hF _ _ fun j hj => by
    have hja : j ≠ a := fun h => haN (h ▸ hj)
    simp [hja]

/-- For any subset `S` not containing `a` and not contained in `H.neighbors a`, eliminating `a`
leaves `H.coeff S` unchanged. -/
theorem eliminate_coeff_eq_of_not_subset_neighbors (H : IsingHamiltonian ι) {a : ι}
    {S : Finset ι} (haS : a ∉ S) (hnot : ¬(S ⊆ H.neighbors a)) :
    (H.eliminate a).coeff S = H.coeff S := by
  rw [eliminate_coeff, fourierCoeff_sub]
  have hrem : fourierCoeff (H.remEval a) S = H.coeff S := by
    have hfun : H.remEval a =
        fun s => ∑ T : Finset ι, (if a ∉ T then H.coeff T else 0) * chi ℝ T s := by
      funext s
      rw [remEval_eq_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun T _ => by split_ifs <;> simp
    rw [hfun, fourierCoeff_sum_mul_chi]
    simp [haS]
  have hloc : fourierCoeff (fun s => |H.localPoly a s|) S = 0 := by
    refine fourierCoeff_eq_zero_of_not_subset (N := H.neighbors a) ?_ hnot
    intro s₁ s₂ h
    rw [localPoly_congr_neighbors H a h]
  rw [hrem, hloc, sub_zero]

/-- Every nonzero term of `H.eliminate a` avoids `a` and is either an existing term of `H`
or a subset of `H.neighbors a`. -/
theorem eliminate_coeff_ne_zero_imp (H : IsingHamiltonian ι) {a : ι} {S : Finset ι}
    (hS : (H.eliminate a).coeff S ≠ 0) :
    a ∉ S ∧ (H.coeff S ≠ 0 ∨ S ⊆ H.neighbors a) := by
  have haS : a ∉ S := fun ha => hS (H.eliminate_coeff_of_mem ha)
  refine ⟨haS, ?_⟩
  by_cases hsub : S ⊆ H.neighbors a
  · exact Or.inr hsub
  · left
    rwa [← H.eliminate_coeff_eq_of_not_subset_neighbors haS hsub]

/-- General locality preservation: if `H` is `k`-local and `a` has at most `k` neighbors,
then `H.eliminate a` remains `k`-local. -/
theorem isKLocal_eliminate {H : IsingHamiltonian ι} {a : ι} {k : ℕ}
    (hH : H.IsKLocal k) (hnbr : (H.neighbors a).card ≤ k) :
    (H.eliminate a).IsKLocal k := by
  rw [isKLocal_iff] at hH ⊢
  intro S hS
  rcases (H.eliminate_coeff_ne_zero_imp hS).2 with horig | hsub
  · exact hH S horig
  · exact (Finset.card_le_card hsub).trans hnbr

/-- Parity-aware locality preservation: if `H` is `k`-local, its local polynomial `P` at `a`
is odd or even under global spin flip `s ↦ !s` (e.g. a zero-field 2-local vertex), and
`2 * ((H.neighbors a).card / 2) ≤ k` (for example `k = 2` and `|neighbors a| ≤ 3`), then
`H.eliminate a` remains `k`-local (Section 2, `main.tex:197,204`). -/
theorem isKLocal_eliminate_of_even_localPoly {H : IsingHamiltonian ι} {a : ι} {k : ℕ}
    (hH : H.IsKLocal k)
    (hsym : (∀ s, H.localPoly a (fun i => !s i) = H.localPoly a s) ∨
      (∀ s, H.localPoly a (fun i => !s i) = -H.localPoly a s))
    (hnbr : 2 * ((H.neighbors a).card / 2) ≤ k) :
    (H.eliminate a).IsKLocal k := by
  rw [isKLocal_iff] at hH ⊢
  intro S hS
  have haS : a ∉ S := fun ha => hS (H.eliminate_coeff_of_mem ha)
  by_cases hsub : S ⊆ H.neighbors a
  · by_cases hodd : Odd S.card
    · -- Any odd-cardinality term in `H.eliminate a` must come solely from `H.remEval a`!
      rw [eliminate_coeff, fourierCoeff_sub] at hS
      have hloc_zero : fourierCoeff (fun s => |H.localPoly a s|) S = 0 := by
        have hneg : fourierCoeff (fun s => -|H.localPoly a s|) S = 0 :=
          fourierCoeff_neg_abs_eq_zero_of_odd_card hsym hodd
        have hrew : (fun s => -|H.localPoly a s|) = fun s => (-1 : ℝ) * |H.localPoly a s| := by
          funext s; ring
        rw [hrew, fourierCoeff_const_mul] at hneg
        linarith
      have hrem : fourierCoeff (H.remEval a) S = H.coeff S := by
        have hfun : H.remEval a =
            fun s => ∑ T : Finset ι, (if a ∉ T then H.coeff T else 0) * chi ℝ T s := by
          funext s
          rw [remEval_eq_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun T _ => by split_ifs <;> simp
        rw [hfun, fourierCoeff_sum_mul_chi]
        simp [haS]
      rw [hrem, hloc_zero, sub_zero] at hS
      exact hH S hS
    · have heven : Even S.card := Nat.not_odd_iff_even.mp hodd
      have hcard : S.card ≤ (H.neighbors a).card := Finset.card_le_card hsub
      rcases heven with ⟨m, hm⟩
      omega
  · rw [H.eliminate_coeff_eq_of_not_subset_neighbors haS hsub] at hS
    exact hH S hS

/-- Locality reduction on `k`-local subgraphs (Section 2, `main.tex:211-216`): if every nonzero
term of `H` lies inside `insert a (H.neighbors a)` and `a` has at most `k - 1` neighbors,
then eliminating `a` produces a `(k - 1)`-local Hamiltonian. -/
theorem locality_reduction_k_local_subgraph {H : IsingHamiltonian ι} {a : ι} {k : ℕ}
    (hsupp : ∀ S : Finset ι, H.coeff S ≠ 0 → S ⊆ insert a (H.neighbors a))
    (hnbr : (H.neighbors a).card ≤ k - 1) :
    (H.eliminate a).IsKLocal (k - 1) := by
  rw [isKLocal_iff]
  intro S hS
  obtain ⟨haS, hcases⟩ := H.eliminate_coeff_ne_zero_imp hS
  have hsub : S ⊆ H.neighbors a := by
    rcases hcases with horig | hsub
    · intro x hx
      rcases Finset.mem_insert.mp (hsupp S horig hx) with rfl | hmem
      · exact False.elim (haS hx)
      · exact hmem
    · exact hsub
  exact (Finset.card_le_card hsub).trans hnbr

end IsingHamiltonian

/-! ### Fast Walsh–Hadamard Transform (FWHT) & Appendix A.1 (`main.tex:156, 817-823`) -/

/-- Recursive butterfly implementation of the unnormalized Fast Walsh–Hadamard Transform (FWHT)
on a vector `f : Fin (2 ^ n) → ℝ` (Section 2, `main.tex:156`, Appendix A.1, `main.tex:818`).
At step `n + 1`, each adjacent pair `(f[2i], f[2i+1])` is merged into `(sum, diff)`, and the
recursive transform is applied to the even/odd halves. -/
def fwht : (n : ℕ) → (Fin (2 ^ n) → ℝ) → (Fin (2 ^ n) → ℝ)
  | 0, f => f
  | n + 1, f =>
    let g0 : Fin (2 ^ n) → ℝ := fun i =>
      f (Matrix.qubitSplitEquiv n (i, 0)) + f (Matrix.qubitSplitEquiv n (i, 1))
    let g1 : Fin (2 ^ n) → ℝ := fun i =>
      f (Matrix.qubitSplitEquiv n (i, 0)) - f (Matrix.qubitSplitEquiv n (i, 1))
    let h0 := fwht n g0
    let h1 := fwht n g1
    fun idx =>
      match (Matrix.qubitSplitEquiv n).symm idx with
      | (i, ⟨0, _⟩) => h0 i
      | (i, ⟨1, _⟩) => h1 i

/-- Helper converting `Fin n → Bool` to `Fin n → Fin 2` (`false ↦ 0`, `true ↦ 1`, matching
Appendix A.1 binary indexing `(0,0,0) ↔ (+1,+1,+1)`, `(1,1,1) ↔ (-1,-1,-1)`). -/
def boolToFin2 {n : ℕ} (x : Fin n → Bool) : Fin n → Fin 2 :=
  fun i => if x i then 1 else 0

/-- Inverse conversion from `Fin n → Fin 2` to `Fin n → Bool` (`0 ↦ false`, `1 ↦ true`). -/
def fin2ToBool {n : ℕ} (ρ : Fin n → Fin 2) : Fin n → Bool :=
  fun i => decide (ρ i = 1)

/-- Canonical equivalence `(Fin n → Bool) ≃ Fin (2 ^ n)` matching `Matrix.bitsEquiv` and
Appendix A.1 binary indexing. -/
def boolBitsEquiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) where
  toFun x := Matrix.bitsEquiv n (boolToFin2 x)
  invFun idx := fin2ToBool ((Matrix.bitsEquiv n).symm idx)
  left_inv x := by
    funext i
    simp only [fin2ToBool, Equiv.symm_apply_apply, boolToFin2]
    cases x i <;> decide
  right_inv idx := by
    have h : boolToFin2 (fin2ToBool ((Matrix.bitsEquiv n).symm idx)) =
        (Matrix.bitsEquiv n).symm idx := by
      funext i
      simp only [boolToFin2, fin2ToBool]
      have hv : ∀ v : Fin 2, (if decide (v = 1) = true then (1 : Fin 2) else 0) = v := by decide
      exact hv _
    dsimp only
    rw [h, Equiv.apply_symm_apply]

/-- The recursive butterfly `fwht n f` equals matrix-vector multiplication by the Sylvester
Walsh–Hadamard matrix `Matrix.sylvesterHadamard n`
(`PaperLib.LinearAlgebra.Matrix.WalshHadamard`). -/
theorem fwht_eq_sylvesterHadamard_mulVec :
    ∀ (n : ℕ) (f : Fin (2 ^ n) → ℝ),
      fwht n f = (Matrix.sylvesterHadamard n).mulVec f
  | 0, f => by
    funext idx
    fin_cases idx
    simp [fwht, Matrix.sylvesterHadamard_zero]
  | n + 1, f => by
    funext idx
    obtain ⟨⟨i, b⟩, rfl⟩ := (Matrix.qubitSplitEquiv n).surjective idx
    rw [Matrix.sylvesterHadamard_succ]
    simp only [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp (Matrix.qubitSplitEquiv n)]
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ (j : Fin (2 ^ n)) (c : Fin 2),
        Matrix.qubitKronecker (Matrix.sylvesterHadamard n) Matrix.hadamardCore2
          (Matrix.qubitSplitEquiv n (i, b)) (Matrix.qubitSplitEquiv n (j, c)) =
        Matrix.sylvesterHadamard n i j * Matrix.hadamardCore2 b c := by
      intro j c
      simp [Matrix.qubitKronecker_def, Matrix.qubitSplitEquiv_def]
    simp only [hsplit, Fin.sum_univ_two, Matrix.hadamardCore2_apply]
    fin_cases b
    · simp only [fwht, Equiv.symm_apply_apply]
      rw [fwht_eq_sylvesterHadamard_mulVec n]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp
      ring
    · simp only [fwht, Equiv.symm_apply_apply]
      rw [fwht_eq_sylvesterHadamard_mulVec n]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp
      ring

/-- Indicator bitstring of a subset `S : Finset (Fin n)`. -/
def subsetIndicator {n : ℕ} (S : Finset (Fin n)) : Fin n → Bool :=
  fun i => decide (i ∈ S)

/-- Fundamental FWHT-to-Fourier identity: dividing `fwht n` by `2 ^ n` yields the exact
Walsh–Hadamard multilinear coefficients `Cslib.BitString.fourierCoeff`
(Section 2, `main.tex:156-173`). -/
theorem fwht_div_two_pow_eq_fourierCoeff (n : ℕ) (F : (Fin n → Bool) → ℝ)
    (S : Finset (Fin n)) :
    fwht n (fun idx => F ((boolBitsEquiv n).symm idx))
        (boolBitsEquiv n (subsetIndicator S)) / (2 : ℝ) ^ n =
      fourierCoeff F S := by
  rw [fwht_eq_sylvesterHadamard_mulVec, fourierCoeff_eq_sum, Fintype.card_fin]
  congr 1
  simp only [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp (boolBitsEquiv n)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Equiv.symm_apply_apply, mul_comm]
  congr 1
  change Matrix.sylvesterHadamard n (Matrix.bitsEquiv n (boolToFin2 (subsetIndicator S)))
      (Matrix.bitsEquiv n (boolToFin2 x)) = chi ℝ S x
  rw [Matrix.sylvesterHadamard_bitsEquiv_apply, chi_eq_prod_signVal]
  have hprod : ∏ i ∈ S, signVal (x i) =
      ∏ i : Fin n, (-1 : ℝ) ^ ((boolToFin2 (subsetIndicator S) i : ℕ) * (boolToFin2 x i : ℕ)) := by
    rw [← Finset.prod_subset (Finset.subset_univ S)]
    · refine Finset.prod_congr rfl fun i hi => ?_
      simp only [boolToFin2, subsetIndicator, hi, decide_true, ↓reduceIte, Fin.val_one, one_mul]
      cases x i <;> simp
    · intro i _ hiS
      simp [boolToFin2, subsetIndicator, hiS]
  rw [hprod, ← Finset.prod_pow_eq_pow_sum]

/-! ### Appendix A.1 Worked FWHT Example (`main.tex:817-823`, Eq. `p3`) -/

/-- The 3-spin example function `P(s_1, s_2, s_3) = -|s_1 + s_2 + s_3|` from Appendix A.1. -/
def appendixExampleP3 (s : Fin 3 → Bool) : ℝ :=
  -|signVal (s 0) + signVal (s 1) + signVal (s 2)|

/-- Initial length-8 evaluation vector `F` of `appendixExampleP3` in binary order
`[-3, -1, -1, -1, -1, -1, -1, -3]` (Appendix A.1, `main.tex:818`). -/
def appendixExampleVec0 : Fin 8 → ℝ :=
  ![-3, -1, -1, -1, -1, -1, -1, -3]

/-- Stage 1 (size-2 pairwise sum/difference merges): `[-4, -2, -2, 0, -2, 0, -4, 2]`. -/
def appendixExampleVec1 : Fin 8 → ℝ :=
  ![-4, -2, -2, 0, -2, 0, -4, 2]

/-- Stage 2 (size-4 block sum/difference merges): `[-6, -2, -2, -2, -6, 2, 2, -2]`. -/
def appendixExampleVec2 : Fin 8 → ℝ :=
  ![-6, -2, -2, -2, -6, 2, 2, -2]

/-- Stage 3 (size-8 final unnormalized Walsh–Hadamard transform):
`[-12, 0, 0, -4, 0, -4, -4, 0]`. -/
def appendixExampleVec3 : Fin 8 → ℝ :=
  ![-12, 0, 0, -4, 0, -4, -4, 0]

/-- Explicit big-endian index formula for `boolBitsEquiv 3`. -/
private theorem boolBitsEquiv_three_val (x : Fin 3 → Bool) :
    (boolBitsEquiv 3 x : ℕ) =
      4 * (x 0).toNat + 2 * (x 1).toNat + (x 2).toNat := by
  change (Matrix.bitsEquiv 3 (boolToFin2 x) : ℕ) = _
  rw [Matrix.bitsEquiv_val_eq_bitIndex, Matrix.bitIndex_def, Fin.sum_univ_three]
  simp only [boolToFin2]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> decide

/-- Explicit inverse evaluation of `boolBitsEquiv 3` on a triple of booleans. -/
private theorem boolBitsEquiv_three_symm (b0 b1 b2 : Bool) (idx : Fin 8)
    (hidx : (idx : ℕ) = 4 * b0.toNat + 2 * b1.toNat + b2.toNat) :
    (boolBitsEquiv 3).symm idx = ![b0, b1, b2] := by
  apply (boolBitsEquiv 3).injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  rw [hidx, boolBitsEquiv_three_val]
  rfl

/-- `appendixExampleP3` evaluated in binary index order equals `appendixExampleVec0`. -/
theorem appendixExampleP3_vec0 (idx : Fin 8) :
    appendixExampleP3 ((boolBitsEquiv 3).symm idx) = appendixExampleVec0 idx := by
  fin_cases idx
  · dsimp only
    rw [boolBitsEquiv_three_symm false false false ⟨0, by decide⟩ rfl]
    simp [appendixExampleP3, appendixExampleVec0]; norm_num
  · dsimp only
    rw [boolBitsEquiv_three_symm false false true ⟨1, by decide⟩ rfl]
    simp [appendixExampleP3, appendixExampleVec0]
  · dsimp only
    rw [boolBitsEquiv_three_symm false true false ⟨2, by decide⟩ rfl]
    simp [appendixExampleP3, appendixExampleVec0]
  · dsimp only
    rw [boolBitsEquiv_three_symm false true true ⟨3, by decide⟩ rfl]
    simp [appendixExampleP3, appendixExampleVec0]
  · dsimp only
    rw [boolBitsEquiv_three_symm true false false ⟨4, by decide⟩ rfl]
    simp [appendixExampleP3, appendixExampleVec0]
  · dsimp only
    rw [boolBitsEquiv_three_symm true false true ⟨5, by decide⟩ rfl]
    simp [appendixExampleP3, appendixExampleVec0]
  · dsimp only
    rw [boolBitsEquiv_three_symm true true false ⟨6, by decide⟩ rfl]
    simp [appendixExampleP3, appendixExampleVec0]
  · dsimp only
    rw [boolBitsEquiv_three_symm true true true ⟨7, by decide⟩ rfl]
    simp [appendixExampleP3, appendixExampleVec0]; norm_num

/-- Helper computing `(Matrix.sylvesterHadamard 3) i j` directly from `Fin 3 → Fin 2` tuples. -/
private theorem sylvesterHadamard_three_apply (r0 r1 r2 c0 c1 c2 : Fin 2)
    (i j : Fin (2 ^ 3))
    (hi : (i : ℕ) = 4 * (r0 : ℕ) + 2 * (r1 : ℕ) + (r2 : ℕ))
    (hj : (j : ℕ) = 4 * (c0 : ℕ) + 2 * (c1 : ℕ) + (c2 : ℕ)) :
    Matrix.sylvesterHadamard 3 i j =
      (-1 : ℝ) ^ ((r0 : ℕ) * (c0 : ℕ) + (r1 : ℕ) * (c1 : ℕ) + (r2 : ℕ) * (c2 : ℕ)) := by
  have hi' : Matrix.bitsEquiv 3 ![r0, r1, r2] = i := by
    apply Fin.ext
    rw [Matrix.bitsEquiv_val_eq_bitIndex, Matrix.bitIndex_def, Fin.sum_univ_three, hi]
    fin_cases r0 <;> fin_cases r1 <;> fin_cases r2 <;> decide
  have hj' : Matrix.bitsEquiv 3 ![c0, c1, c2] = j := by
    apply Fin.ext
    rw [Matrix.bitsEquiv_val_eq_bitIndex, Matrix.bitIndex_def, Fin.sum_univ_three, hj]
    fin_cases c0 <;> fin_cases c1 <;> fin_cases c2 <;> decide
  rw [← hi', ← hj', Matrix.sylvesterHadamard_bitsEquiv_apply, Fin.sum_univ_three]
  rfl

/-- Helper expanding row `i` of `(Matrix.sylvesterHadamard 3).mulVec v` explicitly for a
3-bit tuple `(r0, r1, r2)`. -/
private theorem sylvesterHadamard_three_mulVec_row (v : Fin 8 → ℝ) (r0 r1 r2 : Fin 2)
    (i : Fin 8) (hi : (i : ℕ) = 4 * (r0 : ℕ) + 2 * (r1 : ℕ) + (r2 : ℕ)) :
    (Matrix.sylvesterHadamard 3).mulVec v i =
      (-1 : ℝ) ^ (0 : ℕ) * v 0 +
      (-1 : ℝ) ^ ((r2 : ℕ)) * v 1 +
      (-1 : ℝ) ^ ((r1 : ℕ)) * v 2 +
      (-1 : ℝ) ^ ((r1 : ℕ) + (r2 : ℕ)) * v 3 +
      (-1 : ℝ) ^ ((r0 : ℕ)) * v 4 +
      (-1 : ℝ) ^ ((r0 : ℕ) + (r2 : ℕ)) * v 5 +
      (-1 : ℝ) ^ ((r0 : ℕ) + (r1 : ℕ)) * v 6 +
      (-1 : ℝ) ^ ((r0 : ℕ) + (r1 : ℕ) + (r2 : ℕ)) * v 7 := by
  change ∑ j : Fin 8, Matrix.sylvesterHadamard 3 i j * v j = _
  rw [Fin.sum_univ_eight]
  rw [sylvesterHadamard_three_apply r0 r1 r2 0 0 0 i 0 hi rfl,
    sylvesterHadamard_three_apply r0 r1 r2 0 0 1 i 1 hi rfl,
    sylvesterHadamard_three_apply r0 r1 r2 0 1 0 i 2 hi rfl,
    sylvesterHadamard_three_apply r0 r1 r2 0 1 1 i 3 hi rfl,
    sylvesterHadamard_three_apply r0 r1 r2 1 0 0 i 4 hi rfl,
    sylvesterHadamard_three_apply r0 r1 r2 1 0 1 i 5 hi rfl,
    sylvesterHadamard_three_apply r0 r1 r2 1 1 0 i 6 hi rfl,
    sylvesterHadamard_three_apply r0 r1 r2 1 1 1 i 7 hi rfl]
  simp only [Fin.val_zero, Fin.val_one, mul_zero, mul_one, add_zero, zero_add]

/-- Verification of the unnormalized FWHT output `[-12, 0, 0, -4, 0, -4, -4, 0]` for
Appendix A.1 (`main.tex:818`). -/
theorem appendixExample_fwht (idx : Fin 8) :
    fwht 3 appendixExampleVec0 idx = appendixExampleVec3 idx := by
  rw [fwht_eq_sylvesterHadamard_mulVec]
  fin_cases idx
  · dsimp only
    rw [sylvesterHadamard_three_mulVec_row appendixExampleVec0 0 0 0 ⟨0, by decide⟩ rfl]
    norm_num [appendixExampleVec0, appendixExampleVec3]
  · dsimp only
    rw [sylvesterHadamard_three_mulVec_row appendixExampleVec0 0 0 1 ⟨1, by decide⟩ rfl]
    norm_num [appendixExampleVec0, appendixExampleVec3]
  · dsimp only
    rw [sylvesterHadamard_three_mulVec_row appendixExampleVec0 0 1 0 ⟨2, by decide⟩ rfl]
    norm_num [appendixExampleVec0, appendixExampleVec3]
  · dsimp only
    rw [sylvesterHadamard_three_mulVec_row appendixExampleVec0 0 1 1 ⟨3, by decide⟩ rfl]
    norm_num [appendixExampleVec0, appendixExampleVec3]
  · dsimp only
    rw [sylvesterHadamard_three_mulVec_row appendixExampleVec0 1 0 0 ⟨4, by decide⟩ rfl]
    norm_num [appendixExampleVec0, appendixExampleVec3]
  · dsimp only
    rw [sylvesterHadamard_three_mulVec_row appendixExampleVec0 1 0 1 ⟨5, by decide⟩ rfl]
    norm_num [appendixExampleVec0, appendixExampleVec3]
  · dsimp only
    rw [sylvesterHadamard_three_mulVec_row appendixExampleVec0 1 1 0 ⟨6, by decide⟩ rfl]
    norm_num [appendixExampleVec0, appendixExampleVec3]
  · dsimp only
    rw [sylvesterHadamard_three_mulVec_row appendixExampleVec0 1 1 1 ⟨7, by decide⟩ rfl]
    norm_num [appendixExampleVec0, appendixExampleVec3]

/-- Stage-by-stage verification of the Appendix A.1 butterfly merges:
Stage 1 pairs, Stage 2 blocks of 4, and Stage 3 block of 8 (`main.tex:818`). -/
theorem appendixExample_stages :
    (∀ k : Fin 4,
      appendixExampleVec1 ⟨2 * k.1, by omega⟩ =
        appendixExampleVec0 ⟨2 * k.1, by omega⟩ + appendixExampleVec0 ⟨2 * k.1 + 1, by omega⟩ ∧
      appendixExampleVec1 ⟨2 * k.1 + 1, by omega⟩ =
        appendixExampleVec0 ⟨2 * k.1, by omega⟩ - appendixExampleVec0 ⟨2 * k.1 + 1, by omega⟩) ∧
    (∀ b : Fin 2, ∀ j : Fin 2,
      appendixExampleVec2 ⟨4 * b.1 + j.1, by omega⟩ =
        appendixExampleVec1 ⟨4 * b.1 + j.1, by omega⟩ +
          appendixExampleVec1 ⟨4 * b.1 + j.1 + 2, by omega⟩ ∧
      appendixExampleVec2 ⟨4 * b.1 + j.1 + 2, by omega⟩ =
        appendixExampleVec1 ⟨4 * b.1 + j.1, by omega⟩ -
          appendixExampleVec1 ⟨4 * b.1 + j.1 + 2, by omega⟩) ∧
    (∀ j : Fin 4,
      appendixExampleVec3 ⟨j.1, by omega⟩ =
        appendixExampleVec2 ⟨j.1, by omega⟩ + appendixExampleVec2 ⟨j.1 + 4, by omega⟩ ∧
      appendixExampleVec3 ⟨j.1 + 4, by omega⟩ =
        appendixExampleVec2 ⟨j.1, by omega⟩ - appendixExampleVec2 ⟨j.1 + 4, by omega⟩) := by
  refine ⟨fun k => ?_, fun b j => ?_, fun j => ?_⟩
  · fin_cases k <;> simp [appendixExampleVec0, appendixExampleVec1] <;> norm_num
  · fin_cases b <;> fin_cases j <;> simp [appendixExampleVec1, appendixExampleVec2] <;> norm_num
  · fin_cases j <;> simp [appendixExampleVec2, appendixExampleVec3] <;> norm_num

/-- Resulting multilinear polynomial Eq. `p3` from Appendix A.1 (`main.tex:820-822`):
`-|s_1 + s_2 + s_3| = -3/2 - (1/2) s_1 s_2 - (1/2) s_1 s_3 - (1/2) s_2 s_3`. -/
theorem appendixExample_eq_p3 (s : Fin 3 → Bool) :
    appendixExampleP3 s =
      -(3 / 2 : ℝ) - (1 / 2 : ℝ) * signVal (s 0) * signVal (s 1)
        - (1 / 2 : ℝ) * signVal (s 0) * signVal (s 2)
        - (1 / 2 : ℝ) * signVal (s 1) * signVal (s 2) := by
  unfold appendixExampleP3
  cases s 0 <;> cases s 1 <;> cases s 2 <;> norm_num

end Papers.arxiv_2505_07163
