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

public import Papers.arxiv_2505_07163.Elimination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ising Hamiltonian on the `J`-Möbius Ladder

This module formalizes Section 4 (`main.tex:464-508`) of Natalia G. Berloff, *Exact Spin
Elimination for Quadratic and k-Local Ising Optimization* (`arXiv:2505.07163`).

## Main definitions

* `Papers.arxiv_2505_07163.mobiusHamiltonian`: general `J`-Möbius ladder Ising Hamiltonian on
  `N = 4m` spins (`m ≥ 1`, `main.tex:466`).
* `Papers.arxiv_2505_07163.mobiusStateS0` and `mobiusStateS1`: the alternating ground state
  `S_0` and twisted state `S_1` (`main.tex:469`).
* `Papers.arxiv_2505_07163.mobius8H0`, `mobius8H3Paper`, `mobius8H3Exact`, `mobius8H6Paper`,
  `mobius8H6Exact`: the `N = 8` Möbius ladder example (`main.tex:478-500`).

## Main results

* `Papers.arxiv_2505_07163.mobiusHamiltonian_groundState_S0_of_le`,
  `mobiusHamiltonian_groundState_S1_of_ge`, and `mobiusHamiltonian_S0_lt_S1_iff`: exact
  phase-transition theorem for all `N = 4m` (`m ≥ 1`) and all `J : ℝ`: `S_0` is a global ground
  state for `J ≤ 4 / N` and `S_1` is a global ground state for `J ≥ 4 / N` (`main.tex:469`).
* `Papers.arxiv_2505_07163.mobius8H3_paper_sign_counterexample` and `mobius8H3_exact_reduction`:
  Formalization Note 2 documenting the sign discrepancy on the `(1/2) J (...)` block in
  `H_M^{(3)}` (`main.tex:485-486`) and proving the exact formula with `+(1/2) J (...)` for
  `0 ≤ J ≤ 2`.
* `Papers.arxiv_2505_07163.mobius8H6_paper_factor_counterexample` and `mobius8H6_exact_reduction`:
  Formalization Note 3 documenting the missing factor of `2` in the `J < 1/2` branch of
  `H_M^{(6)}` (`main.tex:494-499`) and proving the exact reduction `-6 + 2(2J - 1) s_5 s_7` for
  `0 ≤ J < 1/2` and `-4 - 4J` for `J ≥ 1/2`, recovering the exact critical value `J = 1/2`.
-/

public section

namespace Papers.arxiv_2505_07163

open Cslib.BitString

/-! ### General `J`-Möbius Ladder (`N = 4m`, `m ≥ 1`) -/

/-- Ring successor `(i + 1) mod (4m)` on `Fin (4 * m)` for `m ≥ 1`. -/
def ringNext (m : ℕ) (hm : 1 ≤ m) (i : Fin (4 * m)) : Fin (4 * m) :=
  ⟨(i.1 + 1) % (4 * m), Nat.mod_lt _ (by omega)⟩

/-- General `J`-Möbius Ladder Ising Hamiltonian on `N = 4m` spins (`m ≥ 1`):
nearest-neighbor ring couplings of strength `1` and cross-ring couplings of strength `J`
connecting `i` to `i + 2m` (Section 4, `main.tex:466`). -/
noncomputable def mobiusHamiltonian (m : ℕ) (hm : 1 ≤ m) (J : ℝ) :
    IsingHamiltonian (Fin (4 * m)) :=
  IsingHamiltonian.ofFun fun s =>
    (∑ i : Fin (4 * m), signVal (s i) * signVal (s (ringNext m hm i))) +
      J * ∑ i : Fin (2 * m),
        signVal (s ⟨i.1, by omega⟩) * signVal (s ⟨i.1 + 2 * m, by omega⟩)

/-- Explicit evaluation formula for `mobiusHamiltonian`. -/
theorem mobiusHamiltonian_eval (m : ℕ) (hm : 1 ≤ m) (J : ℝ) (s : Fin (4 * m) → Bool) :
    (mobiusHamiltonian m hm J).eval s =
      (∑ i : Fin (4 * m), signVal (s i) * signVal (s (ringNext m hm i))) +
        J * ∑ i : Fin (2 * m),
          signVal (s ⟨i.1, by omega⟩) * signVal (s ⟨i.1 + 2 * m, by omega⟩) := by
  unfold mobiusHamiltonian
  rw [IsingHamiltonian.eval_ofFun]

/-- Alternating configuration `S_0`: `s_i = (-1)^i` around the ring (`main.tex:469`). -/
def mobiusStateS0 (m : ℕ) : Fin (4 * m) → Bool :=
  fun i : Fin (4 * m) => decide (i.1 % 2 = 1)

/-- Twisted configuration `S_1`: alternates on `[0, 2m)` and flips parity on `[2m, 4m)`,
creating two opposite ring domain walls and making all cross-ring pairs antiparallel
(`main.tex:469`). -/
def mobiusStateS1 (m : ℕ) : Fin (4 * m) → Bool :=
  fun i => if i.1 < 2 * m then decide (i.1 % 2 = 1) else decide (i.1 % 2 = 0)

/-- Energy of `S_0` on the `J`-Möbius ladder: `H_M(S_0) = -4m + 2m J`. -/
theorem mobiusHamiltonian_eval_S0 (m : ℕ) (hm : 1 ≤ m) (J : ℝ) :
    (mobiusHamiltonian m hm J).eval (mobiusStateS0 m) =
      -(4 * (m : ℝ)) + 2 * (m : ℝ) * J := by
  rw [mobiusHamiltonian_eval]
  have hring : ∑ i : Fin (4 * m),
      signVal (mobiusStateS0 m i) * signVal (mobiusStateS0 m (ringNext m hm i)) =
      -(4 * (m : ℝ)) := by
    trans ∑ _i : Fin (4 * m), (-1 : ℝ)
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hmod : ((i.1 + 1) % (4 * m)) % 2 = (i.1 + 1) % 2 := by
        have hdiv : 2 ∣ 4 * m := ⟨2 * m, by omega⟩
        exact Nat.mod_mod_of_dvd (i.1 + 1) hdiv
      simp only [mobiusStateS0, ringNext, hmod]
      rcases Nat.mod_two_eq_zero_or_one i.1 with h0 | h1
      · have h1' : (i.1 + 1) % 2 = 1 := by omega
        simp [h0, h1']
      · have h0' : (i.1 + 1) % 2 = 0 := by omega
        simp [h1, h0']
    · simp
  have hcross : ∑ i : Fin (2 * m),
      signVal (mobiusStateS0 m ⟨i.1, by omega⟩) *
        signVal (mobiusStateS0 m ⟨i.1 + 2 * m, by omega⟩) =
      2 * (m : ℝ) := by
    trans ∑ _i : Fin (2 * m), (1 : ℝ)
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hmod : (i.1 + 2 * m) % 2 = i.1 % 2 := by omega
      simp only [mobiusStateS0, hmod]
      exact signVal_mul_self _
    · simp
  rw [hring, hcross]
  ring

/-- Energy of `S_1` on the `J`-Möbius ladder: `H_M(S_1) = -4m + 4 - 2m J`. -/
theorem mobiusHamiltonian_eval_S1 (m : ℕ) (hm : 1 ≤ m) (J : ℝ) :
    (mobiusHamiltonian m hm J).eval (mobiusStateS1 m) =
      -(4 * (m : ℝ)) + 4 - 2 * (m : ℝ) * J := by
  rw [mobiusHamiltonian_eval]
  let w1 : Fin (4 * m) := ⟨2 * m - 1, by omega⟩
  let w2 : Fin (4 * m) := ⟨4 * m - 1, by omega⟩
  have hwne : w1 ≠ w2 := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [w1, w2] at hv
    omega
  have hring_pt : ∀ i : Fin (4 * m),
      signVal (mobiusStateS1 m i) * signVal (mobiusStateS1 m (ringNext m hm i)) =
        if i = w1 ∨ i = w2 then 1 else -1 := by
    intro i
    have hmod : ((i.1 + 1) % (4 * m)) % 2 = (i.1 + 1) % 2 :=
      Nat.mod_mod_of_dvd (i.1 + 1) ⟨2 * m, by omega⟩
    by_cases h1 : i = w1
    · subst h1
      have hlt : (2 * m - 1) < 2 * m := by omega
      have hnext : (2 * m - 1 + 1) % (4 * m) = 2 * m := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)]
        exact Nat.mod_eq_of_lt (by omega)
      have hodd : (2 * m - 1) % 2 = 1 := by omega
      have heven : (2 * m) % 2 = 0 := by omega
      simp [mobiusStateS1, ringNext, w1, hlt, hnext, hodd, heven]
    · by_cases h2 : i = w2
      · subst h2
        have hlt : ¬(4 * m - 1 < 2 * m) := by omega
        have hnext : (4 * m - 1 + 1) % (4 * m) = 0 := by
          rw [Nat.sub_add_cancel (by omega : 1 ≤ 4 * m), Nat.mod_self]
        have hodd : (4 * m - 1) % 2 = 1 := by omega
        have hlt0 : 0 < 2 * m := by omega
        simp [mobiusStateS1, ringNext, w2, hlt, hnext, hodd, hlt0]
      · have hi1 : i.1 ≠ 2 * m - 1 := fun h => h1 (Fin.ext h)
        have hi2 : i.1 ≠ 4 * m - 1 := fun h => h2 (Fin.ext h)
        have hnext : (i.1 + 1) % (4 * m) = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [h1, h2, or_self, ↓reduceIte, mobiusStateS1, ringNext, hnext]
        by_cases hlt : i.1 < 2 * m
        · have hlt' : i.1 + 1 < 2 * m := by omega
          simp only [hlt, hlt', ↓reduceIte]
          rcases Nat.mod_two_eq_zero_or_one i.1 with hp | hp
          · have hp' : (i.1 + 1) % 2 = 1 := by omega
            simp [hp, hp']
          · have hp' : (i.1 + 1) % 2 = 0 := by omega
            simp [hp, hp']
        · have hlt' : ¬(i.1 + 1 < 2 * m) := by omega
          simp only [hlt, hlt', ↓reduceIte]
          rcases Nat.mod_two_eq_zero_or_one i.1 with hp | hp
          · have hp' : (i.1 + 1) % 2 = 1 := by omega
            simp [hp, hp']
          · have hp' : (i.1 + 1) % 2 = 0 := by omega
            simp [hp, hp']
  have hring : ∑ i : Fin (4 * m),
      signVal (mobiusStateS1 m i) * signVal (mobiusStateS1 m (ringNext m hm i)) =
      -(4 * (m : ℝ)) + 4 := by
    simp_rw [hring_pt]
    have hrew : ∀ i : Fin (4 * m),
        (if i = w1 ∨ i = w2 then (1 : ℝ) else -1) =
          -1 + if i ∈ ({w1, w2} : Finset (Fin (4 * m))) then (2 : ℝ) else 0 := by
      intro i
      by_cases h : i = w1 ∨ i = w2
      · simp [h]; norm_num
      · simp [h]
    simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_pair hwne]
    simp; ring
  have hcross : ∑ i : Fin (2 * m),
      signVal (mobiusStateS1 m ⟨i.1, by omega⟩) *
        signVal (mobiusStateS1 m ⟨i.1 + 2 * m, by omega⟩) =
      -(2 * (m : ℝ)) := by
    trans ∑ _i : Fin (2 * m), (-1 : ℝ)
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hlt1 : i.1 < 2 * m := i.2
      have hlt2 : ¬(i.1 + 2 * m < 2 * m) := by omega
      have hmod : (i.1 + 2 * m) % 2 = i.1 % 2 := by omega
      simp only [mobiusStateS1, hlt1, hlt2, ↓reduceIte, hmod]
      rcases Nat.mod_two_eq_zero_or_one i.1 with hp | hp <;> simp [hp]
    · simp
  rw [hring, hcross]
  ring

/-- `ringNext` is a bijection on `Fin (4 * m)`. -/
private def ringNextEquiv (m : ℕ) (hm : 1 ≤ m) : Fin (4 * m) ≃ Fin (4 * m) where
  toFun := ringNext m hm
  invFun i := ⟨(i.1 + (4 * m - 1)) % (4 * m), Nat.mod_lt _ (by omega)⟩
  left_inv i := by
    apply Fin.ext
    dsimp [ringNext]
    have hi : i.1 < 4 * m := i.2
    have h : ((i.1 + 1) % (4 * m) + (4 * m - 1)) % (4 * m) =
        (i.1 + 1 + (4 * m - 1)) % (4 * m) := by
      rw [Nat.mod_add_mod]
    rw [h, show i.1 + 1 + (4 * m - 1) = i.1 + 4 * m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hi]
  right_inv i := by
    apply Fin.ext
    dsimp [ringNext]
    have hi : i.1 < 4 * m := i.2
    have h : ((i.1 + (4 * m - 1)) % (4 * m) + 1) % (4 * m) =
        (i.1 + (4 * m - 1) + 1) % (4 * m) := by
      rw [Nat.mod_add_mod]
    rw [h, show i.1 + (4 * m - 1) + 1 = i.1 + 4 * m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hi]

/-- The product of all `4m` nearest-neighbor spin products around the ring equals `1`. -/
private theorem prod_ring_eq_one (m : ℕ) (hm : 1 ≤ m) (s : Fin (4 * m) → Bool) :
    ∏ i : Fin (4 * m), (signVal (s i) * signVal (s (ringNext m hm i))) = 1 := by
  rw [Finset.prod_mul_distrib]
  have hshift : ∏ i : Fin (4 * m), signVal (s (ringNext m hm i)) =
      ∏ i : Fin (4 * m), signVal (s i) :=
    Equiv.prod_comp (ringNextEquiv m hm) (fun i => signVal (s i))
  rw [hshift, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => signVal_mul_self (s i)

/-- The number of frustrated ring edges (where `s_i = s_{i+1}`) is always even on an even ring. -/
private theorem even_card_frustrated_ring (m : ℕ) (hm : 1 ≤ m) (s : Fin (4 * m) → Bool) :
    Even (Finset.univ.filter (fun i : Fin (4 * m) =>
      signVal (s i) * signVal (s (ringNext m hm i)) = 1)).card := by
  set F := Finset.univ.filter (fun i : Fin (4 * m) =>
    signVal (s i) * signVal (s (ringNext m hm i)) = 1)
  have hprod := prod_ring_eq_one m hm s
  have hpart := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin (4 * m)))
    (fun i => signVal (s i) * signVal (s (ringNext m hm i)) = 1)
    (fun i => signVal (s i) * signVal (s (ringNext m hm i)))
  have hp1 : ∏ i ∈ F, (signVal (s i) * signVal (s (ringNext m hm i))) = 1 :=
    Finset.prod_eq_one fun i hi => (Finset.mem_filter.mp hi).2
  have hp2 : ∏ i ∈ Finset.univ.filter (fun i : Fin (4 * m) =>
      ¬signVal (s i) * signVal (s (ringNext m hm i)) = 1),
      (signVal (s i) * signVal (s (ringNext m hm i))) =
      (-1 : ℝ) ^ (Finset.univ.filter (fun i : Fin (4 * m) =>
        ¬signVal (s i) * signVal (s (ringNext m hm i)) = 1)).card := by
    trans ∏ _i ∈ Finset.univ.filter (fun i : Fin (4 * m) =>
        ¬signVal (s i) * signVal (s (ringNext m hm i)) = 1), (-1 : ℝ)
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hne := (Finset.mem_filter.mp hi).2
      rcases (isSpin_iff _).mp ((isSpin_signVal (s i)).mul (isSpin_signVal _)) with h1 | hm1
      · exact False.elim (hne h1)
      · exact hm1
    · rw [Finset.prod_const]
  rw [hp1, one_mul, hp2, hprod] at hpart
  have hev_neg : Even (Finset.univ.filter (fun i : Fin (4 * m) =>
      ¬signVal (s i) * signVal (s (ringNext m hm i)) = 1)).card := by
    by_contra hnot
    have hodd : Odd _ := Nat.not_even_iff_odd.mp hnot
    rw [hodd.neg_one_pow] at hpart
    norm_num at hpart
  have hcards : F.card + (Finset.univ.filter (fun i : Fin (4 * m) =>
      ¬signVal (s i) * signVal (s (ringNext m hm i)) = 1)).card = 4 * m := by
    have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (4 * m)))
      (fun i => signVal (s i) * signVal (s (ringNext m hm i)) = 1) (fun _ => (1 : ℕ))
    simpa [F, Fintype.card_fin] using h
  rcases hev_neg with ⟨k, hk⟩
  exact ⟨2 * m - k, by omega⟩

/-- Sum of ring edge products in terms of the frustrated edge count `D`. -/
private theorem sum_ring_eq_sub_add_two_mul_frustrated (m : ℕ) (hm : 1 ≤ m)
    (s : Fin (4 * m) → Bool) :
    ∑ i : Fin (4 * m), signVal (s i) * signVal (s (ringNext m hm i)) =
      -(4 * (m : ℝ)) +
        2 * ((Finset.univ.filter (fun i : Fin (4 * m) =>
          signVal (s i) * signVal (s (ringNext m hm i)) = 1)).card : ℝ) := by
  set F := Finset.univ.filter (fun i : Fin (4 * m) =>
    signVal (s i) * signVal (s (ringNext m hm i)) = 1)
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (4 * m)))
    (fun i => signVal (s i) * signVal (s (ringNext m hm i)) = 1)
    (fun i => signVal (s i) * signVal (s (ringNext m hm i)))
  have hs1 : ∑ i ∈ F, (signVal (s i) * signVal (s (ringNext m hm i))) = (F.card : ℝ) := by
    trans ∑ _i ∈ F, (1 : ℝ)
    · exact Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
    · simp
  have hs2 : ∑ i ∈ Finset.univ.filter (fun i : Fin (4 * m) =>
      ¬signVal (s i) * signVal (s (ringNext m hm i)) = 1),
      (signVal (s i) * signVal (s (ringNext m hm i))) =
      -((Finset.univ.filter (fun i : Fin (4 * m) =>
        ¬signVal (s i) * signVal (s (ringNext m hm i)) = 1)).card : ℝ) := by
    trans ∑ _i ∈ Finset.univ.filter (fun i : Fin (4 * m) =>
        ¬signVal (s i) * signVal (s (ringNext m hm i)) = 1), (-1 : ℝ)
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hne := (Finset.mem_filter.mp hi).2
      rcases (isSpin_iff _).mp ((isSpin_signVal (s i)).mul (isSpin_signVal _)) with h1 | hm1
      · exact False.elim (hne h1)
      · exact hm1
    · simp
  have hcards : F.card + (Finset.univ.filter (fun i : Fin (4 * m) =>
      ¬signVal (s i) * signVal (s (ringNext m hm i)) = 1)).card = 4 * m := by
    have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (4 * m)))
      (fun i => signVal (s i) * signVal (s (ringNext m hm i)) = 1) (fun _ => (1 : ℕ))
    simpa [F, Fintype.card_fin] using h
  have hcardsR : (F.card : ℝ) + ((Finset.univ.filter (fun i : Fin (4 * m) =>
      ¬signVal (s i) * signVal (s (ringNext m hm i)) = 1)).card : ℝ) = 4 * (m : ℝ) := by
    exact_mod_cast hcards
  linarith

/-- If every ring edge is antiparallel (`s_i s_{i+1} = -1`), then `s_{i+k} = (-1)^k s_i` for
all `i + k < 4m`. -/
private theorem signVal_add_of_all_antiparallel {m : ℕ} (hm : 1 ≤ m) {s : Fin (4 * m) → Bool}
    (hall : ∀ i : Fin (4 * m), signVal (s i) * signVal (s (ringNext m hm i)) = -1) :
    ∀ k i : ℕ, (hik : i + k < 4 * m) →
      signVal (s ⟨i + k, hik⟩) = (-1 : ℝ) ^ k * signVal (s ⟨i, by omega⟩) := by
  intro k
  induction k with
  | zero =>
    intro i hik
    simp
  | succ k ih =>
    intro i hik
    have hstep := hall ⟨i + k, by omega⟩
    have hnext : ringNext m hm ⟨i + k, by omega⟩ = ⟨i + (k + 1), hik⟩ := by
      apply Fin.ext
      dsimp [ringNext]
      rw [show i + k + 1 = i + (k + 1) by omega]
      exact Nat.mod_eq_of_lt hik
    rw [hnext] at hstep
    have hprev := ih i (by omega)
    have hsq := signVal_mul_self (s ⟨i + k, by omega⟩)
    calc signVal (s ⟨i + (k + 1), hik⟩)
        = (signVal (s ⟨i + k, by omega⟩) * signVal (s ⟨i + k, by omega⟩)) *
            signVal (s ⟨i + (k + 1), hik⟩) := by rw [hsq, one_mul]
      _ = signVal (s ⟨i + k, by omega⟩) *
            (signVal (s ⟨i + k, by omega⟩) * signVal (s ⟨i + (k + 1), hik⟩)) := by ring
      _ = signVal (s ⟨i + k, by omega⟩) * (-1) := by rw [hstep]
      _ = ((-1 : ℝ) ^ k * signVal (s ⟨i, by omega⟩)) * (-1) := by rw [hprev]
      _ = (-1 : ℝ) ^ (k + 1) * signVal (s ⟨i, by omega⟩) := by rw [pow_succ]; ring

/-- Fundamental dichotomy lower bound on the `J`-Möbius ladder: for every configuration `s`,
either `s` has no frustrated ring edges (in which case `H_M(s) = H_M(S_0)`) or it has at least
`2` frustrated ring edges (in which case `H_M(s) ≥ H_M(S_1)` whenever `J ≥ 0`). -/
theorem mobiusHamiltonian_eval_ge_min (m : ℕ) (hm : 1 ≤ m) (J : ℝ) (s : Fin (4 * m) → Bool) :
    min ((mobiusHamiltonian m hm J).eval (mobiusStateS0 m))
        ((mobiusHamiltonian m hm J).eval (mobiusStateS1 m)) ≤
      (mobiusHamiltonian m hm J).eval s := by
  rw [mobiusHamiltonian_eval_S0, mobiusHamiltonian_eval_S1, mobiusHamiltonian_eval]
  by_cases hJ : J < 0
  · refine (min_le_left _ _).trans ?_
    have hring : -(4 * (m : ℝ)) ≤
        ∑ i : Fin (4 * m), signVal (s i) * signVal (s (ringNext m hm i)) := by
      rw [sum_ring_eq_sub_add_two_mul_frustrated]
      have hnn : (0 : ℝ) ≤ ((Finset.univ.filter (fun i : Fin (4 * m) =>
          signVal (s i) * signVal (s (ringNext m hm i)) = 1)).card : ℝ) := Nat.cast_nonneg _
      linarith
    have hcross : ∑ i : Fin (2 * m),
        signVal (s ⟨i.1, by omega⟩) * signVal (s ⟨i.1 + 2 * m, by omega⟩) ≤ 2 * (m : ℝ) := by
      calc ∑ i : Fin (2 * m),
            signVal (s ⟨i.1, by omega⟩) * signVal (s ⟨i.1 + 2 * m, by omega⟩)
          ≤ ∑ _i : Fin (2 * m), (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rcases (isSpin_iff _).mp
                ((isSpin_signVal (s ⟨i.1, by omega⟩)).mul
                  (isSpin_signVal (s ⟨i.1 + 2 * m, by omega⟩))) with h1 | hm1 <;>
              linarith
        _ = 2 * (m : ℝ) := by simp
    have hJmul : 2 * (m : ℝ) * J ≤
        J * ∑ i : Fin (2 * m),
          signVal (s ⟨i.1, by omega⟩) * signVal (s ⟨i.1 + 2 * m, by omega⟩) := by
      nlinarith
    linarith
  · have hJnn : 0 ≤ J := le_of_not_gt hJ
    set F := Finset.univ.filter (fun i : Fin (4 * m) =>
      signVal (s i) * signVal (s (ringNext m hm i)) = 1)
    by_cases hF0 : F.card = 0
    · -- Zero frustrated ring edges: all ring edges are `-1`, so all cross edges are `+1`.
      refine (min_le_left _ _).trans ?_
      have hall : ∀ i : Fin (4 * m), signVal (s i) * signVal (s (ringNext m hm i)) = -1 := by
        intro i
        have hnot : i ∉ F := by rw [Finset.card_eq_zero.mp hF0]; exact Finset.notMem_empty i
        have hne : signVal (s i) * signVal (s (ringNext m hm i)) ≠ 1 := by
          intro h1
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
        rcases (isSpin_iff _).mp ((isSpin_signVal _).mul (isSpin_signVal _)) with h1 | hm1
        · exact False.elim (hne h1)
        · exact hm1
      have hring : ∑ i : Fin (4 * m), signVal (s i) * signVal (s (ringNext m hm i)) =
          -(4 * (m : ℝ)) := by
        rw [sum_ring_eq_sub_add_two_mul_frustrated]
        change -(4 * (m : ℝ)) + 2 * (F.card : ℝ) = _
        rw [hF0]; simp
      have hcross : ∑ i : Fin (2 * m),
          signVal (s ⟨i.1, by omega⟩) * signVal (s ⟨i.1 + 2 * m, by omega⟩) =
          2 * (m : ℝ) := by
        trans ∑ _i : Fin (2 * m), (1 : ℝ)
        · refine Finset.sum_congr rfl fun i _ => ?_
          have h2m := signVal_add_of_all_antiparallel hm hall (2 * m) i.1 (by omega)
          rw [h2m, show (-1 : ℝ) ^ (2 * m) = 1 from Even.neg_one_pow ⟨m, by omega⟩, one_mul]
          exact signVal_mul_self _
        · simp
      rw [hring, hcross]
      linarith
    · -- At least 2 frustrated ring edges!
      refine (min_le_right _ _).trans ?_
      have hev := even_card_frustrated_ring m hm s
      change Even F.card at hev
      rcases hev with ⟨k, hk⟩
      have hge2 : (2 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast (by omega : 2 ≤ F.card)
      have hring : -(4 * (m : ℝ)) + 4 ≤
          ∑ i : Fin (4 * m), signVal (s i) * signVal (s (ringNext m hm i)) := by
        rw [sum_ring_eq_sub_add_two_mul_frustrated]
        change -(4 * (m : ℝ)) + 4 ≤ -(4 * (m : ℝ)) + 2 * (F.card : ℝ)
        linarith
      have hcross : -(2 * (m : ℝ)) ≤
          ∑ i : Fin (2 * m),
            signVal (s ⟨i.1, by omega⟩) * signVal (s ⟨i.1 + 2 * m, by omega⟩) := by
        calc -(2 * (m : ℝ))
            = ∑ _i : Fin (2 * m), (-1 : ℝ) := by simp
          _ ≤ ∑ i : Fin (2 * m),
                signVal (s ⟨i.1, by omega⟩) * signVal (s ⟨i.1 + 2 * m, by omega⟩) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rcases (isSpin_iff _).mp
                  ((isSpin_signVal (s ⟨i.1, by omega⟩)).mul
                    (isSpin_signVal (s ⟨i.1 + 2 * m, by omega⟩))) with h1 | hm1 <;>
                linarith
      have hJmul : -(2 * (m : ℝ) * J) ≤
          J * ∑ i : Fin (2 * m),
            signVal (s ⟨i.1, by omega⟩) * signVal (s ⟨i.1 + 2 * m, by omega⟩) := by
        nlinarith
      linarith

/-- Strict energy comparison between `S_0` and `S_1` (`main.tex:469`):
`H_M(S_0) < H_M(S_1) ↔ J < 4 / (4m)`. -/
theorem mobiusHamiltonian_S0_lt_S1_iff (m : ℕ) (hm : 1 ≤ m) (J : ℝ) :
    (mobiusHamiltonian m hm J).eval (mobiusStateS0 m) <
      (mobiusHamiltonian m hm J).eval (mobiusStateS1 m) ↔
      J < 4 / (4 * (m : ℝ)) := by
  rw [mobiusHamiltonian_eval_S0, mobiusHamiltonian_eval_S1]
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have h4mpos : (0 : ℝ) < 4 * (m : ℝ) := by linarith
  rw [lt_div_iff₀ h4mpos]
  constructor <;> intro h <;> linarith

/-- **Phase transition theorem, regime `J ≤ 4 / N`** (Section 4, `main.tex:469`):
for `N = 4m` (`m ≥ 1`), whenever `J ≤ 4 / (4m)`, the alternating state `S_0` is a global ground
state of the `J`-Möbius ladder. -/
theorem mobiusHamiltonian_groundState_S0_of_le (m : ℕ) (hm : 1 ≤ m) {J : ℝ}
    (hJ : J ≤ 4 / (4 * (m : ℝ))) :
    (mobiusHamiltonian m hm J).IsGroundState (mobiusStateS0 m) := by
  rw [IsingHamiltonian.isGroundState_iff]
  intro s
  have hle : (mobiusHamiltonian m hm J).eval (mobiusStateS0 m) ≤
      (mobiusHamiltonian m hm J).eval (mobiusStateS1 m) := by
    rw [mobiusHamiltonian_eval_S0, mobiusHamiltonian_eval_S1]
    have h4mpos : (0 : ℝ) < 4 * (m : ℝ) := by
      have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      linarith
    have hmul : J * (4 * (m : ℝ)) ≤ 4 := (le_div_iff₀ h4mpos).mp hJ
    linarith
  calc (mobiusHamiltonian m hm J).eval (mobiusStateS0 m)
      = min ((mobiusHamiltonian m hm J).eval (mobiusStateS0 m))
            ((mobiusHamiltonian m hm J).eval (mobiusStateS1 m)) := (min_eq_left hle).symm
    _ ≤ (mobiusHamiltonian m hm J).eval s := mobiusHamiltonian_eval_ge_min m hm J s

/-- **Phase transition theorem, regime `J ≥ 4 / N`** (Section 4, `main.tex:469`):
for `N = 4m` (`m ≥ 1`), whenever `4 / (4m) ≤ J`, the twisted state `S_1` is a global ground
state of the `J`-Möbius ladder. -/
theorem mobiusHamiltonian_groundState_S1_of_ge (m : ℕ) (hm : 1 ≤ m) {J : ℝ}
    (hJ : 4 / (4 * (m : ℝ)) ≤ J) :
    (mobiusHamiltonian m hm J).IsGroundState (mobiusStateS1 m) := by
  rw [IsingHamiltonian.isGroundState_iff]
  intro s
  have hle : (mobiusHamiltonian m hm J).eval (mobiusStateS1 m) ≤
      (mobiusHamiltonian m hm J).eval (mobiusStateS0 m) := by
    rw [mobiusHamiltonian_eval_S0, mobiusHamiltonian_eval_S1]
    have h4mpos : (0 : ℝ) < 4 * (m : ℝ) := by
      have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      linarith
    have hmul : 4 ≤ J * (4 * (m : ℝ)) := (div_le_iff₀ h4mpos).mp hJ
    linarith
  calc (mobiusHamiltonian m hm J).eval (mobiusStateS1 m)
      = min ((mobiusHamiltonian m hm J).eval (mobiusStateS0 m))
            ((mobiusHamiltonian m hm J).eval (mobiusStateS1 m)) := (min_eq_right hle).symm
    _ ≤ (mobiusHamiltonian m hm J).eval s := mobiusHamiltonian_eval_ge_min m hm J s

/-! ### The `N = 8` `J`-Möbius Ladder Spin Elimination (`main.tex:478-500`) -/

/-- The `N = 8` `J`-Möbius Ladder Hamiltonian `H_M^{(0)}` (`main.tex:479-480`),
identical to `mobiusHamiltonian 2 (by omega) J`. -/
noncomputable def mobius8H0 (J : ℝ) : IsingHamiltonian (Fin 8) :=
  mobiusHamiltonian 2 (by omega) J

/-- Explicit expanded formula of `H_M^{(0)}` matching `main.tex:479-480` term for term. -/
theorem mobius8H0_eval (J : ℝ) (s : Fin 8 → Bool) :
    (mobius8H0 J).eval s =
      signVal (s 0) * signVal (s 1) + signVal (s 0) * signVal (s 7) +
      signVal (s 1) * signVal (s 2) + signVal (s 2) * signVal (s 3) +
      signVal (s 3) * signVal (s 4) + signVal (s 4) * signVal (s 5) +
      signVal (s 5) * signVal (s 6) + signVal (s 6) * signVal (s 7) +
      J * (signVal (s 0) * signVal (s 4) + signVal (s 1) * signVal (s 5) +
           signVal (s 2) * signVal (s 6) + signVal (s 3) * signVal (s 7)) := by
  unfold mobius8H0
  rw [mobiusHamiltonian_eval, Fin.sum_univ_eight, Fin.sum_univ_four]
  have hr0 : ringNext 2 (by omega) 0 = 1 := rfl
  have hr1 : ringNext 2 (by omega) 1 = 2 := rfl
  have hr2 : ringNext 2 (by omega) 2 = 3 := rfl
  have hr3 : ringNext 2 (by omega) 3 = 4 := rfl
  have hr4 : ringNext 2 (by omega) 4 = 5 := rfl
  have hr5 : ringNext 2 (by omega) 5 = 6 := rfl
  have hr6 : ringNext 2 (by omega) 6 = 7 := rfl
  have hr7 : ringNext 2 (by omega) 7 = 0 := rfl
  rw [hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7]
  change (signVal (s 0) * signVal (s 1) + signVal (s 1) * signVal (s 2) +
    signVal (s 2) * signVal (s 3) + signVal (s 3) * signVal (s 4) +
    signVal (s 4) * signVal (s 5) + signVal (s 5) * signVal (s 6) +
    signVal (s 6) * signVal (s 7) + signVal (s 7) * signVal (s 0)) +
    J * (signVal (s 0) * signVal (s 4) + signVal (s 1) * signVal (s 5) +
    signVal (s 2) * signVal (s 6) + signVal (s 3) * signVal (s 7)) = _
  ring

/-- Printed formula for `H_M^{(3)}` in `main.tex:485-486` (with `- (1/2) J (...)`). -/
noncomputable def mobius8H3Paper (J s2 s4 s5 s7 s8 : ℝ) : ℝ :=
  -3 - s2 * s4 + s4 * s5 - s5 * s7 - s2 * s8 + s7 * s8 -
    (1 / 2 : ℝ) * J *
      (-3 + s2 * s4 - 2 * s2 * s5 - 2 * s2 * s7 - s4 * s7 +
        s5 * s7 + s2 * s8 + 2 * s4 * s8 - s5 * s8)

/-- Exact formula for `H_M^{(3)}` after eliminating spins `1, 3, 6` (indices `0, 2, 5`) for
`0 ≤ J ≤ 2` (with `+ (1/2) J (...)`). -/
noncomputable def mobius8H3Exact (J s2 s4 s5 s7 s8 : ℝ) : ℝ :=
  -3 - s2 * s4 + s4 * s5 - s5 * s7 - s2 * s8 + s7 * s8 +
    (1 / 2 : ℝ) * J *
      (-3 + s2 * s4 - 2 * s2 * s5 - 2 * s2 * s7 - s4 * s7 +
        s5 * s7 + s2 * s8 + 2 * s4 * s8 - s5 * s8)

/-- Auxiliary 3-spin gadget identity for `-|x + y + J z|` when `0 ≤ J ≤ 2`. -/
private theorem neg_abs_add_add_mul_of_le_two {J x y z : ℝ} (hJ0 : 0 ≤ J) (hJ2 : J ≤ 2)
    (hx : IsSpin x) (hy : IsSpin y) (hz : IsSpin z) :
    -|x + y + J * z| =
      -1 - J / 2 + (-1 + J / 2) * x * y - (J / 2) * x * z - (J / 2) * y * z := by
  rcases (isSpin_iff _).mp hx with rfl | rfl <;>
    rcases (isSpin_iff _).mp hy with rfl | rfl <;>
    rcases (isSpin_iff _).mp hz with rfl | rfl
  · rw [abs_of_nonneg (by linarith)]; ring
  · rw [abs_of_nonneg (by linarith)]; ring
  · rw [show (1 : ℝ) + -1 + J * 1 = J by ring, abs_of_nonneg hJ0]; ring
  · rw [show (1 : ℝ) + -1 + J * -1 = -J by ring, abs_neg, abs_of_nonneg hJ0]; ring
  · rw [show (-1 : ℝ) + 1 + J * 1 = J by ring, abs_of_nonneg hJ0]; ring
  · rw [show (-1 : ℝ) + 1 + J * -1 = -J by ring, abs_neg, abs_of_nonneg hJ0]; ring
  · rw [show (-1 : ℝ) + -1 + J * 1 = -(2 - J) by ring, abs_neg, abs_of_nonneg (by linarith)]; ring
  · rw [show (-1 : ℝ) + -1 + J * -1 = -(2 + J) by ring, abs_neg, abs_of_nonneg (by linarith)]; ring

/-- Exact minimization of `H_M^{(0)}` over the independent triple `{s_1, s_3, s_6}` (indices
`0, 2, 5`) equals `rem - |s_2 + s_8 + J s_5| - |s_2 + s_4 + J s_7| - |s_5 + s_7 + J s_2|`. -/
private theorem mobius8H0_elim025_eq_abs (J : ℝ) (s : Fin 8 → Bool) :
    ((mobius8H0 J).eliminateSet {0, 2, 5}).eval s =
      signVal (s 3) * signVal (s 4) + signVal (s 6) * signVal (s 7) +
        J * (signVal (s 3) * signVal (s 7)) -
        |signVal (s 1) + signVal (s 7) + J * signVal (s 4)| -
        |signVal (s 1) + signVal (s 3) + J * signVal (s 6)| -
        |signVal (s 4) + signVal (s 6) + J * signVal (s 1)| := by
  rw [IsingHamiltonian.eliminateSet_eval]
  let rem := signVal (s 3) * signVal (s 4) + signVal (s 6) * signVal (s 7) +
    J * (signVal (s 3) * signVal (s 7))
  let P1 := signVal (s 1) + signVal (s 7) + J * signVal (s 4)
  let P3 := signVal (s 1) + signVal (s 3) + J * signVal (s 6)
  let P6 := signVal (s 4) + signVal (s 6) + J * signVal (s 1)
  have hdecomp : ∀ t : {x : Fin 8 // x ∈ ({0, 2, 5} : Finset (Fin 8))} → Bool,
      (mobius8H0 J).eval
        (fun i => if hi : i ∈ ({0, 2, 5} : Finset (Fin 8)) then t ⟨i, hi⟩ else s i) =
      rem + signVal (t ⟨0, by decide⟩) * P1 + signVal (t ⟨2, by decide⟩) * P3 +
        signVal (t ⟨5, by decide⟩) * P6 := by
    intro t
    rw [mobius8H0_eval]
    simp only [rem, P1, P3, P6]
    have h0 : (0 : Fin 8) ∈ ({0, 2, 5} : Finset (Fin 8)) := by decide
    have h1 : (1 : Fin 8) ∉ ({0, 2, 5} : Finset (Fin 8)) := by decide
    have h2 : (2 : Fin 8) ∈ ({0, 2, 5} : Finset (Fin 8)) := by decide
    have h3 : (3 : Fin 8) ∉ ({0, 2, 5} : Finset (Fin 8)) := by decide
    have h4 : (4 : Fin 8) ∉ ({0, 2, 5} : Finset (Fin 8)) := by decide
    have h5 : (5 : Fin 8) ∈ ({0, 2, 5} : Finset (Fin 8)) := by decide
    have h6 : (6 : Fin 8) ∉ ({0, 2, 5} : Finset (Fin 8)) := by decide
    have h7 : (7 : Fin 8) ∉ ({0, 2, 5} : Finset (Fin 8)) := by decide
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceDIte]
    ring
  refine le_antisymm ?_ ?_
  · classical
    let tOpt : {x : Fin 8 // x ∈ ({0, 2, 5} : Finset (Fin 8))} → Bool := fun x =>
      if x.1 = 0 then decide (0 < P1)
      else if x.1 = 2 then decide (0 < P3)
      else decide (0 < P6)
    refine (Finset.inf'_le _ (Finset.mem_univ tOpt)).trans_eq ?_
    rw [hdecomp tOpt]
    have hs1 : signVal (tOpt ⟨0, by decide⟩) * P1 = -|P1| := by
      change signVal (decide (0 < P1)) * P1 = -|P1|
      by_cases h : 0 < P1
      · simp [h, abs_of_pos h]
      · simp [h, abs_of_nonpos (le_of_not_gt h)]
    have hs3 : signVal (tOpt ⟨2, by decide⟩) * P3 = -|P3| := by
      have ht2 : tOpt ⟨2, by decide⟩ = decide (0 < P3) := by
        simp [tOpt]
      rw [ht2]
      by_cases h : 0 < P3
      · simp [h, abs_of_pos h]
      · simp [h, abs_of_nonpos (le_of_not_gt h)]
    have hs6 : signVal (tOpt ⟨5, by decide⟩) * P6 = -|P6| := by
      have ht5 : tOpt ⟨5, by decide⟩ = decide (0 < P6) := by
        simp [tOpt]
      rw [ht5]
      by_cases h : 0 < P6
      · simp [h, abs_of_pos h]
      · simp [h, abs_of_nonpos (le_of_not_gt h)]
    rw [hs1, hs3, hs6]
    ring
  · refine Finset.le_inf' Finset.univ_nonempty _ fun t _ => ?_
    rw [hdecomp t]
    have h1 := (isSpin_signVal (t ⟨0, by decide⟩)).neg_abs_le_mul P1
    have h3 := (isSpin_signVal (t ⟨2, by decide⟩)).neg_abs_le_mul P3
    have h6 := (isSpin_signVal (t ⟨5, by decide⟩)).neg_abs_le_mul P6
    linarith

/-- **Formalization Note 2 (sharp repair for `H_M^{(3)}`, `main.tex:483-488`)**:
For all `0 ≤ J ≤ 2` and every spin configuration, eliminating spins `s_1, s_3, s_6` from
`H_M^{(0)}` equals `mobius8H3Exact` (with `+(1/2) J (...)` rather than `-(1/2) J (...)`). -/
theorem mobius8H3_exact_reduction {J : ℝ} (hJ0 : 0 ≤ J) (hJ2 : J ≤ 2) (s : Fin 8 → Bool) :
    ((mobius8H0 J).eliminateSet {0, 2, 5}).eval s =
      mobius8H3Exact J (signVal (s 1)) (signVal (s 3)) (signVal (s 4))
        (signVal (s 6)) (signVal (s 7)) := by
  rw [mobius8H0_elim025_eq_abs]
  have h1 := neg_abs_add_add_mul_of_le_two hJ0 hJ2
    (isSpin_signVal (s 1)) (isSpin_signVal (s 7)) (isSpin_signVal (s 4))
  have h2 := neg_abs_add_add_mul_of_le_two hJ0 hJ2
    (isSpin_signVal (s 1)) (isSpin_signVal (s 3)) (isSpin_signVal (s 6))
  have h3 := neg_abs_add_add_mul_of_le_two hJ0 hJ2
    (isSpin_signVal (s 4)) (isSpin_signVal (s 6)) (isSpin_signVal (s 1))
  unfold mobius8H3Exact
  linarith

/-- **Formalization Note 2 (counterexample to the printed sign in `H_M^{(3)}`,
`main.tex:485-486`)**: At `J = 1/2` (the critical point) and `s = (+1, ..., +1)`, the exact
reduced energy `min_{s_1, s_3, s_6} H_M^{(0)}` equals `-4`, whereas the printed formula
`mobius8H3Paper` with `-(1/2) J (...)` evaluates to `0 ≠ -4`. -/
theorem mobius8H3_paper_sign_counterexample :
    ((mobius8H0 (1 / 2)).eliminateSet {0, 2, 5}).eval (fun _ => false) ≠
      mobius8H3Paper (1 / 2) 1 1 1 1 1 := by
  rw [mobius8H3_exact_reduction (by norm_num) (by norm_num)]
  simp [mobius8H3Exact, mobius8H3Paper]
  norm_num

/-- Printed piecewise formula for `H_M^{(6)}` in `main.tex:494-499`. -/
noncomputable def mobius8H6Paper (J s5 s7 : ℝ) : ℝ :=
  if J ≥ 1 / 2 then -4 - 4 * J else -6 + (2 * J - 1) * s5 * s7

/-- Exact piecewise formula for `H_M^{(6)}` after eliminating spins `1, 2, 3, 4, 6, 8` (indices
`0, 1, 2, 3, 5, 7`) for `J ≥ 0`: `-4 - 4J` for `J ≥ 1/2` and `-6 + 2(2J - 1) s_5 s_7` for
`0 ≤ J < 1/2`. -/
noncomputable def mobius8H6Exact (J s5 s7 : ℝ) : ℝ :=
  if J ≥ 1 / 2 then -4 - 4 * J else -6 + 2 * (2 * J - 1) * s5 * s7

/-- **Formalization Note 3 (sharp repair for `H_M^{(6)}`, `main.tex:492-500`)**:
For all `J ≥ 0` and every spin configuration `s`, eliminating spins `{1, 2, 3, 4, 6, 8}`
(indices `{0, 1, 2, 3, 5, 7}`) from `H_M^{(0)}` equals `mobius8H6Exact J (s_5) (s_7)`,
recovering the exact critical value `J = 1/2` and ground-state back-mapping to `S_0` and `S_1`. -/
theorem mobius8H6_exact_reduction {J : ℝ} (hJ0 : 0 ≤ J) (s : Fin 8 → Bool) :
    ((mobius8H0 J).eliminateSet {0, 1, 2, 3, 5, 7}).eval s =
      mobius8H6Exact J (signVal (s 4)) (signVal (s 6)) := by
  rw [IsingHamiltonian.eliminateSet_eval]
  set I : Finset (Fin 8) := {0, 1, 2, 3, 5, 7}
  have h4n : (4 : Fin 8) ∉ I := by decide
  have h6n : (6 : Fin 8) ∉ I := by decide
  -- First, for any `t : I → Bool`, prove the lower bound!
  have hlower : ∀ t : {x : Fin 8 // x ∈ I} → Bool,
      mobius8H6Exact J (signVal (s 4)) (signVal (s 6)) ≤
        (mobius8H0 J).eval (fun i => if hi : i ∈ I then t ⟨i, hi⟩ else s i) := by
    intro t
    let u : Fin 8 → Bool := fun i => if hi : i ∈ I then t ⟨i, hi⟩ else s i
    have hu4 : u 4 = s 4 := by simp [u, h4n]
    have hu6 : u 6 = s 6 := by simp [u, h6n]
    by_cases hsame : s 4 = s 6
    · -- `s_5 * s_7 = +1`: `mobius8H6Exact = min (-8 + 4J) (-4 - 4J)`
      have hmin := mobiusHamiltonian_eval_ge_min 2 (by omega) J u
      rw [mobiusHamiltonian_eval_S0, mobiusHamiltonian_eval_S1] at hmin
      have hprod : signVal (s 4) * signVal (s 6) = 1 := by rw [hsame]; exact signVal_mul_self _
      change min _ _ ≤ (mobius8H0 J).eval u at hmin
      unfold mobius8H6Exact
      split_ifs with hJhalf
      · have hle : -4 - 4 * J ≤ min (-(4 * (2 : ℝ)) + 2 * (2 : ℝ) * J)
            (-(4 * (2 : ℝ)) + 4 - 2 * (2 : ℝ) * J) :=
          le_min (by linarith) (by linarith)
        exact hle.trans hmin
      · have hle : -6 + 2 * (2 * J - 1) * signVal (s 4) * signVal (s 6) ≤
            min (-(4 * (2 : ℝ)) + 2 * (2 : ℝ) * J) (-(4 * (2 : ℝ)) + 4 - 2 * (2 : ℝ) * J) := by
          rw [mul_assoc, hprod, mul_one]
          exact le_min (by linarith) (by linarith)
        exact hle.trans hmin
    · -- `s_5 * s_7 = -1`: `u 4 ≠ u 6`, so `u` cannot have all ring edges `-1` (`eval u ≥ -4 - 4J`).
      have hprod : signVal (s 4) * signVal (s 6) = -1 := by
        cases h4 : s 4 <;> cases h6 : s 6 <;> simp_all
      have htarget : mobius8H6Exact J (signVal (s 4)) (signVal (s 6)) = -4 - 4 * J := by
        unfold mobius8H6Exact
        split_ifs
        · rfl
        · rw [mul_assoc, hprod]; ring
      rw [htarget]
      -- Show `u` has at least one frustrated ring edge, hence at least 2!
      set F := Finset.univ.filter (fun i : Fin 8 =>
        signVal (u i) * signVal (u (ringNext 2 (by omega) i)) = 1)
      have hFne : F.card ≠ 0 := by
        intro hF0
        have hall : ∀ i : Fin 8, signVal (u i) * signVal (u (ringNext 2 (by omega) i)) = -1 := by
          intro i
          have hnot : i ∉ F := by rw [Finset.card_eq_zero.mp hF0]; exact Finset.notMem_empty i
          have hne : signVal (u i) * signVal (u (ringNext 2 (by omega) i)) ≠ 1 := by
            intro h1
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
          rcases (isSpin_iff _).mp ((isSpin_signVal _).mul (isSpin_signVal _)) with h1 | hm1
          · exact False.elim (hne h1)
          · exact hm1
        have hstep2 := signVal_add_of_all_antiparallel (m := 2) (by omega) hall 2 4 (by omega)
        have hu46 : signVal (u 6) = signVal (u 4) := by simpa using hstep2
        rw [hu4, hu6] at hu46
        cases h4 : s 4 <;> cases h6 : s 6
        · exact hsame (h4.trans h6.symm)
        · rw [h4, h6] at hu46; norm_num at hu46
        · rw [h4, h6] at hu46; norm_num at hu46
        · exact hsame (h4.trans h6.symm)
      have hev := even_card_frustrated_ring 2 (by omega) u
      change Even F.card at hev
      rcases hev with ⟨k, hk⟩
      have hge2 : (2 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast (by omega : 2 ≤ F.card)
      unfold mobius8H0
      rw [mobiusHamiltonian_eval]
      have hring : (-4 : ℝ) ≤
          ∑ i : Fin 8, signVal (u i) * signVal (u (ringNext 2 (by omega) i)) := by
        have h := sum_ring_eq_sub_add_two_mul_frustrated 2 (by omega) u
        change _ = -(4 * (2 : ℝ)) + 2 * (F.card : ℝ) at h
        linarith
      have hcross : (-4 : ℝ) ≤
          ∑ i : Fin 4, signVal (u ⟨i.1, by omega⟩) * signVal (u ⟨i.1 + 4, by omega⟩) := by
        calc (-4 : ℝ) = ∑ _i : Fin 4, (-1 : ℝ) := by simp
          _ ≤ _ := Finset.sum_le_sum fun i _ => by
            rcases (isSpin_iff _).mp
                ((isSpin_signVal (u ⟨i.1, by omega⟩)).mul
                  (isSpin_signVal (u ⟨i.1 + 4, by omega⟩))) with h1 | hm1 <;>
              linarith
      nlinarith
  -- Second, exhibit an attaining witness `t : I → Bool` matching `mobius8H6Exact`!
  refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun t _ => hlower t)
  by_cases hsame : s 4 = s 6
  · by_cases hJhalf : J ≥ 1 / 2
    · -- Witness `B` achieving `-4 - 4J` with `u 4 = u 6 = s 4`:
      -- `u = (!b, b, !b, !b, b, !b, b, b)` where `b = s 4`.
      let b : Bool := s 4
      let tB : {x : Fin 8 // x ∈ I} → Bool := fun x =>
        if x.1 = 1 ∨ x.1 = 7 then b else !b
      refine (Finset.inf'_le _ (Finset.mem_univ tB)).trans_eq ?_
      rw [mobius8H0_eval]
      unfold mobius8H6Exact
      simp only [hJhalf, ↓reduceIte]
      have h0 : (0 : Fin 8) ∈ I := by decide
      have h1 : (1 : Fin 8) ∈ I := by decide
      have h2 : (2 : Fin 8) ∈ I := by decide
      have h3 : (3 : Fin 8) ∈ I := by decide
      have h5 : (5 : Fin 8) ∈ I := by decide
      have h7 : (7 : Fin 8) ∈ I := by decide
      simp only [h0, h1, h2, h3, h4n, h5, h6n, h7, ↓reduceDIte, tB, ← hsame]
      cases hb : s 4 <;> simp [b, hb] <;> ring
    · -- Witness `A` (`S_0` aligned with `s 4 = s 6 = b`): `(b, !b, ..., !b)` gives `-8 + 4J`.
      let b : Bool := s 4
      let tA : {x : Fin 8 // x ∈ I} → Bool := fun x =>
        if x.1 = 0 ∨ x.1 = 2 then b else !b
      refine (Finset.inf'_le _ (Finset.mem_univ tA)).trans_eq ?_
      rw [mobius8H0_eval]
      unfold mobius8H6Exact
      simp only [hJhalf, ↓reduceIte]
      have h0 : (0 : Fin 8) ∈ I := by decide
      have h1 : (1 : Fin 8) ∈ I := by decide
      have h2 : (2 : Fin 8) ∈ I := by decide
      have h3 : (3 : Fin 8) ∈ I := by decide
      have h5 : (5 : Fin 8) ∈ I := by decide
      have h7 : (7 : Fin 8) ∈ I := by decide
      simp only [h0, h1, h2, h3, h4n, h5, h6n, h7, ↓reduceDIte, tA, ← hsame]
      cases hb : s 4 <;> simp [b, hb] <;> ring
  · -- `s 4 ≠ s 6`: witness `C` `(!b, b, b, !b, b, !b, !b, b)` achieves `-4 - 4J`!
    let b : Bool := s 4
    have hs6 : s 6 = !b := by
      cases h4 : s 4 <;> cases h6 : s 6 <;> simp_all [b]
    let tC : {x : Fin 8 // x ∈ I} → Bool := fun x =>
      if x.1 = 1 ∨ x.1 = 2 ∨ x.1 = 7 then b else !b
    refine (Finset.inf'_le _ (Finset.mem_univ tC)).trans_eq ?_
    rw [mobius8H0_eval]
    unfold mobius8H6Exact
    have h0 : (0 : Fin 8) ∈ I := by decide
    have h1 : (1 : Fin 8) ∈ I := by decide
    have h2 : (2 : Fin 8) ∈ I := by decide
    have h3 : (3 : Fin 8) ∈ I := by decide
    have h5 : (5 : Fin 8) ∈ I := by decide
    have h7 : (7 : Fin 8) ∈ I := by decide
    simp only [h0, h1, h2, h3, h4n, h5, h6n, h7, ↓reduceDIte, tC, hs6]
    by_cases hJhalf : J ≥ 1 / 2
    · simp only [hJhalf, ↓reduceIte]
      cases hb : s 4 <;> simp [b, hb] <;> ring
    · simp only [hJhalf, ↓reduceIte]
      cases hb : s 4 <;> simp [b, hb] <;> ring

/-- **Formalization Note 3 (counterexample to the printed `J < 1/2` branch of `H_M^{(6)}`,
`main.tex:494-499`)**: At `J = 0` and `s_5 = s_7 = 1`, the exact reduced energy equals `-8`,
whereas the printed formula `-6 + (2J - 1) s_5 s_7` evaluates to `-7 ≠ -8`. -/
theorem mobius8H6_paper_factor_counterexample :
    ((mobius8H0 0).eliminateSet {0, 1, 2, 3, 5, 7}).eval (fun _ => false) ≠
      mobius8H6Paper 0 1 1 := by
  rw [mobius8H6_exact_reduction (by norm_num)]
  simp [mobius8H6Exact, mobius8H6Paper]
  norm_num

end Papers.arxiv_2505_07163
