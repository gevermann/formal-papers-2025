module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eteri Samsonadze, "The sufficient
   conditions for insolvability of some Diophantine equations of $n$-th degree",
   arXiv:2505.07878 (arXiv:2505.07878v1), https://arxiv.org/abs/2505.07878. Original paper
   copyright (c) 2025 Eteri Samsonadze, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Rat.Init
public import Papers.arxiv_2505_07878.Preliminaries

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditions for Equality of Nonnegative Solution Counts

Formalization of the core scaling-invariance theory in Section 2 of Eteri Samsonadze,
*The sufficient conditions for insolvability of some Diophantine equations of $n$-th degree*
(`arXiv:2505.07878v1`, <https://arxiv.org/abs/2505.07878>), establishing modular residue-class
decomposition of solution counts and invariance under multiplication by powers of `φ`-divisors.
The concrete families, Diophantine examples, and counterexamples of Section 2 are proved in
`Papers.arxiv_2505_07878.InvarianceExamples`.

## Main declarations

* **Modular residue-class decomposition**: `remainderCarrySum`, `remainderCarrySum_def`,
  `remainderCarrySum_zero_right`, `powerSum_mul_add_eq`, `powerSumSolCount_mul_pow_pow_eq_sum`,
  `solCount_mul_add_eq_zero_of_not_dvd`.
* **Invariance criteria**: `powerSumSolCount_mul_pow_eq_of_modEq_one`,
  `powerSumSolCount_mul_pow_totient_mul_eq_of_prime`,
  `powerSumSolCount_mul_pow_eq_of_totient_dvd`, `powerSumSolCount_mul_pow_totient_mul_eq`,
  `powerSumSolCount_mul_prod_pow_eq`, `powerSumSolCount_mul_prod_phiDivisor_eq`,
  `powerSumSolCount_mul_prod_phiDivisor_two_eq`, `powerSumSolCount_mul_factor_phiDivisor_eq`.

## Source correspondence

`main.tex` (`arXiv:2505.07878v1`), Section 2 (ll. 101–300):

* `\label{lem-2-1}`, `\eqref{eq-2-1}`, l. 132: `remainderCarrySum`, `powerSum_mul_add_eq`,
  `powerSumSolCount_mul_pow_pow_eq_sum`, `solCount_mul_add_eq_zero_of_not_dvd`.
* `\label{prop-1}`, `\eqref{eq-2-3}`: `powerSumSolCount_mul_pow_eq_of_modEq_one`.
* `\eqref{eq-2-4}`: `powerSumSolCount_mul_pow_totient_mul_eq_of_prime`.
* `\label{prop-2}`, `\eqref{eq-2-10}`: `powerSumSolCount_mul_pow_eq_of_totient_dvd`.
* `\label{thm-1}`, `\eqref{eq-2-11}`: `powerSumSolCount_mul_pow_totient_mul_eq`.
* `\label{lem-2-4}` (repaired uniform-`b'` form): `powerSumSolCount_mul_prod_pow_eq`.
* `\label{thm-2}`, `\eqref{eq-2-12}`, `\eqref{eq-2-13}`:
  `powerSumSolCount_mul_prod_phiDivisor_eq`, `powerSumSolCount_mul_prod_phiDivisor_two_eq`,
  `powerSumSolCount_mul_factor_phiDivisor_eq`.

## Formalization Notes

`\label{lem-2-4}` (ll. 267–270) fixes `b` in the hypothesis instead of quantifying over all
nonnegative `b'`; `powerSumSolCount_mul_prod_pow_eq` proves the repaired uniform-`b'` statement
used in the proof (ll. 272–281), while `printed_lem_2_4_counterexample` in `InvarianceExamples`
gives a counterexample to the fixed-`b` statement.
-/

public section

namespace Papers.arxiv_2505_07878

section ModularDecomposition

/-- The mixed binomial carry term `M = ∑ i, ∑ j ∈ Ico 1 n, C_n^j * l^(n-j) * x_i^(n-j) * t_i^j`
arising from expanding `∑ i, (l * x_i + t_i)^n`. -/
def remainderCarrySum (m n l : ℕ) (x t : Fin m → ℕ) : ℕ :=
  ∑ i : Fin m, ∑ j ∈ Finset.Ico 1 n, n.choose j * l ^ (n - j) * x i ^ (n - j) * t i ^ j

/-- Definitional unfolding of `remainderCarrySum`. -/
theorem remainderCarrySum_def (m n l : ℕ) (x t : Fin m → ℕ) :
    remainderCarrySum m n l x t =
      ∑ i : Fin m, ∑ j ∈ Finset.Ico 1 n, n.choose j * l ^ (n - j) * x i ^ (n - j) * t i ^ j := by
  rfl

/-- When the residue tuple `t` is identically zero, `remainderCarrySum` vanishes. -/
@[simp]
theorem remainderCarrySum_zero_right (m n l : ℕ) (x : Fin m → ℕ) :
    remainderCarrySum m n l x (fun _ ↦ 0) = 0 := by
  rw [remainderCarrySum_def]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
  simp [zero_pow (by omega : j ≠ 0)]

/-- For `1 ≤ n`, binomial expansion of `∑ i, (l * x i + t i) ^ n` into the `l ^ n`-scaled
power sum, the mixed carry term `remainderCarrySum`, and the residue power sum. -/
theorem powerSum_mul_add_eq (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (l : ℕ) (x t : Fin m → ℕ) :
    powerSum m n (fun i ↦ l * x i + t i) =
      l ^ n * powerSum m n x + remainderCarrySum m n l x t + powerSum m n t := by
  rw [powerSum_def, powerSum_def, remainderCarrySum_def, powerSum_def, Finset.mul_sum]
  have hterm : ∀ i : Fin m, (l * x i + t i) ^ n =
      l ^ n * x i ^ n +
        (∑ j ∈ Finset.Ico 1 n, n.choose j * l ^ (n - j) * x i ^ (n - j) * t i ^ j) +
        t i ^ n := by
    intro i
    rw [add_comm (l * x i) (t i), add_pow (t i) (l * x i) n, Finset.sum_range_succ,
      Finset.range_eq_Ico]
    simp only [Nat.cast_id]
    have hbot : ∑ j ∈ Finset.Ico 0 n, t i ^ j * (l * x i) ^ (n - j) * n.choose j =
        t i ^ 0 * (l * x i) ^ n * n.choose 0 +
          ∑ j ∈ Finset.Ico 1 n, t i ^ j * (l * x i) ^ (n - j) * n.choose j :=
      Finset.sum_eq_sum_Ico_succ_bot hn _
    rw [hbot]
    simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.sub_self, mul_one,
      Nat.choose_self]
    have hmid : ∑ j ∈ Finset.Ico 1 n, t i ^ j * (l * x i) ^ (n - j) * n.choose j =
        ∑ j ∈ Finset.Ico 1 n, n.choose j * l ^ (n - j) * x i ^ (n - j) * t i ^ j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow]
      ring
    rw [hmid, mul_pow]
  simp_rw [hterm, Finset.sum_add_distrib]

private def residueQuotEquiv {m n l s b : ℕ} (hn : 1 ≤ n) (hl : 2 ≤ l) (hs : 1 ≤ s) :
    {y : Fin m → ℕ // powerSum m n y = b * (l ^ n) ^ s} ≃
      Σ t : Fin m → Fin l,
        {x : Fin m → ℕ //
          (powerSum m n x : ℚ) +
            ((remainderCarrySum m n l x (fun i ↦ (t i : ℕ)) +
              powerSum m n (fun i ↦ (t i : ℕ)) : ℕ) : ℚ) / (l ^ n : ℚ) =
            ((b * (l ^ n) ^ (s - 1) : ℕ) : ℚ)} :=
  let hl0 : 0 < l := by omega
  let hln0 : (l ^ n : ℚ) ≠ 0 := by positivity
  { toFun y :=
      ⟨fun i ↦ ⟨y.1 i % l, Nat.mod_lt (y.1 i) hl0⟩,
        ⟨fun i ↦ y.1 i / l, by
          have hy : (fun i ↦ l * (y.1 i / l) + y.1 i % l) = y.1 :=
            funext fun i ↦ Nat.div_add_mod (y.1 i) l
          have hpow : powerSum m n (fun i ↦ l * (y.1 i / l) + y.1 i % l) = b * (l ^ n) ^ s :=
            (congrArg (powerSum m n) hy).trans y.2
          rw [powerSum_mul_add_eq m hn l] at hpow
          have hpowQ : ((l ^ n * powerSum m n (fun i ↦ y.1 i / l) +
              (remainderCarrySum m n l (fun i ↦ y.1 i / l) (fun i ↦ y.1 i % l) +
                powerSum m n (fun i ↦ y.1 i % l)) : ℕ) : ℚ) =
              ((b * ((l ^ n) ^ (s - 1) * l ^ n) : ℕ) : ℚ) := by
            have hpow' : l ^ n * powerSum m n (fun i ↦ y.1 i / l) +
                (remainderCarrySum m n l (fun i ↦ y.1 i / l) (fun i ↦ y.1 i % l) +
                  powerSum m n (fun i ↦ y.1 i % l)) =
                b * ((l ^ n) ^ (s - 1) * l ^ n) := by
              rw [← pow_succ, Nat.sub_add_cancel hs]
              omega
            exact_mod_cast hpow'
          push_cast at hpowQ
          apply mul_left_cancel₀ hln0
          rw [mul_add, mul_div_cancel₀ _ hln0]
          push_cast
          rw [hpowQ]
          ring⟩⟩
    invFun p :=
      ⟨fun i ↦ l * p.2.1 i + (p.1 i : ℕ), by
        have hq := p.2.2
        have hmul := congrArg (fun z : ℚ ↦ (l ^ n : ℚ) * z) hq
        rw [mul_add, mul_div_cancel₀ _ hln0] at hmul
        have hnat : l ^ n * powerSum m n p.2.1 +
            (remainderCarrySum m n l p.2.1 (fun i ↦ (p.1 i : ℕ)) +
              powerSum m n (fun i ↦ (p.1 i : ℕ))) =
            b * (l ^ n) ^ s := by
          have hmulN : ((l ^ n * powerSum m n p.2.1 +
              (remainderCarrySum m n l p.2.1 (fun i ↦ (p.1 i : ℕ)) +
                powerSum m n (fun i ↦ (p.1 i : ℕ))) : ℕ) : ℚ) =
              ((b * ((l ^ n) ^ (s - 1) * l ^ n) : ℕ) : ℚ) := by
            push_cast
            push_cast at hmul
            rw [hmul]
            ring
          have hnat' : l ^ n * powerSum m n p.2.1 +
              (remainderCarrySum m n l p.2.1 (fun i ↦ (p.1 i : ℕ)) +
                powerSum m n (fun i ↦ (p.1 i : ℕ))) =
              b * ((l ^ n) ^ (s - 1) * l ^ n) := by
            exact_mod_cast hmulN
          rw [hnat', ← pow_succ, Nat.sub_add_cancel hs]
        rw [powerSum_mul_add_eq m hn l]
        omega⟩
    left_inv y := Subtype.ext (funext fun i ↦ Nat.div_add_mod (y.1 i) l)
    right_inv p := by
      rcases p with ⟨t, ⟨x, hx⟩⟩
      have ht_eq : (fun i ↦ (⟨(l * x i + (t i : ℕ)) % l,
          Nat.mod_lt _ hl0⟩ : Fin l)) = t := by
        ext i
        simp [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (t i).isLt]
      have hx_eq : (fun i ↦ (l * x i + (t i : ℕ)) / l) = x := by
        ext i
        rw [Nat.mul_add_div hl0, Nat.div_eq_of_lt (t i).isLt, add_zero]
      exact Sigma.ext ht_eq (Subtype.heq_iff_coe_eq
        (fun _ ↦ by simp only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (t _).isLt]) |>.mpr
        hx_eq) }

/-- For `1 ≤ n`, `2 ≤ l`, and `1 ≤ s`, `powerSumSolCount m n (b * (l ^ n) ^ s)` decomposes over
residue tuples `t : Fin m → Fin l` as the sum of solution counts of
`(powerSum m n x : ℚ) + ((remainderCarrySum m n l x (fun i ↦ (t i : ℕ)) +
powerSum m n (fun i ↦ (t i : ℕ)) : ℕ) : ℚ) / (l ^ n : ℚ) =
((b * (l ^ n) ^ (s - 1) : ℕ) : ℚ)`. -/
theorem powerSumSolCount_mul_pow_pow_eq_sum {m n l s b : ℕ}
    (hn : 1 ≤ n) (hl : 2 ≤ l) (hs : 1 ≤ s) :
    powerSumSolCount m n (b * (l ^ n) ^ s) =
      ∑ t : Fin m → Fin l,
        solCount m
          (fun x ↦ (powerSum m n x : ℚ) +
            ((remainderCarrySum m n l x (fun i ↦ (t i : ℕ)) +
              powerSum m n (fun i ↦ (t i : ℕ)) : ℕ) : ℚ) / (l ^ n : ℚ))
          ((b * (l ^ n) ^ (s - 1) : ℕ) : ℚ) := by
  have hequiv := residueQuotEquiv (m := m) (n := n) (l := l) (s := s) (b := b) hn hl hs
  have hfin_tot : Finite {y : Fin m → ℕ // powerSum m n y = b * (l ^ n) ^ s} :=
    finite_powerSum_sol m hn (b * (l ^ n) ^ s)
  have hfin_fib : ∀ t : Fin m → Fin l,
      Finite {x : Fin m → ℕ //
        (powerSum m n x : ℚ) +
          ((remainderCarrySum m n l x (fun i ↦ (t i : ℕ)) +
            powerSum m n (fun i ↦ (t i : ℕ)) : ℕ) : ℚ) / (l ^ n : ℚ) =
          ((b * (l ^ n) ^ (s - 1) : ℕ) : ℚ)} := by
    intro t
    refine Finite.of_injective (fun x ↦ hequiv.symm ⟨t, x⟩) ?_
    intro x₁ x₂ h
    have h' := hequiv.symm.injective h
    exact (Sigma.ext_iff.mp h').2 |> eq_of_heq
  rw [powerSumSolCount_def, solCount_def, Nat.card_congr hequiv, Nat.card_sigma]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [solCount_def]

/-- For `1 ≤ l`, a summand in `powerSumSolCount_mul_pow_pow_eq_sum` vanishes whenever `l ^ n`
does not divide `remainderCarrySum m n l x t + powerSum m n t` for any `x`. -/
theorem solCount_mul_add_eq_zero_of_not_dvd {m n l d : ℕ} (hl : 1 ≤ l)
    (t : Fin m → ℕ)
    (hndvd : ∀ x : Fin m → ℕ, ¬ l ^ n ∣ remainderCarrySum m n l x t + powerSum m n t) :
    solCount m
      (fun x ↦ (powerSum m n x : ℚ) +
        ((remainderCarrySum m n l x t + powerSum m n t : ℕ) : ℚ) / (l ^ n : ℚ))
      (d : ℚ) = 0 := by
  have hempty : IsEmpty {x : Fin m → ℕ //
      (powerSum m n x : ℚ) +
        ((remainderCarrySum m n l x t + powerSum m n t : ℕ) : ℚ) / (l ^ n : ℚ) = (d : ℚ)} := by
    refine ⟨fun ⟨x, hx⟩ ↦ ?_⟩
    have hln0 : (l ^ n : ℚ) ≠ 0 := by positivity
    have hq : ((remainderCarrySum m n l x t + powerSum m n t : ℕ) : ℚ) =
        ((d - powerSum m n x : ℤ) * (l ^ n : ℤ) : ℤ) := by
      have hdiv : ((remainderCarrySum m n l x t + powerSum m n t : ℕ) : ℚ) / (l ^ n : ℚ) =
          (d : ℚ) - (powerSum m n x : ℚ) := eq_sub_of_add_eq' hx
      push_cast
      push_cast at hdiv
      rw [← hdiv, div_mul_cancel₀ _ hln0]
    have hz : ((remainderCarrySum m n l x t + powerSum m n t : ℕ) : ℤ) =
        (d - powerSum m n x : ℤ) * (l ^ n : ℤ) := by
      exact_mod_cast hq
    have hdvd : l ^ n ∣ remainderCarrySum m n l x t + powerSum m n t := by
      rw [← Int.natCast_dvd_natCast]
      exact ⟨d - powerSum m n x, by push_cast; push_cast at hz; rw [mul_comm, hz]⟩
    exact hndvd x hdvd
  rw [solCount_def]
  exact @Nat.card_of_isEmpty _ hempty

private theorem powerSumSolCount_mul_pow_step_of_not_dvd {m n l s b : ℕ}
    (hn : 1 ≤ n) (hl : 2 ≤ l) (hs : 1 ≤ s)
    (hndvd : ∀ t : Fin m → Fin l, (∃ i, (t i : ℕ) ≠ 0) →
      ∀ x : Fin m → ℕ, ¬ l ^ n ∣
        remainderCarrySum m n l x (fun i ↦ (t i : ℕ)) + powerSum m n (fun i ↦ (t i : ℕ))) :
    powerSumSolCount m n (b * (l ^ n) ^ s) = powerSumSolCount m n (b * (l ^ n) ^ (s - 1)) := by
  rw [powerSumSolCount_mul_pow_pow_eq_sum hn hl hs, Finset.sum_eq_single (fun _ ↦ ⟨0, by omega⟩)]
  · dsimp only
    have ht0 : powerSum m n (fun _ : Fin m ↦ 0) = 0 := by
      rw [powerSum_def]
      simp [zero_pow (by omega : n ≠ 0)]
    simp_rw [remainderCarrySum_zero_right m n, ht0, add_zero, Nat.cast_zero, zero_div, add_zero]
    rw [powerSumSolCount_def, solCount_def, solCount_def]
    refine Nat.card_congr
      { toFun x := ⟨x.1, by exact_mod_cast x.2⟩
        invFun x := ⟨x.1, by exact_mod_cast x.2⟩
        left_inv _ := rfl
        right_inv _ := rfl }
  · intro t _ htne
    have hex : ∃ i, (t i : ℕ) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply htne
      ext i
      exact hall i
    exact solCount_mul_add_eq_zero_of_not_dvd (by omega) _ (hndvd t hex)
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

end ModularDecomposition

section InvarianceCriteria

private theorem modEq_finset_sum {ι : Type*} (s : Finset ι) {f g : ι → ℕ} {M : ℕ}
    (h : ∀ i ∈ s, f i ≡ g i [MOD M]) : (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [MOD M] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq.refl]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- If `1 ≤ n`, `1 < l`, `x ^ n ≡ 1 [MOD l]` whenever `¬ l ∣ x`, `m < l`, and `1 ≤ s`, then
`powerSumSolCount m n (b * (l ^ s) ^ n) = powerSumSolCount m n b`. -/
theorem powerSumSolCount_mul_pow_eq_of_modEq_one {m n l s b : ℕ}
    (hn : 1 ≤ n) (hl : 1 < l) (hcong : ∀ x : ℕ, ¬ l ∣ x → x ^ n ≡ 1 [MOD l])
    (hm : m < l) (hs : 1 ≤ s) :
    powerSumSolCount m n (b * (l ^ s) ^ n) = powerSumSolCount m n b := by
  have hstep : ∀ b' s' : ℕ, 1 ≤ s' →
      powerSumSolCount m n (b' * (l ^ n) ^ s') =
        powerSumSolCount m n (b' * (l ^ n) ^ (s' - 1)) := by
    intro b' s' hs'
    refine powerSumSolCount_mul_pow_step_of_not_dvd hn hl hs' fun t ⟨i₀, hi₀⟩ x hdvd ↦ ?_
    have hterm_mod : ∀ i : Fin m, (t i : ℕ) ^ n ≡ (if (t i : ℕ) = 0 then 0 else 1) [MOD l] := by
      intro i
      by_cases h0 : (t i : ℕ) = 0
      · simp [h0, zero_pow (by omega : n ≠ 0), Nat.ModEq.refl]
      · have hnd : ¬ l ∣ (t i : ℕ) := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h0) (t i).isLt
        simpa [h0] using hcong (t i : ℕ) hnd
    have hsum_mod : powerSum m n (fun i ↦ (t i : ℕ)) ≡
        ∑ i : Fin m, (if (t i : ℕ) = 0 then 0 else 1) [MOD l] := by
      rw [powerSum_def]
      exact modEq_finset_sum Finset.univ fun i _ ↦ hterm_mod i
    set d : ℕ := ∑ i : Fin m, (if (t i : ℕ) = 0 then 0 else 1)
    have hd_pos : 1 ≤ d := by
      have hle : (if (t i₀ : ℕ) = 0 then 0 else 1) ≤ d :=
        Finset.single_le_sum (f := fun i ↦ if (t i : ℕ) = 0 then 0 else 1)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
      simpa [hi₀] using hle
    have hd_le : d ≤ m := by
      calc
        d ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega
        _ = m := by simp
    have hl_ndvd_t : ¬ l ∣ powerSum m n (fun i ↦ (t i : ℕ)) := by
      intro hl_dvd
      have hdl : d ≡ 0 [MOD l] := hsum_mod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hl_dvd)
      have hl_dvd_d : l ∣ d := Nat.modEq_zero_iff_dvd.mp hdl
      have : l ≤ d := Nat.le_of_dvd hd_pos hl_dvd_d
      omega
    have hl_dvd_carry : l ∣ remainderCarrySum m n l x (fun i ↦ (t i : ℕ)) := by
      rw [remainderCarrySum_def]
      refine Finset.dvd_sum fun i _ ↦ Finset.dvd_sum fun j hj ↦ ?_
      have hj_lt : j < n := (Finset.mem_Ico.mp hj).2
      have h1 : l ∣ l ^ (n - j) := dvd_pow_self l (by omega)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 _) _) _
    have hl_dvd_both : l ∣ remainderCarrySum m n l x (fun i ↦ (t i : ℕ)) +
        powerSum m n (fun i ↦ (t i : ℕ)) :=
      (dvd_pow_self l (by omega : n ≠ 0)).trans hdvd
    exact hl_ndvd_t ((Nat.dvd_add_right hl_dvd_carry).mp hl_dvd_both)
  rw [show (l ^ s) ^ n = (l ^ n) ^ s by rw [← pow_mul, ← pow_mul, mul_comm]]
  induction s, hs using Nat.le_induction with
  | base => simpa using hstep b 1 (le_refl 1)
  | succ k hk ih =>
    rw [hstep b (k + 1) (by omega), show k + 1 - 1 = k by omega, ih]

/-- For a prime `p` with `3 ≤ p`, `1 ≤ n`, `m < p`, and `1 ≤ s`,
`powerSumSolCount m ((p - 1) * n) (b * (p ^ s) ^ ((p - 1) * n)) =
powerSumSolCount m ((p - 1) * n) b`. -/
theorem powerSumSolCount_mul_pow_totient_mul_eq_of_prime {m n p s b : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hn : 1 ≤ n) (hm : m < p) (hs : 1 ≤ s) :
    powerSumSolCount m ((p - 1) * n) (b * (p ^ s) ^ ((p - 1) * n)) =
      powerSumSolCount m ((p - 1) * n) b := by
  have hexp : 1 ≤ (p - 1) * n := Nat.mul_pos (by omega) hn
  refine powerSumSolCount_mul_pow_eq_of_modEq_one hexp (by omega) (fun x hx ↦ ?_) hm hs
  have hflt : x ^ (p ^ 1).totient ≡ 1 [MOD p ^ 1] :=
    modEq_pow_totient_one_of_not_dvd hp (le_refl 1) hx
  rw [pow_one, Nat.totient_prime hp] at hflt
  simpa [pow_mul, one_pow] using hflt.pow n

/-- If `p` is prime, `1 ≤ k`, `1 ≤ n`, `(p ^ (k + 1)).totient ∣ n`, `m < p ^ (k + 1)`, and
`1 ≤ s`, then `powerSumSolCount m n (b * (p ^ s) ^ n) = powerSumSolCount m n b`. -/
theorem powerSumSolCount_mul_pow_eq_of_totient_dvd {m n p k s b : ℕ}
    (hp : p.Prime) (hk : 1 ≤ k) (hn : 1 ≤ n) (hdvd : (p ^ (k + 1)).totient ∣ n)
    (hm : m < p ^ (k + 1)) (hs : 1 ≤ s) :
    powerSumSolCount m n (b * (p ^ s) ^ n) = powerSumSolCount m n b := by
  have hk_le_n : k + 1 ≤ n :=
    (succ_le_totient_prime_pow_succ hp hk).trans (Nat.le_of_dvd hn hdvd)
  have hpk_dvd_n : p ^ k ∣ n := by
    rw [Nat.totient_prime_pow_succ hp k] at hdvd
    exact (dvd_mul_right (p ^ k) (p - 1)).trans hdvd
  have hstep : ∀ b' s' : ℕ, 1 ≤ s' →
      powerSumSolCount m n (b' * (p ^ n) ^ s') =
        powerSumSolCount m n (b' * (p ^ n) ^ (s' - 1)) := by
    intro b' s' hs'
    refine powerSumSolCount_mul_pow_step_of_not_dvd hn hp.two_le hs'
      fun t ⟨i₀, hi₀⟩ x hdvd_sum ↦ ?_
    have hterm_mod : ∀ i : Fin m,
        (t i : ℕ) ^ n ≡ (if (t i : ℕ) = 0 then 0 else 1) [MOD p ^ (k + 1)] := by
      intro i
      obtain ⟨q, hq⟩ := hdvd
      by_cases h0 : (t i : ℕ) = 0
      · simp [h0, zero_pow (by omega : n ≠ 0), Nat.ModEq.refl]
      · have hnd : ¬ p ∣ (t i : ℕ) := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h0) (t i).isLt
        have h1 : (t i : ℕ) ^ (p ^ (k + 1)).totient ≡ 1 [MOD p ^ (k + 1)] :=
          modEq_pow_totient_one_of_not_dvd hp (by omega) hnd
        simpa [h0, hq, pow_mul, one_pow] using h1.pow q
    have hsum_mod : powerSum m n (fun i ↦ (t i : ℕ)) ≡
        ∑ i : Fin m, (if (t i : ℕ) = 0 then 0 else 1) [MOD p ^ (k + 1)] := by
      rw [powerSum_def]
      exact modEq_finset_sum Finset.univ fun i _ ↦ hterm_mod i
    set r : ℕ := ∑ i : Fin m, (if (t i : ℕ) = 0 then 0 else 1)
    have hr_pos : 1 ≤ r := by
      have hle : (if (t i₀ : ℕ) = 0 then 0 else 1) ≤ r :=
        Finset.single_le_sum (f := fun i ↦ if (t i : ℕ) = 0 then 0 else 1)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
      simpa [hi₀] using hle
    have hr_le : r ≤ m := by
      calc
        r ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega
        _ = m := by simp
    have hpk1_ndvd_t : ¬ p ^ (k + 1) ∣ powerSum m n (fun i ↦ (t i : ℕ)) := by
      intro hp_dvd
      have hrl : r ≡ 0 [MOD p ^ (k + 1)] := hsum_mod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hp_dvd)
      have hp_dvd_r : p ^ (k + 1) ∣ r := Nat.modEq_zero_iff_dvd.mp hrl
      have : p ^ (k + 1) ≤ r := Nat.le_of_dvd hr_pos hp_dvd_r
      omega
    have hpk1_dvd_carry : p ^ (k + 1) ∣ remainderCarrySum m n p x (fun i ↦ (t i : ℕ)) := by
      rw [remainderCarrySum_def]
      refine Finset.dvd_sum fun i _ ↦ Finset.dvd_sum fun j hj ↦ ?_
      have hj_mem := Finset.mem_Ico.mp hj
      have hbinom := prime_pow_succ_dvd_choose_mul_pow hp hk hpk_dvd_n hj_mem.1 (by omega)
      have hrew : n.choose j * p ^ (n - j) * x i ^ (n - j) * (t i : ℕ) ^ j =
          (n.choose j * p ^ (n - j)) * (x i ^ (n - j) * (t i : ℕ) ^ j) := by ring
      rw [hrew]
      exact dvd_mul_of_dvd_left hbinom _
    have hpk1_dvd_both : p ^ (k + 1) ∣
        remainderCarrySum m n p x (fun i ↦ (t i : ℕ)) + powerSum m n (fun i ↦ (t i : ℕ)) :=
      (Nat.pow_dvd_pow p hk_le_n).trans hdvd_sum
    exact hpk1_ndvd_t ((Nat.dvd_add_right hpk1_dvd_carry).mp hpk1_dvd_both)
  rw [show (p ^ s) ^ n = (p ^ n) ^ s by rw [← pow_mul, ← pow_mul, mul_comm]]
  induction s, hs using Nat.le_induction with
  | base => simpa using hstep b 1 (le_refl 1)
  | succ r hr ih =>
    rw [hstep b (r + 1) (by omega), show r + 1 - 1 = r by omega, ih]

/-- For a prime `p`, `1 ≤ k`, `3 ≤ p ^ k`, `1 ≤ l`, `1 ≤ s`, and `m ≤ p ^ k - 1`,
`powerSumSolCount m ((p ^ k).totient * l) (b * (p ^ s) ^ ((p ^ k).totient * l)) =
powerSumSolCount m ((p ^ k).totient * l) b`. -/
theorem powerSumSolCount_mul_pow_totient_mul_eq {m p k l s b : ℕ}
    (hp : p.Prime) (hk : 1 ≤ k) (hpk : 3 ≤ p ^ k) (hl : 1 ≤ l) (hs : 1 ≤ s)
    (hm : m ≤ p ^ k - 1) :
    powerSumSolCount m ((p ^ k).totient * l) (b * (p ^ s) ^ ((p ^ k).totient * l)) =
      powerSumSolCount m ((p ^ k).totient * l) b := by
  have hm_lt : m < p ^ k := by omega
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · have hp3 : 3 ≤ p := by simpa using hpk
    rw [pow_one, Nat.totient_prime hp]
    exact powerSumSolCount_mul_pow_totient_mul_eq_of_prime hp hp3 hl (by simpa using hm_lt) hs
  · rcases Nat.exists_eq_add_of_le' (by omega : 2 ≤ k) with ⟨k', hk'⟩
    have hk'1 : 1 ≤ k' + 1 := by omega
    have hpk'_eq : k' + 1 + 1 = k := by omega
    have hn_pos : 1 ≤ (p ^ k).totient * l :=
      Nat.mul_pos (Nat.totient_pos.mpr (pow_pos hp.pos k)) hl
    refine powerSumSolCount_mul_pow_eq_of_totient_dvd (k := k' + 1) hp hk'1 hn_pos ?_ ?_ hs
    · rw [hpk'_eq]
      exact dvd_mul_right _ _
    · rwa [hpk'_eq]

/-- If single-factor scaling invariance holds for all `b' : ℕ`, `i : Fin l`, and `1 ≤ s`
whenever `m ≤ mBound i`, and if `m ≤ mBound i` for every `i`, then
`powerSumSolCount m n (b * (∏ i : Fin l, p i ^ e i) ^ n) = powerSumSolCount m n b`. -/
theorem powerSumSolCount_mul_prod_pow_eq {m n l : ℕ} (p e mBound : Fin l → ℕ) (b : ℕ)
    (hsingle : ∀ b' : ℕ, ∀ i : Fin l, ∀ s : ℕ, 1 ≤ s → m ≤ mBound i →
      powerSumSolCount m n (b' * (p i ^ s) ^ n) = powerSumSolCount m n b')
    (hm : ∀ i : Fin l, m ≤ mBound i) :
    powerSumSolCount m n (b * (∏ i : Fin l, p i ^ e i) ^ n) = powerSumSolCount m n b := by
  induction l generalizing b with
  | zero => simp
  | succ l ih =>
    rw [Fin.prod_univ_succ, mul_pow, ← mul_assoc]
    have ih' := ih (fun i ↦ p i.succ) (fun i ↦ e i.succ) (fun i ↦ mBound i.succ)
      (b * (p 0 ^ e 0) ^ n)
      (fun b' i s hs hmi ↦ hsingle b' i.succ s hs hmi)
      (fun i ↦ hm i.succ)
    rw [ih']
    rcases Nat.eq_zero_or_pos (e 0) with he0 | he0
    · simp [he0]
    · exact hsingle b 0 (e 0) he0 (hm 0)

/-- If every `p i` is a `φ`-divisor of `n` and `m ≤ p i ^ phiDivisorDeg n (p i) - 1` for all
`i : Fin l`, then
`powerSumSolCount m n (b * (∏ i : Fin l, p i ^ e i) ^ n) = powerSumSolCount m n b`. -/
theorem powerSumSolCount_mul_prod_phiDivisor_eq {m n l : ℕ}
    (p e : Fin l → ℕ) (b : ℕ)
    (hphi : ∀ i : Fin l, IsPhiDivisor n (p i))
    (hm : ∀ i : Fin l, m ≤ p i ^ phiDivisorDeg n (p i) - 1) :
    powerSumSolCount m n (b * (∏ i : Fin l, p i ^ e i) ^ n) = powerSumSolCount m n b := by
  refine powerSumSolCount_mul_prod_pow_eq p e (fun i ↦ p i ^ phiDivisorDeg n (p i) - 1) b
    (fun b' i s hs hmi ↦ ?_) hm
  have hn : 0 < n := (hphi i).pos
  obtain ⟨hk, hpk, hdvd, _⟩ := phiDivisorDeg_spec (hphi i)
  obtain ⟨t, ht⟩ := hdvd
  have ht_pos : 1 ≤ t := by
    by_contra ht0
    have : t = 0 := by omega
    rw [this, mul_zero] at ht
    omega
  have hthm := powerSumSolCount_mul_pow_totient_mul_eq (b := b') (hphi i).prime hk hpk ht_pos hs hmi
  rwa [← ht] at hthm

/-- In two variables (`m = 2`), if every `p i` is a `φ`-divisor of `n`, then
`powerSumSolCount 2 n (b * (∏ i : Fin l, p i ^ e i) ^ n) = powerSumSolCount 2 n b`. -/
theorem powerSumSolCount_mul_prod_phiDivisor_two_eq {n l : ℕ}
    (p e : Fin l → ℕ) (b : ℕ) (hphi : ∀ i : Fin l, IsPhiDivisor n (p i)) :
    powerSumSolCount 2 n (b * (∏ i : Fin l, p i ^ e i) ^ n) = powerSumSolCount 2 n b := by
  refine powerSumSolCount_mul_prod_phiDivisor_eq p e b hphi fun i ↦ ?_
  have hpk := (phiDivisorDeg_spec (hphi i)).2.1
  omega

/-- If `0 < c` and every prime factor `q ∣ c` is a `φ`-divisor of `n` satisfying
`m ≤ q ^ phiDivisorDeg n q - 1`, then
`powerSumSolCount m n (b * c ^ n) = powerSumSolCount m n b`. -/
theorem powerSumSolCount_mul_factor_phiDivisor_eq {m n c b : ℕ} (hc : 0 < c)
    (hfac : ∀ q : ℕ, q.Prime → q ∣ c →
      IsPhiDivisor n q ∧ m ≤ q ^ phiDivisorDeg n q - 1) :
    powerSumSolCount m n (b * c ^ n) = powerSumSolCount m n b := by
  let pf := c.primeFactorsList
  let p : Fin pf.length → ℕ := fun i ↦ pf[i]
  let e : Fin pf.length → ℕ := fun _ ↦ 1
  have hc_eq : c = ∏ i : Fin pf.length, p i ^ e i := by
    have hprod : (∏ i : Fin pf.length, p i ^ e i) = pf.prod := by
      simp only [p, e, pow_one]
      exact Fin.prod_univ_getElem pf
    rw [hprod]
    exact (Nat.prod_primeFactorsList hc.ne').symm
  rw [hc_eq]
  refine powerSumSolCount_mul_prod_phiDivisor_eq p e b (fun i ↦ ?_) (fun i ↦ ?_)
  · have hmem : p i ∈ pf := List.getElem_mem ..
    exact (hfac (p i) (Nat.prime_of_mem_primeFactorsList hmem)
      (Nat.dvd_of_mem_primeFactorsList hmem)).1
  · have hmem : p i ∈ pf := List.getElem_mem ..
    exact (hfac (p i) (Nat.prime_of_mem_primeFactorsList hmem)
      (Nat.dvd_of_mem_primeFactorsList hmem)).2

end InvarianceCriteria

end Papers.arxiv_2505_07878
