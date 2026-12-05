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
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Associative Memory, Hopfield Networks, and the Two-Bit Ripple-Carry Adder

This module formalizes Section 5 (`main.tex:513-616`) and Appendix A.4 (`main.tex:967-1013`)
of Natalia G. Berloff, *Exact Spin Elimination for Quadratic and k-Local Ising Optimization*
(`arXiv:2505.07163`).

## Main definitions

* `Papers.arxiv_2505_07163.hebbianCoupling`, `hopfieldEnergy`, `hopfieldHamiltonian`, and
  `denseHopfieldTensor`: discrete Hebbian Hopfield network (Eq. `ising2`, `main.tex:531-546`)
  and dense rank-`k` associative memory tensor (`main.tex:566-570`).
* `Papers.arxiv_2505_07163.hopfieldLyapunovPaper` and `hopfieldLyapunovStandard`: the
  printed continuous Hopfield Lyapunov candidate (Eq. `lyapunov`, `main.tex:555-559`) and the
  standard Hopfield (1984) Lyapunov function.
* `Papers.arxiv_2505_07163.adderCarry`, `adderH0`, `adderH0Simp`, `adderH0Hamiltonian`,
  `adderH1`, `adderH2`, `adderH3`, `adderH4`: the two-bit ripple-carry adder Hamiltonian
  (Eq. `two-bit`, `main.tex:577-595`) and all four Appendix A.4 elimination stages
  (`main.tex:969-1013`).

## Main results

* `Papers.arxiv_2505_07163.hopfieldEnergy_eq_sub_sum_sq` and
  `hopfield_orthogonal_patterns_groundState`: for mutually orthogonal stored patterns
  `{ξ^μ}_{μ=1}^p ⊂ {±1}^N`, every `±ξ^ν` is a global minimum of `hopfieldEnergy` (`main.tex:548`),
  with non-vacuity witness on `N = 4, p = 2`.
* `Papers.arxiv_2505_07163.lyapunov_paper_counterexample` and
  `lyapunov_hopfield_standard_hasDerivAt_nonpos`: Formalization Note 4 proving that Eq. `lyapunov`
  can strictly increase along the continuous Hopfield ODE (`N = 2`, `J_{12} = J_{21} = 1`,
  `x_1 = x_2 = (1/2) log 3`), while the standard Hopfield Lyapunov function satisfies
  `dE/dt = -τ ∑_i (1 - tanh²(x_i)) ẋ_i² ≤ 0` along all trajectories.
* `Papers.arxiv_2505_07163.adderH0_eq_eight_add_simp`, `adderH0_eq_zero_iff_valid_addition`,
  `adderH0_groundStates_card`: exact encoding of all `16` two-bit sums (`main.tex:588`).
* `Papers.arxiv_2505_07163.adderH1_exact`, `adderH2_exact`, `adderH3_exact`, `adderH4_exact`,
  `adderH4_isTwoLocal`: exactness of all four Appendix A.4 elimination steps yielding the purely
  pairwise `4`-spin Hamiltonian `H_a^{(4)}` (`main.tex:592-595,988-1013`).
* `Papers.arxiv_2505_07163.adderH4_minima_card` and
  `adderH0_groundStates_proj_eq_adderH4_minima`: Formalization Note 5 clarifying that `H_a^{(4)}`
  has `9` distinct minima on `{±1}^4` whose back-mapped lifts form the exact `16` ground states
  of `H_a^{(0)}`.
-/

public section

namespace Papers.arxiv_2505_07163

open Cslib.BitString

/-! ### Discrete Hopfield Network and Mutually Orthogonal Patterns (`main.tex:529-548`) -/

/-- Classical Hebbian coupling matrix `J_{ij} = (1/N) ∑_μ ξ^μ_i ξ^μ_j` for `i ≠ j`, `J_{ii} = 0`
(Section 5, `main.tex:531-539`). -/
noncomputable def hebbianCoupling {N p : ℕ} (ξ : Fin p → Fin N → Bool) (i j : Fin N) : ℝ :=
  if i = j then 0
  else (1 / (N : ℝ)) * ∑ μ : Fin p, signVal (ξ μ i) * signVal (ξ μ j)

/-- Discrete Hopfield energy `E(s) = -(1/2) ∑_{i,j} J_{ij} s_i s_j`
(Section 5, Eq. `ising2`, `main.tex:543-546`). -/
noncomputable def hopfieldEnergy {N p : ℕ} (ξ : Fin p → Fin N → Bool) (s : Fin N → Bool) : ℝ :=
  -(1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
    hebbianCoupling ξ i j * signVal (s i) * signVal (s j)

/-- Discrete Hopfield Ising Hamiltonian `H(s) = E(s)`. -/
noncomputable def hopfieldHamiltonian {N p : ℕ} (ξ : Fin p → Fin N → Bool) :
    IsingHamiltonian (Fin N) :=
  IsingHamiltonian.ofFun (hopfieldEnergy ξ)

/-- Dense associative memory rank-`k` Hebbian tensor
`J_{i_1,...,i_k} = (1 / N^{k-1}) ∑_μ ∏_r ξ^μ_{i_r}` (Section 5, `main.tex:566-570`). -/
noncomputable def denseHopfieldTensor {N p k : ℕ} (ξ : Fin p → Fin N → Bool)
    (idx : Fin k → Fin N) : ℝ :=
  (1 / (N : ℝ) ^ (k - 1)) * ∑ μ : Fin p, ∏ r : Fin k, signVal (ξ μ (idx r))

/-- Overlap identity for the discrete Hopfield energy (`1 ≤ N`):
`E(s) = p / 2 - (1 / (2 N)) ∑_μ ⟨ξ^μ, s⟩²`. -/
theorem hopfieldEnergy_eq_sub_sum_sq {N p : ℕ} (hN : 1 ≤ N) (ξ : Fin p → Fin N → Bool)
    (s : Fin N → Bool) :
    hopfieldEnergy ξ s =
      (p : ℝ) / 2 -
        (1 / (2 * (N : ℝ))) * ∑ μ : Fin p, (∑ i : Fin N, signVal (ξ μ i) * signVal (s i)) ^ 2 := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold hopfieldEnergy hebbianCoupling
  have hfull :
      ∑ i : Fin N, ∑ j : Fin N,
        ((1 / (N : ℝ)) * ∑ μ : Fin p, signVal (ξ μ i) * signVal (ξ μ j)) *
          signVal (s i) * signVal (s j) =
      (1 / (N : ℝ)) * ∑ μ : Fin p, (∑ i : Fin N, signVal (ξ μ i) * signVal (s i)) ^ 2 := by
    have hstep1 :
        ∑ i : Fin N, ∑ j : Fin N,
          ((1 / (N : ℝ)) * ∑ μ : Fin p, signVal (ξ μ i) * signVal (ξ μ j)) *
            signVal (s i) * signVal (s j) =
        (1 / (N : ℝ)) *
          ∑ i : Fin N, ∑ j : Fin N, ∑ μ : Fin p,
            (signVal (ξ μ i) * signVal (s i)) * (signVal (ξ μ j) * signVal (s j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => by ring
    rw [hstep1]
    congr 1
    calc ∑ i : Fin N, ∑ j : Fin N, ∑ μ : Fin p,
            (signVal (ξ μ i) * signVal (s i)) * (signVal (ξ μ j) * signVal (s j))
        = ∑ i : Fin N, ∑ μ : Fin p, ∑ j : Fin N,
            (signVal (ξ μ i) * signVal (s i)) * (signVal (ξ μ j) * signVal (s j)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ μ : Fin p, ∑ i : Fin N, ∑ j : Fin N,
            (signVal (ξ μ i) * signVal (s i)) * (signVal (ξ μ j) * signVal (s j)) :=
          Finset.sum_comm
      _ = ∑ μ : Fin p, (∑ i : Fin N, signVal (ξ μ i) * signVal (s i)) ^ 2 := by
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
  have hdiag :
      ∑ i : Fin N,
        ((1 / (N : ℝ)) * ∑ μ : Fin p, signVal (ξ μ i) * signVal (ξ μ i)) *
          signVal (s i) * signVal (s i) = (p : ℝ) := by
    trans ∑ _i : Fin N, ((p : ℝ) / (N : ℝ))
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hsq : ∑ μ : Fin p, signVal (ξ μ i) * signVal (ξ μ i) = (p : ℝ) := by
        trans ∑ _μ : Fin p, (1 : ℝ)
        · exact Finset.sum_congr rfl fun μ _ => signVal_mul_self _
        · simp
      rw [hsq, mul_assoc, signVal_mul_self, mul_one]
      ring
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
  have hsplit :
      (∑ i : Fin N, ∑ j : Fin N,
        (if i = j then (0 : ℝ)
         else (1 / (N : ℝ)) * ∑ μ : Fin p, signVal (ξ μ i) * signVal (ξ μ j)) *
          signVal (s i) * signVal (s j)) +
      (∑ i : Fin N,
        ((1 / (N : ℝ)) * ∑ μ : Fin p, signVal (ξ μ i) * signVal (ξ μ i)) *
          signVal (s i) * signVal (s i)) =
      ∑ i : Fin N, ∑ j : Fin N,
        ((1 / (N : ℝ)) * ∑ μ : Fin p, signVal (ξ μ i) * signVal (ξ μ j)) *
          signVal (s i) * signVal (s j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 :
        ∑ j : Fin N,
          ((1 / (N : ℝ)) * ∑ μ : Fin p, signVal (ξ μ i) * signVal (ξ μ j)) *
            signVal (s i) * signVal (s j) =
        (∑ j : Fin N,
          (if i = j then (0 : ℝ)
           else (1 / (N : ℝ)) * ∑ μ : Fin p, signVal (ξ μ i) * signVal (ξ μ j)) *
            signVal (s i) * signVal (s j)) +
        ((1 / (N : ℝ)) * ∑ μ : Fin p, signVal (ξ μ i) * signVal (ξ μ i)) *
          signVal (s i) * signVal (s i) := by
      have hite :
          ∑ j : Fin N,
            (if i = j then
              ((1 / (N : ℝ)) * ∑ μ : Fin p, signVal (ξ μ i) * signVal (ξ μ j)) *
                signVal (s i) * signVal (s j)
             else 0) =
          ((1 / (N : ℝ)) * ∑ μ : Fin p, signVal (ξ μ i) * signVal (ξ μ i)) *
            signVal (s i) * signVal (s i) := by
        simp
      rw [← hite, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    linarith
  rw [hfull, hdiag] at hsplit
  have hval :
      ∑ i : Fin N, ∑ j : Fin N,
        (if i = j then (0 : ℝ)
         else (1 / (N : ℝ)) * ∑ μ : Fin p, signVal (ξ μ i) * signVal (ξ μ j)) *
          signVal (s i) * signVal (s j) =
      (1 / (N : ℝ)) * ∑ μ : Fin p, (∑ i : Fin N, signVal (ξ μ i) * signVal (s i)) ^ 2 -
        (p : ℝ) := by
    linarith
  rw [hval]
  field_simp
  ring

/-- Bessel inequality for mutually orthogonal patterns in `{±1}^N`:
`∑_μ ⟨ξ^μ, s⟩² ≤ N²`. -/
private theorem sum_overlap_sq_le_sq {N p : ℕ} (hN : 1 ≤ N) (ξ : Fin p → Fin N → Bool)
    (horth : ∀ μ ν : Fin p, μ ≠ ν → ∑ i : Fin N, signVal (ξ μ i) * signVal (ξ ν i) = 0)
    (s : Fin N → Bool) :
    ∑ μ : Fin p, (∑ i : Fin N, signVal (ξ μ i) * signVal (s i)) ^ 2 ≤ (N : ℝ) ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  let c : Fin p → ℝ := fun μ => ∑ i : Fin N, signVal (ξ μ i) * signVal (s i)
  have hnonneg :
      (0 : ℝ) ≤ ∑ i : Fin N,
        (signVal (s i) - ∑ μ : Fin p, (c μ / (N : ℝ)) * signVal (ξ μ i)) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hexpand :
      ∑ i : Fin N, (signVal (s i) - ∑ μ : Fin p, (c μ / (N : ℝ)) * signVal (ξ μ i)) ^ 2 =
      (N : ℝ) - (1 / (N : ℝ)) * ∑ μ : Fin p, c μ ^ 2 := by
    have h1 : ∀ i : Fin N,
        (signVal (s i) - ∑ μ : Fin p, (c μ / (N : ℝ)) * signVal (ξ μ i)) ^ 2 =
        1 - 2 * signVal (s i) * (∑ μ : Fin p, (c μ / (N : ℝ)) * signVal (ξ μ i)) +
          (∑ μ : Fin p, (c μ / (N : ℝ)) * signVal (ξ μ i)) ^ 2 := by
      intro i
      have hsq : signVal (s i) ^ 2 = 1 := by rw [sq, signVal_mul_self]
      calc (signVal (s i) - ∑ μ : Fin p, (c μ / (N : ℝ)) * signVal (ξ μ i)) ^ 2
          = signVal (s i) ^ 2 -
              2 * signVal (s i) * (∑ μ : Fin p, (c μ / (N : ℝ)) * signVal (ξ μ i)) +
              (∑ μ : Fin p, (c μ / (N : ℝ)) * signVal (ξ μ i)) ^ 2 := by ring
        _ = _ := by rw [hsq]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hconst : ∑ _i : Fin N, (1 : ℝ) = (N : ℝ) := by simp
    have hcross :
        ∑ i : Fin N, 2 * signVal (s i) * (∑ μ : Fin p, (c μ / (N : ℝ)) * signVal (ξ μ i)) =
        (2 / (N : ℝ)) * ∑ μ : Fin p, c μ ^ 2 := by
      have ha :
          ∑ i : Fin N, 2 * signVal (s i) * (∑ μ : Fin p, (c μ / (N : ℝ)) * signVal (ξ μ i)) =
          ∑ i : Fin N, ∑ μ : Fin p, (2 * c μ / (N : ℝ)) * (signVal (ξ μ i) * signVal (s i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => by ring
      rw [ha, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← Finset.mul_sum]
      change (2 * c μ / (N : ℝ)) * c μ = (2 / (N : ℝ)) * c μ ^ 2
      ring
    have hproj :
        ∑ i : Fin N, (∑ μ : Fin p, (c μ / (N : ℝ)) * signVal (ξ μ i)) ^ 2 =
        (1 / (N : ℝ)) * ∑ μ : Fin p, c μ ^ 2 := by
      have ha :
          ∑ i : Fin N, (∑ μ : Fin p, (c μ / (N : ℝ)) * signVal (ξ μ i)) ^ 2 =
          ∑ μ : Fin p, ∑ ν : Fin p,
            ((c μ / (N : ℝ)) * (c ν / (N : ℝ))) *
              ∑ i : Fin N, signVal (ξ μ i) * signVal (ξ ν i) := by
        calc ∑ i : Fin N, (∑ μ : Fin p, (c μ / (N : ℝ)) * signVal (ξ μ i)) ^ 2
            = ∑ i : Fin N, ∑ μ : Fin p, ∑ ν : Fin p,
                ((c μ / (N : ℝ)) * (c ν / (N : ℝ))) *
                  (signVal (ξ μ i) * signVal (ξ ν i)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun μ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun ν _ => by ring
          _ = ∑ μ : Fin p, ∑ i : Fin N, ∑ ν : Fin p,
                ((c μ / (N : ℝ)) * (c ν / (N : ℝ))) *
                  (signVal (ξ μ i) * signVal (ξ ν i)) := Finset.sum_comm
          _ = ∑ μ : Fin p, ∑ ν : Fin p, ∑ i : Fin N,
                ((c μ / (N : ℝ)) * (c ν / (N : ℝ))) *
                  (signVal (ξ μ i) * signVal (ξ ν i)) :=
              Finset.sum_congr rfl fun μ _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
              (Finset.mul_sum _ _ _).symm
      rw [ha, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      have hinner :
          ∑ ν : Fin p, ((c μ / (N : ℝ)) * (c ν / (N : ℝ))) *
            ∑ i : Fin N, signVal (ξ μ i) * signVal (ξ ν i) =
          ((c μ / (N : ℝ)) * (c μ / (N : ℝ))) * (N : ℝ) := by
        rw [Finset.sum_eq_single μ]
        · congr 1
          trans ∑ _i : Fin N, (1 : ℝ)
          · exact Finset.sum_congr rfl fun i _ => signVal_mul_self _
          · simp
        · intro ν _ hνμ
          rw [horth μ ν hνμ.symm, mul_zero]
        · intro h; exact False.elim (h (Finset.mem_univ μ))
      rw [hinner]
      field_simp
    rw [hconst, hcross, hproj]
    ring
  rw [hexpand] at hnonneg
  have hmul : (0 : ℝ) ≤ (N : ℝ) * ((N : ℝ) - (1 / (N : ℝ)) * ∑ μ : Fin p, c μ ^ 2) :=
    mul_nonneg hNpos.le hnonneg
  have hsimp : (N : ℝ) * ((N : ℝ) - (1 / (N : ℝ)) * ∑ μ : Fin p, c μ ^ 2) =
      (N : ℝ) ^ 2 - ∑ μ : Fin p, c μ ^ 2 := by
    field_simp
  linarith

/-- **Orthogonal stored patterns are global minima of the discrete Hopfield energy**
(Section 5, `main.tex:529-548`): if `{ξ^μ}_{μ=1}^p ⊂ {±1}^N` are mutually orthogonal, then
every stored pattern `ξ^ν` and its negation `!ξ^ν` are global ground states of
`hopfieldHamiltonian ξ` with exact energy `(p - N) / 2`. -/
theorem hopfield_orthogonal_patterns_groundState {N p : ℕ} (hN : 1 ≤ N)
    (ξ : Fin p → Fin N → Bool)
    (horth : ∀ μ ν : Fin p, μ ≠ ν → ∑ i : Fin N, signVal (ξ μ i) * signVal (ξ ν i) = 0)
    (ν : Fin p) :
    (hopfieldHamiltonian ξ).IsGroundState (ξ ν) ∧
    (hopfieldHamiltonian ξ).IsGroundState (fun i => !ξ ν i) ∧
    hopfieldEnergy ξ (ξ ν) = ((p : ℝ) - (N : ℝ)) / 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have heval_pos : hopfieldEnergy ξ (ξ ν) = ((p : ℝ) - (N : ℝ)) / 2 := by
    rw [hopfieldEnergy_eq_sub_sum_sq hN]
    have hsum : ∑ μ : Fin p, (∑ i : Fin N, signVal (ξ μ i) * signVal (ξ ν i)) ^ 2 =
        (N : ℝ) ^ 2 := by
      rw [Finset.sum_eq_single ν]
      · have hself : ∑ i : Fin N, signVal (ξ ν i) * signVal (ξ ν i) = (N : ℝ) := by
          trans ∑ _i : Fin N, (1 : ℝ)
          · exact Finset.sum_congr rfl fun i _ => signVal_mul_self _
          · simp
        rw [hself]
      · intro μ _ hμν
        rw [horth μ ν hμν, zero_pow (by norm_num)]
      · intro h; exact False.elim (h (Finset.mem_univ ν))
    rw [hsum]
    field_simp
  have heval_neg : hopfieldEnergy ξ (fun i => !ξ ν i) = ((p : ℝ) - (N : ℝ)) / 2 := by
    rw [hopfieldEnergy_eq_sub_sum_sq hN]
    have hsum : ∑ μ : Fin p, (∑ i : Fin N, signVal (ξ μ i) * signVal (!ξ ν i)) ^ 2 =
        (N : ℝ) ^ 2 := by
      have hsq : ∀ μ : Fin p,
          (∑ i : Fin N, signVal (ξ μ i) * signVal (!ξ ν i)) ^ 2 =
          (∑ i : Fin N, signVal (ξ μ i) * signVal (ξ ν i)) ^ 2 := by
        intro μ
        have hneg : ∑ i : Fin N, signVal (ξ μ i) * signVal (!ξ ν i) =
            -∑ i : Fin N, signVal (ξ μ i) * signVal (ξ ν i) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => by rw [signVal_not]; ring
        rw [hneg, neg_sq]
      simp_rw [hsq]
      rw [Finset.sum_eq_single ν]
      · have hself : ∑ i : Fin N, signVal (ξ ν i) * signVal (ξ ν i) = (N : ℝ) := by
          trans ∑ _i : Fin N, (1 : ℝ)
          · exact Finset.sum_congr rfl fun i _ => signVal_mul_self _
          · simp
        rw [hself]
      · intro μ _ hμν
        rw [horth μ ν hμν, zero_pow (by norm_num)]
      · intro h; exact False.elim (h (Finset.mem_univ ν))
    rw [hsum]
    field_simp
  have hlb : ∀ s : Fin N → Bool, ((p : ℝ) - (N : ℝ)) / 2 ≤ hopfieldEnergy ξ s := by
    intro s
    rw [hopfieldEnergy_eq_sub_sum_sq hN]
    have hbessel := sum_overlap_sq_le_sq hN ξ horth s
    have hdiv : (1 / (2 * (N : ℝ))) *
        ∑ μ : Fin p, (∑ i : Fin N, signVal (ξ μ i) * signVal (s i)) ^ 2 ≤
        (1 / (2 * (N : ℝ))) * (N : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hbessel (by positivity)
    have hsimp : (1 / (2 * (N : ℝ))) * (N : ℝ) ^ 2 = (N : ℝ) / 2 := by field_simp
    linarith
  refine ⟨?_, ?_, heval_pos⟩
  · rw [IsingHamiltonian.isGroundState_iff]
    intro s
    rw [hopfieldHamiltonian, IsingHamiltonian.eval_ofFun, IsingHamiltonian.eval_ofFun, heval_pos]
    exact hlb s
  · rw [IsingHamiltonian.isGroundState_iff]
    intro s
    rw [hopfieldHamiltonian, IsingHamiltonian.eval_ofFun, IsingHamiltonian.eval_ofFun, heval_neg]
    exact hlb s

/-- Concrete pair of mutually orthogonal 4-spin Hopfield patterns
`ξ⁰ = (+1, +1, +1, +1)` and `ξ¹ = (+1, +1, -1, -1)`. -/
def hopfieldExamplePatterns : Fin 2 → Fin 4 → Bool :=
  ![![false, false, false, false], ![false, false, true, true]]

/-- Non-vacuity witness for `hopfield_orthogonal_patterns_groundState` on
`hopfieldExamplePatterns`. -/
theorem hopfield_orthogonal_nonvacuity :
    ∀ μ ν : Fin 2, μ ≠ ν →
      ∑ i : Fin 4,
        signVal (hopfieldExamplePatterns μ i) * signVal (hopfieldExamplePatterns ν i) = 0 := by
  intro μ ν hne
  fin_cases μ <;> fin_cases ν
  · exact False.elim (hne rfl)
  · simp [hopfieldExamplePatterns, Fin.sum_univ_four]
  · simp [hopfieldExamplePatterns, Fin.sum_univ_four]
  · exact False.elim (hne rfl)

/-! ### Continuous Hopfield Dynamics & Lyapunov Function (`main.tex:548-560`, Note 4) -/

/-- The printed continuous Hopfield Lyapunov candidate in Section 5, Eq. `lyapunov`
(`main.tex:555-559`):
`E(x) = -(1/2) ∑_{i,j} J_{ij} y_i y_j + (1/2) ∑_i [x_i y_i - log (1 + y_i²)]`,
where `y_i = tanh(x_i)`. -/
noncomputable def hopfieldLyapunovPaper {N : ℕ} (J : Fin N → Fin N → ℝ) (x : Fin N → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, J i j * Real.tanh (x i) * Real.tanh (x j) +
    (1 / 2 : ℝ) * ∑ i : Fin N, (x i * Real.tanh (x i) - Real.log (1 + Real.tanh (x i) ^ 2))

/-- The standard Hopfield (1984) Lyapunov function for `τ ẋ_i = -x_i + ∑_j J_{ij} tanh(x_j)`:
`E_Hop(x) = -(1/2) ∑_{i,j} J_{ij} y_i y_j + ∑_i [x_i y_i + (1/2) log (1 - y_i²)]`. -/
noncomputable def hopfieldLyapunovStandard {N : ℕ} (J : Fin N → Fin N → ℝ) (x : Fin N → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, J i j * Real.tanh (x i) * Real.tanh (x j) +
    ∑ i : Fin N, (x i * Real.tanh (x i) + (1 / 2 : ℝ) * Real.log (1 - Real.tanh (x i) ^ 2))

/-- Hyperbolic identity `1 - tanh²(x) = 1 / cosh²(x)`. -/
private theorem one_sub_tanh_sq (x : ℝ) : 1 - Real.tanh x ^ 2 = 1 / Real.cosh x ^ 2 := by
  have hcosh : Real.cosh x ≠ 0 := ne_of_gt (Real.cosh_pos x)
  rw [Real.tanh_eq_sinh_div_cosh, div_pow]
  have hcs := Real.cosh_sq_sub_sinh_sq x
  field_simp
  linarith

/-- `0 < 1 - tanh²(x)` for every real `x`. -/
private theorem one_sub_tanh_sq_pos (x : ℝ) : 0 < 1 - Real.tanh x ^ 2 := by
  rw [one_sub_tanh_sq]
  positivity [Real.cosh_pos x]

/-- Derivative of `Real.tanh` expressed as `1 - tanh²(x)`. -/
private theorem hasDerivAt_tanh_one_sub_sq (x : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  rw [one_sub_tanh_sq]
  exact Real.hasDerivAt_tanh x

/-- Derivative of the single-neuron barrier `u ↦ u * tanh u + (1/2) * log (1 - tanh² u)` is
exactly `u * (1 - tanh² u)`. -/
private theorem hasDerivAt_hopfieldBarrier (u : ℝ) :
    HasDerivAt (fun z => z * Real.tanh z + (1 / 2 : ℝ) * Real.log (1 - Real.tanh z ^ 2))
      (u * (1 - Real.tanh u ^ 2)) u := by
  have ht := hasDerivAt_tanh_one_sub_sq u
  have h1 : HasDerivAt (fun z => z * Real.tanh z)
      (1 * Real.tanh u + u * (1 - Real.tanh u ^ 2)) u :=
    (hasDerivAt_id u).mul ht
  have hsq : HasDerivAt (fun z => 1 - Real.tanh z ^ 2)
      (-(2 * Real.tanh u * (1 - Real.tanh u ^ 2))) u := by
    have hpow := ht.pow 2
    have hsub := (hasDerivAt_const u (1 : ℝ)).sub hpow
    convert hsub using 1
    ring
  have hpos : 1 - Real.tanh u ^ 2 ≠ 0 := ne_of_gt (one_sub_tanh_sq_pos u)
  have hlog : HasDerivAt (fun z => Real.log (1 - Real.tanh z ^ 2))
      ((-(2 * Real.tanh u * (1 - Real.tanh u ^ 2))) / (1 - Real.tanh u ^ 2)) u :=
    hsq.log hpos
  have hhalf := hlog.const_mul (1 / 2 : ℝ)
  have hsum := h1.add hhalf
  convert hsum using 1
  field_simp
  ring

/-- **Formalization Note 4 (sharp repair for Eq. `lyapunov`, `main.tex:548-560`)**:
For any symmetric coupling matrix `J` (`J_{ij} = J_{ji}`) and time constant `τ > 0`, along any
differentiable trajectory `x(t)` solving the continuous Hopfield ODE
`τ ẋ_i = -x_i + ∑_j J_{ij} tanh(x_j)`, the standard Hopfield Lyapunov function satisfies
`d/dt E_Hop(x(t)) = -τ ∑_i (1 - tanh²(x_i)) ẋ_i² ≤ 0`. -/
theorem lyapunov_hopfield_standard_hasDerivAt_nonpos {N : ℕ} (J : Fin N → Fin N → ℝ)
    (hJsym : ∀ i j, J i j = J j i) {τ : ℝ} (hτ : 0 < τ)
    (x : ℝ → Fin N → ℝ) (dx : Fin N → ℝ) (t0 : ℝ)
    (hx : ∀ i, HasDerivAt (fun t => x t i) (dx i) t0)
    (hode : ∀ i, τ * dx i = -x t0 i + ∑ j : Fin N, J i j * Real.tanh (x t0 j)) :
    HasDerivAt (fun t => hopfieldLyapunovStandard J (x t))
      (-τ * ∑ i : Fin N, (1 - Real.tanh (x t0 i) ^ 2) * dx i ^ 2) t0 ∧
    -τ * ∑ i : Fin N, (1 - Real.tanh (x t0 i) ^ 2) * dx i ^ 2 ≤ 0 := by
  have hy : ∀ i, HasDerivAt (fun t => Real.tanh (x t i))
      ((1 - Real.tanh (x t0 i) ^ 2) * dx i) t0 := fun i => by
    simpa [Function.comp_def] using HasDerivAt.comp t0 (hasDerivAt_tanh_one_sub_sq (x t0 i)) (hx i)
  have hquad_term : ∀ i j : Fin N,
      HasDerivAt (fun t => J i j * Real.tanh (x t i) * Real.tanh (x t j))
        (J i j * ((1 - Real.tanh (x t0 i) ^ 2) * dx i) * Real.tanh (x t0 j) +
         J i j * Real.tanh (x t0 i) * ((1 - Real.tanh (x t0 j) ^ 2) * dx j)) t0 := by
    intro i j
    have h1 := ((hy i).const_mul (J i j)).mul (hy j)
    convert h1 using 1
  have hquad_sum :
      HasDerivAt (fun t => -(1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
          J i j * Real.tanh (x t i) * Real.tanh (x t j))
        (-(1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
          (J i j * ((1 - Real.tanh (x t0 i) ^ 2) * dx i) * Real.tanh (x t0 j) +
           J i j * Real.tanh (x t0 i) * ((1 - Real.tanh (x t0 j) ^ 2) * dx j))) t0 := by
    have hinner : ∀ i : Fin N,
        HasDerivAt (fun t => ∑ j : Fin N, J i j * Real.tanh (x t i) * Real.tanh (x t j))
          (∑ j : Fin N,
            (J i j * ((1 - Real.tanh (x t0 i) ^ 2) * dx i) * Real.tanh (x t0 j) +
             J i j * Real.tanh (x t0 i) * ((1 - Real.tanh (x t0 j) ^ 2) * dx j))) t0 :=
      fun i => HasDerivAt.fun_sum fun j _ => hquad_term i j
    exact (HasDerivAt.fun_sum fun i _ => hinner i).const_mul (-(1 / 2 : ℝ))
  have hbar_sum :
      HasDerivAt (fun t => ∑ i : Fin N,
          (x t i * Real.tanh (x t i) + (1 / 2 : ℝ) * Real.log (1 - Real.tanh (x t i) ^ 2)))
        (∑ i : Fin N, (x t0 i * (1 - Real.tanh (x t0 i) ^ 2)) * dx i) t0 :=
    HasDerivAt.fun_sum fun i _ => by
      simpa [Function.comp_def] using
        HasDerivAt.comp t0 (hasDerivAt_hopfieldBarrier (x t0 i)) (hx i)
  have htot := hquad_sum.fun_add hbar_sum
  -- Simplify derivative using symmetry `J i j = J j i` and the ODE!
  have hderiv_eq :
      (-(1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
        (J i j * ((1 - Real.tanh (x t0 i) ^ 2) * dx i) * Real.tanh (x t0 j) +
         J i j * Real.tanh (x t0 i) * ((1 - Real.tanh (x t0 j) ^ 2) * dx j))) +
      (∑ i : Fin N, (x t0 i * (1 - Real.tanh (x t0 i) ^ 2)) * dx i) =
      -τ * ∑ i : Fin N, (1 - Real.tanh (x t0 i) ^ 2) * dx i ^ 2 := by
    have hsym_sum :
        ∑ i : Fin N, ∑ j : Fin N,
          J i j * Real.tanh (x t0 i) * ((1 - Real.tanh (x t0 j) ^ 2) * dx j) =
        ∑ i : Fin N, ∑ j : Fin N,
          J i j * ((1 - Real.tanh (x t0 i) ^ 2) * dx i) * Real.tanh (x t0 j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hJsym j i]
      ring
    have hsplit :
        ∑ i : Fin N, ∑ j : Fin N,
          (J i j * ((1 - Real.tanh (x t0 i) ^ 2) * dx i) * Real.tanh (x t0 j) +
           J i j * Real.tanh (x t0 i) * ((1 - Real.tanh (x t0 j) ^ 2) * dx j)) =
        2 * ∑ i : Fin N, ((1 - Real.tanh (x t0 i) ^ 2) * dx i) *
          (∑ j : Fin N, J i j * Real.tanh (x t0 j)) := by
      simp_rw [Finset.sum_add_distrib, hsym_sum, ← two_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    have hcombine :
        -(1 / 2 : ℝ) * (2 * ∑ i : Fin N, ((1 - Real.tanh (x t0 i) ^ 2) * dx i) *
          (∑ j : Fin N, J i j * Real.tanh (x t0 j))) +
        ∑ i : Fin N, (x t0 i * (1 - Real.tanh (x t0 i) ^ 2)) * dx i =
        ∑ i : Fin N, (1 - Real.tanh (x t0 i) ^ 2) * dx i *
          (x t0 i - ∑ j : Fin N, J i j * Real.tanh (x t0 j)) := by
      rw [show -(1 / 2 : ℝ) * (2 * ∑ i : Fin N, ((1 - Real.tanh (x t0 i) ^ 2) * dx i) *
            (∑ j : Fin N, J i j * Real.tanh (x t0 j))) =
          -∑ i : Fin N, ((1 - Real.tanh (x t0 i) ^ 2) * dx i) *
            (∑ j : Fin N, J i j * Real.tanh (x t0 j)) by ring]
      rw [← sub_eq_neg_add, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hcombine, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : x t0 i - ∑ j : Fin N, J i j * Real.tanh (x t0 j) = -(τ * dx i) := by
      linarith [hode i]
    rw [hi]
    ring
  refine ⟨?_, ?_⟩
  · rw [← hderiv_eq]
    exact htot
  · have hsum_nn : 0 ≤ ∑ i : Fin N, (1 - Real.tanh (x t0 i) ^ 2) * dx i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (one_sub_tanh_sq_pos _).le (sq_nonneg _)
    nlinarith

/-- Exact rational value `tanh((1/2) * log 3) = 1/2`. -/
private theorem tanh_half_log_three : Real.tanh ((1 / 2 : ℝ) * Real.log 3) = 1 / 2 := by
  have hexp : Real.exp (Real.log 3 / 2) ^ 2 = 3 := by
    rw [← Real.exp_nat_mul]
    have hmul : (2 : ℕ) * (Real.log 3 / 2) = Real.log 3 := by push_cast; ring
    rw [hmul, Real.exp_log (by norm_num)]
  have harg : (1 / 2 : ℝ) * Real.log 3 = Real.log 3 / 2 := by ring
  rw [harg]
  have hpos : Real.exp (Real.log 3 / 2) ≠ 0 := ne_of_gt (Real.exp_pos _)
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  field_simp
  nlinarith

/-- **Formalization Note 4 (counterexample to Eq. `lyapunov`, `main.tex:555-559`)**:
For `N = 2`, symmetric zero-diagonal `J = ![![0, 1], ![1, 0]]`, and `τ = 1`, along the explicit
differentiable trajectory `x(t) = (x₀ + t v₀, x₀ + t v₀)` with `x₀ = (1/2) log 3` and
`v₀ = -x₀ + tanh(x₀) = (1 - log 3)/2` (which satisfies the Hopfield ODE `τ ẋ_i = -x_i +
∑_j J_{ij} tanh(x_j)` at `t = 0`), the printed Lyapunov candidate `hopfieldLyapunovPaper` has a
**strictly positive** time derivative at `t = 0`. -/
theorem lyapunov_paper_counterexample :
    let J : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![1, 0]]
    let x0 : ℝ := (1 / 2 : ℝ) * Real.log 3
    let v0 : ℝ := -x0 + Real.tanh x0
    let x : ℝ → Fin 2 → ℝ := fun t _ => x0 + t * v0
    (∀ i j, J i j = J j i) ∧
    (∀ i, J i i = 0) ∧
    (∀ i, HasDerivAt (fun t => x t i) v0 0) ∧
    (∀ i, (1 : ℝ) * v0 = -x 0 i + ∑ j : Fin 2, J i j * Real.tanh (x 0 j)) ∧
    ∃ dE : ℝ, HasDerivAt (fun t => hopfieldLyapunovPaper J (x t)) dE 0 ∧ 0 < dE := by
  dsimp only
  set J : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![1, 0]]
  set x0 : ℝ := (1 / 2 : ℝ) * Real.log 3
  set v0 : ℝ := -x0 + Real.tanh x0
  set x : ℝ → Fin 2 → ℝ := fun t _ => x0 + t * v0
  have hsym : ∀ i j, J i j = J j i := by intro i j; fin_cases i <;> fin_cases j <;> rfl
  have hdiag : ∀ i, J i i = 0 := by intro i; fin_cases i <;> rfl
  have hxderiv : ∀ i, HasDerivAt (fun t => x t i) v0 0 := by
    intro i
    have h1 : HasDerivAt (fun t : ℝ => x0 + t * v0) (0 + 1 * v0) 0 :=
      (hasDerivAt_const 0 x0).add ((hasDerivAt_id 0).mul_const v0)
    simpa [x] using h1
  have hode : ∀ i, (1 : ℝ) * v0 = -x 0 i + ∑ j : Fin 2, J i j * Real.tanh (x 0 j) := by
    intro i
    fin_cases i <;> simp [J, x, v0, Fin.sum_univ_two]
  refine ⟨hsym, hdiag, hxderiv, hode, ?_⟩
  -- Rewrite `hopfieldLyapunovPaper J (x t)` as a single-variable function of `u(t) = x0 + t * v0`.
  have hrew : (fun t => hopfieldLyapunovPaper J (x t)) =
      fun t =>
        -(Real.tanh (x0 + t * v0)) ^ 2 +
          ((x0 + t * v0) * Real.tanh (x0 + t * v0) -
            Real.log (1 + Real.tanh (x0 + t * v0) ^ 2)) := by
    funext t
    unfold hopfieldLyapunovPaper
    simp only [J, x, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [hrew]
  -- Differentiate `g(u) = -tanh²(u) + u * tanh(u) - log(1 + tanh²(u))` at `u = x0`!
  have ht0 : HasDerivAt (fun t : ℝ => x0 + t * v0) v0 0 := by
    simpa [x] using hxderiv 0
  have hth : HasDerivAt Real.tanh (1 - Real.tanh x0 ^ 2) x0 := hasDerivAt_tanh_one_sub_sq x0
  have hneg_sq : HasDerivAt (fun u => -(Real.tanh u) ^ 2)
      (-(2 * Real.tanh x0 * (1 - Real.tanh x0 ^ 2))) x0 := by
    have h := (hth.pow 2).neg
    convert h using 1; ring
  have hmul : HasDerivAt (fun u => u * Real.tanh u)
      (1 * Real.tanh x0 + x0 * (1 - Real.tanh x0 ^ 2)) x0 :=
    (hasDerivAt_id x0).mul hth
  have hlog : HasDerivAt (fun u => Real.log (1 + Real.tanh u ^ 2))
      ((2 * Real.tanh x0 * (1 - Real.tanh x0 ^ 2)) / (1 + Real.tanh x0 ^ 2)) x0 := by
    have harg : HasDerivAt (fun u => 1 + Real.tanh u ^ 2)
        (2 * Real.tanh x0 * (1 - Real.tanh x0 ^ 2)) x0 := by
      have h := (hasDerivAt_const x0 (1 : ℝ)).add (hth.pow 2)
      convert h using 1; ring
    have hne : 1 + Real.tanh x0 ^ 2 ≠ 0 := by positivity
    exact harg.log hne
  have hg : HasDerivAt
      (fun u => -(Real.tanh u) ^ 2 + (u * Real.tanh u - Real.log (1 + Real.tanh u ^ 2)))
      (-(2 * Real.tanh x0 * (1 - Real.tanh x0 ^ 2)) +
        ((1 * Real.tanh x0 + x0 * (1 - Real.tanh x0 ^ 2)) -
          (2 * Real.tanh x0 * (1 - Real.tanh x0 ^ 2)) / (1 + Real.tanh x0 ^ 2))) x0 :=
    hneg_sq.fun_add (hmul.fun_sub hlog)
  have h0 : x0 + 0 * v0 = x0 := by ring
  have hg' : HasDerivAt
      (fun u => -(Real.tanh u) ^ 2 + (u * Real.tanh u - Real.log (1 + Real.tanh u ^ 2)))
      (-(2 * Real.tanh x0 * (1 - Real.tanh x0 ^ 2)) +
        ((1 * Real.tanh x0 + x0 * (1 - Real.tanh x0 ^ 2)) -
          (2 * Real.tanh x0 * (1 - Real.tanh x0 ^ 2)) / (1 + Real.tanh x0 ^ 2)))
      (x0 + 0 * v0) := by
    rwa [h0]
  have hcomp : HasDerivAt
      (fun t => -(Real.tanh (x0 + t * v0)) ^ 2 +
        ((x0 + t * v0) * Real.tanh (x0 + t * v0) - Real.log (1 + Real.tanh (x0 + t * v0) ^ 2)))
      ((-(2 * Real.tanh x0 * (1 - Real.tanh x0 ^ 2)) +
        ((1 * Real.tanh x0 + x0 * (1 - Real.tanh x0 ^ 2)) -
          (2 * Real.tanh x0 * (1 - Real.tanh x0 ^ 2)) / (1 + Real.tanh x0 ^ 2))) * v0) 0 := by
    simpa [Function.comp_def] using HasDerivAt.comp 0 hg' ht0
  refine ⟨_, hcomp, ?_⟩
  -- Substitute `tanh x0 = 1/2` and use `1 < log 3 < 2` (`exp 1 < 3 < exp 2`)!
  have htval : Real.tanh x0 = 1 / 2 := tanh_half_log_three
  have hlog3_gt : (1 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hlog3_lt : Real.log 3 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he := Real.exp_one_gt_d9
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [he2]
    nlinarith
  have hv0_neg : v0 < 0 := by
    dsimp only [v0, x0]
    rw [htval]
    linarith
  have hd_neg :
      -(2 * Real.tanh x0 * (1 - Real.tanh x0 ^ 2)) +
        ((1 * Real.tanh x0 + x0 * (1 - Real.tanh x0 ^ 2)) -
          (2 * Real.tanh x0 * (1 - Real.tanh x0 ^ 2)) / (1 + Real.tanh x0 ^ 2)) < 0 := by
    rw [htval]
    dsimp only [x0]
    linarith
  exact mul_pos_of_neg_of_neg hd_neg hv0_neg

/-! ### Two-Bit Ripple-Carry Adder (`main.tex:575-596` & Appendix A.4 `main.tex:967-1013`) -/

/-- Majority / carry polynomial `T(a, b, c) = (1/2) [(a + b + c) - a b c]`
(Section 5, `main.tex:588`). -/
noncomputable def adderCarry (a b c : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((a + b + c) - a * b * c)

/-- On `{±1}^3`, `adderCarry a b c` is always in `{±1}` and equals `+1` iff at least two of
`(a, b, c)` equal `+1`. -/
theorem isSpin_adderCarry {a b c : ℝ} (ha : IsSpin a) (hb : IsSpin b) (hc : IsSpin c) :
    IsSpin (adderCarry a b c) := by
  rw [isSpin_iff]
  unfold adderCarry
  rcases (isSpin_iff _).mp ha with rfl | rfl <;>
    rcases (isSpin_iff _).mp hb with rfl | rfl <;>
    rcases (isSpin_iff _).mp hc with rfl | rfl
  · exact Or.inl (by norm_num)
  · exact Or.inl (by norm_num)
  · exact Or.inl (by norm_num)
  · exact Or.inr (by norm_num)
  · exact Or.inl (by norm_num)
  · exact Or.inr (by norm_num)
  · exact Or.inr (by norm_num)
  · exact Or.inr (by norm_num)

/-- Full two-bit ripple-carry adder Hamiltonian `H_a^{(0)}` with input carry `s_9 = -1`
(Section 5, Eq. `two-bit`, `main.tex:578-588`). -/
noncomputable def adderH0 (s1 s2 s3 s4 s5 s6 s7 s8 : ℝ) : ℝ :=
  (s6 - s2 * s4 * (-1)) ^ 2 +
    (s5 - adderCarry s2 s4 (-1)) ^ 2 +
    (s7 - s1 * s3 * s5) ^ 2 +
    (s8 - adderCarry s1 s3 s5) ^ 2

/-- Expanded zero-offset form of `H_a^{(0)}` from Appendix A.4 (`main.tex:971-974`, `s_9 = -1`). -/
def adderH0Simp (s1 s2 s3 s4 s5 s6 s7 s8 : ℝ) : ℝ :=
  -2 * s6 * s2 * s4 * (-1) - s5 * ((s2 + s4 + (-1)) - s2 * s4 * (-1)) -
    2 * s7 * s1 * s3 * s5 - s8 * ((s1 + s3 + s5) - s1 * s3 * s5)

/-- Exact identity `H_a^{(0)} = 8 + H_{a,simp}^{(0)}` on `{±1}^8`
(Appendix A.4, `main.tex:968-975`). -/
theorem adderH0_eq_eight_add_simp {s1 s2 s3 s4 s5 s6 s7 s8 : ℝ}
    (h1 : IsSpin s1) (h2 : IsSpin s2) (h3 : IsSpin s3) (h4 : IsSpin s4)
    (h5 : IsSpin s5) (h6 : IsSpin s6) (h7 : IsSpin s7) (h8 : IsSpin s8) :
    adderH0 s1 s2 s3 s4 s5 s6 s7 s8 = 8 + adderH0Simp s1 s2 s3 s4 s5 s6 s7 s8 := by
  have hc1 := (isSpin_adderCarry h2 h4 isSpin_neg_one).sq
  have hc2 := (isSpin_adderCarry h1 h3 h5).sq
  have hp1 := ((h2.mul h4).mul isSpin_neg_one).sq
  have hp2 := ((h1.mul h3).mul h5).sq
  have hs5 := h5.sq
  have hs6 := h6.sq
  have hs7 := h7.sq
  have hs8 := h8.sq
  unfold adderH0 adderH0Simp
  have hd :
      (s6 - s2 * s4 * (-1)) ^ 2 + (s5 - adderCarry s2 s4 (-1)) ^ 2 +
        (s7 - s1 * s3 * s5) ^ 2 + (s8 - adderCarry s1 s3 s5) ^ 2 =
      (s6 ^ 2 + (s2 * s4 * (-1)) ^ 2 + s5 ^ 2 + adderCarry s2 s4 (-1) ^ 2 +
        s7 ^ 2 + (s1 * s3 * s5) ^ 2 + s8 ^ 2 + adderCarry s1 s3 s5 ^ 2) -
        2 * s6 * (s2 * s4 * (-1)) - 2 * s5 * adderCarry s2 s4 (-1) -
        2 * s7 * (s1 * s3 * s5) - 2 * s8 * adderCarry s1 s3 s5 := by ring
  rw [hd, hs6, hp1, hs5, hc1, hs7, hp2, hs8, hc2]
  unfold adderCarry
  ring

/-- `adderH0` as an `IsingHamiltonian (Fin 8)` (`s 0` = `s_1`, ..., `s 7` = `s_8`). -/
noncomputable def adderH0Hamiltonian : IsingHamiltonian (Fin 8) :=
  IsingHamiltonian.ofFun fun s =>
    adderH0 (signVal (s 0)) (signVal (s 1)) (signVal (s 2)) (signVal (s 3))
      (signVal (s 4)) (signVal (s 5)) (signVal (s 6)) (signVal (s 7))

/-- `H_a^{(1)}` after eliminating `s_1` (Appendix A.4, `main.tex:988-989`). -/
def adderH1 (s2 s3 s4 s5 s6 s7 s8 : ℝ) : ℝ :=
  6 + s5 - s2 * s5 - s4 * s5 - s2 * s4 * s5 + 2 * s2 * s4 * s6 -
    s3 * s8 - s5 * s8 + s7 * s8 - s3 * s5 * s7 * s8

/-- `H_a^{(2)}` after eliminating `s_1, s_2` (Appendix A.4, `main.tex:994-995`). -/
def adderH2 (s3 s4 s5 s6 s7 s8 : ℝ) : ℝ :=
  4 + s5 - s4 * s5 + s5 * s6 + s4 * s5 * s6 -
    s3 * s8 - s5 * s8 + s7 * s8 - s3 * s5 * s7 * s8

/-- `H_a^{(3)}` after eliminating `s_1, s_2, s_3` (Appendix A.4, `main.tex:1003-1005`). -/
def adderH3 (s4 s5 s6 s7 s8 : ℝ) : ℝ :=
  3 + s5 * (1 + s4 * (-1 + s6) + s6 - s7 - s8) + s7 * s8

/-- `H_a^{(4)}` after eliminating `s_1, s_2, s_3, s_4` — purely pairwise 2-local quadratic
(Section 5, `main.tex:592-595` and Appendix A.4, `main.tex:1010-1012`). -/
def adderH4 (s5 s6 s7 s8 : ℝ) : ℝ :=
  2 + s6 + s5 * (1 + s6 - s7 - s8) + s7 * s8

/-- Exact `s_1`-elimination step `H_a^{(0)} → H_a^{(1)}` (Appendix A.4, `main.tex:977-989`). -/
theorem adderH1_exact (s : Fin 8 → Bool) :
    (adderH0Hamiltonian.eliminate 0).eval s =
      adderH1 (signVal (s 1)) (signVal (s 2)) (signVal (s 3)) (signVal (s 4))
        (signVal (s 5)) (signVal (s 6)) (signVal (s 7)) := by
  rw [IsingHamiltonian.eliminate_eval_eq_min, adderH0Hamiltonian,
    IsingHamiltonian.eval_ofFun, IsingHamiltonian.eval_ofFun]
  have hdecomp : ∀ b : Bool,
      adderH0 (signVal b) (signVal (s 1)) (signVal (s 2)) (signVal (s 3))
        (signVal (s 4)) (signVal (s 5)) (signVal (s 6)) (signVal (s 7)) =
      (8 + 2 * signVal (s 5) * signVal (s 1) * signVal (s 3) -
        signVal (s 4) * (signVal (s 1) + signVal (s 3) - 1 + signVal (s 1) * signVal (s 3)) -
        signVal (s 7) * (signVal (s 2) + signVal (s 4))) +
      signVal b *
        (-2 * signVal (s 2) * signVal (s 4) * signVal (s 6) -
          signVal (s 7) + signVal (s 2) * signVal (s 4) * signVal (s 7)) := by
    intro b
    rw [adderH0_eq_eight_add_simp (isSpin_signVal b) (isSpin_signVal _) (isSpin_signVal _)
      (isSpin_signVal _) (isSpin_signVal _) (isSpin_signVal _) (isSpin_signVal _)
      (isSpin_signVal _)]
    unfold adderH0Simp
    ring
  simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 8) ≠ 0),
    Function.update_of_ne (by decide : (2 : Fin 8) ≠ 0),
    Function.update_of_ne (by decide : (3 : Fin 8) ≠ 0),
    Function.update_of_ne (by decide : (4 : Fin 8) ≠ 0),
    Function.update_of_ne (by decide : (5 : Fin 8) ≠ 0),
    Function.update_of_ne (by decide : (6 : Fin 8) ≠ 0),
    Function.update_of_ne (by decide : (7 : Fin 8) ≠ 0)]
  rw [hdecomp false, hdecomp true]
  have hmin : ∀ a p : ℝ, min (a + 1 * p) (a + (-1) * p) = a - |p| := by
    intro a p
    rcases le_total 0 p with hp | hp
    · rw [abs_of_nonneg hp, min_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos hp, min_eq_left (by linarith)]; ring
  simp only [signVal_false, signVal_true, hmin]
  have hgad :
      -|-2 * signVal (s 2) * signVal (s 4) * signVal (s 6) -
        signVal (s 7) + signVal (s 2) * signVal (s 4) * signVal (s 7)| =
      -2 + signVal (s 6) * signVal (s 7) -
        signVal (s 2) * signVal (s 4) * signVal (s 6) * signVal (s 7) := by
    cases s 2 <;> cases s 4 <;> cases s 6 <;> cases s 7 <;> norm_num
  unfold adderH1
  linarith

/-- Exact `{s_1, s_2}`-elimination step `H_a^{(1)} → H_a^{(2)}`
(Appendix A.4, `main.tex:991-996`). -/
theorem adderH2_exact (s : Fin 8 → Bool) :
    (adderH0Hamiltonian.eliminateSet {0, 1}).eval s =
      adderH2 (signVal (s 2)) (signVal (s 3)) (signVal (s 4))
        (signVal (s 5)) (signVal (s 6)) (signVal (s 7)) := by
  have hset : ({0, 1} : Finset (Fin 8)) = insert 1 {0} := by decide
  rw [hset, IsingHamiltonian.eliminateSet_insert, IsingHamiltonian.eliminate_eval_eq_min,
    show ({0} : Finset (Fin 8)) = insert 0 ∅ from rfl,
    IsingHamiltonian.eliminateSet_insert, IsingHamiltonian.eliminateSet_empty,
    adderH1_exact, adderH1_exact]
  simp only [Function.update_self, Function.update_of_ne (by decide : (2 : Fin 8) ≠ 1),
    Function.update_of_ne (by decide : (3 : Fin 8) ≠ 1),
    Function.update_of_ne (by decide : (4 : Fin 8) ≠ 1),
    Function.update_of_ne (by decide : (5 : Fin 8) ≠ 1),
    Function.update_of_ne (by decide : (6 : Fin 8) ≠ 1),
    Function.update_of_ne (by decide : (7 : Fin 8) ≠ 1)]
  have hdecomp : ∀ x : ℝ,
      adderH1 x (signVal (s 2)) (signVal (s 3)) (signVal (s 4))
        (signVal (s 5)) (signVal (s 6)) (signVal (s 7)) =
      (6 + signVal (s 4) - signVal (s 3) * signVal (s 4) - signVal (s 2) * signVal (s 7) -
        signVal (s 4) * signVal (s 7) + signVal (s 6) * signVal (s 7) -
        signVal (s 2) * signVal (s 4) * signVal (s 6) * signVal (s 7)) +
      x * (-signVal (s 4) - signVal (s 3) * signVal (s 4) + 2 * signVal (s 3) * signVal (s 5)) := by
    intro x; unfold adderH1; ring
  rw [hdecomp, hdecomp]
  have hmin : ∀ a p : ℝ, min (a + 1 * p) (a + (-1) * p) = a - |p| := by
    intro a p
    rcases le_total 0 p with hp | hp
    · rw [abs_of_nonneg hp, min_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos hp, min_eq_left (by linarith)]; ring
  simp only [signVal_false, signVal_true, hmin]
  have hgad :
      -|-signVal (s 4) - signVal (s 3) * signVal (s 4) + 2 * signVal (s 3) * signVal (s 5)| =
      -2 + signVal (s 4) * signVal (s 5) + signVal (s 3) * signVal (s 4) * signVal (s 5) := by
    cases s 3 <;> cases s 4 <;> cases s 5 <;> norm_num
  unfold adderH2
  linarith

/-- Exact `{s_1, s_2, s_3}`-elimination step `H_a^{(2)} → H_a^{(3)}`
(Appendix A.4, `main.tex:998-1006`). -/
theorem adderH3_exact (s : Fin 8 → Bool) :
    (adderH0Hamiltonian.eliminateSet {0, 1, 2}).eval s =
      adderH3 (signVal (s 3)) (signVal (s 4)) (signVal (s 5))
        (signVal (s 6)) (signVal (s 7)) := by
  have hset : ({0, 1, 2} : Finset (Fin 8)) = insert 2 {0, 1} := by decide
  rw [hset, IsingHamiltonian.eliminateSet_insert, IsingHamiltonian.eliminate_eval_eq_min,
    adderH2_exact, adderH2_exact]
  simp only [Function.update_self, Function.update_of_ne (by decide : (3 : Fin 8) ≠ 2),
    Function.update_of_ne (by decide : (4 : Fin 8) ≠ 2),
    Function.update_of_ne (by decide : (5 : Fin 8) ≠ 2),
    Function.update_of_ne (by decide : (6 : Fin 8) ≠ 2),
    Function.update_of_ne (by decide : (7 : Fin 8) ≠ 2)]
  have hdecomp : ∀ x : ℝ,
      adderH2 x (signVal (s 3)) (signVal (s 4)) (signVal (s 5))
        (signVal (s 6)) (signVal (s 7)) =
      (4 + signVal (s 4) - signVal (s 3) * signVal (s 4) + signVal (s 4) * signVal (s 5) +
        signVal (s 3) * signVal (s 4) * signVal (s 5) - signVal (s 4) * signVal (s 7) +
        signVal (s 6) * signVal (s 7)) +
      x * (-signVal (s 7) - signVal (s 4) * signVal (s 6) * signVal (s 7)) := by
    intro x; unfold adderH2; ring
  rw [hdecomp, hdecomp]
  have hmin : ∀ a p : ℝ, min (a + 1 * p) (a + (-1) * p) = a - |p| := by
    intro a p
    rcases le_total 0 p with hp | hp
    · rw [abs_of_nonneg hp, min_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos hp, min_eq_left (by linarith)]; ring
  simp only [signVal_false, signVal_true, hmin]
  have hgad :
      -|-signVal (s 7) - signVal (s 4) * signVal (s 6) * signVal (s 7)| =
      -1 - signVal (s 4) * signVal (s 6) := by
    cases s 4 <;> cases s 6 <;> cases s 7 <;> norm_num
  unfold adderH3
  linarith

/-- Exact `{s_1, s_2, s_3, s_4}`-elimination step `H_a^{(3)} → H_a^{(4)}`
(Section 5, `main.tex:590-595` and Appendix A.4, `main.tex:1007-1013`), yielding the purely
pairwise 2-local Hamiltonian `H_a^{(4)} = 2 + s_6 + s_5 (1 + s_6 - s_7 - s_8) + s_7 s_8`. -/
theorem adderH4_exact (s : Fin 8 → Bool) :
    (adderH0Hamiltonian.eliminateSet {0, 1, 2, 3}).eval s =
      adderH4 (signVal (s 4)) (signVal (s 5)) (signVal (s 6)) (signVal (s 7)) := by
  have hset : ({0, 1, 2, 3} : Finset (Fin 8)) = insert 3 {0, 1, 2} := by decide
  rw [hset, IsingHamiltonian.eliminateSet_insert, IsingHamiltonian.eliminate_eval_eq_min,
    adderH3_exact, adderH3_exact]
  simp only [Function.update_self, Function.update_of_ne (by decide : (4 : Fin 8) ≠ 3),
    Function.update_of_ne (by decide : (5 : Fin 8) ≠ 3),
    Function.update_of_ne (by decide : (6 : Fin 8) ≠ 3),
    Function.update_of_ne (by decide : (7 : Fin 8) ≠ 3)]
  have hdecomp : ∀ x : ℝ,
      adderH3 x (signVal (s 4)) (signVal (s 5)) (signVal (s 6)) (signVal (s 7)) =
      (3 + signVal (s 4) * (1 + signVal (s 5) - signVal (s 6) - signVal (s 7)) +
        signVal (s 6) * signVal (s 7)) +
      x * (signVal (s 4) * (-1 + signVal (s 5))) := by
    intro x; unfold adderH3; ring
  rw [hdecomp, hdecomp]
  have hmin : ∀ a p : ℝ, min (a + 1 * p) (a + (-1) * p) = a - |p| := by
    intro a p
    rcases le_total 0 p with hp | hp
    · rw [abs_of_nonneg hp, min_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos hp, min_eq_left (by linarith)]; ring
  simp only [signVal_false, signVal_true, hmin]
  have hgad :
      -|signVal (s 4) * (-1 + signVal (s 5))| = -1 + signVal (s 5) := by
    cases s 4 <;> cases s 5 <;> norm_num
  unfold adderH4
  linarith

/-- The 4-spin reduced adder Hamiltonian `H_a^{(4)}` is strictly 2-local (`main.tex:590`). -/
theorem adderH4_isTwoLocal :
    (adderH0Hamiltonian.eliminateSet {0, 1, 2, 3}).IsKLocal 2 := by
  have hfun : (adderH0Hamiltonian.eliminateSet {0, 1, 2, 3}).eval =
      fun s : Fin 8 → Bool =>
        2 * chi ℝ ∅ s + 1 * chi ℝ {5} s + 1 * chi ℝ {4} s +
        1 * chi ℝ {4, 5} s + (-1) * chi ℝ {4, 6} s + (-1) * chi ℝ {4, 7} s +
        1 * chi ℝ {6, 7} s := by
    funext s
    rw [adderH4_exact]
    unfold adderH4
    simp only [chi_empty, chi_eq_prod_signVal, Finset.prod_singleton,
      Finset.prod_pair (by decide : (4 : Fin 8) ≠ 5),
      Finset.prod_pair (by decide : (4 : Fin 8) ≠ 6),
      Finset.prod_pair (by decide : (4 : Fin 8) ≠ 7),
      Finset.prod_pair (by decide : (6 : Fin 8) ≠ 7)]
    ring
  rw [IsingHamiltonian.isKLocal_iff]
  intro S hS
  rw [← IsingHamiltonian.ofFun_eval (adderH0Hamiltonian.eliminateSet {0, 1, 2, 3}),
    IsingHamiltonian.ofFun_coeff, hfun] at hS
  simp only [fourierCoeff_add, fourierCoeff_const_mul, fourierCoeff_chi] at hS
  by_contra hgt
  have hlt : 2 < S.card := Nat.lt_of_not_le hgt
  have h0 : (∅ : Finset (Fin 8)) ≠ S := by intro h; rw [← h] at hlt; simp at hlt
  have h1 : ({5} : Finset (Fin 8)) ≠ S := by intro h; rw [← h] at hlt; simp at hlt
  have h2 : ({4} : Finset (Fin 8)) ≠ S := by intro h; rw [← h] at hlt; simp at hlt
  have h3 : ({4, 5} : Finset (Fin 8)) ≠ S := by
    intro h; rw [← h] at hlt; have : ({4, 5} : Finset (Fin 8)).card ≤ 2 := Finset.card_le_two; omega
  have h4 : ({4, 6} : Finset (Fin 8)) ≠ S := by
    intro h; rw [← h] at hlt; have : ({4, 6} : Finset (Fin 8)).card ≤ 2 := Finset.card_le_two; omega
  have h5 : ({4, 7} : Finset (Fin 8)) ≠ S := by
    intro h; rw [← h] at hlt; have : ({4, 7} : Finset (Fin 8)).card ≤ 2 := Finset.card_le_two; omega
  have h6 : ({6, 7} : Finset (Fin 8)) ≠ S := by
    intro h; rw [← h] at hlt; have : ({6, 7} : Finset (Fin 8)).card ≤ 2 := Finset.card_le_two; omega
  simp [h0, h1, h2, h3, h4, h5, h6] at hS

/-- Exact zero-energy characterization of `adderH0`: `adderH0 ≥ 0` everywhere, and `adderH0 = 0`
iff `(s_5, s_6, s_7, s_8)` satisfies all four full-adder equations (`main.tex:578-588`). -/
theorem adderH0_eq_zero_iff (s1 s2 s3 s4 s5 s6 s7 s8 : ℝ) :
    0 ≤ adderH0 s1 s2 s3 s4 s5 s6 s7 s8 ∧
    (adderH0 s1 s2 s3 s4 s5 s6 s7 s8 = 0 ↔
      s6 = s2 * s4 * (-1) ∧
      s5 = adderCarry s2 s4 (-1) ∧
      s7 = s1 * s3 * s5 ∧
      s8 = adderCarry s1 s3 s5) := by
  unfold adderH0
  refine ⟨by positivity, ?_⟩
  constructor
  · intro h0
    have hq1 : 0 ≤ (s6 - s2 * s4 * (-1)) ^ 2 := sq_nonneg _
    have hq2 : 0 ≤ (s5 - adderCarry s2 s4 (-1)) ^ 2 := sq_nonneg _
    have hq3 : 0 ≤ (s7 - s1 * s3 * s5) ^ 2 := sq_nonneg _
    have hq4 : 0 ≤ (s8 - adderCarry s1 s3 s5) ^ 2 := sq_nonneg _
    have h1 : (s6 - s2 * s4 * (-1)) ^ 2 = 0 := by linarith
    have h2 : (s5 - adderCarry s2 s4 (-1)) ^ 2 = 0 := by linarith
    have h3 : (s7 - s1 * s3 * s5) ^ 2 = 0 := by linarith
    have h4 : (s8 - adderCarry s1 s3 s5) ^ 2 = 0 := by linarith
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h1),
      sub_eq_zero.mp (sq_eq_zero_iff.mp h2),
      sub_eq_zero.mp (sq_eq_zero_iff.mp h3),
      sub_eq_zero.mp (sq_eq_zero_iff.mp h4)⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    ring

/-- Boolean predicate checking whether an 8-bit configuration encodes a valid two-bit
ripple-carry addition (`s_i = signVal (b i)`, with `s_9 = -1`, i.e., input carry `0`). -/
def isAdderGroundBit (s : Fin 8 → Bool) : Bool :=
  decide (s 5 = !(s 1 ^^ s 3)) &&
  decide (s 4 = (s 1 || s 3)) &&
  decide (s 6 = (s 0 ^^ s 2 ^^ s 4)) &&
  decide (s 7 = ((s 0 && s 2) || (s 0 && s 4) || (s 2 && s 4)))

/-- Equivalence between `adderH0Hamiltonian.eval s = 0` and `isAdderGroundBit s = true`. -/
theorem adderH0_eval_eq_zero_iff_bit (s : Fin 8 → Bool) :
    adderH0Hamiltonian.eval s = 0 ↔ isAdderGroundBit s = true := by
  rw [adderH0Hamiltonian, IsingHamiltonian.eval_ofFun, (adderH0_eq_zero_iff ..).2]
  have h6 : signVal (s 5) = signVal (s 1) * signVal (s 3) * (-1) ↔ s 5 = !(s 1 ^^ s 3) := by
    cases s 5 <;> cases s 1 <;> cases s 3 <;> simp <;> norm_num
  have h5 : signVal (s 4) = adderCarry (signVal (s 1)) (signVal (s 3)) (-1) ↔
      s 4 = (s 1 || s 3) := by
    unfold adderCarry
    cases s 4 <;> cases s 1 <;> cases s 3 <;> simp <;> norm_num
  have h7 : signVal (s 6) = signVal (s 0) * signVal (s 2) * signVal (s 4) ↔
      s 6 = (s 0 ^^ s 2 ^^ s 4) := by
    cases s 6 <;> cases s 0 <;> cases s 2 <;> cases s 4 <;> simp <;> norm_num
  have h8 : signVal (s 7) = adderCarry (signVal (s 0)) (signVal (s 2)) (signVal (s 4)) ↔
      s 7 = ((s 0 && s 2) || (s 0 && s 4) || (s 2 && s 4)) := by
    unfold adderCarry
    cases s 7 <;> cases s 0 <;> cases s 2 <;> cases s 4 <;> simp <;> norm_num
  rw [h6, h5, h7, h8]
  simp [isAdderGroundBit, Bool.and_eq_true, and_assoc]

/-- `H_a^{(0)}` has ground-state energy `0` and **exact ground-state count `16`**
(one for each pair of two-bit inputs, Section 5, `main.tex:588`). -/
theorem adderH0_groundStates_card :
    adderH0Hamiltonian.groundEnergy = 0 ∧
    (Finset.univ.filter (fun s : Fin 8 → Bool => isAdderGroundBit s = true)).card = 16 := by
  have hge : adderH0Hamiltonian.groundEnergy = 0 := by
    rw [IsingHamiltonian.groundEnergy_eq_iff]
    refine ⟨fun s => ?_, fun _ => true, ?_⟩
    · rw [adderH0Hamiltonian, IsingHamiltonian.eval_ofFun]
      exact (adderH0_eq_zero_iff ..).1
    · rw [adderH0_eval_eq_zero_iff_bit]
      decide
  refine ⟨hge, ?_⟩
  -- Bijection between `Fin 4 → Bool` (inputs `s_1..s_4`) and the valid 8-spin ground states.
  let lift : (Fin 4 → Bool) → (Fin 8 → Bool) := fun inp i =>
    match i with
    | ⟨0, _⟩ => inp 0
    | ⟨1, _⟩ => inp 1
    | ⟨2, _⟩ => inp 2
    | ⟨3, _⟩ => inp 3
    | ⟨4, _⟩ => inp 1 || inp 3
    | ⟨5, _⟩ => !(inp 1 ^^ inp 3)
    | ⟨6, _⟩ => inp 0 ^^ inp 2 ^^ (inp 1 || inp 3)
    | ⟨7, _⟩ => (inp 0 && inp 2) || (inp 0 && (inp 1 || inp 3)) || (inp 2 && (inp 1 || inp 3))
  have hcard :
      (Finset.univ.filter (fun s : Fin 8 → Bool => isAdderGroundBit s = true)).card =
      (Finset.univ : Finset (Fin 4 → Bool)).card := by
    symm
    refine Finset.card_bij (fun inp _ => lift inp) ?_ ?_ ?_
    · intro inp _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp [isAdderGroundBit, lift]
    · intro a _ b _ hEq
      funext j
      fin_cases j
      · exact congrFun hEq 0
      · exact congrFun hEq 1
      · exact congrFun hEq 2
      · exact congrFun hEq 3
    · intro s hs
      have hbit : isAdderGroundBit s = true := (Finset.mem_filter.mp hs).2
      simp only [isAdderGroundBit, Bool.and_eq_true, decide_eq_true_eq] at hbit
      obtain ⟨⟨⟨h5, h4⟩, h6⟩, h7⟩ := hbit
      refine ⟨fun j : Fin 4 => s ⟨j.1, by omega⟩, Finset.mem_univ _, ?_⟩
      funext i
      fin_cases i
      · rfl
      · rfl
      · rfl
      · rfl
      · exact h4.symm
      · exact h5.symm
      · simp [lift, h6, h4]
      · simp [lift, h7, h4]
  rw [hcard, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  norm_num

/-- Set of zero-energy minima of the reduced 4-spin adder Hamiltonian `H_a^{(4)}`. -/
noncomputable def adderH4Minima : Finset (Fin 4 → Bool) := by
  classical
  exact Finset.univ.filter (fun y : Fin 4 → Bool =>
    adderH4 (signVal (y 0)) (signVal (y 1)) (signVal (y 2)) (signVal (y 3)) = 0)

/-- **Formalization Note 5 (Clarification of `main.tex:596`)**:
The 4-spin reduced Hamiltonian `H_a^{(4)}` has ground-state energy `0` attained on exactly **`9`**
distinct output configurations `(s_5, s_6, s_7, s_8) ∈ {±1}^4`; the exact image of the `16`
ground states of `H_a^{(0)}` under projection to `(s_5, s_6, s_7, s_8)` equals this `9`-element
set (the `16` full ground states are recovered by back-mapping `(s_1, s_2, s_3, s_4)` with
degeneracies where local fields vanish, e.g. commutativity of two-bit addition). -/
theorem adderH4_minima_card_and_projection :
    (adderH0Hamiltonian.eliminateSet {0, 1, 2, 3}).groundEnergy = 0 ∧
    (∀ y : Fin 4 → Bool,
      0 ≤ adderH4 (signVal (y 0)) (signVal (y 1)) (signVal (y 2)) (signVal (y 3))) ∧
    adderH4Minima.card = 9 ∧
    (Finset.univ.filter (fun s : Fin 8 → Bool => isAdderGroundBit s = true)).image
        (fun s (j : Fin 4) => s ⟨j.1 + 4, by omega⟩) = adderH4Minima := by
  classical
  have hge : (adderH0Hamiltonian.eliminateSet {0, 1, 2, 3}).groundEnergy = 0 := by
    rw [IsingHamiltonian.groundEnergy_eliminateSet]
    exact adderH0_groundStates_card.1
  have hnn : ∀ y : Fin 4 → Bool,
      0 ≤ adderH4 (signVal (y 0)) (signVal (y 1)) (signVal (y 2)) (signVal (y 3)) := by
    intro y
    unfold adderH4
    cases y 0 <;> cases y 1 <;> cases y 2 <;> cases y 3 <;> norm_num
  have hproj :
      (Finset.univ.filter (fun s : Fin 8 → Bool => isAdderGroundBit s = true)).image
        (fun s (j : Fin 4) => s ⟨j.1 + 4, by omega⟩) = adderH4Minima := by
    ext y
    simp only [adderH4Minima, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨s, hs, rfl⟩
      have h0 : adderH0Hamiltonian.eval s = 0 := (adderH0_eval_eq_zero_iff_bit s).mpr hs
      have hle : (adderH0Hamiltonian.eliminateSet {0, 1, 2, 3}).eval s ≤
          adderH0Hamiltonian.eval s := by
        rw [IsingHamiltonian.eliminateSet_eval]
        let t : {x : Fin 8 // x ∈ ({0, 1, 2, 3} : Finset (Fin 8))} → Bool := fun x => s x.1
        refine (Finset.inf'_le _ (Finset.mem_univ t)).trans_eq (congrArg adderH0Hamiltonian.eval ?_)
        funext i; by_cases hi : i ∈ ({0, 1, 2, 3} : Finset (Fin 8)) <;> simp [t, hi]
      rw [adderH4_exact] at hle
      exact le_antisymm (hle.trans_eq h0) (hnn (fun j : Fin 4 => s ⟨j.1 + 4, by omega⟩))
    · intro hy0
      let s0 : Fin 8 → Bool := fun i => if h : i.1 < 4 then false else y ⟨i.1 - 4, by omega⟩
      have hinf :
          Finset.univ.inf' Finset.univ_nonempty
            (fun t : {x : Fin 8 // x ∈ ({0, 1, 2, 3} : Finset (Fin 8))} → Bool =>
              adderH0Hamiltonian.eval
                (fun i => if hi : i ∈ ({0, 1, 2, 3} : Finset (Fin 8)) then t ⟨i, hi⟩ else s0 i)) =
          0 := by
        have he := adderH0Hamiltonian.eliminateSet_eval {0, 1, 2, 3} s0
        rw [adderH4_exact] at he
        have hy0' : adderH4 (signVal (s0 4)) (signVal (s0 5)) (signVal (s0 6))
            (signVal (s0 7)) = 0 := by
          simpa [s0] using hy0
        convert he.symm.trans hy0'
      obtain ⟨t, _, ht⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun t : {x : Fin 8 // x ∈ ({0, 1, 2, 3} : Finset (Fin 8))} → Bool =>
          adderH0Hamiltonian.eval
            (fun i => if hi : i ∈ ({0, 1, 2, 3} : Finset (Fin 8)) then t ⟨i, hi⟩ else s0 i))
      let s : Fin 8 → Bool :=
        fun i => if hi : i ∈ ({0, 1, 2, 3} : Finset (Fin 8)) then t ⟨i, hi⟩ else s0 i
      refine ⟨s, (adderH0_eval_eq_zero_iff_bit s).mp (ht.symm.trans hinf), ?_⟩
      funext j
      have hnot : (⟨j.1 + 4, by omega⟩ : Fin 8) ∉ ({0, 1, 2, 3} : Finset (Fin 8)) := by
        fin_cases j <;> decide
      have hge4 : ¬(j.1 + 4 < 4) := by omega
      change (if hi : (⟨j.1 + 4, by omega⟩ : Fin 8) ∈ ({0, 1, 2, 3} : Finset (Fin 8)) then
        t ⟨⟨j.1 + 4, by omega⟩, hi⟩ else s0 ⟨j.1 + 4, by omega⟩) = y j
      simp only [hnot, ↓reduceDIte]
      simp [s0, hge4]
  have hdec : ∀ y : Fin 4 → Bool,
      adderH4 (signVal (y 0)) (signVal (y 1)) (signVal (y 2)) (signVal (y 3)) = 0 ↔
        ((2 : ℤ) + (if y 1 then -1 else 1) +
          (if y 0 then -1 else 1) *
            (1 + (if y 1 then -1 else 1) - (if y 2 then -1 else 1) - (if y 3 then -1 else 1)) +
          (if y 2 then -1 else 1) * (if y 3 then -1 else 1) = 0) := by
    intro y
    unfold adderH4
    cases y 0 <;> cases y 1 <;> cases y 2 <;> cases y 3 <;> norm_num
  have hcard9 : adderH4Minima.card = 9 := by
    have hEq : adderH4Minima = Finset.univ.filter (fun y : Fin 4 → Bool =>
        (2 : ℤ) + (if y 1 then -1 else 1) +
          (if y 0 then -1 else 1) *
            (1 + (if y 1 then -1 else 1) - (if y 2 then -1 else 1) - (if y 3 then -1 else 1)) +
          (if y 2 then -1 else 1) * (if y 3 then -1 else 1) = 0) := by
      ext y; simp only [adderH4Minima, Finset.mem_filter, Finset.mem_univ, true_and]; exact hdec y
    rw [hEq]
    decide
  exact ⟨hge, hnn, hcard9, hproj⟩

end Papers.arxiv_2505_07163
