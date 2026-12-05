module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingyu Cheng, Reese Lance, Nikhil
   Nagabandi, Andrey Smirnov, "Quantum Difference Equations for Grassmannians", arXiv:2510.21653
   (v1), https://arxiv.org/abs/2510.21653. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2510_21653.Combinatorics
public import Papers.arxiv_2510_21653.QuantumCohomologyP1
public import Papers.arxiv_2510_21653.SymmetricPolynomials

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.GroupTheory.Perm.Fin

/-!
# Quantum Cohomology QDE Solutions for $\mathrm{Gr}(k, n)$

Formalization of Sections 3.4 and 3.6 of Xingyu Cheng, Reese
Lance, Nikhil Nagabandi, and Andrey Smirnov, *Quantum Difference Equations for Grassmannians*
(`arXiv:2510.21653v1`), building on Sections 3.1 and 3.3 in
`Papers.arxiv_2510_21653.QuantumCohomologyP1`: the double-product Gamma ratio identity
(`Lemma 3.5`), the Satake determinantal and Gamma-series solution
$\psi_\lambda$ for $\mathrm{QH}^*_T(\mathrm{Gr}(k, n))$ (`Theorem 3.4`), and
its nonequivariant specialization $u_i \to 0$ (`Section 3.6`). All results
are proved under standard Lean axioms.

## Main declarations

- **Gamma-ratio identity (`Lemma 3.5`)**: `gamma_pair_ratio`,
  `gamma_double_prod_ratio`.
- **$\mathrm{QH}^*_T(\mathrm{Gr}(k, n))$ QDE (`Theorem 3.4`) &
  nonequivariant limit (`Section 3.6`)**: `cohNormFactor`, `cohSolGrTerm`,
  `cohSolGrCoeff`, `cohSolGrSeries`, `cohSatakeMat`, `cohSatakeMat_det_eq`,
  `cohSatakeDet_eq_cohSolGr`, `mcOperatorSeries`, `cohSatakeMat_det_solves_qde`,
  `cohSolGrSeries_solves_qde`, `cohSolGrNoneqTerm`, `cohSolGrNoneqCoeff`,
  `cohSolGrNoneqSeries`, `cohSolGrNoneqSeries_eq`.

## Source correspondence

- `maindraft.tex` Section 3.4 (`Lemma 3.5`, lines 604--626):
  `gamma_double_prod_ratio`.
- `maindraft.tex` Section 3.4 (`Theorem 3.4`, lines 593--687): `cohNormFactor`,
  `cohSolGrSeries`, `cohSatakeMat`, `cohSatakeDet_eq_cohSolGr`, `cohSolGrSeries_solves_qde`.
- `maindraft.tex` Section 3.6 (`\label{psiCNEQ1n}`, lines 742--755): `cohSolGrNoneqSeries`,
  `cohSolGrNoneqSeries_eq`.

## Formalization notes

- In `maindraft.tex`, Section 3.4, `Theorem 3.4`, Equation `(\ref{psiCeq})`
  (line 599), the normalizing constant is printed as $C = ((-1)^{k-1}z)^{(x_1+\cdots+x_k)/\epsilon}
  \prod_{b,c=1}^k (x_c/\epsilon - x_b/\epsilon + 1)^{-1}$ without $\Gamma$, whereas the proof on
  line 682 uses $C = \widetilde{C} \prod_{b,c=1}^k \Gamma(x_c/\epsilon - x_b/\epsilon + 1)^{-1}$
  (`cohNormFactor`).
-/

public section

namespace Papers.arxiv_2510_21653

open Finset YoungDiagram

/-! ### Section 3.4: Gamma-ratio identity (`Lemma 3.5`) -/

private lemma gamma_add_int_add_one_ne_zero {α : ℂ} (hα : ∀ r : ℤ, α + (r : ℂ) ≠ 0) (m : ℤ) :
    Complex.Gamma (α + (m : ℂ) + 1) ≠ 0 := by
  refine Complex.Gamma_ne_zero fun n h ↦ hα (m + 1 + (n : ℤ)) ?_
  push_cast; linear_combination h

private lemma gamma_pair_ratio_nat {α : ℂ} (hα : ∀ r : ℤ, α + (r : ℂ) ≠ 0) (k : ℕ) :
    (Complex.Gamma (α + (k : ℂ) + 1) / Complex.Gamma (α + 1)) *
      (Complex.Gamma (-α - (k : ℂ) + 1) / Complex.Gamma (-α + 1)) =
      (-1 : ℂ) ^ k * ((α + (k : ℂ)) / α) := by
  have hneg : ∀ r : ℤ, -α + (r : ℂ) ≠ 0 := fun r h ↦ hα (-r) (by push_cast; linear_combination -h)
  have hg0 : Complex.Gamma (α + 1) ≠ 0 := by simpa using gamma_add_int_add_one_ne_zero hα 0
  have hgn0 : Complex.Gamma (-α + 1) ≠ 0 := by simpa using gamma_add_int_add_one_ne_zero hneg 0
  have ha0 : α ≠ 0 := by simpa using hα 0
  induction k with
  | zero => simp [div_self hg0, div_self hgn0, div_self ha0]
  | succ k ih =>
    have hak : α + (k : ℂ) ≠ 0 := by simpa using hα (k : ℤ)
    have hak1 : α + (k : ℂ) + 1 ≠ 0 := by
      have h := hα ((k : ℤ) + 1); push_cast at h
      intro heq; apply h; linear_combination heq
    have hnak : -α - (k : ℂ) ≠ 0 := fun h ↦ hak (by linear_combination -h)
    have hg_step : Complex.Gamma (α + ((k + 1 : ℕ) : ℂ) + 1) =
        (α + (k : ℂ) + 1) * Complex.Gamma (α + (k : ℂ) + 1) := by
      have harg : α + ((k + 1 : ℕ) : ℂ) + 1 = (α + (k : ℂ) + 1) + 1 := by push_cast; ring
      rw [harg, Complex.Gamma_add_one _ hak1]
    have hgn_step : Complex.Gamma (-α - (k : ℂ) + 1) =
        (-α - (k : ℂ)) * Complex.Gamma (-α - ((k + 1 : ℕ) : ℂ) + 1) := by
      have harg : -α - (k : ℂ) + 1 = (-α - ((k + 1 : ℕ) : ℂ) + 1) + 1 := by push_cast; ring
      have harg2 : -α - ((k + 1 : ℕ) : ℂ) + 1 = -α - (k : ℂ) := by push_cast; ring
      rw [harg, Complex.Gamma_add_one _ (by rw [harg2]; exact hnak), harg2]
    have hgn_div : Complex.Gamma (-α - ((k + 1 : ℕ) : ℂ) + 1) =
        Complex.Gamma (-α - (k : ℂ) + 1) / (-α - (k : ℂ)) := by
      rw [hgn_step, mul_div_cancel_left₀ _ hnak]
    rw [hg_step, hgn_div, pow_succ]
    have hstep_alg :
        (((α + (k : ℂ) + 1) * Complex.Gamma (α + (k : ℂ) + 1)) / Complex.Gamma (α + 1)) *
          ((Complex.Gamma (-α - (k : ℂ) + 1) / (-α - (k : ℂ))) / Complex.Gamma (-α + 1)) =
        ((α + (k : ℂ) + 1) / (-α - (k : ℂ))) *
          ((Complex.Gamma (α + (k : ℂ) + 1) / Complex.Gamma (α + 1)) *
            (Complex.Gamma (-α - (k : ℂ) + 1) / Complex.Gamma (-α + 1))) := by ring
    rw [hstep_alg, ih]
    have hcast : ((k + 1 : ℕ) : ℂ) = (k : ℂ) + 1 := by push_cast; ring
    rw [hcast]; field_simp [hak, hnak, ha0]; ring

/-- Single-pair Gamma ratio identity for `α ∈ ℂ \ ℤ` and `m : ℤ`:
`Γ(α + m + 1) / Γ(α + 1) * (Γ(-α - m + 1) / Γ(-α + 1)) = (-1)^m * (α + m) / α`. -/
theorem gamma_pair_ratio {α : ℂ} (hα : ∀ r : ℤ, α + (r : ℂ) ≠ 0) (m : ℤ) :
    (Complex.Gamma (α + (m : ℂ) + 1) / Complex.Gamma (α + 1)) *
      (Complex.Gamma (-α - (m : ℂ) + 1) / Complex.Gamma (-α + 1)) =
      (-1 : ℂ) ^ m * ((α + (m : ℂ)) / α) := by
  have hneg : ∀ r : ℤ, -α + (r : ℂ) ≠ 0 := fun r h ↦ hα (-r) (by push_cast; linear_combination -h)
  have ha0 : α ≠ 0 := by simpa using hα 0
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · simpa using gamma_pair_ratio_nat hα k
  · have h := gamma_pair_ratio_nat hneg k
    have hcast : ((-(k : ℤ) : ℤ) : ℂ) = -(k : ℂ) := by push_cast; ring
    rw [hcast, show α + -(k : ℂ) + 1 = -(-α) - (k : ℂ) + 1 by ring,
      show -α - -(k : ℂ) + 1 = -α + (k : ℂ) + 1 by ring,
      show α + 1 = -(-α) + 1 by ring, zpow_neg, zpow_natCast,
      show ((-1 : ℂ) ^ k)⁻¹ = (-1 : ℂ) ^ k by
        rcases Nat.even_or_odd k with hk | hk <;> simp [hk.neg_one_pow],
      mul_comm, h]
    congr 1; field_simp [ha0]; ring

private lemma prod_neg_one_zpow {ι : Type*} (s : Finset ι) (g : ι → ℤ) :
    (∏ i ∈ s, (-1 : ℂ) ^ g i) = (-1 : ℂ) ^ (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]

/-- **Gamma-ratio identity (`Lemma 3.5`)**: relates the double product of
shifted Gamma ratios to the shifted-to-unshifted Vandermonde ratio. -/
theorem gamma_double_prod_ratio (k : ℕ) (x : Fin k → ℂ) (d : Fin k → ℕ) {ε : ℂ}
    (hreg : ∀ i j : Fin k, i ≠ j → ∀ m : ℤ, (x i - x j) / ε + (m : ℂ) ≠ 0) :
    (∏ b : Fin k, ∏ c : Fin k,
      (Complex.Gamma ((x c / ε + (d c : ℂ)) - (x b / ε + (d b : ℂ)) + 1) /
        Complex.Gamma (x c / ε - x b / ε + 1))) =
      (-1 : ℂ) ^ ((k + 1) * ∑ i : Fin k, d i) *
        ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j),
          (((x i / ε + (d i : ℂ)) - (x j / ε + (d j : ℂ))) / (x i / ε - x j / ε)) := by
  let f : Fin k → Fin k → ℂ := fun b c ↦
    Complex.Gamma ((x c / ε + (d c : ℂ)) - (x b / ε + (d b : ℂ)) + 1) /
      Complex.Gamma (x c / ε - x b / ε + 1)
  have hpair : (∏ b : Fin k, ∏ c : Fin k, f b c) =
      ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j), f j i * f i j := by
    have hsplit : ∀ b : Fin k,
        (∏ c : Fin k, f b c) =
          (∏ c ∈ Finset.univ.filter (fun c : Fin k ↦ c < b), f b c) *
            ∏ c ∈ Finset.univ.filter (fun c : Fin k ↦ b < c), f b c := fun b ↦ by
      have hpart : (Finset.univ : Finset (Fin k)) =
          insert b (Finset.univ.filter (fun c : Fin k ↦ c < b) ∪
            Finset.univ.filter (fun c : Fin k ↦ b < c)) := by
        ext c; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
          true_and, true_iff]
        rcases lt_trichotomy c b with h | rfl | h <;> tauto
      conv_lhs => rw [hpart]
      rw [Finset.prod_insert (by simp), show f b b = 1 by simp [f], one_mul,
        Finset.prod_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2)]
    simp_rw [hsplit, Finset.prod_mul_distrib]
    congr 1
    have h1 : (∏ b : Fin k, ∏ c ∈ Finset.univ.filter (fun c : Fin k ↦ c < b), f b c) =
        ∏ b : Fin k, ∏ c : Fin k, if c < b then f b c else 1 :=
      Finset.prod_congr rfl fun b _ ↦ Finset.prod_filter (fun c : Fin k ↦ c < b) (f b)
    have h2 : (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j), f j i) =
        ∏ i : Fin k, ∏ j : Fin k, if i < j then f j i else 1 :=
      Finset.prod_congr rfl fun i _ ↦ Finset.prod_filter (fun j : Fin k ↦ i < j) (fun j ↦ f j i)
    rw [h1, h2]; exact Finset.prod_comm (f := fun b c : Fin k ↦ if c < b then f b c else 1)
  change (∏ b : Fin k, ∏ c : Fin k, f b c) = _
  rw [hpair]
  have hterm : ∀ i : Fin k, ∀ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j),
      f j i * f i j = (-1 : ℂ) ^ ((d i : ℤ) - (d j : ℤ)) *
        (((x i / ε + (d i : ℂ)) - (x j / ε + (d j : ℂ))) / (x i / ε - x j / ε)) := by
    intro i j hj
    have hij : i ≠ j := (Finset.mem_filter.mp hj).2.ne
    have hα : ∀ r : ℤ, (x i / ε - x j / ε) + (r : ℂ) ≠ 0 := fun r h ↦
      hreg i j hij r (by rw [sub_div]; exact h)
    have hp := gamma_pair_ratio hα ((d i : ℤ) - (d j : ℤ))
    have ha1 : (x i / ε - x j / ε) + (((d i : ℤ) - (d j : ℤ) : ℤ) : ℂ) + 1 =
        (x i / ε + (d i : ℂ)) - (x j / ε + (d j : ℂ)) + 1 := by push_cast; ring
    have ha2 : -(x i / ε - x j / ε) - (((d i : ℤ) - (d j : ℤ) : ℤ) : ℂ) + 1 =
        (x j / ε + (d j : ℂ)) - (x i / ε + (d i : ℂ)) + 1 := by push_cast; ring
    have ha3 : -(x i / ε - x j / ε) + 1 = x j / ε - x i / ε + 1 := by ring
    have ha4 : (x i / ε - x j / ε) + (((d i : ℤ) - (d j : ℤ) : ℤ) : ℂ) =
        (x i / ε + (d i : ℂ)) - (x j / ε + (d j : ℂ)) := by push_cast; ring
    rw [ha1, ha2, ha3, ha4] at hp; simpa only [f] using hp
  rw [Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦ hterm i j hj]
  simp_rw [Finset.prod_mul_distrib, prod_neg_one_zpow]
  rw [← zpow_natCast]; congr 1
  have hsum : (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j),
      ((d i : ℤ) - (d j : ℤ))) =
      ∑ r : Fin k, ((k : ℤ) - 1 - 2 * (r.val : ℤ)) * (d r : ℤ) := by
    rw [Finset.sum_congr rfl (fun (i : Fin k) _ ↦
      Finset.sum_sub_distrib (s := Finset.univ.filter (fun j : Fin k ↦ i < j))
        (f := fun j ↦ (d i : ℤ)) (g := fun j ↦ (d j : ℤ))), Finset.sum_sub_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hswap : (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j), (d j : ℤ)) =
        ∑ r : Fin k, (r.val : ℤ) * (d r : ℤ) := by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hcard : (Finset.univ.filter (fun i : Fin k ↦ i < r)).card = r.val := by
        rw [show Finset.univ.filter (fun i : Fin k ↦ i < r) = Finset.Iio r by ext z; simp,
          Fin.card_Iio]
      simp [← Finset.sum_filter, hcard]
    rw [hswap, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hcard : (Finset.univ.filter (fun j : Fin k ↦ r < j)).card = k - 1 - r.val := by
      rw [show Finset.univ.filter (fun j : Fin k ↦ r < j) = Finset.Ioi r by ext z; simp,
        Fin.card_Ioi]
    have hrle : r.val + 1 ≤ k := r.isLt
    rw [hcard, Nat.sub_sub, Nat.cast_sub (by omega : 1 + r.val ≤ k), Nat.cast_add,
      Nat.cast_one]; ring
  rw [hsum, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sum, Finset.mul_sum,
    ← prod_neg_one_zpow, ← prod_neg_one_zpow]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  have hexp : ((k : ℤ) - 1 - 2 * (r.val : ℤ)) * (d r : ℤ) +
      2 * (((r.val : ℤ) + 1) * (d r : ℤ)) = ((k : ℤ) + 1) * (d r : ℤ) := by ring
  rw [← hexp, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  have h2 : (-1 : ℂ) ^ (2 * (((r.val : ℤ) + 1) * (d r : ℤ))) = 1 := by
    rw [zpow_mul]; norm_num
  rw [h2, mul_one]

/-! ### Sections 3.4 & 3.6: $\mathrm{QH}^*_T(\mathrm{Gr}(k, n))$ QDE solution and $u \to 0$ limit -/

/-- Normalizing Gamma prefactor `\prod_{b, c} \Gamma(x_c/\epsilon - x_b/\epsilon + 1)^{-1}`
in the `Gr(k, n)` QDE solution (`Theorem 3.4`, line 682). -/
noncomputable def cohNormFactor (k : ℕ) (x : Fin k → ℂ) (ε : ℂ) : ℂ :=
  ∏ b : Fin k, ∏ c : Fin k, (Complex.Gamma (x c / ε - x b / ε + 1))⁻¹

theorem cohNormFactor_def (k : ℕ) (x : Fin k → ℂ) (ε : ℂ) :
    cohNormFactor k x ε = ∏ b : Fin k, ∏ c : Fin k, (Complex.Gamma (x c / ε - x b / ε + 1))⁻¹ := by
  simp [cohNormFactor]

/-- Multi-degree `d : Fin k → ℕ` summand of `\psi_\lambda(x, u, z)`
(`Theorem 3.4`). -/
noncomputable def cohSolGrTerm (k n : ℕ) (x : Fin k → ℂ) (ε : ℂ) (u : ℕ → ℂ)
    (lam : YoungDiagram) (d : Fin k → ℕ) : ℂ :=
  cohNormFactor k x ε *
    ((∏ b : Fin k, ∏ c : Fin k,
        Complex.Gamma ((x c / ε + (d c : ℂ)) - (x b / ε + (d b : ℂ)) + 1)) /
      ((∏ j : Fin k, ∏ l ∈ Finset.range n,
          Complex.Gamma (x j / ε + (d j : ℂ) - u l / ε + 1)) *
        ε ^ (n * ∑ j : Fin k, d j))) *
    evalFactSchur k lam (fun j ↦ x j + (d j : ℂ) * ε) u

/-- Degree-`N` coefficient of the formal power series part of `\psi_\lambda(x, u, z)`
(`Theorem 3.4`). -/
noncomputable def cohSolGrCoeff (k n : ℕ) (x : Fin k → ℂ) (ε : ℂ) (u : ℕ → ℂ)
    (lam : YoungDiagram) (N : ℕ) : ℂ :=
  ∑ d ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin k)) N,
    cohSolGrTerm k n x ε u lam d

/-- Formal power series part of the `Gr(k, n)` QDE solution `\psi_\lambda(x, u, z)`
(`Theorem 3.4`). -/
noncomputable def cohSolGrSeries (k n : ℕ) (x : Fin k → ℂ) (ε : ℂ) (u : ℕ → ℂ)
    (lam : YoungDiagram) : PowerSeries ℂ :=
  PowerSeries.mk fun N ↦ cohSolGrCoeff k n x ε u lam N

@[simp] theorem coeff_cohSolGrSeries (k n : ℕ) (x : Fin k → ℂ) (ε : ℂ) (u : ℕ → ℂ)
    (lam : YoungDiagram) (N : ℕ) :
    PowerSeries.coeff N (cohSolGrSeries k n x ε u lam) = cohSolGrCoeff k n x ε u lam N :=
  PowerSeries.coeff_mk N _

/-- Satake determinant matrix `[\psi^{1n}_{\lambda_i + k - 1 - i}(x_j, u, (-1)^{k-1} z)]`
(`Theorem 3.4`, eq. `(\ref{ceqinitialdet})`). -/
noncomputable def cohSatakeMat (k n : ℕ) (x : Fin k → ℂ) (ε : ℂ) (u : ℕ → ℂ)
    (lam : YoungDiagram) : Matrix (Fin k) (Fin k) (PowerSeries ℂ) :=
  Matrix.of fun i j ↦
    PowerSeries.rescale ((-1 : ℂ) ^ (k - 1))
      (cohSolP1Series n (x j) ε u (lam.rowLen i.val + k - 1 - i.val))

@[simp] theorem cohSatakeMat_apply (k n : ℕ) (x : Fin k → ℂ) (ε : ℂ) (u : ℕ → ℂ)
    (lam : YoungDiagram) (i j : Fin k) :
    cohSatakeMat k n x ε u lam i j =
      PowerSeries.rescale ((-1 : ℂ) ^ (k - 1))
        (cohSolP1Series n (x j) ε u (lam.rowLen i.val + k - 1 - i.val)) := (rfl)

private theorem evalFactSchur_diagOne (p : ℕ) (y : ℂ) (u : ℕ → ℂ) :
    evalFactSchur 1 (diagOne p) (fun _ ↦ y) u = cohFallingFact y u p := by
  rw [evalFactSchur_one, rowLen_diagOne_zero]

private lemma matrix_det_apply {n : ℕ} {R : Type*} [CommRing R] (f : Fin n → Fin n → R) :
    (Matrix.of f).det =
      ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, f (σ i) i := by
  rw [Matrix.det_apply]; rfl

private lemma neg_one_pow_satake_cancel (k : ℕ) (d : Fin k → ℕ) :
    (-1 : ℂ) ^ ((k - 1) * ∑ j : Fin k, d j) * (-1 : ℂ) ^ ((k + 1) * ∑ j : Fin k, d j) = 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [← pow_add, ← add_mul, show (k - 1) + (k + 1) = 2 * k by omega, mul_assoc, pow_mul]; simp

private lemma vandermondeDesc_shift_eq (k : ℕ) (x : Fin k → ℂ) (d : Fin k → ℕ) {ε : ℂ}
    (hε : ε ≠ 0) (hreg : ∀ i j : Fin k, i ≠ j → ∀ m : ℤ, (x i - x j) / ε + (m : ℂ) ≠ 0) :
    vandermondeDesc k (fun j ↦ x j + (d j : ℂ) * ε) =
      (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j),
        (((x i / ε + (d i : ℂ)) - (x j / ε + (d j : ℂ))) / (x i / ε - x j / ε))) *
        vandermondeDesc k x := by
  rw [vandermondeDesc_eq_sign_mul_det_vandermonde, vandermondeDesc_eq_sign_mul_det_vandermonde,
    Matrix.det_vandermonde, Matrix.det_vandermonde]
  have hioi : ∀ i : Fin k, Finset.Ioi i = Finset.univ.filter (fun j : Fin k ↦ i < j) := fun i ↦ by
    ext j; simp
  simp_rw [hioi]; rw [mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.mem_filter.mp hj).2.ne
  have hx0 : x i / ε - x j / ε ≠ 0 := by simpa [sub_div] using hreg i j hij 0
  have hsub : x j - x i = (x i / ε - x j / ε) * (-ε) := by field_simp [hε]; ring
  have hnum : (x j + (d j : ℂ) * ε) - (x i + (d i : ℂ) * ε) =
      ((x i / ε + (d i : ℂ)) - (x j / ε + (d j : ℂ))) * (-ε) := by field_simp [hε]; ring
  rw [hsub, hnum, ← mul_assoc, div_mul_cancel₀ _ hx0]

/-- **Division-free Satake determinant identity (`Theorem 3.4`)**: relates
the Satake determinant of `\mathbb{P}^{n-1}` solutions to `cohSolGrSeries` for all
`x : Fin k → ℂ`. -/
theorem cohSatakeMat_det_eq (k n : ℕ) (x : Fin k → ℂ) (ε : ℂ) (u : ℕ → ℂ)
    (lam : YoungDiagram) (hε : ε ≠ 0)
    (hreg : ∀ i j : Fin k, i ≠ j → ∀ m : ℤ, (x i - x j) / ε + (m : ℂ) ≠ 0) :
    (cohSatakeMat k n x ε u lam).det =
      vandermondeDesc k x • cohSolGrSeries k n x ε u lam := by
  ext N
  rw [PowerSeries.coeff_smul, coeff_cohSolGrSeries, smul_eq_mul, cohSolGrCoeff, Finset.mul_sum,
    cohSatakeMat, matrix_det_apply, map_sum]
  have hperm : ∀ σ : Equiv.Perm (Fin k),
      (PowerSeries.coeff N) ((Equiv.Perm.sign σ : ℤ) •
        ∏ j : Fin k, PowerSeries.rescale ((-1 : ℂ) ^ (k - 1))
          (cohSolP1Series n (x j) ε u (lam.rowLen (σ j).val + k - 1 - (σ j).val))) =
      ∑ d ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin k)) N,
        (Equiv.Perm.sign σ : ℂ) *
          (((-1 : ℂ) ^ ((k - 1) * ∑ j : Fin k, d j) *
            ((∏ j : Fin k, ∏ l ∈ Finset.range n,
                Complex.Gamma (x j / ε + (d j : ℂ) - u l / ε + 1)) *
              ε ^ (n * ∑ j : Fin k, d j))⁻¹) *
            ∏ j : Fin k, cohFallingFact (x j + (d j : ℂ) * ε) u
              (lam.rowLen (σ j).val + k - 1 - (σ j).val)) := by
    intro σ
    rw [← Int.cast_smul_eq_zsmul ℂ, PowerSeries.coeff_smul, smul_eq_mul,
      PowerSeries.coeff_prod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    congr 1
    simp only [PowerSeries.coeff_rescale, coeff_cohSolP1Series,
      cohSolP1Coeff_def, evalFactSchur_diagOne, div_eq_mul_inv]
    have hpow1 : (∏ j : Fin k, ((-1 : ℂ) ^ (k - 1)) ^ d j) =
        (-1 : ℂ) ^ ((k - 1) * ∑ j : Fin k, d j) := by rw [Finset.prod_pow_eq_pow_sum, ← pow_mul]
    have hpow2 : (∏ j : Fin k, ε ^ (n * d j)) = ε ^ (n * ∑ j : Fin k, d j) := by
      simp_rw [pow_mul]; rw [Finset.prod_pow_eq_pow_sum, ← pow_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hpow1, Finset.prod_inv_distrib,
      Finset.prod_mul_distrib, mul_inv, hpow2]; ring
  simp_rw [hperm]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp_rw [mul_left_comm (Equiv.Perm.sign _ : ℂ)]; rw [← Finset.mul_sum]
  have hdet : (∑ σ : Equiv.Perm (Fin k),
      (Equiv.Perm.sign σ : ℂ) * ∏ j : Fin k, cohFallingFact (x j + (d j : ℂ) * ε) u
        (lam.rowLen (σ j).val + k - 1 - (σ j).val)) =
      (factAlternantMat k (fun j ↦ x j + (d j : ℂ) * ε) u lam).det := by
    rw [Matrix.det_apply]
    refine (Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin k))) _ _ fun σ ↦ ?_).symm
    simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, Units.smul_def,
      ← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul, factAlternantMat_apply]
    congr 1; exact Fintype.prod_equiv σ _ _ fun i ↦ by simp
  rw [hdet, ← evalFactSchur_mul_vandermondeDesc, vandermondeDesc_shift_eq k x d hε hreg]
  have hdouble : (-1 : ℂ) ^ ((k - 1) * ∑ j : Fin k, d j) *
      (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j),
        (((x i / ε + (d i : ℂ)) - (x j / ε + (d j : ℂ))) / (x i / ε - x j / ε))) =
      cohNormFactor k x ε *
        ∏ b : Fin k, ∏ c : Fin k,
          Complex.Gamma ((x c / ε + (d c : ℂ)) - (x b / ε + (d b : ℂ)) + 1) := by
    have hg := gamma_double_prod_ratio k x d hreg
    simp only [cohNormFactor, div_eq_mul_inv, Finset.prod_mul_distrib] at hg ⊢
    conv_rhs => rw [mul_comm, hg]
    have hb2 : (-1 : ℂ) ^ ((k + 1) * ∑ j : Fin k, d j) *
        (-1 : ℂ) ^ ((k + 1) * ∑ j : Fin k, d j) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; simp
    have heq_sign : (-1 : ℂ) ^ ((k - 1) * ∑ j : Fin k, d j) =
        (-1 : ℂ) ^ ((k + 1) * ∑ j : Fin k, d j) := by
      linear_combination (-1 : ℂ) ^ ((k + 1) * ∑ j : Fin k, d j) *
        neg_one_pow_satake_cancel k d - (-1 : ℂ) ^ ((k - 1) * ∑ j : Fin k, d j) * hb2
    rw [heq_sign]
  dsimp only [cohSolGrTerm, div_eq_mul_inv]
  linear_combination
    (((∏ j : Fin k, ∏ l ∈ Finset.range n,
          Complex.Gamma (x j / ε + (d j : ℂ) - u l / ε + 1)) *
        ε ^ (n * ∑ j : Fin k, d j))⁻¹ *
      evalFactSchur k lam (fun j ↦ x j + (d j : ℂ) * ε) u * vandermondeDesc k x) * hdouble

/-- **Theorem 3.4**: for injective `x : Fin k → ℂ`, `\psi_\lambda(x, u, z)`
equals the Satake determinant divided by `\prod_{i < j} (x_i - x_j)`. -/
theorem cohSatakeDet_eq_cohSolGr (k n : ℕ) {x : Fin k → ℂ} (hx : Function.Injective x)
    (ε : ℂ) (u : ℕ → ℂ) (lam : YoungDiagram) (hε : ε ≠ 0)
    (hreg : ∀ i j : Fin k, i ≠ j → ∀ m : ℤ, (x i - x j) / ε + (m : ℂ) ≠ 0) :
    (vandermondeDesc k x)⁻¹ • (cohSatakeMat k n x ε u lam).det =
      cohSolGrSeries k n x ε u lam := by
  rw [cohSatakeMat_det_eq k n x ε u lam hε hreg, smul_smul,
    inv_mul_cancel₀ (vandermondeDesc_ne_zero_of_injective hx), one_smul]

/-- Quantum multiplication operator `M^C(z)` acting on power-series-valued classes
`BoxDiagram k (n - k) → PowerSeries ℂ` (`z` acts as `PowerSeries.X`). -/
noncomputable def mcOperatorSeries (k n : ℕ) (hk : k ≤ n) (u : ℕ → ℂ)
    (ψ : BoxDiagram k (n - k) → PowerSeries ℂ) (μ : BoxDiagram k (n - k)) : PowerSeries ℂ :=
  (∑ lam ∈ addBoxShapes k (n - k) μ, ψ lam) +
    (∑ i : Fin k, u (subsetEmb hk μ i).val) • ψ μ +
    PowerSeries.X * ∑ ν ∈ rimRemoveShapes k (n - k) μ, ψ ν

private lemma eulerTwistDeriv_sum {ι : Type*} (s : Finset ι) (x ε : ℂ)
    (F : ι → PowerSeries ℂ) :
    eulerTwistDeriv x ε (∑ i ∈ s, F i) = ∑ i ∈ s, eulerTwistDeriv x ε (F i) := by
  ext d; simp [coeff_eulerTwistDeriv, Finset.mul_sum]

private lemma eulerTwistDeriv_prod {k : ℕ} (x : Fin k → ℂ) (ε : ℂ) (F : Fin k → PowerSeries ℂ) :
    eulerTwistDeriv (∑ j : Fin k, x j) ε (∏ j : Fin k, F j) =
      ∑ j₀ : Fin k, (eulerTwistDeriv (x j₀) ε (F j₀) * ∏ j ∈ Finset.univ.erase j₀, F j) := by
  ext N
  rw [coeff_eulerTwistDeriv, PowerSeries.coeff_prod, Finset.mul_sum, map_sum]
  have hterm : ∀ d ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin k)) N,
      ((∑ j : Fin k, x j) + (N : ℂ) * ε) * (∏ j : Fin k, PowerSeries.coeff (d j) (F j)) =
      ∑ j₀ : Fin k,
        ((x j₀ + (d j₀ : ℂ) * ε) * PowerSeries.coeff (d j₀) (F j₀) *
          ∏ j ∈ Finset.univ.erase j₀, PowerSeries.coeff (d j) (F j)) := by
    intro d hd
    have hsum : (∑ j : Fin k, d j) = N := (Finset.mem_finsuppAntidiag.mp hd).1
    have hlin : (∑ j : Fin k, x j) + (N : ℂ) * ε = ∑ j : Fin k, (x j + (d j : ℂ) * ε) := by
      rw [← hsum, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    rw [hlin, Finset.sum_mul]; refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
  rw [PowerSeries.coeff_mul]; symm
  simp_rw [coeff_eulerTwistDeriv, PowerSeries.coeff_prod, Finset.mul_sum]
  rw [← Finset.sum_sigma (s := Finset.antidiagonal N)
    (t := fun p ↦ (Finset.univ.erase j₀).finsuppAntidiag p.2)
    (f := fun p : Σ _ : ℕ × ℕ, (Fin k →₀ ℕ) ↦
      (x j₀ + (p.1.1 : ℂ) * ε) * PowerSeries.coeff p.1.1 (F j₀) *
        ∏ z ∈ Finset.univ.erase j₀, PowerSeries.coeff (p.2 z) (F z))]
  refine Finset.sum_bij (fun p _ ↦ p.2 + Finsupp.single j₀ p.1.1)
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun d hd ↦ ?_) (fun p hp ↦ ?_)
  · simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_finsuppAntidiag] at hp ⊢
    refine ⟨?_, Finset.subset_univ _⟩
    have hj0 : p.2 j₀ = 0 := Finsupp.notMem_support_iff.mp fun h ↦
      (Finset.mem_erase.mp (hp.2.2 h)).1 rfl
    change ∑ z : Fin k, (p.2 + Finsupp.single j₀ p.1.1) z = N
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, hj0, zero_add]
    have hrest : ∑ z ∈ Finset.univ.erase j₀, (p.2 z + (Finsupp.single j₀ p.1.1) z) =
        ∑ z ∈ Finset.univ.erase j₀, p.2 z :=
      Finset.sum_congr rfl fun z hz ↦ by simp [Finset.ne_of_mem_erase hz]
    rw [hrest]; change p.1.1 + (Finset.univ.erase j₀).sum p.2 = N; rw [hp.2.1]; exact hp.1
  · simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_finsuppAntidiag] at hp₁ hp₂
    have hj1 : p₁.2 j₀ = 0 := Finsupp.notMem_support_iff.mp fun h0 ↦
      (Finset.mem_erase.mp (hp₁.2.2 h0)).1 rfl
    have hj2 : p₂.2 j₀ = 0 := Finsupp.notMem_support_iff.mp fun h0 ↦
      (Finset.mem_erase.mp (hp₂.2.2 h0)).1 rfl
    have ha1 : p₁.1.1 = p₂.1.1 := by simpa [hj1, hj2] using DFunLike.congr_fun h j₀
    have hf : p₁.2 = p₂.2 := by
      ext y; by_cases hy : y = j₀
      · subst hy; rw [hj1, hj2]
      · simpa [Finsupp.single_apply, hy] using DFunLike.congr_fun h y
    exact Sigma.ext (Prod.ext ha1 (by omega)) (heq_of_eq hf)
  · simp only [Finset.mem_finsuppAntidiag] at hd
    refine ⟨⟨(d j₀, ∑ z ∈ Finset.univ.erase j₀, d z), d.erase j₀⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_finsuppAntidiag]
      refine ⟨?_, Finset.sum_congr rfl fun z hz ↦ Finsupp.erase_ne (Finset.mem_erase.mp hz).1,
        fun z hz ↦ ?_⟩
      · have hd1 : ∑ z : Fin k, d z = N := hd.1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at hd1; exact hd1
      · rw [Finsupp.mem_support_iff, Finsupp.erase_apply] at hz
        split_ifs at hz with hzj
        · exact absurd rfl hz
        · exact Finset.mem_erase.mpr ⟨hzj, Finset.mem_univ z⟩
    · ext y; by_cases hy : y = j₀ <;> simp [hy]
  · simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_finsuppAntidiag] at hp
    have hj0 : p.2 j₀ = 0 := Finsupp.notMem_support_iff.mp fun h0 ↦
      (Finset.mem_erase.mp (hp.2.2 h0)).1 rfl
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, hj0, zero_add]
    congr 1; exact Finset.prod_congr rfl fun z hz ↦ by simp [Finset.ne_of_mem_erase hz]

private noncomputable def rowMat {k : ℕ} (p : Fin k → ℕ) (n : ℕ) (x : Fin k → ℂ) (ε : ℂ)
    (u : ℕ → ℂ) : Matrix (Fin k) (Fin k) (PowerSeries ℂ) :=
  Matrix.of fun i j ↦
    PowerSeries.rescale ((-1 : ℂ) ^ (k - 1)) (cohSolP1Series n (x j) ε u (p i))

@[simp] private lemma rowMat_apply {k : ℕ} (p : Fin k → ℕ) (n : ℕ) (x : Fin k → ℂ) (ε : ℂ)
    (u : ℕ → ℂ) (i j : Fin k) :
    rowMat p n x ε u i j =
      PowerSeries.rescale ((-1 : ℂ) ^ (k - 1)) (cohSolP1Series n (x j) ε u (p i)) := (rfl)

private lemma rowMat_updateRow {k : ℕ} (p : Fin k → ℕ) (n : ℕ) (x : Fin k → ℂ) (ε : ℂ)
    (u : ℕ → ℂ) (i : Fin k) (a : ℕ) :
    (rowMat p n x ε u).updateRow i (fun j' ↦ rowMat (Function.update p i a) n x ε u i j') =
      rowMat (Function.update p i a) n x ε u := by
  ext i' j'; by_cases hi' : i' = i <;> simp [hi', rowMat_apply]

private lemma eulerTwistDeriv_rowMat_det {k n : ℕ} (p : Fin k → ℕ) (hp : ∀ i : Fin k, p i < n)
    {r : Fin k → ℕ} (hr : ∀ j : Fin k, r j < n) {ε : ℂ} (hε : ε ≠ 0) (u : ℕ → ℂ)
    (hreg : ∀ j : Fin k, ∀ d : ℕ, 1 ≤ d → ∀ l ∈ Finset.range n,
      u (r j) / ε + (d : ℂ) - u l / ε ≠ 0) :
    eulerTwistDeriv (∑ j : Fin k, u (r j)) ε (rowMat p n (fun j ↦ u (r j)) ε u).det =
      ∑ i : Fin k,
        if p i < n - 1 then
          (rowMat (Function.update p i (p i + 1)) n (fun j ↦ u (r j)) ε u).det +
            u (p i) • (rowMat p n (fun j ↦ u (r j)) ε u).det
        else
          u (n - 1) • (rowMat p n (fun j ↦ u (r j)) ε u).det +
            ((-1 : ℂ) ^ (k - 1) • PowerSeries.X) *
              (rowMat (Function.update p i 0) n (fun j ↦ u (r j)) ε u).det := by
  let x : Fin k → ℂ := fun j ↦ u (r j)
  let M := rowMat p n x ε u
  change eulerTwistDeriv (∑ j : Fin k, x j) ε M.det = _
  conv_lhs => rw [Matrix.det_apply, eulerTwistDeriv_sum]
  have hperm : ∀ σ : Equiv.Perm (Fin k),
      eulerTwistDeriv (∑ j : Fin k, x j) ε (Equiv.Perm.sign σ • ∏ j : Fin k, M (σ j) j) =
      Equiv.Perm.sign σ • ∑ i : Fin k,
        (eulerTwistDeriv (x (σ.symm i)) ε (M i (σ.symm i)) *
          ∏ j ∈ Finset.univ.erase (σ.symm i), M (σ j) j) := by
    intro σ; rw [Units.smul_def, Units.smul_def]
    have h1 : eulerTwistDeriv (∑ j : Fin k, x j) ε
        (((Equiv.Perm.sign σ : ℤ)) • ∏ j : Fin k, M (σ j) j) =
      ((Equiv.Perm.sign σ : ℤ)) • ∑ j₀ : Fin k,
        (eulerTwistDeriv (x j₀) ε (M (σ j₀) j₀) * ∏ j ∈ Finset.univ.erase j₀, M (σ j) j) := by
      ext N
      simp only [← Int.cast_smul_eq_zsmul ℂ, PowerSeries.coeff_smul, coeff_eulerTwistDeriv,
        smul_eq_mul]
      rw [mul_left_comm, ← coeff_eulerTwistDeriv, eulerTwistDeriv_prod]
    rw [h1]; exact congrArg ((Equiv.Perm.sign σ : ℤ) • ·)
      (Fintype.sum_equiv σ _ _ fun j₀ ↦ by simp)
  have hrow :
      (∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • ∑ i : Fin k,
        (eulerTwistDeriv (x (σ.symm i)) ε (M i (σ.symm i)) *
          ∏ j ∈ Finset.univ.erase (σ.symm i), M (σ j) j)) =
      ∑ i : Fin k, (M.updateRow i (fun j' ↦ eulerTwistDeriv (x j') ε (M i j'))).det := by
    simp_rw [Finset.smul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.det_apply]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    refine congrArg (Equiv.Perm.sign σ • ·) ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (σ.symm i)),
      show (M.updateRow i (fun j' ↦ eulerTwistDeriv (x j') ε (M i j')))
        (σ (σ.symm i)) (σ.symm i) = eulerTwistDeriv (x (σ.symm i)) ε (M i (σ.symm i)) by
        rw [Equiv.apply_symm_apply, Matrix.updateRow_self]]
    refine congrArg (eulerTwistDeriv (x (σ.symm i)) ε (M i (σ.symm i)) * ·) ?_
    exact Finset.prod_congr rfl fun j hj ↦ congrArg (fun r ↦ r j) (Matrix.updateRow_ne
      fun h ↦ (Finset.mem_erase.mp hj).1 (σ.injective (h.trans (σ.apply_symm_apply i).symm))).symm
  conv_lhs => rw [Finset.sum_congr rfl fun σ _ ↦ hperm σ, hrow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hresc : ∀ (a : ℂ) (F : PowerSeries ℂ) j',
      eulerTwistDeriv (x j') ε (PowerSeries.rescale a F) =
        PowerSeries.rescale a (eulerTwistDeriv (x j') ε F) := fun a F j' ↦ by
    ext d; simp [PowerSeries.coeff_rescale]; ring
  have hresc_smul : ∀ (a c : ℂ) (F : PowerSeries ℂ),
      PowerSeries.rescale a (c • F) = c • PowerSeries.rescale a F := fun a c F ↦ by
    ext d; simp [PowerSeries.coeff_rescale]; ring
  have hresc_X : ∀ (a : ℂ),
      PowerSeries.rescale a (PowerSeries.X : PowerSeries ℂ) = a • PowerSeries.X := fun a ↦ by
    ext d; rw [PowerSeries.coeff_rescale, PowerSeries.coeff_smul, PowerSeries.coeff_X]
    rcases d with _ | _ | d <;> simp
  have hC_smul : ∀ (c : ℂ) (F : PowerSeries ℂ), PowerSeries.C c * F = c • F := fun c F ↦ by
    rw [Algebra.smul_def]; rfl
  have hM_self : M.updateRow i (fun j' ↦ M i j') = M := by
    ext i' j'; by_cases hi' : i' = i <;> simp [hi']
  have hrow_i : ∀ j' : Fin k,
      eulerTwistDeriv (x j') ε (M i j') =
      if p i < n - 1 then
        (rowMat (Function.update p i (p i + 1)) n x ε u) i j' + u (p i) • M i j'
      else
        u (n - 1) • M i j' + ((-1 : ℂ) ^ (k - 1) • PowerSeries.X) *
          (rowMat (Function.update p i 0) n x ε u) i j' := by
    intro j'
    simp only [M, rowMat_apply, hresc]
    rw [cohSolP1_solves_qde (hp i) (hr j') hε u (hreg j'), mcOperatorP1Series_def]
    split_ifs with hlt heq
    · simp [Function.update_self, map_add, hresc_smul, x]
    · simp [Function.update_self, map_add, hresc_smul, hresc_X, heq, x]
    · have := hp i; omega
  split_ifs with hlt
  · have hfun : (fun j' ↦ eulerTwistDeriv (x j') ε (M i j')) =
        (fun j' ↦ rowMat (Function.update p i (p i + 1)) n x ε u i j') +
          PowerSeries.C (u (p i)) • (fun j' ↦ M i j') := by
      ext j'; simp [hrow_i j', hlt, Algebra.smul_def]
    rw [hfun, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, hC_smul,
      rowMat_updateRow, hM_self]
  · have hfun : (fun j' ↦ eulerTwistDeriv (x j') ε (M i j')) =
        PowerSeries.C (u (n - 1)) • (fun j' ↦ M i j') +
          (((-1 : ℂ) ^ (k - 1) • PowerSeries.X) : PowerSeries ℂ) •
            (fun j' ↦ rowMat (Function.update p i 0) n x ε u i j') := by
      ext j'; simp [hrow_i j', hlt, Algebra.smul_def]
    rw [hfun, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul,
      hC_smul, hM_self, rowMat_updateRow]

private lemma antitone_addRow {k m : ℕ} (lam : BoxDiagram k m) (i : Fin k)
    (h2 : 0 < i.val → lam.1.rowLen i.val < lam.1.rowLen (i.val - 1)) :
    Antitone (fun j : Fin k ↦ lam.1.rowLen j.val + if j = i then 1 else 0) := by
  intro a b hab; dsimp only
  by_cases ha : a = i <;> by_cases hb : b = i
  · simp [ha, hb]
  · subst ha; simp only [hb,
    ↓reduceIte]; exact (lam.1.rowLen_anti a.val b.val hab).trans (Nat.le_succ _)
  · subst hb; have : a.val < b.val := lt_of_le_of_ne hab fun h ↦ ha (Fin.ext h)
    have := lam.1.rowLen_anti a.val (b.val - 1) (by omega); have := h2 (by omega)
    simp only [ha, ↓reduceIte, add_zero]; omega
  · simp only [ha, hb, ↓reduceIte, add_zero]; exact lam.1.rowLen_anti a.val b.val hab

private def boxDiagramAddRow {k m : ℕ} (lam : BoxDiagram k m) (i : Fin k)
    (h1 : i.val = 0 → lam.1.rowLen 0 < m)
    (h2 : 0 < i.val → lam.1.rowLen i.val < lam.1.rowLen (i.val - 1)) :
    BoxDiagram k m :=
  ⟨YoungDiagram.ofRowLensFin
      (fun j : Fin k ↦ lam.1.rowLen j.val + if j = i then 1 else 0) (antitone_addRow lam i h2),
    fitsInBox_iff.mpr ⟨YoungDiagram.colLen_zero_ofRowLensFin_le _ _, by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact (YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ le_rfl).trans_le (Nat.zero_le m)
      · rw [YoungDiagram.rowLen_ofRowLensFin _ (antitone_addRow lam i h2) ⟨0, hk⟩]
        dsimp only; split_ifs with hi0
        · have hlt := h1 (congrArg Fin.val hi0.symm); omega
        · exact lam.rowLen_le 0⟩⟩

private lemma boxDiagramAddRow_mem {k m : ℕ} (lam : BoxDiagram k m) (i : Fin k)
    (h1 : i.val = 0 → lam.1.rowLen 0 < m)
    (h2 : 0 < i.val → lam.1.rowLen i.val < lam.1.rowLen (i.val - 1)) :
    boxDiagramAddRow lam i h1 h2 ∈ addBoxShapes k m lam := by
  rw [mem_addBoxShapes_iff]
  refine ⟨YoungDiagram.le_of_forall_rowLen_le fun r ↦ ?_, ?_⟩
  · by_cases hr : r < k
    · change lam.1.rowLen r ≤ (YoungDiagram.ofRowLensFin _ (antitone_addRow lam i h2)).rowLen r
      rw [YoungDiagram.rowLen_ofRowLensFin _ (antitone_addRow lam i h2) ⟨r, hr⟩]; dsimp only; omega
    · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (lam.colLen_zero_le.trans (Nat.not_lt.mp hr))]
      exact Nat.zero_le _
  · change (YoungDiagram.ofRowLensFin _ (antitone_addRow lam i h2)).card = lam.1.card + 1
    rw [YoungDiagram.card_ofRowLensFin,
      YoungDiagram.card_eq_sum_range_rowLen lam.1 lam.colLen_zero_le,
      ← Fin.sum_univ_eq_sum_range (fun r ↦ lam.1.rowLen r) k, Finset.sum_add_distrib,
      Finset.sum_ite_eq']; simp

private lemma exists_unique_row_of_mem_addBoxShapes {k m : ℕ} {lam μ : BoxDiagram k m}
    (hμ : μ ∈ addBoxShapes k m lam) :
    ∃! i : Fin k, ∃ (h1 : i.val = 0 → lam.1.rowLen 0 < m)
      (h2 : 0 < i.val → lam.1.rowLen i.val < lam.1.rowLen (i.val - 1)),
      μ = boxDiagramAddRow lam i h1 h2 := by
  obtain ⟨hle, hcard⟩ := mem_addBoxShapes_iff.mp hμ
  rw [YoungDiagram.card_eq_sum_range_rowLen μ.1 μ.colLen_zero_le,
    YoungDiagram.card_eq_sum_range_rowLen lam.1 lam.colLen_zero_le,
    ← Fin.sum_univ_eq_sum_range (fun r ↦ μ.1.rowLen r) k,
    ← Fin.sum_univ_eq_sum_range (fun r ↦ lam.1.rowLen r) k] at hcard
  have hex : ∃ i : Fin k, lam.1.rowLen i.val < μ.1.rowLen i.val := by
    by_contra hall; push Not at hall
    have hle_sum : ∑ j : Fin k, μ.1.rowLen j.val ≤ ∑ j : Fin k, lam.1.rowLen j.val :=
      Finset.sum_le_sum fun j _ ↦ hall j
    omega
  rcases hex with ⟨i, _hi⟩
  have heq_other : ∀ j : Fin k, j ≠ i → μ.1.rowLen j.val = lam.1.rowLen j.val := by
    intro j hj
    have h1 := YoungDiagram.rowLen_le_of_le hle j.val
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)] at hcard
    have hrest2 : ∑ r ∈ (Finset.univ.erase i).erase j, lam.1.rowLen r.val ≤
        ∑ r ∈ (Finset.univ.erase i).erase j, μ.1.rowLen r.val :=
      Finset.sum_le_sum fun r _ ↦ YoungDiagram.rowLen_le_of_le hle r.val
    omega
  have hi_eq : μ.1.rowLen i.val = lam.1.rowLen i.val + 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hcard
    have hsum_eq : ∑ r ∈ Finset.univ.erase i, μ.1.rowLen r.val =
        ∑ r ∈ Finset.univ.erase i, lam.1.rowLen r.val :=
      Finset.sum_congr rfl fun r hr ↦ heq_other r (Finset.ne_of_mem_erase hr)
    omega
  have h1 : i.val = 0 → lam.1.rowLen 0 < m := fun h0 ↦ by
    have hle0 := μ.rowLen_le 0; rw [← h0, hi_eq, h0] at hle0; omega
  have h2 : 0 < i.val → lam.1.rowLen i.val < lam.1.rowLen (i.val - 1) := fun hpos ↦ by
    have hprev : μ.1.rowLen (i.val - 1) = lam.1.rowLen (i.val - 1) :=
      heq_other ⟨i.val - 1, by omega⟩ (Fin.ne_of_val_ne (by dsimp only; omega))
    have hanti := μ.1.rowLen_anti (i.val - 1) i.val (by omega); omega
  refine ⟨i, ⟨h1, h2, Subtype.ext (YoungDiagram.rowLen_injective (funext fun r ↦ ?_))⟩, ?_⟩
  · by_cases hr : r < k
    · change μ.1.rowLen r = (YoungDiagram.ofRowLensFin _ (antitone_addRow lam i h2)).rowLen r
      rw [YoungDiagram.rowLen_ofRowLensFin _ (antitone_addRow lam i h2) ⟨r, hr⟩]
      by_cases hri : (⟨r, hr⟩ : Fin k) = i
      · subst hri; simp [hi_eq]
      · simp [hri, heq_other ⟨r, hr⟩ hri]
    · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (μ.colLen_zero_le.trans (Nat.not_lt.mp hr))]
      exact (YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hr)).symm
  · rintro j ⟨_, h2', rfl⟩; by_contra hji
    have h := heq_other j hji
    change (YoungDiagram.ofRowLensFin _ (antitone_addRow lam j h2')).rowLen j.val =
      lam.1.rowLen j.val at h
    rw [YoungDiagram.rowLen_ofRowLensFin _ (antitone_addRow lam j h2') j] at h; simp at h

private lemma antitone_rimRemove {k m : ℕ} (lam : BoxDiagram k m) :
    Antitone (fun j : Fin k ↦ if j.val + 1 < k then lam.1.rowLen (j.val + 1) - 1 else 0) := by
  intro a b hab; dsimp only
  by_cases ha : a.val + 1 < k <;> by_cases hb : b.val + 1 < k
  · simp only [ha, hb, ↓reduceIte]
    exact Nat.sub_le_sub_right (lam.1.rowLen_anti _ _ (by omega)) 1
  · simp only [ha, hb, ↓reduceIte]; exact Nat.zero_le _
  · omega
  · simp only [ha, hb, ↓reduceIte]; exact le_rfl

private def boxDiagramRimRemove {k m : ℕ} (lam : BoxDiagram k m) : BoxDiagram k m :=
  ⟨YoungDiagram.ofRowLensFin
      (fun j : Fin k ↦ if j.val + 1 < k then lam.1.rowLen (j.val + 1) - 1 else 0)
      (antitone_rimRemove lam),
    fitsInBox_iff.mpr ⟨YoungDiagram.colLen_zero_ofRowLensFin_le _ _, by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact (YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ le_rfl).trans_le (Nat.zero_le m)
      · rw [YoungDiagram.rowLen_ofRowLensFin _ (antitone_rimRemove lam) ⟨0, hk⟩]
        dsimp only; split_ifs with h1
        · exact (Nat.sub_le _ 1).trans
            ((lam.1.rowLen_anti 0 1 (Nat.zero_le 1)).trans (lam.rowLen_le 0))
        · exact Nat.zero_le _⟩⟩

private lemma sum_range_rowLen_split {k : ℕ} (hk1 : 1 ≤ k) (Y : YoungDiagram) :
    ∑ i ∈ Finset.range k, Y.rowLen i =
      Y.rowLen 0 + ∑ i ∈ Finset.range (k - 1), Y.rowLen (i + 1) := by
  rw [show Finset.range k =
    Finset.range ((k - 1) + 1) by congr 1; omega, Finset.sum_range_succ']; ring

private lemma rimRemoveShapes_eq_empty_of_lt {k n : ℕ} (hk1 : 1 ≤ k)
    (lam : BoxDiagram k (n - k)) (hlt : lam.1.rowLen 0 < n - k) :
    rimRemoveShapes k (n - k) lam = ∅ := by
  ext ν; simp only [mem_rimRemoveShapes_iff, Finset.notMem_empty, iff_false, not_and]
  intro hcard hbounds
  rw [YoungDiagram.card_eq_sum_range_rowLen ν.1 ν.colLen_zero_le,
    YoungDiagram.card_eq_sum_range_rowLen lam.1 lam.colLen_zero_le] at hcard
  have hsum_low : ∑ i ∈ Finset.range (k - 1), lam.1.rowLen (i + 1) ≤
      (∑ i ∈ Finset.range (k - 1), ν.1.rowLen i) + (k - 1) := by
    have hle : ∑ i ∈ Finset.range (k - 1), lam.1.rowLen (i + 1) ≤
        ∑ i ∈ Finset.range (k - 1), (ν.1.rowLen i + 1) :=
      Finset.sum_le_sum fun i hi ↦ by
        have := (hbounds i (by have := Finset.mem_range.mp hi; omega)).1; omega
    simpa [Finset.sum_add_distrib, Finset.sum_const] using hle
  have hsplit_ν : ∑ i ∈ Finset.range k, ν.1.rowLen i =
      (∑ i ∈ Finset.range (k - 1), ν.1.rowLen i) + ν.1.rowLen (k - 1) := by
    rw [show Finset.range k = Finset.range ((k - 1) + 1) by congr 1; omega, Finset.sum_range_succ]
  rw [sum_range_rowLen_split hk1 lam.1, hsplit_ν] at hcard; omega

private lemma rimRemoveShapes_eq_empty_of_last_zero {k n : ℕ} (hk2 : 2 ≤ k)
    (lam : BoxDiagram k (n - k)) (hlast : lam.1.rowLen (k - 1) = 0) :
    rimRemoveShapes k (n - k) lam = ∅ := by
  ext ν; simp only [mem_rimRemoveShapes_iff, Finset.notMem_empty, iff_false, not_and]
  intro hcard hbounds
  rw [YoungDiagram.card_eq_sum_range_rowLen ν.1 ν.colLen_zero_le,
    YoungDiagram.card_eq_sum_range_rowLen lam.1 lam.colLen_zero_le] at hcard
  have hsum_init : ∑ i ∈ Finset.range (k - 2), lam.1.rowLen (i + 1) ≤
      (∑ i ∈ Finset.range (k - 2), ν.1.rowLen i) + (k - 2) := by
    have hle : ∑ i ∈ Finset.range (k - 2), lam.1.rowLen (i + 1) ≤
        ∑ i ∈ Finset.range (k - 2), (ν.1.rowLen i + 1) :=
      Finset.sum_le_sum fun i hi ↦ by
        have := (hbounds i (by have := Finset.mem_range.mp hi; omega)).1; omega
    simpa [Finset.sum_add_distrib, Finset.sum_const] using hle
  have hrange1 : Finset.range (k - 1) = Finset.range ((k - 2) + 1) := by congr 1; omega
  have hsum_range : ∑ i ∈ Finset.range (k - 1), lam.1.rowLen (i + 1) ≤
      (∑ i ∈ Finset.range (k - 1), ν.1.rowLen i) + (k - 2) := by
    rw [hrange1, Finset.sum_range_succ, Finset.sum_range_succ,
      show (k - 2) + 1 = k - 1 by omega, hlast]; omega
  have hsplit_ν : ∑ i ∈ Finset.range k, ν.1.rowLen i =
      (∑ i ∈ Finset.range (k - 1), ν.1.rowLen i) + ν.1.rowLen (k - 1) := by
    rw [show Finset.range k = Finset.range ((k - 1) + 1) by congr 1; omega, Finset.sum_range_succ]
  rw [sum_range_rowLen_split (by omega : 1 ≤ k) lam.1, hsplit_ν] at hcard
  have hlast_ν : ν.1.rowLen (k - 1) = 0 := by have := (hbounds (k - 1) (by omega)).2; omega
  have hle0 := lam.rowLen_le 0; omega

private lemma rimRemoveShapes_eq_singleton {k n : ℕ} (hk : k ≤ n) (lam : BoxDiagram k (n - k))
    (h0 : lam.1.rowLen 0 = n - k) (hlast : k = 1 ∨ 1 ≤ lam.1.rowLen (k - 1)) :
    rimRemoveShapes k (n - k) lam = {boxDiagramRimRemove lam} := by
  have hk1 : 1 ≤ k := by
    rcases hlast with rfl | h
    · exact le_rfl
    · by_contra hk0; have hk_eq : k = 0 := by omega
      subst hk_eq; have :=
        YoungDiagram.rowLen_eq_zero_of_colLen_le lam.colLen_zero_le; simp at h; omega
  have hrange : Finset.range k = Finset.range ((k - 1) + 1) := by congr 1; omega
  ext ν; simp only [mem_rimRemoveShapes_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hcard, hbounds⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [YoungDiagram.card_eq_sum_range_rowLen ν.1 ν.colLen_zero_le,
      YoungDiagram.card_eq_sum_range_rowLen lam.1 lam.colLen_zero_le] at hcard
    have hlow : ∀ i < k - 1, lam.1.rowLen (i + 1) ≤ ν.1.rowLen i + 1 := fun i hi ↦ by
      have := (hbounds i (by omega)).1; omega
    have hsum_low : ∑ i ∈ Finset.range (k - 1), lam.1.rowLen (i + 1) ≤
        (∑ i ∈ Finset.range (k - 1), ν.1.rowLen i) + (k - 1) := by
      simpa [Finset.sum_add_distrib, Finset.sum_const] using
        Finset.sum_le_sum fun i hi ↦ hlow i (Finset.mem_range.mp hi)
    have hsplit_ν : ∑ i ∈ Finset.range k, ν.1.rowLen i =
        (∑ i ∈ Finset.range (k - 1), ν.1.rowLen i) + ν.1.rowLen (k - 1) := by
      rw [hrange, Finset.sum_range_succ]
    rw [sum_range_rowLen_split hk1 lam.1, hsplit_ν] at hcard
    have hlast_ν : ν.1.rowLen (k - 1) = 0 := by omega
    have heq_low : ∀ i ∈ Finset.range (k - 1), lam.1.rowLen (i + 1) = ν.1.rowLen i + 1 := by
      intro i hi; by_contra hne
      have hsum_lt := Finset.sum_lt_sum (fun j hj ↦ hlow j (Finset.mem_range.mp hj))
        ⟨i, hi, lt_of_le_of_ne (hlow i (Finset.mem_range.mp hi)) hne⟩
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        mul_one] at hsum_lt; omega
    refine Subtype.ext (YoungDiagram.rowLen_injective (funext fun r ↦ ?_))
    by_cases hr : r < k
    · change ν.1.rowLen r = (YoungDiagram.ofRowLensFin _ (antitone_rimRemove lam)).rowLen r
      rw [YoungDiagram.rowLen_ofRowLensFin _ (antitone_rimRemove lam) ⟨r, hr⟩]; dsimp only
      split_ifs with hlt
      · have heq := heq_low r (Finset.mem_range.mpr (by omega)); omega
      · have hr_eq : r = k - 1 := by omega
        subst hr_eq; exact hlast_ν
    · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (ν.colLen_zero_le.trans (Nat.not_lt.mp hr))]
      exact (YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hr)).symm
  · subst h; refine ⟨?_, fun i hi ↦ ?_⟩
    · rw [YoungDiagram.card_eq_sum_range_rowLen lam.1 lam.colLen_zero_le]
      change (YoungDiagram.ofRowLensFin _ (antitone_rimRemove lam)).card + (k + (n - k)) = _
      rw [YoungDiagram.card_ofRowLensFin, Fin.sum_univ_eq_sum_range
        (fun j ↦ if j + 1 < k then lam.1.rowLen (j + 1) - 1 else 0) k]
      have hsplit_rim : ∑ j ∈ Finset.range k,
          (if j + 1 < k then lam.1.rowLen (j + 1) - 1 else 0) =
          ∑ j ∈ Finset.range (k - 1), (lam.1.rowLen (j + 1) - 1) := by
        rw [hrange, Finset.sum_range_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
          add_zero]
        exact Finset.sum_congr rfl fun j hj ↦
          ite_eq_left_iff.mpr (fun h ↦ absurd (by have := Finset.mem_range.mp hj; omega) h)
      have hpos_all : ∀ j ∈ Finset.range (k - 1), 1 ≤ lam.1.rowLen (j + 1) := fun j hj ↦ by
        rcases hlast with rfl | hl
        · simp at hj
        · exact hl.trans (lam.1.rowLen_anti (j + 1) (k - 1)
            (by have := Finset.mem_range.mp hj; omega))
      have hsub_sum : ∑ j ∈ Finset.range (k - 1), (lam.1.rowLen (j + 1) - 1) + (k - 1) =
          ∑ j ∈ Finset.range (k - 1), lam.1.rowLen (j + 1) := by
        conv_lhs => rhs; rw [show k - 1 = ∑ _j ∈ Finset.range (k - 1), 1 by simp]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j hj ↦ by have := hpos_all j hj; omega
      rw [hsplit_rim, sum_range_rowLen_split hk1 lam.1]; omega
    · change lam.1.rowLen (i + 1) - 1 ≤
          (YoungDiagram.ofRowLensFin _ (antitone_rimRemove lam)).rowLen i ∧
        (YoungDiagram.ofRowLensFin _ (antitone_rimRemove lam)).rowLen i ≤ lam.1.rowLen i - 1
      rw [YoungDiagram.rowLen_ofRowLensFin _ (antitone_rimRemove lam) ⟨i, hi⟩]; dsimp only
      split_ifs with hlt
      · exact ⟨le_rfl, Nat.sub_le_sub_right (lam.1.rowLen_anti i (i + 1) (Nat.le_succ i)) 1⟩
      · have hi_eq : i = k - 1 := by omega
        subst hi_eq; rw [YoungDiagram.rowLen_eq_zero_of_colLen_le
          (lam.colLen_zero_le.trans (by omega))]; simp

/-- **Direct QDE verification for `Gr(k, n)`**: for `1 ≤ k ≤ n` and torus fixed points
`x_j = u_{r_j}` (`r_j < n`), the Satake determinant satisfies
`\mathrm{eulerTwistDeriv}_{\sum x_j, \epsilon}(\det \Psi) = M^C(z)(\det \Psi)`
directly from `Proposition 3.3` and `Proposition 3.1`.
-/
theorem cohSatakeMat_det_solves_qde {k n : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n)
    (lam : BoxDiagram k (n - k)) {r : Fin k → ℕ} (hr : ∀ j : Fin k, r j < n) {ε : ℂ}
    (hε : ε ≠ 0) (u : ℕ → ℂ)
    (hreg : ∀ j : Fin k, ∀ d : ℕ, 1 ≤ d → ∀ l ∈ Finset.range n,
      u (r j) / ε + (d : ℂ) - u l / ε ≠ 0) :
    eulerTwistDeriv (∑ j : Fin k, u (r j)) ε
        (cohSatakeMat k n (fun j ↦ u (r j)) ε u lam).det =
      mcOperatorSeries k n hk u
        (fun μ ↦ (cohSatakeMat k n (fun j ↦ u (r j)) ε u μ).det) lam := by
  let x : Fin k → ℂ := fun j ↦ u (r j)
  let p : Fin k → ℕ := fun i ↦ lam.1.rowLen i.val + k - 1 - i.val
  have hp_lt : ∀ i : Fin k, p i < n := fun i ↦ by
    have := i.isLt; have := lam.rowLen_le i.val; dsimp only [p]; omega
  have hmat_eq : ∀ μ : YoungDiagram,
      cohSatakeMat k n x ε u μ =
        rowMat (fun i : Fin k ↦ μ.rowLen i.val + k - 1 - i.val) n x ε u := fun _ ↦ rfl
  rw [hmat_eq lam.1, eulerTwistDeriv_rowMat_det p hp_lt hr hε u hreg]
  have hsplit_sum :
      (∑ i : Fin k, if p i < n - 1 then
          (rowMat (Function.update p i (p i + 1)) n x ε u).det + u (p i) • (rowMat p n x ε u).det
        else u (n - 1) • (rowMat p n x ε u).det + ((-1 : ℂ) ^ (k - 1) • PowerSeries.X) *
            (rowMat (Function.update p i 0) n x ε u).det) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ p i < n - 1),
        (rowMat (Function.update p i (p i + 1)) n x ε u).det) +
      (∑ i : Fin k, u (p i)) • (rowMat p n x ε u).det +
      ((-1 : ℂ) ^ (k - 1) • PowerSeries.X) *
        (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ ¬ p i < n - 1),
          (rowMat (Function.update p i 0) n x ε u).det) := by
    have hdiag_eq : ∀ i : Fin k, (if p i < n - 1 then
          (rowMat (Function.update p i (p i + 1)) n x ε u).det + u (p i) • (rowMat p n x ε u).det
        else u (n - 1) • (rowMat p n x ε u).det + ((-1 : ℂ) ^ (k - 1) • PowerSeries.X) *
            (rowMat (Function.update p i 0) n x ε u).det) =
        (if p i < n - 1 then (rowMat (Function.update p i (p i + 1)) n x ε u).det else 0) +
        u (p i) • (rowMat p n x ε u).det + (if ¬ p i < n - 1 then
          ((-1 : ℂ) ^ (k - 1) • PowerSeries.X) * (rowMat (Function.update p i 0) n x ε u).det
        else 0) := fun i ↦ by
      split_ifs with hlt
      · simp
      · have hpi_eq : p i = n - 1 := by have := hp_lt i; omega
        simp [hpi_eq]
    simp_rw [hdiag_eq, Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_filter,
      ← Finset.mul_sum]
  have hsub_emb : (∑ i : Fin k, u (subsetEmb hk lam i).val) = ∑ i : Fin k, u (p i) := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_
    simp only [coe_subsetEmb_apply, Fin.revPerm_apply, p]
    have hi := i.isLt; have hrev : i.rev.val = k - 1 - i.val := by rw [Fin.val_rev]; omega
    rw [hrev]; congr 1; omega
  rw [hsplit_sum, mcOperatorSeries, hsub_emb]; congr 1
  · congr 1
    let good : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦
      (i.val = 0 → lam.1.rowLen 0 < n - k) ∧
        (0 < i.val → lam.1.rowLen i.val < lam.1.rowLen (i.val - 1))
    have hfilter_eq :
        (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ p i < n - 1),
          (rowMat (Function.update p i (p i + 1)) n x ε u).det) =
        ∑ i ∈ good, (rowMat (Function.update p i (p i + 1)) n x ε u).det := by
      have hsub : good ⊆ Finset.univ.filter (fun i : Fin k ↦ p i < n - 1) := by
        intro i hi; have hik := i.isLt; obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
        rcases Nat.eq_zero_or_pos i.val with h0 | hpos
        · have := h1 h0; change lam.1.rowLen i.val + k - 1 - i.val < n - 1; rw [h0]; omega
        · have := h2 hpos; have := lam.rowLen_le (i.val - 1)
          change lam.1.rowLen i.val + k - 1 - i.val < n - 1; omega
      rw [← Finset.sum_subset hsub]
      intro i hi hnot; have hik := i.isLt
      have hpi : lam.1.rowLen i.val + k - 1 - i.val < n - 1 := (Finset.mem_filter.mp hi).2
      simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_forall,
        not_lt] at hnot
      rcases Nat.eq_zero_or_pos i.val with h0 | hpos
      · have hle0 := lam.rowLen_le 0
        have hge0 : n - k ≤ lam.1.rowLen 0 := by
          by_contra hlt0; obtain ⟨_, _⟩ := hnot (fun _ ↦ Nat.not_le.mp hlt0); omega
        simp only [h0, Nat.sub_zero] at hpi; omega
      · obtain ⟨_, hle_prev⟩ := hnot (fun h0 ↦ absurd h0 (by omega))
        have heq_prev := le_antisymm (lam.1.rowLen_anti (i.val - 1) i.val (by omega)) hle_prev
        let i' : Fin k := ⟨i.val - 1, by omega⟩
        have hne : i' ≠ i := Fin.ne_of_val_ne (by dsimp only [i']; omega)
        refine Matrix.det_zero_of_row_eq hne (funext fun j ↦ ?_)
        simp only [rowMat_apply, Function.update_of_ne hne, Function.update_self]
        congr 2; dsimp only [p, i']; omega
    rw [hfilter_eq]
    refine Finset.sum_bij
      (fun i hi ↦ boxDiagramAddRow lam i
        ((Finset.mem_filter.mp hi).2.1) ((Finset.mem_filter.mp hi).2.2))
      (fun i hi ↦ boxDiagramAddRow_mem lam i
        ((Finset.mem_filter.mp hi).2.1) ((Finset.mem_filter.mp hi).2.2))
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        obtain ⟨_, _, huniq⟩ := exists_unique_row_of_mem_addBoxShapes
          (boxDiagramAddRow_mem lam i₁
            ((Finset.mem_filter.mp hi₁).2.1) ((Finset.mem_filter.mp hi₁).2.2))
        exact (huniq i₁ ⟨(Finset.mem_filter.mp hi₁).2.1,
          (Finset.mem_filter.mp hi₁).2.2, rfl⟩).trans
          (huniq i₂ ⟨(Finset.mem_filter.mp hi₂).2.1, (Finset.mem_filter.mp hi₂).2.2, h⟩).symm)
      (fun μ hμ ↦ by
        obtain ⟨i, ⟨h1, h2, hμ_eq⟩, _⟩ := exists_unique_row_of_mem_addBoxShapes hμ
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1, h2⟩, hμ_eq.symm⟩)
      (fun i hi ↦ ?_)
    rw [hmat_eq]; congr 1; ext a j; simp only [rowMat_apply]; congr 2
    by_cases hai : a = i
    · subst hai; simp only [Function.update_self]; congr 1
      change p a + 1 = (YoungDiagram.ofRowLensFin _ _).rowLen a.val + k - 1 - a.val
      rw [YoungDiagram.rowLen_ofRowLensFin _ _ a]; simp only [↓reduceIte]; dsimp only [p]; omega
    · simp only [Function.update_of_ne hai]; congr 1
      change p a = (YoungDiagram.ofRowLensFin _ _).rowLen a.val + k - 1 - a.val
      rw [YoungDiagram.rowLen_ofRowLensFin _ _ a]; simp [hai, p]
  · have hfilt_top : Finset.univ.filter (fun i : Fin k ↦ ¬ p i < n - 1) =
        if lam.1.rowLen 0 = n - k then {⟨0, hk1⟩} else ∅ := by
      ext i; have hik := i.isLt; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with h0
      · simp only [Finset.mem_singleton, Fin.ext_iff]
        refine ⟨fun hnot ↦ ?_, fun hi0 ↦ ?_⟩
        · by_contra hne; have := lam.1.rowLen_anti 0 i.val (Nat.zero_le _)
          rw [h0] at this; dsimp only [p] at hnot; omega
        · change ¬ lam.1.rowLen i.val + k - 1 - i.val < n - 1; rw [hi0, h0]; omega
      · simp only [Finset.notMem_empty, iff_false, not_not]
        have := lam.1.rowLen_anti 0 i.val (Nat.zero_le _); have := lam.rowLen_le 0
        change lam.1.rowLen i.val + k - 1 - i.val < n - 1; omega
    rw [hfilt_top]; split_ifs with h0
    · rw [Finset.sum_singleton]
      by_cases hlast : k = 1 ∨ 1 ≤ lam.1.rowLen (k - 1)
      · rw [rimRemoveShapes_eq_singleton hk lam h0 hlast, Finset.sum_singleton, hmat_eq]
        let q := Function.update p ⟨0, hk1⟩ 0
        let pν := fun i : Fin k ↦ (boxDiagramRimRemove lam).1.rowLen i.val + k - 1 - i.val
        have hpν_eq : pν = q ∘ finRotate k := by
          ext i; have hik := i.isLt
          have hrow_i : (boxDiagramRimRemove lam).1.rowLen i.val =
              if i.val + 1 < k then lam.1.rowLen (i.val + 1) - 1 else 0 :=
            YoungDiagram.rowLen_ofRowLensFin _ (antitone_rimRemove lam) i
          dsimp only [pν, Function.comp_apply, q]; rw [hrow_i]
          split_ifs with hlt
          · have hrot : (finRotate k i).val = i.val + 1 := by
              obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
              exact congrArg Fin.val (finRotate_of_lt (by omega : i.val < m))
            have hne0 : finRotate k i ≠ ⟨0, hk1⟩ := Fin.ne_of_val_ne (by dsimp only; omega)
            rw [Function.update_of_ne hne0]
            have hpos_i : 1 ≤ lam.1.rowLen (i.val + 1) := by
              rcases hlast with rfl | hl
              · omega
              · exact hl.trans (lam.1.rowLen_anti (i.val + 1) (k - 1) (by omega))
            change (lam.1.rowLen (i.val + 1) - 1) + k - 1 - i.val =
              lam.1.rowLen (finRotate k i).val + k - 1 - (finRotate k i).val
            rw [hrot]; omega
          · have heq0 : finRotate k i = ⟨0, hk1⟩ := by
              obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
              have hi_m : i = ⟨m, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hi_m, finRotate_last']
            rw [heq0, Function.update_self]; omega
        have hmat_sub : rowMat pν n x ε u = (rowMat q n x ε u).submatrix (finRotate k) id := by
          ext i j; simp [rowMat_apply, hpν_eq]
        have hsign_rot : Equiv.Perm.sign (finRotate k) = (-1 : ℤˣ) ^ (k - 1) := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          rw [← Fin.cycleRange_last, Fin.sign_cycleRange]; simp
        change ((-1 : ℂ) ^ (k - 1) • PowerSeries.X) * (rowMat q n x ε u).det =
          PowerSeries.X * (rowMat pν n x ε u).det
        rw [hmat_sub, Matrix.det_permute, hsign_rot]
        simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
          Int.cast_pow, Int.cast_neg, Int.cast_one]
        have hpow : ((-1 : PowerSeries ℂ) ^ (k - 1)) =
            ((-1 : ℂ) ^ (k - 1)) • (1 : PowerSeries ℂ) := by
          induction (k - 1) with
          | zero => simp
          | succ m ih =>
            rw [pow_succ, pow_succ, ih, smul_mul_assoc, one_mul,
              show (-1 : PowerSeries ℂ) = (-1 : ℂ) • 1 by simp, smul_smul]
        rw [hpow, smul_mul_assoc, smul_mul_assoc, one_mul, mul_smul_comm]
      · push Not at hlast
        rw [rimRemoveShapes_eq_empty_of_last_zero (by omega) lam (by omega), Finset.sum_empty,
          mul_zero]
        have hne0 : (⟨0, hk1⟩ : Fin k) ≠ ⟨k - 1, by omega⟩ := Fin.ne_of_val_ne (by simp; omega)
        have hdet0 : (rowMat (Function.update p ⟨0, hk1⟩ 0) n x ε u).det = 0 :=
          Matrix.det_zero_of_row_eq hne0 (funext fun j ↦ by
            simp only [rowMat_apply, Function.update_self, Function.update_of_ne hne0.symm]
            congr 2; dsimp only [p]; omega)
        rw [hdet0, mul_zero]
    · rw [Finset.sum_empty, mul_zero, rimRemoveShapes_eq_empty_of_lt hk1 lam
        (lt_of_le_of_ne (lam.rowLen_le 0) h0), Finset.sum_empty, mul_zero]

/-- **QDE solution for `cohSolGrSeries` (`Theorem 3.4`)**: for `1 ≤ k ≤ n` and
distinct torus fixed points `x_j = u_{r_j}` (`r_j < n`), `cohSolGrSeries` satisfies
`\mathrm{eulerTwistDeriv}_{\sum x_j, \epsilon}(\psi_\lambda) = M^C(z)\psi_\lambda`. -/
theorem cohSolGrSeries_solves_qde {k n : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n)
    (lam : BoxDiagram k (n - k)) {r : Fin k → ℕ} (hr : ∀ j : Fin k, r j < n)
    {ε : ℂ} (hε : ε ≠ 0) (u : ℕ → ℂ)
    (hreg_fp : ∀ j : Fin k, ∀ d : ℕ, 1 ≤ d → ∀ l ∈ Finset.range n,
      u (r j) / ε + (d : ℂ) - u l / ε ≠ 0)
    (hreg_pair : ∀ i j : Fin k, i ≠ j → ∀ m : ℤ,
      (u (r i) - u (r j)) / ε + (m : ℂ) ≠ 0) :
    eulerTwistDeriv (∑ j : Fin k, u (r j)) ε
        (cohSolGrSeries k n (fun j ↦ u (r j)) ε u lam) =
      mcOperatorSeries k n hk u
        (fun μ ↦ cohSolGrSeries k n (fun j ↦ u (r j)) ε u μ) lam := by
  let x : Fin k → ℂ := fun j ↦ u (r j)
  have hx_inj : Function.Injective x := fun i j hij ↦
    by_contra fun hne ↦ by simpa [x, hij] using hreg_pair i j hne 0
  have hvan : vandermondeDesc k x ≠ 0 := vandermondeDesc_ne_zero_of_injective hx_inj
  have hdet : eulerTwistDeriv (∑ j : Fin k, x j) ε (cohSatakeMat k n x ε u lam.1).det =
      mcOperatorSeries k n hk u (fun μ ↦ (cohSatakeMat k n x ε u μ.1).det) lam :=
    cohSatakeMat_det_solves_qde hk1 hk lam hr hε u hreg_fp
  have hrel : ∀ μ : BoxDiagram k (n - k),
      (cohSatakeMat k n x ε u μ.1).det = vandermondeDesc k x • cohSolGrSeries k n x ε u μ.1 :=
    fun μ ↦ cohSatakeMat_det_eq k n x ε u μ.1 hε hreg_pair
  have hsmul : ∀ (c : ℂ) (F : PowerSeries ℂ),
      eulerTwistDeriv (∑ j : Fin k, x j) ε (c • F) =
        c • eulerTwistDeriv (∑ j : Fin k, x j) ε F := fun c F ↦ by
    ext d; simp [smul_eq_mul]; ring
  rw [hrel lam, hsmul] at hdet
  simp_rw [hrel] at hdet
  have hrhs : mcOperatorSeries k n hk u
      (fun μ ↦ vandermondeDesc k x • cohSolGrSeries k n x ε u μ) lam =
      vandermondeDesc k x • mcOperatorSeries k n hk u (fun μ ↦ cohSolGrSeries k n x ε u μ) lam := by
    simp only [mcOperatorSeries, ← Finset.smul_sum, smul_add, smul_smul,
      mul_comm (vandermondeDesc k x)]
    congr 1; ext d; simp [smul_eq_mul]
  rw [hrhs] at hdet
  have hinv := congrArg (fun F : PowerSeries ℂ ↦ (vandermondeDesc k x)⁻¹ • F) hdet
  simpa only [smul_smul, inv_mul_cancel₀ hvan, one_smul] using hinv

/-- Multi-degree `d : Fin k → ℕ` summand of the nonequivariant (`u = 0`) `Gr(k, n)` QDE solution
(`Section 3.6`, eq. `(\ref{psiCNEQ1n})`). -/
noncomputable def cohSolGrNoneqTerm (k n : ℕ) (x : Fin k → ℂ) (ε : ℂ)
    (lam : YoungDiagram) (d : Fin k → ℕ) : ℂ :=
  cohNormFactor k x ε *
    ((∏ b : Fin k, ∏ c : Fin k,
        Complex.Gamma ((x c / ε + (d c : ℂ)) - (x b / ε + (d b : ℂ)) + 1)) /
      ((∏ j : Fin k, Complex.Gamma (x j / ε + (d j : ℂ) + 1) ^ n) *
        ε ^ (n * ∑ j : Fin k, d j))) *
    MvPolynomial.eval (fun j ↦ x j + (d j : ℂ) * ε) (TauCeti.diagramSchurPoly k ℂ lam)

/-- Degree-`N` coefficient of the nonequivariant `Gr(k, n)` QDE solution (`Section 3.6`). -/
noncomputable def cohSolGrNoneqCoeff (k n : ℕ) (x : Fin k → ℂ) (ε : ℂ)
    (lam : YoungDiagram) (N : ℕ) : ℂ :=
  ∑ d ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin k)) N,
    cohSolGrNoneqTerm k n x ε lam d

/-- Formal power series part of the nonequivariant `Gr(k, n)` QDE solution
(`Section 3.6`, eq. `(\ref{psiCNEQ1n})`). -/
noncomputable def cohSolGrNoneqSeries (k n : ℕ) (x : Fin k → ℂ) (ε : ℂ)
    (lam : YoungDiagram) : PowerSeries ℂ :=
  PowerSeries.mk fun N ↦ cohSolGrNoneqCoeff k n x ε lam N

/-- **Nonequivariant specialization (`Section 3.6`, eq. `(\ref{psiCNEQ1n})`)**: setting `u = 0` in
`cohSolGrSeries` recovers `cohSolGrNoneqSeries`. -/
theorem cohSolGrNoneqSeries_eq (k n : ℕ) (x : Fin k → ℂ) (ε : ℂ) {lam : YoungDiagram}
    (hlam : lam.colLen 0 ≤ k) :
    cohSolGrSeries k n x ε 0 lam = cohSolGrNoneqSeries k n x ε lam := by
  ext N
  simp only [coeff_cohSolGrSeries, cohSolGrNoneqSeries, PowerSeries.coeff_mk, cohSolGrCoeff,
    cohSolGrNoneqCoeff]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp [cohSolGrTerm, cohSolGrNoneqTerm, evalFactSchur_zero_eq_diagramSchurPoly k hlam]

end Papers.arxiv_2510_21653
