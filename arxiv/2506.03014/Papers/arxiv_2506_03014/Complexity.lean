module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hartung, Karl Jansen, "Convergence
   and efficiency proof of quantum imaginary time evolution for bounded order systems",
   arXiv:2506.03014, https://arxiv.org/abs/2506.03014. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03014.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sound complexity-analysis ingredients and Case-1 Pauli-count repair (`arXiv:2506.03014`)

This module formalizes the sound parts of the Complexity Analysis paragraph of Hartung and Jansen
(`arXiv:2506.03014`, `imaginarytimeevolution.tex`, lines 111 and 115):

* Quantitative and asymptotic first-order Lie–Trotter product formula (`lieTrotterStep`,
  `lieTrotterProd`, `norm_lieTrotterProd_sub_exp_le`, `tendsto_lieTrotterProd`).
* Exact hyperbolic Pauli-string exponential `exp (-δ a S) = cosh (δ a) I - sinh (δ a) S`
  (`exp_neg_smul_pauliString`).
* Exact and polynomial Pauli-string cardinality bounds (`card_pauliWeight_le`,
  `card_boundedOrder_support_le`, `card_pauliWeight_le_poly`) together with the Case-1
  counterexample refuting the literal `Q.choose B` bound (`not_pauli_count_le_choose`).
* Single-shot and multi-shot Pauli-measurement variance bounds (`singleShotVariance_pauli_le_one`,
  `multiShot_std_le_inv_sqrt`).
* Positive sharpness boundary case (`exists_local_unitary_ite_on_product_state`): on any two-qubit
  product state `|φ⟩ ⊗ |η⟩`, a 1-qubit unitary on qubit `0` implements `iteState Z₀ δ` exactly.
-/

public section

namespace Papers.arxiv_2506_03014

open PaperLib Matrix Finset Filter Topology
open scoped InnerProductSpace RealInnerProductSpace Matrix.Norms.L2Operator

/-! ### First-order Lie–Trotter product formula (`imaginarytimeevolution.tex`, line 111) -/

section LieTrotter

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Single first-order Lie–Trotter step `∏_i exp (δ A_i)` for a list of matrices `As`. -/
@[expose] noncomputable def lieTrotterStep (As : List (Matrix m m ℂ)) (δ : ℝ) : Matrix m m ℂ :=
  (As.map fun A ↦ NormedSpace.exp ((δ : ℂ) • A)).prod

/-- `K`-step first-order Lie–Trotter product `(∏_i exp ((t / K) A_i)) ^ K`. -/
@[expose] noncomputable def lieTrotterProd (As : List (Matrix m m ℂ)) (t : ℝ) (K : ℕ) :
    Matrix m m ℂ :=
  (lieTrotterStep As (t / (K : ℝ))) ^ K

/-- A single Lie–Trotter step on the empty list is the identity matrix. -/
@[simp]
theorem lieTrotterStep_nil (δ : ℝ) : lieTrotterStep ([] : List (Matrix m m ℂ)) δ = 1 := by
  simp [lieTrotterStep]

/-- At step size `δ = 0`, every Lie–Trotter step is the identity matrix. -/
@[simp]
theorem lieTrotterStep_zero (As : List (Matrix m m ℂ)) : lieTrotterStep As 0 = 1 := by
  induction As with
  | nil => simp
  | cons A As ih =>
    simp [lieTrotterStep] at ih ⊢

/-- At time `t = 0`, every `K`-step Lie–Trotter product is the identity matrix. -/
@[simp]
theorem lieTrotterProd_zero (As : List (Matrix m m ℂ)) (K : ℕ) :
    lieTrotterProd As 0 K = 1 := by
  simp [lieTrotterProd]

private lemma norm_one_le_matrix : ‖(1 : Matrix m m ℂ)‖ ≤ 1 := by
  by_cases h : Nonempty m
  · have hnt : Nontrivial (Matrix m m ℂ) :=
      ⟨1, 0, fun heq ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by
        simpa using congrArg (fun M : Matrix m m ℂ ↦ M h.some h.some) heq)⟩
    exact le_of_eq norm_one
  · have hss : Subsingleton (Matrix m m ℂ) := by
      refine ⟨fun A B ↦ ?_⟩
      ext i j
      exact False.elim (h ⟨i⟩)
    rw [Subsingleton.elim (1 : Matrix m m ℂ) 0, norm_zero]
    exact zero_le_one

private lemma real_hasSum_exp (x : ℝ) :
    HasSum (fun k : ℕ ↦ x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private lemma norm_exp_sub_one_sub_le (M : Matrix m m ℂ) :
    ‖NormedSpace.exp M - 1 - M‖ ≤ Real.exp ‖M‖ - 1 - ‖M‖ := by
  have hsum := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) M
  have htail :
      HasSum (fun k : ℕ ↦ ((k + 2).factorial⁻¹ : ℂ) • M ^ (k + 2))
        (NormedSpace.exp M - 1 - M) := by
    have h1 := (hasSum_nat_add_iff' 2).mpr hsum
    simpa [Finset.sum_range_succ, sub_sub] using h1
  have hreal :
      HasSum (fun k : ℕ ↦ ((k + 2).factorial⁻¹ : ℝ) * ‖M‖ ^ (k + 2))
        (Real.exp ‖M‖ - 1 - ‖M‖) := by
    have h0 := (hasSum_nat_add_iff' 2).mpr (real_hasSum_exp ‖M‖)
    simpa [Finset.sum_range_succ, sub_sub, div_eq_inv_mul] using h0
  have hle : ∀ k : ℕ, ‖((k + 2).factorial⁻¹ : ℂ) • M ^ (k + 2)‖ ≤
      ((k + 2).factorial⁻¹ : ℝ) * ‖M‖ ^ (k + 2) := fun k ↦ by
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (norm_pow_le' M (Nat.succ_pos _)) (by positivity)
  have hsumm : Summable fun k : ℕ ↦ ‖((k + 2).factorial⁻¹ : ℂ) • M ^ (k + 2)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hreal.summable
  rw [← htail.tsum_eq, ← hreal.tsum_eq]
  exact (norm_tsum_le_tsum_norm hsumm).trans (hsumm.tsum_le_tsum hle hreal.summable)

private lemma norm_exp_le_exp_norm (M : Matrix m m ℂ) :
    ‖NormedSpace.exp M‖ ≤ Real.exp ‖M‖ := by
  have hsum := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) M
  have hreal := real_hasSum_exp ‖M‖
  have hle : ∀ k : ℕ, ‖(k.factorial⁻¹ : ℂ) • M ^ k‖ ≤ ‖M‖ ^ k / (k.factorial : ℝ) := by
    intro k
    rw [norm_smul, norm_inv, Complex.norm_natCast, ← div_eq_inv_mul]
    rcases k with _ | k
    · simpa using norm_one_le_matrix (m := m)
    · exact div_le_div_of_nonneg_right (norm_pow_le' M (Nat.succ_pos _)) (by positivity)
  have hsumm : Summable fun k : ℕ ↦ ‖(k.factorial⁻¹ : ℂ) • M ^ k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hreal.summable
  rw [← hsum.tsum_eq, ← hreal.tsum_eq]
  exact (norm_tsum_le_tsum_norm hsumm).trans (hsumm.tsum_le_tsum hle hreal.summable)

private lemma real_exp_sub_one_sub_le {x : ℝ} (hx : 0 ≤ x) :
    Real.exp x - 1 - x ≤ x ^ 2 * Real.exp x := by
  have htail :
      HasSum (fun k : ℕ ↦ x ^ (k + 2) / ((k + 2).factorial : ℝ)) (Real.exp x - 1 - x) := by
    have h0 := (hasSum_nat_add_iff' 2).mpr (real_hasSum_exp x)
    simpa [Finset.sum_range_succ, sub_sub] using h0
  have hdom : HasSum (fun k : ℕ ↦ x ^ 2 * (x ^ k / (k.factorial : ℝ))) (x ^ 2 * Real.exp x) :=
    (real_hasSum_exp x).mul_left (x ^ 2)
  rw [← htail.tsum_eq, ← hdom.tsum_eq]
  refine htail.summable.tsum_le_tsum (fun k ↦ ?_) hdom.summable
  rw [pow_add, mul_comm (x ^ k) (x ^ 2), mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg x)
  refine div_le_div_of_nonneg_left (pow_nonneg hx k) (Nat.cast_pos.mpr (Nat.factorial_pos k)) ?_
  exact_mod_cast Nat.factorial_le (Nat.le_add_right k 2)

private lemma norm_list_sum_le (As : List (Matrix m m ℂ)) :
    ‖As.sum‖ ≤ (As.map fun A ↦ ‖A‖).sum := by
  induction As with
  | nil => simp
  | cons B Bs ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (norm_add_le B Bs.sum).trans (by linarith)

private lemma lieTrotterStep_first_order (As : List (Matrix m m ℂ)) {δ : ℝ} (hδ : 0 ≤ δ) :
    let L := (As.map fun A ↦ ‖A‖).sum
    ‖lieTrotterStep As δ‖ ≤ Real.exp (δ * L) ∧
      ‖lieTrotterStep As δ - (1 + (δ : ℂ) • As.sum)‖ ≤
        Real.exp (δ * L) - 1 - δ * L := by
  induction As with
  | nil =>
    simp only [lieTrotterStep_nil, List.map_nil, List.sum_nil, mul_zero, Real.exp_zero,
      smul_zero, add_zero, sub_self, norm_zero, le_refl, and_true]
    exact norm_one_le_matrix
  | cons A As ih =>
    rcases ih with ⟨hnorm_tail, herr_tail⟩
    set L := (As.map fun B ↦ ‖B‖).sum
    have hL_nn : 0 ≤ L := List.sum_nonneg fun x hx ↦ by
      obtain ⟨B, _, rfl⟩ := List.mem_map.mp hx
      exact norm_nonneg B
    have hnormA : ‖NormedSpace.exp ((δ : ℂ) • A)‖ ≤ Real.exp (δ * ‖A‖) := by
      refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ]
    have hnorm_cons : ‖lieTrotterStep (A :: As) δ‖ ≤ Real.exp (δ * (‖A‖ + L)) := by
      rw [lieTrotterStep, List.map_cons, List.prod_cons, ← lieTrotterStep]
      calc
        ‖NormedSpace.exp ((δ : ℂ) • A) * lieTrotterStep As δ‖
            ≤ ‖NormedSpace.exp ((δ : ℂ) • A)‖ * ‖lieTrotterStep As δ‖ := norm_mul_le _ _
        _ ≤ Real.exp (δ * ‖A‖) * Real.exp (δ * L) :=
          mul_le_mul hnormA hnorm_tail (norm_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (δ * (‖A‖ + L)) := by rw [← Real.exp_add]; congr 1; ring
    have herrA : ‖NormedSpace.exp ((δ : ℂ) • A) - 1 - (δ : ℂ) • A‖ ≤
        Real.exp (δ * ‖A‖) - 1 - δ * ‖A‖ := by
      have h := norm_exp_sub_one_sub_le ((δ : ℂ) • A)
      rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ] at h
    have hnormA_sub : ‖NormedSpace.exp ((δ : ℂ) • A) - 1‖ ≤ Real.exp (δ * ‖A‖) - 1 := by
      have htri := norm_add_le (NormedSpace.exp ((δ : ℂ) • A) - 1 - (δ : ℂ) • A) ((δ : ℂ) • A)
      rw [sub_add_cancel] at htri
      have hsmul : ‖(δ : ℂ) • A‖ = δ * ‖A‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ]
      linarith
    refine ⟨by simpa [List.map_cons, List.sum_cons, L] using hnorm_cons, ?_⟩
    simp only [List.map_cons, List.sum_cons]
    change ‖NormedSpace.exp ((δ : ℂ) • A) * lieTrotterStep As δ -
        (1 + (δ : ℂ) • (A + As.sum))‖ ≤
      Real.exp (δ * (‖A‖ + L)) - 1 - δ * (‖A‖ + L)
    set E := NormedSpace.exp ((δ : ℂ) • A)
    set P := lieTrotterStep As δ
    set R₁ := E - 1 - (δ : ℂ) • A
    set R₂ := P - (1 + (δ : ℂ) • As.sum)
    have hdecomp :
        E * P - (1 + (δ : ℂ) • (A + As.sum)) =
          R₁ + E * R₂ + (E - 1) * ((δ : ℂ) • As.sum) := by
      simp only [R₁, R₂, smul_add, mul_sub, sub_mul, mul_add, mul_one, one_mul]
      abel
    have hsum_norm : ‖As.sum‖ ≤ L := norm_list_sum_le As
    have htri :
        ‖E * P - (1 + (δ : ℂ) • (A + As.sum))‖ ≤
          ‖R₁‖ + ‖E‖ * ‖R₂‖ + ‖E - 1‖ * (δ * L) := by
      rw [hdecomp]
      calc
        ‖R₁ + E * R₂ + (E - 1) * ((δ : ℂ) • As.sum)‖
            ≤ ‖R₁ + E * R₂‖ + ‖(E - 1) * ((δ : ℂ) • As.sum)‖ := norm_add_le _ _
        _ ≤ (‖R₁‖ + ‖E * R₂‖) + ‖(E - 1) * ((δ : ℂ) • As.sum)‖ := by
          gcongr; exact norm_add_le _ _
        _ ≤ ‖R₁‖ + ‖E‖ * ‖R₂‖ + ‖E - 1‖ * ‖(δ : ℂ) • As.sum‖ := by
          gcongr
          · exact norm_mul_le _ _
          · exact norm_mul_le _ _
        _ ≤ ‖R₁‖ + ‖E‖ * ‖R₂‖ + ‖E - 1‖ * (δ * L) := by
          gcongr
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ]
          exact mul_le_mul_of_nonneg_left hsum_norm hδ
    calc
      ‖E * P - (1 + (δ : ℂ) • (A + As.sum))‖
          ≤ ‖R₁‖ + ‖E‖ * ‖R₂‖ + ‖E - 1‖ * (δ * L) := htri
      _ ≤ (Real.exp (δ * ‖A‖) - 1 - δ * ‖A‖) +
            Real.exp (δ * ‖A‖) * (Real.exp (δ * L) - 1 - δ * L) +
            (Real.exp (δ * ‖A‖) - 1) * (δ * L) := by gcongr
      _ = Real.exp (δ * (‖A‖ + L)) - 1 - δ * (‖A‖ + L) := by
        rw [show δ * (‖A‖ + L) = δ * ‖A‖ + δ * L by ring, Real.exp_add]
        ring

/-- **Quantitative first-order Lie–Trotter error bound** for complex matrices:
`‖(∏_i exp((t/K) A_i))^K - exp(t ∑_i A_i)‖ ≤ 2 (t L)^2 / K * exp(t L)` for `t ≥ 0`, `K ≥ 1`,
where `L = ∑_i ‖A_i‖`. -/
theorem norm_lieTrotterProd_sub_exp_le (As : List (Matrix m m ℂ)) {t : ℝ} (ht : 0 ≤ t)
    {K : ℕ} (hK : 0 < K) :
    let L := (As.map fun A ↦ ‖A‖).sum
    ‖lieTrotterProd As t K - NormedSpace.exp ((t : ℂ) • As.sum)‖ ≤
      2 * (t * L) ^ 2 / (K : ℝ) * Real.exp (t * L) := by
  intro L
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  set δ : ℝ := t / (K : ℝ)
  have hδ : 0 ≤ δ := div_nonneg ht hKpos.le
  have hL_nn : 0 ≤ L := List.sum_nonneg fun x hx ↦ by
    obtain ⟨B, _, rfl⟩ := List.mem_map.mp hx
    exact norm_nonneg B
  have hP := lieTrotterStep_first_order As hδ
  have hsum_norm : ‖As.sum‖ ≤ L := norm_list_sum_le As
  set P := lieTrotterStep As δ
  set Q := NormedSpace.exp ((δ : ℂ) • As.sum)
  have hQ_norm : ‖Q‖ ≤ Real.exp (δ * L) := by
    refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ]
    exact mul_le_mul_of_nonneg_left hsum_norm hδ
  have hQ_err : ‖Q - (1 + (δ : ℂ) • As.sum)‖ ≤ Real.exp (δ * L) - 1 - δ * L := by
    have hsub : ‖(δ : ℂ) • As.sum‖ ≤ δ * L := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ]
      exact mul_le_mul_of_nonneg_left hsum_norm hδ
    have hmono : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
        Real.exp a - 1 - a ≤ Real.exp b - 1 - b := by
      intro a b ha hab
      have hderiv : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ Real.exp y - 1 - y) (Real.exp x - 1) x :=
        fun x ↦ ((Real.hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id x)
      have hmono' : MonotoneOn (fun y : ℝ ↦ Real.exp y - 1 - y) (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
          (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
          (fun x hx ↦ by
            rw [(hderiv x).deriv]
            have hx0 : 0 ≤ x := interior_subset hx
            linarith [Real.add_one_le_exp x, hx0])
      exact hmono' ha (ha.trans hab) hab
    have hstep := (norm_exp_sub_one_sub_le ((δ : ℂ) • As.sum)).trans
      (hmono _ _ (norm_nonneg _) hsub)
    simpa [Q, sub_sub] using hstep
  have hPQ : ‖P - Q‖ ≤ 2 * (δ * L) ^ 2 * Real.exp (δ * L) := by
    have htri : ‖P - Q‖ ≤ ‖P - (1 + (δ : ℂ) • As.sum)‖ + ‖Q - (1 + (δ : ℂ) • As.sum)‖ := by
      have heq : P - Q = (P - (1 + (δ : ℂ) • As.sum)) - (Q - (1 + (δ : ℂ) • As.sum)) := by abel
      rw [heq]
      exact norm_sub_le _ _
    have h1 := real_exp_sub_one_sub_le (mul_nonneg hδ hL_nn)
    linarith [hP.2, hQ_err]
  have hQK : Q ^ K = NormedSpace.exp ((t : ℂ) • As.sum) := by
    rw [← _root_.Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 2
    simp only [δ]
    push_cast
    exact mul_div_cancel₀ _ (by exact_mod_cast hKpos.ne')
  have htelesc : ∀ n : ℕ, ‖P ^ n - Q ^ n‖ ≤
      (n : ℝ) * Real.exp (((n : ℝ) - 1) * (δ * L)) * ‖P - Q‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hsplit : P ^ (n + 1) - Q ^ (n + 1) = P ^ n * (P - Q) + (P ^ n - Q ^ n) * Q := by
        rw [pow_succ, pow_succ]; noncomm_ring
      rcases n with _ | n
      · simp
      · have hPn : ‖P ^ (n + 1)‖ ≤ Real.exp (((n + 1 : ℕ) : ℝ) * (δ * L)) := by
          calc
            ‖P ^ (n + 1)‖ ≤ ‖P‖ ^ (n + 1) := norm_pow_le' P (Nat.succ_pos n)
            _ ≤ (Real.exp (δ * L)) ^ (n + 1) := pow_le_pow_left₀ (norm_nonneg _) hP.1 (n + 1)
            _ = Real.exp (((n + 1 : ℕ) : ℝ) * (δ * L)) := (Real.exp_nat_mul _ _).symm
        rw [hsplit]
        calc
          ‖P ^ (n + 1) * (P - Q) + (P ^ (n + 1) - Q ^ (n + 1)) * Q‖
              ≤ ‖P ^ (n + 1) * (P - Q)‖ + ‖(P ^ (n + 1) - Q ^ (n + 1)) * Q‖ := norm_add_le _ _
          _ ≤ ‖P ^ (n + 1)‖ * ‖P - Q‖ + ‖P ^ (n + 1) - Q ^ (n + 1)‖ * ‖Q‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
          _ ≤ Real.exp (((n + 1 : ℕ) : ℝ) * (δ * L)) * ‖P - Q‖ +
                (((n + 1 : ℕ) : ℝ) * Real.exp ((((n + 1 : ℕ) : ℝ) - 1) * (δ * L)) * ‖P - Q‖) *
                  Real.exp (δ * L) := by gcongr
          _ = (((n + 1 + 1 : ℕ) : ℝ) * Real.exp ((((n + 1 + 1 : ℕ) : ℝ) - 1) * (δ * L))) *
                ‖P - Q‖ := by
            have h1 : Real.exp ((((n + 1 : ℕ) : ℝ) - 1) * (δ * L)) * Real.exp (δ * L) =
                Real.exp (((n + 1 : ℕ) : ℝ) * (δ * L)) := by
              rw [← Real.exp_add]; congr 1; ring
            have h2 : ((((n + 1 + 1 : ℕ) : ℝ) - 1) * (δ * L)) =
                ((n + 1 : ℕ) : ℝ) * (δ * L) := by push_cast; ring
            rw [h2]
            calc
              Real.exp (((n + 1 : ℕ) : ℝ) * (δ * L)) * ‖P - Q‖ +
                  ((n + 1 : ℕ) : ℝ) * Real.exp ((((n + 1 : ℕ) : ℝ) - 1) * (δ * L)) * ‖P - Q‖ *
                    Real.exp (δ * L)
                  = Real.exp (((n + 1 : ℕ) : ℝ) * (δ * L)) * ‖P - Q‖ +
                      ((n + 1 : ℕ) : ℝ) *
                        (Real.exp ((((n + 1 : ℕ) : ℝ) - 1) * (δ * L)) * Real.exp (δ * L)) *
                        ‖P - Q‖ := by ring
              _ = (((n + 1 : ℕ) : ℝ) + 1) * Real.exp (((n + 1 : ℕ) : ℝ) * (δ * L)) * ‖P - Q‖ := by
                rw [h1]; ring
              _ = (((n + 1 + 1 : ℕ) : ℝ) * Real.exp (((n + 1 : ℕ) : ℝ) * (δ * L))) * ‖P - Q‖ := by
                push_cast; ring
  rw [lieTrotterProd, ← hQK]
  have hKδ : (K : ℝ) * δ = t := mul_div_cancel₀ t hKpos.ne'
  calc
    ‖P ^ K - Q ^ K‖ ≤ (K : ℝ) * Real.exp (((K : ℝ) - 1) * (δ * L)) * ‖P - Q‖ := htelesc K
    _ ≤ (K : ℝ) * Real.exp (((K : ℝ) - 1) * (δ * L)) *
          (2 * (δ * L) ^ 2 * Real.exp (δ * L)) := by gcongr
    _ = 2 * (t * L) ^ 2 / (K : ℝ) * Real.exp (t * L) := by
      have hexp : Real.exp (((K : ℝ) - 1) * (δ * L)) * Real.exp (δ * L) = Real.exp (t * L) := by
        rw [← Real.exp_add]
        congr 1
        nlinarith [hKδ]
      calc
        (K : ℝ) * Real.exp (((K : ℝ) - 1) * (δ * L)) * (2 * (δ * L) ^ 2 * Real.exp (δ * L))
            = 2 * ((K : ℝ) * (δ * L) ^ 2) *
                (Real.exp (((K : ℝ) - 1) * (δ * L)) * Real.exp (δ * L)) := by ring
        _ = 2 * (t * L) ^ 2 / (K : ℝ) * Real.exp (t * L) := by
          rw [hexp]
          have hsq : (K : ℝ) * (δ * L) ^ 2 = (t * L) ^ 2 / (K : ℝ) := by
            rw [eq_div_iff hKpos.ne']
            calc
              (K : ℝ) * (δ * L) ^ 2 * (K : ℝ) = ((K : ℝ) * δ) ^ 2 * L ^ 2 := by ring
              _ = t ^ 2 * L ^ 2 := by rw [hKδ]
              _ = (t * L) ^ 2 := by ring
          rw [hsq]
          ring

/-- **First-order Lie–Trotter product formula**: for any finite list of complex matrices `As`
and `t ≥ 0`, `(∏_i exp ((t / K) A_i)) ^ K → exp (t ∑_i A_i)` as `K → ∞`. -/
theorem tendsto_lieTrotterProd (As : List (Matrix m m ℂ)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun K : ℕ ↦ lieTrotterProd As t K) atTop
      (𝓝 (NormedSpace.exp ((t : ℂ) • As.sum))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set L := (As.map fun A ↦ ‖A‖).sum
  have htend : Tendsto (fun K : ℕ ↦ 2 * (t * L) ^ 2 / (K : ℝ) * Real.exp (t * L)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun K : ℕ ↦ (2 * (t * L) ^ 2 * Real.exp (t * L)) / (K : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact hinv.congr fun K ↦ by ring
  refine squeeze_zero_norm' (eventually_atTop.mpr ⟨1, fun K hK ↦ ?_⟩) htend
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact norm_lieTrotterProd_sub_exp_le As ht hK

end LieTrotter

/-! ### Sound complexity-analysis ingredients (`imaginarytimeevolution.tex`, lines 111 & 115) -/

/-- Exact hyperbolic exponential for any Hermitian Pauli string `S`:
`exp (-δ a S) = cosh (δ a) I - sinh (δ a) S` (`imaginarytimeevolution.tex`, line 115). -/
theorem exp_neg_smul_pauliString {Q : ℕ} (aX bZ : Fin Q → Bool) (a δ : ℝ) :
    NormedSpace.exp (-(((δ * a : ℝ) : ℂ) • PaperLib.Quantum.hermitianPauliString aX bZ)) =
      (Real.cosh (δ * a) : ℂ) • (1 : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ) -
        (Real.sinh (δ * a) : ℂ) • PaperLib.Quantum.hermitianPauliString aX bZ :=
  PaperLib.Quantum.exp_neg_smul_of_mul_self_eq_one
    (PaperLib.Quantum.hermitianPauliString_mul_self aX bZ) (δ * a)

/-- Exact count of `Q`-qubit Pauli strings of weight at most `B`. -/
theorem card_pauliWeight_le (Q B : ℕ) :
    (Finset.univ.filter fun p : (Fin Q → Bool) × (Fin Q → Bool) ↦
        PaperLib.Quantum.pauliWeight p.1 p.2 ≤ B).card =
      ∑ k ∈ Finset.range (B + 1), 3 ^ k * Q.choose k := by
  simpa using PaperLib.Quantum.card_pauliWeight_le (ι := Fin Q) B

/-- Repaired upper bound `≤ 4^B * Q.choose B` (matching line 115) for `B ≤ Q`. -/
theorem card_boundedOrder_support_le {Q B : ℕ} (H : BoundedOrderHamiltonian Q B) (hB : B ≤ Q) :
    (Finset.univ.filter fun p ↦ H.coeff p ≠ 0).card ≤ 4 ^ B * Q.choose B :=
  H.card_support_le_four_pow_mul_choose hB

/-- Unconditional polynomial upper bound `≤ (3 * Q + 1)^B` on Pauli strings of weight `≤ B`. -/
theorem card_pauliWeight_le_poly (Q B : ℕ) :
    (Finset.univ.filter fun p : (Fin Q → Bool) × (Fin Q → Bool) ↦
        PaperLib.Quantum.pauliWeight p.1 p.2 ≤ B).card ≤ (3 * Q + 1) ^ B := by
  simpa using PaperLib.Quantum.card_pauliWeight_le_pow (ι := Fin Q) B

/-- **Case-1 counterexample to the literal `Q.choose B` Pauli-string count**
(`imaginarytimeevolution.tex`, line 111): on `Q = 2` qubits with order bound `B = 1`, there are
`7` Pauli strings of weight at most `1` (and `6` non-identity ones), strictly exceeding
`Nat.choose 2 1 = 2`. -/
theorem not_pauli_count_le_choose :
    ¬ ((Finset.univ.filter fun p : (Fin 2 → Bool) × (Fin 2 → Bool) ↦
        PaperLib.Quantum.pauliWeight p.1 p.2 ≤ 1).card ≤ Nat.choose 2 1) := by
  rw [card_pauliWeight_le 2 1]
  norm_num [Finset.sum_range_succ, Nat.choose]

/-- Single-shot Pauli-measurement expectation and variance bounds
(`imaginarytimeevolution.tex`, line 115): `|μ| ≤ 1` and `0 ≤ 1 - μ² ≤ 1`. -/
theorem singleShotVariance_pauli_le_one {Q : ℕ} (a b : Fin Q → Bool) {ψ : QubitSpace Q}
    (hψ : ‖ψ‖ = 1) :
    let μ := RCLike.re (@inner ℂ _ _ ψ
      (WithLp.toLp 2 (PaperLib.Quantum.hermitianPauliString a b *ᵥ ψ.ofLp)))
    |μ| ≤ 1 ∧ 0 ≤ 1 - μ ^ 2 ∧ 1 - μ ^ 2 ≤ 1 :=
  PaperLib.Quantum.singleShotVariance_le_one
    (PaperLib.Quantum.isHermitian_hermitianPauliString a b)
    (PaperLib.Quantum.hermitianPauliString_mul_self a b) ψ hψ

/-- Multi-shot standard-deviation scaling `(1 - μ²) / S ≤ 1 / S` and
`√((1 - μ²) / S) ≤ (√S)⁻¹` for `S ≥ 1` shots (`imaginarytimeevolution.tex`, line 115). -/
theorem multiShot_std_le_inv_sqrt {Q : ℕ} (a b : Fin Q → Bool) {ψ : QubitSpace Q}
    (hψ : ‖ψ‖ = 1) {S : ℕ} (hS : 0 < S) :
    let μ := RCLike.re (@inner ℂ _ _ ψ
      (WithLp.toLp 2 (PaperLib.Quantum.hermitianPauliString a b *ᵥ ψ.ofLp)))
    (1 - μ ^ 2) / (S : ℝ) ≤ 1 / (S : ℝ) ∧
      Real.sqrt ((1 - μ ^ 2) / (S : ℝ)) ≤ (Real.sqrt (S : ℝ))⁻¹ := by
  intro μ
  have hvar := singleShotVariance_pauli_le_one a b hψ
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have h1 : (1 - μ ^ 2) / (S : ℝ) ≤ 1 / (S : ℝ) :=
    div_le_div_of_nonneg_right hvar.2.2 hSpos.le
  refine ⟨h1, ?_⟩
  calc
    Real.sqrt ((1 - μ ^ 2) / (S : ℝ)) ≤ Real.sqrt (1 / (S : ℝ)) := Real.sqrt_le_sqrt h1
    _ = (Real.sqrt (S : ℝ))⁻¹ := by
      rw [one_div, Real.sqrt_inv]

/-! ### Diagonal exponential helper for explicit states -/

/-- Matrix exponential action of a diagonal real matrix on a `Q`-qubit state. -/
theorem exp_smul_diagonal_mulVec {Q : ℕ} (d : (Fin Q → Bool) → ℝ) (c : ℂ)
    (ψ : QubitSpace Q) (x : Fin Q → Bool) :
    (NormedSpace.exp (c • Matrix.diagonal (fun z ↦ (d z : ℂ))) *ᵥ ψ.ofLp) x =
      Complex.exp (c * (d x : ℂ)) * ψ.ofLp x := by
  let D : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ := Matrix.diagonal (fun z ↦ (d z : ℂ))
  have hpow : ∀ k : ℕ, ((c • D) ^ k) =
      Matrix.diagonal (fun z ↦ (c * (d z : ℂ)) ^ k) := by
    intro k
    induction k with
    | zero =>
      ext i j
      by_cases h : i = j <;> simp [h]
    | succ k ih =>
      rw [pow_succ, ih, Matrix.mul_smul, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases h : i = j <;> simp [h, pow_succ]
      ring
  have hentry : ∀ a b : Fin Q → Bool,
      HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℂ) * ((c • D) ^ k) a b)
        (NormedSpace.exp (c • D) a b) := by
    intro a b
    have he := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c • D)
    have hcont : Continuous (fun M : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ ↦ M a b) :=
      continuous_apply_apply a b
    have hmap := he.map (Matrix.entryLinearMap ℂ ℂ a b).toAddMonoidHom hcont
    exact hmap.congr_fun fun _ ↦ rfl
  have hsum1 :
      HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℂ) * (((c • D) ^ k) *ᵥ ψ.ofLp) x)
        ((NormedSpace.exp (c • D) *ᵥ ψ.ofLp) x) := by
    have hmul : ∀ b : Fin Q → Bool,
        HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℂ) * ((c • D) ^ k) x b * ψ.ofLp b)
          (NormedSpace.exp (c • D) x b * ψ.ofLp b) :=
      fun b ↦ (hentry x b).mul_right (ψ.ofLp b)
    exact (hasSum_sum (s := Finset.univ) fun b _ ↦ hmul b).congr_fun fun k ↦ by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have hsum2 :
      HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℂ) * (((c • D) ^ k) *ᵥ ψ.ofLp) x)
        (Complex.exp (c * (d x : ℂ)) * ψ.ofLp x) := by
    have he := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c * (d x : ℂ))).mul_right
      (ψ.ofLp x)
    rw [← Complex.exp_eq_exp_ℂ] at he
    exact he.congr_fun fun k ↦ by
      simp only [hpow k, Matrix.mulVec_diagonal, smul_eq_mul, mul_assoc]
  exact hsum1.unique hsum2

/-- Unnormalized ITE under `Z₀` multiplies each component by `exp (-δ * signVal (x 0))`. -/
theorem iteUnnorm_pauliZ0 (δ : ℝ) (ψ : QubitSpace 2) (x : Fin 2 → Bool) :
    (iteUnnorm (pauliZOnQubit 2 0) δ ψ).ofLp x =
      (Real.exp (-δ * Cslib.BitString.signVal (x 0)) : ℂ) * ψ.ofLp x := by
  change (NormedSpace.exp ((-(δ : ℂ)) • pauliZOnQubit 2 0) *ᵥ ψ.ofLp) x = _
  rw [pauliZOnQubit_eq_diagonal (0 : Fin 2), exp_smul_diagonal_mulVec]
  congr 1
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-! ### Positive sharpness boundary case: exact 1-local compilation on product states -/

/-- **Positive sharpness boundary case**: on any two-qubit product state `|φ⟩ ⊗ |η⟩`
(`‖φ‖ = ‖η‖ = 1`), the normalized imaginary time step `iteState (pauliZOnQubit 2 0) δ ψ` IS
implemented exactly (with zero error) by a 1-qubit unitary placed on qubit `0`. -/
theorem exists_local_unitary_ite_on_product_state (δ : ℝ)
    (φ η : Bool → ℂ) (hφ : ‖φ false‖ ^ 2 + ‖φ true‖ ^ 2 = 1)
    (hη : ‖η false‖ ^ 2 + ‖η true‖ ^ 2 = 1) :
    let ψ : QubitSpace 2 := WithLp.toLp 2 (fun x : Fin 2 → Bool ↦ φ (x 0) * η (x 1))
    ∃ U : Cslib.Quantum.Gate 1,
      Cslib.Quantum.unitaryEquiv (Cslib.Quantum.place qubit0Emb U) ψ =
        iteState (pauliZOnQubit 2 0) δ ψ := by
  intro ψ
  let r : ℝ := Real.sqrt (Real.exp (-2 * δ) * ‖φ false‖ ^ 2 + Real.exp (2 * δ) * ‖φ true‖ ^ 2)
  have hr_sq_pos : 0 < Real.exp (-2 * δ) * ‖φ false‖ ^ 2 + Real.exp (2 * δ) * ‖φ true‖ ^ 2 := by
    have hpos1 : 0 < Real.exp (-2 * δ) := Real.exp_pos _
    have hpos2 : 0 < Real.exp (2 * δ) := Real.exp_pos _
    have hle : min (Real.exp (-2 * δ)) (Real.exp (2 * δ)) * (‖φ false‖ ^ 2 + ‖φ true‖ ^ 2) ≤
        Real.exp (-2 * δ) * ‖φ false‖ ^ 2 + Real.exp (2 * δ) * ‖φ true‖ ^ 2 := by
      have hm1 : min (Real.exp (-2 * δ)) (Real.exp (2 * δ)) ≤ Real.exp (-2 * δ) := min_le_left _ _
      have hm2 : min (Real.exp (-2 * δ)) (Real.exp (2 * δ)) ≤ Real.exp (2 * δ) := min_le_right _ _
      nlinarith [sq_nonneg ‖φ false‖, sq_nonneg ‖φ true‖]
    have hmin_pos : 0 < min (Real.exp (-2 * δ)) (Real.exp (2 * δ)) := lt_min hpos1 hpos2
    rw [hφ, mul_one] at hle
    linarith
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr_sq_pos
  have hr_sq : r ^ 2 = Real.exp (-2 * δ) * ‖φ false‖ ^ 2 + Real.exp (2 * δ) * ‖φ true‖ ^ 2 :=
    Real.sq_sqrt hr_sq_pos.le
  let w0 : ℂ := ((Real.exp (-δ) / r : ℝ) : ℂ) * φ false
  let w1 : ℂ := ((Real.exp δ / r : ℝ) : ℂ) * φ true
  have hw_norm : ‖w0‖ ^ 2 + ‖w1‖ ^ 2 = 1 := by
    have h1 : ‖w0‖ ^ 2 = Real.exp (-2 * δ) * ‖φ false‖ ^ 2 / r ^ 2 := by
      simp only [w0, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le hr_pos.le), div_pow]
      rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (-δ) = -2 * δ by push_cast; ring]
      ring
    have h2 : ‖w1‖ ^ 2 = Real.exp (2 * δ) * ‖φ true‖ ^ 2 / r ^ 2 := by
      simp only [w1, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le hr_pos.le), div_pow]
      rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * δ = 2 * δ by push_cast; ring]
      ring
    rw [h1, h2, ← add_div, ← hr_sq, div_self (sq_pos_of_pos hr_pos).ne']
  let z0 : ℂ := φ false
  let z1 : ℂ := φ true
  have hz_sq : starRingEnd ℂ z0 * z0 + starRingEnd ℂ z1 * z1 = 1 := by
    simp only [RCLike.conj_mul, Complex.coe_algebraMap, ← Complex.ofReal_pow,
      ← Complex.ofReal_add]
    exact_mod_cast hφ
  have hw_sq : starRingEnd ℂ w0 * w0 + starRingEnd ℂ w1 * w1 = 1 := by
    simp only [RCLike.conj_mul, Complex.coe_algebraMap, ← Complex.ofReal_pow,
      ← Complex.ofReal_add]
    exact_mod_cast hw_norm
  let Umat : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ := fun y x ↦
    match y 0, x 0 with
    | false, false => w0 * starRingEnd ℂ z0 + starRingEnd ℂ w1 * z1
    | false, true => w0 * starRingEnd ℂ z1 - starRingEnd ℂ w1 * z0
    | true, false => w1 * starRingEnd ℂ z0 - starRingEnd ℂ w0 * z1
    | true, true => w1 * starRingEnd ℂ z1 + starRingEnd ℂ w0 * z0
  have hU : Umat ∈ Matrix.unitaryGroup (Fin 1 → Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    have hrow : ∀ a b : Fin 1 → Bool,
        (Umat * star Umat) a b =
          Umat a (fun _ ↦ false) * starRingEnd ℂ (Umat b (fun _ ↦ false)) +
          Umat a (fun _ ↦ true) * starRingEnd ℂ (Umat b (fun _ ↦ true)) := by
      intro a b
      rw [Matrix.mul_apply, sum_fin1_bool]
      simp [Matrix.star_apply]
    rw [hrow]
    have h00' : z0 * starRingEnd ℂ z0 + z1 * starRingEnd ℂ z1 = 1 := by
      linear_combination hz_sq
    have h11' : w0 * starRingEnd ℂ w0 + w1 * starRingEnd ℂ w1 = 1 := by
      linear_combination hw_sq
    have hprod : (w0 * starRingEnd ℂ w0 + w1 * starRingEnd ℂ w1) *
        (z0 * starRingEnd ℂ z0 + z1 * starRingEnd ℂ z1) = 1 := by
      rw [h11', h00', mul_one]
    have hy0 : y = (fun _ ↦ y 0) := by ext i; rw [Fin.eq_zero i]
    have hx0 : x = (fun _ ↦ x 0) := by ext i; rw [Fin.eq_zero i]
    rw [hy0, hx0]
    cases y 0 <;> cases x 0 <;>
      simp only [Umat, Matrix.one_apply, map_add, map_sub, map_mul, RingHomCompTriple.comp_apply,
        RingHom.id_apply, ↓reduceIte]
    · linear_combination hprod
    · rw [ite_eq_right (by decide)]; ring
    · rw [ite_eq_right (by decide)]; ring
    · linear_combination hprod
  refine ⟨⟨Umat, hU⟩, ?_⟩
  have hnorm_unnorm : ‖iteUnnorm (pauliZOnQubit 2 0) δ ψ‖ = r := by
    have hsq : ‖iteUnnorm (pauliZOnQubit 2 0) δ ψ‖ ^ 2 = r ^ 2 := by
      rw [hr_sq, EuclideanSpace.norm_sq_eq, sum_fin2_bool]
      simp only [iteUnnorm_pauliZ0, ψ, show ((0 : Fin 2) == 1) = false from rfl,
        show ((1 : Fin 2) == 1) = true from rfl, show ((0 : Fin 2) == 0) = true from rfl,
        show ((1 : Fin 2) == 0) = false from rfl, Cslib.BitString.signVal_false,
        Cslib.BitString.signVal_true, mul_one, mul_neg, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
      have h1 : -(((2 : ℕ) : ℝ) * δ) = -2 * δ := by push_cast; ring
      have h2 : -(-2 * δ) = 2 * δ := by ring
      simp only [h1, h2]
      linear_combination (Real.exp (-2 * δ) * ‖φ false‖ ^ 2 + Real.exp (2 * δ) * ‖φ true‖ ^ 2) * hη
    nlinarith [norm_nonneg (iteUnnorm (pauliZOnQubit 2 0) δ ψ), hr_pos]
  ext x
  change (Cslib.Quantum.unitaryEquiv (Cslib.Quantum.place qubit0Emb ⟨Umat, hU⟩) ψ).ofLp x =
    (‖iteUnnorm (pauliZOnQubit 2 0) δ ψ‖⁻¹ • iteUnnorm (pauliZOnQubit 2 0) δ ψ).ofLp x
  rw [Cslib.Quantum.unitaryEquiv_apply, hnorm_unnorm,
    WithLp.ofLp_smul, Pi.smul_apply, Complex.real_smul, iteUnnorm_pauliZ0]
  simp only [Matrix.mulVec, dotProduct, Cslib.Quantum.place_apply, sum_fin2_bool, ψ]
  have hcheck : ∀ z : Fin 2 → Bool,
      (∀ j : Fin 2, (¬∃ i : Fin 1, qubit0Emb i = j) → x j = z j) ↔ x 1 = z 1 := by
    intro z
    constructor
    · intro h; exact h 1 (fun ⟨i, hi⟩ ↦ by change (0 : Fin 2) = 1 at hi; exact Fin.zero_ne_one hi)
    · intro h j hj
      fin_cases j
      · exact False.elim (hj ⟨0, rfl⟩)
      · simpa using h
  have h00' : φ false * starRingEnd ℂ (φ false) + φ true * starRingEnd ℂ (φ true) = 1 := by
    linear_combination hz_sq
  simp_rw [hcheck]
  simp only [Function.comp_def, show ((0 : Fin 2) == 1) = false from rfl,
    show ((1 : Fin 2) == 1) = true from rfl, show ((0 : Fin 2) == 0) = true from rfl,
    show ((1 : Fin 2) == 0) = false from rfl]
  cases hx0 : x 0 <;> cases hx1 : x 1 <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, zero_mul, add_zero, zero_add,
      Umat, show qubit0Emb 0 = 0 from rfl, hx0, show ((0 : Fin 2) == 1) = false from rfl,
      show ((0 : Fin 2) == 0) = true from rfl, w0, w1, z0, z1, Cslib.BitString.signVal_false,
      Cslib.BitString.signVal_true, mul_one, mul_neg, neg_neg, div_eq_mul_inv, Complex.ofReal_mul,
      Complex.ofReal_inv]
  · linear_combination ((((Real.exp (-δ) : ℂ) * (r : ℂ)⁻¹) * φ false) * η false) * h00'
  · linear_combination ((((Real.exp (-δ) : ℂ) * (r : ℂ)⁻¹) * φ false) * η true) * h00'
  · linear_combination ((((Real.exp δ : ℂ) * (r : ℂ)⁻¹) * φ true) * η false) * h00'
  · linear_combination ((((Real.exp δ : ℂ) * (r : ℂ)⁻¹) * φ true) * η true) * h00'


end Papers.arxiv_2506_03014
