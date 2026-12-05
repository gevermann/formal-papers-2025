module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-Fang Chen, Robbie King, "Catalytic
   Tomography of Ground States", arXiv:2512.10247, https://arxiv.org/abs/2512.10247. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_10247.CatalyticTomography
public import Papers.arxiv_2512_10247.Defs
public import Papers.arxiv_2512_10247.GaussianFilter
public import Papers.arxiv_2512_10247.Implementation
public import Papers.arxiv_2512_10247.LiebRobinson
public import Papers.arxiv_2512_10247.LocalHamiltonian
public import Papers.arxiv_2512_10247.Qubitization
public import Papers.arxiv_2512_10247.QueryCircuit
public import Papers.arxiv_2512_10247.SymmetricQPE

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Local Catalytic Ground State Tomography — Algorithm 2 (`arXiv:2512.10247`)

This module formalizes Algorithm 2 (`alg:local`, *Local catalytic ground state tomography*) of
Chi-Fang Chen and Robbie King, *"Catalytic Tomography of Ground States"* (`arXiv:2512.10247`,
Section 3 & Appendix B).

For a geometrically local `q`-body, diameter-`< R` Hamiltonian `H` on the `D`-dimensional cubic
lattice `[L]^D` and a local Hermitian observable `A` with `‖A‖ ≤ 1` supported on `A_supp ⊆ [L]^D`,
running the exact same catalytic circuit from `CatalyticTomography.lean` with controlled Heisenberg
evolution under the spatially truncated Hamiltonian `H_r = H.truncatedHam r A_supp` preserves all
guarantees of Algorithm 1 (block-encoding calls, evolution time, `≤ δ` trace distance, and
`(ε, 1 - δ)` accuracy) using a system-size-independent patch radius `r`.

## Main definitions

* `localRadiusConstGeneral`, `localRadiusConst`: explicit geometric radius constants depending
  only on `(R, q, D)`.
* `IsQubitSupportedOn`: genuine tensor-product qubit support predicate on `Lattice D L → Bool`.
* `pauliXSite`, `pauliYSite`, `pauliZSite`: single-site Pauli operators on `Lattice D L → Bool`.

## Main results

* `lcu_spatial_truncation_le`: discrete Riemann-sum Lieb–Robinson perturbation bound comparing the
  LCU block-encoding under `H_r` against `H`.
* `local_catalytic_ground_state_tomography_general`: Algorithm 2 for any abstract `LocalHamiltonian`
  on an arbitrary finite Hilbert space `ι`, with patch radius
  `O((log(1/δ) + log(1/ε)) / Δ + log(|A_supp| / (δ ε)))`.
* `spectral_gap_le_of_local_qubit_ham`: unconditional spectral-gap upper bound
  `Δ ≤ 3 · siteDegreeBound R D` for any local qubit Hamiltonian on `Lattice D L → Bool`.
* `local_catalytic_ground_state_tomography`: **Algorithm 2 (`alg:local`)** on a qubit lattice,
  achieving the exact verbatim `main.tex:376` patch radius
  `O((log(1/δ) + log(1/ε)) / Δ + log(|A_supp| / δ))`.
-/

public section

namespace Papers.arxiv_2512_10247

open scoped Matrix Matrix.Norms.L2Operator
open Matrix

section DiscreteSpatialTruncation

/-- Elementary factorial tail bound: for every `x ≥ 0` and `ℓ : ℕ`,
`x ^ ℓ / ℓ! ≤ exp (e * x - ℓ)`. -/
theorem pow_div_factorial_le_exp_sub {x : ℝ} (hx : 0 ≤ x) (ℓ : ℕ) :
    x ^ ℓ / (ℓ.factorial : ℝ) ≤ Real.exp (Real.exp 1 * x - (ℓ : ℝ)) := by
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hterm_le : (Real.exp 1 * x) ^ ℓ / (ℓ.factorial : ℝ) ≤ Real.exp (Real.exp 1 * x) := by
    have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg he_pos.le hx) (ℓ + 1)
    have hmem : ℓ ∈ Finset.range (ℓ + 1) := Finset.mem_range.mpr (Nat.lt_succ_self ℓ)
    exact (Finset.single_le_sum (fun m _ ↦ by positivity) hmem).trans hsum
  have hmul : Real.exp (ℓ : ℝ) * (x ^ ℓ / (ℓ.factorial : ℝ)) =
      (Real.exp 1 * x) ^ ℓ / (ℓ.factorial : ℝ) := by
    rw [mul_pow, ← Real.exp_nat_mul, mul_one]; ring
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos (ℓ : ℝ)), mul_comm, hmul]
  exact hterm_le

/-- **Discrete LCU spatial truncation bound**: for a geometrically local Hamiltonian `H`
(`R ≥ 2, q ≥ 1`), Hermitian observable `A` with `‖A‖ ≤ 1` supported on `A_supp` with exact
block-encoding `V_A`, nonnegative filter `f`, `T ≥ 0`, grid parameter `k`, and radius `r` with
`ℓ = r / (R - 1) ≥ 1`, the top-left blocks of `lcuCircuit` under `H_r` and `H` differ by at most
`(1/2) |A_supp| (c T)^ℓ / ℓ!` (independent of `k` and of the normalization weight `Z`). -/
theorem lcu_spatial_truncation_le {D L R q : ℕ} {β ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    (hR : 2 ≤ R) (hq : 1 ≤ q) (H : LocalHamiltonian D L R q ι)
    {A : Matrix ι ι ℂ} {V_A : Matrix (β × ι) (β × ι) ℂ} {b₀ : β}
    {A_supp : Finset (Lattice D L)}
    (hA : A.IsHermitian) (hAnorm : ‖A‖ ≤ 1) (hVA : IsBlockEncoding V_A b₀ A 0)
    (hsupp : H.IsSupportedOn A A_supp)
    {f : ℝ → ℝ} {T : ℝ} {k : ℕ}
    (hf_nn : ∀ t : ℝ, 0 ≤ f t) (hT : 0 ≤ T) (hZ : 0 < riemannSumWeight f T k)
    {r : ℕ} (hr : 1 ≤ r / (R - 1)) :
    let t0 : Fin (2 ^ k) := ⟨0, pow_pos (by norm_num) k⟩
    let a₀ : (Fin (2 ^ k) × (Bool × Bool)) × β := ((t0, (false, false)), b₀)
    ‖topLeftBlock (evalCircuit (H.truncatedHam r A_supp) V_A (lcuCircuit f T k hf_nn hT hZ)) a₀ -
      topLeftBlock (evalCircuit H.ham V_A (lcuCircuit f T k hf_nn hT hZ)) a₀‖ ≤
      (1 / 2 : ℝ) * (A_supp.card : ℝ) *
        (lrConstant R q D * T) ^ (r / (R - 1)) / ((r / (R - 1)).factorial : ℝ) := by
  intro t0 a₀
  set ℓ : ℕ := r / (R - 1)
  have hspec_r := evalCircuit_lcuCircuit_spec (H.isHermitian_truncatedHam r A_supp) hA hVA
    hf_nn hT hZ
  have hspec_H := evalCircuit_lcuCircuit_spec H.isHermitian_ham hA hVA hf_nn hT hZ
  change ‖topLeftBlock (evalCircuit (H.truncatedHam r A_supp) V_A (lcuCircuit f T k hf_nn hT hZ))
      a₀ -
    topLeftBlock (evalCircuit H.ham V_A (lcuCircuit f T k hf_nn hT hZ)) a₀‖ ≤ _
  rw [hspec_r.2.2, hspec_H.2.2, ← smul_sub, ← smul_sub,
    norm_smul, norm_smul, norm_inv, norm_inv, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hZ.le, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hdiff_eq :
      riemannSumOp (H.truncatedHam r A_supp) (((1 / 2 : ℝ) : ℂ) • A) f T k -
        riemannSumOp H.ham (((1 / 2 : ℝ) : ℂ) • A) f T k =
      ((1 / 2 : ℝ) : ℂ) • ∑ j : Fin (2 ^ k),
        ((f (timeGrid T k j) * timeGridStep T k : ℝ) : ℂ) •
          (heisenbergEvol (H.truncatedHam r A_supp) A (timeGrid T k j) -
            heisenbergEvol H.ham A (timeGrid T k j)) := by
    rw [riemannSumOp_eq, riemannSumOp_eq, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsmul : ∀ (K : Matrix ι ι ℂ) (t : ℝ),
        heisenbergEvol K (((1 / 2 : ℝ) : ℂ) • A) t =
          ((1 / 2 : ℝ) : ℂ) • heisenbergEvol K A t := fun K t ↦ by
      rw [heisenbergEvol_eq_mul, heisenbergEvol_eq_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hsmul, hsmul, ← smul_sub, ← smul_sub, smul_comm]
  rw [hdiff_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  set B : ℝ := (A_supp.card : ℝ) * (lrConstant R q D * T) ^ ℓ / (ℓ.factorial : ℝ)
  have hsum_le :
      ‖∑ j : Fin (2 ^ k),
          ((f (timeGrid T k j) * timeGridStep T k : ℝ) : ℂ) •
            (heisenbergEvol (H.truncatedHam r A_supp) A (timeGrid T k j) -
              heisenbergEvol H.ham A (timeGrid T k j))‖ ≤
        (∑ j : Fin (2 ^ k), f (timeGrid T k j) * timeGridStep T k) * B := by
    calc
      ‖∑ j : Fin (2 ^ k),
          ((f (timeGrid T k j) * timeGridStep T k : ℝ) : ℂ) •
            (heisenbergEvol (H.truncatedHam r A_supp) A (timeGrid T k j) -
              heisenbergEvol H.ham A (timeGrid T k j))‖
        ≤ ∑ j : Fin (2 ^ k),
            ‖((f (timeGrid T k j) * timeGridStep T k : ℝ) : ℂ) •
              (heisenbergEvol (H.truncatedHam r A_supp) A (timeGrid T k j) -
                heisenbergEvol H.ham A (timeGrid T k j))‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin (2 ^ k), (f (timeGrid T k j) * timeGridStep T k) * B := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hwt : 0 ≤ f (timeGrid T k j) * timeGridStep T k :=
            mul_nonneg (hf_nn _) (timeGridStep_nonneg hT k)
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hwt]
          refine mul_le_mul_of_nonneg_left ?_ hwt
          have hlr := lieb_robinson_bound hR hq H hAnorm hsupp hr (timeGrid T k j)
          have habs := abs_timeGrid_le hT k j
          have hlr_nn : 0 ≤ lrConstant R q D := (lrConstant_pos hq).le
          exact hlr.trans (by simp only [B, ℓ]; gcongr)
      _ = (∑ j : Fin (2 ^ k), f (timeGrid T k j) * timeGridStep T k) * B := by
          rw [Finset.sum_mul]
  have hcancel : (riemannSumWeight f T k)⁻¹ *
      ((Real.sqrt (2 * Real.pi))⁻¹ *
        ∑ j : Fin (2 ^ k), f (timeGrid T k j) * timeGridStep T k) = 1 := by
    rw [← riemannSumWeight_eq, inv_mul_cancel₀ hZ.ne']
  have hpre : 0 ≤ (riemannSumWeight f T k)⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ * (1 / 2 : ℝ)) := by
    positivity
  calc
    (riemannSumWeight f T k)⁻¹ *
        ((Real.sqrt (2 * Real.pi))⁻¹ *
          ((1 / 2 : ℝ) *
            ‖∑ j : Fin (2 ^ k),
              ((f (timeGrid T k j) * timeGridStep T k : ℝ) : ℂ) •
                (heisenbergEvol (H.truncatedHam r A_supp) A (timeGrid T k j) -
                  heisenbergEvol H.ham A (timeGrid T k j))‖))
      = ((riemannSumWeight f T k)⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ * (1 / 2 : ℝ))) *
          ‖∑ j : Fin (2 ^ k),
            ((f (timeGrid T k j) * timeGridStep T k : ℝ) : ℂ) •
              (heisenbergEvol (H.truncatedHam r A_supp) A (timeGrid T k j) -
                heisenbergEvol H.ham A (timeGrid T k j))‖ := by ring
    _ ≤ ((riemannSumWeight f T k)⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ * (1 / 2 : ℝ))) *
          ((∑ j : Fin (2 ^ k), f (timeGrid T k j) * timeGridStep T k) * B) :=
        mul_le_mul_of_nonneg_left hsum_le hpre
    _ = ((riemannSumWeight f T k)⁻¹ *
          ((Real.sqrt (2 * Real.pi))⁻¹ *
            ∑ j : Fin (2 ^ k), f (timeGrid T k j) * timeGridStep T k)) *
          ((1 / 2 : ℝ) * B) := by ring
    _ = (1 / 2 : ℝ) * B := by rw [hcancel, one_mul]
    _ = (1 / 2 : ℝ) * (A_supp.card : ℝ) * (lrConstant R q D * T) ^ ℓ / (ℓ.factorial : ℝ) := by
        simp only [B]; ring

end DiscreteSpatialTruncation

section GeneralLocalTomography

/-- Explicit geometric radius constant for general abstract `LocalHamiltonian` instances. -/
def localRadiusConstGeneral (R q D : ℕ) : ℝ :=
  ((R - 1 : ℕ) : ℝ) * (330 * lrConstant R q D + 27)

/-- Core reusable construction for Algorithm 2 (`alg:local`): given a geometrically local
Hamiltonian `H` (`R ≥ 2, q ≥ 1`) with `Δ`-gapped ground state `ψ₀` and local Hermitian `A`
(`‖A‖ ≤ 1`, supported on nonempty `A_supp`, exact block-encoding `V_A`), produces a radius `r` and
catalytic tomography circuit evolving ONLY under `H.truncatedHam r A_supp`, with explicit upper
bound `(r : ℝ) ≤ (R - 1) * (330 * lrConstant R q D * ((log(1/δ) + log(1/ε)) / Δ) +
  22 * (log(1/δ) + log(1/ε)) + log(|A_supp| / δ) + 2)`. -/
private theorem local_catalytic_tomography_core {D L R q : ℕ} {β ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    (hR : 2 ≤ R) (hq : 1 ≤ q) (H : LocalHamiltonian D L R q ι)
    {A : Matrix ι ι ℂ} {V_A : Matrix (β × ι) (β × ι) ℂ} {b₀ : β}
    {A_supp : Finset (Lattice D L)} {ψ₀ : EuclideanSpace ℂ ι} {Δ ε δ : ℝ}
    (h : IsGappedGroundState H.ham ψ₀ Δ) (hΔ : 0 < Δ)
    (hA : A.IsHermitian) (hAnorm : ‖A‖ ≤ 1) (hVA : IsBlockEncoding V_A b₀ A 0)
    (hsupp : H.IsSupportedOn A A_supp) (hAsupp_ne : A_supp.Nonempty)
    (hε : 0 < ε) (hε_half : ε ≤ 1 / 2) (hδ : 0 < δ) (hδ_half : δ ≤ 1 / 2) :
    ∃ (r : ℕ) (α : Type) (_ : Fintype α) (_ : DecidableEq α)
      (circ : List (CatalyticStep β α ι)) (a_init : α × β) (est : α × β → ℝ),
      (r : ℝ) ≤ ((R - 1 : ℕ) : ℝ) *
        (330 * lrConstant R q D * ((Real.log (1 / δ) + Real.log (1 / ε)) / Δ) +
          22 * (Real.log (1 / δ) + Real.log (1 / ε)) +
          Real.log ((A_supp.card : ℝ) / δ) + 2) ∧
      (circuitBlockEncodingCalls circ : ℝ) ≤
        catalyticCallsConst * (Real.log (1 / δ) / ε) ∧
      circuitEvolutionTime circ ≤
        catalyticTimeConst *
          (Real.log (1 / δ) * (Real.log (1 / δ) + Real.log (1 / ε)) / (Δ * ε)) ∧
      (let Φ_final := (evalCircuit (H.truncatedHam r A_supp) V_A circ).toEuclideanLin
          (Cslib.Quantum.prodState (Cslib.Quantum.ket a_init) ψ₀)
       Cslib.Quantum.traceDistance
           (Cslib.Quantum.partialTraceLeft (Cslib.Quantum.pureState Φ_final))
           (Cslib.Quantum.pureState ψ₀) ≤ δ ∧
       let _ := Classical.decPred (fun p : α × β ↦ |est p - expectationRe A ψ₀| ≤ ε)
       1 - δ ≤ ∑ p : α × β with |est p - expectationRe A ψ₀| ≤ ε,
         compBasisProb Φ_final p) := by
  let K₁ : ℕ := ⌈16 * Real.log (16 / δ)⌉₊ + 1
  let K₂ : ℕ := ⌈8 * Real.log (2 / δ)⌉₊ + 1
  let M₂ : ℕ := ⌈8 * Real.pi / ε⌉₊ + 1
  let _ : DecidableEq (Fin K₁ → Fin 27) := inferInstance
  let _ : DecidableEq (Fin K₂ → Fin (2 * M₂ + 1)) := inferInstance
  let η : ℝ := δ / (4 * (832 * (K₁ : ℝ) + 16 * (K₂ : ℝ) * (M₂ : ℝ)))
  obtain ⟨hM₂, hM₂_prec, hK₁, hK₂, hη_pos, hη_le, hη_small, hcalls_ub, hlog_η⟩ :=
    catalytic_params_spec hε hε_half hδ hδ_half
  change 0 < η at hη_pos
  change η ≤ 1 / 4 at hη_le
  change Real.log (4 / η) ≤ 22 * (Real.log (1 / δ) + Real.log (1 / ε)) at hlog_η
  obtain ⟨σ, T, k, hσ, hT, hT_bd, hwalk_H⟩ :=
    gaussian_lcu_ground_approx h hΔ hA hAnorm hVA (η_g := η / 2) (by linarith) (by linarith)
  have h2div : 2 / (η / 2) = 4 / η := by field_simp [hη_pos.ne']; ring
  rw [h2div] at hT_bd
  have hT_ub : T ≤ 110 * (Real.log (1 / δ) + Real.log (1 / ε)) / Δ := by
    have h1 : 5 * Real.log (4 / η) / Δ ≤ 5 * (22 * (Real.log (1 / δ) + Real.log (1 / ε))) / Δ :=
      div_le_div_of_nonneg_right (by linarith) hΔ.le
    have h5 : 5 * (22 * (Real.log (1 / δ) + Real.log (1 / ε))) / Δ =
        110 * (Real.log (1 / δ) + Real.log (1 / ε)) / Δ := by ring
    linarith
  have hcard_ge1 : (1 : ℝ) ≤ (A_supp.card : ℝ) := by
    exact_mod_cast Finset.Nonempty.card_pos hAsupp_ne
  have hcard_pos : 0 < (A_supp.card : ℝ) := by linarith
  have hlr_pos : 0 < lrConstant R q D := lrConstant_pos hq
  let ℓ : ℕ := ⌈Real.exp 1 * (lrConstant R q D * T) + Real.log ((A_supp.card : ℝ) / η)⌉₊ + 1
  let r : ℕ := (R - 1) * ℓ
  have hRm1_pos : 0 < R - 1 := by omega
  have hr_div : r / (R - 1) = ℓ := Nat.mul_div_cancel_left ℓ hRm1_pos
  have hr_ge1 : 1 ≤ r / (R - 1) := by rw [hr_div]; omega
  -- Bound the LCU approximation error under `H.truncatedHam r A_supp` by `η`.
  let hZ := riemannSumWeight_pos_of_pos (gaussianFilter_pos hσ) hT k
  let t0 : Fin (2 ^ k) := ⟨0, pow_pos (by norm_num) k⟩
  let a₀ : (Fin (2 ^ k) × (Bool × Bool)) × β := ((t0, (false, false)), b₀)
  have htrunc_err :
      ‖topLeftBlock (evalCircuit (H.truncatedHam r A_supp) V_A
          (lcuCircuit (gaussianFilter σ) T k (gaussianFilter_nonneg hσ.le) hT.le hZ)) a₀ -
        topLeftBlock (evalCircuit H.ham V_A
          (lcuCircuit (gaussianFilter σ) T k (gaussianFilter_nonneg hσ.le) hT.le hZ)) a₀‖ ≤
        η / 2 := by
    have h1 := lcu_spatial_truncation_le hR hq H hA hAnorm hVA hsupp
      (gaussianFilter_nonneg hσ.le) hT.le hZ hr_ge1
    rw [hr_div] at h1
    have hceil_le :
        Real.exp 1 * (lrConstant R q D * T) + Real.log ((A_supp.card : ℝ) / η) ≤ (ℓ : ℝ) := by
      have := Nat.le_ceil
        (Real.exp 1 * (lrConstant R q D * T) + Real.log ((A_supp.card : ℝ) / η))
      simp only [ℓ]; push_cast; linarith
    have hpow_le : (lrConstant R q D * T) ^ ℓ / (ℓ.factorial : ℝ) ≤ η / (A_supp.card : ℝ) := by
      have h2 := pow_div_factorial_le_exp_sub (mul_nonneg hlr_pos.le hT.le) ℓ
      have h3 : Real.exp (Real.exp 1 * (lrConstant R q D * T) - (ℓ : ℝ)) ≤
          Real.exp (-Real.log ((A_supp.card : ℝ) / η)) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_neg, Real.exp_log (div_pos hcard_pos hη_pos), inv_div] at h3
      exact h2.trans h3
    calc
      ‖topLeftBlock (evalCircuit (H.truncatedHam r A_supp) V_A
            (lcuCircuit (gaussianFilter σ) T k (gaussianFilter_nonneg hσ.le) hT.le hZ)) a₀ -
          topLeftBlock (evalCircuit H.ham V_A
            (lcuCircuit (gaussianFilter σ) T k (gaussianFilter_nonneg hσ.le) hT.le hZ)) a₀‖
        ≤ (1 / 2 : ℝ) * (A_supp.card : ℝ) * (lrConstant R q D * T) ^ ℓ / (ℓ.factorial : ℝ) := h1
      _ = ((1 / 2 : ℝ) * (A_supp.card : ℝ)) *
            ((lrConstant R q D * T) ^ ℓ / (ℓ.factorial : ℝ)) := by ring
      _ ≤ ((1 / 2 : ℝ) * (A_supp.card : ℝ)) * (η / (A_supp.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = η / 2 := by field_simp [hcard_pos.ne']
  have hwalk_Hr :
      ‖(topLeftBlock (evalCircuit (H.truncatedHam r A_supp) V_A
          (lcuCircuit (gaussianFilter σ) T k (gaussianFilter_nonneg hσ.le) hT.le hZ))
          a₀).toEuclideanLin ψ₀ -
        (((1 / 2 : ℝ) * expectationRe A ψ₀ : ℝ) : ℂ) • ψ₀‖ ≤ η := by
    let U_Hr := topLeftBlock (evalCircuit (H.truncatedHam r A_supp) V_A
      (lcuCircuit (gaussianFilter σ) T k (gaussianFilter_nonneg hσ.le) hT.le hZ)) a₀
    let U_H := topLeftBlock (evalCircuit H.ham V_A
      (lcuCircuit (gaussianFilter σ) T k (gaussianFilter_nonneg hσ.le) hT.le hZ)) a₀
    have hdiff_vec : ‖U_Hr.toEuclideanLin ψ₀ - U_H.toEuclideanLin ψ₀‖ ≤ η / 2 := by
      rw [← LinearMap.sub_apply, ← map_sub, ← toEuclideanCLM_apply_eq]
      calc
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (U_Hr - U_H) ψ₀‖
          ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (U_Hr - U_H)‖ * ‖ψ₀‖ :=
            (Matrix.toEuclideanCLM (𝕜 := ℂ) _).le_opNorm ψ₀
        _ = ‖U_Hr - U_H‖ * 1 := by rw [Matrix.l2_opNorm_toEuclideanCLM, h.norm_ground]
        _ ≤ (η / 2) * 1 := by gcongr
        _ = η / 2 := mul_one _
    calc
      ‖U_Hr.toEuclideanLin ψ₀ - (((1 / 2 : ℝ) * expectationRe A ψ₀ : ℝ) : ℂ) • ψ₀‖
        = ‖(U_Hr.toEuclideanLin ψ₀ - U_H.toEuclideanLin ψ₀) +
            (U_H.toEuclideanLin ψ₀ - (((1 / 2 : ℝ) * expectationRe A ψ₀ : ℝ) : ℂ) • ψ₀)‖ := by
            abel_nf
      _ ≤ ‖U_Hr.toEuclideanLin ψ₀ - U_H.toEuclideanLin ψ₀‖ +
            ‖U_H.toEuclideanLin ψ₀ - (((1 / 2 : ℝ) * expectationRe A ψ₀ : ℝ) : ℂ) • ψ₀‖ :=
          norm_add_le _ _
      _ ≤ η / 2 + η / 2 := add_le_add hdiff_vec hwalk_H
      _ = η := by ring
  -- Instantiate the catalytic circuit on `H_run = H.truncatedHam r A_supp`.
  let cW := walkCircuit (ι := ι) b₀ (gaussianFilter σ) T k (gaussianFilter_nonneg hσ.le) hT.le hZ
  let circ := catalyticCircuit K₁ K₂ M₂ cW
  let α_full := (Fin K₂ → Fin (2 * M₂ + 1)) ×
    (Bool × ((Fin K₁ → Fin 27) × (Fin (2 ^ k) × (Bool × Bool))))
  let _ : DecidableEq α_full := inferInstance
  let a_init : α_full × β :=
    (((fun _ ↦ ⟨0, Nat.succ_pos _⟩),
      (false, ((fun _ ↦ ⟨0, by norm_num⟩),
        (⟨0, pow_pos (by norm_num) k⟩, (false, false))))), b₀)
  let est : α_full × β → ℝ := fun p ↦ finePhaseEstimator M₂ p.1.1
  obtain ⟨hcalls_eq, htime_le, htd, hprob⟩ :=
    catalytic_tomography_from_lcu (H.isHermitian_truncatedHam r A_supp) hA hAnorm hVA
      h.norm_ground (gaussianFilter_nonneg hσ.le) hT.le hZ hδ hM₂ hM₂_prec hK₁ hK₂ hη_pos.le
      hη_le hη_small hwalk_Hr
  refine ⟨r, α_full, inferInstance, inferInstance, circ, a_init, est, ?_, ?_, ?_, htd, hprob⟩
  · -- Upper bound on the patch radius `r = (R - 1) * ℓ`.
    have hlog_card_η_nn : 0 ≤ Real.log ((A_supp.card : ℝ) / η) :=
      Real.log_nonneg ((one_le_div hη_pos).mpr (by linarith))
    have harg_nn : 0 ≤ Real.exp 1 * (lrConstant R q D * T) + Real.log ((A_supp.card : ℝ) / η) :=
      add_nonneg (by positivity) hlog_card_η_nn
    have hceil_ub := Nat.ceil_lt_add_one harg_nn
    have he_le3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hterm1 : Real.exp 1 * (lrConstant R q D * T) ≤
        330 * lrConstant R q D * ((Real.log (1 / δ) + Real.log (1 / ε)) / Δ) := by
      calc
        Real.exp 1 * (lrConstant R q D * T)
          ≤ 3 * (lrConstant R q D * (110 * (Real.log (1 / δ) + Real.log (1 / ε)) / Δ)) := by
              have hprod : lrConstant R q D * T ≤
                  lrConstant R q D * (110 * (Real.log (1 / δ) + Real.log (1 / ε)) / Δ) :=
                mul_le_mul_of_nonneg_left hT_ub hlr_pos.le
              exact mul_le_mul he_le3 hprod (mul_nonneg hlr_pos.le hT.le) (by norm_num)
        _ = 330 * lrConstant R q D * ((Real.log (1 / δ) + Real.log (1 / ε)) / Δ) := by ring
    have hterm2 : Real.log ((A_supp.card : ℝ) / η) ≤
        Real.log ((A_supp.card : ℝ) / δ) + 22 * (Real.log (1 / δ) + Real.log (1 / ε)) := by
      have hsplit : (A_supp.card : ℝ) / η = ((A_supp.card : ℝ) / δ) * (δ / η) := by
        field_simp [hδ.ne', hη_pos.ne']
      rw [hsplit, Real.log_mul (div_pos hcard_pos hδ).ne' (div_pos hδ hη_pos).ne']
      have hδ_le4 : Real.log (δ / η) ≤ Real.log (4 / η) :=
        Real.log_le_log (div_pos hδ hη_pos) (div_le_div_of_nonneg_right (by linarith) hη_pos.le)
      linarith
    have hℓ_ub : (ℓ : ℝ) ≤
        330 * lrConstant R q D * ((Real.log (1 / δ) + Real.log (1 / ε)) / Δ) +
          22 * (Real.log (1 / δ) + Real.log (1 / ε)) +
          Real.log ((A_supp.card : ℝ) / δ) + 2 := by
      simp only [ℓ]; push_cast; linarith
    have hr_cast : (r : ℝ) = ((R - 1 : ℕ) : ℝ) * (ℓ : ℝ) := by simp [r]
    rw [hr_cast]
    exact mul_le_mul_of_nonneg_left hℓ_ub (Nat.cast_nonneg _)
  · have hcast : (circuitBlockEncodingCalls circ : ℝ) =
        208 * (K₁ : ℝ) + 8 * (K₂ : ℝ) * (M₂ : ℝ) := by
      exact_mod_cast hcalls_eq
    rw [hcast]
    exact hcalls_ub
  · have hlogδ_nn : 0 ≤ Real.log (1 / δ) :=
      Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
    calc
      circuitEvolutionTime circ
        ≤ (208 * (K₁ : ℝ) + 8 * (K₂ : ℝ) * (M₂ : ℝ)) * T := htime_le
      _ ≤ (catalyticCallsConst * (Real.log (1 / δ) / ε)) *
            (110 * (Real.log (1 / δ) + Real.log (1 / ε)) / Δ) :=
          mul_le_mul hcalls_ub hT_ub hT.le
            (mul_nonneg catalyticCallsConst_pos.le (div_nonneg hlogδ_nn hε.le))
      _ = catalyticTimeConst *
            (Real.log (1 / δ) * (Real.log (1 / δ) + Real.log (1 / ε)) / (Δ * ε)) := by
          rw [catalyticCallsConst_eq, catalyticTimeConst_eq]; ring

/-- **Algorithm 2 (general abstract Hilbert-space form)**: for ANY `LocalHamiltonian D L R q ι`
(`R ≥ 2, q ≥ 1`) with `Δ`-gapped ground state `ψ₀` and local Hermitian `A` (`‖A‖ ≤ 1`, supported on
nonempty `A_supp`, exact block-encoding `V_A`), there is a patch radius
`r ≤ localRadiusConstGeneral R q D * ((log(1/δ) + log(1/ε)) / Δ + log(|A_supp| / (δ ε)))`
and an explicit catalytic tomography circuit evolving ONLY under `H.truncatedHam r A_supp`
satisfying all call, evolution-time, trace-distance, and accuracy guarantees of Algorithm 1. -/
theorem local_catalytic_ground_state_tomography_general {D L R q : ℕ} {β ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    (hR : 2 ≤ R) (hq : 1 ≤ q) (H : LocalHamiltonian D L R q ι)
    {A : Matrix ι ι ℂ} {V_A : Matrix (β × ι) (β × ι) ℂ} {b₀ : β}
    {A_supp : Finset (Lattice D L)} {ψ₀ : EuclideanSpace ℂ ι} {Δ ε δ : ℝ}
    (h : IsGappedGroundState H.ham ψ₀ Δ) (hΔ : 0 < Δ)
    (hA : A.IsHermitian) (hAnorm : ‖A‖ ≤ 1) (hVA : IsBlockEncoding V_A b₀ A 0)
    (hsupp : H.IsSupportedOn A A_supp) (hAsupp_ne : A_supp.Nonempty)
    (hε : 0 < ε) (hε_half : ε ≤ 1 / 2) (hδ : 0 < δ) (hδ_half : δ ≤ 1 / 2) :
    ∃ (r : ℕ) (α : Type) (_ : Fintype α) (_ : DecidableEq α)
      (circ : List (CatalyticStep β α ι)) (a_init : α × β) (est : α × β → ℝ),
      (r : ℝ) ≤ localRadiusConstGeneral R q D *
        ((Real.log (1 / δ) + Real.log (1 / ε)) / Δ +
          Real.log ((A_supp.card : ℝ) / (δ * ε))) ∧
      (circuitBlockEncodingCalls circ : ℝ) ≤
        catalyticCallsConst * (Real.log (1 / δ) / ε) ∧
      circuitEvolutionTime circ ≤
        catalyticTimeConst *
          (Real.log (1 / δ) * (Real.log (1 / δ) + Real.log (1 / ε)) / (Δ * ε)) ∧
      (let Φ_final := (evalCircuit (H.truncatedHam r A_supp) V_A circ).toEuclideanLin
          (Cslib.Quantum.prodState (Cslib.Quantum.ket a_init) ψ₀)
       Cslib.Quantum.traceDistance
           (Cslib.Quantum.partialTraceLeft (Cslib.Quantum.pureState Φ_final))
           (Cslib.Quantum.pureState ψ₀) ≤ δ ∧
       let _ := Classical.decPred (fun p : α × β ↦ |est p - expectationRe A ψ₀| ≤ ε)
       1 - δ ≤ ∑ p : α × β with |est p - expectationRe A ψ₀| ≤ ε,
         compBasisProb Φ_final p) := by
  obtain ⟨r, α, hFin, hDec, circ, a_init, est, hr_ub, hcalls, htime, htd, hprob⟩ :=
    local_catalytic_tomography_core hR hq H h hΔ hA hAnorm hVA hsupp hAsupp_ne
      hε hε_half hδ hδ_half
  refine ⟨r, α, hFin, hDec, circ, a_init, est, ?_, hcalls, htime, htd, hprob⟩
  have hcard_ge1 : (1 : ℝ) ≤ (A_supp.card : ℝ) := by
    exact_mod_cast Finset.Nonempty.card_pos hAsupp_ne
  have hlog2_le_δ : Real.log 2 ≤ Real.log (1 / δ) :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ hδ).mpr (by linarith))
  have hlogδ_ge : (1 / 2 : ℝ) ≤ Real.log (1 / δ) := by linarith [Real.log_two_gt_d9]
  have hlogε_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).mpr (by linarith))
  have hlogδ_le_card : Real.log (1 / δ) ≤ Real.log ((A_supp.card : ℝ) / δ) :=
    Real.log_le_log (div_pos zero_lt_one hδ) (div_le_div_of_nonneg_right hcard_ge1 hδ.le)
  have hlog_split : Real.log ((A_supp.card : ℝ) / (δ * ε)) =
      Real.log ((A_supp.card : ℝ) / δ) + Real.log (1 / ε) := by
    have heq : (A_supp.card : ℝ) / (δ * ε) = ((A_supp.card : ℝ) / δ) * (1 / ε) := by
      field_simp [hδ.ne', hε.ne']
    rw [heq, Real.log_mul (div_pos (by linarith) hδ).ne' (div_pos zero_lt_one hε).ne']
  have hlog_card_ε_nn : 0 ≤ Real.log ((A_supp.card : ℝ) / (δ * ε)) := by linarith
  have hgap_nn : 0 ≤ (Real.log (1 / δ) + Real.log (1 / ε)) / Δ := by
    exact div_nonneg (by linarith) hΔ.le
  have hlr_nn : 0 ≤ lrConstant R q D := (lrConstant_pos hq).le
  have hinner :
      330 * lrConstant R q D * ((Real.log (1 / δ) + Real.log (1 / ε)) / Δ) +
        22 * (Real.log (1 / δ) + Real.log (1 / ε)) +
        Real.log ((A_supp.card : ℝ) / δ) + 2 ≤
      (330 * lrConstant R q D + 27) *
        ((Real.log (1 / δ) + Real.log (1 / ε)) / Δ +
          Real.log ((A_supp.card : ℝ) / (δ * ε))) := by
    have h1 : 22 * (Real.log (1 / δ) + Real.log (1 / ε)) +
        Real.log ((A_supp.card : ℝ) / δ) + 2 ≤
        27 * Real.log ((A_supp.card : ℝ) / (δ * ε)) := by linarith
    nlinarith
  unfold localRadiusConstGeneral
  calc
    (r : ℝ) ≤ ((R - 1 : ℕ) : ℝ) *
        (330 * lrConstant R q D * ((Real.log (1 / δ) + Real.log (1 / ε)) / Δ) +
          22 * (Real.log (1 / δ) + Real.log (1 / ε)) +
          Real.log ((A_supp.card : ℝ) / δ) + 2) := hr_ub
    _ ≤ ((R - 1 : ℕ) : ℝ) * ((330 * lrConstant R q D + 27) *
        ((Real.log (1 / δ) + Real.log (1 / ε)) / Δ +
          Real.log ((A_supp.card : ℝ) / (δ * ε)))) :=
        mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg _)
    _ = ((R - 1 : ℕ) : ℝ) * (330 * lrConstant R q D + 27) *
        ((Real.log (1 / δ) + Real.log (1 / ε)) / Δ +
          Real.log ((A_supp.card : ℝ) / (δ * ε))) := by ring

end GeneralLocalTomography

section QubitLatticeLocalTomography

/-- Genuine tensor-product qubit support predicate on `Lattice D L → Bool`:
`M` acts as the identity outside `S` iff (1) `M x y = 0` whenever `x` and `y` disagree at some
site outside `S`, and (2) `M x y` is invariant under simultaneously flipping any qubit outside `S`
in `x` and `y`. -/
def IsQubitSupportedOn {D L : ℕ}
    (M : Matrix (Lattice D L → Bool) (Lattice D L → Bool) ℂ)
    (S : Finset (Lattice D L)) : Prop :=
  (∀ x y : Lattice D L → Bool, (∃ z ∉ S, x z ≠ y z) → M x y = 0) ∧
  (∀ (x y : Lattice D L → Bool) (z : Lattice D L), z ∉ S →
    M (Function.update x z (!x z)) (Function.update y z (!y z)) = M x y)

/-- Characterization of `IsQubitSupportedOn M S`. -/
theorem isQubitSupportedOn_iff {D L : ℕ}
    (M : Matrix (Lattice D L → Bool) (Lattice D L → Bool) ℂ)
    (S : Finset (Lattice D L)) :
    IsQubitSupportedOn M S ↔
      (∀ x y : Lattice D L → Bool, (∃ z ∉ S, x z ≠ y z) → M x y = 0) ∧
      (∀ (x y : Lattice D L → Bool) (z : Lattice D L), z ∉ S →
        M (Function.update x z (!x z)) (Function.update y z (!y z)) = M x y) := by
  rfl

/-- Single-site Pauli `Z` operator on site `x₀` of the qubit lattice `Lattice D L → Bool`. -/
def pauliZSite {D L : ℕ} (x₀ : Lattice D L) :
    Matrix (Lattice D L → Bool) (Lattice D L → Bool) ℂ :=
  Matrix.diagonal fun x ↦ if x x₀ then (-1 : ℂ) else 1

/-- Entry formula for `pauliZSite x₀`. -/
theorem pauliZSite_apply {D L : ℕ} (x₀ : Lattice D L) (x y : Lattice D L → Bool) :
    pauliZSite x₀ x y = if x = y then (if x x₀ then (-1 : ℂ) else 1) else 0 := by
  simp [pauliZSite, Matrix.diagonal_apply]

/-- Single-site Pauli `X` operator on site `x₀` of the qubit lattice `Lattice D L → Bool`. -/
def pauliXSite {D L : ℕ} (x₀ : Lattice D L) :
    Matrix (Lattice D L → Bool) (Lattice D L → Bool) ℂ :=
  Matrix.of fun x y ↦ if y = Function.update x x₀ (!x x₀) then (1 : ℂ) else 0

/-- Entry formula for `pauliXSite x₀`. -/
theorem pauliXSite_apply {D L : ℕ} (x₀ : Lattice D L) (x y : Lattice D L → Bool) :
    pauliXSite x₀ x y = if y = Function.update x x₀ (!x x₀) then (1 : ℂ) else 0 := by
  rfl

/-- Single-site Pauli `Y` operator `Y = -i Z X` on site `x₀` of `Lattice D L → Bool`. -/
def pauliYSite {D L : ℕ} (x₀ : Lattice D L) :
    Matrix (Lattice D L → Bool) (Lattice D L → Bool) ℂ :=
  (-Complex.I) • (pauliZSite x₀ * pauliXSite x₀)

private theorem flip_involutive {D L : ℕ} (x₀ : Lattice D L) (x : Lattice D L → Bool) :
    Function.update (Function.update x x₀ (!x x₀)) x₀
      (!(Function.update x x₀ (!x x₀) x₀)) = x := by
  funext z
  by_cases hz : z = x₀
  · subst hz; simp
  · simp [hz]

private theorem isHermitian_pauliZSite {D L : ℕ} (x₀ : Lattice D L) :
    (pauliZSite x₀).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, pauliZSite, Matrix.diagonal_apply]
  by_cases h : y = x
  · subst h; cases y x₀ <;> simp
  · have h' : x ≠ y := Ne.symm h; simp [h, h']

private theorem pauliZSite_mul_self {D L : ℕ} (x₀ : Lattice D L) :
    pauliZSite x₀ * pauliZSite x₀ = 1 := by
  ext x y
  simp only [pauliZSite, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; cases x x₀ <;> simp
  · simp [h]

private theorem isHermitian_pauliXSite {D L : ℕ} (x₀ : Lattice D L) :
    (pauliXSite x₀).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, pauliXSite, Matrix.of_apply]
  have hiff : x = Function.update y x₀ (!y x₀) ↔ y = Function.update x x₀ (!x x₀) := by
    constructor <;> intro h
    · rw [h, flip_involutive]
    · rw [h, flip_involutive]
  by_cases hy : y = Function.update x x₀ (!x x₀)
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (hiff.mpr hy) hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd hy hn), star_one]
  · simp [hy, mt hiff.mp hy]

private theorem pauliXSite_mul_self {D L : ℕ} (x₀ : Lattice D L) :
    pauliXSite x₀ * pauliXSite x₀ = 1 := by
  ext x y
  simp only [Matrix.mul_apply, pauliXSite, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (Function.update x x₀ (!x x₀))]
  · simp only [↓reduceIte, one_mul, flip_involutive]
    by_cases h : x = y
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro z _ hz; simp [hz]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem pauliZSite_anticomm_pauliXSite {D L : ℕ} (x₀ : Lattice D L) :
    pauliZSite x₀ * pauliXSite x₀ = -(pauliXSite x₀ * pauliZSite x₀) := by
  ext x y
  simp only [pauliZSite, pauliXSite, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply,
    Matrix.neg_apply]
  by_cases hy : y = Function.update x x₀ (!x x₀)
  · subst hy
    simp only [↓reduceIte, mul_one, one_mul, Function.update_self]
    cases x x₀ <;> norm_num
  · simp [hy]

private theorem isHermitian_pauliYSite {D L : ℕ} (x₀ : Lattice D L) :
    (pauliYSite x₀).IsHermitian := by
  rw [Matrix.IsHermitian, pauliYSite, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    (isHermitian_pauliXSite x₀).eq, (isHermitian_pauliZSite x₀).eq]
  have hcomm : pauliXSite x₀ * pauliZSite x₀ = -(pauliZSite x₀ * pauliXSite x₀) := by
    have := pauliZSite_anticomm_pauliXSite x₀
    rw [this, neg_neg]
  rw [hcomm, smul_neg]
  simp [Complex.conj_I]

private theorem pauliYSite_mul_self {D L : ℕ} (x₀ : Lattice D L) :
    pauliYSite x₀ * pauliYSite x₀ = 1 := by
  rw [pauliYSite, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hprod : (pauliZSite x₀ * pauliXSite x₀) * (pauliZSite x₀ * pauliXSite x₀) = -1 := by
    calc
      (pauliZSite x₀ * pauliXSite x₀) * (pauliZSite x₀ * pauliXSite x₀)
        = pauliZSite x₀ * (pauliXSite x₀ * pauliZSite x₀) * pauliXSite x₀ := by
            simp only [Matrix.mul_assoc]
      _ = pauliZSite x₀ * (-(pauliZSite x₀ * pauliXSite x₀)) * pauliXSite x₀ := by
            have hanti : pauliXSite x₀ * pauliZSite x₀ = -(pauliZSite x₀ * pauliXSite x₀) := by
              rw [pauliZSite_anticomm_pauliXSite, neg_neg]
            rw [hanti]
      _ = -((pauliZSite x₀ * pauliZSite x₀) * (pauliXSite x₀ * pauliXSite x₀)) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -1 := by rw [pauliZSite_mul_self, pauliXSite_mul_self, Matrix.one_mul]
  rw [hprod]
  have hI : (-Complex.I) * (-Complex.I) = -1 := by simp
  rw [hI, smul_neg, neg_smul, one_smul, neg_neg]

private theorem pauliZSite_comm_of_not_mem {D L : ℕ} {x₀ : Lattice D L}
    {M : Matrix (Lattice D L → Bool) (Lattice D L → Bool) ℂ}
    {S : Finset (Lattice D L)} (hM : IsQubitSupportedOn M S) (hx₀ : x₀ ∉ S) :
    M * pauliZSite x₀ = pauliZSite x₀ * M := by
  ext x y
  simp only [pauliZSite, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hxy : x x₀ = y x₀
  · rw [hxy, mul_comm]
  · have h0 : M x y = 0 := hM.1 x y ⟨x₀, hx₀, hxy⟩
    simp [h0]

private theorem pauliXSite_comm_of_not_mem {D L : ℕ} {x₀ : Lattice D L}
    {M : Matrix (Lattice D L → Bool) (Lattice D L → Bool) ℂ}
    {S : Finset (Lattice D L)} (hM : IsQubitSupportedOn M S) (hx₀ : x₀ ∉ S) :
    M * pauliXSite x₀ = pauliXSite x₀ * M := by
  ext x y
  simp only [Matrix.mul_apply, pauliXSite, Matrix.of_apply]
  have hL : ∑ z : Lattice D L → Bool,
      M x z * (if y = Function.update z x₀ (!z x₀) then (1 : ℂ) else 0) =
      M x (Function.update y x₀ (!y x₀)) := by
    rw [Finset.sum_eq_single (Function.update y x₀ (!y x₀))]
    · simp
    · intro z _ hz
      have hne : y ≠ Function.update z x₀ (!z x₀) := by
        intro heq; apply hz; rw [heq, flip_involutive]
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR : ∑ z : Lattice D L → Bool,
      (if z = Function.update x x₀ (!x x₀) then (1 : ℂ) else 0) * M z y =
      M (Function.update x x₀ (!x x₀)) y := by
    rw [Finset.sum_eq_single (Function.update x x₀ (!x x₀))]
    · simp
    · intro z _ hz; simp [hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL, hR]
  have hinv := hM.2 x (Function.update y x₀ (!y x₀)) x₀ hx₀
  rw [flip_involutive] at hinv
  exact hinv.symm

private theorem pauliYSite_comm_of_not_mem {D L : ℕ} {x₀ : Lattice D L}
    {M : Matrix (Lattice D L → Bool) (Lattice D L → Bool) ℂ}
    {S : Finset (Lattice D L)} (hM : IsQubitSupportedOn M S) (hx₀ : x₀ ∉ S) :
    M * pauliYSite x₀ = pauliYSite x₀ * M := by
  rw [pauliYSite, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  calc
    M * (pauliZSite x₀ * pauliXSite x₀) = (M * pauliZSite x₀) * pauliXSite x₀ :=
      (Matrix.mul_assoc _ _ _).symm
    _ = (pauliZSite x₀ * M) * pauliXSite x₀ := by rw [pauliZSite_comm_of_not_mem hM hx₀]
    _ = pauliZSite x₀ * (M * pauliXSite x₀) := Matrix.mul_assoc _ _ _
    _ = pauliZSite x₀ * (pauliXSite x₀ * M) := by rw [pauliXSite_comm_of_not_mem hM hx₀]
    _ = (pauliZSite x₀ * pauliXSite x₀) * M := (Matrix.mul_assoc _ _ _).symm

/-- Bloch-sphere inequality for single-site Pauli expectations on any unit qubit-lattice state:
`⟨X_{x₀}⟩² + ⟨Y_{x₀}⟩² + ⟨Z_{x₀}⟩² ≤ 1`. -/
private theorem bloch_sum_sq_le_one {D L : ℕ} (x₀ : Lattice D L)
    {ψ₀ : EuclideanSpace ℂ (Lattice D L → Bool)} (hψ₀ : ‖ψ₀‖ = 1) :
    (expectationRe (pauliXSite x₀) ψ₀) ^ 2 +
      (expectationRe (pauliYSite x₀) ψ₀) ^ 2 +
      (expectationRe (pauliZSite x₀) ψ₀) ^ 2 ≤ 1 := by
  classical
  let flip : (Lattice D L → Bool) → (Lattice D L → Bool) := fun x ↦ Function.update x x₀ (!x x₀)
  let S0 : Finset (Lattice D L → Bool) := Finset.univ.filter fun x ↦ x x₀ = false
  let S1 : Finset (Lattice D L → Bool) := Finset.univ.filter fun x ↦ x x₀ = true
  have hflip_inv : ∀ x, flip (flip x) = x := flip_involutive x₀
  have hsum_split : ∀ g : (Lattice D L → Bool) → ℂ,
      ∑ x : Lattice D L → Bool, g x = ∑ x ∈ S0, (g x + g (flip x)) := fun g ↦ by
    have hunion : (Finset.univ : Finset (Lattice D L → Bool)) = S0 ∪ S1 := by
      ext x; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, S0, S1]
      cases x x₀ <;> simp
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      rw [Finset.mem_filter] at hx0 hx1
      rw [hx0.2] at hx1; exact Bool.false_ne_true hx1.2
    have hbij : ∑ x ∈ S1, g x = ∑ x ∈ S0, g (flip x) := by
      refine (Finset.sum_bij (fun x _ ↦ flip x) ?_ ?_ ?_ ?_).symm
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨Finset.mem_univ _, by simp [flip, hx.2]⟩
      · intro x₁ _ x₂ _ h
        have := congrArg flip h
        simpa [hflip_inv] using this
      · intro y hy
        rw [Finset.mem_filter] at hy
        exact ⟨flip y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [flip, hy.2]⟩,
          hflip_inv y⟩
      · intro _ _; rfl
    rw [hunion, Finset.sum_union hdisj, hbij, Finset.sum_add_distrib]
  set a : ℝ := ∑ x ∈ S0, ‖ψ₀.ofLp x‖ ^ 2
  set b : ℝ := ∑ x ∈ S0, ‖ψ₀.ofLp (flip x)‖ ^ 2
  set w : ℂ := ∑ x ∈ S0, star (ψ₀.ofLp x) * ψ₀.ofLp (flip x)
  have hab : a + b = 1 := by
    have h1 : (∑ x : Lattice D L → Bool, ((‖ψ₀.ofLp x‖ ^ 2 : ℝ) : ℂ)) = (1 : ℂ) := by
      have hsq : ∑ x : Lattice D L → Bool, ‖ψ₀.ofLp x‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, hψ₀, one_pow]
      exact_mod_cast hsq
    rw [hsum_split] at h1
    have hre := congrArg Complex.re h1
    simp only [Complex.re_sum, Complex.add_re, Complex.ofReal_re, Complex.one_re,
      Finset.sum_add_distrib] at hre
    exact hre
  have hZ_eq : expectationRe (pauliZSite x₀) ψ₀ = a - b := by
    refine expectationRe_eq_of_expectation_eq ?_
    rw [expectation_eq_dotProduct, dotProduct]
    have hterm : ∀ x : Lattice D L → Bool,
        star (ψ₀.ofLp x) * (pauliZSite x₀ *ᵥ ψ₀.ofLp) x =
          (if x x₀ then (-1 : ℂ) else 1) * ((‖ψ₀.ofLp x‖ ^ 2 : ℝ) : ℂ) := fun x ↦ by
      simp only [pauliZSite, Matrix.mulVec_diagonal]
      have hnsq : star (ψ₀.ofLp x) * ψ₀.ofLp x = ((‖ψ₀.ofLp x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc
        star (ψ₀.ofLp x) * ((if x x₀ = true then (-1 : ℂ) else 1) * ψ₀.ofLp x)
          = (if x x₀ = true then (-1 : ℂ) else 1) * (star (ψ₀.ofLp x) * ψ₀.ofLp x) := by ring
        _ = (if x x₀ = true then (-1 : ℂ) else 1) * ((‖ψ₀.ofLp x‖ ^ 2 : ℝ) : ℂ) := by
            rw [hnsq]
    simp_rw [Pi.star_apply, hterm]
    rw [hsum_split]
    have hbody : ∀ x ∈ S0,
        (if x x₀ = true then (-1 : ℂ) else 1) * ((‖ψ₀.ofLp x‖ ^ 2 : ℝ) : ℂ) +
          (if flip x x₀ = true then (-1 : ℂ) else 1) * ((‖ψ₀.ofLp (flip x)‖ ^ 2 : ℝ) : ℂ) =
        ((‖ψ₀.ofLp x‖ ^ 2 : ℝ) : ℂ) - ((‖ψ₀.ofLp (flip x)‖ ^ 2 : ℝ) : ℂ) := fun x hx ↦ by
      have hx0 : x x₀ = false := (Finset.mem_filter.mp hx).2
      simp [flip, hx0]; ring
    rw [Finset.sum_congr rfl hbody, Finset.sum_sub_distrib, Complex.ofReal_sub]
    simp [a, b]
  have hX_apply : ∀ x : Lattice D L → Bool,
      (pauliXSite x₀ *ᵥ ψ₀.ofLp) x = ψ₀.ofLp (flip x) := fun x ↦ by
    simp only [Matrix.mulVec, dotProduct, pauliXSite, Matrix.of_apply]
    rw [Finset.sum_eq_single (flip x)]
    · simp [flip]
    · intro z _ hz
      simp only [flip] at hz
      simp [hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hX_eq : expectationRe (pauliXSite x₀) ψ₀ = 2 * w.re := by
    refine expectationRe_eq_of_expectation_eq ?_
    have hX : expectation (pauliXSite x₀) ψ₀ = w + star w := by
      rw [expectation_eq_dotProduct, dotProduct]
      simp_rw [Pi.star_apply, hX_apply]
      rw [hsum_split, Finset.sum_add_distrib]
      congr 1
      rw [star_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hflip_inv, star_mul, star_star, mul_comm]
    rw [hX]
    apply Complex.ext
    · simp; ring
    · simp
  have hY_apply : ∀ x : Lattice D L → Bool,
      (pauliYSite x₀ *ᵥ ψ₀.ofLp) x =
        (-Complex.I * (if x x₀ then (-1 : ℂ) else 1)) * ψ₀.ofLp (flip x) := fun x ↦ by
    simp only [pauliYSite, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec,
      pauliZSite, Matrix.mulVec_diagonal, hX_apply]
    ring
  have hY_eq : expectationRe (pauliYSite x₀) ψ₀ = 2 * w.im := by
    refine expectationRe_eq_of_expectation_eq ?_
    have hY : expectation (pauliYSite x₀) ψ₀ = (-Complex.I) * w + Complex.I * star w := by
      rw [expectation_eq_dotProduct, dotProduct]
      simp_rw [Pi.star_apply, hY_apply]
      rw [hsum_split, Finset.sum_add_distrib]
      have hbody1 : ∑ x ∈ S0,
          star (ψ₀.ofLp x) * ((-Complex.I * (if x x₀ = true then (-1 : ℂ) else 1)) *
            ψ₀.ofLp (flip x)) = (-Complex.I) * w := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx0 : x x₀ = false := (Finset.mem_filter.mp hx).2
        simp only [hx0, Bool.false_eq_true, ↓reduceIte, mul_one]; ring
      have hbody2 : ∑ x ∈ S0,
          star (ψ₀.ofLp (flip x)) * ((-Complex.I * (if flip x x₀ = true then (-1 : ℂ) else 1)) *
            ψ₀.ofLp (flip (flip x))) = Complex.I * star w := by
        rw [star_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx0 : x x₀ = false := (Finset.mem_filter.mp hx).2
        rw [hflip_inv]
        simp only [flip, hx0, Function.update_self, Bool.not_false, ↓reduceIte, mul_neg, mul_one,
          neg_neg, star_mul, star_star]
        ring
      rw [hbody1, hbody2]
    rw [hY]
    apply Complex.ext
    · simp; ring
    · simp
  have hcs : ‖w‖ ^ 2 ≤ a * b := by
    have h1 : ‖w‖ ≤ ∑ x ∈ S0, ‖ψ₀.ofLp x‖ * ‖ψ₀.ofLp (flip x)‖ := by
      calc
        ‖w‖ ≤ ∑ x ∈ S0, ‖star (ψ₀.ofLp x) * ψ₀.ofLp (flip x)‖ := norm_sum_le _ _
        _ = ∑ x ∈ S0, ‖ψ₀.ofLp x‖ * ‖ψ₀.ofLp (flip x)‖ := by
            refine Finset.sum_congr rfl fun x _ ↦ by rw [norm_mul, norm_star]
    have h2 : (∑ x ∈ S0, ‖ψ₀.ofLp x‖ * ‖ψ₀.ofLp (flip x)‖) ^ 2 ≤ a * b :=
      Finset.sum_mul_sq_le_sq_mul_sq S0 (fun x ↦ ‖ψ₀.ofLp x‖) (fun x ↦ ‖ψ₀.ofLp (flip x)‖)
    exact (pow_le_pow_left₀ (norm_nonneg w) h1 2).trans h2
  have hw_sq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hX_eq, hY_eq, hZ_eq]
  nlinarith

/-- **Unconditional spectral-gap upper bound for local qubit Hamiltonians**:
any `Δ`-gapped local qubit Hamiltonian `H : LocalHamiltonian D L R q (Lattice D L → Bool)`
(`1 ≤ L`, `1 ≤ R`) whose terms satisfy `IsQubitSupportedOn (H.term S) S` has spectral gap
`Δ ≤ 3 * siteDegreeBound R D`. -/
theorem spectral_gap_le_of_local_qubit_ham {D L R q : ℕ} (hL : 1 ≤ L) (hR : 1 ≤ R)
    (H : LocalHamiltonian D L R q (Lattice D L → Bool))
    (hqs : ∀ S : Finset (Lattice D L), IsQubitSupportedOn (H.term S) S)
    {ψ₀ : EuclideanSpace ℂ (Lattice D L → Bool)} {Δ : ℝ}
    (h : IsGappedGroundState H.ham ψ₀ Δ) :
    Δ ≤ 3 * (siteDegreeBound R D : ℝ) := by
  let x₀ : Lattice D L := fun _ ↦ ⟨0, by omega⟩
  have hbloch := bloch_sum_sq_le_one x₀ h.norm_ground
  have hex_P : ∃ P : Matrix (Lattice D L → Bool) (Lattice D L → Bool) ℂ,
      P.IsHermitian ∧ P * P = 1 ∧
      (∀ S : Finset (Lattice D L), x₀ ∉ S → H.term S * P = P * H.term S) ∧
      (expectationRe P ψ₀) ^ 2 ≤ 1 / 3 := by
    by_cases hX : (expectationRe (pauliXSite x₀) ψ₀) ^ 2 ≤ 1 / 3
    · exact ⟨pauliXSite x₀, isHermitian_pauliXSite x₀, pauliXSite_mul_self x₀,
        fun S hS ↦ pauliXSite_comm_of_not_mem (hqs S) hS, hX⟩
    · by_cases hY : (expectationRe (pauliYSite x₀) ψ₀) ^ 2 ≤ 1 / 3
      · exact ⟨pauliYSite x₀, isHermitian_pauliYSite x₀, pauliYSite_mul_self x₀,
          fun S hS ↦ pauliYSite_comm_of_not_mem (hqs S) hS, hY⟩
      · exact ⟨pauliZSite x₀, isHermitian_pauliZSite x₀, pauliZSite_mul_self x₀,
          fun S hS ↦ pauliZSite_comm_of_not_mem (hqs S) hS, by linarith⟩
  obtain ⟨P, hPherm, hPsq, hPcomm, hPexp⟩ := hex_P
  have hPunit : P ∈ Matrix.unitaryGroup (Lattice D L → Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hPherm.eq, hPsq]
  have hPnorm : ‖P‖ ≤ 1 := l2_opNorm_unitary_le_one hPunit
  let μ : ℝ := expectationRe P ψ₀
  let ϕ : EuclideanSpace ℂ (Lattice D L → Bool) := P.toEuclideanLin ψ₀ - (μ : ℂ) • ψ₀
  have hinner_ψP : inner ℂ ψ₀ (P.toEuclideanLin ψ₀) = (μ : ℂ) := by
    have hexp : inner ℂ ψ₀ (P.toEuclideanLin ψ₀) = expectation P ψ₀ := by
      rw [expectation_eq_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        Matrix.toLpLin_apply, dotProduct_comm]
    rw [hexp, ← ofReal_expectationRe hPherm ψ₀]
  have hinner_Pψ : inner ℂ (P.toEuclideanLin ψ₀) ψ₀ = (μ : ℂ) := by
    rw [← inner_conj_symm, hinner_ψP, Complex.conj_ofReal]
  have horth : inner ℂ ψ₀ ϕ = 0 := by
    simp only [ϕ, inner_sub_right, inner_smul_right, hinner_ψP, inner_self_eq_norm_sq_to_K,
      h.norm_ground]
    simp
  have hnorm_Pψ : ‖P.toEuclideanLin ψ₀‖ = 1 := by
    rw [norm_toEuclideanLin_of_unitary hPunit, h.norm_ground]
  have hϕ_sq : ‖ϕ‖ ^ 2 = 1 - μ ^ 2 := by
    have h1 : ((‖ϕ‖ ^ 2 : ℝ) : ℂ) = inner ℂ ϕ ϕ := by
      rw [inner_self_eq_norm_sq_to_K]; simp
    have h2 : inner ℂ ϕ ϕ = ((1 - μ ^ 2 : ℝ) : ℂ) := by
      rw [show ϕ = P.toEuclideanLin ψ₀ - (μ : ℂ) • ψ₀ from rfl,
        inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
        inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
        hnorm_Pψ, h.norm_ground, hinner_ψP, hinner_Pψ, Complex.conj_ofReal]
      simp; ring
    exact Complex.ofReal_injective (h1.trans h2)
  have hϕ_ge : (2 / 3 : ℝ) ≤ ‖ϕ‖ ^ 2 := by rw [hϕ_sq]; linarith
  have hgap := h.gap_bound horth
  have hgap_sub : Δ * ‖ϕ‖ ^ 2 ≤
      (inner ℂ ϕ ((H.ham - (groundEnergy h : ℂ) • 1).toEuclideanLin ϕ)).re := by
    have hrew : inner ℂ ϕ ((H.ham - (groundEnergy h : ℂ) • 1).toEuclideanLin ϕ) =
        inner ℂ ϕ (H.ham.toEuclideanLin ϕ) -
          (groundEnergy h : ℂ) * ((‖ϕ‖ ^ 2 : ℝ) : ℂ) := by
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        toEuclideanLin_one_apply, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
        Complex.ofReal_pow]
      rfl
    rw [hrew, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ofReal_re, Complex.ofReal_im]
    linarith
  have hgap_rhs : inner ℂ ϕ ((H.ham - (groundEnergy h : ℂ) • 1).toEuclideanLin ϕ) =
      inner ℂ (P.toEuclideanLin ψ₀) ((H.ham * P - P * H.ham).toEuclideanLin ψ₀) := by
    have hHϕ : (H.ham - (groundEnergy h : ℂ) • 1).toEuclideanLin ϕ =
        (H.ham * P - P * H.ham).toEuclideanLin ψ₀ := by
      simp only [ϕ, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        toEuclideanLin_mul_apply, toEuclideanLin_one_apply, h.toEuclideanLin_ground,
        sub_self, smul_zero, sub_zero]
    rw [hHϕ]
    simp only [ϕ, inner_sub_left, inner_smul_left]
    have hψ_comm : inner ℂ ψ₀ ((H.ham * P - P * H.ham).toEuclideanLin ψ₀) = 0 := by
      have hadj : inner ℂ ψ₀ (H.ham.toEuclideanLin (P.toEuclideanLin ψ₀)) =
          inner ℂ (H.ham.toEuclideanLin ψ₀) (P.toEuclideanLin ψ₀) := by
        have h1 := LinearMap.adjoint_inner_left H.ham.toEuclideanLin (P.toEuclideanLin ψ₀) ψ₀
        rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, H.isHermitian_ham.eq] at h1
        exact h1.symm
      rw [map_sub, LinearMap.sub_apply, inner_sub_right, toEuclideanLin_mul_apply,
        toEuclideanLin_mul_apply, hadj, h.toEuclideanLin_ground, inner_smul_left, map_smul,
        inner_smul_right, Complex.conj_ofReal, sub_self]
    rw [hψ_comm, mul_zero, sub_zero]
  have hcomm_norm : ‖H.ham * P - P * H.ham‖ ≤ 2 * (siteDegreeBound R D : ℝ) := by
    let hit := Finset.univ.filter fun S : Finset (Lattice D L) ↦ x₀ ∈ S ∧ setDiam S < R
    have hsum_eq : H.ham * P - P * H.ham =
        ∑ S ∈ hit, (H.term S * P - P * H.term S) := by
      rw [LocalHamiltonian.ham_eq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      symm
      refine Finset.sum_subset (Finset.subset_univ hit) fun S _ hS ↦ ?_
      simp only [hit, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hS
      rcases hS with hx | hdiam
      · rw [hPcomm S hx, sub_self]
      · rw [H.eq_zero_of_diam_ge S hdiam]; simp
    rw [hsum_eq]
    calc
      ‖∑ S ∈ hit, (H.term S * P - P * H.term S)‖
        ≤ ∑ S ∈ hit, ‖H.term S * P - P * H.term S‖ := norm_sum_le _ _
      _ ≤ ∑ _S ∈ hit, (2 : ℝ) := by
          refine Finset.sum_le_sum fun S _ ↦ ?_
          calc
            ‖H.term S * P - P * H.term S‖
              ≤ ‖H.term S * P‖ + ‖P * H.term S‖ := norm_sub_le _ _
            _ ≤ ‖H.term S‖ * ‖P‖ + ‖P‖ * ‖H.term S‖ :=
                add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
            _ ≤ 1 * 1 + 1 * 1 := add_le_add
                (mul_le_mul (H.norm_le_one S) hPnorm (norm_nonneg _) zero_le_one)
                (mul_le_mul hPnorm (H.norm_le_one S) (norm_nonneg _) zero_le_one)
            _ = 2 := by norm_num
      _ = (hit.card : ℝ) * 2 := by simp
      _ ≤ (siteDegreeBound R D : ℝ) * 2 := by
          gcongr; exact_mod_cast card_subsets_containing_le hR x₀
      _ = 2 * (siteDegreeBound R D : ℝ) := by ring
  have hrhs_ub : (inner ℂ ϕ ((H.ham - (groundEnergy h : ℂ) • 1).toEuclideanLin ϕ)).re ≤
      2 * (siteDegreeBound R D : ℝ) := by
    rw [hgap_rhs]
    calc
      (inner ℂ (P.toEuclideanLin ψ₀) ((H.ham * P - P * H.ham).toEuclideanLin ψ₀)).re
        ≤ ‖inner ℂ (P.toEuclideanLin ψ₀) ((H.ham * P - P * H.ham).toEuclideanLin ψ₀)‖ :=
          Complex.re_le_norm _
      _ ≤ ‖P.toEuclideanLin ψ₀‖ * ‖(H.ham * P - P * H.ham).toEuclideanLin ψ₀‖ :=
          norm_inner_le_norm _ _
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (H.ham * P - P * H.ham) ψ₀‖ := by
          rw [hnorm_Pψ, one_mul, toEuclideanCLM_apply_eq]
      _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (H.ham * P - P * H.ham)‖ * ‖ψ₀‖ :=
          (Matrix.toEuclideanCLM (𝕜 := ℂ) _).le_opNorm ψ₀
      _ = ‖H.ham * P - P * H.ham‖ := by
          rw [Matrix.l2_opNorm_toEuclideanCLM, h.norm_ground, mul_one]
      _ ≤ 2 * (siteDegreeBound R D : ℝ) := hcomm_norm
  by_cases hΔ_nn : 0 ≤ Δ
  · have h1 : Δ * (2 / 3 : ℝ) ≤ Δ * ‖ϕ‖ ^ 2 := mul_le_mul_of_nonneg_left hϕ_ge hΔ_nn
    linarith
  · have hsd : (0 : ℝ) ≤ (siteDegreeBound R D : ℝ) := Nat.cast_nonneg _
    linarith

/-- Explicit geometric radius constant for Algorithm 2 (`alg:local`) on a qubit lattice, depending
only on the interaction geometry `(R, q, D)`. -/
def localRadiusConst (R q D : ℕ) : ℝ :=
  ((R - 1 : ℕ) : ℝ) * (330 * lrConstant R q D + 66 * (siteDegreeBound R D : ℝ) + 5)

/-- **Algorithm 2 (`alg:local`, Local catalytic ground state tomography)** (`main.tex:373–379`):
for a geometrically local `q`-body, diameter-`< R` qubit Hamiltonian `H` on `[L]^D` (`1 ≤ L`,
`2 ≤ R`, `1 ≤ q`) with `Δ`-gapped ground state `|ψ₀⟩` (`Δ > 0`), and a local Hermitian observable
`A` (`‖A‖ ≤ 1`, supported on nonempty `A_supp ⊆ [L]^D`, accessed via exact block-encoding `V_A`),
there exists a patch radius
`r ≤ localRadiusConst R q D * ((log(1/δ) + log(1/ε)) / Δ + log(|A_supp| / δ))`
and an explicit catalytic tomography circuit evolving ONLY under `H.truncatedHam r A_supp`
achieving all call, evolution-time, `≤ δ` trace-distance, and `(ε, 1 - δ)` accuracy guarantees
of Algorithm 1. -/
theorem local_catalytic_ground_state_tomography {D L R q : ℕ} {β : Type*}
    [Fintype β] [DecidableEq β]
    (hL : 1 ≤ L) (hR : 2 ≤ R) (hq : 1 ≤ q)
    (H : LocalHamiltonian D L R q (Lattice D L → Bool))
    (hqs : ∀ S : Finset (Lattice D L), IsQubitSupportedOn (H.term S) S)
    {A : Matrix (Lattice D L → Bool) (Lattice D L → Bool) ℂ}
    {V_A : Matrix (β × (Lattice D L → Bool)) (β × (Lattice D L → Bool)) ℂ} {b₀ : β}
    {A_supp : Finset (Lattice D L)} {ψ₀ : EuclideanSpace ℂ (Lattice D L → Bool)} {Δ ε δ : ℝ}
    (h : IsGappedGroundState H.ham ψ₀ Δ) (hΔ : 0 < Δ)
    (hA : A.IsHermitian) (hAnorm : ‖A‖ ≤ 1) (hVA : IsBlockEncoding V_A b₀ A 0)
    (hsupp : H.IsSupportedOn A A_supp) (hAsupp_ne : A_supp.Nonempty)
    (hε : 0 < ε) (hε_half : ε ≤ 1 / 2) (hδ : 0 < δ) (hδ_half : δ ≤ 1 / 2) :
    ∃ (r : ℕ) (α : Type) (_ : Fintype α) (_ : DecidableEq α)
      (circ : List (CatalyticStep β α (Lattice D L → Bool)))
      (a_init : α × β) (est : α × β → ℝ),
      (r : ℝ) ≤ localRadiusConst R q D *
        ((Real.log (1 / δ) + Real.log (1 / ε)) / Δ + Real.log ((A_supp.card : ℝ) / δ)) ∧
      (circuitBlockEncodingCalls circ : ℝ) ≤
        catalyticCallsConst * (Real.log (1 / δ) / ε) ∧
      circuitEvolutionTime circ ≤
        catalyticTimeConst *
          (Real.log (1 / δ) * (Real.log (1 / δ) + Real.log (1 / ε)) / (Δ * ε)) ∧
      (let Φ_final := (evalCircuit (H.truncatedHam r A_supp) V_A circ).toEuclideanLin
          (Cslib.Quantum.prodState (Cslib.Quantum.ket a_init) ψ₀)
       Cslib.Quantum.traceDistance
           (Cslib.Quantum.partialTraceLeft (Cslib.Quantum.pureState Φ_final))
           (Cslib.Quantum.pureState ψ₀) ≤ δ ∧
       let _ := Classical.decPred (fun p : α × β ↦ |est p - expectationRe A ψ₀| ≤ ε)
       1 - δ ≤ ∑ p : α × β with |est p - expectationRe A ψ₀| ≤ ε,
         compBasisProb Φ_final p) := by
  obtain ⟨r, α, hFin, hDec, circ, a_init, est, hr_ub, hcalls, htime, htd, hprob⟩ :=
    local_catalytic_tomography_core hR hq H h hΔ hA hAnorm hVA hsupp hAsupp_ne
      hε hε_half hδ hδ_half
  refine ⟨r, α, hFin, hDec, circ, a_init, est, ?_, hcalls, htime, htd, hprob⟩
  have hΔ_ub : Δ ≤ 3 * (siteDegreeBound R D : ℝ) :=
    spectral_gap_le_of_local_qubit_ham hL (by omega) H hqs h
  have hcard_ge1 : (1 : ℝ) ≤ (A_supp.card : ℝ) := by
    exact_mod_cast Finset.Nonempty.card_pos hAsupp_ne
  have hlog2_le_δ : Real.log 2 ≤ Real.log (1 / δ) :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ hδ).mpr (by linarith))
  have hlogδ_ge : (1 / 2 : ℝ) ≤ Real.log (1 / δ) := by linarith [Real.log_two_gt_d9]
  have hlogε_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).mpr (by linarith))
  have hlog_card_ge : (1 / 2 : ℝ) ≤ Real.log ((A_supp.card : ℝ) / δ) := by
    have := Real.log_le_log (div_pos zero_lt_one hδ)
      (div_le_div_of_nonneg_right hcard_ge1 hδ.le)
    linarith
  have habsorb : 22 * (Real.log (1 / δ) + Real.log (1 / ε)) ≤
      66 * (siteDegreeBound R D : ℝ) * ((Real.log (1 / δ) + Real.log (1 / ε)) / Δ) := by
    have h1 : (1 : ℝ) ≤ 3 * (siteDegreeBound R D : ℝ) / Δ := (one_le_div hΔ).mpr hΔ_ub
    have hsum_nn : 0 ≤ Real.log (1 / δ) + Real.log (1 / ε) := by linarith
    calc
      22 * (Real.log (1 / δ) + Real.log (1 / ε))
        = 22 * (Real.log (1 / δ) + Real.log (1 / ε)) * 1 := (mul_one _).symm
      _ ≤ 22 * (Real.log (1 / δ) + Real.log (1 / ε)) * (3 * (siteDegreeBound R D : ℝ) / Δ) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = 66 * (siteDegreeBound R D : ℝ) * ((Real.log (1 / δ) + Real.log (1 / ε)) / Δ) := by ring
  have hgap_nn : 0 ≤ (Real.log (1 / δ) + Real.log (1 / ε)) / Δ :=
    div_nonneg (by linarith) hΔ.le
  have hlr_nn : 0 ≤ lrConstant R q D := (lrConstant_pos hq).le
  have hsd_nn : (0 : ℝ) ≤ (siteDegreeBound R D : ℝ) := Nat.cast_nonneg _
  have hinner :
      330 * lrConstant R q D * ((Real.log (1 / δ) + Real.log (1 / ε)) / Δ) +
        22 * (Real.log (1 / δ) + Real.log (1 / ε)) +
        Real.log ((A_supp.card : ℝ) / δ) + 2 ≤
      (330 * lrConstant R q D + 66 * (siteDegreeBound R D : ℝ) + 5) *
        ((Real.log (1 / δ) + Real.log (1 / ε)) / Δ + Real.log ((A_supp.card : ℝ) / δ)) := by
    nlinarith
  unfold localRadiusConst
  calc
    (r : ℝ) ≤ ((R - 1 : ℕ) : ℝ) *
        (330 * lrConstant R q D * ((Real.log (1 / δ) + Real.log (1 / ε)) / Δ) +
          22 * (Real.log (1 / δ) + Real.log (1 / ε)) +
          Real.log ((A_supp.card : ℝ) / δ) + 2) := hr_ub
    _ ≤ ((R - 1 : ℕ) : ℝ) * ((330 * lrConstant R q D + 66 * (siteDegreeBound R D : ℝ) + 5) *
        ((Real.log (1 / δ) + Real.log (1 / ε)) / Δ + Real.log ((A_supp.card : ℝ) / δ))) :=
        mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg _)
    _ = ((R - 1 : ℕ) : ℝ) * (330 * lrConstant R q D + 66 * (siteDegreeBound R D : ℝ) + 5) *
        ((Real.log (1 / δ) + Real.log (1 / ε)) / Δ + Real.log ((A_supp.card : ℝ) / δ)) := by ring

end QubitLatticeLocalTomography

end Papers.arxiv_2512_10247
