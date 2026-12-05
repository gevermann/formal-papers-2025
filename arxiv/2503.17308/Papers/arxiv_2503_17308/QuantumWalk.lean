module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Sun, Mathieu Roget, Giuseppe Di
   Molfetta, Hachem Kadri, "On Quantum Perceptron Learning via Quantum Search",
   arXiv:2503.17308, https://arxiv.org/abs/2503.17308, DOI:
   https://doi.org/10.1007/s42484-026-00406-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Szegedy Quantum Walk, Fixed-Point Amplitude Amplification, and Algorithm 3

Formalization of the quantum Markov chain, Szegedy quantum walk, Grover $\pi / 3$ fixed-point
amplitude amplification, Wocjan–Abeyesinghe state-preparation chaining, exact and approximate
selective phase-shift realizations ($R_{t+1}$ and $\tilde{R}_t$), total variation distance bound,
and swap-test classification overlap from Section 5 (`main.tex:275-395`, Eqn. (7), Algorithm 3) of
Xiaoyu Sun, Mathieu Roget, Giuseppe Di Molfetta, and Hachem Kadri, *On Quantum Perceptron Learning
via Quantum Search* (`arXiv:2503.17308`).

## Main definitions

* `Papers.arxiv_2503_17308.ReversibleMarkovChain`: a finite time-reversible Markov chain with
  stationary distribution satisfying detailed balance (`main.tex:280-282`).
* `Papers.arxiv_2503_17308.quantumSample`, `Papers.arxiv_2503_17308.stationaryState`,
  `Papers.arxiv_2503_17308.IsQuantumUpdate`, and `Papers.arxiv_2503_17308.szegedyWalk`:
  quantum samples, update unitaries (`Eqn. (7)`), and Szegedy walk operator
  `W(P) = (U† S U R_𝒜)²` (`main.tex:280-287`).
* `Papers.arxiv_2503_17308.uniformQuantumSample`: discretized uniform quantum sample
  `|π_t⟩' = |𝒫_{t,ε}|^{-1/2} ∑_{w ∈ 𝒫_{t,ε}} |w⟩` (`main.tex:291`).
* `Papers.arxiv_2503_17308.phaseShiftPiThirdEquiv` and
  `Papers.arxiv_2503_17308.groverPiThirdIter`: selective $\pi / 3$ phase shift
  `R_v = e^{iπ/3} Π_v + Π_v^⊥` and recursive fixed-point amplitude amplification (`main.tex:300`).
* `Papers.arxiv_2503_17308.exactPhaseShiftFromOracle` and
  `Papers.arxiv_2503_17308.approxPhaseShift`: oracle/circuit realizations of `R_{t+1}` and
  `R̃_t` (`main.tex:305-328`).
* `Papers.arxiv_2503_17308.tvDist` and `Papers.arxiv_2503_17308.swapTestOp`: total variation
  distance and swap test (`main.tex:389, 393-394`).

## Main results

* `Papers.arxiv_2503_17308.exists_quantumUpdate`: existence of a unitary quantum update for
  every finite reversible Markov chain.
* `Papers.arxiv_2503_17308.szegedyWalk_stationaryState`,
  `Papers.arxiv_2503_17308.szegedyWalk_eigenvector_of_discriminant`, and
  `Papers.arxiv_2503_17308.szegedy_phase_gap_ge`: eigenvalue `1` on `|π⟩`, discriminant
  eigenvalue lift `e^{±2i arccos λ}`, and quadratic phase-gap bound `Δ(P) ≥ 2√δ(P)`
  (`main.tex:282-287`).
* `Papers.arxiv_2503_17308.uniformQuantumSample_overlap`:
  `|⟨π_t | π_{t+1}⟩|² = |𝒫_{t+1}| / |𝒫_t|` (`main.tex:296-297`).
* `Papers.arxiv_2503_17308.groverPiThird_step_overlap`,
  `Papers.arxiv_2503_17308.groverPiThirdIter_overlap`, and
  `Papers.arxiv_2503_17308.wocjan_abeyesinghe_chaining`: Grover $\pi / 3$ amplification
  `1 - (1 - p)^{3^k}` with `3^k - 1` phase shifts and `O(r log(r / ε₁))` chaining
  (`main.tex:300-303`).
* `Papers.arxiv_2503_17308.exactPhaseShiftFromOracle_apply` and
  `Papers.arxiv_2503_17308.approxPhaseShift_error_le`: exact `R_{t+1}` and `√ε₂` error bound
  for `R̃_t` (`main.tex:305-328`).
* `Papers.arxiv_2503_17308.tvDist_le_norm_sub` and `Papers.arxiv_2503_17308.swapTest_prob_zero`:
  `D(π, π̃) ≤ ‖φ - ψ‖` and swap-test probability `(1 + |⟨φ | ψ⟩|²) / 2` (`main.tex:389, 394`).
-/

public section

namespace Papers.arxiv_2503_17308

open scoped InnerProductSpace
open Matrix

/-! ### Reversible Markov Chains and Szegedy Quantum Walk (`main.tex:279-288`, Eqn. (7)) -/

/-- A finite time-reversible Markov chain with transition matrix `P` and stationary distribution
`π` satisfying detailed balance `π x * P x y = π y * P y x` (`main.tex:280-282`). -/
@[ext]
structure ReversibleMarkovChain (Ω : Type*) [Fintype Ω] where
  /-- Transition probability `p_{xy}` from `x` to `y`. -/
  P : Ω → Ω → ℝ
  /-- Stationary probability distribution `π`. -/
  π : Ω → ℝ
  /-- Transition probabilities are nonnegative. -/
  P_nonneg : ∀ x y, 0 ≤ P x y
  /-- Rows of `P` sum to `1`. -/
  P_sum_one : ∀ x, ∑ y, P x y = 1
  /-- Stationary probabilities are nonnegative. -/
  π_nonneg : ∀ x, 0 ≤ π x
  /-- Stationary distribution sums to `1`. -/
  π_sum_one : ∑ x, π x = 1
  /-- Detailed balance: `π_x p_{xy} = π_y p_{yx}`. -/
  detailed_balance : ∀ x y, π x * P x y = π y * P y x

namespace ReversibleMarkovChain

variable {Ω : Type*} [Fintype Ω] (M : ReversibleMarkovChain Ω)

/-- Detailed balance implies stationarity: `∑_x π_x p_{xy} = π_y`. -/
theorem stationary (y : Ω) : ∑ x, M.π x * M.P x y = M.π y := by
  calc ∑ x, M.π x * M.P x y
      = ∑ x, M.π y * M.P y x := Finset.sum_congr rfl fun x _ ↦ M.detailed_balance x y
    _ = M.π y * ∑ x, M.P y x := (Finset.mul_sum _ _ _).symm
    _ = M.π y := by rw [M.P_sum_one y, mul_one]

/-- The symmetric discriminant matrix `D_{xy} = √(p_{xy} p_{yx})` of `M`. -/
noncomputable def discriminant : Matrix Ω Ω ℝ :=
  fun x y ↦ Real.sqrt (M.P x y * M.P y x)

/-- Entrywise formula for `M.discriminant`. -/
theorem discriminant_apply (x y : Ω) : M.discriminant x y = Real.sqrt (M.P x y * M.P y x) := by
  rfl

/-- The discriminant matrix is symmetric. -/
theorem discriminant_symm (x y : Ω) : M.discriminant x y = M.discriminant y x := by
  simp only [discriminant, mul_comm]

end ReversibleMarkovChain

/-- The quantum sample `|f⟩ = ∑_x √(f x) |x⟩` of a nonnegative real function `f` on `Ω`
(`main.tex:282`). -/
noncomputable def quantumSample {Ω : Type*} (f : Ω → ℝ) : EuclideanSpace ℂ Ω :=
  WithLp.toLp 2 fun x ↦ (Real.sqrt (f x) : ℂ)

/-- Any probability distribution yields a unit-norm quantum sample (`main.tex:282`). -/
theorem norm_quantumSample {Ω : Type*} [Fintype Ω] {f : Ω → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∑ x, f x = 1) :
    ‖quantumSample f‖ = 1 := by
  have hsq : ‖quantumSample f‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ x : Ω, ‖(quantumSample f).ofLp x‖ ^ 2 = f x := fun x ↦ by
      simp only [quantumSample, PiLp.toLp_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (hf0 x)]
    simp_rw [hterm, hf1]
  nlinarith [norm_nonneg (quantumSample f)]

/-- The lifted stationary state `|π⟩ = |π⟩' |0⟩ ∈ ℂ^Ω ⊗ ℂ^Ω` with reference state `zero : Ω`
(`main.tex:282`). -/
noncomputable def stationaryState {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (M : ReversibleMarkovChain Ω) (zero : Ω) : EuclideanSpace ℂ (Ω × Ω) :=
  WithLp.toLp 2 fun p ↦ if p.2 = zero then (Real.sqrt (M.π p.1) : ℂ) else 0

/-- The stationary state `|π⟩ = |π⟩' |0⟩` has unit norm (`main.tex:282`). -/
theorem norm_stationaryState {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (M : ReversibleMarkovChain Ω) (zero : Ω) :
    ‖stationaryState M zero‖ = 1 := by
  have hsq : ‖stationaryState M zero‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hinner : ∀ x : Ω, ∑ y : Ω, ‖(stationaryState M zero).ofLp (x, y)‖ ^ 2 = M.π x := by
      intro x
      rw [Finset.sum_eq_single zero]
      · simp only [stationaryState, PiLp.toLp_apply, ↓reduceIte, Complex.norm_real,
          Real.norm_eq_abs, sq_abs, Real.sq_sqrt (M.π_nonneg x)]
      · intro y _ hy
        simp [stationaryState, hy]
      · simp
    simp_rw [hinner, M.π_sum_one]
  nlinarith [norm_nonneg (stationaryState M zero)]

/-- The swap unitary `S |x, y⟩ = |y, x⟩` on `ℂ^Ω ⊗ ℂ^Ω` (`main.tex:287`). -/
noncomputable def swapOp (Ω : Type*) [Fintype Ω] :
    EuclideanSpace ℂ (Ω × Ω) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × Ω) where
  toFun ψ := WithLp.toLp 2 fun p ↦ ψ.ofLp (p.2, p.1)
  invFun ψ := WithLp.toLp 2 fun p ↦ ψ.ofLp (p.2, p.1)
  left_inv ψ := by ext p; rfl
  right_inv ψ := by ext p; rfl
  map_add' _ _ := by ext p; rfl
  map_smul' _ _ := by ext p; rfl
  norm_map' ψ := by
    have hsq : ‖WithLp.toLp 2 (fun p : Ω × Ω ↦ ψ.ofLp (p.2, p.1))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_equiv (Equiv.prodComm Ω Ω) (fun _ ↦ by simp) (fun _ _ ↦ rfl)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- `swapOp` is an involution: `S (S ψ) = ψ`. -/
theorem swapOp_swapOp {Ω : Type*} [Fintype Ω] (ψ : EuclideanSpace ℂ (Ω × Ω)) :
    swapOp Ω (swapOp Ω ψ) = ψ := by
  ext p
  rfl

/-- `swapOp` is coordinate-swapping. -/
theorem swapOp_apply {Ω : Type*} [Fintype Ω] (ψ : EuclideanSpace ℂ (Ω × Ω)) (p : Ω × Ω) :
    (swapOp Ω ψ).ofLp p = ψ.ofLp (p.2, p.1) := by
  rfl

/-- Reflection `R_𝒜 = 2 Π_𝒜 - I` about `𝒜 = span{|x⟩|0⟩ : x ∈ Ω}` (`main.tex:280, 287`). -/
noncomputable def reflectionA (Ω : Type*) [Fintype Ω] [DecidableEq Ω] (zero : Ω) :
    EuclideanSpace ℂ (Ω × Ω) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × Ω) where
  toFun ψ := WithLp.toLp 2 fun p ↦ (if p.2 = zero then (1 : ℂ) else -1) * ψ.ofLp p
  invFun ψ := WithLp.toLp 2 fun p ↦ (if p.2 = zero then (1 : ℂ) else -1) * ψ.ofLp p
  left_inv ψ := by
    ext p
    dsimp only [PiLp.toLp_apply]
    by_cases h : p.2 = zero <;> simp [h]
  right_inv ψ := by
    ext p
    dsimp only [PiLp.toLp_apply]
    by_cases h : p.2 = zero <;> simp [h]
  map_add' _ _ := by ext p; simp [mul_add]
  map_smul' _ _ := by ext p; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  norm_map' ψ := by
    have hsq : ‖WithLp.toLp 2 (fun p : Ω × Ω ↦
        (if p.2 = zero then (1 : ℂ) else -1) * ψ.ofLp p)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [PiLp.toLp_apply, norm_mul]
      by_cases h : p.2 = zero <;> simp [h]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Coordinate action of `reflectionA`. -/
theorem reflectionA_apply {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (zero : Ω)
    (ψ : EuclideanSpace ℂ (Ω × Ω)) (p : Ω × Ω) :
    (reflectionA Ω zero ψ).ofLp p = (if p.2 = zero then (1 : ℂ) else -1) * ψ.ofLp p := by
  rfl

/-- **Equation (7)** (`main.tex:284-286`): a unitary operator `U` on
`ℂ^Ω ⊗ ℂ^Ω` is a quantum update for `M` if `U |x⟩|0⟩ = |x⟩ ∑_y √(p_{xy}) |y⟩` for all `x ∈ Ω`. -/
def IsQuantumUpdate {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (M : ReversibleMarkovChain Ω) (zero : Ω)
    (U : EuclideanSpace ℂ (Ω × Ω) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × Ω)) : Prop :=
  ∀ x : Ω, U (Cslib.Quantum.ket (x, zero)) =
    WithLp.toLp 2 fun p : Ω × Ω ↦ if p.1 = x then (Real.sqrt (M.P x p.2) : ℂ) else 0

/-- Every finite reversible Markov chain admits a unitary quantum update satisfying Eqn. (7). -/
theorem exists_quantumUpdate {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (M : ReversibleMarkovChain Ω) (zero : Ω) :
    ∃ U : EuclideanSpace ℂ (Ω × Ω) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × Ω),
      IsQuantumUpdate M zero U := by
  have hex : ∀ x : Ω, ∃ Q : EuclideanSpace ℂ Ω ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω,
      Q (Cslib.Quantum.ket zero) = quantumSample (M.P x) := by
    intro x
    let e : EuclideanSpace ℂ Ω := Cslib.Quantum.ket zero
    let v : EuclideanSpace ℂ Ω := quantumSample (M.P x)
    have he : ‖e‖ = 1 := Cslib.Quantum.norm_ket zero
    have hv : ‖v‖ = 1 := norm_quantumSample (M.P_nonneg x) (M.P_sum_one x)
    by_cases hev : e = v
    · exact ⟨LinearIsometryEquiv.refl ℂ _, hev⟩
    · let w : EuclideanSpace ℂ Ω := e - v
      have hw : w ≠ 0 := sub_ne_zero.mpr hev
      have hw2_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
      have hw2_ne : ((‖w‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw2_pos.ne'
      have hww : ⟪w, w⟫_ℂ = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
        rfl
      let c : ℂ := (2 : ℂ) / ((‖w‖ ^ 2 : ℝ) : ℂ)
      have hc_conj : starRingEnd ℂ c = c := by
        simp only [c, map_div₀, map_ofNat, Complex.conj_ofReal]
      have hcw : c * ⟪w, w⟫_ℂ = 2 := by
        simp only [c, hww]
        field_simp [hw2_ne]
      let Q : EuclideanSpace ℂ Ω ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω :=
        { toFun := fun u ↦ u - (c * ⟪w, u⟫_ℂ) • w
          invFun := fun u ↦ u - (c * ⟪w, u⟫_ℂ) • w
          left_inv := fun u ↦ by
            dsimp only
            rw [inner_sub_right, inner_smul_right, mul_sub, ← mul_assoc, mul_comm c (c * _),
              mul_assoc, hcw]
            module
          right_inv := fun u ↦ by
            dsimp only
            rw [inner_sub_right, inner_smul_right, mul_sub, ← mul_assoc, mul_comm c (c * _),
              mul_assoc, hcw]
            module
          map_add' := fun u₁ u₂ ↦ by simp only [inner_add_right, mul_add, add_smul]; abel
          map_smul' := fun a u ↦ by
            simp only [inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]
            congr 2; ring
          norm_map' := fun u ↦ by
            have hK : ⟪u - (c * ⟪w, u⟫_ℂ) • w, u - (c * ⟪w, u⟫_ℂ) • w⟫_ℂ = ⟪u, u⟫_ℂ := by
              rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
                inner_smul_right, inner_smul_left, inner_smul_right, map_mul, hc_conj,
                ← inner_conj_symm u w]
              linear_combination (starRingEnd ℂ ⟪w, u⟫_ℂ * (c * ⟪w, u⟫_ℂ)) * hcw
            rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hK
            have hsq : ‖u - (c * ⟪w, u⟫_ℂ) • w‖ ^ 2 = ‖u‖ ^ 2 :=
              Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using hK)
            exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
      refine ⟨Q, ?_⟩
      -- Since `⟪e, v⟫ = √(P x zero)` is real, `⟪w, e⟫ = ‖w‖² / 2`, so `c * ⟪w, e⟫ = 1`.
      have hev_real : ⟪e, v⟫_ℂ = (Real.sqrt (M.P x zero) : ℂ) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, e, v, Cslib.Quantum.ket_apply, quantumSample, PiLp.toLp_apply,
          Pi.star_apply, RCLike.star_def]
        rw [Finset.sum_eq_single zero]
        · simp
        · intro y _ hy; simp [hy]
        · simp
      have hve_eq : ⟪v, e⟫_ℂ = ⟪e, v⟫_ℂ := by
        rw [← inner_conj_symm v e, hev_real, Complex.conj_ofReal]
      have hee : ⟪e, e⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he]; norm_num
      have hvv : ⟪v, v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; norm_num
      have hwe : 2 * ⟪w, e⟫_ℂ = ⟪w, w⟫_ℂ := by
        simp only [w, inner_sub_left, inner_sub_right, hee, hvv, hve_eq]
        ring
      have hce : c * ⟪w, e⟫_ℂ = 1 := by
        have h1 : 2 * (c * ⟪w, e⟫_ℂ) = 2 := by
          rw [mul_left_comm, hwe, hcw]
        exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (by simpa using h1)
      change e - (c * ⟪w, e⟫_ℂ) • w = v
      rw [hce, one_smul]
      simp [w]
  choose Q hQ using hex
  let slice : Ω → EuclideanSpace ℂ (Ω × Ω) →ₗ[ℂ] EuclideanSpace ℂ Ω := fun x ↦
    { toFun := fun ψ ↦ WithLp.toLp 2 fun y ↦ ψ.ofLp (x, y)
      map_add' := fun _ _ ↦ by ext y; rfl
      map_smul' := fun _ _ ↦ by ext y; rfl }
  let U : EuclideanSpace ℂ (Ω × Ω) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × Ω) :=
    { toFun := fun ψ ↦ WithLp.toLp 2 fun p ↦ (Q p.1 (slice p.1 ψ)).ofLp p.2
      invFun := fun ψ ↦ WithLp.toLp 2 fun p ↦ ((Q p.1).symm (slice p.1 ψ)).ofLp p.2
      left_inv := fun ψ ↦ by
        ext ⟨x, y⟩
        have hs : slice x (WithLp.toLp 2 fun p : Ω × Ω ↦ (Q p.1 (slice p.1 ψ)).ofLp p.2) =
            Q x (slice x ψ) := by ext z; rfl
        simp only [hs, LinearIsometryEquiv.symm_apply_apply]
        rfl
      right_inv := fun ψ ↦ by
        ext ⟨x, y⟩
        have hs : slice x (WithLp.toLp 2 fun p : Ω × Ω ↦ ((Q p.1).symm (slice p.1 ψ)).ofLp p.2) =
            (Q x).symm (slice x ψ) := by ext z; rfl
        simp only [hs, LinearIsometryEquiv.apply_symm_apply]
        rfl
      map_add' := fun ψ φ ↦ by
        ext ⟨x, y⟩
        simp only [PiLp.add_apply, map_add]
      map_smul' := fun c ψ ↦ by
        ext ⟨x, y⟩
        simp only [PiLp.smul_apply, map_smul, RingHom.id_apply]
      norm_map' := fun ψ ↦ by
        have hsq : ‖WithLp.toLp 2 (fun p : Ω × Ω ↦ (Q p.1 (slice p.1 ψ)).ofLp p.2)‖ ^ 2 =
            ‖ψ‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
            Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have h1 := congrArg (· ^ 2) ((Q x).norm_map (slice x ψ))
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h1
          exact h1
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  refine ⟨U, fun x ↦ ?_⟩
  ext ⟨x', y⟩
  change (Q x' (slice x' (Cslib.Quantum.ket (x, zero)))).ofLp y =
    if x' = x then (Real.sqrt (M.P x y) : ℂ) else 0
  by_cases hxx : x' = x
  · subst hxx
    have hs : slice x' (Cslib.Quantum.ket (x', zero)) = Cslib.Quantum.ket zero := by
      ext z
      simp [slice, Cslib.Quantum.ket_apply]
    rw [hs, hQ x']
    simp [quantumSample]
  · have hs : slice x' (Cslib.Quantum.ket (x, zero)) = 0 := by
      ext z
      simp [slice, Cslib.Quantum.ket_apply, hxx]
    rw [hs, map_zero]
    simp [hxx]

/-- Half-step `H = U† S U R_𝒜` of the conjugated Szegedy quantum walk (`main.tex:287`). -/
noncomputable def szegedyHalfStep {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (zero : Ω)
    (U : EuclideanSpace ℂ (Ω × Ω) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × Ω)) :
    EuclideanSpace ℂ (Ω × Ω) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × Ω) :=
  (reflectionA Ω zero).trans (U.trans ((swapOp Ω).trans U.symm))

/-- The conjugated Szegedy quantum walk operator `W(P) = (U† S U R_𝒜)²` (`main.tex:287`). -/
noncomputable def szegedyWalk {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (zero : Ω)
    (U : EuclideanSpace ℂ (Ω × Ω) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × Ω)) :
    EuclideanSpace ℂ (Ω × Ω) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × Ω) :=
  (szegedyHalfStep zero U).trans (szegedyHalfStep zero U)

/-- Action of a quantum update `U` on any state `|v⟩|0⟩` supported in `𝒜`. -/
private lemma quantumUpdate_apply_in_A {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {M : ReversibleMarkovChain Ω} {zero : Ω}
    {U : EuclideanSpace ℂ (Ω × Ω) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × Ω)}
    (hU : IsQuantumUpdate M zero U) (v : Ω → ℂ) :
    U (WithLp.toLp 2 fun p : Ω × Ω ↦ if p.2 = zero then v p.1 else 0) =
      WithLp.toLp 2 fun p : Ω × Ω ↦ v p.1 * (Real.sqrt (M.P p.1 p.2) : ℂ) := by
  have hdecomp :
      (WithLp.toLp 2 fun p : Ω × Ω ↦ if p.2 = zero then v p.1 else 0) =
        ∑ x : Ω, v x • Cslib.Quantum.ket (x, zero) := by
    ext ⟨x', y⟩
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      Cslib.Quantum.ket_apply, Prod.mk.injEq]
    rw [Finset.sum_eq_single x']
    · by_cases hy : y = zero <;> simp [hy]
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  rw [hdecomp, map_sum]
  ext ⟨x', y⟩
  simp only [map_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single x']
  · rw [hU x']; simp
  · intro x _ hx
    rw [hU x]; simp [Ne.symm hx]
  · simp

/-- **Stationary state invariance** (`main.tex:282`): `|π⟩ = |π⟩'|0⟩` is an eigenvalue-`1`
eigenvector of both `U† S U R_𝒜` and `W(P) = (U† S U R_𝒜)²`. -/
theorem szegedyWalk_stationaryState {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {M : ReversibleMarkovChain Ω} {zero : Ω}
    {U : EuclideanSpace ℂ (Ω × Ω) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × Ω)}
    (hU : IsQuantumUpdate M zero U) :
    szegedyHalfStep zero U (stationaryState M zero) = stationaryState M zero ∧
      szegedyWalk zero U (stationaryState M zero) = stationaryState M zero := by
  have hR : reflectionA Ω zero (stationaryState M zero) = stationaryState M zero := by
    ext ⟨x, y⟩
    simp only [reflectionA_apply, stationaryState, PiLp.toLp_apply]
    by_cases hy : y = zero <;> simp [hy]
  have hUπ : U (stationaryState M zero) =
      WithLp.toLp 2 fun p : Ω × Ω ↦ (Real.sqrt (M.π p.1 * M.P p.1 p.2) : ℂ) := by
    have h1 := quantumUpdate_apply_in_A hU (fun x ↦ (Real.sqrt (M.π x) : ℂ))
    rw [show stationaryState M zero = WithLp.toLp 2 fun p : Ω × Ω ↦
        if p.2 = zero then (Real.sqrt (M.π p.1) : ℂ) else 0 from rfl, h1]
    ext ⟨x, y⟩
    simp only [← Complex.ofReal_mul, Real.sqrt_mul (M.π_nonneg x)]
  have hSU : swapOp Ω (U (stationaryState M zero)) = U (stationaryState M zero) := by
    rw [hUπ]
    ext ⟨x, y⟩
    simp only [swapOp_apply, M.detailed_balance y x]
  have hhalf : szegedyHalfStep zero U (stationaryState M zero) = stationaryState M zero := by
    simp only [szegedyHalfStep, LinearIsometryEquiv.trans_apply, hR, hSU,
      LinearIsometryEquiv.symm_apply_apply]
  refine ⟨hhalf, ?_⟩
  simp only [szegedyWalk, LinearIsometryEquiv.trans_apply, hhalf]

/-- **Szegedy spectral lift** (`main.tex:287`): every nonzero real eigenvector `v` of the
discriminant matrix `D_{xy} = √(p_{xy} p_{yx})` with eigenvalue `λ ∈ (-1, 1)` produces explicit
nonzero eigenvectors `η_±` of `W(P)` with eigenvalues `e^{∓2i arccos λ}`. -/
theorem szegedyWalk_eigenvector_of_discriminant {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {M : ReversibleMarkovChain Ω} {zero : Ω}
    {U : EuclideanSpace ℂ (Ω × Ω) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × Ω)}
    (hU : IsQuantumUpdate M zero U) {v : Ω → ℝ} (hv : v ≠ 0) {lam : ℝ}
    (hlam_gt : -1 < lam) (hlam_lt : lam < 1)
    (heig : M.discriminant *ᵥ v = lam • v) :
    ∃ ηPlus ηMinus : EuclideanSpace ℂ (Ω × Ω),
      ηPlus ≠ 0 ∧ ηMinus ≠ 0 ∧
      szegedyWalk zero U ηPlus =
        Complex.exp (-2 * Complex.I * (Real.arccos lam : ℂ)) • ηPlus ∧
      szegedyWalk zero U ηMinus =
        Complex.exp (2 * Complex.I * (Real.arccos lam : ℂ)) • ηMinus := by
  let φ : EuclideanSpace ℂ (Ω × Ω) :=
    WithLp.toLp 2 fun p ↦ if p.2 = zero then (v p.1 : ℂ) else 0
  let ψ : EuclideanSpace ℂ (Ω × Ω) := U.symm (swapOp Ω (U φ))
  have hRφ : reflectionA Ω zero φ = φ := by
    ext ⟨x, y⟩
    simp only [reflectionA_apply, φ]
    by_cases hy : y = zero <;> simp [hy]
  have hHφ : szegedyHalfStep zero U φ = ψ := by
    simp only [szegedyHalfStep, LinearIsometryEquiv.trans_apply, hRφ, ψ]
  -- Compute `ψ` on the `𝒜`-subspace (`p.2 = zero`) via inner products with `|x, 0⟩`.
  have hψ_zero : ∀ x : Ω, ψ.ofLp (x, zero) = (lam : ℂ) * (v x : ℂ) := by
    intro x
    have hinner1 : ⟪Cslib.Quantum.ket (x, zero), ψ⟫_ℂ = ψ.ofLp (x, zero) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, Cslib.Quantum.ket_apply]
      rw [Finset.sum_eq_single (x, zero)]
      · simp
      · intro p _ hp; simp [hp]
      · simp
    rw [← hinner1]
    have hinner2 : ⟪Cslib.Quantum.ket (x, zero), ψ⟫_ℂ =
        ⟪U (Cslib.Quantum.ket (x, zero)), swapOp Ω (U φ)⟫_ℂ := by
      dsimp only [ψ]
      rw [← U.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
    rw [hinner2, hU x, quantumUpdate_apply_in_A hU (fun z ↦ (v z : ℂ))]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · simp only [swapOp_apply, ↓reduceIte, Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]
      have hterm : ∀ y : Ω,
          (v y : ℂ) * (Real.sqrt (M.P y x) : ℂ) * (Real.sqrt (M.P x y) : ℂ) =
            ((M.discriminant x y * v y : ℝ) : ℂ) := by
        intro y
        simp only [ReversibleMarkovChain.discriminant, Real.sqrt_mul (M.P_nonneg x y)]
        push_cast
        ring
      simp_rw [hterm, ← Complex.ofReal_sum]
      have hmv : ∑ y : Ω, M.discriminant x y * v y = lam * v x := by
        simpa [Matrix.mulVec, dotProduct] using congrFun heig x
      rw [hmv, Complex.ofReal_mul]
    · intro x' _ hx'
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      simp [hx']
    · simp
  have hRψ : reflectionA Ω zero ψ = ((2 * lam : ℝ) : ℂ) • φ - ψ := by
    ext ⟨x, y⟩
    simp only [reflectionA_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, φ]
    by_cases hy : y = zero
    · subst hy
      simp only [↓reduceIte, one_mul, hψ_zero x]
      push_cast
      ring
    · simp only [hy, ↓reduceIte]
      ring
  have hHψ : szegedyHalfStep zero U ψ = ((2 * lam : ℝ) : ℂ) • ψ - φ := by
    simp only [szegedyHalfStep, LinearIsometryEquiv.trans_apply, hRψ, map_sub, map_smul, ψ,
      LinearIsometryEquiv.apply_symm_apply, swapOp_swapOp, LinearIsometryEquiv.symm_apply_apply]
  set θ : ℝ := Real.arccos lam
  set zP : ℂ := Complex.exp (-Complex.I * (θ : ℂ))
  set zM : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hsum_z : zP + zM = ((2 * lam : ℝ) : ℂ) := by
    have hcos : Real.cos θ = lam := Real.cos_arccos hlam_gt.le hlam_lt.le
    have h1 : zM = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
      simp only [zM, mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, Complex.ofReal_cos,
        Complex.ofReal_sin]
    have h2 : zP = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
      dsimp only [zP]
      rw [show -Complex.I * (θ : ℂ) = ((-(θ : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I]
      simp [Complex.ofReal_cos, Complex.ofReal_sin, sub_eq_add_neg]
    rw [h1, h2, hcos]
    push_cast
    ring
  have hprod_z : zP * zM = 1 := by
    simp only [zP, zM, ← Complex.exp_add]
    have h0 : -Complex.I * (θ : ℂ) + Complex.I * (θ : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero]
  let ηPlus : EuclideanSpace ℂ (Ω × Ω) := φ - zP • ψ
  let ηMinus : EuclideanSpace ℂ (Ω × Ω) := φ - zM • ψ
  have hH_plus : szegedyHalfStep zero U ηPlus = zP • ηPlus := by
    simp only [ηPlus, map_sub, map_smul, hHφ, hHψ]
    have hcoeff : (1 : ℂ) - zP * ((2 * lam : ℝ) : ℂ) = -(zP * zP) := by
      rw [← hsum_z]
      linear_combination -hprod_z
    calc ψ - zP • (((2 * lam : ℝ) : ℂ) • ψ - φ)
        = zP • φ + ((1 : ℂ) - zP * ((2 * lam : ℝ) : ℂ)) • ψ := by module
      _ = zP • φ + (-(zP * zP)) • ψ := by rw [hcoeff]
      _ = zP • (φ - zP • ψ) := by module
  have hH_minus : szegedyHalfStep zero U ηMinus = zM • ηMinus := by
    simp only [ηMinus, map_sub, map_smul, hHφ, hHψ]
    have hcoeff : (1 : ℂ) - zM * ((2 * lam : ℝ) : ℂ) = -(zM * zM) := by
      rw [← hsum_z]
      linear_combination -hprod_z
    calc ψ - zM • (((2 * lam : ℝ) : ℂ) • ψ - φ)
        = zM • φ + ((1 : ℂ) - zM * ((2 * lam : ℝ) : ℂ)) • ψ := by module
      _ = zM • φ + (-(zM * zM)) • ψ := by rw [hcoeff]
      _ = zM • (φ - zM • ψ) := by module
  have hφ_ne : φ ≠ 0 := by
    intro h0
    apply hv
    ext x
    have hx := congrArg (fun u : EuclideanSpace ℂ (Ω × Ω) ↦ u.ofLp (x, zero)) h0
    simp only [φ, ↓reduceIte, PiLp.zero_apply, Complex.ofReal_eq_zero] at hx
    exact hx
  have hη_ne : ∀ z : ℂ, z + z⁻¹ = ((2 * lam : ℝ) : ℂ) → φ - z • ψ ≠ 0 := by
    intro z _ h0
    have hφ_eq : φ = z • ψ := sub_eq_zero.mp h0
    have hnorm : ‖z‖ = 1 := by
      have hψ_norm : ‖ψ‖ = ‖φ‖ := by
        dsimp only [ψ]
        rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
          LinearIsometryEquiv.norm_map]
      have h1 := congrArg (‖·‖) hφ_eq
      rw [norm_smul, hψ_norm] at h1
      have hφ_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ_ne
      nlinarith
    obtain ⟨x, hx⟩ : ∃ x : Ω, v x ≠ 0 := Function.ne_iff.mp hv
    have hx_eq := congrArg (fun u : EuclideanSpace ℂ (Ω × Ω) ↦ u.ofLp (x, zero)) hφ_eq
    simp only [φ, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, hψ_zero x] at hx_eq
    have hcx : (v x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    have hzl : z * (lam : ℂ) = 1 := by
      apply mul_right_cancel₀ hcx
      rw [one_mul, mul_assoc]
      exact hx_eq.symm
    have hnorm_eq := congrArg (‖·‖) hzl
    rw [norm_mul, hnorm, one_mul, Complex.norm_real, Real.norm_eq_abs, norm_one] at hnorm_eq
    have habs : |lam| < 1 := abs_lt.mpr ⟨hlam_gt, hlam_lt⟩
    linarith
  have hzP_inv : zP⁻¹ = zM := inv_eq_of_mul_eq_one_right hprod_z
  have hzM_inv : zM⁻¹ = zP := inv_eq_of_mul_eq_one_left hprod_z
  refine ⟨ηPlus, ηMinus, hη_ne zP (by rw [hzP_inv]; exact hsum_z),
    hη_ne zM (by rw [hzM_inv, add_comm]; exact hsum_z), ?_, ?_⟩
  · simp only [szegedyWalk, LinearIsometryEquiv.trans_apply, hH_plus, map_smul, smul_smul]
    congr 1
    simp only [zP, ← Complex.exp_add]
    congr 1; ring
  · simp only [szegedyWalk, LinearIsometryEquiv.trans_apply, hH_minus, map_smul, smul_smul]
    congr 1
    simp only [zM, ← Complex.exp_add]
    congr 1; ring

/-- **Szegedy quadratic phase-gap bound** (`main.tex:287`): if an eigenvalue `λ ∈ (-1, 1)` of the
discriminant satisfies `|λ| ≤ 1 - δ` (`0 ≤ δ`), then the angular distance of `e^{±2i arccos λ}`
from `1` satisfies `min(2 arccos λ, 2π - 2 arccos λ) ≥ 2√(2δ) ≥ 2√δ`. -/
theorem szegedy_phase_gap_ge {lam δ : ℝ} (hlam_gt : -1 ≤ lam) (hlam_lt : lam ≤ 1)
    (hδ0 : 0 ≤ δ) (hgap : |lam| ≤ 1 - δ) :
    2 * Real.sqrt δ ≤ min (2 * Real.arccos lam) (2 * Real.pi - 2 * Real.arccos lam) ∧
      2 * Real.sqrt (2 * δ) ≤ min (2 * Real.arccos lam) (2 * Real.pi - 2 * Real.arccos lam) := by
  set θ : ℝ := Real.arccos lam
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg lam
  have hθpi : θ ≤ Real.pi := Real.arccos_le_pi lam
  have hcos : Real.cos θ = lam := Real.cos_arccos hlam_gt hlam_lt
  have hhalf_ineq : ∀ α : ℝ, 0 ≤ α → 1 - Real.cos α ≤ α ^ 2 / 2 := by
    intro α hα
    have habs : |Real.sin (α / 2)| ≤ α / 2 := by
      have h := Real.abs_sin_le_abs (x := α / 2)
      rw [abs_of_nonneg (by linarith : 0 ≤ α / 2)] at h
      exact h
    have hsq : Real.sin (α / 2) ^ 2 ≤ (α / 2) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rwa [sq_abs] at this
    have hcos_eq : Real.cos α = 1 - 2 * Real.sin (α / 2) ^ 2 := by
      have h := Real.cos_two_mul' (α / 2)
      rw [show 2 * (α / 2) = α by ring] at h
      linarith [Real.sin_sq_add_cos_sq (α / 2)]
    linarith
  have h1 : 2 * Real.sqrt (2 * δ) ≤ 2 * θ := by
    have hle : δ ≤ θ ^ 2 / 2 := by
      have hlam_le : lam ≤ 1 - δ := (abs_le.mp hgap).2
      linarith [hhalf_ineq θ hθ0]
    have hsqrt : Real.sqrt (2 * δ) ≤ θ := by
      rw [Real.sqrt_le_left hθ0]
      linarith
    linarith
  have h2 : 2 * Real.sqrt (2 * δ) ≤ 2 * Real.pi - 2 * θ := by
    have hle : δ ≤ (Real.pi - θ) ^ 2 / 2 := by
      have hlam_ge : -(1 - δ) ≤ lam := (abs_le.mp hgap).1
      have hcos_sub : Real.cos (Real.pi - θ) = -lam := by rw [Real.cos_pi_sub, hcos]
      linarith [hhalf_ineq (Real.pi - θ) (by linarith)]
    have hsqrt : Real.sqrt (2 * δ) ≤ Real.pi - θ := by
      rw [Real.sqrt_le_left (by linarith)]
      linarith
    linarith
  have hmin2 : 2 * Real.sqrt (2 * δ) ≤ min (2 * θ) (2 * Real.pi - 2 * θ) := le_min h1 h2
  have hmono : Real.sqrt δ ≤ Real.sqrt (2 * δ) := Real.sqrt_le_sqrt (by linarith)
  exact ⟨by linarith, hmin2⟩

/-! ### Discretized Uniform Quantum Samples and Overlap (`main.tex:291-299`) -/

/-- The uniform quantum sample `|π_S⟩ = |S|^{-1/2} ∑_{w ∈ S} |w⟩` over a finite subset `S ⊆ Ω`
(`main.tex:291`). -/
noncomputable def uniformQuantumSample {Ω : Type*} [DecidableEq Ω] (S : Finset Ω) :
    EuclideanSpace ℂ Ω :=
  WithLp.toLp 2 fun w ↦ if w ∈ S then ((Real.sqrt S.card)⁻¹ : ℂ) else 0

/-- For any nonempty finite subset `S`, `uniformQuantumSample S` has unit norm (`main.tex:291`). -/
theorem norm_uniformQuantumSample {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {S : Finset Ω}
    (hS : S.Nonempty) :
    ‖uniformQuantumSample S‖ = 1 := by
  have hpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hsq : ‖uniformQuantumSample S‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ w : Ω, ‖(uniformQuantumSample S).ofLp w‖ ^ 2 =
        if w ∈ S then (S.card : ℝ)⁻¹ else 0 := by
      intro w
      by_cases hw : w ∈ S
      · simp only [uniformQuantumSample, PiLp.toLp_apply, hw, ↓reduceIte, norm_inv,
          Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs, Real.sq_sqrt hpos.le]
      · simp [uniformQuantumSample, hw]
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul]
    have hfilt : Finset.univ.filter (fun w : Ω ↦ w ∈ S) = S := by
      ext w; simp
    rw [hfilt, mul_inv_cancel₀ hpos.ne']
  nlinarith [norm_nonneg (uniformQuantumSample S)]

/-- **Overlap between consecutive discretized uniform samples** (`main.tex:294-299`):
for nonempty nested subsets `P_next ⊆ P_curr`,
`|⟨π_curr | π_next⟩|² = |P_next| / |P_curr|`. -/
theorem uniformQuantumSample_overlap {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {P_curr P_next : Finset Ω} (hnext : P_next.Nonempty) (hsub : P_next ⊆ P_curr) :
    ‖⟪uniformQuantumSample P_curr, uniformQuantumSample P_next⟫_ℂ‖ ^ 2 =
      (P_next.card : ℝ) / (P_curr.card : ℝ) := by
  have hnext_pos : (0 : ℝ) < P_next.card := Nat.cast_pos.mpr hnext.card_pos
  have hcurr_pos : (0 : ℝ) < P_curr.card :=
    Nat.cast_pos.mpr (lt_of_lt_of_le hnext.card_pos (Finset.card_le_card hsub))
  have hinner : ⟪uniformQuantumSample P_curr, uniformQuantumSample P_next⟫_ℂ =
      ((Real.sqrt (P_next.card : ℝ) / Real.sqrt (P_curr.card : ℝ) : ℝ) : ℂ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, uniformQuantumSample, PiLp.toLp_apply, Pi.star_apply, RCLike.star_def]
    have hterm : ∀ w : Ω,
        (if w ∈ P_next then ((Real.sqrt P_next.card : ℂ))⁻¹ else 0) *
          (starRingEnd ℂ (if w ∈ P_curr then ((Real.sqrt P_curr.card : ℂ))⁻¹ else 0)) =
        if w ∈ P_next then
          (((Real.sqrt P_next.card * Real.sqrt P_curr.card)⁻¹ : ℝ) : ℂ)
        else 0 := by
      intro w
      by_cases hw : w ∈ P_next
      · have hw' : w ∈ P_curr := hsub hw
        simp only [hw, hw', ↓reduceIte, map_inv₀, Complex.conj_ofReal, ← mul_inv]
        push_cast
        rfl
      · simp [hw]
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul]
    have hfilt : Finset.univ.filter (fun w : Ω ↦ w ∈ P_next) = P_next := by ext w; simp
    rw [hfilt, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    congr 1
    have hsq : Real.sqrt P_next.card ^ 2 = (P_next.card : ℝ) := Real.sq_sqrt hnext_pos.le
    have hs1 : Real.sqrt P_next.card ≠ 0 := (Real.sqrt_pos.mpr hnext_pos).ne'
    have hs2 : Real.sqrt P_curr.card ≠ 0 := (Real.sqrt_pos.mpr hcurr_pos).ne'
    field_simp [hs1, hs2]
    rw [hsq]
  rw [hinner, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
    Real.sq_sqrt hnext_pos.le, Real.sq_sqrt hcurr_pos.le]

/-! ### Grover π/3 Fixed-Point Amplitude Amplification & Wocjan–Abeyesinghe Chaining
(`main.tex:300-303`) -/

/-- The primitive sixth root of unity `ω = e^{iπ/3} = 1/2 + i √3 / 2` (`main.tex:301`). -/
noncomputable def omegaPiThird : ℂ :=
  Complex.exp (Complex.I * ((Real.pi / 3 : ℝ) : ℂ))

/-- Cartesian form `e^{iπ/3} = 1/2 + i √3 / 2`. -/
theorem omegaPiThird_eq :
    omegaPiThird = (1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
  rw [omegaPiThird, mul_comm Complex.I _, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast
  rfl

/-- `‖e^{iπ/3}‖ = 1`. -/
theorem norm_omegaPiThird : ‖omegaPiThird‖ = 1 := by
  rw [omegaPiThird, mul_comm Complex.I _]
  exact Complex.norm_exp_ofReal_mul_I (Real.pi / 3)

/-- `e^{iπ/3} * conj(e^{iπ/3}) = 1`. -/
theorem omegaPiThird_mul_conj : omegaPiThird * starRingEnd ℂ omegaPiThird = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_omegaPiThird]
  norm_num

/-- `‖e^{iπ/3} - 1‖ = 1`. -/
theorem norm_omegaPiThird_sub_one : ‖omegaPiThird - 1‖ = 1 := by
  have hsq : ‖omegaPiThird - 1‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, omegaPiThird_eq]
    have hre : ((1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I - 1).re = -1 / 2 := by
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        mul_zero, Complex.one_re]
      norm_num
    have him : ((1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I - 1).im = Real.sqrt 3 / 2 := by
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, add_zero, Complex.one_im, sub_zero]
      have h1 : (1 / 2 : ℂ).im = 0 := by norm_num
      have h2 : ((Real.sqrt 3 / 2 : ℝ) : ℂ).re = Real.sqrt 3 / 2 := Complex.ofReal_re _
      have h3 : (Real.sqrt 3 / 2 : ℂ) = ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [h1, zero_add, h3, h2]
    rw [Complex.normSq_apply, hre, him]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  nlinarith [norm_nonneg (omegaPiThird - 1)]

/-- Minimal polynomial identity `ω² - ω + 1 = 0` for `ω = e^{iπ/3}`. -/
theorem omegaPiThird_sq_sub_add : omegaPiThird ^ 2 - omegaPiThird + 1 = 0 := by
  rw [omegaPiThird_eq]
  have h3 : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  ring_nf
  rw [h3, hI]
  ring

/-- The selective $\pi / 3$ phase shift `R_v = e^{iπ/3} Π_v + Π_v^⊥` about a unit vector `v`
(`main.tex:301`): `R_v x = x + (e^{iπ/3} - 1) ⟨v, x⟩ v`. -/
noncomputable def phaseShiftPiThirdEquiv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (v : H) (hv : ‖v‖ = 1) : H ≃ₗᵢ[ℂ] H where
  toFun x := x + ((omegaPiThird - 1) * ⟪v, x⟫_ℂ) • v
  invFun x := x + ((starRingEnd ℂ omegaPiThird - 1) * ⟪v, x⟫_ℂ) • v
  left_inv x := by
    have hvv : ⟪v, v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; norm_num
    simp only [inner_add_right, inner_smul_right, hvv, mul_one]
    have hc : (omegaPiThird - 1) * ⟪v, x⟫_ℂ +
        (starRingEnd ℂ omegaPiThird - 1) * (⟪v, x⟫_ℂ + (omegaPiThird - 1) * ⟪v, x⟫_ℂ) = 0 := by
      have hmul : starRingEnd ℂ omegaPiThird * omegaPiThird = 1 := by
        rw [mul_comm]; exact omegaPiThird_mul_conj
      linear_combination ⟪v, x⟫_ℂ * hmul
    rw [add_assoc, ← add_smul, hc, zero_smul, add_zero]
  right_inv x := by
    have hvv : ⟪v, v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; norm_num
    simp only [inner_add_right, inner_smul_right, hvv, mul_one]
    have hc : (starRingEnd ℂ omegaPiThird - 1) * ⟪v, x⟫_ℂ +
        (omegaPiThird - 1) * (⟪v, x⟫_ℂ + (starRingEnd ℂ omegaPiThird - 1) * ⟪v, x⟫_ℂ) = 0 := by
      linear_combination ⟪v, x⟫_ℂ * omegaPiThird_mul_conj
    rw [add_assoc, ← add_smul, hc, zero_smul, add_zero]
  map_add' x y := by
    simp only [inner_add_right, mul_add, add_smul]
    abel
  map_smul' c x := by
    simp only [inner_smul_right, RingHom.id_apply, smul_add, smul_smul]
    congr 2
    ring
  norm_map' x := by
    have hvv : ⟪v, v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; norm_num
    have hsq : ‖x + ((omegaPiThird - 1) * ⟪v, x⟫_ℂ) • v‖ ^ 2 = ‖x‖ ^ 2 := by
      have hK : ⟪x + ((omegaPiThird - 1) * ⟪v, x⟫_ℂ) • v,
          x + ((omegaPiThird - 1) * ⟪v, x⟫_ℂ) • v⟫_ℂ = ⟪x, x⟫_ℂ := by
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hvv,
          mul_one, map_mul, map_sub, map_one, ← inner_conj_symm x v]
        have hmul : starRingEnd ℂ omegaPiThird * omegaPiThird = 1 := by
          rw [mul_comm]; exact omegaPiThird_mul_conj
        linear_combination (starRingEnd ℂ ⟪v, x⟫_ℂ * ⟪v, x⟫_ℂ) * hmul
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hK
      exact Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using hK)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Explicit formula for `phaseShiftPiThirdEquiv`. -/
theorem phaseShiftPiThirdEquiv_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : H) (hv : ‖v‖ = 1) (x : H) :
    phaseShiftPiThirdEquiv v hv x = x + ((omegaPiThird - 1) * ⟪v, x⟫_ℂ) • v := by
  rfl

/-- Unitary conjugation equivariance: `U (R_v (U† x)) = R_{U v} x`. -/
theorem phaseShiftPiThirdEquiv_conj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) (v : H) (hv : ‖v‖ = 1) (x : H) :
    U (phaseShiftPiThirdEquiv v hv (U.symm x)) =
      phaseShiftPiThirdEquiv (U v) (by rw [U.norm_map, hv]) x := by
  simp only [phaseShiftPiThirdEquiv_apply, map_add, map_smul,
    LinearIsometryEquiv.apply_symm_apply]
  have hinner : ⟪v, U.symm x⟫_ℂ = ⟪U v, x⟫_ℂ := by
    rw [← U.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  rw [hinner]

/-- **One-step Grover $\pi / 3$ fixed-point identity** (`main.tex:301`):
for any unit vectors `s, t`, `|⟨t | R_s R_t | s⟩|² = 1 - (1 - |⟨t | s⟩|²)³`. -/
theorem groverPiThird_step_overlap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {s t : H} (hs : ‖s‖ = 1) (ht : ‖t‖ = 1) :
    ‖⟪t, phaseShiftPiThirdEquiv s hs (phaseShiftPiThirdEquiv t ht s)⟫_ℂ‖ ^ 2 =
      1 - (1 - ‖⟪t, s⟫_ℂ‖ ^ 2) ^ 3 := by
  have hss : ⟪s, s⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hs]; norm_num
  have htt : ⟪t, t⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, ht]; norm_num
  set p : ℝ := ‖⟪t, s⟫_ℂ‖ ^ 2
  have hp_complex : ⟪s, t⟫_ℂ * ⟪t, s⟫_ℂ = (p : ℂ) := by
    rw [← inner_conj_symm s t, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hinner : ⟪t, phaseShiftPiThirdEquiv s hs (phaseShiftPiThirdEquiv t ht s)⟫_ℂ =
      (2 * omegaPiThird - 1 - omegaPiThird * (p : ℂ)) * ⟪t, s⟫_ℂ := by
    simp only [phaseShiftPiThirdEquiv_apply, inner_add_right, inner_smul_right, hss, htt, mul_one]
    have hpoly := omegaPiThird_sq_sub_add
    have hmul : (omegaPiThird - 1) * (1 + (omegaPiThird - 1) * (⟪s, t⟫_ℂ * ⟪t, s⟫_ℂ)) * ⟪t, s⟫_ℂ +
        (⟪t, s⟫_ℂ + (omegaPiThird - 1) * ⟪t, s⟫_ℂ) =
        (2 * omegaPiThird - 1 - omegaPiThird * (p : ℂ)) * ⟪t, s⟫_ℂ := by
      rw [hp_complex]
      linear_combination ((p : ℂ) * ⟪t, s⟫_ℂ) * hpoly
    linear_combination hmul
  rw [hinner, norm_mul, mul_pow]
  have hfac : ‖2 * omegaPiThird - 1 - omegaPiThird * (p : ℂ)‖ ^ 2 = 3 - 3 * p + p ^ 2 := by
    have hrew : 2 * omegaPiThird - 1 - omegaPiThird * (p : ℂ) =
        ((-p / 2 : ℝ) : ℂ) + ((Real.sqrt 3 * (1 - p / 2) : ℝ) : ℂ) * Complex.I := by
      rw [omegaPiThird_eq]
      push_cast
      ring
    rw [hrew, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination (1 - p / 2) ^ 2 * h3
  rw [hfac]
  change (3 - 3 * p + p ^ 2) * p = 1 - (1 - p) ^ 3
  ring

/-- Recursive `k`-level Grover $\pi / 3$ fixed-point amplification unitary (`main.tex:301`):
`U_0 = I`, `U_{k+1} = U_k R_s U_k† R_t U_k`. -/
noncomputable def groverPiThirdIter {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (s t : H) (hs : ‖s‖ = 1) (ht : ‖t‖ = 1) : ℕ → (H ≃ₗᵢ[ℂ] H)
  | 0 => LinearIsometryEquiv.refl ℂ H
  | k + 1 =>
    let U := groverPiThirdIter s t hs ht k
    U.trans ((phaseShiftPiThirdEquiv t ht).trans
      (U.symm.trans ((phaseShiftPiThirdEquiv s hs).trans U)))

/-- Number of selective phase-shift calls `R_s, R_t` used by `groverPiThirdIter s t hs ht k`. -/
def groverPiThirdQueryCount : ℕ → ℕ
  | 0 => 0
  | k + 1 => 3 * groverPiThirdQueryCount k + 2

/-- Exact query count `groverPiThirdQueryCount k = 3^k - 1` (`main.tex:301`). -/
theorem groverPiThirdQueryCount_eq (k : ℕ) : groverPiThirdQueryCount k = 3 ^ k - 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [groverPiThirdQueryCount, ih, pow_succ']
    have h1 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
    omega

/-- **Recursive Grover $\pi / 3$ amplification overlap** (`main.tex:301`):
`|⟨t | U_k | s⟩|² = 1 - (1 - |⟨t | s⟩|²)^{3^k}` using `3^k - 1` selective phase shifts. -/
theorem groverPiThirdIter_overlap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {s t : H} (hs : ‖s‖ = 1) (ht : ‖t‖ = 1) (k : ℕ) :
    ‖⟪t, groverPiThirdIter s t hs ht k s⟫_ℂ‖ ^ 2 =
      1 - (1 - ‖⟪t, s⟫_ℂ‖ ^ 2) ^ (3 ^ k) := by
  induction k with
  | zero =>
    simp [groverPiThirdIter]
  | succ k ih =>
    set U := groverPiThirdIter s t hs ht k
    have hstep : groverPiThirdIter s t hs ht (k + 1) s =
        phaseShiftPiThirdEquiv (U s) (by rw [U.norm_map, hs])
          (phaseShiftPiThirdEquiv t ht (U s)) := by
      simp only [groverPiThirdIter, LinearIsometryEquiv.trans_apply]
      exact phaseShiftPiThirdEquiv_conj U s hs (phaseShiftPiThirdEquiv t ht (U s))
    rw [hstep, groverPiThird_step_overlap (by rw [U.norm_map, hs]) ht, ih]
    rw [sub_sub_cancel, ← pow_mul, ← pow_succ]

/-- Phase-aligned unitary aligning a unit vector `u` toward a unit target `t`, achieving
`‖v - t‖² ≤ 2 * (1 - |⟨t | u⟩|²)`. -/
private lemma exists_phase_aligned_norm_sub_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {u t : H} (hu : ‖u‖ = 1) (ht : ‖t‖ = 1) :
    ∃ α : ℂ, ‖α‖ = 1 ∧ ‖α • u - t‖ ≤ Real.sqrt (2 * (1 - ‖⟪t, u⟫_ℂ‖ ^ 2)) := by
  by_cases h0 : ⟪t, u⟫_ℂ = 0
  · refine ⟨1, norm_one, ?_⟩
    rw [one_smul, h0, norm_zero, zero_pow two_ne_zero, sub_zero, mul_one]
    have hsq : ‖u - t‖ ^ 2 = 2 := by
      have h0' : ⟪u, t⟫_ℂ = 0 := by rw [← inner_conj_symm u t, h0, map_zero]
      have hK : ⟪u - t, u - t⟫_ℂ = 2 := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right]
        simp only [inner_self_eq_norm_sq_to_K, hu, ht, h0, h0']
        norm_num
      rw [inner_self_eq_norm_sq_to_K] at hK
      exact Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using hK)
    rw [Real.le_sqrt (norm_nonneg _) (by norm_num), hsq]
  · let α : ℂ := starRingEnd ℂ ⟪t, u⟫_ℂ / (‖⟪t, u⟫_ℂ‖ : ℂ)
    have hnorm_pos : 0 < ‖⟪t, u⟫_ℂ‖ := norm_pos_iff.mpr h0
    have hα_norm : ‖α‖ = 1 := by
      simp only [α, norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hnorm_pos, div_self hnorm_pos.ne']
    have hinner_pos : ⟪t, α • u⟫_ℂ = (‖⟪t, u⟫_ℂ‖ : ℂ) := by
      rw [inner_smul_right]
      simp only [α]
      rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
      have hne : (‖⟪t, u⟫_ℂ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
      field_simp [hne]
    have hle1 : ‖⟪t, u⟫_ℂ‖ ≤ 1 := by
      calc ‖⟪t, u⟫_ℂ‖ ≤ ‖t‖ * ‖u‖ := norm_inner_le_norm t u
        _ = 1 := by rw [ht, hu, mul_one]
    have hsq : ‖α • u - t‖ ^ 2 = 2 - 2 * ‖⟪t, u⟫_ℂ‖ := by
      have hinner_pos' : ⟪α • u, t⟫_ℂ = (‖⟪t, u⟫_ℂ‖ : ℂ) := by
        rw [← inner_conj_symm (α • u) t, hinner_pos, Complex.conj_ofReal]
      have hK : ⟪α • u - t, α • u - t⟫_ℂ = ((2 - 2 * ‖⟪t, u⟫_ℂ‖ : ℝ) : ℂ) := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right]
        simp only [inner_self_eq_norm_sq_to_K, norm_smul, hα_norm, hu, ht, one_mul, hinner_pos,
          hinner_pos']
        push_cast
        ring
      rw [inner_self_eq_norm_sq_to_K] at hK
      exact Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using hK)
    have hbound : ‖α • u - t‖ ^ 2 ≤ 2 * (1 - ‖⟪t, u⟫_ℂ‖ ^ 2) := by
      rw [hsq]
      nlinarith [norm_nonneg ⟪t, u⟫_ℂ]
    exact ⟨α, hα_norm, Real.le_sqrt_of_sq_le hbound⟩

/-- Explicit chained Grover $\pi / 3$ state-preparation circuit `U_r ⋯ U_1 |π_0⟩`
(`main.tex:301-302`), applying `m` phase-aligned `k`-level Grover $\pi / 3$ iterates
`groverPiThirdIter` across a chain of `r + 1` unit states (using `r * groverPiThirdQueryCount k =
r * (3^k - 1)` selective phase shifts in total for `m = r`). -/
noncomputable def wocjanChainingState {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {r : ℕ} (π : Fin (r + 1) → H) (hπ : ∀ j, ‖π j‖ = 1) (k : ℕ) (α : Fin r → ℂ) :
    (m : ℕ) → m ≤ r → H
  | 0, _ => π 0
  | m + 1, hm =>
      let t : Fin r := ⟨m, hm⟩
      α t • groverPiThirdIter (π t.castSucc) (π t.succ) (hπ t.castSucc) (hπ t.succ) k
        (wocjanChainingState π hπ k α m (Nat.le_of_succ_le hm))

/-- **Wocjan–Abeyesinghe chaining theorem (Corollary 1)** (`main.tex:301-303`):
given a chain of `r + 1` unit states `π_0, …, π_r` with adjacent overlaps `|⟨π_{t+1} | π_t⟩|² ≥ p`
and amplification depth `k` satisfying `(1 - p)^{3^k} ≤ ε₁² / (2 r²)`, there exist unit global
phases `α : Fin r → ℂ` such that the explicit chained Grover $\pi / 3$ circuit
`wocjanChainingState π hπ k α r le_rfl` (which invokes `r * groverPiThirdQueryCount k =
r * (3^k - 1)` selective phase shifts) prepares `π_r` within Euclidean error `≤ ε₁`. -/
theorem wocjan_abeyesinghe_chaining {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {r k : ℕ} (hr : 0 < r) (π : Fin (r + 1) → H) (hπ : ∀ j, ‖π j‖ = 1)
    {p ε₁ : ℝ} (hε1 : 0 < ε₁)
    (hoverlap : ∀ t : Fin r, p ≤ ‖⟪π t.succ, π t.castSucc⟫_ℂ‖ ^ 2)
    (hdepth : (1 - p) ^ (3 ^ k) ≤ ε₁ ^ 2 / (2 * (r : ℝ) ^ 2)) :
    ∃ α : Fin r → ℂ, (∀ t, ‖α t‖ = 1) ∧
      ‖wocjanChainingState π hπ k α r le_rfl - π ⟨r, Nat.lt_succ_self r⟩‖ ≤ ε₁ := by
  -- Choose a unit global phase `α t` for each Grover `π / 3` transition `t : Fin r`.
  have hstep : ∀ t : Fin r, ∃ α : ℂ, ‖α‖ = 1 ∧
      ‖α • groverPiThirdIter (π t.castSucc) (π t.succ) (hπ t.castSucc) (hπ t.succ) k
            (π t.castSucc) - π t.succ‖ ≤
        Real.sqrt (2 * (1 - p) ^ (3 ^ k)) := by
    intro t
    set U := groverPiThirdIter (π t.castSucc) (π t.succ) (hπ t.castSucc) (hπ t.succ) k
    have hUs : ‖U (π t.castSucc)‖ = 1 := by rw [U.norm_map, hπ t.castSucc]
    obtain ⟨α, hα, hdist⟩ := exists_phase_aligned_norm_sub_le hUs (hπ t.succ)
    refine ⟨α, hα, ?_⟩
    have h1m : 1 - ‖⟪π t.succ, U (π t.castSucc)⟫_ℂ‖ ^ 2 ≤ (1 - p) ^ (3 ^ k) := by
      rw [groverPiThirdIter_overlap (hπ t.castSucc) (hπ t.succ) k, sub_sub_cancel]
      have hge := hoverlap t
      have hle1 : ‖⟪π t.succ, π t.castSucc⟫_ℂ‖ ^ 2 ≤ 1 := by
        have h1 : ‖⟪π t.succ, π t.castSucc⟫_ℂ‖ ≤ 1 := by
          calc ‖⟪π t.succ, π t.castSucc⟫_ℂ‖ ≤ ‖π t.succ‖ * ‖π t.castSucc‖ :=
                norm_inner_le_norm _ _
            _ = 1 := by rw [hπ, hπ, mul_one]
        nlinarith [norm_nonneg ⟪π t.succ, π t.castSucc⟫_ℂ]
      exact pow_le_pow_left₀ (by linarith) (by linarith) (3 ^ k)
    exact hdist.trans (Real.sqrt_le_sqrt (by linarith))
  choose α hα_norm hα_err using hstep
  -- Bound the chained state error inductively by `m * √(2(1-p)^{3^k})`.
  have hind : ∀ m : ℕ, (hm : m ≤ r) →
      ‖wocjanChainingState π hπ k α m hm - π ⟨m, Nat.lt_succ_of_le hm⟩‖ ≤
        (m : ℝ) * Real.sqrt (2 * (1 - p) ^ (3 ^ k)) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [wocjanChainingState]
    | succ m ih =>
      intro hm
      let t : Fin r := ⟨m, hm⟩
      set U := groverPiThirdIter (π t.castSucc) (π t.succ) (hπ t.castSucc) (hπ t.succ) k
      set prev := wocjanChainingState π hπ k α m (Nat.le_of_succ_le hm)
      have hcast : t.castSucc = ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ := rfl
      have hsucc : t.succ = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := rfl
      have hprev_eq : wocjanChainingState π hπ k α (m + 1) hm = α t • U prev := rfl
      calc ‖wocjanChainingState π hπ k α (m + 1) hm - π ⟨m + 1, Nat.lt_succ_of_le hm⟩‖
          = ‖(α t • U prev - α t • U (π t.castSucc)) + (α t • U (π t.castSucc) - π t.succ)‖ := by
              rw [hprev_eq, hsucc, sub_add_sub_cancel]
        _ ≤ ‖α t • U prev - α t • U (π t.castSucc)‖ + ‖α t • U (π t.castSucc) - π t.succ‖ :=
              norm_add_le _ _
        _ = ‖prev - π t.castSucc‖ + ‖α t • U (π t.castSucc) - π t.succ‖ := by
              rw [← smul_sub, ← map_sub, norm_smul, hα_norm t, one_mul, U.norm_map]
        _ ≤ (m : ℝ) * Real.sqrt (2 * (1 - p) ^ (3 ^ k)) + Real.sqrt (2 * (1 - p) ^ (3 ^ k)) :=
              add_le_add (by rw [hcast]; exact ih (Nat.le_of_succ_le hm)) (hα_err t)
        _ = ((m + 1 : ℕ) : ℝ) * Real.sqrt (2 * (1 - p) ^ (3 ^ k)) := by push_cast; ring
  refine ⟨α, hα_norm, ?_⟩
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have hsqrt_le : Real.sqrt (2 * (1 - p) ^ (3 ^ k)) ≤ ε₁ / (r : ℝ) := by
    rw [Real.sqrt_le_left (div_nonneg hε1.le hr_pos.le), div_pow]
    have hmul := mul_le_mul_of_nonneg_left hdepth (by norm_num : (0 : ℝ) ≤ 2)
    have hrew : 2 * (ε₁ ^ 2 / (2 * (r : ℝ) ^ 2)) = ε₁ ^ 2 / (r : ℝ) ^ 2 := by
      field_simp [hr_pos.ne']
    linarith
  calc ‖wocjanChainingState π hπ k α r le_rfl - π ⟨r, Nat.lt_succ_self r⟩‖
      ≤ (r : ℝ) * Real.sqrt (2 * (1 - p) ^ (3 ^ k)) := hind r le_rfl
    _ ≤ (r : ℝ) * (ε₁ / (r : ℝ)) := mul_le_mul_of_nonneg_left hsqrt_le hr_pos.le
    _ = ε₁ := mul_div_cancel₀ ε₁ hr_pos.ne'

/-! ### Exact `R_{t+1}` and Approximate `R̃_t` Realizations (`main.tex:304-328`) -/

/-- Embedding `ψ ↦ ψ ⊗ |a0⟩` into `ℂ^(Ω × Anc)` with fixed ancilla state `a0`. -/
noncomputable def embedAncilla {Ω Anc : Type*} [DecidableEq Anc]
    (a0 : Anc) (ψ : EuclideanSpace ℂ Ω) : EuclideanSpace ℂ (Ω × Anc) :=
  WithLp.toLp 2 fun p ↦ if p.2 = a0 then ψ.ofLp p.1 else 0

/-- `embedAncilla` is linear. -/
theorem embedAncilla_add {Ω Anc : Type*} [DecidableEq Anc]
    (a0 : Anc) (ψ φ : EuclideanSpace ℂ Ω) :
    embedAncilla a0 (ψ + φ) = embedAncilla a0 ψ + embedAncilla a0 φ := by
  ext ⟨x, a⟩
  by_cases ha : a = a0 <;> simp [embedAncilla, ha]

/-- `embedAncilla` preserves scalar multiplication. -/
theorem embedAncilla_smul {Ω Anc : Type*} [DecidableEq Anc]
    (a0 : Anc) (c : ℂ) (ψ : EuclideanSpace ℂ Ω) :
    embedAncilla a0 (c • ψ) = c • embedAncilla a0 ψ := by
  ext ⟨x, a⟩
  by_cases ha : a = a0 <;> simp [embedAncilla, ha]

/-- Selective $\pi / 3$ phase shift on the ancilla register `a = a0`
(`I ⊗ (e^{iπ/3} |a0⟩⟨a0| + (I - |a0⟩⟨a0|))`, `main.tex:307, 327`). -/
noncomputable def ancillaPhaseShift {Ω Anc : Type*} [Fintype Ω] [Fintype Anc] [DecidableEq Anc]
    (a0 : Anc) : EuclideanSpace ℂ (Ω × Anc) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × Anc) where
  toFun ψ := WithLp.toLp 2 fun p ↦ (if p.2 = a0 then omegaPiThird else 1) * ψ.ofLp p
  invFun ψ := WithLp.toLp 2 fun p ↦
    (if p.2 = a0 then starRingEnd ℂ omegaPiThird else 1) * ψ.ofLp p
  left_inv ψ := by
    ext p
    dsimp only [PiLp.toLp_apply]
    by_cases h : p.2 = a0
    · simp only [h, ↓reduceIte, ← mul_assoc]
      rw [mul_comm (starRingEnd ℂ omegaPiThird), omegaPiThird_mul_conj, one_mul]
    · simp [h]
  right_inv ψ := by
    ext p
    dsimp only [PiLp.toLp_apply]
    by_cases h : p.2 = a0
    · simp only [h, ↓reduceIte, ← mul_assoc, omegaPiThird_mul_conj, one_mul]
    · simp [h]
  map_add' _ _ := by ext p; simp [mul_add]
  map_smul' _ _ := by ext p; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  norm_map' ψ := by
    have hsq : ‖WithLp.toLp 2 (fun p : Ω × Anc ↦
        (if p.2 = a0 then omegaPiThird else 1) * ψ.ofLp p)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [PiLp.toLp_apply, norm_mul]
      by_cases h : p.2 = a0 <;> simp [h, norm_omegaPiThird]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Exact oracle-based phase shift `P† (I ⊗ (e^{iπ/3}|0⟩⟨0| + |1⟩⟨1|)) P` (`main.tex:307`). -/
noncomputable def exactPhaseShiftFromOracle {Ω : Type*} [Fintype Ω]
    (P : EuclideanSpace ℂ (Ω × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × Bool)) :
    EuclideanSpace ℂ (Ω × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × Bool) :=
  P.trans ((ancillaPhaseShift (Ω := Ω) false).trans P.symm)

/-- **Exact realization of `R_{t+1}`** (`main.tex:305-308`): if `P` maps `|π⟩|0⟩ ↦ |π⟩|0⟩` and
`|v⟩|0⟩ ↦ |v⟩|1⟩` for all `v ⊥ π`, then `P† (I ⊗ (e^{iπ/3}|0⟩⟨0| + |1⟩⟨1|)) P` acts on
`|ψ⟩|0⟩` as `|R_π ψ⟩|0⟩`. -/
theorem exactPhaseShiftFromOracle_apply {Ω : Type*} [Fintype Ω]
    (P : EuclideanSpace ℂ (Ω × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × Bool))
    {π : EuclideanSpace ℂ Ω} (hπ : ‖π‖ = 1)
    (hP_par : P (embedAncilla false π) = embedAncilla false π)
    (hP_perp : ∀ v : EuclideanSpace ℂ Ω, ⟪π, v⟫_ℂ = 0 →
      P (embedAncilla false v) = embedAncilla true v)
    (ψ : EuclideanSpace ℂ Ω) :
    exactPhaseShiftFromOracle P (embedAncilla false ψ) =
      embedAncilla false (phaseShiftPiThirdEquiv π hπ ψ) := by
  let c : ℂ := ⟪π, ψ⟫_ℂ
  let v : EuclideanSpace ℂ Ω := ψ - c • π
  have hππ : ⟪π, π⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hπ]; norm_num
  have hv_perp : ⟪π, v⟫_ℂ = 0 := by
    simp only [v, c, inner_sub_right, inner_smul_right, hππ, mul_one, sub_self]
  have hdecomp : ψ = c • π + v := by simp [v]
  have hR_par : ancillaPhaseShift (Ω := Ω) false (embedAncilla false π) =
      omegaPiThird • embedAncilla false π := by
    ext ⟨x, b⟩
    cases b <;> simp [ancillaPhaseShift, embedAncilla]
  have hR_perp : ancillaPhaseShift (Ω := Ω) false (embedAncilla true v) =
      embedAncilla true v := by
    ext ⟨x, b⟩
    cases b <;> simp [ancillaPhaseShift, embedAncilla]
  have hP_par_symm : P.symm (embedAncilla false π) = embedAncilla false π := by
    conv_lhs => rw [← hP_par]
    exact LinearIsometryEquiv.symm_apply_apply P _
  have hP_perp_symm : P.symm (embedAncilla true v) = embedAncilla false v := by
    rw [← hP_perp v hv_perp, LinearIsometryEquiv.symm_apply_apply]
  have hlhs : exactPhaseShiftFromOracle P (embedAncilla false ψ) =
      (omegaPiThird * c) • embedAncilla false π + embedAncilla false v := by
    rw [hdecomp, embedAncilla_add, embedAncilla_smul, map_add, map_smul]
    simp only [exactPhaseShiftFromOracle, LinearIsometryEquiv.trans_apply, hP_par,
      hP_perp v hv_perp, hR_par, hR_perp, map_smul, hP_par_symm, hP_perp_symm, smul_smul]
    rw [mul_comm c omegaPiThird]
  have hrhs : embedAncilla false (phaseShiftPiThirdEquiv π hπ ψ) =
      (omegaPiThird * c) • embedAncilla false π + embedAncilla false v := by
    have hRψ : phaseShiftPiThirdEquiv π hπ ψ = (omegaPiThird * c) • π + v := by
      simp only [phaseShiftPiThirdEquiv_apply, v, c]
      module
    rw [hRψ, embedAncilla_add, embedAncilla_smul]
  rw [hlhs, hrhs]

/-- Projection onto the ancilla-`a0` subspace `{p | p.2 = a0}` of `ℂ^(Ω × Anc)`. -/
noncomputable def ancillaProj {Ω Anc : Type*} [DecidableEq Anc] (a0 : Anc)
    (φ : EuclideanSpace ℂ (Ω × Anc)) : EuclideanSpace ℂ (Ω × Anc) :=
  WithLp.toLp 2 fun p ↦ if p.2 = a0 then φ.ofLp p else 0

/-- Approximate selective phase shift `R̃_t = V† (I ⊗ (e^{iπ/3}|0⟩⟨0| + (I - |0⟩⟨0|))) V`
(`main.tex:327`). -/
noncomputable def approxPhaseShift {Ω Anc : Type*} [Fintype Ω] [Fintype Anc] [DecidableEq Anc]
    (V : EuclideanSpace ℂ (Ω × Anc) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × Anc)) (a0 : Anc) :
    EuclideanSpace ℂ (Ω × Anc) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × Anc) :=
  V.trans ((ancillaPhaseShift (Ω := Ω) a0).trans V.symm)

/-- **Approximate reflection error bound** (`main.tex:318-328`):
if `V |π⟩|a0⟩ = |π⟩|a0⟩` and `‖Π_{a0} V (|v⟩|a0⟩)‖ ≤ √ε₂ ‖v‖` for all `v ⊥ π` (as holds when
`V |ψ_j⟩|0⟩ = √(1 - ε₂)|ψ_j⟩|χ_j⟩ + √ε₂|ψ_j⟩|0⟩` with `⟨0|χ_j⟩ = 0`), then `R̃_t` is exact on
`|π⟩|a0⟩` and approximates `R_t` on every `|ψ⟩|a0⟩` to error at most `√ε₂ ‖ψ‖`. -/
theorem approxPhaseShift_error_le {Ω Anc : Type*} [Fintype Ω] [Fintype Anc] [DecidableEq Anc]
    (V : EuclideanSpace ℂ (Ω × Anc) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × Anc)) (a0 : Anc)
    {π : EuclideanSpace ℂ Ω} (hπ : ‖π‖ = 1) {ε₂ : ℝ}
    (hV_par : V (embedAncilla a0 π) = embedAncilla a0 π)
    (hV_perp : ∀ v : EuclideanSpace ℂ Ω, ⟪π, v⟫_ℂ = 0 →
      ‖ancillaProj a0 (V (embedAncilla a0 v))‖ ≤ Real.sqrt ε₂ * ‖v‖)
    (ψ : EuclideanSpace ℂ Ω) :
    approxPhaseShift V a0 (embedAncilla a0 π) = omegaPiThird • embedAncilla a0 π ∧
      ‖approxPhaseShift V a0 (embedAncilla a0 ψ) -
          embedAncilla a0 (phaseShiftPiThirdEquiv π hπ ψ)‖ ≤ Real.sqrt ε₂ * ‖ψ‖ := by
  have hR_par : ancillaPhaseShift (Ω := Ω) a0 (embedAncilla a0 π) =
      omegaPiThird • embedAncilla a0 π := by
    ext ⟨x, a⟩
    by_cases ha : a = a0 <;> simp [ancillaPhaseShift, embedAncilla, ha]
  have hV_par_symm : V.symm (embedAncilla a0 π) = embedAncilla a0 π := by
    conv_lhs => rw [← hV_par]
    exact LinearIsometryEquiv.symm_apply_apply V _
  have hexact : approxPhaseShift V a0 (embedAncilla a0 π) = omegaPiThird • embedAncilla a0 π := by
    simp only [approxPhaseShift, LinearIsometryEquiv.trans_apply, hV_par, hR_par, map_smul,
      hV_par_symm]
  refine ⟨hexact, ?_⟩
  let c : ℂ := ⟪π, ψ⟫_ℂ
  let v : EuclideanSpace ℂ Ω := ψ - c • π
  have hππ : ⟪π, π⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hπ]; norm_num
  have hv_perp : ⟪π, v⟫_ℂ = 0 := by
    simp only [v, c, inner_sub_right, inner_smul_right, hππ, mul_one, sub_self]
  have hdecomp : ψ = c • π + v := by simp [v]
  have hR_sub : ∀ φ : EuclideanSpace ℂ (Ω × Anc),
      ancillaPhaseShift (Ω := Ω) a0 φ - φ = (omegaPiThird - 1) • ancillaProj a0 φ := by
    intro φ
    ext ⟨x, a⟩
    by_cases ha : a = a0 <;> simp [ancillaPhaseShift, ancillaProj, ha, sub_mul]
  have hdiff : approxPhaseShift V a0 (embedAncilla a0 ψ) -
      embedAncilla a0 (phaseShiftPiThirdEquiv π hπ ψ) =
      V.symm ((omegaPiThird - 1) • ancillaProj a0 (V (embedAncilla a0 v))) := by
    have hRψ : phaseShiftPiThirdEquiv π hπ ψ = (omegaPiThird * c) • π + v := by
      simp only [phaseShiftPiThirdEquiv_apply, v, c]
      module
    rw [hRψ, embedAncilla_add, embedAncilla_smul]
    conv_lhs => rw [hdecomp, embedAncilla_add, embedAncilla_smul]
    rw [map_add, map_smul, hexact, smul_smul, mul_comm c omegaPiThird]
    have hcancel :
        (omegaPiThird * c) • embedAncilla a0 π + approxPhaseShift V a0 (embedAncilla a0 v) -
          ((omegaPiThird * c) • embedAncilla a0 π + embedAncilla a0 v) =
        approxPhaseShift V a0 (embedAncilla a0 v) - embedAncilla a0 v := by abel
    rw [hcancel]
    have hsub : approxPhaseShift V a0 (embedAncilla a0 v) - embedAncilla a0 v =
        V.symm (ancillaPhaseShift (Ω := Ω) a0 (V (embedAncilla a0 v)) -
          V (embedAncilla a0 v)) := by
      simp only [approxPhaseShift, LinearIsometryEquiv.trans_apply, map_sub,
        LinearIsometryEquiv.symm_apply_apply]
    rw [hsub, hR_sub]
  have hv_le : ‖v‖ ≤ ‖ψ‖ := by
    have hpyth : ‖ψ‖ ^ 2 = ‖c‖ ^ 2 + ‖v‖ ^ 2 := by
      have hv_perp' : ⟪v, π⟫_ℂ = 0 := by rw [← inner_conj_symm v π, hv_perp, map_zero]
      have hK : ⟪ψ, ψ⟫_ℂ = ((‖c‖ : ℂ) ^ 2) + ⟪v, v⟫_ℂ := by
        conv_lhs => rw [hdecomp]
        rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right, hππ, hv_perp, hv_perp']
        simp only [mul_one, mul_zero, zero_add, add_zero]
        rw [mul_comm (starRingEnd ℂ c) c, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow]
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hK
      exact Complex.ofReal_injective (by simpa [Complex.ofReal_pow, Complex.ofReal_add] using hK)
    nlinarith [norm_nonneg v, norm_nonneg ψ, sq_nonneg ‖c‖]
  rw [hdiff, V.symm.norm_map, norm_smul, norm_omegaPiThird_sub_one, one_mul]
  exact (hV_perp v hv_perp).trans
    (mul_le_mul_of_nonneg_left hv_le (Real.sqrt_nonneg ε₂))

/-! ### Total Variation Distance and Swap Test (`main.tex:389, 393-394`) -/

/-- Total variation distance `D(φ, ψ) = (1 / 2) ∑_x | |φ_x|² - |ψ_x|² |` between the
computational-basis measurement distributions of two quantum states (`main.tex:389`). -/
noncomputable def tvDist {Ω : Type*} [Fintype Ω] (φ ψ : EuclideanSpace ℂ Ω) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : Ω, |‖φ.ofLp x‖ ^ 2 - ‖ψ.ofLp x‖ ^ 2|

/-- **Total variation distance bound** (`main.tex:389`):
for any two unit quantum states `φ, ψ`, `D(φ, ψ) ≤ ‖φ - ψ‖`. -/
theorem tvDist_le_norm_sub {Ω : Type*} [Fintype Ω] {φ ψ : EuclideanSpace ℂ Ω}
    (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1) :
    tvDist φ ψ ≤ ‖φ - ψ‖ := by
  have hpoint : ∀ x : Ω,
      |‖φ.ofLp x‖ ^ 2 - ‖ψ.ofLp x‖ ^ 2| ≤ ‖(φ - ψ).ofLp x‖ * (‖φ.ofLp x‖ + ‖ψ.ofLp x‖) := by
    intro x
    have hdiff : |‖φ.ofLp x‖ ^ 2 - ‖ψ.ofLp x‖ ^ 2| =
        |‖φ.ofLp x‖ - ‖ψ.ofLp x‖| * (‖φ.ofLp x‖ + ‖ψ.ofLp x‖) := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
    rw [hdiff]
    exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le (φ.ofLp x) (ψ.ofLp x))
      (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hsum_le : ∑ x : Ω, |‖φ.ofLp x‖ ^ 2 - ‖ψ.ofLp x‖ ^ 2| ≤
      ∑ x : Ω, ‖(φ - ψ).ofLp x‖ * (‖φ.ofLp x‖ + ‖ψ.ofLp x‖) :=
    Finset.sum_le_sum fun x _ ↦ hpoint x
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun x : Ω ↦ ‖(φ - ψ).ofLp x‖) (fun x : Ω ↦ ‖φ.ofLp x‖ + ‖ψ.ofLp x‖)
  have hsum2 : ∑ x : Ω, (‖φ.ofLp x‖ + ‖ψ.ofLp x‖) ^ 2 ≤ 4 := by
    have hterm : ∀ x : Ω, (‖φ.ofLp x‖ + ‖ψ.ofLp x‖) ^ 2 ≤
        2 * ‖φ.ofLp x‖ ^ 2 + 2 * ‖ψ.ofLp x‖ ^ 2 := fun x ↦ by
      nlinarith [sq_nonneg (‖φ.ofLp x‖ - ‖ψ.ofLp x‖)]
    calc ∑ x : Ω, (‖φ.ofLp x‖ + ‖ψ.ofLp x‖) ^ 2
        ≤ ∑ x : Ω, (2 * ‖φ.ofLp x‖ ^ 2 + 2 * ‖ψ.ofLp x‖ ^ 2) :=
          Finset.sum_le_sum fun x _ ↦ hterm x
      _ = 2 * (∑ x : Ω, ‖φ.ofLp x‖ ^ 2) + 2 * (∑ x : Ω, ‖ψ.ofLp x‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 2 * ‖φ‖ ^ 2 + 2 * ‖ψ‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      _ = 4 := by rw [hφ, hψ]; norm_num
  have hsq_bound : (∑ x : Ω, |‖φ.ofLp x‖ ^ 2 - ‖ψ.ofLp x‖ ^ 2|) ^ 2 ≤ (2 * ‖φ - ψ‖) ^ 2 := by
    have hnn : 0 ≤ ∑ x : Ω, |‖φ.ofLp x‖ ^ 2 - ‖ψ.ofLp x‖ ^ 2| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hle1 := pow_le_pow_left₀ hnn hsum_le 2
    rw [← EuclideanSpace.norm_sq_eq] at hcs
    calc (∑ x : Ω, |‖φ.ofLp x‖ ^ 2 - ‖ψ.ofLp x‖ ^ 2|) ^ 2
        ≤ (∑ x : Ω, ‖(φ - ψ).ofLp x‖ * (‖φ.ofLp x‖ + ‖ψ.ofLp x‖)) ^ 2 := hle1
      _ ≤ ‖φ - ψ‖ ^ 2 * ∑ x : Ω, (‖φ.ofLp x‖ + ‖ψ.ofLp x‖) ^ 2 := hcs
      _ ≤ ‖φ - ψ‖ ^ 2 * 4 := mul_le_mul_of_nonneg_left hsum2 (sq_nonneg _)
      _ = (2 * ‖φ - ψ‖) ^ 2 := by ring
  have hlin : ∑ x : Ω, |‖φ.ofLp x‖ ^ 2 - ‖ψ.ofLp x‖ ^ 2| ≤ 2 * ‖φ - ψ‖ := by
    nlinarith [norm_nonneg (φ - ψ),
      Finset.sum_nonneg (s := Finset.univ) fun x _ ↦ abs_nonneg (‖φ.ofLp x‖ ^ 2 - ‖ψ.ofLp x‖ ^ 2)]
  rw [tvDist]
  linarith

/-- Tensor product `|0⟩ ⊗ φ ⊗ ψ` prepared as the input to the swap test (`main.tex:394`). -/
noncomputable def swapTestInput {Ω : Type*} (φ ψ : EuclideanSpace ℂ Ω) :
    EuclideanSpace ℂ (Bool × Ω × Ω) :=
  WithLp.toLp 2 fun p ↦ if p.1 = false then φ.ofLp p.2.1 * ψ.ofLp p.2.2 else 0

/-- The swap-test unitary `(H ⊗ I ⊗ I) ∘ cSWAP ∘ (H ⊗ I ⊗ I)` on `ℂ^(Bool × Ω × Ω)`
(`main.tex:394`). -/
noncomputable def swapTestOp (Ω : Type*) [Fintype Ω] :
    EuclideanSpace ℂ (Bool × Ω × Ω) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × Ω × Ω) where
  toFun s := WithLp.toLp 2 fun p ↦
    if p.1 = false then
      (1 / 2 : ℂ) * (s.ofLp (false, p.2.1, p.2.2) + s.ofLp (false, p.2.2, p.2.1) +
        s.ofLp (true, p.2.1, p.2.2) - s.ofLp (true, p.2.2, p.2.1))
    else
      (1 / 2 : ℂ) * (s.ofLp (false, p.2.1, p.2.2) - s.ofLp (false, p.2.2, p.2.1) +
        s.ofLp (true, p.2.1, p.2.2) + s.ofLp (true, p.2.2, p.2.1))
  invFun s := WithLp.toLp 2 fun p ↦
    if p.1 = false then
      (1 / 2 : ℂ) * (s.ofLp (false, p.2.1, p.2.2) + s.ofLp (false, p.2.2, p.2.1) +
        s.ofLp (true, p.2.1, p.2.2) - s.ofLp (true, p.2.2, p.2.1))
    else
      (1 / 2 : ℂ) * (s.ofLp (false, p.2.1, p.2.2) - s.ofLp (false, p.2.2, p.2.1) +
        s.ofLp (true, p.2.1, p.2.2) + s.ofLp (true, p.2.2, p.2.1))
  left_inv s := by
    ext ⟨b, x, y⟩
    cases b <;> simp only [↓reduceIte, Bool.true_eq_false] <;> ring
  right_inv s := by
    ext ⟨b, x, y⟩
    cases b <;> simp only [↓reduceIte, Bool.true_eq_false] <;> ring
  map_add' _ _ := by
    ext ⟨b, x, y⟩
    cases b <;> simp only [PiLp.add_apply, ↓reduceIte, Bool.true_eq_false] <;> ring
  map_smul' _ _ := by
    ext ⟨b, x, y⟩
    cases b <;>
      simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, ↓reduceIte,
        Bool.true_eq_false] <;> ring
  norm_map' s := by
    have hsq : ‖WithLp.toLp 2 (fun p : Bool × Ω × Ω ↦
        if p.1 = false then
          (1 / 2 : ℂ) * (s.ofLp (false, p.2.1, p.2.2) + s.ofLp (false, p.2.2, p.2.1) +
            s.ofLp (true, p.2.1, p.2.2) - s.ofLp (true, p.2.2, p.2.1))
        else
          (1 / 2 : ℂ) * (s.ofLp (false, p.2.1, p.2.2) - s.ofLp (false, p.2.2, p.2.1) +
            s.ofLp (true, p.2.1, p.2.2) + s.ofLp (true, p.2.2, p.2.1)))‖ ^ 2 = ‖s‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
        Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
      simp only [↓reduceIte, Bool.true_eq_false, ← Finset.sum_add_distrib]
      have hswap : ∀ f : Ω × Ω → ℝ, ∑ q : Ω × Ω, f (q.2, q.1) = ∑ q : Ω × Ω, f q := fun f ↦
        Finset.sum_equiv (Equiv.prodComm Ω Ω) (fun _ ↦ by simp) (fun _ _ ↦ rfl)
      have hnorm_mul_conj : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z ↦ by
        rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
      have hdouble : ∀ q : Ω × Ω,
          ‖(1 / 2 : ℂ) * (s.ofLp (false, q.1, q.2) - s.ofLp (false, q.2, q.1) +
              s.ofLp (true, q.1, q.2) + s.ofLp (true, q.2, q.1))‖ ^ 2 +
            ‖(1 / 2 : ℂ) * (s.ofLp (false, q.1, q.2) + s.ofLp (false, q.2, q.1) +
              s.ofLp (true, q.1, q.2) - s.ofLp (true, q.2, q.1))‖ ^ 2 =
          (1 / 2 : ℝ) * (‖s.ofLp (false, q.1, q.2) + s.ofLp (true, q.1, q.2)‖ ^ 2 +
            ‖s.ofLp (false, q.2, q.1) - s.ofLp (true, q.2, q.1)‖ ^ 2) := by
        intro q
        set u := s.ofLp (false, q.1, q.2) + s.ofLp (true, q.1, q.2)
        set v := s.ofLp (false, q.2, q.1) - s.ofLp (true, q.2, q.1)
        have h1 : s.ofLp (false, q.1, q.2) + s.ofLp (false, q.2, q.1) +
            s.ofLp (true, q.1, q.2) - s.ofLp (true, q.2, q.1) = u + v := by ring
        have h2 : s.ofLp (false, q.1, q.2) - s.ofLp (false, q.2, q.1) +
            s.ofLp (true, q.1, q.2) + s.ofLp (true, q.2, q.1) = u - v := by ring
        rw [h1, h2]
        have hK : ((‖(1 / 2 : ℂ) * (u - v)‖ ^ 2 + ‖(1 / 2 : ℂ) * (u + v)‖ ^ 2 : ℝ) : ℂ) =
            (((1 / 2 : ℝ) * (‖u‖ ^ 2 + ‖v‖ ^ 2) : ℝ) : ℂ) := by
          simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
            Complex.ofReal_ofNat, hnorm_mul_conj, map_mul, map_add, map_sub, map_div₀, map_one,
            map_ofNat]
          ring
        exact_mod_cast hK
      have hswap_eq :
          ∑ q : Ω × Ω, ‖s.ofLp (false, q.2, q.1) - s.ofLp (true, q.2, q.1)‖ ^ 2 =
            ∑ q : Ω × Ω, ‖s.ofLp (false, q.1, q.2) - s.ofLp (true, q.1, q.2)‖ ^ 2 :=
        hswap (fun q : Ω × Ω ↦ ‖s.ofLp (false, q.1, q.2) - s.ofLp (true, q.1, q.2)‖ ^ 2)
      calc ∑ q : Ω × Ω,
              (‖(1 / 2 : ℂ) * (s.ofLp (false, q.1, q.2) - s.ofLp (false, q.2, q.1) +
                  s.ofLp (true, q.1, q.2) + s.ofLp (true, q.2, q.1))‖ ^ 2 +
                ‖(1 / 2 : ℂ) * (s.ofLp (false, q.1, q.2) + s.ofLp (false, q.2, q.1) +
                  s.ofLp (true, q.1, q.2) - s.ofLp (true, q.2, q.1))‖ ^ 2)
          = (1 / 2 : ℝ) * (∑ q : Ω × Ω, ‖s.ofLp (false, q.1, q.2) + s.ofLp (true, q.1, q.2)‖ ^ 2 +
              ∑ q : Ω × Ω, ‖s.ofLp (false, q.2, q.1) - s.ofLp (true, q.2, q.1)‖ ^ 2) := by
            simp_rw [hdouble, ← Finset.mul_sum, Finset.sum_add_distrib]
        _ = ∑ q : Ω × Ω, (1 / 2 : ℝ) *
              (‖s.ofLp (false, q.1, q.2) + s.ofLp (true, q.1, q.2)‖ ^ 2 +
                ‖s.ofLp (false, q.1, q.2) - s.ofLp (true, q.1, q.2)‖ ^ 2) := by
            rw [hswap_eq, ← Finset.sum_add_distrib, Finset.mul_sum]
        _ = ∑ q : Ω × Ω, (‖s.ofLp (true, q.1, q.2)‖ ^ 2 + ‖s.ofLp (false, q.1, q.2)‖ ^ 2) := by
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            set x := s.ofLp (false, q.1, q.2)
            set y := s.ofLp (true, q.1, q.2)
            have hK : (((1 / 2 : ℝ) * (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) : ℝ) : ℂ) =
                ((‖y‖ ^ 2 + ‖x‖ ^ 2 : ℝ) : ℂ) := by
              simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
                Complex.ofReal_one, Complex.ofReal_ofNat, hnorm_mul_conj, map_add, map_sub]
              ring
            exact_mod_cast hK
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- **Swap-test acceptance probability** (`main.tex:393-394`):
for any two unit quantum states `φ, ψ`, measuring the ancilla qubit after the swap test gives
outcome `0` (`false`) with probability `(1 + |⟨φ | ψ⟩|²) / 2`. -/
theorem swapTest_prob_zero {Ω : Type*} [Fintype Ω] {φ ψ : EuclideanSpace ℂ Ω}
    (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1) :
    Cslib.Quantum.measureProb (swapTestOp Ω (swapTestInput φ ψ))
        (Finset.univ.filter fun p : Bool × Ω × Ω ↦ p.1 = false) =
      (1 + ‖⟪φ, ψ⟫_ℂ‖ ^ 2) / 2 := by
  rw [Cslib.Quantum.measureProb]
  let emb : Ω × Ω ↪ Bool × Ω × Ω := ⟨fun q ↦ (false, q), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hfilt : (Finset.univ.filter fun p : Bool × Ω × Ω ↦ p.1 = false) =
      Finset.univ.map emb := by
    ext ⟨b, q⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
    cases b
    · exact ⟨fun _ ↦ ⟨q, rfl⟩, fun _ ↦ rfl⟩
    · exact ⟨fun h ↦ (by cases h), fun ⟨_, h⟩ ↦ (by cases h)⟩
  rw [hfilt, Finset.sum_map]
  have hval : ∀ q : Ω × Ω, (swapTestOp Ω (swapTestInput φ ψ)).ofLp (emb q) =
      (1 / 2 : ℂ) * (φ.ofLp q.1 * ψ.ofLp q.2 + φ.ofLp q.2 * ψ.ofLp q.1) := by
    intro q
    change (1 / 2 : ℂ) * ((φ.ofLp q.1 * ψ.ofLp q.2) + (φ.ofLp q.2 * ψ.ofLp q.1) + 0 - 0) = _
    ring
  simp_rw [hval]
  have hnorm_mul_conj : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  have hK : ((∑ q : Ω × Ω, ‖(1 / 2 : ℂ) * (φ.ofLp q.1 * ψ.ofLp q.2 +
      φ.ofLp q.2 * ψ.ofLp q.1)‖ ^ 2 : ℝ) : ℂ) = (((1 + ‖⟪φ, ψ⟫_ℂ‖ ^ 2) / 2 : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_ofNat, hnorm_mul_conj, map_mul, map_add, map_div₀, map_one, map_ofNat]
    have hterm : ∀ q : Ω × Ω,
        (1 / 2 : ℂ) * (φ.ofLp q.1 * ψ.ofLp q.2 + φ.ofLp q.2 * ψ.ofLp q.1) *
          ((1 / 2 : ℂ) * (starRingEnd ℂ (φ.ofLp q.1) * starRingEnd ℂ (ψ.ofLp q.2) +
            starRingEnd ℂ (φ.ofLp q.2) * starRingEnd ℂ (ψ.ofLp q.1))) =
        (1 / 4 : ℂ) * ((φ.ofLp q.1 * starRingEnd ℂ (φ.ofLp q.1)) *
            (ψ.ofLp q.2 * starRingEnd ℂ (ψ.ofLp q.2)) +
          (φ.ofLp q.2 * starRingEnd ℂ (φ.ofLp q.2)) *
            (ψ.ofLp q.1 * starRingEnd ℂ (ψ.ofLp q.1)) +
          (ψ.ofLp q.2 * starRingEnd ℂ (φ.ofLp q.2)) *
            (φ.ofLp q.1 * starRingEnd ℂ (ψ.ofLp q.1)) +
          (ψ.ofLp q.1 * starRingEnd ℂ (φ.ofLp q.1)) *
            (φ.ofLp q.2 * starRingEnd ℂ (ψ.ofLp q.2))) := fun q ↦ by ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Fintype.sum_prod_type]
    have hnorm_φ : ∑ x : Ω, φ.ofLp x * starRingEnd ℂ (φ.ofLp x) = 1 := by
      have h := congrArg (Complex.ofReal : ℝ → ℂ) (EuclideanSpace.norm_sq_eq φ)
      rw [hφ, one_pow] at h
      simpa only [Complex.ofReal_sum, hnorm_mul_conj, Complex.ofReal_one] using h.symm
    have hnorm_ψ : ∑ x : Ω, ψ.ofLp x * starRingEnd ℂ (ψ.ofLp x) = 1 := by
      have h := congrArg (Complex.ofReal : ℝ → ℂ) (EuclideanSpace.norm_sq_eq ψ)
      rw [hψ, one_pow] at h
      simpa only [Complex.ofReal_sum, hnorm_mul_conj, Complex.ofReal_one] using h.symm
    have hinner_eq : ∑ x : Ω, ψ.ofLp x * starRingEnd ℂ (φ.ofLp x) = ⟪φ, ψ⟫_ℂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, RCLike.star_def]
    have hinner_conj : ∑ x : Ω, φ.ofLp x * starRingEnd ℂ (ψ.ofLp x) = starRingEnd ℂ ⟪φ, ψ⟫_ℂ := by
      rw [← hinner_eq, map_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [mul_comm]
    have hfac1 : ∀ f g : Ω → ℂ, ∑ x : Ω, ∑ y : Ω, f x * g y = (∑ x, f x) * (∑ y, g y) :=
      fun f g ↦ by simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hfac2 : ∀ f g : Ω → ℂ, ∑ x : Ω, ∑ y : Ω, f y * g x = (∑ y, f y) * (∑ x, g x) :=
      fun f g ↦ by simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hfac1 (fun x ↦ φ.ofLp x * starRingEnd ℂ (φ.ofLp x))
        (fun y ↦ ψ.ofLp y * starRingEnd ℂ (ψ.ofLp y)),
      hfac2 (fun y ↦ φ.ofLp y * starRingEnd ℂ (φ.ofLp y))
        (fun x ↦ ψ.ofLp x * starRingEnd ℂ (ψ.ofLp x)),
      hfac2 (fun y ↦ ψ.ofLp y * starRingEnd ℂ (φ.ofLp y))
        (fun x ↦ φ.ofLp x * starRingEnd ℂ (ψ.ofLp x)),
      hfac1 (fun x ↦ ψ.ofLp x * starRingEnd ℂ (φ.ofLp x))
        (fun y ↦ φ.ofLp y * starRingEnd ℂ (ψ.ofLp y)),
      hnorm_φ, hnorm_ψ, hinner_eq, hinner_conj]
    ring
  exact_mod_cast hK

end Papers.arxiv_2503_17308
