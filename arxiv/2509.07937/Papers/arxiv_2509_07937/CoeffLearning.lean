module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Savar D. Sinha, Yu Tong, "Improved
   Hamiltonian learning and sparsity testing through Bell sampling", arXiv:2509.07937,
   https://arxiv.org/abs/2509.07937. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product
public import Papers.arxiv_2509_07937.HamiltonianReshaping
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Coefficient Learning via Hamiltonian Reshaping (`Algorithm 4` / `𝒜^{II}`)

This module formalizes the randomized Hamiltonian-reshaping measurement shot and Algorithm 4
(`alg:intol_sparse_learn_ii`, `main.tex:490-511`) of S. D. Sinha and Y. Tong, *Improved
Hamiltonian learning and sparsity testing through Bell sampling* (`arXiv:2509.07937`), proved
completely from first principles under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2509_07937.reshapingUnitary`: random Pauli-twirled evolution unitary
  `∏_{i=1}^{r₂} Q_i U(τ/r₂) Q_i`.
* `Papers.arxiv_2509_07937.reshapingShotPMF`: single randomized Hamiltonian-reshaping
  measurement shot yielding a `±1` outcome.
* `Papers.arxiv_2509_07937.coeffLearnPMF`, `coeffLearnTotalTime`: Algorithm 4 (`𝒜^{II}`),
  estimating a single Pauli coefficient `μ_s` to precision `ε` with failure probability `≤ δ`
  and Heisenberg-limited total evolution time `O(log(log(2/ε)/δ) / ε)`.

## Main results

* `Papers.arxiv_2509_07937.expect_reshapingShotPMF`: exact expectation of a randomized
  reshaping shot equals `Re ⟨φ₀^s | (ℰ_{τ/r₂}†)^{r₂}(O) | φ₀^s⟩`.
* `Papers.arxiv_2509_07937.coeffLearnTotalTime_le`: deterministic total evolution time is
  bounded by `3 π N_exp / ε`.
* `Papers.arxiv_2509_07937.coeffLearnPMF_support_mem_Icc`: every supported output lies in
  `[-1, 1]` unconditionally.
* `Papers.arxiv_2509_07937.coeffLearnPMF_correct`: Algorithm 4 estimates `μ_s` within `ε`
  with probability `≥ 1 - δ`.
-/

public section

namespace Papers.arxiv_2509_07937

open Matrix Finset Real Set Cslib.Quantum Cslib.BitString

/-! ### Randomized Hamiltonian-reshaping measurement shot -/

/-- The unitary evolution `∏_{i=1}^{r₂} Q_i U(τ/r₂) Q_i` for a sequence `qs` of Pauli twirls
in `𝒦_{P_s}` (`main.tex:474, 500`). -/
noncomputable def reshapingUnitary {n : ℕ}
    (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (s : PauliIdx n) (δ : ℝ)
    {r₂ : ℕ} (qs : Fin r₂ → commSubgroup s) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  match r₂ with
  | 0 => 1
  | k + 1 =>
      (pauliOp (qs 0).1 * timeEvol H δ * pauliOp (qs 0).1) *
        reshapingUnitary H s δ (fun i : Fin k ↦ qs i.succ)

theorem reshapingUnitary_mem_unitaryGroup {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian)
    (s : PauliIdx n) (δ : ℝ) {r₂ : ℕ} (qs : Fin r₂ → commSubgroup s) :
    reshapingUnitary H s δ qs ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  induction r₂ with
  | zero => exact (Matrix.unitaryGroup _ ℂ).one_mem
  | succ k ih =>
    exact (Matrix.unitaryGroup _ ℂ).mul_mem
      ((Matrix.unitaryGroup _ ℂ).mul_mem
        ((Matrix.unitaryGroup _ ℂ).mul_mem (pauliOp_mem_unitaryGroup _)
          (timeEvol_mem_unitaryGroup hH δ))
        (pauliOp_mem_unitaryGroup _))
      (ih _)

/-- Averaging `W(qs)ᴴ O W(qs)` uniformly over `qs : Fin r₂ → commSubgroup s` equals
`(ℰ_δ†)^{r₂}(O)`. -/
theorem avg_reshapingUnitary_conj {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian)
    (s : PauliIdx n) (δ : ℝ) (r₂ : ℕ) (O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (((commSubgroup s).card ^ r₂ : ℂ)⁻¹) •
      ∑ qs : Fin r₂ → commSubgroup s,
        (reshapingUnitary H s δ qs)ᴴ * O * reshapingUnitary H s δ qs =
      (reshapingHeisenbergStep H s δ)^[r₂] O := by
  induction r₂ generalizing O with
  | zero =>
    simp [reshapingUnitary]
  | succ k ih =>
    rw [Function.iterate_succ, Function.comp_apply]
    have hsplit :
        ∑ qs : Fin (k + 1) → commSubgroup s,
          (reshapingUnitary H s δ qs)ᴴ * O * reshapingUnitary H s δ qs =
        ∑ q₀ : commSubgroup s, ∑ tail : Fin k → commSubgroup s,
          (reshapingUnitary H s δ tail)ᴴ *
            ((pauliOp q₀.1 * timeEvol (-H) δ * pauliOp q₀.1) * O *
              (pauliOp q₀.1 * timeEvol H δ * pauliOp q₀.1)) *
            reshapingUnitary H s δ tail := by
      let e : (Fin (k + 1) → commSubgroup s) ≃ commSubgroup s × (Fin k → commSubgroup s) :=
        Fin.consEquiv (fun _ ↦ commSubgroup s) |>.symm
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv e _ _ fun qs ↦ ?_
      have he0 : (e qs).1 = qs 0 := rfl
      have het : (e qs).2 = fun i : Fin k ↦ qs i.succ := rfl
      rw [he0, het, reshapingUnitary, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
        (pauliOp_isHermitian _).eq, conjTranspose_timeEvol hH, ← timeEvol_neg_ham]
      simp [Matrix.mul_assoc]
    rw [hsplit, Finset.sum_comm]
    have hpow : (((commSubgroup s).card ^ (k + 1) : ℂ)⁻¹) =
        (((commSubgroup s).card ^ k : ℂ)⁻¹) * (((commSubgroup s).card : ℂ)⁻¹) := by
      rw [pow_succ, mul_inv]
    rw [hpow, ← smul_smul, Finset.smul_sum]
    have hinner (tail : Fin k → commSubgroup s) :
        (((commSubgroup s).card : ℂ)⁻¹) •
          ∑ q₀ : commSubgroup s,
            (reshapingUnitary H s δ tail)ᴴ *
              ((pauliOp q₀.1 * timeEvol (-H) δ * pauliOp q₀.1) * O *
                (pauliOp q₀.1 * timeEvol H δ * pauliOp q₀.1)) *
              reshapingUnitary H s δ tail =
          (reshapingUnitary H s δ tail)ᴴ * reshapingHeisenbergStep H s δ O *
            reshapingUnitary H s δ tail := by
      rw [reshapingHeisenbergStep_eq, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_coe_sort (commSubgroup s)]
    simp_rw [hinner]
    exact ih (reshapingHeisenbergStep H s δ O)

/-- Projective `±1` measurement outcome distribution of a Hermitian involution `O` (`‖O‖₂ ≤ 1`)
on a unit state `ψ`: returns `true` (`+1`) with probability `(1 + Re ⟨ψ | O | ψ⟩) / 2`. -/
noncomputable def binaryObsMeasurePMF {n : ℕ}
    (O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hO : specNorm O ≤ 1)
    (ψ : EuclideanSpace ℂ (Fin n → Bool)) (hψ : ‖ψ‖ = 1) : PMF Bool :=
  have hre_abs : |(inner ℂ ψ (Matrix.toEuclideanCLM (𝕜 := ℂ) O ψ)).re| ≤ 1 := by
    calc |(inner ℂ ψ (Matrix.toEuclideanCLM (𝕜 := ℂ) O ψ)).re|
        ≤ ‖inner ℂ ψ (Matrix.toEuclideanCLM (𝕜 := ℂ) O ψ)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖ψ‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) O ψ‖ := norm_inner_le_norm _ _
      _ ≤ ‖ψ‖ * (specNorm O * ‖ψ‖) :=
          mul_le_mul_of_nonneg_left (norm_toEuclideanCLM_apply_le O ψ) (norm_nonneg _)
      _ ≤ 1 := by rw [hψ]; nlinarith
  have hmem :
      (1 + (inner ℂ ψ (Matrix.toEuclideanCLM (𝕜 := ℂ) O ψ)).re) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
    have hab := abs_le.mp hre_abs
    exact ⟨by linarith, by linarith⟩
  Cslib.Probability.PMF.coin
    ⟨(1 + (inner ℂ ψ (Matrix.toEuclideanCLM (𝕜 := ℂ) O ψ)).re) / 2, hmem⟩

/-- A single randomized Hamiltonian-reshaping shot measuring `O` (`main.tex:500-501`):
sample `Q₁, ..., Q_{r₂} ∼ Unif(𝒦_{P_s})`, evolve `|φ₀^s⟩` under `W(qs)`, and measure `O`. -/
noncomputable def reshapingShotPMF {n : ℕ}
    (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hH : H.IsHermitian)
    {s : PauliIdx n} (hs : s ≠ 0) (τ : ℝ) (r₂ : ℕ)
    (O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hO : specNorm O ≤ 1) : PMF Bool :=
  let _ : Nonempty (commSubgroup s) := ⟨⟨0, zero_mem_commSubgroup s⟩⟩
  (Cslib.Probability.PMF.uniformOfFintype (Fin r₂ → commSubgroup s)).bind fun qs ↦
    let U := reshapingUnitary H s (τ / r₂) qs
    let hU := reshapingUnitary_mem_unitaryGroup hH s (τ / r₂) qs
    let ψ := Matrix.toEuclideanCLM (𝕜 := ℂ) U (initState hs)
    have hψ : ‖ψ‖ = 1 := by
      rw [show ‖ψ‖ = ‖initState hs‖ from norm_toEuclideanCLM_unitary hU (initState hs),
        norm_initState hs]
    binaryObsMeasurePMF O hO ψ hψ

private theorem binaryObsMeasurePMF_expect {n : ℕ}
    (O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hO : specNorm O ≤ 1)
    (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (v : EuclideanSpace ℂ (Fin n → Bool))
    (hψ : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U v‖ = 1) :
    ∑ b : Bool, (binaryObsMeasurePMF O hO (Matrix.toEuclideanCLM (𝕜 := ℂ) U v) hψ b).toReal *
        (if b then (1 : ℝ) else -1) =
      (inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) (Uᴴ * O * U) v)).re := by
  set ψ := Matrix.toEuclideanCLM (𝕜 := ℂ) U v
  rw [Fintype.sum_bool, binaryObsMeasurePMF]
  simp only [Cslib.Probability.PMF.coin_apply_toReal, ↓reduceIte, Bool.false_eq_true, mul_one,
    mul_neg]
  have hlin : (1 + (inner ℂ ψ (Matrix.toEuclideanCLM (𝕜 := ℂ) O ψ)).re) / 2 +
      -(1 - (1 + (inner ℂ ψ (Matrix.toEuclideanCLM (𝕜 := ℂ) O ψ)).re) / 2) =
      (inner ℂ ψ (Matrix.toEuclideanCLM (𝕜 := ℂ) O ψ)).re := by ring
  rw [hlin]
  congr 1
  have hlin' (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
      (w : EuclideanSpace ℂ (Fin n → Bool)) :
      Matrix.toEuclideanCLM (𝕜 := ℂ) M w = M.toEuclideanLin w :=
    congrArg (fun f : _ →ₗ[ℂ] _ ↦ f w) (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin M)
  have h := LinearMap.adjoint_inner_right (A := U.toEuclideanLin) v
    (O.toEuclideanLin (U.toEuclideanLin v))
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint] at h
  rw [show ψ = Matrix.toEuclideanCLM (𝕜 := ℂ) U v from rfl,
    hlin' U, hlin' O, ← h, ← hlin' Uᴴ, ← hlin' O, ← hlin' U]
  congr 1
  simp [map_mul]

private theorem reshapingShotPMF_toReal {n : ℕ}
    (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hH : H.IsHermitian)
    {s : PauliIdx n} (hs : s ≠ 0) (τ : ℝ) (r₂ : ℕ)
    (O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hO : specNorm O ≤ 1) (b : Bool) :
    (reshapingShotPMF H hH hs τ r₂ O hO b).toReal =
      ∑ qs : Fin r₂ → commSubgroup s,
        (((commSubgroup s).card : ℝ) ^ r₂)⁻¹ *
          (binaryObsMeasurePMF O hO
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (reshapingUnitary H s (τ / r₂) qs) (initState hs))
            (by
              rw [norm_toEuclideanCLM_unitary (reshapingUnitary_mem_unitaryGroup hH s _ qs),
                norm_initState hs]) b).toReal := by
  let _ : Nonempty (commSubgroup s) := ⟨⟨0, zero_mem_commSubgroup s⟩⟩
  have hcard :
      (Fintype.card (Fin r₂ → commSubgroup s) : ℝ) = ((commSubgroup s).card : ℝ) ^ r₂ := by
    simp
  rw [reshapingShotPMF, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun qs _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _))]
  refine Finset.sum_congr rfl fun qs _ ↦ ?_
  rw [ENNReal.toReal_mul, Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, hcard]

/-- Exact expectation of `(if b then 1 else -1)` under `reshapingShotPMF` equals
`Re ⟨φ₀^s | (ℰ_{τ/r₂}†)^{r₂}(O) | φ₀^s⟩`. -/
theorem expect_reshapingShotPMF {n : ℕ}
    (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hH : H.IsHermitian)
    {s : PauliIdx n} (hs : s ≠ 0) (τ : ℝ) (r₂ : ℕ)
    (O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hO : specNorm O ≤ 1) :
    ∑ b : Bool, (reshapingShotPMF H hH hs τ r₂ O hO b).toReal * (if b then (1 : ℝ) else -1) =
      (inner ℂ (initState hs)
        (Matrix.toEuclideanCLM (𝕜 := ℂ)
          ((reshapingHeisenbergStep H s (τ / r₂))^[r₂] O) (initState hs))).re := by
  have hexpand :
      ∑ b : Bool, (reshapingShotPMF H hH hs τ r₂ O hO b).toReal * (if b then (1 : ℝ) else -1) =
        (((commSubgroup s).card : ℝ) ^ r₂)⁻¹ *
          ∑ qs : Fin r₂ → commSubgroup s,
            (inner ℂ (initState hs)
              (Matrix.toEuclideanCLM (𝕜 := ℂ)
                ((reshapingUnitary H s (τ / r₂) qs)ᴴ * O * reshapingUnitary H s (τ / r₂) qs)
                (initState hs))).re := by
    simp_rw [reshapingShotPMF_toReal, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun qs _ ↦ ?_
    conv_lhs => arg 2; ext b; rw [mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    have hψ : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (reshapingUnitary H s (τ / r₂) qs) (initState hs)‖ =
        1 := by
      rw [norm_toEuclideanCLM_unitary (reshapingUnitary_mem_unitaryGroup hH s _ qs),
        norm_initState hs]
    exact binaryObsMeasurePMF_expect O hO (reshapingUnitary H s (τ / r₂) qs) (initState hs) hψ
  rw [hexpand, ← avg_reshapingUnitary_conj hH s (τ / r₂) r₂ O, map_smul, map_sum,
    smul_apply, sum_apply, inner_smul_right, inner_sum, Complex.mul_re, Complex.re_sum]
  have hcast : ((commSubgroup s).card ^ r₂ : ℂ)⁻¹ =
      ((((commSubgroup s).card : ℝ) ^ r₂)⁻¹ : ℝ) := by push_cast; rfl
  rw [hcast, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-! ### Algorithm 4 (`alg:intol_sparse_learn_ii`, `𝒜^{II}`) -/

/-- Number of ternary-search iterations `K = ⌈log(2 / ε) / log(3 / 2)⌉` in Algorithm 4. -/
noncomputable def coeffLearnRounds (ε : ℝ) : ℕ :=
  if ε < 1 then Nat.ceil (Real.log (2 / ε) / Real.log (3 / 2)) else 0

theorem coeffLearnRounds_eq_of_lt {ε : ℝ} (hε : ε < 1) :
    coeffLearnRounds ε = Nat.ceil (Real.log (2 / ε) / Real.log (3 / 2)) := by
  simp [coeffLearnRounds, hε]

/-- Number of shots per observable per iteration `N_exp` in Algorithm 4 (`main.tex:495`). -/
noncomputable def coeffLearnShotsPerRound (ε δ : ℝ) : ℕ :=
  let K := max 1 (coeffLearnRounds ε)
  max 1 (Nat.ceil (200 * Real.log (4 * (K : ℝ) / δ)))

theorem coeffLearnShotsPerRound_eq (ε δ : ℝ) :
    coeffLearnShotsPerRound ε δ =
      max 1 (Nat.ceil (200 * Real.log (4 * max 1 (coeffLearnRounds ε : ℝ) / δ))) := by
  simp [coeffLearnShotsPerRound, Nat.cast_max]

/-- One ternary-search step updating `[a, b]` using `N_exp` shots of `Q_s⁺` and `Q_s⁻`
(`main.tex:497-506`). -/
noncomputable def coeffLearnStepPMF {n : ℕ}
    (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hH : H.IsHermitian)
    {s : PauliIdx n} (hs : s ≠ 0) (M : ℕ) (N_exp : ℕ) (ab : ℝ × ℝ) : PMF (ℝ × ℝ) :=
  let a := ab.1
  let b := ab.2
  let τ := Real.pi / (2 * (b - a))
  let r₂ := max 1 (Nat.ceil (40 * (M : ℝ) ^ 2 * τ ^ 2))
  let pPlus := reshapingShotPMF H hH hs τ r₂ (obsPlus hs) (obsPlus_specNorm hs).le
  let pMinus := reshapingShotPMF H hH hs τ r₂ (obsMinus hs) (obsMinus_specNorm hs).le
  (Cslib.Probability.PMF.pi (fun _ : Fin N_exp ↦ pPlus)).bind fun ω₁ ↦
    (Cslib.Probability.PMF.pi (fun _ : Fin N_exp ↦ pMinus)).map fun ω₂ ↦
      let cHat : ℝ := (∑ i : Fin N_exp, if ω₁ i then (1 : ℝ) else -1) / (N_exp : ℝ)
      let sHat : ℝ := (∑ i : Fin N_exp, if ω₂ i then (1 : ℝ) else -1) / (N_exp : ℝ)
      let θ := (a + b) * Real.pi / (2 * (b - a))
      let imRot := Real.sin θ * cHat + Real.cos θ * sHat
      if imRot ≤ 0 then ((2 * a + b) / 3, b) else (a, (a + 2 * b) / 3)

/-- `k`-step iteration of `coeffLearnStepPMF` starting from `[-1, 1]`. -/
noncomputable def coeffLearnIterPMF {n : ℕ}
    (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hH : H.IsHermitian)
    {s : PauliIdx n} (hs : s ≠ 0) (M N_exp : ℕ) : ℕ → PMF (ℝ × ℝ)
  | 0 => PMF.pure (-1, 1)
  | k + 1 => (coeffLearnIterPMF H hH hs M N_exp k).bind (coeffLearnStepPMF H hH hs M N_exp)

/-- **Algorithm 4 (`alg:intol_sparse_learn_ii`, `main.tex:490-511`)**: estimates Pauli
coefficient `μ_s` of `H` to precision `ε` with failure probability `≤ δ`. -/
noncomputable def coeffLearnPMF {n : ℕ}
    (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hH : H.IsHermitian)
    {s : PauliIdx n} (hs : s ≠ 0) (M : ℕ) (ε δ : ℝ) : PMF ℝ :=
  (coeffLearnIterPMF H hH hs M (coeffLearnShotsPerRound ε δ) (coeffLearnRounds ε)).map
    fun ab ↦ (ab.1 + ab.2) / 2

/-- Deterministic total evolution time of Algorithm 4 (`main.tex:496-507`). -/
noncomputable def coeffLearnTotalTime (ε δ : ℝ) : ℝ :=
  2 * (coeffLearnShotsPerRound ε δ : ℝ) *
    ∑ l ∈ Finset.range (coeffLearnRounds ε), (Real.pi / 4) * (3 / 2 : ℝ) ^ l

theorem coeffLearnTotalTime_nonneg (ε δ : ℝ) : 0 ≤ coeffLearnTotalTime ε δ := by
  rw [coeffLearnTotalTime]
  positivity

/-- Geometric sum bound on `coeffLearnTotalTime`: `T ≤ 3 π N_exp / ε`. -/
theorem coeffLearnTotalTime_le {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    coeffLearnTotalTime ε δ ≤
      3 * Real.pi * (coeffLearnShotsPerRound ε δ : ℝ) / ε := by
  rw [coeffLearnTotalTime]
  set K := coeffLearnRounds ε with hK_def
  have hsum : ∑ l ∈ Finset.range K, (3 / 2 : ℝ) ^ l = 2 * ((3 / 2 : ℝ) ^ K - 1) := by
    have h := geom_sum_eq (show (3 / 2 : ℝ) ≠ 1 by norm_num) K
    rw [h]
    ring
  rw [← Finset.mul_sum, hsum]
  have hlog32 : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hK_le : (K : ℝ) < Real.log (2 / ε) / Real.log (3 / 2) + 1 := by
    rw [hK_def, coeffLearnRounds]
    simp only [hε1, ↓reduceIte]
    exact Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by rw [one_le_div hε0]; linarith))
      hlog32.le)
  have hpow_le : (3 / 2 : ℝ) ^ K ≤ 3 / ε := by
    have h1 : (3 / 2 : ℝ) ^ K = Real.exp ((K : ℝ) * Real.log (3 / 2)) := by
      rw [← Real.exp_log (pow_pos (show (0 : ℝ) < 3 / 2 by norm_num) K), Real.log_pow]
    rw [h1]
    have h2 : (K : ℝ) * Real.log (3 / 2) ≤ Real.log (2 / ε) + Real.log (3 / 2) := by
      have hm := mul_le_mul_of_nonneg_right hK_le.le hlog32.le
      rw [add_mul, div_mul_cancel₀ _ hlog32.ne', one_mul] at hm
      exact hm
    calc Real.exp ((K : ℝ) * Real.log (3 / 2))
        ≤ Real.exp (Real.log (2 / ε) + Real.log (3 / 2)) := Real.exp_le_exp.mpr h2
      _ = Real.exp (Real.log (2 / ε)) * Real.exp (Real.log (3 / 2)) := Real.exp_add _ _
      _ = (2 / ε) * (3 / 2) := by
          rw [Real.exp_log (div_pos zero_lt_two hε0), Real.exp_log (by norm_num)]
      _ = 3 / ε := by ring
  have hshots : 0 ≤ (coeffLearnShotsPerRound ε δ : ℝ) := Nat.cast_nonneg _
  have hstep : 2 * (coeffLearnShotsPerRound ε δ : ℝ) *
      (Real.pi / 4 * (2 * ((3 / 2 : ℝ) ^ K - 1))) ≤
      2 * (coeffLearnShotsPerRound ε δ : ℝ) * (Real.pi / 4 * (2 * (3 / ε))) := by
    have : 0 ≤ 2 * (coeffLearnShotsPerRound ε δ : ℝ) * (Real.pi / 4) := by positivity
    nlinarith
  refine hstep.trans_eq ?_
  ring

/-- Pure deterministic trisection step: if `cHat` and `sHat` approximate `cos(2 μ τ)` and
`-sin(2 μ τ)` within `< 1/5` where `τ = π / (2 (b - a))`, then updating `[a, b]` keeps `μ`
inside a subinterval of `[-1, 1]` of width `(2/3) (b - a)`. -/
private theorem coeffLearn_trisection_det {a b μ cHat sHat : ℝ}
    (hab : a < b) (hsub : -1 ≤ a ∧ b ≤ 1) (hμ : a ≤ μ ∧ μ ≤ b)
    (hc_err : |cHat - Real.cos (2 * μ * (Real.pi / (2 * (b - a))))| < 1 / 5)
    (hs_err : |sHat - (-Real.sin (2 * μ * (Real.pi / (2 * (b - a)))))| < 1 / 5) :
    let θ := (a + b) * Real.pi / (2 * (b - a))
    let imRot := Real.sin θ * cHat + Real.cos θ * sHat
    let p := if imRot ≤ 0 then ((2 * a + b) / 3, b) else (a, (a + 2 * b) / 3)
    p.1 ≤ μ ∧ μ ≤ p.2 ∧ p.2 - p.1 = (2 / 3 : ℝ) * (b - a) ∧ -1 ≤ p.1 ∧ p.2 ≤ 1 := by
  intro θ imRot p
  set τ := Real.pi / (2 * (b - a)) with hτ_def
  set φ := 2 * μ * τ - θ with hφ_def
  have hφ_eq : φ = Real.pi * (μ - (a + b) / 2) / (b - a) := by
    rw [hφ_def, hτ_def]
    dsimp only [θ]
    field_simp [(sub_pos.mpr hab).ne']
  have hφ_lo : -(Real.pi / 2) ≤ φ := by
    rw [hφ_eq, le_div_iff₀ (sub_pos.mpr hab)]
    nlinarith [Real.pi_pos, hμ.1]
  have hφ_hi : φ ≤ Real.pi / 2 := by
    rw [hφ_eq, div_le_iff₀ (sub_pos.mpr hab)]
    nlinarith [Real.pi_pos, hμ.2]
  have him_exact : Real.sin θ * Real.cos (2 * μ * τ) + Real.cos θ * (-Real.sin (2 * μ * τ)) =
      -Real.sin φ := by
    rw [hφ_def, Real.sin_sub]; ring
  have him_err : |imRot - (-Real.sin φ)| < 2 / 5 := by
    have hEq : imRot - (-Real.sin φ) =
        Real.sin θ * (cHat - Real.cos (2 * μ * τ)) +
          Real.cos θ * (sHat - (-Real.sin (2 * μ * τ))) := by
      rw [← him_exact]; simp only [imRot]; ring
    rw [hEq]
    calc |Real.sin θ * (cHat - Real.cos (2 * μ * τ)) +
            Real.cos θ * (sHat - (-Real.sin (2 * μ * τ)))|
        ≤ |Real.sin θ * (cHat - Real.cos (2 * μ * τ))| +
            |Real.cos θ * (sHat - (-Real.sin (2 * μ * τ)))| := abs_add_le _ _
      _ = |Real.sin θ| * |cHat - Real.cos (2 * μ * τ)| +
            |Real.cos θ| * |sHat - (-Real.sin (2 * μ * τ))| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * |cHat - Real.cos (2 * μ * τ)| + 1 * |sHat - (-Real.sin (2 * μ * τ))| := by
          gcongr
          · exact Real.abs_sin_le_one θ
          · exact Real.abs_cos_le_one θ
      _ < 2 / 5 := by linarith
  have him_ab := abs_lt.mp him_err
  by_cases hle0 : imRot ≤ 0
  · simp only [p, hle0, ↓reduceIte]
    have hsin_gt : -(1 / 2 : ℝ) < Real.sin φ := by linarith
    have hφ_gt : -(Real.pi / 6) < φ := by
      by_contra hle_phi
      push Not at hle_phi
      have hsin_le : Real.sin φ ≤ Real.sin (-(Real.pi / 6)) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two hφ_lo (by linarith [Real.pi_pos]) hle_phi
      rw [Real.sin_neg, Real.sin_pi_div_six] at hsin_le
      linarith
    have hμ_ge : (2 * a + b) / 3 ≤ μ := by
      rw [hφ_eq, lt_div_iff₀ (sub_pos.mpr hab)] at hφ_gt
      nlinarith [Real.pi_pos]
    exact ⟨hμ_ge, hμ.2, by ring, by linarith [hsub.1], hsub.2⟩
  · simp only [p, hle0, ↓reduceIte]
    have hsin_lt : Real.sin φ < 1 / 2 := by linarith
    have hφ_lt : φ < Real.pi / 6 := by
      by_contra hge_phi
      push Not at hge_phi
      have hsin_ge : Real.sin (Real.pi / 6) ≤ Real.sin φ :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hφ_hi hge_phi
      rw [Real.sin_pi_div_six] at hsin_ge
      linarith
    have hμ_le : μ ≤ (a + 2 * b) / 3 := by
      rw [hφ_eq, div_lt_iff₀ (sub_pos.mpr hab)] at hφ_lt
      nlinarith [Real.pi_pos]
    exact ⟨hμ.1, hμ_le, by ring, hsub.1, by linarith [hsub.2]⟩

/-- Reshaping expectation bias on unit-spectral-norm observable `O` is at most `1/10`
when `r₂ = max 1 ⌈40 M² τ²⌉`. -/
private theorem coeffLearn_bias_le {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) (hTr : H.trace = 0)
    {s : PauliIdx n} (hs : s ≠ 0) {M : ℕ} (hspec : specNorm H ≤ (M : ℝ))
    {τ : ℝ} (hτpos : 0 < τ) (O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hOnorm : specNorm O = 1) :
    let r₂ := max 1 (Nat.ceil (40 * (M : ℝ) ^ 2 * τ ^ 2))
    |(inner ℂ (initState hs) (Matrix.toEuclideanCLM (𝕜 := ℂ)
        ((reshapingHeisenbergStep H s (τ / r₂))^[r₂] O) (initState hs))).re -
      (inner ℂ (initState hs) (Matrix.toEuclideanCLM (𝕜 := ℂ)
        (idealHeisenbergStep H s τ O) (initState hs))).re| ≤ 1 / 10 := by
  intro r₂
  have hr₂pos : 0 < r₂ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hsub_inner :
      (inner ℂ (initState hs) (Matrix.toEuclideanCLM (𝕜 := ℂ)
          ((reshapingHeisenbergStep H s (τ / r₂))^[r₂] O) (initState hs))).re -
        (inner ℂ (initState hs) (Matrix.toEuclideanCLM (𝕜 := ℂ)
          (idealHeisenbergStep H s τ O) (initState hs))).re =
      (inner ℂ (initState hs) (Matrix.toEuclideanCLM (𝕜 := ℂ)
        ((reshapingHeisenbergStep H s (τ / r₂))^[r₂] O -
          idealHeisenbergStep H s τ O) (initState hs))).re := by
    rw [map_sub, sub_apply, inner_sub_right, Complex.sub_re]
  rw [hsub_inner]
  have hnorm := specNorm_reshaping_iter_sub_ideal_le hH hTr hs hr₂pos hτpos.le O
  rw [hOnorm, mul_one] at hnorm
  set D := (reshapingHeisenbergStep H s (τ / r₂))^[r₂] O - idealHeisenbergStep H s τ O
  have hinner_le :
      |(inner ℂ (initState hs) (Matrix.toEuclideanCLM (𝕜 := ℂ) D (initState hs))).re| ≤
        specNorm D := by
    calc |(inner ℂ (initState hs) (Matrix.toEuclideanCLM (𝕜 := ℂ) D (initState hs))).re|
        ≤ ‖inner ℂ (initState hs) (Matrix.toEuclideanCLM (𝕜 := ℂ) D (initState hs))‖ :=
          Complex.abs_re_le_norm _
      _ ≤ ‖initState hs‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) D (initState hs)‖ :=
          norm_inner_le_norm _ _
      _ ≤ ‖initState hs‖ * (specNorm D * ‖initState hs‖) :=
          mul_le_mul_of_nonneg_left (norm_toEuclideanCLM_apply_le D (initState hs)) (norm_nonneg _)
      _ = specNorm D := by rw [norm_initState hs]; ring
  refine (hinner_le.trans hnorm).trans ?_
  have hr₂_ge : 40 * (M : ℝ) ^ 2 * τ ^ 2 ≤ (r₂ : ℝ) := by
    calc 40 * (M : ℝ) ^ 2 * τ ^ 2
        ≤ (Nat.ceil (40 * (M : ℝ) ^ 2 * τ ^ 2) : ℝ) := Nat.le_ceil _
      _ ≤ (r₂ : ℝ) := Nat.cast_le.mpr (le_max_right 1 _)
  have hH2 : specNorm H ^ 2 ≤ (M : ℝ) ^ 2 :=
    pow_le_pow_left₀ (specNorm_nonneg H) hspec 2
  rw [div_le_iff₀ (Nat.cast_pos.mpr hr₂pos)]
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hH2 (by norm_num : (0 : ℝ) ≤ 4)) (sq_nonneg τ)
  linarith

/-- Two-sided Hoeffding bound for `N_exp` i.i.d. `±1` shots at deviation `1/10`. -/
private theorem coeffLearn_hoeffding_err (N_exp : ℕ) (p : PMF Bool) :
    ((Cslib.Probability.PMF.pi (fun _ : Fin N_exp ↦ p)).toOuterMeasure
      {ω : Fin N_exp → Bool | (1 / 10 : ℝ) ≤
        |(∑ i : Fin N_exp, (if ω i then (1 : ℝ) else -1)) / (N_exp : ℝ) -
          ∑ x : Bool, (p x).toReal * (if x then (1 : ℝ) else -1)|}).toReal ≤
      2 * Real.exp (-(N_exp : ℝ) / 200) := by
  let score : Bool → ℝ := fun x ↦ if x then 1 else -1
  have hscore_le : ∀ x : Bool, |score x| ≤ 1 := fun x ↦ by cases x <;> norm_num [score]
  have hh := Cslib.Probability.PMF.pi_abs_sum_div_sub_sum_mul_ge_le (m := N_exp) p score
    hscore_le (γ := 1 / 10) (by norm_num)
  have hle := (ENNReal.le_ofReal_iff_toReal_le
    (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) (by positivity)).mp hh
  refine hle.trans_eq ?_
  congr 2; ring

/-- Helper: single ternary-search step preserves `μ ∈ [a, b] ⊆ [-1, 1]` and multiplies width
by `2/3` with failure probability at most `4 exp(-N_exp / 200)`. -/
private theorem coeffLearnStepPMF_correct {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) (hTr : H.trace = 0)
    {s : PauliIdx n} (hs : s ≠ 0) {M N_exp : ℕ} (hspec : specNorm H ≤ (M : ℝ))
    {a b : ℝ} (hab : a < b) (hsub : -1 ≤ a ∧ b ≤ 1)
    (hμ : a ≤ (pauliCoeff H s).re ∧ (pauliCoeff H s).re ≤ b) :
    ((coeffLearnStepPMF H hH hs M N_exp (a, b)).toOuterMeasure
      {p : ℝ × ℝ | ¬ (p.1 ≤ (pauliCoeff H s).re ∧ (pauliCoeff H s).re ≤ p.2 ∧
        p.2 - p.1 = (2 / 3 : ℝ) * (b - a) ∧ -1 ≤ p.1 ∧ p.2 ≤ 1)}).toReal ≤
      4 * Real.exp (-(N_exp : ℝ) / 200) := by
  set μ := (pauliCoeff H s).re
  set τ := Real.pi / (2 * (b - a))
  set r₂ := max 1 (Nat.ceil (40 * (M : ℝ) ^ 2 * τ ^ 2))
  have hτpos : 0 < τ := div_pos Real.pi_pos (by linarith)
  set pPlus := reshapingShotPMF H hH hs τ r₂ (obsPlus hs) (obsPlus_specNorm hs).le
  set pMinus := reshapingShotPMF H hH hs τ r₂ (obsMinus hs) (obsMinus_specNorm hs).le
  have hbiasPlus :
      |∑ x : Bool, (pPlus x).toReal * (if x then (1 : ℝ) else -1) - Real.cos (2 * μ * τ)| ≤
        1 / 10 := by
    rw [expect_reshapingShotPMF, ← ideal_expect_obsPlus hH hs τ]
    exact coeffLearn_bias_le hH hTr hs hspec hτpos (obsPlus hs) (obsPlus_specNorm hs)
  have hbiasMinus :
      |∑ x : Bool, (pMinus x).toReal * (if x then (1 : ℝ) else -1) - (-Real.sin (2 * μ * τ))| ≤
        1 / 10 := by
    rw [expect_reshapingShotPMF, ← ideal_expect_obsMinus hH hs τ]
    exact coeffLearn_bias_le hH hTr hs hspec hτpos (obsMinus hs) (obsMinus_specNorm hs)
  let μ₁ := Cslib.Probability.PMF.pi (fun _ : Fin N_exp ↦ pPlus)
  let μ₂ := Cslib.Probability.PMF.pi (fun _ : Fin N_exp ↦ pMinus)
  let good₁ : Set (Fin N_exp → Bool) :=
    {ω₁ | |(∑ i : Fin N_exp, if ω₁ i then (1 : ℝ) else -1) / (N_exp : ℝ) -
      ∑ x : Bool, (pPlus x).toReal * (if x then (1 : ℝ) else -1)| < 1 / 10}
  let bad : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | ¬ (p.1 ≤ μ ∧ μ ≤ p.2 ∧ p.2 - p.1 = (2 / 3 : ℝ) * (b - a) ∧ -1 ≤ p.1 ∧ p.2 ≤ 1)}
  have herr1 : (μ₁.toOuterMeasure good₁ᶜ).toReal ≤ 2 * Real.exp (-(N_exp : ℝ) / 200) := by
    have hcomp : good₁ᶜ = {ω₁ | (1 / 10 : ℝ) ≤
        |(∑ i : Fin N_exp, if ω₁ i then (1 : ℝ) else -1) / (N_exp : ℝ) -
          ∑ x : Bool, (pPlus x).toReal * (if x then (1 : ℝ) else -1)|} := by
      ext ω₁; simp [good₁]
    rw [hcomp]
    exact coeffLearn_hoeffding_err N_exp pPlus
  let stepFn (ω₁ ω₂ : Fin N_exp → Bool) : ℝ × ℝ :=
    let cHat : ℝ := (∑ i : Fin N_exp, if ω₁ i then (1 : ℝ) else -1) / (N_exp : ℝ)
    let sHat : ℝ := (∑ i : Fin N_exp, if ω₂ i then (1 : ℝ) else -1) / (N_exp : ℝ)
    let θ := (a + b) * Real.pi / (2 * (b - a))
    let imRot := Real.sin θ * cHat + Real.cos θ * sHat
    if imRot ≤ 0 then ((2 * a + b) / 3, b) else (a, (a + 2 * b) / 3)
  have herr2 (ω₁ : Fin N_exp → Bool) (hω₁ : ω₁ ∈ good₁) :
      ((μ₂.map (stepFn ω₁)).toOuterMeasure bad).toReal ≤ 2 * Real.exp (-(N_exp : ℝ) / 200) := by
    have hmono :
        (μ₂.map (stepFn ω₁)).toOuterMeasure bad ≤
        μ₂.toOuterMeasure {ω₂ | (1 / 10 : ℝ) ≤
          |(∑ i : Fin N_exp, if ω₂ i then (1 : ℝ) else -1) / (N_exp : ℝ) -
            ∑ x : Bool, (pMinus x).toReal * (if x then (1 : ℝ) else -1)|} := by
      rw [PMF.toOuterMeasure_map_apply]
      refine μ₂.toOuterMeasure.mono fun ω₂ hω₂ ↦ ?_
      by_contra hlt
      simp only [Set.mem_ofPred_eq, not_le] at hlt
      have hc_err :
          |(∑ i : Fin N_exp, if ω₁ i then (1 : ℝ) else -1) / (N_exp : ℝ) - Real.cos (2 * μ * τ)| <
            1 / 5 := by
        have htri := abs_add_le
          ((∑ i : Fin N_exp, if ω₁ i then (1 : ℝ) else -1) / (N_exp : ℝ) -
            ∑ x : Bool, (pPlus x).toReal * (if x then (1 : ℝ) else -1))
          (∑ x : Bool, (pPlus x).toReal * (if x then (1 : ℝ) else -1) - Real.cos (2 * μ * τ))
        have h1 : |(∑ i : Fin N_exp, if ω₁ i then (1 : ℝ) else -1) / (N_exp : ℝ) -
            ∑ x : Bool, (pPlus x).toReal * (if x then (1 : ℝ) else -1)| < 1 / 10 := hω₁
        have hEq :
            (∑ i : Fin N_exp, if ω₁ i then (1 : ℝ) else -1) / (N_exp : ℝ) - Real.cos (2 * μ * τ) =
            ((∑ i : Fin N_exp, if ω₁ i then (1 : ℝ) else -1) / (N_exp : ℝ) -
              ∑ x : Bool, (pPlus x).toReal * (if x then (1 : ℝ) else -1)) +
            (∑ x : Bool, (pPlus x).toReal * (if x then (1 : ℝ) else -1) -
              Real.cos (2 * μ * τ)) := by ring
        rw [hEq]; linarith
      have hs_err :
          |(∑ i : Fin N_exp, if ω₂ i then (1 : ℝ) else -1) / (N_exp : ℝ) -
            (-Real.sin (2 * μ * τ))| < 1 / 5 := by
        have htri := abs_add_le
          ((∑ i : Fin N_exp, if ω₂ i then (1 : ℝ) else -1) / (N_exp : ℝ) -
            ∑ x : Bool, (pMinus x).toReal * (if x then (1 : ℝ) else -1))
          (∑ x : Bool, (pMinus x).toReal * (if x then (1 : ℝ) else -1) -
            (-Real.sin (2 * μ * τ)))
        have hEq :
            (∑ i : Fin N_exp, if ω₂ i then (1 : ℝ) else -1) / (N_exp : ℝ) -
              (-Real.sin (2 * μ * τ)) =
            ((∑ i : Fin N_exp, if ω₂ i then (1 : ℝ) else -1) / (N_exp : ℝ) -
              ∑ x : Bool, (pMinus x).toReal * (if x then (1 : ℝ) else -1)) +
            (∑ x : Bool, (pMinus x).toReal * (if x then (1 : ℝ) else -1) -
              (-Real.sin (2 * μ * τ))) := by ring
        rw [hEq]; linarith
      exact hω₂ (coeffLearn_trisection_det hab hsub hμ hc_err hs_err)
    exact (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hmono).trans
      (coeffLearn_hoeffding_err N_exp pMinus)
  have hbind := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le μ₁
    (fun ω₁ ↦ μ₂.map (stepFn ω₁)) good₁ bad
    (show 0 ≤ 2 * Real.exp (-(N_exp : ℝ) / 200) by positivity)
    (fun ω₁ _ hω₁ ↦ herr2 ω₁ hω₁)
  have hstep_eq : coeffLearnStepPMF H hH hs M N_exp (a, b) = μ₁.bind fun ω₁ ↦ μ₂.map (stepFn ω₁) :=
    rfl
  rw [hstep_eq]
  linarith

/-- Every supported output of `coeffLearnIterPMF` is a subinterval of `[-1, 1]`. -/
theorem coeffLearnIterPMF_support_subset_Icc {n : ℕ}
    (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hH : H.IsHermitian)
    {s : PauliIdx n} (hs : s ≠ 0) (M N_exp : ℕ) :
    ∀ k : ℕ, ∀ p ∈ (coeffLearnIterPMF H hH hs M N_exp k).support,
      -1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1 := by
  intro k
  induction k with
  | zero =>
    intro p hp
    simp only [coeffLearnIterPMF, PMF.support_pure, Set.mem_singleton_iff] at hp
    subst hp; norm_num
  | succ m ih =>
    intro p hp
    rw [coeffLearnIterPMF, PMF.mem_support_bind_iff] at hp
    obtain ⟨ab, hab, hpstep⟩ := hp
    obtain ⟨ha1, hablt, hb1⟩ := ih ab hab
    rw [coeffLearnStepPMF, PMF.mem_support_bind_iff] at hpstep
    obtain ⟨ω₁, _, hpmap⟩ := hpstep
    rw [PMF.mem_support_map_iff] at hpmap
    obtain ⟨ω₂, _, rfl⟩ := hpmap
    dsimp only
    split_ifs <;> exact ⟨by linarith, by linarith, by linarith⟩

/-- Every supported output of `coeffLearnPMF` lies in `[-1, 1]` unconditionally. -/
theorem coeffLearnPMF_support_mem_Icc {n : ℕ}
    (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hH : H.IsHermitian)
    {s : PauliIdx n} (hs : s ≠ 0) (M : ℕ) (ε δ : ℝ)
    {μHat : ℝ} (hmem : μHat ∈ (coeffLearnPMF H hH hs M ε δ).support) :
    μHat ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [coeffLearnPMF, PMF.mem_support_map_iff] at hmem
  obtain ⟨ab, hab, rfl⟩ := hmem
  obtain ⟨h1, _, h2⟩ := coeffLearnIterPMF_support_subset_Icc H hH hs M _ _ ab hab
  exact ⟨by linarith, by linarith⟩

/-- **Correctness of Algorithm 4 (`𝒜^{II}`)** (`main.tex:490-511`):
for a traceless Hermitian `H` with `‖H‖₂ ≤ M` and `|μ_s| ≤ 1` (`s ≠ 0`), and any `0 < ε`,
`0 < δ`, `coeffLearnPMF` outputs `μ̂_s ∈ [-1, 1]` satisfying `|μ̂_s - μ_s| ≤ ε` with
probability `≥ 1 - δ`. -/
theorem coeffLearnPMF_correct {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) (hTr : H.trace = 0)
    {s : PauliIdx n} (hs : s ≠ 0) {M : ℕ} (hspec : specNorm H ≤ (M : ℝ))
    (hμ_bound : |(pauliCoeff H s).re| ≤ 1)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) :
    ((coeffLearnPMF H hH hs M ε δ).toOuterMeasure
      {μHat : ℝ | ε < |μHat - (pauliCoeff H s).re|}).toReal ≤ δ := by
  set μ := (pauliCoeff H s).re with hμ_def
  set K := coeffLearnRounds ε with hK_def
  set N_exp := coeffLearnShotsPerRound ε δ with hN_def
  have hiter : ∀ k : ℕ,
      ((coeffLearnIterPMF H hH hs M N_exp k).toOuterMeasure
        {p : ℝ × ℝ | ¬ (p.1 ≤ μ ∧ μ ≤ p.2 ∧ p.2 - p.1 = 2 * (2 / 3 : ℝ) ^ k ∧
          -1 ≤ p.1 ∧ p.2 ≤ 1)}).toReal ≤
        (k : ℝ) * (4 * Real.exp (-(N_exp : ℝ) / 200)) := by
    intro k
    induction k with
    | zero =>
      simp only [coeffLearnIterPMF, Nat.cast_zero, zero_mul]
      have hab := abs_le.mp hμ_bound
      have hnot : ((-1 : ℝ), (1 : ℝ)) ∉ {p : ℝ × ℝ |
          ¬ (p.1 ≤ μ ∧ μ ≤ p.2 ∧ p.2 - p.1 = 2 * (2 / 3 : ℝ) ^ 0 ∧ -1 ≤ p.1 ∧ p.2 ≤ 1)} := by
        simp only [Set.mem_ofPred_eq, pow_zero, mul_one, not_not]
        exact ⟨hab.1, hab.2, by norm_num, le_rfl, le_rfl⟩
      simp only [PMF.toOuterMeasure_pure_apply, hnot, ↓reduceIte, ENNReal.toReal_zero, le_refl]
    | succ m ih =>
      let pre : Set (ℝ × ℝ) :=
        {p | p.1 ≤ μ ∧ μ ≤ p.2 ∧ p.2 - p.1 = 2 * (2 / 3 : ℝ) ^ m ∧ -1 ≤ p.1 ∧ p.2 ≤ 1}
      let fail : Set (ℝ × ℝ) :=
        {p | ¬ (p.1 ≤ μ ∧ μ ≤ p.2 ∧ p.2 - p.1 = 2 * (2 / 3 : ℝ) ^ (m + 1) ∧ -1 ≤ p.1 ∧ p.2 ≤ 1)}
      have hbind := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
        (coeffLearnIterPMF H hH hs M N_exp m) (coeffLearnStepPMF H hH hs M N_exp)
        pre fail (show 0 ≤ 4 * Real.exp (-(N_exp : ℝ) / 200) by positivity) fun ab _ hab ↦ by
          obtain ⟨h1, h2, hw, hlo, hhi⟩ := hab
          have hlt : ab.1 < ab.2 := by
            have : (0 : ℝ) < 2 * (2 / 3 : ℝ) ^ m := by positivity
            linarith
          have hstep := coeffLearnStepPMF_correct (N_exp := N_exp) hH hTr hs hspec hlt
            ⟨hlo, hhi⟩ ⟨h1, h2⟩
          refine (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            ((coeffLearnStepPMF H hH hs M N_exp ab).toOuterMeasure.mono fun p hp ↦ ?_)).trans hstep
          intro ⟨hp1, hp2, hpw, hplo, hphi⟩
          apply hp
          refine ⟨hp1, hp2, ?_, hplo, hphi⟩
          rw [hpw, hw, pow_succ]; ring
      have hcompl : preᶜ = {p : ℝ × ℝ | ¬ (p.1 ≤ μ ∧ μ ≤ p.2 ∧
          p.2 - p.1 = 2 * (2 / 3 : ℝ) ^ m ∧ -1 ≤ p.1 ∧ p.2 ≤ 1)} := by
        ext p; simp [pre]
      rw [hcompl] at hbind
      have hsum :
          ((coeffLearnIterPMF H hH hs M N_exp (m + 1)).toOuterMeasure fail).toReal ≤
            (m : ℝ) * (4 * Real.exp (-(N_exp : ℝ) / 200)) +
              4 * Real.exp (-(N_exp : ℝ) / 200) := by
        rw [coeffLearnIterPMF]
        linarith
      refine hsum.trans_eq ?_
      push_cast; ring
  have hwidth : 2 * (2 / 3 : ℝ) ^ K ≤ 2 * ε := by
    by_cases hε1 : ε < 1
    · have hlog32 : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
      have hK_ge : Real.log (2 / ε) / Real.log (3 / 2) ≤ (K : ℝ) := by
        rw [hK_def, coeffLearnRounds]
        simp only [hε1, ↓reduceIte]
        exact Nat.le_ceil _
      have hpow_ge : 2 / ε ≤ (3 / 2 : ℝ) ^ K := by
        have h1 : (3 / 2 : ℝ) ^ K = Real.exp ((K : ℝ) * Real.log (3 / 2)) := by
          rw [← Real.exp_log (pow_pos (show (0 : ℝ) < 3 / 2 by norm_num) K), Real.log_pow]
        rw [h1, ← Real.exp_log (div_pos zero_lt_two hε)]
        apply Real.exp_le_exp.mpr
        have hm := mul_le_mul_of_nonneg_right hK_ge hlog32.le
        rwa [div_mul_cancel₀ _ hlog32.ne'] at hm
      have hinv : (2 / 3 : ℝ) ^ K = ((3 / 2 : ℝ) ^ K)⁻¹ := by
        rw [← inv_pow]; norm_num
      rw [hinv]
      have hle : ((3 / 2 : ℝ) ^ K)⁻¹ ≤ (2 / ε)⁻¹ :=
        inv_anti₀ (div_pos zero_lt_two hε) hpow_ge
      have : (2 / ε)⁻¹ = ε / 2 := by field_simp [hε.ne']
      linarith
    · push Not at hε1
      have hK0 : K = 0 := by
        rw [hK_def, coeffLearnRounds]
        simp only [not_lt.mpr hε1, ↓reduceIte]
      rw [hK0, pow_zero, mul_one]
      linarith
  have hmono :
      ((coeffLearnPMF H hH hs M ε δ).toOuterMeasure {μHat : ℝ | ε < |μHat - μ|}).toReal ≤
        ((coeffLearnIterPMF H hH hs M N_exp K).toOuterMeasure
          {p : ℝ × ℝ | ¬ (p.1 ≤ μ ∧ μ ≤ p.2 ∧ p.2 - p.1 = 2 * (2 / 3 : ℝ) ^ K ∧
            -1 ≤ p.1 ∧ p.2 ≤ 1)}).toReal := by
    apply ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    rw [coeffLearnPMF, PMF.toOuterMeasure_map_apply]
    refine (coeffLearnIterPMF H hH hs M N_exp K).toOuterMeasure.mono fun p hp ↦ ?_
    intro ⟨hp1, hp2, hpw, _, _⟩
    have hmid : |(p.1 + p.2) / 2 - μ| ≤ (p.2 - p.1) / 2 := by
      rw [abs_le]; constructor <;> linarith
    have hlt : ε < |(p.1 + p.2) / 2 - μ| := hp
    linarith
  refine hmono.trans ((hiter K).trans ?_)
  rcases Nat.eq_zero_or_pos K with hK0 | hKpos
  · rw [hK0]; simp [hδ0.le]
  · have hKmax : max 1 K = K := max_eq_right hKpos
    have hN_ge : 200 * Real.log (4 * (K : ℝ) / δ) ≤ (N_exp : ℝ) := by
      have hN_eq : N_exp = max 1 (Nat.ceil (200 * Real.log (4 * ((max 1 K : ℕ) : ℝ) / δ))) := rfl
      rw [hKmax] at hN_eq
      calc 200 * Real.log (4 * (K : ℝ) / δ)
          ≤ (Nat.ceil (200 * Real.log (4 * (K : ℝ) / δ)) : ℝ) := Nat.le_ceil _
        _ ≤ (N_exp : ℝ) := by rw [hN_eq]; exact_mod_cast le_max_right 1 _
    have hexp : Real.exp (-(N_exp : ℝ) / 200) ≤ δ / (4 * (K : ℝ)) := by
      calc Real.exp (-(N_exp : ℝ) / 200)
          ≤ Real.exp (-Real.log (4 * (K : ℝ) / δ)) := by
            apply Real.exp_le_exp.mpr; linarith
        _ = (4 * (K : ℝ) / δ)⁻¹ := by
            rw [Real.exp_neg, Real.exp_log (div_pos (by positivity) hδ0)]
        _ = δ / (4 * (K : ℝ)) := by field_simp [hδ0.ne', (Nat.cast_pos.mpr hKpos).ne']
    calc (K : ℝ) * (4 * Real.exp (-(N_exp : ℝ) / 200))
        ≤ (K : ℝ) * (4 * (δ / (4 * (K : ℝ)))) := by gcongr
      _ = δ := by field_simp [(Nat.cast_pos.mpr hKpos).ne']

end Papers.arxiv_2509_07937
