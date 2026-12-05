module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin Lin, "Dissipative Preparation of
   Many-Body Quantum States: Towards Practical Quantum Advantage", arXiv:2505.21308,
   https://arxiv.org/abs/2505.21308, DOI: https://doi.org/10.1063/5.0283315. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2505_21308.Defs
public import Papers.arxiv_2505_21308.GroundState
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.Lebesgue.Norm
import Papers.arxiv_2505_21308.Stinespring

/-!
# Excited State Dissipative Preparation (`arXiv:2505.21308`, §3.4)

This module formalizes the three excited-state preparation strategies from Lin Lin,
*Dissipative Preparation of Many-Body Quantum States: Towards Practical Quantum Advantage*
(`arXiv:2505.21308`, §3.4; Equations `(19)`–`(22)`):

1. Symmetry-sector restriction via a commuting projection `P` (`main.tex:516`),
2. Shifted squared Hamiltonian `H̃ = (H - μ I)²` (`main.tex:518–521`), and
3. The newly proposed spectral-projection jump operator
   `K = P_μ(H) ∫ f(s) e^{iHs} A e^{-iHs} ds` (`main.tex:526–538`).

## Main definitions

- `Papers.arxiv_2505_21308.squaredHamiltonian`: shifted squared Hamiltonian `(H - μ I)²`.
- `Papers.arxiv_2505_21308.spectralProjGe`: high-energy spectral projection `P_μ(H)` onto
  eigenvalues `λ ≥ μ`.
- `Papers.arxiv_2505_21308.projectedJumpOperator`, `projectedFreqJumpOperator`: time-domain and
  frequency-domain forms of `P_μ(H) ∫ f(s) e^{iHs} A e^{-iHs} ds`.

## Main results

- `commute_timeJumpOperator_of_commute`, `lindbladFlow_preserves_projectedSubspace`,
  `lindbladFlow_preserves_symmetrySector`: exact invariance of projected subspaces and symmetry
  sectors under continuous-time Lindblad evolution.
- `timeJumpOperator_squaredHamiltonian_eq_sum`, `squaredHamiltonian_excitedState_fixed_point`:
  spectral expansion and stationarity of the excited state nearest to `μ` under `(H - μ I)²`.
- `spectralProjGe_eq_integral`, `projectedJumpOperator_eq_sum_of_gap`,
  `projectedFreqJumpOperator_target_fixed_point`, `projectedFreqJumpOperator_lowEnergy_dark`,
  `projectedFreqJumpOperator_subspace_invariant`: Fourier representation of `P_μ(H)`, eigenbasis
  formula with spectral gap `Δ`, target excited-state stationarity, low-energy dark-state
  stationarity, and exact invariance of `ran(P_μ(H))` under `e^{t ℒ}`.
-/

public section

noncomputable section

open Complex Matrix MeasureTheory
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2505_21308

/-! ### Private helper -/

private theorem exp_pi_apply' {ι : Type*} [Finite ι] (v : ι → ℂ) (i : ι) :
    NormedSpace.exp v i = Complex.exp (v i) := by
  let _ := Fintype.ofFinite ι
  have h1 := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) v)
  have h2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (v i)
  have heq : (fun n : ℕ ↦ (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i)
      ((n.factorial : ℂ)⁻¹ • v ^ n)) =
      (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • (v i) ^ n) := by
    funext n
    simp
  rw [heq] at h1
  rw [Complex.exp_eq_exp_ℂ]
  exact h1.unique h2

private theorem integrable_finset_sum_exc {α κ E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset κ) {f : κ → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-! ### Symmetry sectors and projected-subspace invariance (§3.4, `main.tex:516, 538`) -/

section SymmetryAndSubspace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Symmetry-sector commutation** (`main.tex:516`): if a symmetry operator `P` commutes with
both Hermitian `H` and the coupling operator `A`, then `P` commutes with the time-domain jump
operator `K = ∫ f(s) e^{iHs} A e^{-iHs} ds`. -/
theorem commute_timeJumpOperator_of_commute {H A P : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {f : ℝ → ℂ} (hf : Integrable f) (hHP : Commute H P) (hAP : Commute A P) :
    Commute (timeJumpOperator H f A) P := by
  rw [timeJumpOperator_eq_integral]
  have hcomm_integrand : ∀ s : ℝ,
      (f s • (NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * A *
        NormedSpace.exp (-(Complex.I * (s : ℂ)) • H))) * P =
      P * (f s • (NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * A *
        NormedSpace.exp (-(Complex.I * (s : ℂ)) • H))) := by
    intro s
    have hE1 : Commute (NormedSpace.exp ((Complex.I * (s : ℂ)) • H)) P :=
      (hHP.smul_left (Complex.I * (s : ℂ))).exp_left
    have hE2 : Commute (NormedSpace.exp (-(Complex.I * (s : ℂ)) • H)) P :=
      (hHP.smul_left (-(Complex.I * (s : ℂ)))).exp_left
    rw [Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    exact ((hE1.mul_left hAP).mul_left hE2).eq
  let mulR : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ := (LinearMap.mulRight ℂ P).toContinuousLinearMap
  let mulL : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ := (LinearMap.mulLeft ℂ P).toContinuousLinearMap
  have hint : Integrable (fun s : ℝ ↦ f s • (NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * A *
      NormedSpace.exp (-(Complex.I * (s : ℂ)) • H))) := by
    have hcont : Continuous (fun s : ℝ ↦ NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * A *
        NormedSpace.exp (-(Complex.I * (s : ℂ)) • H)) := by
      have hc1 : Continuous (fun s : ℝ ↦ NormedSpace.exp ((Complex.I * (s : ℂ)) • H)) := by
        simp_rw [exp_smul_eq_sum_eigenProj hH]
        fun_prop
      have hc2 : Continuous (fun s : ℝ ↦ NormedSpace.exp (-(Complex.I * (s : ℂ)) • H)) := by
        simp_rw [exp_smul_eq_sum_eigenProj hH]
        fun_prop
      exact (hc1.mul continuous_const).mul hc2
    refine (hf.norm.mul_const ‖A‖).mono' (hf.aestronglyMeasurable.smul hcont.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun s ↦ ?_)
    have hU1 : NormedSpace.exp ((Complex.I * (s : ℂ)) • H) ∈ Matrix.unitaryGroup ι ℂ := by
      apply exp_mem_unitaryGroup_of_conjTranspose_eq_neg
      rw [conjTranspose_smul, hH.eq, ← neg_smul]
      congr 1; simp
    have hU2 : NormedSpace.exp (-(Complex.I * (s : ℂ)) • H) ∈ Matrix.unitaryGroup ι ℂ := by
      apply exp_mem_unitaryGroup_of_conjTranspose_eq_neg
      rw [conjTranspose_smul, hH.eq, ← neg_smul]
      congr 1; simp
    have hn1 := l2OpNorm_le_one_of_mem_unitaryGroup hU1
    have hn2 := l2OpNorm_le_one_of_mem_unitaryGroup hU2
    rw [norm_smul]
    have hprod : ‖NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * A *
        NormedSpace.exp (-(Complex.I * (s : ℂ)) • H)‖ ≤ ‖A‖ := by
      calc ‖NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * A *
              NormedSpace.exp (-(Complex.I * (s : ℂ)) • H)‖
          ≤ ‖NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * A‖ *
              ‖NormedSpace.exp (-(Complex.I * (s : ℂ)) • H)‖ := norm_mul_le _ _
        _ ≤ (‖NormedSpace.exp ((Complex.I * (s : ℂ)) • H)‖ * ‖A‖) * 1 :=
            mul_le_mul (norm_mul_le _ _) hn2 (norm_nonneg _) (by positivity)
        _ ≤ (1 * ‖A‖) * 1 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hn1 (norm_nonneg A)) zero_le_one
        _ = ‖A‖ := by ring
    exact mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
  calc (∫ s : ℝ, f s • (NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * A *
          NormedSpace.exp (-(Complex.I * (s : ℂ)) • H))) * P
      = mulR (∫ s : ℝ, f s • (NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * A *
          NormedSpace.exp (-(Complex.I * (s : ℂ)) • H))) := rfl
    _ = ∫ s : ℝ, mulR (f s • (NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * A *
          NormedSpace.exp (-(Complex.I * (s : ℂ)) • H))) := (mulR.integral_comp_comm hint).symm
    _ = ∫ s : ℝ, mulL (f s • (NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * A *
          NormedSpace.exp (-(Complex.I * (s : ℂ)) • H))) :=
        integral_congr_ae (Filter.Eventually.of_forall hcomm_integrand)
    _ = mulL (∫ s : ℝ, f s • (NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * A *
          NormedSpace.exp (-(Complex.I * (s : ℂ)) • H))) := mulL.integral_comp_comm hint
    _ = P * (∫ s : ℝ, f s • (NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * A *
          NormedSpace.exp (-(Complex.I * (s : ℂ)) • H))) := rfl

/-- **Projected subspace invariance under general Lindblad flow** (`main.tex:516, 538`):
if an orthogonal projection `P` (`P† = P`, `P² = P`) commutes with `G` and satisfies
`P * K = K` and `K * P = K`, then the subspace `{ρ | P * ρ * P = ρ}` is strictly invariant under
`lindbladFlow G {()} (fun _ ↦ K) t` for all `t : ℝ`. -/
theorem lindbladFlow_preserves_projectedSubspace {G K P : Matrix ι ι ℂ}
    (hPh : P.IsHermitian) (hP2 : P * P = P) (hGP : Commute G P)
    (hPK : P * K = K) (hKP : K * P = K) {ρ : Matrix ι ι ℂ} (hρ : P * ρ * P = ρ) (t : ℝ) :
    P * lindbladFlow G {()} (fun _ : Unit ↦ K) t ρ * P =
      lindbladFlow G {()} (fun _ : Unit ↦ K) t ρ := by
  let W : Submodule ℂ (Matrix ι ι ℂ) :=
    { carrier := {X : Matrix ι ι ℂ | P * X * P = X}
      add_mem' := fun {X Y} hX hY ↦ by
        change P * (X + Y) * P = X + Y
        rw [Matrix.mul_add, Matrix.add_mul, hX, hY]
      zero_mem' := by change P * 0 * P = 0; simp
      smul_mem' := fun c {X} hX ↦ by
        change P * (c • X) * P = c • X
        rw [Matrix.mul_smul, Matrix.smul_mul, hX] }
  have hKhP : Kᴴ * P = Kᴴ := by
    calc Kᴴ * P = Kᴴ * Pᴴ := by rw [hPh.eq]
      _ = (P * K)ᴴ := (conjTranspose_mul _ _).symm
      _ = Kᴴ := by rw [hPK]
  have hPKh : P * Kᴴ = Kᴴ := by
    calc P * Kᴴ = Pᴴ * Kᴴ := by rw [hPh.eq]
      _ = (K * P)ᴴ := (conjTranspose_mul _ _).symm
      _ = Kᴴ := by rw [hKP]
  have hW : ∀ X ∈ W, lindbladian G {()} (fun _ : Unit ↦ K) X ∈ W := by
    intro X hX
    have hXP : P * X * P = X := hX
    change P * lindbladian G {()} (fun _ : Unit ↦ K) X * P =
      lindbladian G {()} (fun _ : Unit ↦ K) X
    rw [lindbladian_apply, Finset.sum_singleton, coherentLindbladian_apply, dissipator_apply]
    have h1 : P * (G * X) * P = G * X := by
      calc P * (G * X) * P = (P * G) * X * P := by simp only [Matrix.mul_assoc]
        _ = (G * P) * X * P := by rw [hGP.eq]
        _ = G * (P * X * P) := by simp only [Matrix.mul_assoc]
        _ = G * X := by rw [hXP]
    have h2 : P * (X * G) * P = X * G := by
      calc P * (X * G) * P = P * X * (G * P) := by simp only [Matrix.mul_assoc]
        _ = P * X * (P * G) := by rw [hGP.eq]
        _ = (P * X * P) * G := by simp only [Matrix.mul_assoc]
        _ = X * G := by rw [hXP]
    have h3 : P * (K * X * Kᴴ) * P = K * X * Kᴴ := by
      calc P * (K * X * Kᴴ) * P = (P * K) * X * (Kᴴ * P) := by simp only [Matrix.mul_assoc]
        _ = K * X * Kᴴ := by rw [hPK, hKhP]
    have hXP_eq : X * P = X := by
      calc X * P = (P * X * P) * P := by rw [hXP]
        _ = P * X * (P * P) := by simp only [Matrix.mul_assoc]
        _ = P * X * P := by rw [hP2]
        _ = X := hXP
    have hPX_eq : P * X = X := by
      calc P * X = P * (P * X * P) := by rw [hXP]
        _ = (P * P) * X * P := by simp only [Matrix.mul_assoc]
        _ = P * X * P := by rw [hP2]
        _ = X := hXP
    have h4 : P * (Kᴴ * K * X) * P = Kᴴ * K * X := by
      calc P * (Kᴴ * K * X) * P = (P * Kᴴ) * K * (X * P) := by simp only [Matrix.mul_assoc]
        _ = Kᴴ * K * X := by rw [hPKh, hXP_eq]
    have h5 : P * (X * (Kᴴ * K)) * P = X * (Kᴴ * K) := by
      calc P * (X * (Kᴴ * K)) * P = (P * X) * Kᴴ * (K * P) := by simp only [Matrix.mul_assoc]
        _ = X * Kᴴ * K := by rw [hPX_eq, hKP]
        _ = X * (Kᴴ * K) := by simp only [Matrix.mul_assoc]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, h1, h2, h3, h4, h5]
  exact lindbladFlow_mem_of_invariant G {()} (fun _ : Unit ↦ K) W hW hρ t

/-- **Symmetry-sector invariance** (`main.tex:516`): if an orthogonal projection `P` commutes
with `H` and `K`, then states supported in the symmetry sector `P` remain in `P` for all `t`,
and their population in the complementary sector `1 - P` remains identically `0`. -/
theorem lindbladFlow_preserves_symmetrySector {H K P : Matrix ι ι ℂ}
    (hPh : P.IsHermitian) (hP2 : P * P = P) (hHP : Commute H P) (hKP : Commute K P)
    {ρ : Matrix ι ι ℂ} (hρ : P * ρ * P = ρ) (t : ℝ) :
    P * lindbladFlow H {()} (fun _ : Unit ↦ K) t ρ * P =
      lindbladFlow H {()} (fun _ : Unit ↦ K) t ρ ∧
    ((1 - P) * lindbladFlow H {()} (fun _ : Unit ↦ K) t ρ).trace = 0 := by
  let W : Submodule ℂ (Matrix ι ι ℂ) :=
    { carrier := {X : Matrix ι ι ℂ | P * X * P = X}
      add_mem' := fun {X Y} hX hY ↦ by
        change P * (X + Y) * P = X + Y
        rw [Matrix.mul_add, Matrix.add_mul, hX, hY]
      zero_mem' := by change P * 0 * P = 0; simp
      smul_mem' := fun c {X} hX ↦ by
        change P * (c • X) * P = c • X
        rw [Matrix.mul_smul, Matrix.smul_mul, hX] }
  have hKhP : Commute Kᴴ P := by
    rw [Commute, SemiconjBy]
    calc Kᴴ * P = Kᴴ * Pᴴ := by rw [hPh.eq]
      _ = (P * K)ᴴ := (conjTranspose_mul _ _).symm
      _ = (K * P)ᴴ := by rw [hKP.eq]
      _ = Pᴴ * Kᴴ := conjTranspose_mul _ _
      _ = P * Kᴴ := by rw [hPh.eq]
  have hW : ∀ X ∈ W, lindbladian H {()} (fun _ : Unit ↦ K) X ∈ W := by
    intro X hX
    have hXP : P * X * P = X := hX
    change P * lindbladian H {()} (fun _ : Unit ↦ K) X * P =
      lindbladian H {()} (fun _ : Unit ↦ K) X
    rw [lindbladian_apply, Finset.sum_singleton, coherentLindbladian_apply, dissipator_apply]
    have h1 : P * (H * X) * P = H * X := by
      calc P * (H * X) * P = (P * H) * X * P := by simp only [Matrix.mul_assoc]
        _ = (H * P) * X * P := by rw [hHP.eq]
        _ = H * (P * X * P) := by simp only [Matrix.mul_assoc]
        _ = H * X := by rw [hXP]
    have h2 : P * (X * H) * P = X * H := by
      calc P * (X * H) * P = P * X * (H * P) := by simp only [Matrix.mul_assoc]
        _ = P * X * (P * H) := by rw [hHP.eq]
        _ = (P * X * P) * H := by simp only [Matrix.mul_assoc]
        _ = X * H := by rw [hXP]
    have h3 : P * (K * X * Kᴴ) * P = K * X * Kᴴ := by
      calc P * (K * X * Kᴴ) * P = (P * K) * X * (Kᴴ * P) := by simp only [Matrix.mul_assoc]
        _ = (K * P) * X * (P * Kᴴ) := by rw [hKP.eq, hKhP.eq]
        _ = K * (P * X * P) * Kᴴ := by simp only [Matrix.mul_assoc]
        _ = K * X * Kᴴ := by rw [hXP]
    have h4 : P * (Kᴴ * K * X) * P = Kᴴ * K * X := by
      calc P * (Kᴴ * K * X) * P = (P * Kᴴ) * K * X * P := by simp only [Matrix.mul_assoc]
        _ = (Kᴴ * P) * K * X * P := by rw [hKhP.eq]
        _ = Kᴴ * (P * K) * X * P := by simp only [Matrix.mul_assoc]
        _ = Kᴴ * (K * P) * X * P := by rw [hKP.eq]
        _ = Kᴴ * K * (P * X * P) := by simp only [Matrix.mul_assoc]
        _ = Kᴴ * K * X := by rw [hXP]
    have h5 : P * (X * (Kᴴ * K)) * P = X * (Kᴴ * K) := by
      calc P * (X * (Kᴴ * K)) * P = P * X * Kᴴ * (K * P) := by simp only [Matrix.mul_assoc]
        _ = P * X * Kᴴ * (P * K) := by rw [hKP.eq]
        _ = P * X * (Kᴴ * P) * K := by simp only [Matrix.mul_assoc]
        _ = P * X * (P * Kᴴ) * K := by rw [hKhP.eq]
        _ = (P * X * P) * (Kᴴ * K) := by simp only [Matrix.mul_assoc]
        _ = X * (Kᴴ * K) := by rw [hXP]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, h1, h2, h3, h4, h5]
  have hinv := lindbladFlow_mem_of_invariant H {()} (fun _ : Unit ↦ K) W hW hρ t
  refine ⟨hinv, ?_⟩
  have hQ : (1 - P) * lindbladFlow H {()} (fun _ : Unit ↦ K) t ρ = 0 := by
    calc (1 - P) * lindbladFlow H {()} (fun _ : Unit ↦ K) t ρ
        = (1 - P) * (P * lindbladFlow H {()} (fun _ : Unit ↦ K) t ρ * P) := by rw [hinv]
      _ = ((1 - P) * P) * (lindbladFlow H {()} (fun _ : Unit ↦ K) t ρ * P) := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hP2, sub_self, Matrix.zero_mul]
  rw [hQ, trace_zero]

end SymmetryAndSubspace

/-! ### Squared Hamiltonian `(H - μ I)²` (§3.4, `main.tex:518–521`) -/

section SquaredHamiltonian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The shifted squared Hamiltonian `H̃ = (H - μ I)²` for excited-state preparation around
target energy `μ` (`main.tex:518`). -/
def squaredHamiltonian (H : Matrix ι ι ℂ) (μ : ℝ) : Matrix ι ι ℂ :=
  (H - (μ : ℂ) • 1) ^ 2

/-- `(H - μ I)²` is Hermitian whenever `H` is Hermitian. -/
theorem isHermitian_squaredHamiltonian {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (μ : ℝ) :
    (squaredHamiltonian H μ).IsHermitian := by
  have hshift : (H - (μ : ℂ) • 1).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_sub, hH.eq, conjTranspose_smul, conjTranspose_one]
    simp
  rw [squaredHamiltonian, sq, Matrix.IsHermitian, conjTranspose_mul, hshift.eq]

/-- `(H - μ I)²` is positive semidefinite whenever `H` is Hermitian. -/
theorem posSemidef_squaredHamiltonian {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (μ : ℝ) :
    (squaredHamiltonian H μ).PosSemidef := by
  have hshift : (H - (μ : ℂ) • 1)ᴴ = H - (μ : ℂ) • 1 := by
    rw [conjTranspose_sub, hH.eq, conjTranspose_smul, conjTranspose_one]
    simp
  rw [squaredHamiltonian, sq, ← hshift, hshift]
  have hrew : (H - (μ : ℂ) • 1) * (H - (μ : ℂ) • 1) =
      (H - (μ : ℂ) • 1)ᴴ * (H - (μ : ℂ) • 1) := by rw [hshift]
  rw [hrew]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Every eigenstate `|ψ_i⟩` of `H` is an eigenstate of `(H - μ I)²` with eigenvalue
`(λ_i - μ)²` (`main.tex:518`). -/
theorem squaredHamiltonian_mulVec_eigenstate {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (μ : ℝ)
    (i : ι) :
    squaredHamiltonian H μ *ᵥ (hH.eigenvectorBasis i).ofLp =
      (((hH.eigenvalues i - μ) ^ 2 : ℝ) : ℂ) • (hH.eigenvectorBasis i).ofLp := by
  have h1 : (H - (μ : ℂ) • 1) *ᵥ (hH.eigenvectorBasis i).ofLp =
      ((hH.eigenvalues i - μ : ℝ) : ℂ) • (hH.eigenvectorBasis i).ofLp := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hHi : H *ᵥ (hH.eigenvectorBasis i).ofLp =
        (hH.eigenvalues i : ℂ) • (hH.eigenvectorBasis i).ofLp := by
      simpa [Complex.real_smul] using hH.mulVec_eigenvectorBasis i
    rw [hHi, ← sub_smul]
    push_cast
    rfl
  rw [squaredHamiltonian, sq, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, h1, smul_smul,
    ← sq, Complex.ofReal_pow]

/-- Spectral decomposition of `exp (z • (H - μ I)²)` in the eigenbasis of `H`. -/
theorem exp_squaredHamiltonian_eq_sum {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (μ : ℝ) (z : ℂ) :
    NormedSpace.exp (z • squaredHamiltonian H μ) =
      ∑ i : ι, Complex.exp (z * (((hH.eigenvalues i - μ) ^ 2 : ℝ) : ℂ)) • eigenProj hH i := by
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  have hUD : Uᴴ * H * U = Matrix.diagonal fun i ↦ (hH.eigenvalues i : ℂ) := by
    have h := hH.conjStarAlgAut_star_eigenvectorUnitary
    simp only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      conjTranspose_conjTranspose] at h
    exact h.trans (by congr 1)
  have hUU : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hH.eigenvectorUnitary.2
  have hU' : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hH.eigenvectorUnitary.2
  have hunit : IsUnit U := ⟨⟨U, Uᴴ, hUU, hU'⟩, rfl⟩
  have hUinv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv hUU
  have hshift_diag : Uᴴ * (H - (μ : ℂ) • 1) * U =
      Matrix.diagonal fun i ↦ ((hH.eigenvalues i - μ : ℝ) : ℂ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hUD, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU']
    ext a b
    by_cases hab : a = b <;> simp [hab]
  have hsq_diag : Uᴴ * squaredHamiltonian H μ * U =
      Matrix.diagonal fun i ↦ (((hH.eigenvalues i - μ) ^ 2 : ℝ) : ℂ) := by
    rw [squaredHamiltonian, sq]
    calc Uᴴ * ((H - (μ : ℂ) • 1) * (H - (μ : ℂ) • 1)) * U
        = (Uᴴ * (H - (μ : ℂ) • 1) * 1) * (H - (μ : ℂ) • 1) * U := by
            simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = (Uᴴ * (H - (μ : ℂ) • 1) * (U * Uᴴ)) * (H - (μ : ℂ) • 1) * U := by rw [hUU]
      _ = (Uᴴ * (H - (μ : ℂ) • 1) * U) * (Uᴴ * (H - (μ : ℂ) • 1) * U) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i ↦ ((hH.eigenvalues i - μ : ℝ) : ℂ)) *
            Matrix.diagonal (fun i ↦ ((hH.eigenvalues i - μ : ℝ) : ℂ)) := by rw [hshift_diag]
      _ = Matrix.diagonal fun i ↦ (((hH.eigenvalues i - μ) ^ 2 : ℝ) : ℂ) := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 1; funext i; push_cast; ring
  have hH_eq : z • squaredHamiltonian H μ =
      U * (Matrix.diagonal fun i ↦ z * (((hH.eigenvalues i - μ) ^ 2 : ℝ) : ℂ)) * U⁻¹ := by
    rw [hUinv]
    have hdiag : z • (Matrix.diagonal fun i ↦ (((hH.eigenvalues i - μ) ^ 2 : ℝ) : ℂ)) =
        Matrix.diagonal fun i ↦ z * (((hH.eigenvalues i - μ) ^ 2 : ℝ) : ℂ) := by
      ext a b; by_cases hab : a = b <;> simp [hab]
    rw [← hdiag, ← hsq_diag, Matrix.mul_smul, Matrix.smul_mul]
    calc z • squaredHamiltonian H μ = z • (1 * squaredHamiltonian H μ * 1) := by simp
      _ = z • ((U * Uᴴ) * squaredHamiltonian H μ * (U * Uᴴ)) := by rw [hUU]
      _ = z • (U * (Uᴴ * squaredHamiltonian H μ * U) * Uᴴ) := by simp only [Matrix.mul_assoc]
  rw [hH_eq, Matrix.exp_conj U _ hunit, hUinv, Matrix.exp_diagonal]
  ext a b
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, eigenProj_apply, conjTranspose_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [exp_pi_apply']
  change U a i * Complex.exp (z * (((hH.eigenvalues i - μ) ^ 2 : ℝ) : ℂ)) * star (U b i) =
    Complex.exp (z * (((hH.eigenvalues i - μ) ^ 2 : ℝ) : ℂ)) * (U a i * star (U b i))
  ring

/-- **Squared-Hamiltonian jump operator expansion** (`main.tex:520`):
`∫ f(s) e^{i(H-μI)²s} A e^{-i(H-μI)²s} ds = ∑_{i,j} f̂((λ_i-μ)² - (λ_j-μ)²) P_i A P_j`. -/
theorem timeJumpOperator_squaredHamiltonian_eq_sum {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (μ : ℝ) {f : ℝ → ℂ} (hf : Integrable f) (A : Matrix ι ι ℂ) :
    timeJumpOperator (squaredHamiltonian H μ) f A =
      ∑ i : ι, ∑ j : ι,
        (∫ s : ℝ, f s * Complex.exp (Complex.I *
          (((hH.eigenvalues i - μ) ^ 2 - (hH.eigenvalues j - μ) ^ 2 : ℝ) : ℂ) * (s : ℂ))) •
          (eigenProj hH i * A * eigenProj hH j) := by
  rw [timeJumpOperator_eq_integral]
  have hexpand : ∀ s : ℝ,
      f s • (NormedSpace.exp ((Complex.I * (s : ℂ)) • squaredHamiltonian H μ) * A *
        NormedSpace.exp (-(Complex.I * (s : ℂ)) • squaredHamiltonian H μ)) =
      ∑ i : ι, ∑ j : ι,
        (f s * Complex.exp (Complex.I *
          (((hH.eigenvalues i - μ) ^ 2 - (hH.eigenvalues j - μ) ^ 2 : ℝ) : ℂ) * (s : ℂ))) •
          (eigenProj hH i * A * eigenProj hH j) := by
    intro s
    rw [exp_squaredHamiltonian_eq_sum hH μ (Complex.I * (s : ℂ)),
      exp_squaredHamiltonian_eq_sum hH μ (-(Complex.I * (s : ℂ))),
      Finset.sum_mul, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
    congr 1
    rw [mul_assoc, ← Complex.exp_add]
    have harg : Complex.I * (s : ℂ) * (((hH.eigenvalues i - μ) ^ 2 : ℝ) : ℂ) +
        -(Complex.I * (s : ℂ)) * (((hH.eigenvalues j - μ) ^ 2 : ℝ) : ℂ) =
        Complex.I * (((hH.eigenvalues i - μ) ^ 2 - (hH.eigenvalues j - μ) ^ 2 : ℝ) : ℂ) *
          (s : ℂ) := by
      push_cast; ring
    rw [harg]
  simp_rw [hexpand]
  have hint_term : ∀ i j : ι,
      Integrable (fun s : ℝ ↦
        (f s * Complex.exp (Complex.I *
          (((hH.eigenvalues i - μ) ^ 2 - (hH.eigenvalues j - μ) ^ 2 : ℝ) : ℂ) * (s : ℂ))) •
          (eigenProj hH i * A * eigenProj hH j)) := by
    intro i j
    have hsc : Integrable (fun s : ℝ ↦
        f s * Complex.exp (Complex.I *
          (((hH.eigenvalues i - μ) ^ 2 - (hH.eigenvalues j - μ) ^ 2 : ℝ) : ℂ) * (s : ℂ))) := by
      refine hf.norm.mono' ?_ (Filter.Eventually.of_forall fun s ↦ ?_)
      · exact hf.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))
      · rw [norm_mul]
        have hexp1 : ‖Complex.exp (Complex.I *
            (((hH.eigenvalues i - μ) ^ 2 - (hH.eigenvalues j - μ) ^ 2 : ℝ) : ℂ) *
              (s : ℂ))‖ = 1 := by
          have harg : Complex.I *
              (((hH.eigenvalues i - μ) ^ 2 - (hH.eigenvalues j - μ) ^ 2 : ℝ) : ℂ) * (s : ℂ) =
              ((((hH.eigenvalues i - μ) ^ 2 - (hH.eigenvalues j - μ) ^ 2) * s : ℝ) : ℂ) *
                Complex.I := by
            push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
        rw [hexp1, mul_one]
    exact hsc.smul_const _
  rw [MeasureTheory.integral_finsetSum _ fun i _ ↦
    integrable_finset_sum_exc _ fun j _ ↦ hint_term i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ hint_term i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact integral_smul_const _ _

/-- **Excited-state stationarity via squared Hamiltonian** (`main.tex:518–521`): if `|ψ_{i*}⟩`
minimizes `|λ_i - μ|` over all eigenstates of `H` and the Fourier transform of `f` vanishes on
`[0, ∞)`, then `|ψ_{i*}⟩⟨ψ_{i*}|` is a fixed point of the squared-Hamiltonian Lindblad dynamics. -/
theorem squaredHamiltonian_excitedState_fixed_point {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (μ : ℝ) {f : ℝ → ℂ} (hf : Integrable f)
    (hfhat : ∀ ω : ℝ, 0 ≤ ω →
      ∫ s : ℝ, f s * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)) = 0)
    (A : Matrix ι ι ℂ) {i₀ : ι}
    (hmin : ∀ i : ι, (hH.eigenvalues i₀ - μ) ^ 2 ≤ (hH.eigenvalues i - μ) ^ 2) :
    lindbladian (squaredHamiltonian H μ) {()}
      (fun _ : Unit ↦ timeJumpOperator (squaredHamiltonian H μ) f A) (eigenProj hH i₀) = 0 := by
  rw [lindbladian_apply, Finset.sum_singleton]
  have hcoh : coherentLindbladian (squaredHamiltonian H μ) (eigenProj hH i₀) = 0 := by
    rw [eigenProj_eq_pureState]
    exact coherentLindbladian_pureState_eq_zero_of_eigenvector (isHermitian_squaredHamiltonian hH μ)
      (squaredHamiltonian_mulVec_eigenstate hH μ i₀)
  have hKψ : timeJumpOperator (squaredHamiltonian H μ) f A *ᵥ
      (hH.eigenvectorBasis i₀).ofLp = 0 := by
    rw [timeJumpOperator_squaredHamiltonian_eq_sum hH μ hf A, Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, eigenProj_mulVec_eigenstate]
    split_ifs with hji
    · subst hji
      rw [hfhat _ (sub_nonneg.mpr (hmin i)), zero_smul]
    · simp
  rw [hcoh, dissipator_eigenProj_eq_zero_of_mulVec_eq_zero hH _ hKψ, add_zero]

end SquaredHamiltonian

/-! ### Spectral-projection excited-state jump operator `P_μ(H)` (§3.4, `main.tex:526–538`) -/

section SpectralProjection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Spectral projection `P_μ(H) = ∑_{λ_i ≥ μ} |ψ_i⟩⟨ψ_i|` onto the subspace with eigenvalues
`λ ≥ μ` (`main.tex:528`). -/
def spectralProjGe {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (μ : ℝ) : Matrix ι ι ℂ :=
  ∑ i ∈ Finset.univ.filter (fun i : ι ↦ μ ≤ hH.eigenvalues i), eigenProj hH i

/-- `P_μ(H)` is Hermitian. -/
theorem isHermitian_spectralProjGe {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (μ : ℝ) :
    (spectralProjGe hH μ).IsHermitian := by
  rw [Matrix.IsHermitian, spectralProjGe, conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (isHermitian_eigenProj hH i).eq

/-- `P_μ(H)` is an idempotent projection: `P_μ(H)² = P_μ(H)`. -/
theorem spectralProjGe_mul_self {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (μ : ℝ) :
    spectralProjGe hH μ * spectralProjGe hH μ = spectralProjGe hH μ := by
  unfold spectralProjGe
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mul_sum]
  have hterm : ∀ j : ι, eigenProj hH i * eigenProj hH j =
      if j = i then eigenProj hH i else 0 := by
    intro j
    rw [eigenProj_mul_eigenProj]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  simp_rw [hterm]
  simp [hi]

/-- `P_μ(H)` commutes with `H`. -/
theorem commute_self_spectralProjGe {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (μ : ℝ) :
    Commute H (spectralProjGe hH μ) := by
  unfold spectralProjGe
  rw [Commute, SemiconjBy, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ (commute_self_eigenProj hH i).eq

/-- Action of `P_μ(H)` on an eigenprojector: `P_μ(H) P_i = P_i` if `λ_i ≥ μ`, else `0`. -/
theorem spectralProjGe_mul_eigenProj {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (μ : ℝ) (i : ι) :
    spectralProjGe hH μ * eigenProj hH i =
      if μ ≤ hH.eigenvalues i then eigenProj hH i else 0 := by
  unfold spectralProjGe
  rw [Finset.sum_mul]
  have hterm : ∀ j : ι, eigenProj hH j * eigenProj hH i =
      if j = i then eigenProj hH i else 0 := by
    intro j
    rw [eigenProj_mul_eigenProj]
    split_ifs with h
    · subst h; rfl
    · rfl
  simp_rw [hterm]
  simp

/-- Action of `P_μ(H)` on an eigenvector `|ψ_k⟩`. -/
theorem spectralProjGe_mulVec_eigenstate {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (μ : ℝ)
    (k : ι) :
    spectralProjGe hH μ *ᵥ (hH.eigenvectorBasis k).ofLp =
      if μ ≤ hH.eigenvalues k then (hH.eigenvectorBasis k).ofLp else 0 := by
  unfold spectralProjGe
  rw [Matrix.sum_mulVec]
  simp_rw [eigenProj_mulVec_eigenstate]
  simp

/-- **Fourier representation of `P_μ(H)`** (`main.tex:530`): if `g_μ` is an integrable filter whose
Fourier transform equals `1_{λ ≥ μ}` on the spectrum of `H`, then
`∫ g_μ(s) e^{iHs} ds = P_μ(H)`. -/
theorem spectralProjGe_eq_integral {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (μ : ℝ)
    {g : ℝ → ℂ} (hg : Integrable g)
    (hspec : ∀ i : ι, ∫ s : ℝ, g s * Complex.exp (Complex.I * (hH.eigenvalues i : ℂ) * (s : ℂ)) =
      if μ ≤ hH.eigenvalues i then 1 else 0) :
    (∫ s : ℝ, g s • NormedSpace.exp ((Complex.I * (s : ℂ)) • H)) = spectralProjGe hH μ := by
  have hexpand : ∀ s : ℝ, g s • NormedSpace.exp ((Complex.I * (s : ℂ)) • H) =
      ∑ i : ι, (g s * Complex.exp (Complex.I * (hH.eigenvalues i : ℂ) * (s : ℂ))) •
        eigenProj hH i := by
    intro s
    rw [exp_smul_eq_sum_eigenProj hH (Complex.I * (s : ℂ)), Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul]
    have harg : Complex.I * (s : ℂ) * (hH.eigenvalues i : ℂ) =
        Complex.I * (hH.eigenvalues i : ℂ) * (s : ℂ) := by ring
    rw [harg]
  simp_rw [hexpand]
  have hint : ∀ i : ι, Integrable (fun s : ℝ ↦
      (g s * Complex.exp (Complex.I * (hH.eigenvalues i : ℂ) * (s : ℂ))) • eigenProj hH i) := by
    intro i
    have hsc : Integrable (fun s : ℝ ↦
        g s * Complex.exp (Complex.I * (hH.eigenvalues i : ℂ) * (s : ℂ))) := by
      refine hg.norm.mono' ?_ (Filter.Eventually.of_forall fun s ↦ ?_)
      · exact hg.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))
      · rw [norm_mul]
        have harg : Complex.I * (hH.eigenvalues i : ℂ) * (s : ℂ) =
            ((hH.eigenvalues i * s : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hsc.smul_const _
  rw [MeasureTheory.integral_finsetSum _ fun i _ ↦ hint i]
  have hterm : ∀ i : ι,
      (∫ s : ℝ, (g s * Complex.exp (Complex.I * (hH.eigenvalues i : ℂ) * (s : ℂ))) •
        eigenProj hH i) = if μ ≤ hH.eigenvalues i then eigenProj hH i else 0 := by
    intro i
    rw [integral_smul_const, hspec i]
    split_ifs <;> simp
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  rfl

/-- Newly proposed spectral-projection time-domain jump operator
`K = P_μ(H) ∫ f(s) e^{iHs} A e^{-iHs} ds` (`main.tex:526`). -/
def projectedJumpOperator {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (μ : ℝ)
    (f : ℝ → ℂ) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  spectralProjGe hH μ * timeJumpOperator H f A

/-- Frequency-domain form `K = P_μ(H) * freqJumpOperator hH fhat A` (`main.tex:534`). -/
def projectedFreqJumpOperator {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (μ : ℝ)
    (fhat : ℝ → ℂ) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  spectralProjGe hH μ * freqJumpOperator hH fhat A

/-- Product formula `projectedFreqJumpOperator hH μ fhat A = P_μ(H) * K_0`. -/
theorem projectedFreqJumpOperator_eq_mul {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (μ : ℝ)
    (fhat : ℝ → ℂ) (A : Matrix ι ι ℂ) :
    projectedFreqJumpOperator hH μ fhat A = spectralProjGe hH μ * freqJumpOperator hH fhat A := by
  rfl

/-- Eigenbasis sum formula for `projectedFreqJumpOperator` over `λ_i ≥ μ`. -/
theorem projectedFreqJumpOperator_eq_sum {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (μ : ℝ)
    (fhat : ℝ → ℂ) (A : Matrix ι ι ℂ) :
    projectedFreqJumpOperator hH μ fhat A =
      ∑ i ∈ Finset.univ.filter (fun i : ι ↦ μ ≤ hH.eigenvalues i),
        ∑ j : ι, fhat (hH.eigenvalues i - hH.eigenvalues j) •
          (eigenProj hH i * A * eigenProj hH j) := by
  rw [projectedFreqJumpOperator, freqJumpOperator_eq_sum]
  rw [Finset.mul_sum]
  have hterm : ∀ i : ι,
      spectralProjGe hH μ *
        (∑ j : ι, fhat (hH.eigenvalues i - hH.eigenvalues j) •
          (eigenProj hH i * A * eigenProj hH j)) =
      if μ ≤ hH.eigenvalues i then
        ∑ j : ι, fhat (hH.eigenvalues i - hH.eigenvalues j) •
          (eigenProj hH i * A * eigenProj hH j)
      else 0 := by
    intro i
    rw [Finset.mul_sum]
    have hinner : ∀ j : ι,
        spectralProjGe hH μ *
          (fhat (hH.eigenvalues i - hH.eigenvalues j) • (eigenProj hH i * A * eigenProj hH j)) =
        if μ ≤ hH.eigenvalues i then
          fhat (hH.eigenvalues i - hH.eigenvalues j) • (eigenProj hH i * A * eigenProj hH j)
        else 0 := by
      intro j
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, spectralProjGe_mul_eigenProj]
      split_ifs <;> simp
    simp_rw [hinner]
    split_ifs <;> simp
  simp_rw [hterm]
  rw [← Finset.sum_filter]

/-- **Eigenbasis expansion with spectral gap** (`main.tex:534`): when no eigenvalue lies in
`[μ, μ + Δ)` (`∀ i, μ ≤ λ_i → μ + Δ ≤ λ_i`), the projected time-domain jump operator equals
`∑_{i : λ_i ≥ μ + Δ} ∑_j f̂(λ_i - λ_j) |ψ_i⟩⟨ψ_i| A |ψ_j⟩⟨ψ_j|`. -/
theorem projectedJumpOperator_eq_sum_of_gap {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {μ Δ : ℝ}
    (hΔ : 0 ≤ Δ) (hgap : ∀ i : ι, μ ≤ hH.eigenvalues i → μ + Δ ≤ hH.eigenvalues i)
    {f : ℝ → ℂ} (hf : Integrable f) (A : Matrix ι ι ℂ) :
    projectedJumpOperator hH μ f A =
      ∑ i ∈ Finset.univ.filter (fun i : ι ↦ μ + Δ ≤ hH.eigenvalues i),
        ∑ j : ι,
          (∫ s : ℝ, f s * Complex.exp (Complex.I *
            ((hH.eigenvalues i - hH.eigenvalues j : ℝ) : ℂ) * (s : ℂ))) •
            (eigenProj hH i * A * eigenProj hH j) := by
  have hfilt : Finset.univ.filter (fun i : ι ↦ μ ≤ hH.eigenvalues i) =
      Finset.univ.filter (fun i : ι ↦ μ + Δ ≤ hH.eigenvalues i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hgap i, fun h ↦ by linarith⟩
  rw [projectedJumpOperator, timeJumpOperator_eq_freqJumpOperator hH hf A]
  change projectedFreqJumpOperator hH μ _ A = _
  rw [projectedFreqJumpOperator_eq_sum, hfilt]

/-- **Target excited-state stationarity under spectral-projection dynamics** (`main.tex:536–538`):
if `|ψ_{i₀}⟩` has the smallest eigenvalue `≥ μ` and `f̂(ω) = 0` for all `ω ≥ 0`, then
`K |ψ_{i₀}⟩ = 0` and `ℒ(|ψ_{i₀}⟩⟨ψ_{i₀}|) = 0`. -/
theorem projectedFreqJumpOperator_target_fixed_point {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (μ : ℝ) {fhat : ℝ → ℂ} (hf : ∀ ω : ℝ, 0 ≤ ω → fhat ω = 0) (A : Matrix ι ι ℂ) {i₀ : ι}
    (hmin : ∀ i : ι, μ ≤ hH.eigenvalues i → hH.eigenvalues i₀ ≤ hH.eigenvalues i) :
    projectedFreqJumpOperator hH μ fhat A *ᵥ (hH.eigenvectorBasis i₀).ofLp = 0 ∧
    lindbladian H {()} (fun _ : Unit ↦ projectedFreqJumpOperator hH μ fhat A)
      (eigenProj hH i₀) = 0 := by
  have hKψ : projectedFreqJumpOperator hH μ fhat A *ᵥ (hH.eigenvectorBasis i₀).ofLp = 0 := by
    rw [projectedFreqJumpOperator_eq_sum, Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hμi : μ ≤ hH.eigenvalues i := (Finset.mem_filter.mp hi).2
    rw [Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, eigenProj_mulVec_eigenstate]
    split_ifs with hji
    · subst hji
      rw [hf _ (sub_nonneg.mpr (hmin i hμi)), zero_smul]
    · simp
  refine ⟨hKψ, ?_⟩
  rw [lindbladian_apply, Finset.sum_singleton]
  have hcoh : coherentLindbladian H (eigenProj hH i₀) = 0 := by
    rw [eigenProj_eq_pureState]
    exact coherentLindbladian_pureState_eq_zero_of_eigenvector hH (by
      simpa [Complex.real_smul] using hH.mulVec_eigenvectorBasis i₀)
  rw [hcoh, dissipator_eigenProj_eq_zero_of_mulVec_eq_zero hH _ hKψ, add_zero]

/-- **Low-energy eigenstates are dark stationary states** (`main.tex:538`): for any eigenstate
`|ψ_k⟩` with `λ_k < μ` and any filter with `f̂(ω) = 0` for `ω > 0`, both `K |ψ_k⟩ = 0` and
`K† |ψ_k⟩ = 0`, and `ℒ(|ψ_k⟩⟨ψ_k|) = 0`. -/
theorem projectedFreqJumpOperator_lowEnergy_dark {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (μ : ℝ) {fhat : ℝ → ℂ} (hf : ∀ ω : ℝ, 0 < ω → fhat ω = 0) (A : Matrix ι ι ℂ) {k : ι}
    (hk : hH.eigenvalues k < μ) :
    projectedFreqJumpOperator hH μ fhat A *ᵥ (hH.eigenvectorBasis k).ofLp = 0 ∧
    (projectedFreqJumpOperator hH μ fhat A)ᴴ *ᵥ (hH.eigenvectorBasis k).ofLp = 0 ∧
    lindbladian H {()} (fun _ : Unit ↦ projectedFreqJumpOperator hH μ fhat A)
      (eigenProj hH k) = 0 := by
  have hKψ : projectedFreqJumpOperator hH μ fhat A *ᵥ (hH.eigenvectorBasis k).ofLp = 0 := by
    rw [projectedFreqJumpOperator_eq_sum, Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hμi : μ ≤ hH.eigenvalues i := (Finset.mem_filter.mp hi).2
    rw [Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, eigenProj_mulVec_eigenstate]
    split_ifs with hjk
    · subst hjk
      rw [hf _ (by linarith), zero_smul]
    · simp
  have hKhψ : (projectedFreqJumpOperator hH μ fhat A)ᴴ *ᵥ (hH.eigenvectorBasis k).ofLp = 0 := by
    rw [projectedFreqJumpOperator, conjTranspose_mul, (isHermitian_spectralProjGe hH μ).eq,
      ← Matrix.mulVec_mulVec, spectralProjGe_mulVec_eigenstate]
    simp [not_le.mpr hk]
  refine ⟨hKψ, hKhψ, ?_⟩
  rw [lindbladian_apply, Finset.sum_singleton]
  have hcoh : coherentLindbladian H (eigenProj hH k) = 0 := by
    rw [eigenProj_eq_pureState]
    exact coherentLindbladian_pureState_eq_zero_of_eigenvector hH (by
      simpa [Complex.real_smul] using hH.mulVec_eigenvectorBasis k)
  rw [hcoh, dissipator_eigenProj_eq_zero_of_mulVec_eq_zero hH _ hKψ, add_zero]

/-- **Exact invariance of the projected high-energy subspace** (`main.tex:538`): when
`f̂(ω) = 0` for `ω > 0`, the projected jump operator `K = P_μ(H) K_0` satisfies
`P_μ(H) K = K = K P_μ(H)`. Consequently, once the initial state is projected onto `ran(P_μ(H))`
(`P_μ(H) ρ P_μ(H) = ρ`), the evolved state `e^{t ℒ}(ρ)` remains strictly supported in
`ran(P_μ(H))` for all `t : ℝ`, and low-energy population stays identically `0`. -/
theorem projectedFreqJumpOperator_subspace_invariant {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (μ : ℝ) {fhat : ℝ → ℂ} (hf : ∀ ω : ℝ, 0 < ω → fhat ω = 0) (A : Matrix ι ι ℂ)
    {ρ : Matrix ι ι ℂ} (hρ : spectralProjGe hH μ * ρ * spectralProjGe hH μ = ρ) (t : ℝ) :
    let P := spectralProjGe hH μ
    let K := projectedFreqJumpOperator hH μ fhat A
    P * K = K ∧ K * P = K ∧
    P * lindbladFlow H {()} (fun _ : Unit ↦ K) t ρ * P =
      lindbladFlow H {()} (fun _ : Unit ↦ K) t ρ ∧
    ((1 - P) * lindbladFlow H {()} (fun _ : Unit ↦ K) t ρ).trace = 0 := by
  intro P K
  have hPK : P * K = K := by
    change spectralProjGe hH μ * (spectralProjGe hH μ * freqJumpOperator hH fhat A) =
      spectralProjGe hH μ * freqJumpOperator hH fhat A
    rw [← Matrix.mul_assoc, spectralProjGe_mul_self]
  have hKP : K * P = K := by
    have hK_right : K * spectralProjGe hH μ = K := by
      change projectedFreqJumpOperator hH μ fhat A * spectralProjGe hH μ =
        projectedFreqJumpOperator hH μ fhat A
      rw [projectedFreqJumpOperator_eq_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hμi : μ ≤ hH.eigenvalues i := (Finset.mem_filter.mp hi).2
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hμj : μ ≤ hH.eigenvalues j
      · have hPj : eigenProj hH j * spectralProjGe hH μ = eigenProj hH j := by
          have hself : (eigenProj hH j * spectralProjGe hH μ)ᴴ =
              spectralProjGe hH μ * eigenProj hH j := by
            rw [conjTranspose_mul, (isHermitian_spectralProjGe hH μ).eq,
              (isHermitian_eigenProj hH j).eq]
          have h := congr_arg conjTranspose hself
          rw [conjTranspose_conjTranspose, spectralProjGe_mul_eigenProj] at h
          simpa [hμj, (isHermitian_eigenProj hH j).eq] using h
        rw [Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, hPj, ← Matrix.mul_assoc]
      · have hjlt : hH.eigenvalues j < μ := lt_of_not_ge hμj
        have hf0 : fhat (hH.eigenvalues i - hH.eigenvalues j) = 0 := hf _ (by linarith)
        rw [hf0, zero_smul, Matrix.zero_mul]
    exact hK_right
  have hinv := lindbladFlow_preserves_projectedSubspace (isHermitian_spectralProjGe hH μ)
    (spectralProjGe_mul_self hH μ) (commute_self_spectralProjGe hH μ) hPK hKP hρ t
  refine ⟨hPK, hKP, hinv, ?_⟩
  have hQ : (1 - P) * lindbladFlow H {()} (fun _ : Unit ↦ K) t ρ = 0 := by
    calc (1 - P) * lindbladFlow H {()} (fun _ : Unit ↦ K) t ρ
        = (1 - P) * (P * lindbladFlow H {()} (fun _ : Unit ↦ K) t ρ * P) := by rw [hinv]
      _ = ((1 - P) * P) * (lindbladFlow H {()} (fun _ : Unit ↦ K) t ρ * P) := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by
            rw [Matrix.sub_mul, Matrix.one_mul, spectralProjGe_mul_self, sub_self, Matrix.zero_mul]
  rw [hQ, trace_zero]

end SpectralProjection

end Papers.arxiv_2505_21308
