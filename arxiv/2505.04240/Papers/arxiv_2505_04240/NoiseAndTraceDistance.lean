module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew A Lane, Dan E Browne, "Ordering
   Matters: Structure, Accuracy and Gate Cost in Second-Order Suzuki Product Formulas",
   arXiv:2505.04240, https://arxiv.org/abs/2505.04240. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04240.Defs
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Papers.arxiv_2505_04240.SuzukiTrees
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Trace Distance, Unitary Error Transfer, and Depolarising Noise Crossover (Section 3.2)

Formalization of the trace distance (`eq:trace_dist`, `main.tex:240-247`), initial all-zero
density matrix (`main.tex:237`), and per-gate depolarising noise model (`main.tex:314-343`) of
Matthew A Lane and Dan E Browne, *Ordering Matters: Structure, Accuracy and Gate Cost in
Second-Order Suzuki Product Formulas* (`arXiv:2505.04240`), reusing
`CslibFrontier.Foundations.Quantum` density-matrix, Pauli-twirl, and trace-distance libraries.

## Main definitions

* `Papers.arxiv_2505_04240.traceDistance`: direct recall of `Cslib.Quantum.traceDistance`
  (`eq:trace_dist`, `main.tex:243`).
* `Papers.arxiv_2505_04240.allZeroKet`, `allZeroState`: the `L`-qubit initial pure state
  `|0…0⟩⟨0…0|` (`main.tex:237`).
* `Papers.arxiv_2505_04240.maximallyMixed`, `depolarisingChannel`: maximally mixed state `I / d`
  and depolarising noise channel `E_p(ρ) = (1 - p) ρ + p I / d` (`main.tex:320`).
* `Papers.arxiv_2505_04240.noisyGateSequence`: interleaved unitary-plus-depolarising evolution
  applying `E_p` after each gate in a decomposition sequence (`main.tex:316`).

## Main results

* `Papers.arxiv_2505_04240.traceDistance_conj_unitary_sub_le`: operator-norm to trace-distance
  bridge `D(U ρ Uᴴ, V ρ Vᴴ) ≤ ‖U - V‖`, connecting all `SuzukiTree` operator-norm error bounds
  to density-matrix trace distance (`suzukiTree_traceDistance_le`).
* `Papers.arxiv_2505_04240.depolarisingChannel_isDensityMatrix`,
  `depolarisingChannel_eq_pauliTwirl`, `depolarisingChannel_traceDistance`,
  `depolarisingChannel_conj_unitary`: CPTP preservation, Pauli-twirl Kraus form, exact `(1 - p)`
  contraction, and commutation with unitary channels.
* `Papers.arxiv_2505_04240.noisyGateSequence_eq`: exact `N`-gate composition identity showing
  interleaving `E_p` after each of `N` unitaries yields effective depolarising rate
  `1 - (1 - p)^N` (`main.tex:316-322`).
* `Papers.arxiv_2505_04240.traceDistance_pureState_maximallyMixed`: exact formula
  `D(|ψ⟩⟨ψ|, I / d) = 1 - 1 / d`.
* `Papers.arxiv_2505_04240.traceDistance_noisy_le`, `traceDistance_noisy_ge`,
  `noise_crossover_low_noise`, `noise_crossover_high_noise`: rigorous two-sided noisy error bounds
  and existence of low-noise (accuracy-dominated) and high-noise (gate-count-dominated) crossover
  regimes (`main.tex:324-343`).
-/

public section

namespace Papers.arxiv_2505_04240

open Matrix Cslib.Quantum
open scoped Matrix.Norms.L2Operator ComplexOrder

/-! ### Trace Distance (`eq:trace_dist`) and Initial All-Zero State -/

/-- Trace distance `D(ρ₁, ρ₂) = (1/2) Tr |ρ₁ - ρ₂|` (`eq:trace_dist`, `main.tex:243`), recalled
directly from `CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance`. -/
noncomputable abbrev traceDistance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ₁ ρ₂ : Matrix ι ι ℂ) : ℝ :=
  Cslib.Quantum.traceDistance ρ₁ ρ₂

/-- The `L`-qubit computational basis state `|0…0⟩` (`main.tex:237`). -/
noncomputable def allZeroKet (L : ℕ) : EuclideanSpace ℂ (Fin L → Bool) :=
  EuclideanSpace.single (fun _ : Fin L ↦ false) (1 : ℂ)

/-- The `L`-qubit all-zero initial density matrix `|0…0⟩⟨0…0|` (`main.tex:237`). -/
noncomputable def allZeroState (L : ℕ) : Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
  pureState (allZeroKet L)

/-- The initial ket `|0…0⟩` has unit Euclidean norm. -/
theorem norm_allZeroKet (L : ℕ) : ‖allZeroKet L‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin L → Bool)).1 (fun _ : Fin L ↦ false)

/-- The initial all-zero state `|0…0⟩⟨0…0|` is a valid density matrix (`main.tex:237`). -/
theorem allZeroState_isDensityMatrix (L : ℕ) : IsDensityMatrix (allZeroState L) :=
  isDensityMatrix_pureState (norm_allZeroKet L)

/-! ### Operator-Norm to Trace-Distance Bridge -/

section TraceDistanceBridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma traceNorm_mul_density_le (A : Matrix ι ι ℂ) {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) : (A * ρ).traceNorm ≤ ‖A‖ := by
  obtain ⟨W, hW, hW_eq, _⟩ := Matrix.traceNorm_eq_max_re_trace (A * ρ)
  rw [← hW_eq]
  have hH : ρ.IsHermitian := hρ.posSemidef.isHermitian
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU_mem : U ∈ unitary (Matrix ι ι ℂ) := hH.eigenvectorUnitary.property
  have hW_mem : W ∈ unitary (Matrix ι ι ℂ) := by
    simpa [Matrix.mem_unitaryGroup_iff'] using hW
  have hU_star : Uᴴ * U = 1 := by
    have h := hU_mem.1
    rwa [Matrix.star_eq_conjTranspose] at h
  have hspec : ρ = U * diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Uᴴ := by
    have h := hH.spectral_theorem
    simpa only [U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_eq_complex_ofReal,
      Function.comp_def, Matrix.star_eq_conjTranspose] using h
  have hsum_eig : ∑ i : ι, hH.eigenvalues i = 1 := by
    have htr : ρ.trace = ∑ i : ι, (hH.eigenvalues i : ℂ) := by
      conv_lhs => rw [hspec]
      rw [Matrix.trace_mul_cycle, hU_star, Matrix.one_mul, Matrix.trace_diagonal]
    have h1 : (∑ i : ι, (hH.eigenvalues i : ℂ)) = 1 := by
      rw [← htr, hρ.trace_eq_one]
    have hre := congrArg Complex.re h1
    simpa only [Complex.re_sum, Complex.ofReal_re, Complex.one_re] using hre
  let M : Matrix ι ι ℂ := Uᴴ * Wᴴ * A * U
  have htr_eq : (Wᴴ * (A * ρ)).trace = ∑ i : ι, M i i * (hH.eigenvalues i : ℂ) := by
    have h1 : (Wᴴ * (A * ρ)).trace =
        (M * diagonal (fun i ↦ (hH.eigenvalues i : ℂ))).trace := by
      conv_lhs => rw [hspec]
      calc
        (Wᴴ * (A * (U * diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Uᴴ))).trace
          = ((Wᴴ * A * U * diagonal (fun i ↦ (hH.eigenvalues i : ℂ))) * Uᴴ).trace := by
            simp only [Matrix.mul_assoc]
        _ = (Uᴴ * (Wᴴ * A * U * diagonal (fun i ↦ (hH.eigenvalues i : ℂ)))).trace :=
            Matrix.trace_mul_comm _ _
        _ = (M * diagonal (fun i ↦ (hH.eigenvalues i : ℂ))).trace := by
            simp only [M, Matrix.mul_assoc]
    rw [h1, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_diagonal]
  have hM_norm : ‖M‖ = ‖A‖ := by
    have hU_star_mem : Uᴴ ∈ unitary (Matrix ι ι ℂ) := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Unitary.star_mem hU_mem
    have hW_star_mem : Wᴴ ∈ unitary (Matrix ι ι ℂ) := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Unitary.star_mem hW_mem
    simp only [M]
    rw [CStarRing.norm_mul_mem_unitary _ hU_mem, Matrix.mul_assoc,
      CStarRing.norm_mem_unitary_mul _ hU_star_mem,
      CStarRing.norm_mem_unitary_mul _ hW_star_mem]
  rw [htr_eq, Complex.re_sum]
  calc
    ∑ i : ι, (M i i * (hH.eigenvalues i : ℂ)).re
      = ∑ i : ι, (M i i).re * hH.eigenvalues i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    _ ≤ ∑ i : ι, ‖A‖ * hH.eigenvalues i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have heig : 0 ≤ hH.eigenvalues i := hρ.posSemidef.eigenvalues_nonneg i
        have hre_le : (M i i).re ≤ ‖A‖ := by
          calc
            (M i i).re ≤ ‖M i i‖ := Complex.re_le_norm (M i i)
            _ ≤ ‖M‖ := Matrix.norm_apply_le_l2_opNorm M i i
            _ = ‖A‖ := hM_norm
        exact mul_le_mul_of_nonneg_right hre_le heig
    _ = ‖A‖ * ∑ i : ι, hH.eigenvalues i := (Finset.mul_sum _ _ _).symm
    _ = ‖A‖ := by rw [hsum_eig, mul_one]

/-- Operator-norm to trace-distance bridge: for any density matrix `ρ` and unitaries `U, V`,
`D(U ρ Uᴴ, V ρ Vᴴ) ≤ ‖U - V‖`. -/
theorem traceDistance_conj_unitary_sub_le {ρ U V : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hU : U ∈ unitaryGroup ι ℂ) (hV : V ∈ unitaryGroup ι ℂ) :
    traceDistance (U * ρ * Uᴴ) (V * ρ * Vᴴ) ≤ ‖U - V‖ := by
  have hU_iso : Uᴴ * U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hU
    rwa [Matrix.star_eq_conjTranspose] at h
  have hV_iso : Vᴴ * V = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hV
    rwa [Matrix.star_eq_conjTranspose] at h
  have hsplit : U * ρ * Uᴴ - V * ρ * Vᴴ =
      (U - V) * ρ * Uᴴ + V * ρ * (U - V)ᴴ := by
    rw [conjTranspose_sub]
    noncomm_ring
  have h1 : ((U - V) * ρ * Uᴴ).traceNorm ≤ ‖U - V‖ := by
    have hct : ((U - V) * ρ * Uᴴ).traceNorm = (U * ((U - V) * ρ)ᴴ).traceNorm := by
      rw [← Matrix.traceNorm_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [hct, Matrix.traceNorm_isometry_mul hU_iso, Matrix.traceNorm_conjTranspose]
    exact traceNorm_mul_density_le (U - V) hρ
  have h2 : (V * ρ * (U - V)ᴴ).traceNorm ≤ ‖U - V‖ := by
    rw [Matrix.mul_assoc, Matrix.traceNorm_isometry_mul hV_iso, ← Matrix.traceNorm_conjTranspose,
      conjTranspose_mul, conjTranspose_conjTranspose, hρ.posSemidef.isHermitian.eq]
    exact traceNorm_mul_density_le (U - V) hρ
  change (U * ρ * Uᴴ - V * ρ * Vᴴ).traceNorm / 2 ≤ ‖U - V‖
  rw [hsplit]
  have htri := Matrix.traceNorm_add_le ((U - V) * ρ * Uᴴ) (V * ρ * (U - V)ᴴ)
  linarith

/-- End-to-end trace-distance error bound for any valid recursive second-order Suzuki
decomposition tree `t` after `r ≥ 1` timesteps (`main.tex:75`, `240-247`):
`D(ρ_exact(T), ρ_Suzuki(T)) ≤ (T^3 / r^2) * t.errorConstant H s`. -/
theorem suzukiTree_traceDistance_le {α : Type*} [DecidableEq α]
    {H : α → Matrix ι ι ℂ} {s : Finset α} {t : SuzukiTree α}
    (ht : t.ValidFor s) (hH : ∀ x ∈ s, (H x).IsHermitian)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    {T : ℝ} (hT : 0 ≤ T) {r : ℕ} (hr : 0 < r) :
    let Uexact := timeEvol (∑ x ∈ s, H x) T
    let Usuz := t.eval H (-Complex.I * ((T / (r : ℝ) : ℝ) : ℂ)) ^ r
    traceDistance (Uexact * ρ * Uexactᴴ) (Usuz * ρ * Usuzᴴ) ≤
      (T ^ 3 / (r : ℝ) ^ 2) * t.errorConstant H s := by
  intro Uexact Usuz
  have hH_sa : ∀ x ∈ s, IsSelfAdjoint (H x) := fun x hx ↦
    Matrix.isHermitian_iff_isSelfAdjoint.mp (hH x hx)
  have hH_sum_sa : IsSelfAdjoint (∑ x ∈ s, H x) := by
    rw [isSelfAdjoint_iff, star_sum]
    exact Finset.sum_congr rfl fun x hx ↦ (hH_sa x hx).star_eq
  have hUe : Uexact ∈ unitaryGroup ι ℂ := timeEvol_mem_unitary hH_sum_sa T
  have hUs_step : t.eval H (-Complex.I * ((T / (r : ℝ) : ℝ) : ℂ)) ∈
      unitary (Matrix ι ι ℂ) := by
    refine SuzukiTree.eval_mem_unitary ?_ (T / r)
    rwa [SuzukiTree.validFor_termSet ht]
  have hUs : Usuz ∈ unitaryGroup ι ℂ := Submonoid.pow_mem (unitary _) hUs_step r
  have hbridge := traceDistance_conj_unitary_sub_le hρ hUe hUs
  rw [norm_sub_rev] at hbridge
  exact hbridge.trans (SuzukiTree.norm_eval_pow_sub_timeEvol_sum_le ht hH_sa hT hr)

end TraceDistanceBridge

/-! ### Depolarising Noise Channel and Gate-Count vs. Noise Crossover (Section 3.2.4) -/

/-- Maximally mixed density matrix `I / d` on a Hilbert space of dimension `d = Fintype.card ι`
(`main.tex:320-322`). -/
noncomputable def maximallyMixed (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix ι ι ℂ :=
  ((Fintype.card ι : ℂ)⁻¹) • (1 : Matrix ι ι ℂ)

section DepolarisingNoise

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Single-gate depolarising channel `E_p(ρ) = (1 - p) ρ + p I / d` (`main.tex:320`). -/
noncomputable def depolarisingChannel (p : ℝ) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ((1 - p : ℝ) : ℂ) • ρ + (p : ℂ) • maximallyMixed ι

/-- Expansion of `depolarisingChannel`. -/
theorem depolarisingChannel_eq (p : ℝ) (ρ : Matrix ι ι ℂ) :
    depolarisingChannel p ρ = ((1 - p : ℝ) : ℂ) • ρ + (p : ℂ) • maximallyMixed ι := by
  rfl

/-- The maximally mixed state `I / d` is a valid density matrix whenever `ι` is nonempty. -/
theorem maximallyMixed_isDensityMatrix [Nonempty ι] :
    IsDensityMatrix (maximallyMixed ι) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  constructor
  · have h1 : (1 : Matrix ι ι ℂ).PosSemidef := Matrix.PosSemidef.one
    have hsmul : ((Fintype.card ι : ℝ)⁻¹ : ℝ) • (1 : Matrix ι ι ℂ) = maximallyMixed ι := by
      rw [← algebraMap_smul ℂ ((Fintype.card ι : ℝ)⁻¹) (1 : Matrix ι ι ℂ), maximallyMixed]
      change (((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) = _
      push_cast
      rfl
    rw [← hsmul]
    exact h1.smul (inv_nonneg.mpr hcard_pos.le)
  · rw [maximallyMixed, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
      inv_mul_cancel₀ hcard_ne]

/-- The depolarising channel `E_p` preserves density matrices for `p ∈ [0, 1]`. -/
theorem depolarisingChannel_isDensityMatrix [Nonempty ι] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (depolarisingChannel p ρ) := by
  have hmm := maximallyMixed_isDensityMatrix (ι := ι)
  constructor
  · rw [depolarisingChannel]
    have h1 : ((1 - p : ℝ) : ℂ) • ρ = (1 - p : ℝ) • ρ := algebraMap_smul ℂ (1 - p) ρ
    have h2 : (p : ℂ) • maximallyMixed ι = p • maximallyMixed ι :=
      algebraMap_smul ℂ p (maximallyMixed ι)
    rw [h1, h2]
    exact (hρ.posSemidef.smul (sub_nonneg.mpr hp1)).add (hmm.posSemidef.smul hp0)
  · rw [depolarisingChannel, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      hρ.trace_eq_one, hmm.trace_eq_one, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    push_cast
    ring

/-- Explicit Pauli-twirl Kraus representation of the `L`-qubit depolarising channel via
`Cslib.Quantum.sum_pauliTwirl`: for any unit-trace matrix `ρ`,
`E_p(ρ) = (1 - p) ρ + (p / 4^L) ∑_{a, b} P_{a, b} ρ P_{a, b}ᴴ`. -/
theorem depolarisingChannel_eq_pauliTwirl (L : ℕ) (p : ℝ)
    {ρ : Matrix (Fin L → Bool) (Fin L → Bool) ℂ} (htr : ρ.trace = 1) :
    depolarisingChannel p ρ =
      ((1 - p : ℝ) : ℂ) • ρ +
        ((p / (4 ^ L : ℝ) : ℝ) : ℂ) •
          ∑ a : Fin L → Bool, ∑ b : Fin L → Bool,
            pauliString a b * ρ * (pauliString a b)ᴴ := by
  rw [sum_pauliTwirl, htr, mul_one, Fintype.card_fin, smul_smul, depolarisingChannel,
    maximallyMixed, smul_smul, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  congr 2
  have h2ne : (2 : ℂ) ^ L ≠ 0 := pow_ne_zero L two_ne_zero
  have h4 : ((4 : ℂ) ^ L) = (2 : ℂ) ^ L * (2 : ℂ) ^ L := by
    rw [← mul_pow]
    norm_num
  push_cast
  rw [h4]
  field_simp [h2ne]

/-- Exact contraction of trace distance under `E_p`:
`D(E_p(ρ₁), E_p(ρ₂)) = (1 - p) * D(ρ₁, ρ₂)` for `p ≤ 1`. -/
theorem depolarisingChannel_traceDistance {p : ℝ} (hp1 : p ≤ 1)
    (ρ₁ ρ₂ : Matrix ι ι ℂ) :
    traceDistance (depolarisingChannel p ρ₁) (depolarisingChannel p ρ₂) =
      (1 - p) * traceDistance ρ₁ ρ₂ := by
  change (depolarisingChannel p ρ₁ - depolarisingChannel p ρ₂).traceNorm / 2 =
    (1 - p) * ((ρ₁ - ρ₂).traceNorm / 2)
  have hdiff : depolarisingChannel p ρ₁ - depolarisingChannel p ρ₂ =
      ((1 - p : ℝ) : ℂ) • (ρ₁ - ρ₂) := by
    simp only [depolarisingChannel, smul_sub]
    abel
  rw [hdiff, Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hp1)]
  ring

/-- The depolarising channel commutes with every unitary conjugation `ρ ↦ U ρ Uᴴ`. -/
theorem depolarisingChannel_conj_unitary (p : ℝ) {U : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) (ρ : Matrix ι ι ℂ) :
    depolarisingChannel p (U * ρ * Uᴴ) = U * depolarisingChannel p ρ * Uᴴ := by
  have hUU : U * Uᴴ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hU
    rwa [Matrix.star_eq_conjTranspose] at h
  simp only [depolarisingChannel, maximallyMixed, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]

/-- Composition law for depolarising channels:
`E_p (E_q ρ) = E_{1 - (1 - p)(1 - q)} ρ`. -/
theorem depolarisingChannel_comp (p q : ℝ) (ρ : Matrix ι ι ℂ) :
    depolarisingChannel p (depolarisingChannel q ρ) =
      depolarisingChannel (1 - (1 - p) * (1 - q)) ρ := by
  simp only [depolarisingChannel, smul_add, smul_smul, add_assoc, ← add_smul]
  congr 1
  · congr 1
    push_cast
    ring
  · congr 1
    push_cast
    ring

/-- Noisy gate-by-gate evolution applying unitary conjugation followed by `E_p` after each gate
in `gates` (`main.tex:316`). -/
noncomputable def noisyGateSequence (p : ℝ) :
    List (Matrix ι ι ℂ) → Matrix ι ι ℂ → Matrix ι ι ℂ
  | [], ρ => ρ
  | U :: Us, ρ => noisyGateSequence p Us (depolarisingChannel p (U * ρ * Uᴴ))

@[simp]
theorem noisyGateSequence_nil (p : ℝ) (ρ : Matrix ι ι ℂ) :
    noisyGateSequence p [] ρ = ρ := by
  rfl

@[simp]
theorem noisyGateSequence_cons (p : ℝ) (U : Matrix ι ι ℂ) (Us : List (Matrix ι ι ℂ))
    (ρ : Matrix ι ι ℂ) :
    noisyGateSequence p (U :: Us) ρ =
      noisyGateSequence p Us (depolarisingChannel p (U * ρ * Uᴴ)) := by
  rfl

/-- Exact `N`-gate interleaved noisy evolution formula (`main.tex:316-322`):
applying `E_p` after each of `N = gates.length` unitary gates produces the exact ideal unitary
evolution `U_tot ρ U_totᴴ` composed with an effective depolarising channel of rate
`1 - (1 - p)^N`. -/
theorem noisyGateSequence_eq (p : ℝ) (gates : List (Matrix ι ι ℂ))
    (hgates : ∀ U ∈ gates, U ∈ unitaryGroup ι ℂ) (ρ : Matrix ι ι ℂ) :
    noisyGateSequence p gates ρ =
      depolarisingChannel (1 - (1 - p) ^ gates.length)
        (gates.reverse.prod * ρ * (gates.reverse.prod)ᴴ) := by
  induction gates generalizing ρ with
  | nil =>
    simp only [noisyGateSequence_nil, List.length_nil, pow_zero, sub_self, sub_zero,
      List.reverse_nil, List.prod_nil, conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
      depolarisingChannel, Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul, add_zero]
  | cons U Us ih =>
    have hUs : ∀ V ∈ Us, V ∈ unitaryGroup ι ℂ := fun V hV ↦ hgates V (List.mem_cons_of_mem U hV)
    have hlist_prod : ∀ l : List (Matrix ι ι ℂ),
        (∀ V ∈ l, V ∈ unitaryGroup ι ℂ) → l.prod ∈ unitaryGroup ι ℂ := by
      intro l hl
      induction l with
      | nil => exact Submonoid.one_mem _
      | cons V Vs ihV =>
        rw [List.prod_cons]
        exact Submonoid.mul_mem _ (hl V (List.mem_cons_self ..))
          (ihV fun W hW ↦ hl W (List.mem_cons_of_mem V hW))
    have hprod_mem : Us.reverse.prod ∈ unitaryGroup ι ℂ :=
      hlist_prod Us.reverse fun V hV ↦ hUs V (List.mem_reverse.mp hV)
    rw [noisyGateSequence_cons, ih hUs, ← depolarisingChannel_conj_unitary p hprod_mem,
      depolarisingChannel_comp]
    have hconj_eq : Us.reverse.prod * (U * ρ * Uᴴ) * (Us.reverse.prod)ᴴ =
        (U :: Us).reverse.prod * ρ * ((U :: Us).reverse.prod)ᴴ := by
      rw [List.reverse_cons, List.prod_append, List.prod_singleton, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hconj_eq, List.length_cons, pow_succ]
    congr 1
    ring

private lemma traceNorm_of_posSemidef {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    A.traceNorm = A.trace.re := by
  have hH := hA.isHermitian
  rw [hH.traceNorm_eq_sum_abs_eigenvalues]
  have htr : A.trace = ∑ i : ι, (hH.eigenvalues i : ℂ) := by
    have hU_star : (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *
        (hH.eigenvectorUnitary : Matrix ι ι ℂ) = 1 := by
      have h := hH.eigenvectorUnitary.property.1
      rwa [Matrix.star_eq_conjTranspose] at h
    have hspec : A = (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
        diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) *
        (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
      simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_eq_complex_ofReal,
        Function.comp_def, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
    conv_lhs => rw [hspec]
    rw [Matrix.trace_mul_cycle, hU_star, Matrix.one_mul, Matrix.trace_diagonal]
  rw [htr, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.ofReal_re, abs_of_nonneg (hA.eigenvalues_nonneg i)]

/-- Exact trace distance between any pure state `|ψ⟩⟨ψ|` (`‖ψ‖ = 1`) and the maximally mixed state
`I / d`: `D(|ψ⟩⟨ψ|, I / d) = 1 - 1 / d`. -/
theorem traceDistance_pureState_maximallyMixed [Nonempty ι]
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    traceDistance (pureState ψ) (maximallyMixed ι) = 1 - 1 / (Fintype.card ι : ℝ) := by
  set P : Matrix ι ι ℂ := pureState ψ
  set d : ℝ := (Fintype.card ι : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have hd_ge1 : 1 ≤ d := Nat.one_le_cast.mpr Fintype.card_pos
  have hP_dm : IsDensityMatrix P := isDensityMatrix_pureState hψ
  have hP_herm : P.IsHermitian := hP_dm.posSemidef.isHermitian
  have hP_sq : P * P = P := pureState_mul_self_of_norm_eq_one ψ hψ
  have hQ_sq : (1 - P) * (1 - P) = 1 - P := by
    calc
      (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hP_sq]; abel
  have hQ_psd : (1 - P).PosSemidef := by
    have hct : (1 - P)ᴴ * (1 - P) = 1 - P := by
      rw [conjTranspose_sub, conjTranspose_one, hP_herm.eq, hQ_sq]
    rw [← hct]
    exact Matrix.posSemidef_conjTranspose_mul_self (1 - P)
  have hQ_tr : (1 - P).trace.re = d - 1 := by
    rw [Matrix.trace_sub, Matrix.trace_one, hP_dm.trace_eq_one, Complex.sub_re,
      Complex.natCast_re, Complex.one_re]
  have hd_inv : ((1 / d : ℝ) : ℂ) = ((Fintype.card ι : ℂ)⁻¹) := by
    simp only [d, one_div, Complex.ofReal_inv, Complex.ofReal_natCast]
  have hdecomp : P - maximallyMixed ι =
      (((1 - 1 / d : ℝ) : ℂ) • P) + ((-(1 / d : ℝ) : ℂ) • (1 - P)) := by
    rw [maximallyMixed, ← hd_inv, smul_sub]
    have hcoef : ((1 - 1 / d : ℝ) : ℂ) - (-(1 / d : ℝ) : ℂ) = 1 := by
      push_cast; ring
    calc
      P - ((1 / d : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)
        = (1 : ℂ) • P - ((1 / d : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by rw [one_smul]
      _ = (((1 - 1 / d : ℝ) : ℂ) - (-(1 / d : ℝ) : ℂ)) • P -
            ((1 / d : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by rw [hcoef]
      _ = ((1 - 1 / d : ℝ) : ℂ) • P +
            ((-(1 / d : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - (-(1 / d : ℝ) : ℂ) • P) := by
            rw [sub_smul]
            simp only [neg_smul]
            abel
  have hupper : (P - maximallyMixed ι).traceNorm ≤ 2 * (1 - 1 / d) := by
    rw [hdecomp]
    have htri := Matrix.traceNorm_add_le (((1 - 1 / d : ℝ) : ℂ) • P)
      ((-(1 / d : ℝ) : ℂ) • (1 - P))
    rw [Matrix.traceNorm_smul, Matrix.traceNorm_smul, traceNorm_of_posSemidef hP_dm.posSemidef,
      traceNorm_of_posSemidef hQ_psd, hP_dm.trace_eq_one, Complex.one_re, hQ_tr,
      norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at htri
    have h1d : 0 ≤ 1 - 1 / d := by
      have : 1 / d ≤ 1 := div_le_one_of_le₀ hd_ge1 hd_pos.le
      linarith
    rw [abs_of_nonneg h1d, abs_of_nonneg (by positivity)] at htri
    refine htri.trans_eq ?_
    field_simp [hd_pos.ne']
    ring
  have hlower : 2 * (1 - 1 / d) ≤ (P - maximallyMixed ι).traceNorm := by
    let W : Matrix ι ι ℂ := (2 : ℂ) • P - 1
    have hW_herm : Wᴴ = W := by
      simp only [W, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hP_herm.eq]
      norm_num
    have hW_mem : W ∈ unitaryGroup ι ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hW_herm]
      simp only [W]
      calc
        ((2 : ℂ) • P - 1) * ((2 : ℂ) • P - 1)
          = (2 : ℂ) • ((2 : ℂ) • (P * P) - P) - ((2 : ℂ) • P - 1) := by
            simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
              Matrix.mul_one, Matrix.one_mul]
        _ = (4 : ℂ) • (P * P) - (4 : ℂ) • P + 1 := by
            rw [smul_sub, smul_smul]
            have h4 : (2 : ℂ) * 2 = 4 := by norm_num
            have h22 : (2 : ℂ) • P + (2 : ℂ) • P = (4 : ℂ) • P := by
              rw [← add_smul]; norm_num
            rw [h4]
            calc
              (4 : ℂ) • (P * P) - (2 : ℂ) • P - ((2 : ℂ) • P - 1)
                = (4 : ℂ) • (P * P) - ((2 : ℂ) • P + (2 : ℂ) • P) + 1 := by abel
              _ = (4 : ℂ) • (P * P) - (4 : ℂ) • P + 1 := by rw [h22]
        _ = 1 := by rw [hP_sq, sub_self, zero_add]
    obtain ⟨U, _, hU_eq, hU_max⟩ := Matrix.traceNorm_eq_max_re_trace (P - maximallyMixed ι)
    rw [← hU_eq]
    have hge := hU_max W hW_mem
    refine le_trans ?_ hge
    rw [hW_herm]
    have hprod : W * (P - maximallyMixed ι) =
        ((1 - 2 / d : ℝ) : ℂ) • P + ((1 / d : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
      simp only [W, maximallyMixed, ← hd_inv, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
        hP_sq, Matrix.mul_one, Matrix.one_mul, smul_sub, smul_smul]
      have hP_comb : (2 : ℂ) • P - P - (((1 / d : ℝ) : ℂ) * 2) • P =
          ((1 - 2 / d : ℝ) : ℂ) • P := by
        have h1 : P = (1 : ℂ) • P := (one_smul ℂ P).symm
        conv_lhs => left; right; rw [h1]
        rw [← sub_smul, ← sub_smul]
        congr 1
        push_cast
        ring
      calc
        (2 : ℂ) • P - P - ((((1 / d : ℝ) : ℂ) * 2) • P - ((1 / d : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))
          = ((2 : ℂ) • P - P - (((1 / d : ℝ) : ℂ) * 2) • P) +
              ((1 / d : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by abel
        _ = ((1 - 2 / d : ℝ) : ℂ) • P + ((1 / d : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
            rw [hP_comb]
    rw [hprod, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hP_dm.trace_eq_one,
      Matrix.trace_one, smul_eq_mul, smul_eq_mul, mul_one, Complex.add_re, Complex.ofReal_re]
    have htr2 : (((1 / d : ℝ) : ℂ) * (Fintype.card ι : ℂ)).re = 1 := by
      have : ((1 / d : ℝ) : ℂ) * (Fintype.card ι : ℂ) = 1 := by
        simp only [d, one_div]
        push_cast
        exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      rw [this, Complex.one_re]
    rw [htr2]
    ring_nf
    exact le_rfl
  change (P - maximallyMixed ι).traceNorm / 2 = 1 - 1 / d
  linarith

/-- Upper bound on the noisy trace distance after `N` gates with per-gate depolarising rate
`p ∈ [0, 1]` (`main.tex:324-342`). -/
theorem traceDistance_noisy_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (N : ℕ)
    (ρ_exact ρ_approx : Matrix ι ι ℂ) :
    traceDistance ρ_exact (depolarisingChannel (1 - (1 - p) ^ N) ρ_approx) ≤
      (1 - p) ^ N * traceDistance ρ_exact ρ_approx +
        (1 - (1 - p) ^ N) * traceDistance ρ_exact (maximallyMixed ι) := by
  have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have h1p1 : 1 - p ≤ 1 := by linarith
  have hpow0 : 0 ≤ (1 - p) ^ N := pow_nonneg h1p0 N
  have hpow1 : (1 - p) ^ N ≤ 1 := pow_le_one₀ h1p0 h1p1
  have hdiff : ρ_exact - depolarisingChannel (1 - (1 - p) ^ N) ρ_approx =
      (((1 - p) ^ N : ℝ) : ℂ) • (ρ_exact - ρ_approx) +
        ((1 - (1 - p) ^ N : ℝ) : ℂ) • (ρ_exact - maximallyMixed ι) := by
    simp only [depolarisingChannel, sub_sub_cancel, smul_sub]
    have h1 : (((1 - p) ^ N : ℝ) : ℂ) • ρ_exact + ((1 - (1 - p) ^ N : ℝ) : ℂ) • ρ_exact =
        ρ_exact := by
      rw [← add_smul]
      have hc : (((1 - p) ^ N : ℝ) : ℂ) + ((1 - (1 - p) ^ N : ℝ) : ℂ) = 1 := by
        push_cast; ring
      rw [hc, one_smul]
    calc
      ρ_exact - ((((1 - p) ^ N : ℝ) : ℂ) • ρ_approx +
          ((1 - (1 - p) ^ N : ℝ) : ℂ) • maximallyMixed ι)
        = ((((1 - p) ^ N : ℝ) : ℂ) • ρ_exact + ((1 - (1 - p) ^ N : ℝ) : ℂ) • ρ_exact) -
            ((((1 - p) ^ N : ℝ) : ℂ) • ρ_approx +
              ((1 - (1 - p) ^ N : ℝ) : ℂ) • maximallyMixed ι) := by rw [h1]
      _ = (((1 - p) ^ N : ℝ) : ℂ) • ρ_exact - (((1 - p) ^ N : ℝ) : ℂ) • ρ_approx +
            (((1 - (1 - p) ^ N : ℝ) : ℂ) • ρ_exact -
              ((1 - (1 - p) ^ N : ℝ) : ℂ) • maximallyMixed ι) := by abel
  change (ρ_exact - depolarisingChannel (1 - (1 - p) ^ N) ρ_approx).traceNorm / 2 ≤
    (1 - p) ^ N * ((ρ_exact - ρ_approx).traceNorm / 2) +
      (1 - (1 - p) ^ N) * ((ρ_exact - maximallyMixed ι).traceNorm / 2)
  rw [hdiff]
  have htri := Matrix.traceNorm_add_le
    ((((1 - p) ^ N : ℝ) : ℂ) • (ρ_exact - ρ_approx))
    (((1 - (1 - p) ^ N : ℝ) : ℂ) • (ρ_exact - maximallyMixed ι))
  rw [Matrix.traceNorm_smul, Matrix.traceNorm_smul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpow0,
    abs_of_nonneg (sub_nonneg.mpr hpow1)] at htri
  linarith

/-- Lower bound on the noisy trace distance after `N` gates with per-gate depolarising rate
`p ∈ [0, 1]` (`main.tex:324-342`). -/
theorem traceDistance_noisy_ge {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (N : ℕ)
    (ρ_exact ρ_approx : Matrix ι ι ℂ) :
    (1 - (1 - p) ^ N) * traceDistance ρ_exact (maximallyMixed ι) -
        (1 - p) ^ N * traceDistance ρ_exact ρ_approx ≤
      traceDistance ρ_exact (depolarisingChannel (1 - (1 - p) ^ N) ρ_approx) := by
  have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have h1p1 : 1 - p ≤ 1 := by linarith
  have hpow0 : 0 ≤ (1 - p) ^ N := pow_nonneg h1p0 N
  have hpow1 : (1 - p) ^ N ≤ 1 := pow_le_one₀ h1p0 h1p1
  have htri := traceDistance_triangle ρ_exact
    (depolarisingChannel (1 - (1 - p) ^ N) ρ_approx)
    (depolarisingChannel (1 - (1 - p) ^ N) ρ_exact)
  have hcon := depolarisingChannel_traceDistance (p := 1 - (1 - p) ^ N) (by linarith)
    ρ_approx ρ_exact
  dsimp only [traceDistance] at hcon
  rw [sub_sub_cancel, traceDistance_comm ρ_approx ρ_exact] at hcon
  have hexact : traceDistance ρ_exact (depolarisingChannel (1 - (1 - p) ^ N) ρ_exact) =
      (1 - (1 - p) ^ N) * traceDistance ρ_exact (maximallyMixed ι) := by
    change (ρ_exact - depolarisingChannel (1 - (1 - p) ^ N) ρ_exact).traceNorm / 2 =
      (1 - (1 - p) ^ N) * ((ρ_exact - maximallyMixed ι).traceNorm / 2)
    have hdiff : ρ_exact - depolarisingChannel (1 - (1 - p) ^ N) ρ_exact =
        ((1 - (1 - p) ^ N : ℝ) : ℂ) • (ρ_exact - maximallyMixed ι) := by
      simp only [depolarisingChannel, sub_sub_cancel, smul_sub]
      have h1 : (1 : ℂ) • ρ_exact - (((1 - p) ^ N : ℝ) : ℂ) • ρ_exact =
          ((1 - (1 - p) ^ N : ℝ) : ℂ) • ρ_exact := by
        rw [← sub_smul]; congr 1; push_cast; ring
      calc
        ρ_exact - ((((1 - p) ^ N : ℝ) : ℂ) • ρ_exact +
            ((1 - (1 - p) ^ N : ℝ) : ℂ) • maximallyMixed ι)
          = (1 : ℂ) • ρ_exact - (((1 - p) ^ N : ℝ) : ℂ) • ρ_exact -
              ((1 - (1 - p) ^ N : ℝ) : ℂ) • maximallyMixed ι := by rw [one_smul]; abel
        _ = ((1 - (1 - p) ^ N : ℝ) : ℂ) • ρ_exact -
              ((1 - (1 - p) ^ N : ℝ) : ℂ) • maximallyMixed ι := by rw [h1]
    rw [hdiff, Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hpow1)]
    ring
  have hsym : traceDistance (depolarisingChannel (1 - (1 - p) ^ N) ρ_approx)
      (depolarisingChannel (1 - (1 - p) ^ N) ρ_exact) =
      (1 - p) ^ N * traceDistance ρ_exact ρ_approx := hcon
  linarith

/-- Exact depolarising noise floor for an ideal pure state `|ψ⟩⟨ψ|` (`‖ψ‖ = 1`) after `N` noisy
gates: `D(|ψ⟩⟨ψ|, E_{1-(1-p)^N}(|ψ⟩⟨ψ|)) = (1 - (1 - p)^N) (1 - 1 / d)`. -/
theorem traceDistance_noisy_exact_pure [Nonempty ι] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (N : ℕ)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    traceDistance (pureState ψ) (depolarisingChannel (1 - (1 - p) ^ N) (pureState ψ)) =
      (1 - (1 - p) ^ N) * (1 - 1 / (Fintype.card ι : ℝ)) := by
  have hup := traceDistance_noisy_le hp0 hp1 N (pureState ψ) (pureState ψ)
  have hlo := traceDistance_noisy_ge hp0 hp1 N (pureState ψ) (pureState ψ)
  rw [traceDistance_pureState_maximallyMixed hψ] at hup hlo
  dsimp only [traceDistance] at hup hlo ⊢
  rw [traceDistance_self] at hup hlo
  linarith

/-- Low-noise crossover regime (`main.tex:325`, `339-342`): whenever decomposition 2 has strictly
smaller ideal trace distance than decomposition 1 (`D(ρ_exact, ρ₂) < D(ρ_exact, ρ₁)`), there
exists a threshold `p₀ > 0` such that for all depolarising probabilities `p ∈ [0, p₀)`,
decomposition 2 still achieves strictly smaller noisy trace distance than decomposition 1
regardless of its longer gate count `N₂`. -/
theorem noise_crossover_low_noise (N₁ N₂ : ℕ) (ρ_exact ρ₁ ρ₂ : Matrix ι ι ℂ)
    (hlt : traceDistance ρ_exact ρ₂ < traceDistance ρ_exact ρ₁) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ p₀ ≤ 1 ∧ ∀ p : ℝ, 0 ≤ p → p < p₀ →
      traceDistance ρ_exact (depolarisingChannel (1 - (1 - p) ^ N₂) ρ₂) <
        traceDistance ρ_exact (depolarisingChannel (1 - (1 - p) ^ N₁) ρ₁) := by
  let f : ℝ → ℝ := fun p ↦
    traceDistance ρ_exact (depolarisingChannel (1 - (1 - p) ^ N₁) ρ₁) -
      traceDistance ρ_exact (depolarisingChannel (1 - (1 - p) ^ N₂) ρ₂)
  have hf0 : 0 < f 0 := by
    simp only [f, sub_zero, one_pow, sub_self, depolarisingChannel, Complex.ofReal_one, one_smul,
      Complex.ofReal_zero, zero_smul, add_zero]
    linarith
  have hcont_dep : ∀ (N : ℕ) (ρ : Matrix ι ι ℂ),
      Continuous (fun p : ℝ ↦ traceDistance ρ_exact (depolarisingChannel (1 - (1 - p) ^ N) ρ)) := by
    intro N ρ
    rw [Metric.continuous_iff]
    intro p ε hε
    have hpoly : Continuous (fun q : ℝ ↦ (1 - q) ^ N) :=
      (continuous_const.sub continuous_id).pow N
    have hC : 0 ≤ traceDistance ρ (maximallyMixed ι) := traceDistance_nonneg _ _
    obtain ⟨δ, hδ, hδ_bound⟩ := Metric.continuous_iff.mp hpoly p
      (ε / (2 * (traceDistance ρ (maximallyMixed ι) + 1))) (by positivity)
    refine ⟨δ, hδ, fun q hq ↦ ?_⟩
    have hdiff_mat :
        depolarisingChannel (1 - (1 - q) ^ N) ρ - depolarisingChannel (1 - (1 - p) ^ N) ρ =
          ((((1 - q) ^ N - (1 - p) ^ N : ℝ) : ℂ)) • (ρ - maximallyMixed ι) := by
      simp only [depolarisingChannel, sub_sub_cancel, smul_sub]
      have hc1 : ((((1 - q) ^ N : ℝ) : ℂ) - (((1 - p) ^ N : ℝ) : ℂ)) • ρ =
          ((((1 - q) ^ N - (1 - p) ^ N : ℝ) : ℂ)) • ρ := by push_cast; rfl
      have hc2 : (((1 - (1 - q) ^ N : ℝ) : ℂ) - ((1 - (1 - p) ^ N : ℝ) : ℂ)) • maximallyMixed ι =
          -((((1 - q) ^ N - (1 - p) ^ N : ℝ) : ℂ) • maximallyMixed ι) := by
        rw [← neg_smul]
        congr 1
        push_cast
        ring
      calc
        (((1 - q) ^ N : ℝ) : ℂ) • ρ + ((1 - (1 - q) ^ N : ℝ) : ℂ) • maximallyMixed ι -
            ((((1 - p) ^ N : ℝ) : ℂ) • ρ + ((1 - (1 - p) ^ N : ℝ) : ℂ) • maximallyMixed ι)
          = ((((1 - q) ^ N : ℝ) : ℂ) - (((1 - p) ^ N : ℝ) : ℂ)) • ρ +
              (((1 - (1 - q) ^ N : ℝ) : ℂ) - ((1 - (1 - p) ^ N : ℝ) : ℂ)) • maximallyMixed ι := by
            rw [sub_smul, sub_smul]; abel
        _ = ((((1 - q) ^ N - (1 - p) ^ N : ℝ) : ℂ)) • ρ -
              ((((1 - q) ^ N - (1 - p) ^ N : ℝ) : ℂ)) • maximallyMixed ι := by
            rw [hc1, hc2]; abel
    have htd_diff :
        |traceDistance ρ_exact (depolarisingChannel (1 - (1 - q) ^ N) ρ) -
          traceDistance ρ_exact (depolarisingChannel (1 - (1 - p) ^ N) ρ)| ≤
        |(1 - q) ^ N - (1 - p) ^ N| * traceDistance ρ (maximallyMixed ι) := by
      have h1 := traceDistance_triangle ρ_exact (depolarisingChannel (1 - (1 - p) ^ N) ρ)
        (depolarisingChannel (1 - (1 - q) ^ N) ρ)
      have h2 := traceDistance_triangle ρ_exact (depolarisingChannel (1 - (1 - q) ^ N) ρ)
        (depolarisingChannel (1 - (1 - p) ^ N) ρ)
      have hcomm := traceDistance_comm (depolarisingChannel (1 - (1 - p) ^ N) ρ)
        (depolarisingChannel (1 - (1 - q) ^ N) ρ)
      have hbd : traceDistance (depolarisingChannel (1 - (1 - q) ^ N) ρ)
          (depolarisingChannel (1 - (1 - p) ^ N) ρ) =
          |(1 - q) ^ N - (1 - p) ^ N| * traceDistance ρ (maximallyMixed ι) := by
        change (depolarisingChannel (1 - (1 - q) ^ N) ρ -
            depolarisingChannel (1 - (1 - p) ^ N) ρ).traceNorm / 2 =
          |(1 - q) ^ N - (1 - p) ^ N| * ((ρ - maximallyMixed ι).traceNorm / 2)
        rw [hdiff_mat, Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs]
        ring
      rw [abs_le]
      constructor <;> linarith
    have hstep := hδ_bound q hq
    rw [Real.dist_eq] at hstep ⊢
    calc
      _ ≤ |(1 - q) ^ N - (1 - p) ^ N| * traceDistance ρ (maximallyMixed ι) := htd_diff
      _ ≤ (ε / (2 * (traceDistance ρ (maximallyMixed ι) + 1))) *
            traceDistance ρ (maximallyMixed ι) :=
          mul_le_mul_of_nonneg_right hstep.le hC
      _ < (ε / (2 * (traceDistance ρ (maximallyMixed ι) + 1))) *
            (traceDistance ρ (maximallyMixed ι) + 1) := by
          exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = ε / 2 := by
          have hne : traceDistance ρ (maximallyMixed ι) + 1 ≠ 0 := by positivity
          field_simp [hne]
      _ < ε := by linarith
  have hf_cont : Continuous f := (hcont_dep N₁ ρ₁).sub (hcont_dep N₂ ρ₂)
  obtain ⟨δ, hδ, hδ_pos⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt (f 0 / 2) (by linarith)
  refine ⟨min δ 1, lt_min hδ zero_lt_one, min_le_right _ _, fun p hp0 hp_lt ↦ ?_⟩
  have hdist : dist p 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hp0]
    exact hp_lt.trans_le (min_le_left _ _)
  have hfp := hδ_pos hdist
  rw [Real.dist_eq, abs_lt] at hfp
  have hpos : 0 < f p := by linarith
  simp only [f] at hpos
  linarith

/-- High-noise crossover regime (`main.tex:325`, `338-341`): on a Hilbert space of dimension
`d ≥ 2` with pure target state `|ψ⟩⟨ψ|` (`‖ψ‖ = 1`), if decomposition 1 has strictly fewer gates
than decomposition 2 (`N₁ < N₂`) and its ideal error satisfies `D(|ψ⟩⟨ψ|, ρ₁) < 1 - 1 / d`, then
there exists a threshold `p₁ < 1` such that for all depolarising probabilities `p ∈ (p₁, 1)`, the
shorter decomposition 1 strictly outperforms the longer decomposition 2. -/
theorem noise_crossover_high_noise [Nonempty ι] {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    {N₁ N₂ : ℕ} (hN : N₁ < N₂) (ρ₁ ρ₂ : Matrix ι ι ℂ)
    (hε₁ : traceDistance (pureState ψ) ρ₁ < 1 - 1 / (Fintype.card ι : ℝ)) :
    ∃ p₁ : ℝ, 0 ≤ p₁ ∧ p₁ < 1 ∧ ∀ p : ℝ, p₁ < p → p < 1 →
      traceDistance (pureState ψ) (depolarisingChannel (1 - (1 - p) ^ N₁) ρ₁) <
        traceDistance (pureState ψ) (depolarisingChannel (1 - (1 - p) ^ N₂) ρ₂) := by
  set D₀ : ℝ := 1 - 1 / (Fintype.card ι : ℝ)
  set ε₁ : ℝ := traceDistance (pureState ψ) ρ₁
  set ε₂ : ℝ := traceDistance (pureState ψ) ρ₂
  have hε₂_nn : 0 ≤ ε₂ := traceDistance_nonneg _ _
  have hgap : 0 < D₀ - ε₁ := sub_pos.mpr hε₁
  have hden_pos : 0 < D₀ + ε₂ := by
    have hε₁_nn : 0 ≤ ε₁ := traceDistance_nonneg _ _
    linarith
  let x₀ : ℝ := min (1 / 2) ((D₀ - ε₁) / (2 * (D₀ + ε₂)))
  have hx₀_pos : 0 < x₀ := lt_min (by norm_num) (by positivity)
  have hx₀_lt1 : x₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨1 - x₀, by linarith, by linarith, fun p hp_gt hp_lt ↦ ?_⟩
  have hp0 : 0 ≤ p := by linarith
  have hp1 : p ≤ 1 := hp_lt.le
  set x : ℝ := 1 - p
  have hx_pos : 0 < x := sub_pos.mpr hp_lt
  have hx_lt_x₀ : x < x₀ := by linarith
  have hx_lt1 : x < 1 := hx_lt_x₀.trans hx₀_lt1
  have hpow_le : x ^ (N₂ - N₁) ≤ x := by
    have hge1 : 1 ≤ N₂ - N₁ := by omega
    calc
      x ^ (N₂ - N₁) ≤ x ^ 1 := pow_le_pow_of_le_one hx_pos.le hx_lt1.le hge1
      _ = x := pow_one x
  have hratio : x ^ (N₂ - N₁) * (D₀ + ε₂) < D₀ - ε₁ := by
    calc
      x ^ (N₂ - N₁) * (D₀ + ε₂) ≤ x * (D₀ + ε₂) :=
        mul_le_mul_of_nonneg_right hpow_le hden_pos.le
      _ < x₀ * (D₀ + ε₂) := mul_lt_mul_of_pos_right hx_lt_x₀ hden_pos
      _ ≤ ((D₀ - ε₁) / (2 * (D₀ + ε₂))) * (D₀ + ε₂) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hden_pos.le
      _ = (D₀ - ε₁) / 2 := by field_simp [hden_pos.ne']
      _ < D₀ - ε₁ := by linarith
  have hpow_mul : x ^ N₁ * x ^ (N₂ - N₁) = x ^ N₂ := by
    rw [← pow_add, Nat.add_sub_of_le hN.le]
  have hstrict : x ^ N₁ * ε₁ + (1 - x ^ N₁) * D₀ < (1 - x ^ N₂) * D₀ - x ^ N₂ * ε₂ := by
    have hpos_pow : 0 < x ^ N₁ := pow_pos hx_pos N₁
    have hmul := mul_lt_mul_of_pos_left hratio hpos_pow
    have heqL : x ^ N₁ * (x ^ (N₂ - N₁) * (D₀ + ε₂)) = x ^ N₂ * (D₀ + ε₂) := by
      rw [← mul_assoc, hpow_mul]
    rw [heqL] at hmul
    linarith
  have hup := traceDistance_noisy_le hp0 hp1 N₁ (pureState ψ) ρ₁
  have hlo := traceDistance_noisy_ge hp0 hp1 N₂ (pureState ψ) ρ₂
  rw [traceDistance_pureState_maximallyMixed hψ] at hup hlo
  exact hup.trans_lt (hstrict.trans_le hlo)

/-- Concrete non-degenerate 2-qubit joint witness showing that both the low-noise (accuracy-
dominated) and high-noise (gate-count-dominated) crossover regimes occur simultaneously for the
same pure target state `|00⟩⟨00|` and two distinct valid density matrices approximating it with
3-term minimal (`N₁ = 5`) and maximal (`N₂ = 7`) gate counts. -/
theorem noise_crossover_two_qubit_witness :
    ∃ (ρ₁ ρ₂ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) (p₀ p₁ : ℝ),
      IsDensityMatrix ρ₁ ∧ IsDensityMatrix ρ₂ ∧
      0 < p₀ ∧ p₀ ≤ 1 ∧ 0 ≤ p₁ ∧ p₁ < 1 ∧
      (∀ p : ℝ, 0 ≤ p → p < p₀ →
        traceDistance (allZeroState 2) (depolarisingChannel (1 - (1 - p) ^ 7) ρ₂) <
          traceDistance (allZeroState 2) (depolarisingChannel (1 - (1 - p) ^ 5) ρ₁)) ∧
      (∀ p : ℝ, p₁ < p → p < 1 →
        traceDistance (allZeroState 2) (depolarisingChannel (1 - (1 - p) ^ 5) ρ₁) <
          traceDistance (allZeroState 2) (depolarisingChannel (1 - (1 - p) ^ 7) ρ₂)) := by
  let ρ₁ := depolarisingChannel (1 / 2) (allZeroState 2)
  let ρ₂ := depolarisingChannel (1 / 4) (allZeroState 2)
  have hρ₁ : IsDensityMatrix ρ₁ :=
    depolarisingChannel_isDensityMatrix (by norm_num) (by norm_num) (allZeroState_isDensityMatrix 2)
  have hρ₂ : IsDensityMatrix ρ₂ :=
    depolarisingChannel_isDensityMatrix (by norm_num) (by norm_num) (allZeroState_isDensityMatrix 2)
  have hcard : (Fintype.card (Fin 2 → Bool) : ℝ) = 4 := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num
  have hd1 : traceDistance (allZeroState 2) ρ₁ = 3 / 8 := by
    have h := traceDistance_noisy_exact_pure (ι := Fin 2 → Bool) (p := 1 / 2)
      (by norm_num) (by norm_num) 1 (norm_allZeroKet 2)
    have hp : (1 : ℝ) - (1 - 1 / 2 : ℝ) ^ 1 = 1 / 2 := by norm_num
    rw [hp, hcard] at h
    change traceDistance (pureState (allZeroKet 2)) (depolarisingChannel (1 / 2)
      (pureState (allZeroKet 2))) = 3 / 8
    linarith
  have hd2 : traceDistance (allZeroState 2) ρ₂ = 3 / 16 := by
    have h := traceDistance_noisy_exact_pure (ι := Fin 2 → Bool) (p := 1 / 4)
      (by norm_num) (by norm_num) 1 (norm_allZeroKet 2)
    have hp : (1 : ℝ) - (1 - 1 / 4 : ℝ) ^ 1 = 1 / 4 := by norm_num
    rw [hp, hcard] at h
    change traceDistance (pureState (allZeroKet 2)) (depolarisingChannel (1 / 4)
      (pureState (allZeroKet 2))) = 3 / 16
    linarith
  obtain ⟨p₀, hp₀_pos, hp₀_le, hlow⟩ := noise_crossover_low_noise 5 7 (allZeroState 2) ρ₁ ρ₂
    (by linarith)
  have hlt_floor : traceDistance (pureState (allZeroKet 2)) ρ₁ <
      1 - 1 / (Fintype.card (Fin 2 → Bool) : ℝ) := by
    rw [hcard]
    change traceDistance (allZeroState 2) ρ₁ < 1 - 1 / 4
    linarith
  obtain ⟨p₁, hp₁_nn, hp₁_lt, hhigh⟩ := noise_crossover_high_noise (norm_allZeroKet 2)
    (show 5 < 7 by omega) ρ₁ ρ₂ hlt_floor
  exact ⟨ρ₁, ρ₂, p₀, p₁, hρ₁, hρ₂, hp₀_pos, hp₀_le, hp₁_nn, hp₁_lt, hlow, hhigh⟩

end DepolarisingNoise

end Papers.arxiv_2505_04240
