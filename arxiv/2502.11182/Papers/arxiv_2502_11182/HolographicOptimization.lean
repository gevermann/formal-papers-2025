module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingchao Li, Mohammed El-Hajjar, Chao Xu,
   Jiancheng An, Chau Yuen, Lajos Hanzo, "Stacked Intelligent Metasurface-Based Transceiver
   Design for Near-Field Wideband Systems", arXiv:2502.11182 (v1),
   https://arxiv.org/abs/2502.11182. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2502_11182.ChannelStatistics

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SIM Phase Shift Optimization for Holographic Beamforming (Section III.A)

Formalization of Section III.A (*"SIM Phase Shift Optimization for Holographic Beamformer"*,
eqs. (20)–(23) and Algorithm 1) of Qingchao Li, Mohammed El-Hajjar, Chao Xu, Jiancheng An,
Chau Yuen, and Lajos Hanzo, *"Stacked Intelligent Metasurface-Based Transceiver Design for
Near-Field Wideband Systems"* (`arXiv:2502.11182v1`).

## Main declarations

* `Papers.arxiv_2502_11182.sumPathGain`, `Papers.arxiv_2502_11182.sumPathGain_nonneg`,
  `Papers.arxiv_2502_11182.sumPathGain_detBasebandChannelVec_eq`,
  `Papers.arxiv_2502_11182.sumPathGain_detBasebandChannelVec_eq_vecMul`: sum-path-gain objective
  $\sum_{u=1}^U \|\overline{\mathbf{h}}_u^{(\mathrm{c})\mathrm{H}}\|^2$ of problems
  $\mathcal{P}\mathrm{2a}/\mathcal{P}\mathrm{2b}$ (eqs. (20)–(21)).
* `Papers.arxiv_2502_11182.isUnitModulusDiag`,
  `Papers.arxiv_2502_11182.isUnitModulusDiag_phaseShiftMatrix`,
  `Papers.arxiv_2502_11182.norm_diag_of_isUnitModulusDiag`,
  `Papers.arxiv_2502_11182.eq_phaseShiftMatrix_arg_of_isUnitModulusDiag`,
  `Papers.arxiv_2502_11182.exists_phaseShiftMatrix_of_isUnitModulusDiag`: unit-modulus diagonal
  feasibility $\overline{\mathbf{\Theta}}^{(l)} \overline{\mathbf{\Theta}}^{(l)\mathrm{H}} =
  \mathbf{I}_N$ and phase parameterization.
* `Papers.arxiv_2502_11182.lowerPrefixChannel`, `Papers.arxiv_2502_11182.upperSuffixBeamformer`,
  `Papers.arxiv_2502_11182.holographicBeamformer_layer_split`,
  `Papers.arxiv_2502_11182.alg1LeftVec`, `Papers.arxiv_2502_11182.alg1RightVec`,
  `Papers.arxiv_2502_11182.detBasebandChannelVec_dot_eq_layer_split`,
  `Papers.arxiv_2502_11182.detBasebandChannelVec_norm_sq_eq_layer_split`,
  `Papers.arxiv_2502_11182.sumPathGain_detBasebandChannelVec_eq_layer_split`: layer-$l$ cascade
  factorization isolating $\overline{\mathbf{\Theta}}^{(l)}$ (Algorithm 1 lines 4–16, eq. (22)).
* `Papers.arxiv_2502_11182.alg1ZMatrix`, `Papers.arxiv_2502_11182.alg1ZMatrix_mulVec_apply`,
  `Papers.arxiv_2502_11182.prob3a_eq_prob3b`,
  `Papers.arxiv_2502_11182.posSemidef_alg1ZMatrix_gram`: equivalence between sub-problems
  $\mathcal{P}\mathrm{3a}$ (eq. (22)) and $\mathcal{P}\mathrm{3b}$ (eq. (23)) via
  $\mathbf{Z}_{\mathrm{c}}^{(l)}$ and positive semidefiniteness of
  $\mathbf{Z}_{\mathrm{c}}^{(l)\mathrm{H}} \mathbf{Z}_{\mathrm{c}}^{(l)}$.
* `Papers.arxiv_2502_11182.unitModulusPhase`,
  `Papers.arxiv_2502_11182.singleUser_unitModulus_sq_le`,
  `Papers.arxiv_2502_11182.singleUser_phaseAlign_optimal`,
  `Papers.arxiv_2502_11182.singleUser_phaseAlign_mono`,
  `Papers.arxiv_2502_11182.singleUser_prob3a_mono`,
  `Papers.arxiv_2502_11182.sumPathGain_le_bound`,
  `Papers.arxiv_2502_11182.tendsto_of_monotone_of_bddAbove`,
  `Papers.arxiv_2502_11182.alg1GuardedStep`,
  `Papers.arxiv_2502_11182.sumPathGain_step_guarded_mono`,
  `Papers.arxiv_2502_11182.alg1SingleUserLayerUpdate`,
  `Papers.arxiv_2502_11182.alg1SingleUserSweep`,
  `Papers.arxiv_2502_11182.isUnitModulusDiag_alg1SingleUserLayerUpdate`,
  `Papers.arxiv_2502_11182.sumPathGain_alg1SingleUserLayerUpdate_mono`,
  `Papers.arxiv_2502_11182.sumPathGain_alg1SingleUserSweep_mono`,
  `Papers.arxiv_2502_11182.tendsto_sumPathGain_alg1SingleUserSweep`,
  `Papers.arxiv_2502_11182.rayleigh_le_maxEigenvalue`,
  `Papers.arxiv_2502_11182.counterexample_multiuser_rank1_nonmono`: single-user ($U = 1$)
  coherent phase alignment optimality and monotonicity, uniform upper bound on `sumPathGain`,
  monotone convergence of guarded Algorithm 1 and unconditional single-user Algorithm 1 sweeps,
  Hermitian Rayleigh quotient bound via `Matrix.IsHermitian.eigenvalues`, and an explicit
  multi-user ($U = 2, N = 3$) counterexample showing that entrywise phase projection of a
  principal eigenvector of $\mathbf{Z}^{\mathrm{H}}\mathbf{Z}$ can strictly decrease
  $\|\mathbf{Z}\boldsymbol{\theta}\|^2$ without an objective guard.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators ComplexOrder Matrix

namespace Papers.arxiv_2502_11182

/-! ### Sum-Path-Gain Objective (Eqs. (20)–(21)) -/

section SumPathGain

/-- Sum-path-gain objective $\sum_{u=1}^{U} \|\overline{\mathbf{h}}_u^{(\mathrm{c})\mathrm{H}}\|^2
= \sum_{u=1}^{U} \sum_{m=1}^{M} |[\overline{\mathbf{h}}_u^{(\mathrm{c})}]_m|^2$ of problems
$\mathcal{P}\mathrm{2a}$ and $\mathcal{P}\mathrm{2b}$ (eqs. (20)–(21)). -/
noncomputable def sumPathGain {U M : ℕ} (h : Fin U → Fin M → ℂ) : ℝ :=
  ∑ u : Fin U, ∑ m : Fin M, ‖h u m‖ ^ 2

lemma sumPathGain_def {U M : ℕ} (h : Fin U → Fin M → ℂ) :
    sumPathGain h = ∑ u : Fin U, ∑ m : Fin M, ‖h u m‖ ^ 2 := rfl

/-- Nonnegativity of the sum-path-gain objective `sumPathGain`. -/
theorem sumPathGain_nonneg {U M : ℕ} (h : Fin U → Fin M → ℂ) : 0 ≤ sumPathGain h :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Exact scaling identity relating the deterministic mean baseband sum-path-gain to the
unscaled baseband channel vectors $\overline{\mathbf{A}}^{(\mathrm{c})\mathrm{H}}
\mathbf{g}_u^{(\mathrm{c})}$. -/
theorem sumPathGain_detBasebandChannelVec_eq {U L N M : ℕ} (ξ : ℝ)
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin U → Fin N → ℂ) :
    sumPathGain (fun u ↦ detBasebandChannelVec ξ F0 F ΘBar (g u)) =
      ξ ^ (2 * (L + 1)) * sumPathGain (fun u ↦ basebandChannelVec F0 F ΘBar (g u)) := by
  simp only [sumPathGain_def, detBasebandChannelVec_apply, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, ← pow_mul, Nat.mul_comm (L + 1) 2,
    ← Finset.mul_sum]

/-- Row-vector form of `sumPathGain_detBasebandChannelVec_eq` matching eqs. (20)–(21):
$\sum_{u=1}^U \|\overline{\mathbf{h}}_u^{(\mathrm{c})\mathrm{H}}\|^2 =
\xi^{2(L+1)} \sum_{u=1}^U \|\mathbf{g}_u^{(\mathrm{c})\mathrm{H}}
\overline{\mathbf{A}}^{(\mathrm{c})}\|^2$. -/
theorem sumPathGain_detBasebandChannelVec_eq_vecMul {U L N M : ℕ} (ξ : ℝ)
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin U → Fin N → ℂ) :
    sumPathGain (fun u ↦ detBasebandChannelVec ξ F0 F ΘBar (g u)) =
      ξ ^ (2 * (L + 1)) *
        ∑ u : Fin U, ∑ m : Fin M,
          ‖((star (g u)) ᵥ* holographicBeamformer F0 F ΘBar) m‖ ^ 2 := by
  rw [sumPathGain_detBasebandChannelVec_eq, sumPathGain_def]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← star_basebandChannelVec_eq_vecMul, Pi.star_apply, norm_star]

end SumPathGain

/-! ### Unit-Modulus Diagonal Phase-Shift Feasibility -/

section UnitModulusDiagonal

/-- Feasibility predicate for a diagonal SIM phase-shift matrix
$\overline{\mathbf{\Theta}}^{(l)} \in \mathbb{C}^{N \times N}$: off-diagonal entries vanish
and $\overline{\mathbf{\Theta}}^{(l)} \overline{\mathbf{\Theta}}^{(l)\mathrm{H}} = \mathbf{I}_N$
(eqs. (20)–(22)). -/
def isUnitModulusDiag {N : ℕ} (Θ : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  (∀ i j, i ≠ j → Θ i j = 0) ∧ Θ * Θᴴ = 1

lemma isUnitModulusDiag_def {N : ℕ} (Θ : Matrix (Fin N) (Fin N) ℂ) :
    isUnitModulusDiag Θ ↔ (∀ i j, i ≠ j → Θ i j = 0) ∧ Θ * Θᴴ = 1 := Iff.rfl

/-- Every real phase-shift matrix `phaseShiftMatrix θ` is unit-modulus diagonal. -/
theorem isUnitModulusDiag_phaseShiftMatrix {N : ℕ} (θ : Fin N → ℝ) :
    isUnitModulusDiag (phaseShiftMatrix θ) :=
  ⟨fun _ _ h ↦ phaseShiftMatrix_apply_ne θ h, phaseShiftMatrix_mul_conjTranspose θ⟩

/-- Every diagonal entry of a unit-modulus diagonal matrix has complex modulus `1`. -/
theorem norm_diag_of_isUnitModulusDiag {N : ℕ} {Θ : Matrix (Fin N) (Fin N) ℂ}
    (hΘ : isUnitModulusDiag Θ) (n : Fin N) : ‖Θ n n‖ = 1 := by
  have h1 : (Θ * Θᴴ) n n = 1 := by rw [hΘ.2, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at h1
  have hsum : ∑ j : Fin N, Θ n j * Θᴴ j n = Θ n n * star (Θ n n) := by
    refine Finset.sum_eq_single n ?_ ?_
    · intro j _ hjn
      rw [hΘ.1 n j hjn.symm, zero_mul]
    · intro hn
      exact absurd (Finset.mem_univ n) hn
  rw [hsum, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
  have hre : ‖Θ n n‖ ^ 2 = 1 := by
    have := congrArg Complex.re h1
    rw [Complex.ofReal_re, Complex.one_re] at this
    exact this
  nlinarith [norm_nonneg (Θ n n)]

/-- Explicit parameterization of any unit-modulus diagonal matrix via `Complex.arg` of its
diagonal entries. -/
theorem eq_phaseShiftMatrix_arg_of_isUnitModulusDiag {N : ℕ} {Θ : Matrix (Fin N) (Fin N) ℂ}
    (hΘ : isUnitModulusDiag Θ) :
    Θ = phaseShiftMatrix (fun n ↦ Complex.arg (Θ n n)) := by
  ext i j
  by_cases h : i = j
  · subst h
    have hnorm := norm_diag_of_isUnitModulusDiag hΘ i
    have hpol := Complex.norm_mul_exp_arg_mul_I (Θ i i)
    rw [hnorm, Complex.ofReal_one, one_mul, mul_comm] at hpol
    rw [phaseShiftMatrix_apply_same]
    exact hpol.symm
  · rw [hΘ.1 i j h, phaseShiftMatrix_apply_ne _ h]

/-- Every unit-modulus diagonal matrix is realized as `phaseShiftMatrix θ` for some phase vector
`θ : Fin N → ℝ`. -/
theorem exists_phaseShiftMatrix_of_isUnitModulusDiag {N : ℕ} {Θ : Matrix (Fin N) (Fin N) ℂ}
    (hΘ : isUnitModulusDiag Θ) :
    ∃ θ : Fin N → ℝ, Θ = phaseShiftMatrix θ :=
  ⟨fun n ↦ Complex.arg (Θ n n), eq_phaseShiftMatrix_arg_of_isUnitModulusDiag hΘ⟩

end UnitModulusDiagonal

/-! ### Layer-by-Layer Cascade Factorization (Algorithm 1 Lines 4–16) -/

section LayerFactorization

/-- Lower prefix channel matrix $\mathbf{P}_l \in \mathbb{C}^{N \times M}$ arriving at layer `l`
from the `M` RF chains: $\mathbf{P}_0 = \mathbf{F}_{\mathrm{c}}^{(0)}$ and
$\mathbf{P}_{l+1} = \mathbf{F}_{\mathrm{c}}^{(l+1)} \overline{\mathbf{\Theta}}^{(l)}
\mathbf{F}_{\mathrm{c}}^{(l)} \cdots \overline{\mathbf{\Theta}}^{(0)}
\mathbf{F}_{\mathrm{c}}^{(0)}$. -/
noncomputable def lowerPrefixChannel {L N M : ℕ}
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (l : Fin (L + 1)) : Matrix (Fin N) (Fin M) ℂ :=
  match l with
  | ⟨0, _⟩ => F0
  | ⟨k + 1, hk⟩ =>
      F ⟨k, Nat.lt_of_succ_lt_succ hk⟩ *
        simCascadePrefix F0 F ΘBar k (Nat.le_of_lt (Nat.lt_of_succ_lt_succ hk))

@[simp]
lemma lowerPrefixChannel_zero {L N M : ℕ}
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ) :
    lowerPrefixChannel F0 F ΘBar 0 = F0 := rfl

lemma lowerPrefixChannel_succ {L N M : ℕ}
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (k : Fin L) :
    lowerPrefixChannel F0 F ΘBar k.succ =
      F k * simCascadePrefix F0 F ΘBar (k : ℕ) (Nat.le_of_lt k.isLt) := rfl

private lemma mul_lowerPrefixChannel_eq_simCascadePrefix {L N M : ℕ}
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (l : Fin (L + 1)) :
    ΘBar l * lowerPrefixChannel F0 F ΘBar l =
      simCascadePrefix F0 F ΘBar (l : ℕ) (Nat.le_of_lt_succ l.isLt) := by
  rcases l with ⟨_ | k, hk⟩
  · rfl
  · simp only [lowerPrefixChannel, simCascadePrefix_succ, Matrix.mul_assoc]

private lemma simCascadePrefix_congr_idx {L N M : ℕ}
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (Θ : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    {l₁ l₂ : ℕ} (hl : l₁ = l₂) (h1 : l₁ ≤ L) (h2 : l₂ ≤ L) :
    simCascadePrefix F0 F Θ l₁ h1 = simCascadePrefix F0 F Θ l₂ h2 := by
  subst hl
  rfl

/-- Upper suffix beamformer matrix $\overline{\mathbf{\Theta}}^{(L)} \mathbf{F}_{\mathrm{c}}^{(L)}
\cdots \overline{\mathbf{\Theta}}^{(l+1)} \mathbf{F}_{\mathrm{c}}^{(l+1)} \in
\mathbb{C}^{N \times N}$ from layer `l` to layer `L` (equal to $\mathbf{I}_N$ when `l = L`). -/
noncomputable def upperSuffixBeamformer {L N : ℕ}
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (l : Fin (L + 1)) : Matrix (Fin N) (Fin N) ℂ :=
  Nat.rec (motive := fun k ↦ k ≤ L → Matrix (Fin N) (Fin N) ℂ)
    (fun _ ↦ 1)
    (fun k ih hk ↦ ih (Nat.le_of_lt hk) * ΘBar ⟨L - k, by omega⟩ * F ⟨L - (k + 1), by omega⟩)
    (L - (l : ℕ)) (Nat.sub_le L l)

private lemma upperSuffixBeamformer_rec_mul_simCascadePrefix {L N M : ℕ}
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (k : ℕ) (hk : k ≤ L) :
    Nat.rec (motive := fun m ↦ m ≤ L → Matrix (Fin N) (Fin N) ℂ)
        (fun _ ↦ 1)
        (fun m ih hm ↦ ih (Nat.le_of_lt hm) * ΘBar ⟨L - m, by omega⟩ * F ⟨L - (m + 1), by omega⟩)
        k hk *
      simCascadePrefix F0 F ΘBar (L - k) (by omega) =
    holographicBeamformer F0 F ΘBar := by
  induction k with
  | zero =>
      simp [holographicBeamformer_def]
  | succ k ih =>
      have hidx : L - (k + 1) + 1 = L - k := by omega
      have hfin : (⟨L - (k + 1) + 1, by omega⟩ : Fin (L + 1)) = ⟨L - k, by omega⟩ :=
        Fin.ext hidx
      have hsim :
          ΘBar ⟨L - k, by omega⟩ * F ⟨L - (k + 1), by omega⟩ *
            simCascadePrefix F0 F ΘBar (L - (k + 1)) (by omega) =
          simCascadePrefix F0 F ΘBar (L - k) (by omega) := by
        rw [← hfin, ← simCascadePrefix_succ F0 F ΘBar (L - (k + 1)) (by omega)]
        exact simCascadePrefix_congr_idx F0 F ΘBar hidx (by omega) (by omega)
      calc (Nat.rec (motive := fun m ↦ m ≤ L → Matrix (Fin N) (Fin N) ℂ)
              (fun _ ↦ 1)
              (fun m ih hm ↦
                ih (Nat.le_of_lt hm) * ΘBar ⟨L - m, by omega⟩ * F ⟨L - (m + 1), by omega⟩)
              k (Nat.le_of_lt hk) *
            ΘBar ⟨L - k, by omega⟩ * F ⟨L - (k + 1), by omega⟩) *
              simCascadePrefix F0 F ΘBar (L - (k + 1)) (by omega)
          = Nat.rec (motive := fun m ↦ m ≤ L → Matrix (Fin N) (Fin N) ℂ)
              (fun _ ↦ 1)
              (fun m ih hm ↦
                ih (Nat.le_of_lt hm) * ΘBar ⟨L - m, by omega⟩ * F ⟨L - (m + 1), by omega⟩)
              k (Nat.le_of_lt hk) *
              (ΘBar ⟨L - k, by omega⟩ * F ⟨L - (k + 1), by omega⟩ *
                simCascadePrefix F0 F ΘBar (L - (k + 1)) (by omega)) := by
            simp only [Matrix.mul_assoc]
        _ = Nat.rec (motive := fun m ↦ m ≤ L → Matrix (Fin N) (Fin N) ℂ)
              (fun _ ↦ 1)
              (fun m ih hm ↦
                ih (Nat.le_of_lt hm) * ΘBar ⟨L - m, by omega⟩ * F ⟨L - (m + 1), by omega⟩)
              k (Nat.le_of_lt hk) *
              simCascadePrefix F0 F ΘBar (L - k) (by omega) := by
            rw [hsim]
        _ = holographicBeamformer F0 F ΘBar := ih (Nat.le_of_lt hk)

private lemma upperSuffixBeamformer_rec_zero {L N : ℕ}
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (k : ℕ) (hk : k ≤ L) (hk0 : k = 0) :
    Nat.rec (motive := fun m ↦ m ≤ L → Matrix (Fin N) (Fin N) ℂ)
        (fun _ ↦ 1)
        (fun m ih hm ↦ ih (Nat.le_of_lt hm) * ΘBar ⟨L - m, by omega⟩ * F ⟨L - (m + 1), by omega⟩)
        k hk = 1 := by
  subst hk0
  rfl

@[simp]
lemma upperSuffixBeamformer_last {L N : ℕ}
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ) :
    upperSuffixBeamformer F ΘBar (Fin.last L) = 1 :=
  upperSuffixBeamformer_rec_zero F ΘBar (L - (Fin.last L : ℕ)) (Nat.sub_le L _) (Nat.sub_self L)

/-- Updating layer `l` preserves `lowerPrefixChannel F0 F ΘBar l`. -/
private lemma lowerPrefixChannel_update_self {L N M : ℕ}
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (l : Fin (L + 1)) (Θnew : Matrix (Fin N) (Fin N) ℂ) :
    lowerPrefixChannel F0 F (Function.update ΘBar l Θnew) l =
      lowerPrefixChannel F0 F ΘBar l := by
  rcases l with ⟨_ | k, hk⟩
  · rfl
  · simp only [lowerPrefixChannel]
    congr 1
    refine simCascadePrefix_congr F0 F k (Nat.le_of_lt (Nat.lt_of_succ_lt_succ hk)) ?_
    intro j hj
    have hne : j ≠ ⟨k + 1, hk⟩ := by
      intro heq
      rw [heq] at hj
      exact Nat.not_succ_le_self k hj
    exact Function.update_of_ne hne _ _

private lemma upperSuffixBeamformer_rec_congr {L N : ℕ}
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    {Θ₁ Θ₂ : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ}
    (k : ℕ) (hk : k ≤ L)
    (hΘ : ∀ j : Fin (L + 1), L - k < (j : ℕ) → Θ₁ j = Θ₂ j) :
    Nat.rec (motive := fun m ↦ m ≤ L → Matrix (Fin N) (Fin N) ℂ)
        (fun _ ↦ 1)
        (fun m ih hm ↦ ih (Nat.le_of_lt hm) * Θ₁ ⟨L - m, by omega⟩ * F ⟨L - (m + 1), by omega⟩)
        k hk =
      Nat.rec (motive := fun m ↦ m ≤ L → Matrix (Fin N) (Fin N) ℂ)
        (fun _ ↦ 1)
        (fun m ih hm ↦ ih (Nat.le_of_lt hm) * Θ₂ ⟨L - m, by omega⟩ * F ⟨L - (m + 1), by omega⟩)
        k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have ih' := ih (Nat.le_of_lt hk) fun j hj ↦ hΘ j (by omega)
      have hmid : Θ₁ ⟨L - k, by omega⟩ = Θ₂ ⟨L - k, by omega⟩ :=
        hΘ ⟨L - k, by omega⟩ (by simp only; omega)
      dsimp only
      rw [ih', hmid]

/-- Updating layer `l` preserves `upperSuffixBeamformer F ΘBar l`. -/
private lemma upperSuffixBeamformer_update_self {L N : ℕ}
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (l : Fin (L + 1)) (Θnew : Matrix (Fin N) (Fin N) ℂ) :
    upperSuffixBeamformer F (Function.update ΘBar l Θnew) l =
      upperSuffixBeamformer F ΘBar l := by
  refine upperSuffixBeamformer_rec_congr F (L - (l : ℕ)) (Nat.sub_le L l) ?_
  intro j hj
  have hne : j ≠ l := by
    intro heq
    rw [heq] at hj
    omega
  exact Function.update_of_ne hne _ _

/-- Exact layer-$l$ matrix factorization of the holographic beamformer:
$\overline{\mathbf{A}}^{(\mathrm{c})} = \mathbf{B}_l \overline{\mathbf{\Theta}}^{(l)}
\mathbf{P}_l$ for every $l \in \{0, \dots, L\}$. -/
theorem holographicBeamformer_layer_split {L N M : ℕ}
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (l : Fin (L + 1)) :
    upperSuffixBeamformer F ΘBar l * ΘBar l * lowerPrefixChannel F0 F ΘBar l =
      holographicBeamformer F0 F ΘBar := by
  have hsub : L - (L - (l : ℕ)) = (l : ℕ) := Nat.sub_sub_self (Nat.le_of_lt_succ l.isLt)
  rw [Matrix.mul_assoc, mul_lowerPrefixChannel_eq_simCascadePrefix,
    ← simCascadePrefix_congr_idx F0 F ΘBar hsub (by omega) (Nat.le_of_lt_succ l.isLt)]
  exact upperSuffixBeamformer_rec_mul_simCascadePrefix F0 F ΘBar (L - (l : ℕ)) (Nat.sub_le L l)

/-- Equivalent deterministic channel column vector $\ddot{\mathbf{h}}_{\mathrm{c},u}^{(l)}
= \xi^{L-l} (\overline{\mathbf{\Theta}}^{(L)} \mathbf{F}_{\mathrm{c}}^{(L)} \cdots
\overline{\mathbf{\Theta}}^{(l+1)} \mathbf{F}_{\mathrm{c}}^{(l+1)})^{\mathrm{H}}
\mathbf{g}_u^{(\mathrm{c})} \in \mathbb{C}^N$ from layer `l` to UE-`u`
(Algorithm 1 lines 8, 12, 15). -/
noncomputable def alg1LeftVec {L N : ℕ} (ξ : ℝ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin N → ℂ) (l : Fin (L + 1)) : Fin N → ℂ :=
  ((ξ ^ (L - (l : ℕ)) : ℝ) : ℂ) • ((upperSuffixBeamformer F ΘBar l)ᴴ *ᵥ g)

lemma alg1LeftVec_def {L N : ℕ} (ξ : ℝ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin N → ℂ) (l : Fin (L + 1)) :
    alg1LeftVec ξ F ΘBar g l =
      ((ξ ^ (L - (l : ℕ)) : ℝ) : ℂ) • ((upperSuffixBeamformer F ΘBar l)ᴴ *ᵥ g) := rfl

private lemma alg1LeftVec_update_self {L N : ℕ} (ξ : ℝ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin N → ℂ) (l : Fin (L + 1)) (Θnew : Matrix (Fin N) (Fin N) ℂ) :
    alg1LeftVec ξ F (Function.update ΘBar l Θnew) g l = alg1LeftVec ξ F ΘBar g l := by
  rw [alg1LeftVec_def, alg1LeftVec_def, upperSuffixBeamformer_update_self]

/-- At layer `0`, `alg1LeftVec` has scaling $\xi^L$ (Algorithm 1 line 8). -/
lemma alg1LeftVec_zero {L N : ℕ} (ξ : ℝ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin N → ℂ) :
    alg1LeftVec ξ F ΘBar g 0 =
      ((ξ ^ L : ℝ) : ℂ) • ((upperSuffixBeamformer F ΘBar 0)ᴴ *ᵥ g) := by
  simp [alg1LeftVec]

/-- At layer `L`, $\ddot{\mathbf{h}}_{\mathrm{c},u}^{(L)} = \mathbf{g}_u^{(\mathrm{c})}$
(Algorithm 1 line 15). -/
@[simp]
lemma alg1LeftVec_last {L N : ℕ} (ξ : ℝ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin N → ℂ) :
    alg1LeftVec ξ F ΘBar g (Fin.last L) = g := by
  simp [alg1LeftVec]

/-- Equivalent deterministic channel column vector $\ddot{\mathbf{v}}_{\mathrm{c},u}^{(l)}
= \xi^l \mathbf{P}_l \mathbf{w}_u \in \mathbb{C}^N$ from the RF chains to layer `l` evaluated on
vector $\mathbf{w}_u \in \mathbb{C}^M$ (matching Algorithm 1 lines 7, 11, 14 when
$\mathbf{w}_u = \overline{\mathbf{h}}_u^{(\mathrm{c})}$). -/
noncomputable def alg1RightVec {L N M : ℕ} (ξ : ℝ)
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (w : Fin M → ℂ) (l : Fin (L + 1)) : Fin N → ℂ :=
  ((ξ ^ (l : ℕ) : ℝ) : ℂ) • (lowerPrefixChannel F0 F ΘBar l *ᵥ w)

lemma alg1RightVec_def {L N M : ℕ} (ξ : ℝ)
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (w : Fin M → ℂ) (l : Fin (L + 1)) :
    alg1RightVec ξ F0 F ΘBar w l =
      ((ξ ^ (l : ℕ) : ℝ) : ℂ) • (lowerPrefixChannel F0 F ΘBar l *ᵥ w) := rfl

private lemma alg1RightVec_update_self {L N M : ℕ} (ξ : ℝ)
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (w : Fin M → ℂ) (l : Fin (L + 1)) (Θnew : Matrix (Fin N) (Fin N) ℂ) :
    alg1RightVec ξ F0 F (Function.update ΘBar l Θnew) w l =
      alg1RightVec ξ F0 F ΘBar w l := by
  rw [alg1RightVec_def, alg1RightVec_def, lowerPrefixChannel_update_self]

/-- At layer `0`, $\ddot{\mathbf{v}}_{\mathrm{c},u}^{(0)} = \mathbf{F}_{\mathrm{c}}^{(0)}
\mathbf{w}_u$ (Algorithm 1 line 7). -/
@[simp]
lemma alg1RightVec_zero {L N M : ℕ} (ξ : ℝ)
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (w : Fin M → ℂ) :
    alg1RightVec ξ F0 F ΘBar w 0 = F0 *ᵥ w := by
  simp [alg1RightVec]

/-- At layer `k + 1`, $\ddot{\mathbf{v}}_{\mathrm{c},u}^{(k+1)} = \xi^{k+1}
\mathbf{F}_{\mathrm{c}}^{(k+1)} \overline{\mathbf{\Theta}}^{(k)} \cdots
\overline{\mathbf{\Theta}}^{(0)} \mathbf{F}_{\mathrm{c}}^{(0)} \mathbf{w}_u$
(Algorithm 1 lines 11 and 14). -/
lemma alg1RightVec_succ {L N M : ℕ} (ξ : ℝ)
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (w : Fin M → ℂ) (k : Fin L) :
    alg1RightVec ξ F0 F ΘBar w k.succ =
      ((ξ ^ ((k : ℕ) + 1) : ℝ) : ℂ) •
        ((F k * simCascadePrefix F0 F ΘBar (k : ℕ) (Nat.le_of_lt k.isLt)) *ᵥ w) := by
  simp [alg1RightVec, lowerPrefixChannel_succ]

/-- Exact scalar layer-$l$ factorization for any right-hand vector `w : Fin M → ℂ`:
$\xi (\ddot{\mathbf{h}}_{\mathrm{c},u}^{(l)\mathrm{H}} \overline{\mathbf{\Theta}}^{(l)}
\ddot{\mathbf{v}}_{\mathrm{c},u}^{(l)}) = \overline{\mathbf{h}}_u^{(\mathrm{c})\mathrm{H}}
\mathbf{w}$. -/
theorem detBasebandChannelVec_dot_eq_layer_split {L N M : ℕ} (ξ : ℝ)
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin N → ℂ) (w : Fin M → ℂ) (l : Fin (L + 1)) :
    (ξ : ℂ) *
        ((star (alg1LeftVec ξ F ΘBar g l)) ᵥ* ΘBar l ⬝ᵥ alg1RightVec ξ F0 F ΘBar w l) =
      star (detBasebandChannelVec ξ F0 F ΘBar g) ⬝ᵥ w := by
  have hstar : star (alg1LeftVec ξ F ΘBar g l) =
      ((ξ ^ (L - (l : ℕ)) : ℝ) : ℂ) • ((star g) ᵥ* upperSuffixBeamformer F ΘBar l) := by
    rw [alg1LeftVec_def, star_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  have hpow : (ξ : ℂ) * (((ξ ^ (L - (l : ℕ)) : ℝ) : ℂ) * ((ξ ^ (l : ℕ) : ℝ) : ℂ)) =
      ((ξ ^ (L + 1) : ℝ) : ℂ) := by
    have hexp : L - (l : ℕ) + (l : ℕ) = L := Nat.sub_add_cancel (Nat.le_of_lt_succ l.isLt)
    have hr : ξ * (ξ ^ (L - (l : ℕ)) * ξ ^ (l : ℕ)) = ξ ^ (L + 1) := by
      rw [← pow_add, hexp, pow_succ']
    exact_mod_cast hr
  rw [hstar, alg1RightVec_def, Matrix.smul_vecMul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_assoc, mul_assoc (ξ : ℂ), hpow]
  rw [star_detBasebandChannelVec, smul_dotProduct, smul_eq_mul]
  congr 1
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul,
    ← Matrix.mul_assoc (upperSuffixBeamformer F ΘBar l) (ΘBar l) (lowerPrefixChannel F0 F ΘBar l),
    holographicBeamformer_layer_split]

/-- Setting $\mathbf{w}_u = \overline{\mathbf{h}}_u^{(\mathrm{c})}$ as in Algorithm 1 lines 7, 11,
14 yields $\xi (\ddot{\mathbf{h}}_{\mathrm{c},u}^{(l)\mathrm{H}} \overline{\mathbf{\Theta}}^{(l)}
\ddot{\mathbf{v}}_{\mathrm{c},u}^{(l)}) = \|\overline{\mathbf{h}}_u^{(\mathrm{c})}\|^2$. -/
theorem detBasebandChannelVec_norm_sq_eq_layer_split {L N M : ℕ} (ξ : ℝ)
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin N → ℂ) (l : Fin (L + 1)) :
    (ξ : ℂ) *
        ((star (alg1LeftVec ξ F ΘBar g l)) ᵥ* ΘBar l ⬝ᵥ
          alg1RightVec ξ F0 F ΘBar (detBasebandChannelVec ξ F0 F ΘBar g) l) =
      ∑ m : Fin M, (‖detBasebandChannelVec ξ F0 F ΘBar g m‖ ^ 2 : ℂ) := by
  rw [detBasebandChannelVec_dot_eq_layer_split]
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, mul_comm]
  push_cast
  rfl

/-- Decomposition of the total sum-path-gain `sumPathGain` across RF chains `m : Fin M` and
users `u : Fin U` at any SIM layer `l : Fin (L + 1)`. -/
theorem sumPathGain_detBasebandChannelVec_eq_layer_split {U L N M : ℕ} (ξ : ℝ)
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin U → Fin N → ℂ) (l : Fin (L + 1)) :
    sumPathGain (fun u ↦ detBasebandChannelVec ξ F0 F ΘBar (g u)) =
      ξ ^ 2 * ∑ u : Fin U, ∑ m : Fin M,
        ‖(star (alg1LeftVec ξ F ΘBar (g u) l)) ᵥ* ΘBar l ⬝ᵥ
          alg1RightVec ξ F0 F ΘBar (Pi.single m 1) l‖ ^ 2 := by
  rw [sumPathGain_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hsingle :
      star (detBasebandChannelVec ξ F0 F ΘBar (g u)) ⬝ᵥ Pi.single m 1 =
        star (detBasebandChannelVec ξ F0 F ΘBar (g u) m) := by
    simp [dotProduct, Pi.single_apply]
  have hsplit := detBasebandChannelVec_dot_eq_layer_split ξ F0 F ΘBar (g u) (Pi.single m 1) l
  rw [hsingle] at hsplit
  have hnorm : ‖star (detBasebandChannelVec ξ F0 F ΘBar (g u) m)‖ ^ 2 =
      ‖(ξ : ℂ) * ((star (alg1LeftVec ξ F ΘBar (g u) l)) ᵥ* ΘBar l ⬝ᵥ
        alg1RightVec ξ F0 F ΘBar (Pi.single m 1) l)‖ ^ 2 := by
    rw [hsplit]
  rw [norm_star, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at hnorm
  exact hnorm

end LayerFactorization

/-! ### Equivalence of $\mathcal{P}\mathrm{3a}$ and $\mathcal{P}\mathrm{3b}$ (Eqs. (22)–(23)) -/

section Prob3Equivalence

/-- Coupling matrix $\mathbf{Z}_{\mathrm{c}}^{(l)} \in \mathbb{C}^{U \times N}$ with row $u$
equal to $\ddot{\mathbf{h}}_{\mathrm{c},u}^{(l)\mathrm{H}} \odot
\ddot{\mathbf{v}}_{\mathrm{c},u}^{(l)\mathrm{T}}$ (eq. (23)). -/
def alg1ZMatrix {U N : ℕ} (hLeft vRight : Fin U → Fin N → ℂ) : Matrix (Fin U) (Fin N) ℂ :=
  Matrix.of fun u n ↦ star (hLeft u n) * vRight u n

lemma alg1ZMatrix_def {U N : ℕ} (hLeft vRight : Fin U → Fin N → ℂ) :
    alg1ZMatrix hLeft vRight = Matrix.of fun u n ↦ star (hLeft u n) * vRight u n := rfl

@[simp]
lemma alg1ZMatrix_apply {U N : ℕ} (hLeft vRight : Fin U → Fin N → ℂ) (u : Fin U) (n : Fin N) :
    alg1ZMatrix hLeft vRight u n = star (hLeft u n) * vRight u n := rfl

/-- Multiplying `alg1ZMatrix hLeft vRight` by a diagonal phase vector $\boldsymbol{\theta} \in
\mathbb{C}^N$ produces the inner products $\ddot{\mathbf{h}}_{\mathrm{c},u}^{(l)\mathrm{H}}
\mathbf{Diag}(\boldsymbol{\theta}) \ddot{\mathbf{v}}_{\mathrm{c},u}^{(l)}$. -/
theorem alg1ZMatrix_mulVec_apply {U N : ℕ} (hLeft vRight : Fin U → Fin N → ℂ)
    (θVec : Fin N → ℂ) (u : Fin U) :
    (alg1ZMatrix hLeft vRight *ᵥ θVec) u =
      (star (hLeft u)) ᵥ* Matrix.diagonal θVec ⬝ᵥ vRight u := by
  simp only [Matrix.mulVec, dotProduct, alg1ZMatrix_apply, Matrix.vecMul, Matrix.diagonal_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.star_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- **Equivalence of $\mathcal{P}\mathrm{3a}$ (eq. (22)) and $\mathcal{P}\mathrm{3b}$ (eq. (23))**:
for any diagonal phase vector $\boldsymbol{\theta}^{(l)} \in \mathbb{C}^N$,
$$\sum_{u=1}^{U} \left\|\ddot{\mathbf{h}}_{\mathrm{c},u}^{(l)\mathrm{H}}
\mathbf{Diag}(\boldsymbol{\theta}^{(l)}) \ddot{\mathbf{v}}_{\mathrm{c},u}^{(l)}\right\|^2 =
\mathrm{Re}\!\left(\boldsymbol{\theta}^{(l)\mathrm{H}} \mathbf{Z}_{\mathrm{c}}^{(l)\mathrm{H}}
\mathbf{Z}_{\mathrm{c}}^{(l)} \boldsymbol{\theta}^{(l)}\right).$$ -/
theorem prob3a_eq_prob3b {U N : ℕ} (hLeft vRight : Fin U → Fin N → ℂ)
    (θVec : Fin N → ℂ) :
    ∑ u : Fin U, ‖(star (hLeft u)) ᵥ* Matrix.diagonal θVec ⬝ᵥ vRight u‖ ^ 2 =
      Complex.re (star θVec ⬝ᵥ (((alg1ZMatrix hLeft vRight)ᴴ * alg1ZMatrix hLeft vRight) *ᵥ
        θVec)) := by
  have hcomplex :
      star θVec ⬝ᵥ (((alg1ZMatrix hLeft vRight)ᴴ * alg1ZMatrix hLeft vRight) *ᵥ θVec) =
        ∑ u : Fin U, ((‖(alg1ZMatrix hLeft vRight *ᵥ θVec) u‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Pi.star_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    calc (∑ x : Fin N, ∑ x_1 : Fin N, ∑ x_2 : Fin U,
            star (θVec x) * (star (alg1ZMatrix hLeft vRight x_2 x) *
              (alg1ZMatrix hLeft vRight x_2 x_1 * θVec x_1)))
        = ∑ x : Fin N, ∑ x_2 : Fin U, ∑ x_1 : Fin N,
            star (θVec x) * (star (alg1ZMatrix hLeft vRight x_2 x) *
              (alg1ZMatrix hLeft vRight x_2 x_1 * θVec x_1)) := by
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ x_2 : Fin U, ∑ x : Fin N, ∑ x_1 : Fin N,
            star (θVec x) * (star (alg1ZMatrix hLeft vRight x_2 x) *
              (alg1ZMatrix hLeft vRight x_2 x_1 * θVec x_1)) := Finset.sum_comm
      _ = ∑ u : Fin U, (∑ n : Fin N, star (alg1ZMatrix hLeft vRight u n * θVec n)) *
            (∑ m : Fin N, alg1ZMatrix hLeft vRight u m * θVec m) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [star_mul]
          ring
      _ = ∑ u : Fin U, ((‖(alg1ZMatrix hLeft vRight *ᵥ θVec) u‖ ^ 2 : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp only [Matrix.mulVec, dotProduct, ← Complex.normSq_eq_norm_sq,
            Complex.normSq_eq_conj_mul_self, ← Complex.star_def, star_sum]
  have hre :
      Complex.re (star θVec ⬝ᵥ (((alg1ZMatrix hLeft vRight)ᴴ * alg1ZMatrix hLeft vRight) *ᵥ
        θVec)) =
        ∑ u : Fin U, ‖(alg1ZMatrix hLeft vRight *ᵥ θVec) u‖ ^ 2 := by
    rw [hcomplex, Complex.re_sum]
    refine Finset.sum_congr rfl fun u _ ↦ Complex.ofReal_re _
  rw [hre]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [alg1ZMatrix_mulVec_apply]

/-- The Gram matrix $\mathbf{Z}_{\mathrm{c}}^{(l)\mathrm{H}} \mathbf{Z}_{\mathrm{c}}^{(l)}$
in $\mathcal{P}\mathrm{3b}$ (eq. (23)) is positive semidefinite. -/
theorem posSemidef_alg1ZMatrix_gram {U N : ℕ} (hLeft vRight : Fin U → Fin N → ℂ) :
    ((alg1ZMatrix hLeft vRight)ᴴ * alg1ZMatrix hLeft vRight).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self _

end Prob3Equivalence

/-! ### Single-User Coherent Phase Alignment, Monotone Convergence, and Multi-User Counterexample -/

section ConvergenceAndCounterexample

/-- Unit-modulus complex phase factor $\mathrm{e}^{\jmath \arg(z)}$ of a complex number `z`
(equal to `1` when `z = 0`). -/
noncomputable def unitModulusPhase (z : ℂ) : ℂ :=
  Complex.exp (Complex.I * (Complex.arg z : ℂ))

lemma unitModulusPhase_def (z : ℂ) :
    unitModulusPhase z = Complex.exp (Complex.I * (Complex.arg z : ℂ)) := rfl

/-- Every `unitModulusPhase z` has modulus `1`. -/
@[simp]
theorem norm_unitModulusPhase (z : ℂ) : ‖unitModulusPhase z‖ = 1 := by
  rw [unitModulusPhase_def, mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- Multiplying `z` by `star (unitModulusPhase z)` cancels its phase and yields `‖z‖`. -/
theorem mul_star_unitModulusPhase (z : ℂ) : z * star (unitModulusPhase z) = (‖z‖ : ℂ) := by
  have hstar : star (unitModulusPhase z) = Complex.exp (-((Complex.arg z : ℂ) * Complex.I)) := by
    rw [unitModulusPhase_def, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    ring_nf
  have hpol := Complex.norm_mul_exp_arg_mul_I z
  calc z * star (unitModulusPhase z)
      = ((‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I)) *
          Complex.exp (-((Complex.arg z : ℂ) * Complex.I)) := by rw [hpol, hstar]
    _ = (‖z‖ : ℂ) * (Complex.exp ((Complex.arg z : ℂ) * Complex.I) *
          Complex.exp (-((Complex.arg z : ℂ) * Complex.I))) := by ring
    _ = (‖z‖ : ℂ) := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

/-- Complex conjugation commutes with `unitModulusPhase` across all $z \in \mathbb{C}$,
including negative reals and `0`. -/
theorem unitModulusPhase_star (z : ℂ) :
    unitModulusPhase (star z) = star (unitModulusPhase z) := by
  by_cases hz : z = 0
  · rw [hz, star_zero, unitModulusPhase_def, Complex.arg_zero, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, star_one]
  · apply mul_right_cancel₀ (b := z) hz
    have h1 : unitModulusPhase (star z) * z = (‖z‖ : ℂ) := by
      have h : star (star z * star (unitModulusPhase (star z))) = (‖z‖ : ℂ) := by
        rw [mul_star_unitModulusPhase, norm_star, Complex.star_def, Complex.conj_ofReal]
      rwa [star_mul, star_star, star_star] at h
    have h2 : star (unitModulusPhase z) * z = (‖z‖ : ℂ) := by
      rw [mul_comm, mul_star_unitModulusPhase]
    rw [h1, h2]

/-- Triangle-inequality upper bound $|\sum_{n=1}^N z_n \theta_n|^2 \le (\sum_{n=1}^N |z_n|)^2$
for any unit-modulus vector $\boldsymbol{\theta} \in \mathbb{C}^N$. -/
theorem singleUser_unitModulus_sq_le {N : ℕ} (z θVec : Fin N → ℂ)
    (hunit : ∀ n, ‖θVec n‖ = 1) :
    ‖∑ n : Fin N, z n * θVec n‖ ^ 2 ≤ (∑ n : Fin N, ‖z n‖) ^ 2 := by
  have htri : ‖∑ n : Fin N, z n * θVec n‖ ≤ ∑ n : Fin N, ‖z n‖ := by
    calc ‖∑ n : Fin N, z n * θVec n‖
        ≤ ∑ n : Fin N, ‖z n * θVec n‖ := norm_sum_le _ _
      _ = ∑ n : Fin N, ‖z n‖ := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [norm_mul, hunit n, mul_one]
  have hsum_nn : 0 ≤ ∑ n : Fin N, ‖z n‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  exact sq_le_sq' (by linarith [norm_nonneg (∑ n : Fin N, z n * θVec n), hsum_nn]) htri

/-- **Single-user ($U = 1$) coherent phase alignment optimality**: setting
$\theta_n = -\arg(z_n)$ achieves the exact upper bound $(\sum_{n=1}^N |z_n|)^2$. -/
theorem singleUser_phaseAlign_optimal {N : ℕ} (z : Fin N → ℂ) :
    ‖∑ n : Fin N, z n * phaseShiftMatrix (fun n ↦ -Complex.arg (z n)) n n‖ ^ 2 =
      (∑ n : Fin N, ‖z n‖) ^ 2 := by
  have hterm : ∀ n : Fin N,
      z n * phaseShiftMatrix (fun n ↦ -Complex.arg (z n)) n n = (‖z n‖ : ℂ) := by
    intro n
    have hexp :
        phaseShiftMatrix (fun n ↦ -Complex.arg (z n)) n n = star (unitModulusPhase (z n)) := by
      rw [phaseShiftMatrix_apply_same, unitModulusPhase_def, Complex.star_def,
        ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
      push_cast
      ring_nf
    rw [hexp, mul_star_unitModulusPhase]
  simp_rw [hterm, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **Single-user ($U = 1$) phase alignment monotonicity**: for any unit-modulus diagonal matrix
$\mathbf{\Theta}$, replacing $\mathbf{\Theta}$ by $\mathbf{\Theta}_{\mathrm{opt}} =
\mathbf{Diag}(\mathrm{e}^{-\jmath \arg(z_n)})$ monotonically non-decreases the coherent
combining gain $|\sum_{n=1}^N z_n \Theta_{n,n}|^2$. -/
theorem singleUser_phaseAlign_mono {N : ℕ} (z : Fin N → ℂ)
    {Θ : Matrix (Fin N) (Fin N) ℂ} (hΘ : isUnitModulusDiag Θ) :
    ‖∑ n : Fin N, z n * Θ n n‖ ^ 2 ≤
      ‖∑ n : Fin N, z n * phaseShiftMatrix (fun n ↦ -Complex.arg (z n)) n n‖ ^ 2 := by
  rw [singleUser_phaseAlign_optimal]
  exact singleUser_unitModulus_sq_le z (fun n ↦ Θ n n) (norm_diag_of_isUnitModulusDiag hΘ)

/-- **Single-user ($U = 1$) layer-$l$ sub-problem $\mathcal{P}\mathrm{3a}$ monotonicity**:
updating layer `l` with $\theta_n^{(l)} = -\arg(\overline{\ddot{h}_{\mathrm{c},0,n}^{(l)}}
\ddot{v}_{\mathrm{c},0,n}^{(l)})$ non-decreases the $\mathcal{P}\mathrm{3a}$ objective
$\|\ddot{\mathbf{h}}_{\mathrm{c},0}^{(l)\mathrm{H}} \overline{\mathbf{\Theta}}^{(l)}
\ddot{\mathbf{v}}_{\mathrm{c},0}^{(l)}\|^2$ over all unit-modulus diagonal matrices. -/
theorem singleUser_prob3a_mono {N : ℕ} (hLeft vRight : Fin N → ℂ)
    {Θ : Matrix (Fin N) (Fin N) ℂ} (hΘ : isUnitModulusDiag Θ) :
    ‖(star hLeft) ᵥ* Θ ⬝ᵥ vRight‖ ^ 2 ≤
      ‖(star hLeft) ᵥ*
        phaseShiftMatrix (fun n ↦ -Complex.arg (star (hLeft n) * vRight n)) ⬝ᵥ vRight‖ ^ 2 := by
  have hdot : ∀ (D : Matrix (Fin N) (Fin N) ℂ), (∀ i j, i ≠ j → D i j = 0) →
      (star hLeft) ᵥ* D ⬝ᵥ vRight = ∑ n : Fin N, (star (hLeft n) * vRight n) * D n n := by
    intro D hD
    simp only [dotProduct, Matrix.vecMul, Pi.star_apply]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hrow : ∑ i : Fin N, star (hLeft i) * D i n = star (hLeft n) * D n n := by
      refine Finset.sum_eq_single n ?_ ?_
      · intro i _ hin
        rw [hD i n hin, mul_zero]
      · intro hn
        exact absurd (Finset.mem_univ n) hn
    rw [hrow]
    ring
  rw [hdot Θ hΘ.1, hdot _ (fun _ _ h ↦ phaseShiftMatrix_apply_ne _ h)]
  exact singleUser_phaseAlign_mono (fun n ↦ star (hLeft n) * vRight n) hΘ

/-- **Uniform upper bound on `sumPathGain`**: for fixed channel matrices `F0`, `F`, user
channels `g`, and phase-noise factor `ξ`, there exists a finite bound `B` independent of all
unit-modulus diagonal matrices $\overline{\mathbf{\Theta}}^{(0)}, \dots,
\overline{\mathbf{\Theta}}^{(L)}$. -/
theorem sumPathGain_le_bound {U L N M : ℕ} (ξ : ℝ)
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin U → Fin N → ℂ) :
    ∃ B : ℝ, ∀ ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ,
      (∀ l, isUnitModulusDiag (ΘBar l)) →
      sumPathGain (fun u ↦ detBasebandChannelVec ξ F0 F ΘBar (g u)) ≤ B := by
  obtain ⟨C, hC_nn, hC⟩ := abs_simCascadePrefix_le F0 F L le_rfl
  let B : ℝ := ξ ^ (2 * (L + 1)) * ∑ u : Fin U, ∑ _m : Fin M, (C * ∑ n : Fin N, ‖g u n‖) ^ 2
  refine ⟨B, fun ΘBar hΘBar ↦ ?_⟩
  choose θ hθ using fun l ↦ exists_phaseShiftMatrix_of_isUnitModulusDiag (hΘBar l)
  have hbeam : holographicBeamformer F0 F ΘBar =
      simCascadePrefix F0 F (fun j ↦ phaseShiftMatrix (θ j)) L le_rfl := by
    rw [holographicBeamformer_def]
    exact simCascadePrefix_congr F0 F L le_rfl (fun j _ ↦ hθ j)
  rw [sumPathGain_detBasebandChannelVec_eq, sumPathGain_def]
  refine mul_le_mul_of_nonneg_left ?_ (Even.pow_nonneg (even_two_mul _) _)
  refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun m _ ↦ ?_
  have hentry : ‖basebandChannelVec F0 F ΘBar (g u) m‖ ≤ C * ∑ n : Fin N, ‖g u n‖ := by
    rw [basebandChannelVec_apply, hbeam, Finset.mul_sum]
    calc ‖∑ n : Fin N, star (simCascadePrefix F0 F (fun j ↦ phaseShiftMatrix (θ j))
            L le_rfl n m) * g u n‖
        ≤ ∑ n : Fin N, ‖star (simCascadePrefix F0 F (fun j ↦ phaseShiftMatrix (θ j))
            L le_rfl n m) * g u n‖ := norm_sum_le _ _
      _ ≤ ∑ n : Fin N, C * ‖g u n‖ := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [norm_mul, norm_star]
          exact mul_le_mul_of_nonneg_right (hC θ n m) (norm_nonneg _)
  have hsum_nn : 0 ≤ C * ∑ n : Fin N, ‖g u n‖ :=
    mul_nonneg hC_nn (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  exact sq_le_sq' (by linarith [norm_nonneg (basebandChannelVec F0 F ΘBar (g u) m), hsum_nn])
    hentry

/-- **Bounded monotone convergence**: every monotonically non-decreasing sequence of objective
values bounded above converges to a finite limit. -/
theorem tendsto_of_monotone_of_bddAbove {obj : ℕ → ℝ}
    (hMono : Monotone obj) (hBdd : BddAbove (Set.range obj)) :
    ∃ L_lim : ℝ, Tendsto obj atTop (𝓝 L_lim) :=
  ⟨⨆ n, obj n, tendsto_atTop_ciSup hMono hBdd⟩

/-- Guarded single-layer update returning `Function.update ΘBar l Θcand` if `Θcand` is unit-modulus
diagonal and improves `sumPathGain`, and keeping `ΘBar` otherwise. -/
noncomputable def alg1GuardedStep {U L N M : ℕ} (ξ : ℝ)
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin U → Fin N → ℂ)
    (l : Fin (L + 1)) (Θcand : Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ) :
    Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ :=
  let Θ' := Function.update ΘBar l Θcand
  if sumPathGain (fun u ↦ detBasebandChannelVec ξ F0 F ΘBar (g u)) ≤
      sumPathGain (fun u ↦ detBasebandChannelVec ξ F0 F Θ' (g u)) then
    Θ'
  else ΘBar

/-- Guarded Algorithm 1 layer updates are unconditionally monotone non-decreasing in
`sumPathGain`. -/
theorem sumPathGain_step_guarded_mono {U L N M : ℕ} (ξ : ℝ)
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin U → Fin N → ℂ)
    (l : Fin (L + 1)) (Θcand : Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ) :
    sumPathGain (fun u ↦ detBasebandChannelVec ξ F0 F ΘBar (g u)) ≤
      sumPathGain (fun u ↦
        detBasebandChannelVec ξ F0 F (alg1GuardedStep ξ F0 F g l Θcand ΘBar) (g u)) := by
  dsimp only [alg1GuardedStep]
  split_ifs with h
  · exact h
  · exact le_rfl

/-- Single-user ($U = 1$), single-RF-chain ($M = 1$) coherent phase-alignment layer update for
Algorithm 1 at layer `l`: sets $\overline{\mathbf{\Theta}}^{(l)} =
\mathbf{Diag}(\mathrm{e}^{-\jmath \arg(\overline{\ddot{h}_{\mathrm{c},0,n}^{(l)}}
\ddot{v}_{\mathrm{c},0,n}^{(l)})})$ matching eqs. (22)–(23) when $U = M = 1$. -/
noncomputable def alg1SingleUserLayerUpdate {L N : ℕ} (ξ : ℝ)
    (F0 : Matrix (Fin N) (Fin 1) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin N → ℂ) (l : Fin (L + 1))
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ) :
    Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ :=
  let hLeft := alg1LeftVec ξ F ΘBar g l
  let vRight := alg1RightVec ξ F0 F ΘBar (Pi.single 0 1) l
  Function.update ΘBar l
    (phaseShiftMatrix fun n ↦ -Complex.arg (star (hLeft n) * vRight n))

/-- A single full sweep of Algorithm 1 across layers `0, 1, ..., L` for $U = 1, M = 1$. -/
noncomputable def alg1SingleUserSweep {L N : ℕ} (ξ : ℝ)
    (F0 : Matrix (Fin N) (Fin 1) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin N → ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ) :
    Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ :=
  (List.finRange (L + 1)).foldl
    (fun acc l ↦ alg1SingleUserLayerUpdate ξ F0 F g l acc) ΘBar

/-- `alg1SingleUserLayerUpdate` preserves unit-modulus diagonality across all layers. -/
theorem isUnitModulusDiag_alg1SingleUserLayerUpdate {L N : ℕ} (ξ : ℝ)
    (F0 : Matrix (Fin N) (Fin 1) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin N → ℂ) (l : Fin (L + 1))
    {ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ}
    (hΘ : ∀ j, isUnitModulusDiag (ΘBar j)) (j : Fin (L + 1)) :
    isUnitModulusDiag (alg1SingleUserLayerUpdate ξ F0 F g l ΘBar j) := by
  dsimp only [alg1SingleUserLayerUpdate]
  by_cases hjl : j = l
  · subst hjl
    rw [Function.update_self]
    exact isUnitModulusDiag_phaseShiftMatrix _
  · rw [Function.update_of_ne hjl]
    exact hΘ j

/-- Single-user ($U = 1, M = 1$) layer update `alg1SingleUserLayerUpdate` is unconditionally
monotone non-decreasing in `sumPathGain`. -/
theorem sumPathGain_alg1SingleUserLayerUpdate_mono {L N : ℕ} (ξ : ℝ)
    (F0 : Matrix (Fin N) (Fin 1) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin N → ℂ) (l : Fin (L + 1))
    {ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ}
    (hΘ : ∀ j, isUnitModulusDiag (ΘBar j)) :
    sumPathGain (fun (_ : Fin 1) ↦ detBasebandChannelVec ξ F0 F ΘBar g) ≤
      sumPathGain (fun (_ : Fin 1) ↦
        detBasebandChannelVec ξ F0 F (alg1SingleUserLayerUpdate ξ F0 F g l ΘBar) g) := by
  let ΘNew := alg1SingleUserLayerUpdate ξ F0 F g l ΘBar
  have hleft : alg1LeftVec ξ F ΘNew g l = alg1LeftVec ξ F ΘBar g l :=
    alg1LeftVec_update_self ξ F ΘBar g l _
  have hright : alg1RightVec ξ F0 F ΘNew (Pi.single 0 1) l =
      alg1RightVec ξ F0 F ΘBar (Pi.single 0 1) l :=
    alg1RightVec_update_self ξ F0 F ΘBar (Pi.single 0 1) l _
  rw [sumPathGain_detBasebandChannelVec_eq_layer_split ξ F0 F ΘBar (fun _ ↦ g) l,
    sumPathGain_detBasebandChannelVec_eq_layer_split ξ F0 F ΘNew (fun _ ↦ g) l]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ξ)
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hleft, hright]
  dsimp only [ΘNew, alg1SingleUserLayerUpdate]
  rw [Function.update_self]
  exact singleUser_prob3a_mono _ _ (hΘ l)

/-- A full sweep `alg1SingleUserSweep` preserves unit-modulus diagonality and monotonically
non-decreases `sumPathGain`. -/
theorem sumPathGain_alg1SingleUserSweep_mono {L N : ℕ} (ξ : ℝ)
    (F0 : Matrix (Fin N) (Fin 1) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin N → ℂ)
    {ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ}
    (hΘ : ∀ j, isUnitModulusDiag (ΘBar j)) :
    (∀ j, isUnitModulusDiag (alg1SingleUserSweep ξ F0 F g ΘBar j)) ∧
      sumPathGain (fun (_ : Fin 1) ↦ detBasebandChannelVec ξ F0 F ΘBar g) ≤
        sumPathGain (fun (_ : Fin 1) ↦
          detBasebandChannelVec ξ F0 F (alg1SingleUserSweep ξ F0 F g ΘBar) g) := by
  have hfold : ∀ (ls : List (Fin (L + 1))) (acc : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ),
      (∀ j, isUnitModulusDiag (acc j)) →
      (∀ j, isUnitModulusDiag (ls.foldl (fun a l ↦ alg1SingleUserLayerUpdate ξ F0 F g l a) acc j)) ∧
        sumPathGain (fun (_ : Fin 1) ↦ detBasebandChannelVec ξ F0 F acc g) ≤
          sumPathGain (fun (_ : Fin 1) ↦ detBasebandChannelVec ξ F0 F
            (ls.foldl (fun a l ↦ alg1SingleUserLayerUpdate ξ F0 F g l a) acc) g) := by
    intro ls
    induction ls with
    | nil =>
        intro acc hacc
        exact ⟨hacc, le_rfl⟩
    | cons l ls ih =>
        intro acc hacc
        have hstep_diag := fun j ↦ isUnitModulusDiag_alg1SingleUserLayerUpdate ξ F0 F g l hacc j
        have hstep_le := sumPathGain_alg1SingleUserLayerUpdate_mono ξ F0 F g l hacc
        obtain ⟨hrest_diag, hrest_le⟩ := ih (alg1SingleUserLayerUpdate ξ F0 F g l acc) hstep_diag
        exact ⟨hrest_diag, hstep_le.trans hrest_le⟩
  exact hfold (List.finRange (L + 1)) ΘBar hΘ

/-- Unconditional monotone convergence of iterated `alg1SingleUserSweep` iterates for $U = 1,
M = 1$. -/
theorem tendsto_sumPathGain_alg1SingleUserSweep {L N : ℕ} (ξ : ℝ)
    (F0 : Matrix (Fin N) (Fin 1) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin N → ℂ)
    {Θ₀ : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ}
    (hΘ₀ : ∀ j, isUnitModulusDiag (Θ₀ j)) :
    ∃ L_lim : ℝ,
      Tendsto (fun t : ℕ ↦
        sumPathGain (fun (_ : Fin 1) ↦
          detBasebandChannelVec ξ F0 F ((alg1SingleUserSweep ξ F0 F g)^[t] Θ₀) g))
        atTop (𝓝 L_lim) := by
  let seq : ℕ → Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ :=
    fun t ↦ (alg1SingleUserSweep ξ F0 F g)^[t] Θ₀
  have hdiag : ∀ t j, isUnitModulusDiag (seq t j) := by
    intro t
    induction t with
    | zero => exact hΘ₀
    | succ t ih =>
        dsimp only [seq]
        rw [Function.iterate_succ_apply']
        exact (sumPathGain_alg1SingleUserSweep_mono ξ F0 F g ih).1
  have hmono : Monotone fun t : ℕ ↦
      sumPathGain (fun (_ : Fin 1) ↦ detBasebandChannelVec ξ F0 F (seq t) g) := by
    refine monotone_nat_of_le_succ fun t ↦ ?_
    have hsucc : seq (t + 1) = alg1SingleUserSweep ξ F0 F g (seq t) := by
      dsimp only [seq]
      rw [Function.iterate_succ_apply']
    rw [hsucc]
    exact (sumPathGain_alg1SingleUserSweep_mono ξ F0 F g (hdiag t)).2
  obtain ⟨B, hB⟩ := sumPathGain_le_bound ξ F0 F (fun (_ : Fin 1) ↦ g)
  have hbdd : BddAbove (Set.range fun t : ℕ ↦
      sumPathGain (fun (_ : Fin 1) ↦ detBasebandChannelVec ξ F0 F (seq t) g)) :=
    ⟨B, fun _ ⟨t, ht⟩ ↦ ht ▸ hB (seq t) (hdiag t)⟩
  exact tendsto_of_monotone_of_bddAbove hmono hbdd

/-- Spectral Rayleigh quotient bound for any Hermitian matrix `A : Matrix (Fin N) (Fin N) ℂ`:
$\mathrm{Re}(v^{\mathrm{H}} A v) \le (\max_i \lambda_i(A)) \|v\|^2$ for every $v \in \mathbb{C}^N$,
linking the maximal eigenvalue of $\mathbf{Z}^{\mathrm{H}}\mathbf{Z}$ in Algorithm 1 line 18 to
the spectral decomposition `Matrix.IsHermitian.eigenvalues`. -/
theorem rayleigh_le_maxEigenvalue {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {μMax : ℝ} (hEig : ∀ i : Fin N, hA.eigenvalues i ≤ μMax)
    (v : Fin N → ℂ) :
    Complex.re (star v ⬝ᵥ (A *ᵥ v)) ≤ μMax * ∑ n : Fin N, ‖v n‖ ^ 2 := by
  let U : Matrix (Fin N) (Fin N) ℂ := hA.eigenvectorUnitary
  have hspec := hA.spectral_theorem
  have hU_unit : U * star U = 1 := by
    simp [U, Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.prop]
  have hA_eq : A = U * Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hspec
  let w : Fin N → ℂ := (star U) *ᵥ v
  have hw_star : star w = (star v) ᵥ* U := by
    dsimp [w]
    rw [Matrix.star_mulVec, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  have hquad : star v ⬝ᵥ (A *ᵥ v) =
      ∑ i : Fin N, ((hA.eigenvalues i * ‖w i‖ ^ 2 : ℝ) : ℂ) := by
    have hmul : A *ᵥ v = U *ᵥ (Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) *ᵥ w) := by
      dsimp only [w]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      exact congrArg (· *ᵥ v) hA_eq
    have hdot : star v ⬝ᵥ (A *ᵥ v) =
        star w ⬝ᵥ (Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) *ᵥ w) := by
      rw [hmul, Matrix.dotProduct_mulVec, ← hw_star]
    rw [hdot]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnorm : star (w i) * (w i) = ((‖w i‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, ← Complex.star_def]
    calc star (w i) * ((hA.eigenvalues i : ℂ) * w i)
        = (hA.eigenvalues i : ℂ) * (star (w i) * w i) := by ring
      _ = ((hA.eigenvalues i * ‖w i‖ ^ 2 : ℝ) : ℂ) := by
          rw [hnorm, Complex.ofReal_mul]
  have hnorm_eq : ∑ i : Fin N, ‖w i‖ ^ 2 = ∑ n : Fin N, ‖v n‖ ^ 2 := by
    have hc : ∑ i : Fin N, ((‖w i‖ ^ 2 : ℝ) : ℂ) = ∑ n : Fin N, ((‖v n‖ ^ 2 : ℝ) : ℂ) := by
      have hw_dot : star w ⬝ᵥ w = star v ⬝ᵥ v := by
        rw [hw_star, ← Matrix.dotProduct_mulVec]
        dsimp [w]
        rw [Matrix.mulVec_mulVec, hU_unit, Matrix.one_mulVec]
      have hLHS : star w ⬝ᵥ w = ∑ i : Fin N, ((‖w i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, ← Complex.star_def]
      have hRHS : star v ⬝ᵥ v = ∑ n : Fin N, ((‖v n‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, ← Complex.star_def]
      rw [← hLHS, ← hRHS, hw_dot]
    have hre := congrArg Complex.re hc
    rw [Complex.re_sum, Complex.re_sum] at hre
    calc ∑ i : Fin N, ‖w i‖ ^ 2
        = ∑ i : Fin N, ((‖w i‖ ^ 2 : ℝ) : ℂ).re := by
            refine Finset.sum_congr rfl fun i _ ↦ (Complex.ofReal_re _).symm
      _ = ∑ n : Fin N, ((‖v n‖ ^ 2 : ℝ) : ℂ).re := hre
      _ = ∑ n : Fin N, ‖v n‖ ^ 2 := by
            refine Finset.sum_congr rfl fun n _ ↦ Complex.ofReal_re _
  have hre : Complex.re (star v ⬝ᵥ (A *ᵥ v)) = ∑ i : Fin N, hA.eigenvalues i * ‖w i‖ ^ 2 := by
    rw [hquad, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_re _
  rw [hre, ← hnorm_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (hEig i) (sq_nonneg _)

private def cexZMatrix : Matrix (Fin 2) (Fin 3) ℂ :=
  !![(2 : ℂ), 1, -3; 1, 2, 3]

private def cexEigVec : Fin 3 → ℂ := ![-1, 1, 6]

private def cexThetaPrev : Fin 3 → ℂ := ![1, 1, 1]

private noncomputable def cexThetaProj : Fin 3 → ℂ := fun n ↦ unitModulusPhase (cexEigVec n)

private lemma cexThetaProj_eq : cexThetaProj = ![-1, 1, 1] := by
  ext n
  fin_cases n
  · simp only [cexThetaProj, cexEigVec, unitModulusPhase_def]
    change Complex.exp (Complex.I * (Complex.arg (-1 : ℂ) : ℂ)) = -1
    rw [Complex.arg_neg_one, mul_comm]
    exact Complex.exp_pi_mul_I
  · simp only [cexThetaProj, cexEigVec, unitModulusPhase_def]
    change Complex.exp (Complex.I * (Complex.arg (1 : ℂ) : ℂ)) = 1
    rw [Complex.arg_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  · simp only [cexThetaProj, cexEigVec, unitModulusPhase_def]
    change Complex.exp (Complex.I * (Complex.arg ((6 : ℝ) : ℂ) : ℂ)) = 1
    rw [Complex.arg_ofReal_of_nonneg (by norm_num), Complex.ofReal_zero, mul_zero,
      Complex.exp_zero]

/-- **Multi-user ($U \ge 2$) counterexample to unguarded rank-1 phase projection monotonicity**:
for $U = 2, N = 3$ and $\mathbf{Z} = \begin{pmatrix} 2 & 1 & -3 \\ 1 & 2 & 3 \end{pmatrix}$,
$\boldsymbol{\mu} = (-1, 1, 6)^{\mathrm{T}}$ is the principal eigenvector of
$\mathbf{Z}^{\mathrm{H}}\mathbf{Z}$ with strict maximal eigenvalue $\lambda_{\max} = 19$
(satisfying $v^{\mathrm{H}}(\mathbf{Z}^{\mathrm{H}}\mathbf{Z})v \le 19 \|v\|^2$ for all
$v \in \mathbb{C}^3$), yet replacing $\boldsymbol{\theta}_{\mathrm{prev}} = (1, 1, 1)^{\mathrm{T}}$
(objective $36$) by the entrywise phase projection $\mathrm{e}^{\jmath \angle \boldsymbol{\mu}} =
(-1, 1, 1)^{\mathrm{T}}$ strictly decreases $\|\mathbf{Z}\boldsymbol{\theta}\|^2$ to $32$. -/
theorem counterexample_multiuser_rank1_nonmono :
    ∃ (Z : Matrix (Fin 2) (Fin 3) ℂ) (μ θPrev : Fin 3 → ℂ),
      μ ≠ 0 ∧
      (∀ n, ‖θPrev n‖ = 1) ∧
      (∀ n, ‖unitModulusPhase (μ n)‖ = 1) ∧
      ((Zᴴ * Z) *ᵥ μ = (19 : ℂ) • μ) ∧
      (∀ v : Fin 3 → ℂ,
        Complex.re (star v ⬝ᵥ ((Zᴴ * Z) *ᵥ v)) ≤ 19 * ∑ n : Fin 3, ‖v n‖ ^ 2) ∧
      (∑ u : Fin 2, ‖(Z *ᵥ (fun n ↦ unitModulusPhase (μ n))) u‖ ^ 2 <
        ∑ u : Fin 2, ‖(Z *ᵥ θPrev) u‖ ^ 2) := by
  refine ⟨cexZMatrix, cexEigVec, cexThetaPrev, ?_, ?_,
    fun n ↦ norm_unitModulusPhase (cexEigVec n), ?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    norm_num [cexEigVec] at h0
  · intro n
    fin_cases n <;> simp [cexThetaPrev]
  · ext n
    fin_cases n <;>
      simp only [cexZMatrix, cexEigVec, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_two, Fin.sum_univ_three,
        Pi.smul_apply, smul_eq_mul] <;>
      norm_num
  · intro v
    have h1 : Complex.re (star v ⬝ᵥ ((cexZMatrixᴴ * cexZMatrix) *ᵥ v)) =
        ∑ u : Fin 2, ‖(cexZMatrix *ᵥ v) u‖ ^ 2 := by
      have hc :
          star v ⬝ᵥ ((cexZMatrixᴴ * cexZMatrix) *ᵥ v) =
            ∑ u : Fin 2, ((‖(cexZMatrix *ᵥ v) u‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Pi.star_apply, Fin.sum_univ_two, Fin.sum_univ_three, Complex.sq_norm,
          Complex.normSq_eq_conj_mul_self, ← Complex.star_def, star_add, star_mul]
        ring
      rw [hc, Complex.re_sum]
      refine Finset.sum_congr rfl fun u _ ↦ Complex.ofReal_re _
    have hv0 : (cexZMatrix *ᵥ v) 0 = (2 : ℂ) * v 0 + v 1 - 3 * v 2 := by
      simp only [cexZMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      norm_num [Matrix.of_apply]
      ring
    have hv1 : (cexZMatrix *ᵥ v) 1 = v 0 + (2 : ℂ) * v 1 + 3 * v 2 := by
      simp only [cexZMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      norm_num [Matrix.of_apply]
    have hquad :
        Complex.re (star v ⬝ᵥ ((cexZMatrixᴴ * cexZMatrix) *ᵥ v)) =
          ‖(2 : ℂ) * v 0 + v 1 - 3 * v 2‖ ^ 2 + ‖v 0 + (2 : ℂ) * v 1 + 3 * v 2‖ ^ 2 := by
      rw [h1, Fin.sum_univ_two, hv0, hv1]
    have hdiff :
        19 * ∑ n : Fin 3, ‖v n‖ ^ 2 -
          Complex.re (star v ⬝ᵥ ((cexZMatrixᴴ * cexZMatrix) *ᵥ v)) =
        5 * ‖v 0 + v 1‖ ^ 2 + ‖(3 : ℂ) * v 0 - 3 * v 1 + v 2‖ ^ 2 := by
      rw [hquad, Fin.sum_univ_three]
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.sub_re,
        Complex.mul_re, Complex.mul_im, Complex.add_im, Complex.sub_im,
        Complex.re_ofNat, Complex.im_ofNat]
      ring
    have hnonneg : 0 ≤ 5 * ‖v 0 + v 1‖ ^ 2 + ‖(3 : ℂ) * v 0 - 3 * v 1 + v 2‖ ^ 2 := by
      positivity
    linarith
  · have hproj :
        ∑ u : Fin 2, ‖(cexZMatrix *ᵥ (fun n ↦ unitModulusPhase (cexEigVec n))) u‖ ^ 2 = 32 := by
      change ∑ u : Fin 2, ‖(cexZMatrix *ᵥ cexThetaProj) u‖ ^ 2 = 32
      rw [cexThetaProj_eq]
      simp only [Fin.sum_univ_two, Fin.sum_univ_three, cexZMatrix,
        Matrix.mulVec, dotProduct]
      norm_num
    have hprev :
        ∑ u : Fin 2, ‖(cexZMatrix *ᵥ cexThetaPrev) u‖ ^ 2 = 36 := by
      simp only [Fin.sum_univ_two, Fin.sum_univ_three, cexZMatrix, cexThetaPrev,
        Matrix.mulVec, dotProduct]
      norm_num
    linarith

end ConvergenceAndCounterexample

end Papers.arxiv_2502_11182
