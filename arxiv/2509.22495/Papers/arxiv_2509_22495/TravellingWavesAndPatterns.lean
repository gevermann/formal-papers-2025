module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S Coombes, H G E Meijer, "Synchrony in
   firing rate neural networks with multiple delays: A harmonic balance approach",
   arXiv:2509.22495, https://arxiv.org/abs/2509.22495. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2509_22495.HarmonicBalancePrimer
public import Papers.arxiv_2509_22495.KroneckerNodeHB
public import Papers.arxiv_2509_22495.NetworkModel
public import Papers.arxiv_2509_22495.RingAdjacencyLag
public import Papers.arxiv_2509_22495.RingFloquetHB

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic

/-!
# Delay Period-Shift Invariance, Travelling Waves, and Network Connectivity Structure

This module formalizes the remaining analytical structures from Sections 2 and 3.3 of
S. Coombes and H. G. E. Meijer, *"Synchrony in firing rate neural networks with multiple delays: A
harmonic balance approach"* (`arXiv:2509.22495`), under standard Lean axioms:

1. **Delay period-shift invariance (`τ ↦ τ + T`) in harmonic balance**:
   Invariance of the spectral delay operator `Γ(τ + T) = Γ(τ)` (`hbDelayGamma_add_period`),
   scalar primer residual (`primerHBResidual_add_period`), vector harmonic balance residual
   (`vecHBResidual_add_period`), and distance-step ring harmonic balance residual under
   `τ_inter ↦ τ_inter + T` (`ringSyncHBResidual_ofRingDelayStep_add_period`).
2. **Discrete travelling-wave reduction and phase-shifted harmonic balance**:
   Exact reduction of discrete rotating/travelling waves `u_i(t) = u_TW(t + q i T / N)` on an
   `N`-node ring to a single-node multi-delay system with shifted delays `τ_k - q k T / N`
   (`ofRing_solves_travellingWave_iff`), together with the harmonic balance phase-shift
   factorization (`hbDelayGamma_sub_travellingWaveShift`).
3. **Graph Laplacian and normalized distance-dependent connectivity**:
   Zero row-sum property and synchronous steady-state existence for graph Laplacian coupling
   (`graphLaplacian`, `sum_graphLaplacian_eq_zero`, `exists_syncSteadyState_of_graphLaplacian`),
   row-sum normalization for distance-dependent ring weights (`normalizedRingWeight`,
   `sum_normalizedRingWeight_eq`), and orthogonal decomposition into the `q = 0` synchronous
   subspace and `q ≠ 0` zero-sum transverse modes (`ringEigenMatrix_apply_zero_right`,
   `sum_ringEigenMatrix_col_eq_zero`).
4. **Genuine-carrier `N = 7` ring delay-step counterexample**:
   Constructs `ringErrataNet7 : WilsonCowanNetwork 7` via `WilsonCowanNetwork.ofRing` satisfying
   `IsPosParams` and proving `ringErrataNet7_delay_sub_counterexample` for `τ_j - τ_{j-1}`.

## Main declarations

- `Papers.arxiv_2509_22495.hbDelayGamma_add_period`,
  `Papers.arxiv_2509_22495.primerHBResidual_add_period`,
  `Papers.arxiv_2509_22495.vecHBResidual_add_period`,
  `Papers.arxiv_2509_22495.ringSyncHBResidual_ofRingDelayStep_add_period`.
- `Papers.arxiv_2509_22495.travellingWaveTrajectory`,
  `Papers.arxiv_2509_22495.SolvesTravellingWaveReduced`,
  `Papers.arxiv_2509_22495.ofRing_solves_travellingWave_iff`,
  `Papers.arxiv_2509_22495.hbDelayGamma_sub_travellingWaveShift`.
- `Papers.arxiv_2509_22495.graphLaplacian`,
  `Papers.arxiv_2509_22495.sum_graphLaplacian_eq_zero`,
  `Papers.arxiv_2509_22495.exists_syncSteadyState_of_graphLaplacian`,
  `Papers.arxiv_2509_22495.normalizedRingWeight`,
  `Papers.arxiv_2509_22495.sum_normalizedRingWeight_eq`,
  `Papers.arxiv_2509_22495.ringEigenMatrix_apply_zero_right`,
  `Papers.arxiv_2509_22495.sum_ringEigenMatrix_col_eq_zero`,
  `Papers.arxiv_2509_22495.ringEigenMatrix_mulVec_const_of_transverse_zero`.
- `Papers.arxiv_2509_22495.ringErrataNet7`,
  `Papers.arxiv_2509_22495.ringErrataNet7_isPosParams`,
  `Papers.arxiv_2509_22495.ringErrataNet7_delay_sub_counterexample`.

## Source correspondence

From `mnaHarmonicBalance.tex`:
- Section 2 (line 96, graph Laplacian coupling): `graphLaplacian`, `sum_graphLaplacian_eq_zero`,
  `exists_syncSteadyState_of_graphLaplacian`.
- Section 3.3.1 (Fig. 2 caption, line 435, `τ_inter → T + τ_inter`): `hbDelayGamma_add_period`,
  `primerHBResidual_add_period`, `vecHBResidual_add_period`,
  `ringSyncHBResidual_ofRingDelayStep_add_period`.
- Section 3.3.1 (line 457, phase-shifted harmonic balance for travelling waves):
  `travellingWaveTrajectory`, `SolvesTravellingWaveReduced`, `ofRing_solves_travellingWave_iff`,
  `hbDelayGamma_sub_travellingWaveShift`.
- Section 3.3.1 (line 426) & Section 3.3.2 (lines 473, 496): `normalizedRingWeight`,
  `sum_normalizedRingWeight_eq`, `ringEigenMatrix_apply_zero_right`,
  `sum_ringEigenMatrix_col_eq_zero`.

## Formalization Notes

- Section 3.3 (line 419): `ringErrataNet7` and `ringErrataNet7_delay_sub_counterexample` provide a
  concrete 7-node ring network satisfying `WilsonCowanNetwork.IsPosParams` where `τ_j - τ_{j-1}`
  changes sign across `N / 2`.
-/

@[expose] public section

namespace Papers.arxiv_2509_22495

open scoped Kronecker Matrix

/-! ### Section 1: Delay Period-Shift Invariance in Harmonic Balance -/

/-- Spectral delay operator invariance under period shift: `Γ(τ + T) = Γ(τ)` for all `M, T, τ`. -/
theorem hbDelayGamma_add_period (M : ℕ) (T τ : ℝ) :
    hbDelayGamma M T (τ + T) = hbDelayGamma M T τ := by
  ext n m
  rw [hbDelayGamma_apply, hbDelayGamma_apply]
  by_cases hnm : n = m
  · subst hnm
    simp only [↓reduceIte]
    by_cases hT : T = 0
    · subst hT; simp
    · have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
      have hexp :
          -Complex.I * (modeFreq M T n : ℂ) * ((τ + T : ℝ) : ℂ) =
            -Complex.I * (modeFreq M T n : ℂ) * (τ : ℂ) +
              (-(modeIndex M n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [modeFreq_def, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_mul,
          Complex.ofReal_ofNat, Complex.ofReal_intCast]
        field_simp [hTc]
        ring
      rw [hexp, Complex.exp_add, ← Int.cast_neg, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · simp [hnm]

private lemma hbDelayGamma_add_nat_mul_period (M : ℕ) (T τ : ℝ) (d : ℕ) :
    hbDelayGamma M T (τ + (d : ℝ) * T) = hbDelayGamma M T τ := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h : τ + ((d + 1 : ℕ) : ℝ) * T = (τ + (d : ℝ) * T) + T := by push_cast; ring
    rw [h, hbDelayGamma_add_period, ih]

/-- Scalar primer harmonic balance residual is invariant under shifting delay `τ ↦ τ + T`. -/
theorem primerHBResidual_add_period (M : ℕ) (β w I τ T : ℝ) (X : Fin (2 * M + 1) → ℝ) :
    primerHBResidual M β w I (τ + T) T X = primerHBResidual M β w I τ T X := by
  ext n
  rw [primerHBResidual_def, primerHBResidual_def]
  dsimp only
  rw [hbDelayGamma_add_period]

/-- Vector harmonic balance residual is invariant under shifting delay `τ ↦ τ + T`. -/
theorem vecHBResidual_add_period (M p : ℕ)
    (G : (Fin p → ℝ) → (Fin p → ℝ) → (Fin p → ℝ))
    (τ T : ℝ) (X : Fin (2 * M + 1) × Fin p → ℝ) :
    vecHBResidual M p G (τ + T) T X = vecHBResidual M p G τ T X := by
  ext ⟨n, α⟩
  rw [vecHBResidual_def, vecHBResidual_def]
  dsimp only
  have hkron : hbDelayGammaKron M p T (τ + T) = hbDelayGammaKron M p T τ := by
    ext ⟨a, i⟩ ⟨b, j⟩
    rw [hbDelayGammaKron_apply, hbDelayGammaKron_apply, hbDelayGamma_add_period]
  rw [hkron]

/-- Ring synchronous multi-delay harmonic balance residual for distance-step delays
`τ_k = dist(k, 0) * τ_inter` is invariant under `τ_inter ↦ τ_inter + T`. -/
theorem ringSyncHBResidual_ofRingDelayStep_add_period (M N : ℕ) [NeZero N]
    (κ β Iu Iv wuu wvu wuv wvv τ₀ ε τInter T : ℝ) (wProf : ℕ → ℝ)
    (X : Fin (2 * M + 1) × Fin 2 → ℝ) :
    multiDelayVecHBResidual M 2 N (ringSyncRHS N κ β Iu Iv wuu wvu wuv wvv ε wProf)
        (fun k : Fin N ↦ if k = 0 then τ₀ else (ringDist N k 0 : ℝ) * (τInter + T)) T X =
      multiDelayVecHBResidual M 2 N (ringSyncRHS N κ β Iu Iv wuu wvu wuv wvv ε wProf)
        (fun k : Fin N ↦ if k = 0 then τ₀ else (ringDist N k 0 : ℝ) * τInter) T X := by
  ext ⟨n, α⟩
  rw [multiDelayVecHBResidual_def, multiDelayVecHBResidual_def]
  dsimp only
  have hkron : ∀ k : Fin N,
      hbDelayGammaKron M 2 T (if k = 0 then τ₀ else (ringDist N k 0 : ℝ) * (τInter + T)) =
        hbDelayGammaKron M 2 T (if k = 0 then τ₀ else (ringDist N k 0 : ℝ) * τInter) := by
    intro k
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      have hmul : (ringDist N k 0 : ℝ) * (τInter + T) =
          (ringDist N k 0 : ℝ) * τInter + (ringDist N k 0 : ℝ) * T := by ring
      rw [hmul]
      ext ⟨a, i⟩ ⟨b, j⟩
      rw [hbDelayGammaKron_apply, hbDelayGammaKron_apply, hbDelayGamma_add_nat_mul_period]
  simp_rw [hkron]

/-! ### Section 2: Discrete Travelling Waves and Phase-Shifted Harmonic Balance -/

/-- Discrete travelling-wave trajectory of wavenumber `q : Fin N` and period `T`:
`u_i(t) = f(t + q i T / N)`. -/
noncomputable def travellingWaveTrajectory (N : ℕ) (q : Fin N) (T : ℝ) (f : ℝ → ℝ)
    (i : Fin N) (t : ℝ) : ℝ :=
  f (t + (q : ℝ) * (i : ℝ) * T / (N : ℝ))

/-- Unfolding lemma for `travellingWaveTrajectory`. -/
lemma travellingWaveTrajectory_def (N : ℕ) (q : Fin N) (T : ℝ) (f : ℝ → ℝ)
    (i : Fin N) (t : ℝ) :
    travellingWaveTrajectory N q T f i t = f (t + (q : ℝ) * (i : ℝ) * T / (N : ℝ)) := rfl

/-- Reduced single-node multi-delay DDE for a travelling wave of wavenumber `q` with shifted
effective delays `τ_k - q k T / N`. -/
def SolvesTravellingWaveReduced (N : ℕ) [NeZero N]
    (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c T : ℝ) (wProf : ℕ → ℝ) (q : Fin N)
    (uTW vTW : ℝ → ℝ) : Prop :=
  ∀ s : ℝ,
    HasDerivAt uTW
      (-uTW s + activation β
        (Iu + wuu * uTW (s - τ₀) - wvu * vTW (s - τ₀) +
          ε * ∑ k : Fin N, wProf (ringDist N k 0) *
            uTW (s - (ringDelayAt N τ₀ c k - (q : ℝ) * (k : ℝ) * T / (N : ℝ))))) s ∧
    HasDerivAt vTW
      ((-vTW s + activation β
        (Iv + wuv * uTW (s - τ₀) - wvv * vTW (s - τ₀))) / κ) s

private lemma hasDerivAt_shift_iff (f : ℝ → ℝ) (f' θ t : ℝ) :
    HasDerivAt (fun s ↦ f (s + θ)) f' t ↔ HasDerivAt f f' (t + θ) := by
  constructor
  · intro h
    have hsub : HasDerivAt (fun r ↦ r - θ) 1 (t + θ) := by
      simpa using (hasDerivAt_id (t + θ)).sub_const θ
    have h' : HasDerivAt (fun s ↦ f (s + θ)) f' (t + θ - θ) := by
      rwa [add_sub_cancel_right]
    have hcomp := h'.comp (t + θ) hsub
    have hfn : ((fun s ↦ f (s + θ)) ∘ fun r ↦ r - θ) = f := by
      ext r; simp
    rw [hfn, mul_one] at hcomp
    exact hcomp
  · intro h
    have hadd : HasDerivAt (fun s ↦ s + θ) 1 t := by
      simpa using (hasDerivAt_id t).add_const θ
    have hcomp := h.comp t hadd
    simpa [Function.comp_def] using hcomp

private lemma periodic_sub_nat_mul_tw {f : ℝ → ℝ} {T : ℝ} (hf : Function.Periodic f T)
    (n : ℕ) (x : ℝ) : f (x - (n : ℝ) * T) = f x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have h : x - ((n + 1 : ℕ) : ℝ) * T = (x - T) - (n : ℝ) * T := by push_cast; ring
    rw [h, ih, ← hf (x - T), sub_add_cancel]

/-- Exact travelling-wave reduction for circulant ring networks: for a `T`-periodic excitatory
profile `uTW` and inhibitory profile `vTW`, the discrete rotating wave
`u_i(t) = uTW(t + q i T / N)`, `v_i(t) = vTW(t + q i T / N)` solves the full `N`-node ring
network iff `(uTW, vTW)` solves the single-node multi-delay system with shifted delays
`τ_k - q k T / N`. -/
theorem ofRing_solves_travellingWave_iff (N : ℕ) [NeZero N]
    (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c T : ℝ) (wProf : ℕ → ℝ) (q : Fin N)
    (uTW vTW : ℝ → ℝ) (huPer : Function.Periodic uTW T) :
    (WilsonCowanNetwork.ofRing N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf).Solves
        (travellingWaveTrajectory N q T uTW) (travellingWaveTrajectory N q T vTW) ↔
      SolvesTravellingWaveReduced N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c T wProf q uTW vTW := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  set θ : Fin N → ℝ := fun i ↦ (q : ℝ) * (i : ℝ) * T / (N : ℝ)
  have hsum : ∀ (i : Fin N) (t : ℝ),
      ∑ j : Fin N, wProf (ringDist N i j) *
        travellingWaveTrajectory N q T uTW j
          (t - if i = j then τ₀ else (ringDist N i j : ℝ) / c) =
      ∑ k : Fin N, wProf (ringDist N k 0) *
        uTW ((t + θ i) - (ringDelayAt N τ₀ c k - (q : ℝ) * (k : ℝ) * T / (N : ℝ))) := by
    intro i t
    refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun j ↦ ?_
    simp only [Equiv.subRight_apply, travellingWaveTrajectory_def]
    rw [ringDist_eq_ringDist_sub_zero N i j]
    congr 1
    set k : Fin N := j - i
    have hj_eq : j = i + k := by simp [k]
    have hdelay_eq :
        (if i = j then τ₀ else (ringDist N (j - i) 0 : ℝ) / c) = ringDelayAt N τ₀ c k := by
      by_cases hij : i = j
      · subst hij; simp [k]
      · have hk0 : k ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
        simp [hij, ringDelayAt_of_ne_zero N τ₀ c hk0, k]
    rw [hdelay_eq]
    have hθ_rel :
        uTW (t - ringDelayAt N τ₀ c k + (q : ℝ) * (j : ℝ) * T / (N : ℝ)) =
          uTW (t + θ i - (ringDelayAt N τ₀ c k - (q : ℝ) * (k : ℝ) * T / (N : ℝ))) := by
      have hj_val : (j : ℕ) = ((i : ℕ) + (k : ℕ)) % N := by
        rw [hj_eq, Fin.val_add]
      by_cases hlt : (i : ℕ) + (k : ℕ) < N
      · have hj_nat : (j : ℕ) = (i : ℕ) + (k : ℕ) := by rw [hj_val, Nat.mod_eq_of_lt hlt]
        have hj_real : (j : ℝ) = (i : ℝ) + (k : ℝ) := by exact_mod_cast hj_nat
        congr 1; simp only [θ, hj_real]; ring
      · have hi_lt : (i : ℕ) < N := i.isLt
        have hk_lt : (k : ℕ) < N := k.isLt
        have hj_nat : (j : ℕ) = (i : ℕ) + (k : ℕ) - N := by
          rw [hj_val, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hj_real : (j : ℝ) = (i : ℝ) + (k : ℝ) - (N : ℝ) := by
          have h1 : (j : ℕ) + N = (i : ℕ) + (k : ℕ) := by omega
          have h2 : (j : ℝ) + (N : ℝ) = (i : ℝ) + (k : ℝ) := by exact_mod_cast h1
          linarith
        have harg :
            t - ringDelayAt N τ₀ c k + (q : ℝ) * (j : ℝ) * T / (N : ℝ) =
              (t + θ i - (ringDelayAt N τ₀ c k - (q : ℝ) * (k : ℝ) * T / (N : ℝ))) -
                ((q : ℕ) : ℝ) * T := by
          simp only [θ, hj_real]
          field_simp [hN_ne]
          ring
        rw [harg, periodic_sub_nat_mul_tw huPer]
    exact hθ_rel
  have hv_shift : ∀ (i : Fin N) (t : ℝ),
      travellingWaveTrajectory N q T uTW i (t - τ₀) = uTW ((t + θ i) - τ₀) ∧
      travellingWaveTrajectory N q T vTW i (t - τ₀) = vTW ((t + θ i) - τ₀) := fun i t ↦ by
    simp only [travellingWaveTrajectory_def, θ]; constructor <;> (congr 1; ring)
  constructor
  · intro hsol s
    have h0 := hsol 0 s
    have hsum0 := hsum 0 s
    have hθ0 : θ 0 = 0 := by simp [θ]
    rw [hθ0, add_zero] at hsum0
    simp only [WilsonCowanNetwork.ofRing_κ, WilsonCowanNetwork.ofRing_β,
      WilsonCowanNetwork.ofRing_Iu, WilsonCowanNetwork.ofRing_Iv, WilsonCowanNetwork.ofRing_wuu,
      WilsonCowanNetwork.ofRing_wvu, WilsonCowanNetwork.ofRing_wuv, WilsonCowanNetwork.ofRing_wvv,
      WilsonCowanNetwork.ofRing_τ₀, WilsonCowanNetwork.ofRing_ε, WilsonCowanNetwork.ofRing_w,
      WilsonCowanNetwork.ofRing_τ, Matrix.of_apply] at h0
    rw [hsum0] at h0
    have hfn0 : travellingWaveTrajectory N q T uTW 0 = uTW := by
      ext r; simp [travellingWaveTrajectory_def]
    have hfn1 : travellingWaveTrajectory N q T vTW 0 = vTW := by
      ext r; simp [travellingWaveTrajectory_def]
    rw [hfn0, hfn1] at h0
    exact h0
  · intro htw i t
    have hs := htw (t + θ i)
    simp only [WilsonCowanNetwork.ofRing_κ, WilsonCowanNetwork.ofRing_β,
      WilsonCowanNetwork.ofRing_Iu, WilsonCowanNetwork.ofRing_Iv, WilsonCowanNetwork.ofRing_wuu,
      WilsonCowanNetwork.ofRing_wvu, WilsonCowanNetwork.ofRing_wuv, WilsonCowanNetwork.ofRing_wvv,
      WilsonCowanNetwork.ofRing_τ₀, WilsonCowanNetwork.ofRing_ε, WilsonCowanNetwork.ofRing_w,
      WilsonCowanNetwork.ofRing_τ, Matrix.of_apply]
    change HasDerivAt (fun s ↦ uTW (s + θ i)) _ t ∧ HasDerivAt (fun s ↦ vTW (s + θ i)) _ t
    rw [hasDerivAt_shift_iff, hasDerivAt_shift_iff, hsum i t, (hv_shift i t).1, (hv_shift i t).2]
    exact hs

/-- Phase-shift decomposition of the spectral delay operator for travelling waves (Section 3.3.1):
shifting delay `τ ↦ τ - q k T / N` multiplies mode `m` of `Γ(τ)` by the spatial-temporal phase
factor `exp(2π i q k m / N)`. -/
theorem hbDelayGamma_sub_travellingWaveShift (M N : ℕ) [NeZero N] {T : ℝ} (hT : T ≠ 0)
    (τ : ℝ) (q k : Fin N) :
    hbDelayGamma M T (τ - (q : ℝ) * (k : ℝ) * T / (N : ℝ)) =
      hbDelayGamma M T τ *
        Matrix.diagonal (fun m : Fin (2 * M + 1) ↦
          Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) * (k : ℂ) *
            (modeIndex M m : ℂ) / (N : ℂ))) := by
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  ext n m
  rw [hbDelayGamma_apply, Matrix.mul_diagonal, hbDelayGamma_apply]
  by_cases hnm : n = m
  · subst hnm
    simp only [↓reduceIte, ← Complex.exp_add]
    congr 1
    simp only [modeFreq_def, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_natCast, Complex.ofReal_intCast]
    field_simp [hTc, hNc]
    ring
  · simp [hnm]

/-! ### Section 3: Graph Laplacian, Normalized Connectivity, and Synchronization Manifold -/

/-- Graph Laplacian connectivity matrix `w_{ij} = -a_{ij} + δ_{ij} ∑_k a_{ik}` (Section 2). -/
def graphLaplacian {N : ℕ} (a : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ -a i j + if i = j then ∑ k : Fin N, a i k else 0

/-- Every row of `graphLaplacian a` sums to `0`. -/
theorem sum_graphLaplacian_eq_zero {N : ℕ} (a : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    ∑ j : Fin N, graphLaplacian a i j = 0 := by
  simp only [graphLaplacian, Matrix.of_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, neg_add_cancel]

/-- Any Wilson-Cowan network with graph Laplacian coupling `net.w = graphLaplacian a` (with
`0 < net.β` and `0 ≤ net.wvv`) admits a synchronous steady state `(u₀, v₀) ∈ (0, 1)²`. -/
theorem exists_syncSteadyState_of_graphLaplacian {N : ℕ} (net : WilsonCowanNetwork N)
    (a : Matrix (Fin N) (Fin N) ℝ) (hw : net.w = graphLaplacian a)
    (hβ : 0 < net.β) (hwvv : 0 ≤ net.wvv) :
    ∃ u₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ v₀ ∈ Set.Ioo (0 : ℝ) 1,
      net.IsSyncSteadyState 0 u₀ v₀ := by
  cases N with
  | zero => exact net.exists_syncSteadyState 0 hβ hwvv
  | succ n =>
    have hrow : ∑ j : Fin (n + 1), net.w 0 j = 0 := by
      rw [hw]; exact sum_graphLaplacian_eq_zero a 0
    obtain ⟨u₀, hu₀, v₀, hv₀, hss⟩ :=
      net.exists_syncSteadyState (∑ j : Fin (n + 1), net.w 0 j) hβ hwvv
    rw [hrow] at hss
    exact ⟨u₀, hu₀, v₀, hv₀, hss⟩

/-- Normalized distance-dependent ring connectivity matrix
`w_{ij} = A (∑_k f(dist(k, 0)))⁻¹ f(dist(i, j))` (Sections 3.3.1 and 3.3.2). -/
noncomputable def normalizedRingWeight (N : ℕ) [NeZero N] (f : ℕ → ℝ) (A : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ A * (∑ k : Fin N, f (ringDist N k 0))⁻¹ * f (ringDist N i j)

/-- Whenever the profile sum `∑_k f(dist(k, 0))` is nonzero, every row of `normalizedRingWeight`
sums to `A` independently of `i` and `N`. -/
theorem sum_normalizedRingWeight_eq (N : ℕ) [NeZero N] (f : ℕ → ℝ) (A : ℝ)
    (hsum : ∑ k : Fin N, f (ringDist N k 0) ≠ 0) (i : Fin N) :
    ∑ j : Fin N, normalizedRingWeight N f A i j = A := by
  simp only [normalizedRingWeight, Matrix.of_apply, ← Finset.mul_sum]
  have hreidx : ∑ j : Fin N, f (ringDist N i j) = ∑ k : Fin N, f (ringDist N k 0) := by
    refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun j ↦ ?_
    simp only [Equiv.subRight_apply]
    rw [ringDist_eq_ringDist_sub_zero N i j]
  rw [hreidx, mul_assoc, inv_mul_cancel₀ hsum, mul_one]

/-- The `q = 0` column of the Fourier eigenvector matrix `P = ringEigenMatrix N` is constant
(`P_{j, 0} = N⁻¹/²`), spanning the synchronization manifold. -/
theorem ringEigenMatrix_apply_zero_right (N : ℕ) [NeZero N] (j : Fin N) :
    ringEigenMatrix N j 0 = (Real.sqrt N : ℂ)⁻¹ := by
  simp [ringEigenMatrix_apply]

/-- Every non-synchronous (`q ≠ 0`) Fourier mode column of `P = ringEigenMatrix N` has zero
node sum `∑_{j=0}^{N-1} P_{j, q} = 0` (orthogonal to the synchronization manifold). -/
theorem sum_ringEigenMatrix_col_eq_zero (N : ℕ) [NeZero N] {q : Fin N} (hq : q ≠ 0) :
    ∑ j : Fin N, ringEigenMatrix N j q = 0 := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) / (N : ℂ))
  have hterm : ∀ j : Fin N, ringEigenMatrix N j q = (Real.sqrt N : ℂ)⁻¹ * ζ ^ (j : ℕ) := by
    intro j
    rw [ringEigenMatrix_apply, ← Complex.exp_nat_mul]
    congr 2; ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hζ_pow : ζ ^ N = 1 := by
    dsimp only [ζ]; rw [← Complex.exp_nat_mul]
    have hexp : (N : ℂ) * (2 * Real.pi * Complex.I * (q : ℂ) / (N : ℂ)) =
        ((q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hN_ne]
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
  have hζ_ne : ζ ≠ 1 := by
    intro h1; rw [Complex.exp_eq_one_iff] at h1; obtain ⟨k, hk⟩ := h1
    have hdiv : ((q : ℤ) : ℂ) = (((N : ℤ) * k : ℤ) : ℂ) := by
      have h1' := congrArg (· * (N : ℂ)) hk
      field_simp [hN_ne] at h1'
      push_cast; exact h1'
    have hdvd : (N : ℤ) ∣ (q : ℤ) := ⟨k, by exact_mod_cast hdiv⟩
    have habs : ((q : ℤ)).natAbs < (N : ℤ).natAbs := by
      have hq_lt := q.isLt; omega
    have hzero : (q : ℤ) = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd habs
    have hq_nat : (q : ℕ) = 0 := by omega
    exact hq (Fin.ext hq_nat)
  rw [Fin.sum_univ_eq_sum_range, geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div, mul_zero]

/-- A modal perturbation vector `z : Fin N → ℂ` with vanishing transverse modes (`z q = 0` for all
`q ≠ 0`) maps under `P = ringEigenMatrix N` into the synchronous subspace `x_i = x_j`. -/
theorem ringEigenMatrix_mulVec_const_of_transverse_zero (N : ℕ) [NeZero N] (z : Fin N → ℂ)
    (hz : ∀ q : Fin N, q ≠ 0 → z q = 0) (i j : Fin N) :
    (ringEigenMatrix N *ᵥ z) i = (ringEigenMatrix N *ᵥ z) j := by
  have heval : ∀ r : Fin N, (ringEigenMatrix N *ᵥ z) r = (Real.sqrt N : ℂ)⁻¹ * z 0 := fun r ↦ by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single 0]
    · rw [ringEigenMatrix_apply_zero_right]
    · intro q _ hq0
      rw [hz q hq0, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [heval i, heval j]

/-! ### Section 4: Genuine-Carrier `N = 7` Ring Delay-Step Counterexample -/

/-- Concrete `N = 7` Wilson-Cowan ring network constructed via `WilsonCowanNetwork.ofRing`
with Section 3.3.1 parameters (`β = 10`, `τ₀ = 1.5`, `c = 1`, `g = 0.5`). -/
noncomputable def ringErrataNet7 : WilsonCowanNetwork 7 :=
  WilsonCowanNetwork.ofRing 7 1 10 0 0 1 0 0 0 1.5 1 1 (fun d ↦ (0.5 : ℝ) ^ (-(d : ℤ)))

/-- `ringErrataNet7` satisfies all physiological positivity/non-negativity standing assumptions
`WilsonCowanNetwork.IsPosParams`. -/
theorem ringErrataNet7_isPosParams : ringErrataNet7.IsPosParams := by
  simp only [ringErrataNet7]
  refine ⟨by norm_num, by norm_num, by norm_num, le_rfl, le_rfl, le_rfl,
    by norm_num, by norm_num, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · simp only [WilsonCowanNetwork.ofRing_w, Matrix.of_apply]
    positivity
  · simp only [WilsonCowanNetwork.ofRing_τ, Matrix.of_apply]
    split_ifs <;> positivity

/-- Concrete counterexample on `ringErrataNet7` showing that consecutive ring delays
`τ_{0, j} - τ_{0, j-1}` change sign across `N / 2`: `τ_{0, 2} - τ_{0, 1} = 1`,
`τ_{0, 6} - τ_{0, 5} = -1`, `τ_{0, 4} - τ_{0, 3} = 0`, and
`τ_{0, 2} - τ_{0, 1} ≠ τ_{0, 6} - τ_{0, 5}`. -/
theorem ringErrataNet7_delay_sub_counterexample :
    ringErrataNet7.τ 0 2 - ringErrataNet7.τ 0 1 = 1 ∧
      ringErrataNet7.τ 0 6 - ringErrataNet7.τ 0 5 = -1 ∧
      ringErrataNet7.τ 0 4 - ringErrataNet7.τ 0 3 = 0 ∧
      ringErrataNet7.τ 0 2 - ringErrataNet7.τ 0 1 ≠
        ringErrataNet7.τ 0 6 - ringErrataNet7.τ 0 5 := by
  have hd1 : ringDist 7 0 1 = 1 := by decide
  have hd2 : ringDist 7 0 2 = 2 := by decide
  have hd3 : ringDist 7 0 3 = 3 := by decide
  have hd4 : ringDist 7 0 4 = 3 := by decide
  have hd5 : ringDist 7 0 5 = 2 := by decide
  have hd6 : ringDist 7 0 6 = 1 := by decide
  have h01 : (0 : Fin 7) ≠ 1 := by decide
  have h02 : (0 : Fin 7) ≠ 2 := by decide
  have h03 : (0 : Fin 7) ≠ 3 := by decide
  have h04 : (0 : Fin 7) ≠ 4 := by decide
  have h05 : (0 : Fin 7) ≠ 5 := by decide
  have h06 : (0 : Fin 7) ≠ 6 := by decide
  simp only [ringErrataNet7, WilsonCowanNetwork.ofRing_τ, Matrix.of_apply,
    h01, h02, h03, h04, h05, h06, ↓reduceIte, hd1, hd2, hd3, hd4, hd5, hd6]
  norm_num

end Papers.arxiv_2509_22495

end
