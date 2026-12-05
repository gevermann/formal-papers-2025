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
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2509_22495.HarmonicBalancePrimer
public import Papers.arxiv_2509_22495.KroneckerNodeHB
public import Papers.arxiv_2509_22495.NetworkModel
public import Papers.arxiv_2509_22495.RingAdjacencyLag

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

/-!
# Multi-Delay Ring Harmonic Balance and Mode-Decoupled Floquet Determinants

This module completes the formalization of Section 3 of S. Coombes and H. G. E. Meijer,
*"Synchrony in firing rate neural networks with multiple delays: A harmonic balance approach"*
(`arXiv:2509.22495`), under standard Lean axioms:

1. **Multi-delay synchronous harmonic balance (`multiDelayVecHBResidual`, `ringSyncHBResidual`)**:
   Generalizes single-delay vector harmonic balance to `K` delays `τ₀, ..., τ_{K-1}`, proves
   nodal collocation equivalence (`multiDelayVecTrigPoly_solvesDDE_at_nodes_iff`), specializes to
   the `N`-delay synchronous Wilson-Cowan ring system (`ringSync_trigPoly_solves_at_nodes_iff`),
   and verifies steady-state collocation (`ringSyncHBResidual_const_eq_zero`).
2. **Floquet-Bloch mode variational DDE and ring Floquet determinant `ℰ_q(λ)`**:
   Formalizes the Floquet ansatz equivalence (`ringFloquetAnsatz_mode_iff`), the mode-`q` Floquet
   collocation matrix and determinant `ℰ_q(λ)` (`ringFloquetMatrix`, `ringFloquetDet`),
   nullspace and nodal collocation equivalences (`exists_ne_zero_ringFloquetMatrix_mulVec_iff`,
   `ringTrigPoly_solvesFloquetMode_at_nodes_iff`).
3. **Full network Floquet block-diagonalization and spectral symmetries**:
   Constructs the full `2N(2M+1) × 2N(2M+1)` coupled network Floquet collocation matrix
   (`fullRingFloquetMatrix`), proves unitary block-diagonalization into the `N` Fourier modes
   (`conj_fullRingFloquetMatrix_eq_blockDiagonal`) and the determinant product formula
   `det ℳ_net(λ) = ∏_q ℰ_q(λ)` (`fullRingFloquetDet_eq_prod`), proves mode-reflection symmetry
   `ℰ_{-q}(λ) = ℰ_q(λ)` (`ringFloquetDet_neg_mode`) and conjugate symmetry
   `ℰ_q(conj λ) = conj (ℰ_q(λ))` (`ringFloquetDet_conj`), and establishes the time-translation
   zero mode (`deriv_solvesRingVariationalMode_zero`) and steady-state fold root criterion
   (`ringFloquetDet_zero_const_eq_zero`).

## Main declarations

- `Papers.arxiv_2509_22495.multiDelayVecHBResidual`,
  `Papers.arxiv_2509_22495.multiDelayVecTrigPoly_solvesDDE_at_nodes_iff`,
  `Papers.arxiv_2509_22495.ringSyncRHS`, `Papers.arxiv_2509_22495.ringSyncHBResidual`,
  `Papers.arxiv_2509_22495.ringSync_trigPoly_solves_at_nodes_iff`,
  `Papers.arxiv_2509_22495.ringSyncHBResidual_const_eq_zero`.
- `Papers.arxiv_2509_22495.SolvesRingFloquetMode`,
  `Papers.arxiv_2509_22495.ringFloquetAnsatz_mode_iff`,
  `Papers.arxiv_2509_22495.ringFloquetMatrix`, `Papers.arxiv_2509_22495.ringFloquetDet`,
  `Papers.arxiv_2509_22495.exists_ne_zero_ringFloquetMatrix_mulVec_iff`,
  `Papers.arxiv_2509_22495.ringTrigPoly_solvesFloquetMode_at_nodes_iff`.
- `Papers.arxiv_2509_22495.fullRingFloquetMatrix`,
  `Papers.arxiv_2509_22495.fullRingFloquetDet`,
  `Papers.arxiv_2509_22495.conj_fullRingFloquetMatrix_eq_blockDiagonal`,
  `Papers.arxiv_2509_22495.fullRingFloquetDet_eq_prod`,
  `Papers.arxiv_2509_22495.ringFloquetMatrix_neg_mode`,
  `Papers.arxiv_2509_22495.ringFloquetDet_neg_mode`,
  `Papers.arxiv_2509_22495.ringFloquetDet_conj`,
  `Papers.arxiv_2509_22495.deriv_solvesRingVariationalMode_zero`,
  `Papers.arxiv_2509_22495.ringFloquetDet_zero_const_eq_zero`.

## Source correspondence

From `mnaHarmonicBalance.tex`, Section 3:
- `\label{Eq:RingCont}` and `\label{sync}`: `multiDelayVecHBResidual`, `ringSyncRHS`,
  `ringSyncHBResidual`, `ringSync_trigPoly_solves_at_nodes_iff`.
- `\label{BlockManyD}`, and `\label{DJ}`: `SolvesRingFloquetMode`,
  `ringFloquetMatrix`, `ringFloquetDet`, `conj_fullRingFloquetMatrix_eq_blockDiagonal`,
  `fullRingFloquetDet_eq_prod`, `ringFloquetDet_neg_mode`, `ringFloquetDet_conj`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_22495

open scoped Kronecker Matrix

/-! ### Section 1: Multi-Delay Vector Harmonic Balance for Ring Synchrony -/

/-- Multi-delay vector harmonic balance residual
`S_p L_p S_p⁻¹ X - G(X, S_p Γ_p(0) S_p⁻¹ X, ..., S_p Γ_p(K - 1) S_p⁻¹ X)` for `K` delays. -/
noncomputable def multiDelayVecHBResidual (M p K : ℕ)
    (G : (Fin p → ℝ) → (Fin K → Fin p → ℝ) → (Fin p → ℝ))
    (τ : Fin K → ℝ) (T : ℝ) (X : Fin (2 * M + 1) × Fin p → ℝ) :
    Fin (2 * M + 1) × Fin p → ℂ :=
  let Xc : Fin (2 * M + 1) × Fin p → ℂ := Complex.ofReal ∘ X
  let lhs := (hbVandermondeKron M p * hbDiffLKron M p T * hbVandermondeInvKron M p) *ᵥ Xc
  let delayed : Fin K → Fin (2 * M + 1) × Fin p → ℂ := fun k ↦
    (hbVandermondeKron M p * hbDelayGammaKron M p T (τ k) * hbVandermondeInvKron M p) *ᵥ Xc
  fun (n, α) ↦
    lhs (n, α) - (G (fun β ↦ X (n, β)) (fun k β ↦ (delayed k (n, β)).re) α : ℂ)

/-- Unfolding lemma for `multiDelayVecHBResidual`. -/
theorem multiDelayVecHBResidual_def (M p K : ℕ)
    (G : (Fin p → ℝ) → (Fin K → Fin p → ℝ) → (Fin p → ℝ))
    (τ : Fin K → ℝ) (T : ℝ) (X : Fin (2 * M + 1) × Fin p → ℝ) :
    multiDelayVecHBResidual M p K G τ T X =
      let Xc : Fin (2 * M + 1) × Fin p → ℂ := Complex.ofReal ∘ X
      let lhs := (hbVandermondeKron M p * hbDiffLKron M p T * hbVandermondeInvKron M p) *ᵥ Xc
      let delayed : Fin K → Fin (2 * M + 1) × Fin p → ℂ := fun k ↦
        (hbVandermondeKron M p * hbDelayGammaKron M p T (τ k) * hbVandermondeInvKron M p) *ᵥ Xc
      fun (n, α) ↦
        lhs (n, α) - (G (fun β ↦ X (n, β)) (fun k β ↦ (delayed k (n, β)).re) α : ℂ) := rfl

/-- Collocation equivalence for multi-delay vector harmonic balance: for `T ≠ 0`,
`multiDelayVecHBResidual = 0` iff `x₀ = vecTrigPoly M p T (S_p⁻¹ X)` solves the multi-delay
DDE `x₀'(t_n) = G(x₀(t_n), x₀(t_n - τ_0), ..., x₀(t_n - τ_{K-1}))` at all nodes `t_n`. -/
theorem multiDelayVecTrigPoly_solvesDDE_at_nodes_iff (M p K : ℕ)
    (G : (Fin p → ℝ) → (Fin K → Fin p → ℝ) → (Fin p → ℝ))
    (τ : Fin K → ℝ) {T : ℝ} (hT : T ≠ 0) (X : Fin (2 * M + 1) × Fin p → ℝ) :
    multiDelayVecHBResidual M p K G τ T X = 0 ↔
      let x₀ := vecTrigPoly M p T (hbVandermondeInvKron M p *ᵥ (Complex.ofReal ∘ X))
      ∀ (n : Fin (2 * M + 1)) (α : Fin p),
        deriv (fun t ↦ x₀ t α) (sampleTime M T n) =
          (G (fun β ↦ (x₀ (sampleTime M T n) β).re)
            (fun k β ↦ (x₀ (sampleTime M T n - τ k) β).re) α : ℂ) := by
  dsimp only
  set Xc : Fin (2 * M + 1) × Fin p → ℂ := Complex.ofReal ∘ X
  set x₀ := vecTrigPoly M p T (hbVandermondeInvKron M p *ᵥ Xc)
  rw [funext_iff, Prod.forall]
  refine forall_congr' fun n ↦ forall_congr' fun α ↦ ?_
  rw [Pi.zero_apply, multiDelayVecHBResidual_def, sub_eq_zero]
  have hcur : (fun β ↦ (x₀ (sampleTime M T n) β).re) = fun β ↦ X (n, β) :=
    funext fun β ↦ vecTrigPoly_real_sample_re M p hT X n β
  have hdel : (fun (k : Fin K) (β : Fin p) ↦ (x₀ (sampleTime M T n - τ k) β).re) =
      fun k β ↦ (((hbVandermondeKron M p * hbDelayGammaKron M p T (τ k) *
        hbVandermondeInvKron M p) *ᵥ Xc) (n, β)).re :=
    funext fun k ↦ funext fun β ↦
      congrArg Complex.re (vecTrigPoly_delay_sample_eq M p hT (τ k) Xc n β)
  rw [deriv_vecTrigPoly_sample_eq M p hT Xc n α, hcur, hdel]

/-- Right-hand side `G(x, x^{(0)}, ..., x^{(N-1)}) ∈ ℝ²` of the synchronous reduced ring DDE. -/
noncomputable def ringSyncRHS (N : ℕ) [NeZero N] (κ β Iu Iv wuu wvu wuv wvv ε : ℝ)
    (wProf : ℕ → ℝ) (x : Fin 2 → ℝ) (xDel : Fin N → Fin 2 → ℝ) : Fin 2 → ℝ
  | 0 => -x 0 + activation β (Iu + wuu * xDel 0 0 - wvu * xDel 0 1 +
      ε * ∑ k : Fin N, wProf (ringDist N k 0) * xDel k 0)
  | 1 => (-x 1 + activation β (Iv + wuv * xDel 0 0 - wvv * xDel 0 1)) / κ

@[simp, grind =]
theorem ringSyncRHS_zero (N : ℕ) [NeZero N] (κ β Iu Iv wuu wvu wuv wvv ε : ℝ)
    (wProf : ℕ → ℝ) (x : Fin 2 → ℝ) (xDel : Fin N → Fin 2 → ℝ) :
    ringSyncRHS N κ β Iu Iv wuu wvu wuv wvv ε wProf x xDel 0 =
      -x 0 + activation β (Iu + wuu * xDel 0 0 - wvu * xDel 0 1 +
        ε * ∑ k : Fin N, wProf (ringDist N k 0) * xDel k 0) := rfl

@[simp, grind =]
theorem ringSyncRHS_one (N : ℕ) [NeZero N] (κ β Iu Iv wuu wvu wuv wvv ε : ℝ)
    (wProf : ℕ → ℝ) (x : Fin 2 → ℝ) (xDel : Fin N → Fin 2 → ℝ) :
    ringSyncRHS N κ β Iu Iv wuu wvu wuv wvv ε wProf x xDel 1 =
      (-x 1 + activation β (Iv + wuv * xDel 0 0 - wvv * xDel 0 1)) / κ := rfl

/-- Multi-delay harmonic balance residual (`Eq. (3.17)`) for the synchronous ring trajectory. -/
noncomputable def ringSyncHBResidual (M N : ℕ) [NeZero N]
    (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ) (wProf : ℕ → ℝ) (T : ℝ)
    (X : Fin (2 * M + 1) × Fin 2 → ℝ) : Fin (2 * M + 1) × Fin 2 → ℂ :=
  multiDelayVecHBResidual M 2 N (ringSyncRHS N κ β Iu Iv wuu wvu wuv wvv ε wProf)
    (ringDelayAt N τ₀ c) T X

/-- Unfolding lemma for `ringSyncHBResidual`. -/
theorem ringSyncHBResidual_def (M N : ℕ) [NeZero N]
    (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ) (wProf : ℕ → ℝ) (T : ℝ)
    (X : Fin (2 * M + 1) × Fin 2 → ℝ) :
    ringSyncHBResidual M N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf T X =
      multiDelayVecHBResidual M 2 N (ringSyncRHS N κ β Iu Iv wuu wvu wuv wvv ε wProf)
        (ringDelayAt N τ₀ c) T X := rfl

/-- Collocation equivalence for the synchronous ring harmonic balance system: for `T ≠ 0`,
`ringSyncHBResidual = 0` iff `x₀ = vecTrigPoly M 2 T (S_2⁻¹ X)` solves the synchronous reduced
ring DDE at every collocation node `t_n`. -/
theorem ringSync_trigPoly_solves_at_nodes_iff (M N : ℕ) [NeZero N]
    (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ) (wProf : ℕ → ℝ) {T : ℝ} (hT : T ≠ 0)
    (X : Fin (2 * M + 1) × Fin 2 → ℝ) :
    ringSyncHBResidual M N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf T X = 0 ↔
      let x₀ := vecTrigPoly M 2 T (hbVandermondeInvKron M 2 *ᵥ (Complex.ofReal ∘ X))
      let u₀ : ℝ → ℝ := fun t ↦ (x₀ t 0).re
      let v₀ : ℝ → ℝ := fun t ↦ (x₀ t 1).re
      ∀ n : Fin (2 * M + 1),
        deriv (fun t ↦ x₀ t 0) (sampleTime M T n) =
          ((-u₀ (sampleTime M T n) +
            activation β (Iu + wuu * u₀ (sampleTime M T n - τ₀) -
              wvu * v₀ (sampleTime M T n - τ₀) +
              ε * ∑ k : Fin N, wProf (ringDist N k 0) *
                u₀ (sampleTime M T n - ringDelayAt N τ₀ c k))) : ℂ) ∧
        deriv (fun t ↦ x₀ t 1) (sampleTime M T n) =
          (((-v₀ (sampleTime M T n) +
            activation β (Iv + wuv * u₀ (sampleTime M T n - τ₀) -
              wvv * v₀ (sampleTime M T n - τ₀))) / κ) : ℂ) := by
  rw [ringSyncHBResidual_def, multiDelayVecTrigPoly_solvesDDE_at_nodes_iff M 2 N _ _ hT X]
  simp only [Fin.forall_fin_two, ringSyncRHS_zero, ringSyncRHS_one, ringDelayAt_zero,
    Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_div]

private lemma hbVandermondeInv_mulVec_const_ring (M : ℕ) (c : ℂ) :
    ∃ m₀ : Fin (2 * M + 1), modeIndex M m₀ = 0 ∧
      hbVandermondeInv M *ᵥ (fun _ : Fin (2 * M + 1) ↦ c) =
        fun k ↦ if k = m₀ then c else 0 := by
  refine ⟨⟨M, by omega⟩, by simp [modeIndex_def], ?_⟩
  have hm₀ : modeIndex M ⟨M, by omega⟩ = 0 := by simp [modeIndex_def]
  have hcol : (fun _ : Fin (2 * M + 1) ↦ c) =
      hbVandermonde M *ᵥ fun k ↦ if k = ⟨M, by omega⟩ then c else 0 := by
    ext n; simp [Matrix.mulVec, dotProduct, hbVandermonde_apply, hm₀]
  rw [hcol, Matrix.mulVec_mulVec, hbVandermondeInv_mul, Matrix.one_mulVec]

private lemma hbConj_diag_mulVec_const_ring (M : ℕ) (d : Fin (2 * M + 1) → ℂ) (c₀ c : ℂ)
    (hd : ∀ m, modeIndex M m = 0 → d m = c₀) :
    (hbVandermonde M * Matrix.diagonal d * hbVandermondeInv M) *ᵥ
      (fun _ : Fin (2 * M + 1) ↦ c) = fun _ ↦ c₀ * c := by
  obtain ⟨m₀, hm₀, hinv⟩ := hbVandermondeInv_mulVec_const_ring M c
  have hdiag : Matrix.diagonal d *ᵥ (hbVandermondeInv M *ᵥ fun _ : Fin (2 * M + 1) ↦ c) =
      fun m ↦ d m * (hbVandermondeInv M *ᵥ fun _ : Fin (2 * M + 1) ↦ c) m :=
    funext fun m ↦ Matrix.mulVec_diagonal d _ m
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hdiag]
  have hvec : (fun m ↦ d m * (hbVandermondeInv M *ᵥ fun _ : Fin (2 * M + 1) ↦ c) m) =
      fun k ↦ if k = m₀ then c₀ * c else 0 := by
    ext m; rw [hinv]; by_cases hm : m = m₀
    · subst hm; simp [hd m hm₀]
    · simp [hm]
  rw [hvec]; ext n; simp [Matrix.mulVec, dotProduct, hbVandermonde_apply, hm₀]

private lemma hbConj_delayGammaKron_const_ring (M p : ℕ) (T τ : ℝ) (w : Fin p → ℂ) :
    (hbVandermondeKron M p * hbDelayGammaKron M p T τ * hbVandermondeInvKron M p) *ᵥ
      (fun q : Fin (2 * M + 1) × Fin p ↦ w q.2) = fun q ↦ w q.2 := by
  ext ⟨n, α⟩
  rw [hbVandermondeKron_mul_delayGammaKron_mul_inv, kronecker_one_mulVec_slice]
  have hdiag : hbDelayGamma M T τ =
      Matrix.diagonal fun m ↦ Complex.exp (-Complex.I * (modeFreq M T m : ℂ) * (τ : ℂ)) := by
    ext a b; rw [hbDelayGamma_apply, Matrix.diagonal_apply]
  rw [hdiag]
  have h1 := hbConj_diag_mulVec_const_ring M
    (fun m ↦ Complex.exp (-Complex.I * (modeFreq M T m : ℂ) * (τ : ℂ))) 1 (w α)
    (fun m hm ↦ by simp [modeFreq_def, hm])
  exact (congrFun h1 n).trans (one_mul _)

/-- At any synchronous steady state `(u₀, v₀)` (`IsSyncSteadyState` with row-sum
`W = ∑ k, wProf (ringDist N k 0)`), the constant sample vector `X (n, α) = ![u₀, v₀] α`
solves both `ringSyncHBResidual = 0` and `vecPhaseCondition = 0` for every `M` and `T`. -/
theorem ringSyncHBResidual_const_eq_zero (M N : ℕ) [NeZero N]
    (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ) (wProf : ℕ → ℝ) (T : ℝ)
    {u₀ v₀ : ℝ}
    (hss : (WilsonCowanNetwork.ofRing N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf).IsSyncSteadyState
      (∑ k : Fin N, wProf (ringDist N k 0)) u₀ v₀) :
    let X : Fin (2 * M + 1) × Fin 2 → ℝ := fun q ↦ ![u₀, v₀] q.2
    ringSyncHBResidual M N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf T X = 0 ∧
      ∀ α : Fin 2, vecPhaseCondition M 2 α (Complex.ofReal ∘ X) = 0 := by
  intro X
  set Xc : Fin (2 * M + 1) × Fin 2 → ℂ := Complex.ofReal ∘ X
  have hlhs : (hbVandermondeKron M 2 * hbDiffLKron M 2 T * hbVandermondeInvKron M 2) *ᵥ Xc =
      0 := by
    ext ⟨n, α⟩
    rw [hbVandermondeKron_mul_diffLKron_mul_inv, kronecker_one_mulVec_slice]
    have hdiag : hbDiffL M T = Matrix.diagonal fun m ↦ Complex.I * (modeFreq M T m : ℂ) := by
      ext a b; rw [hbDiffL_apply, Matrix.diagonal_apply]
    rw [hdiag]
    have h0 := hbConj_diag_mulVec_const_ring M (fun m ↦ Complex.I * (modeFreq M T m : ℂ)) 0
      (![u₀, v₀] α : ℂ) (fun m hm ↦ by simp [modeFreq_def, hm])
    exact (congrFun h0 n).trans (zero_mul _)
  have hdel : ∀ k : Fin N,
      (hbVandermondeKron M 2 * hbDelayGammaKron M 2 T (ringDelayAt N τ₀ c k) *
        hbVandermondeInvKron M 2) *ᵥ Xc = Xc := fun k ↦
    hbConj_delayGammaKron_const_ring M 2 T (ringDelayAt N τ₀ c k) (fun α ↦ (![u₀, v₀] α : ℂ))
  obtain ⟨hu₀, hv₀⟩ :=
    (WilsonCowanNetwork.isSyncSteadyState_iff _ _ _ _).mp hss
  simp only [WilsonCowanNetwork.ofRing_β, WilsonCowanNetwork.ofRing_Iu,
    WilsonCowanNetwork.ofRing_wuu, WilsonCowanNetwork.ofRing_ε, WilsonCowanNetwork.ofRing_wvu,
    WilsonCowanNetwork.ofRing_Iv, WilsonCowanNetwork.ofRing_wuv,
    WilsonCowanNetwork.ofRing_wvv] at hu₀ hv₀
  refine ⟨?_, fun α ↦ ?_⟩
  · ext ⟨n, α⟩
    rw [ringSyncHBResidual_def, multiDelayVecHBResidual_def]
    dsimp only
    rw [hlhs]
    have hdel' : ∀ k : Fin N,
        (hbVandermondeKron M 2 * hbDelayGammaKron M 2 T (ringDelayAt N τ₀ c k) *
          hbVandermondeInvKron M 2) *ᵥ (Complex.ofReal ∘ X) = Complex.ofReal ∘ X := hdel
    simp_rw [hdel']
    fin_cases α
    · simp only [Pi.zero_apply, zero_sub, neg_eq_zero, Complex.ofReal_eq_zero]
      change ringSyncRHS N κ β Iu Iv wuu wvu wuv wvv ε wProf
        (fun β ↦ X (n, β)) (fun k β ↦ ((Complex.ofReal ∘ X) (n, β)).re) 0 = 0
      rw [ringSyncRHS_zero]
      simp only [X, Function.comp_apply, Complex.ofReal_re, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hsum : ∑ k : Fin N, wProf (ringDist N k 0) * u₀ =
          (∑ k : Fin N, wProf (ringDist N k 0)) * u₀ := by
        rw [Finset.sum_mul]
      rw [hsum]
      have harg : Iu + wuu * u₀ - wvu * v₀ + ε * ((∑ k : Fin N, wProf (ringDist N k 0)) * u₀) =
          Iu + (wuu + ε * ∑ k : Fin N, wProf (ringDist N k 0)) * u₀ - wvu * v₀ := by ring
      rw [harg, ← hu₀, neg_add_cancel]
    · simp only [Pi.zero_apply, zero_sub, neg_eq_zero, Complex.ofReal_eq_zero]
      change ringSyncRHS N κ β Iu Iv wuu wvu wuv wvv ε wProf
        (fun β ↦ X (n, β)) (fun k β ↦ ((Complex.ofReal ∘ X) (n, β)).re) 1 = 0
      rw [ringSyncRHS_one]
      simp only [X, Function.comp_apply, Complex.ofReal_re, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [← hv₀, neg_add_cancel, zero_div]
  · rw [vecPhaseCondition_eq_primerPhaseCondition, primerPhaseCondition_def]
    obtain ⟨m₀, hm₀, hinv⟩ := hbVandermondeInv_mulVec_const_ring M (![u₀, v₀] α : ℂ)
    have hslice : (fun k ↦ Xc (k, α)) = fun _ ↦ (![u₀, v₀] α : ℂ) := rfl
    rw [hslice, hinv]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hm : m = m₀ <;> simp [hm, hm₀]

/-! ### Section 2: Floquet-Bloch Mode Equation and Ring Floquet Determinant `ℰ_q(λ)` -/

/-- Floquet-Bloch mode variational DDE for Fourier mode `q : Fin N` and exponent `λ ∈ ℂ`:
`(λ I_2 + d/dt) ζ(t) = Υ [-ζ(t) + ∑_{k=0}^{N-1} ω_q^k exp(-λ τ_k) W_k(t) ζ(t - τ_k)]`. -/
def SolvesRingFloquetMode (N : ℕ) [NeZero N]
    (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ) (wProf : ℕ → ℝ) (uBar vBar : ℝ → ℝ)
    (q : Fin N) (lam : ℂ) (ζ : ℝ → Fin 2 → ℂ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt ζ
      (-lam • ζ t + (ringUpsilon κ).map Complex.ofReal *ᵥ
        (-ζ t + ∑ k : Fin N,
          (ringRootOfUnity N q ^ (k : ℕ) * Complex.exp (-lam * (ringDelayAt N τ₀ c k : ℂ))) •
            ((ringVarBlockAt N β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar k t).map
              Complex.ofReal *ᵥ
              ζ (t - ringDelayAt N τ₀ c k)))) t

/-- Unfolding lemma for `SolvesRingFloquetMode`. -/
theorem solvesRingFloquetMode_def (N : ℕ) [NeZero N]
    (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ) (wProf : ℕ → ℝ) (uBar vBar : ℝ → ℝ)
    (q : Fin N) (lam : ℂ) (ζ : ℝ → Fin 2 → ℂ) :
    SolvesRingFloquetMode N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar q lam ζ ↔
      ∀ t : ℝ,
        HasDerivAt ζ
          (-lam • ζ t + (ringUpsilon κ).map Complex.ofReal *ᵥ
            (-ζ t + ∑ k : Fin N,
              (ringRootOfUnity N q ^ (k : ℕ) * Complex.exp (-lam * (ringDelayAt N τ₀ c k : ℂ))) •
                ((ringVarBlockAt N β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar k t).map
                  Complex.ofReal *ᵥ
                  ζ (t - ringDelayAt N τ₀ c k)))) t :=
  Iff.rfl

private lemma hasDerivAt_pi_fin_two (f : ℝ → Fin 2 → ℂ) (f' : Fin 2 → ℂ) (t : ℝ) :
    HasDerivAt f f' t ↔ ∀ a : Fin 2, HasDerivAt (fun s ↦ f s a) (f' a) t := by
  have hpi : ContinuousLinearMap.toSpanSingleton ℝ f' =
      ContinuousLinearMap.pi fun a : Fin 2 ↦ ContinuousLinearMap.toSpanSingleton ℝ (f' a) := by
    ext c; simp
  rw [hasDerivAt_iff_hasFDerivAt, hpi]
  exact hasFDerivAt_pi (φ := fun a s ↦ f s a)

private lemma hasDerivAt_cexp_ofReal (μ : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (μ * (s : ℂ)))
      (μ * Complex.exp (μ * (t : ℂ))) t := by
  have h : HasDerivAt (fun w : ℂ ↦ Complex.exp (μ * w))
      (Complex.exp (μ * (t : ℂ)) * μ) (t : ℂ) := by
    simpa using ((hasDerivAt_id (t : ℂ)).const_mul μ).cexp
  simpa [mul_comm] using h.comp_ofReal

/-- Floquet-Bloch ansatz equivalence for mode `q`: `ξ(t) = exp(λ t) ζ(t)` solves the decoupled
mode variational DDE `SolvesRingVariationalMode` iff `ζ` solves `SolvesRingFloquetMode`. -/
theorem ringFloquetAnsatz_mode_iff (N : ℕ) [NeZero N]
    (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ) (wProf : ℕ → ℝ) (uBar vBar : ℝ → ℝ)
    (q : Fin N) (lam : ℂ) (ζ : ℝ → Fin 2 → ℂ) :
    SolvesRingVariationalMode N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar q
        (fun t a ↦ Complex.exp (lam * (t : ℂ)) * ζ t a) ↔
      SolvesRingFloquetMode N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar q lam ζ := by
  change (∀ t : ℝ, HasDerivAt _ _ t) ↔ (∀ t : ℝ, HasDerivAt _ _ t)
  refine forall_congr' fun t ↦ ?_
  rw [hasDerivAt_pi_fin_two, hasDerivAt_pi_fin_two]
  refine forall_congr' fun a ↦ ?_
  set Υℂ := (ringUpsilon κ).map Complex.ofReal
  set Wk := fun k : Fin N ↦
    (ringVarBlockAt N β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar k t).map Complex.ofReal
  set τk := ringDelayAt N τ₀ c
  have hvec0 : (fun b : Fin 2 ↦ Complex.exp (lam * (t : ℂ)) * ζ t b) =
      Complex.exp (lam * (t : ℂ)) • ζ t := rfl
  have hveck : ∀ k : Fin N,
      (fun b : Fin 2 ↦ Complex.exp (lam * ((t - τk k : ℝ) : ℂ)) * ζ (t - τk k) b) =
        Complex.exp (lam * ((t - τk k : ℝ) : ℂ)) • ζ (t - τk k) := fun _ ↦ rfl
  have hexp_sub : ∀ k : Fin N,
      Complex.exp (-lam * (t : ℂ)) * Complex.exp (lam * ((t - τk k : ℝ) : ℂ)) =
        Complex.exp (-lam * (τk k : ℂ)) := fun k ↦ by
    rw [← Complex.exp_add]; congr 1; simp only [Complex.ofReal_sub]; ring
  have hexp_add : ∀ k : Fin N,
      Complex.exp (lam * (t : ℂ)) * Complex.exp (-lam * (τk k : ℂ)) =
        Complex.exp (lam * ((t - τk k : ℝ) : ℂ)) := fun k ↦ by
    rw [← Complex.exp_add]; congr 1; simp only [Complex.ofReal_sub]; ring
  have hexp_zero : Complex.exp (-lam * (t : ℂ)) * Complex.exp (lam * (t : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hterm_sub : ∀ (k : Fin N) (v : Fin 2 → ℂ),
      Complex.exp (-lam * (t : ℂ)) *
        (ringRootOfUnity N q ^ (k : ℕ) * Complex.exp (lam * ((t - τk k : ℝ) : ℂ)) * v a) =
      ringRootOfUnity N q ^ (k : ℕ) * Complex.exp (-lam * (τk k : ℂ)) * v a := fun k v ↦ by
    calc
      Complex.exp (-lam * (t : ℂ)) *
          (ringRootOfUnity N q ^ (k : ℕ) * Complex.exp (lam * ((t - τk k : ℝ) : ℂ)) * v a)
        = ringRootOfUnity N q ^ (k : ℕ) *
            (Complex.exp (-lam * (t : ℂ)) * Complex.exp (lam * ((t - τk k : ℝ) : ℂ))) * v a := by
          ring
      _ = ringRootOfUnity N q ^ (k : ℕ) * Complex.exp (-lam * (τk k : ℂ)) * v a := by
          rw [hexp_sub]
  have hterm_add : ∀ (k : Fin N) (v : Fin 2 → ℂ),
      Complex.exp (lam * (t : ℂ)) *
        (ringRootOfUnity N q ^ (k : ℕ) * Complex.exp (-lam * (τk k : ℂ)) * v a) =
      ringRootOfUnity N q ^ (k : ℕ) * Complex.exp (lam * ((t - τk k : ℝ) : ℂ)) * v a := fun k v ↦ by
    calc
      Complex.exp (lam * (t : ℂ)) *
          (ringRootOfUnity N q ^ (k : ℕ) * Complex.exp (-lam * (τk k : ℂ)) * v a)
        = ringRootOfUnity N q ^ (k : ℕ) *
            (Complex.exp (lam * (t : ℂ)) * Complex.exp (-lam * (τk k : ℂ))) * v a := by ring
      _ = ringRootOfUnity N q ^ (k : ℕ) * Complex.exp (lam * ((t - τk k : ℝ) : ℂ)) * v a := by
          rw [hexp_add]
  have hpull1 :
      Υℂ *ᵥ (-(Complex.exp (lam * (t : ℂ)) • ζ t) +
        ∑ k : Fin N, (ringRootOfUnity N q ^ (k : ℕ)) •
          (Wk k *ᵥ (Complex.exp (lam * ((t - τk k : ℝ) : ℂ)) • ζ (t - τk k)))) =
      -(Complex.exp (lam * (t : ℂ)) • (Υℂ *ᵥ ζ t)) +
        ∑ k : Fin N,
          (ringRootOfUnity N q ^ (k : ℕ) * Complex.exp (lam * ((t - τk k : ℝ) : ℂ))) •
            (Υℂ *ᵥ (Wk k *ᵥ ζ (t - τk k))) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul, Matrix.mulVec_sum]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_smul]
  have hpull2 :
      Υℂ *ᵥ (-ζ t +
        ∑ k : Fin N, (ringRootOfUnity N q ^ (k : ℕ) * Complex.exp (-lam * (τk k : ℂ))) •
          (Wk k *ᵥ ζ (t - τk k))) =
      -(Υℂ *ᵥ ζ t) +
        ∑ k : Fin N,
          (ringRootOfUnity N q ^ (k : ℕ) * Complex.exp (-lam * (τk k : ℂ))) •
            (Υℂ *ᵥ (Wk k *ᵥ ζ (t - τk k))) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_sum]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [Matrix.mulVec_smul]
  constructor
  · intro hξ
    have hmul := (hasDerivAt_cexp_ofReal (-lam) t).mul hξ
    have hfn : ((fun s : ℝ ↦ Complex.exp (-lam * (s : ℂ))) *
        fun s : ℝ ↦ Complex.exp (lam * (s : ℂ)) * ζ s a) = fun s ↦ ζ s a := by
      ext s; simp only [Pi.mul_apply, ← mul_assoc, ← Complex.exp_add]; simp
    rw [hfn] at hmul
    convert hmul using 1
    dsimp only
    rw [hvec0]
    simp_rw [hveck]
    rw [hpull1, hpull2]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Finset.sum_apply, smul_eq_mul]
    rw [mul_add, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun k _ ↦ hterm_sub k _]
    linear_combination (lam * ζ t a + (Υℂ *ᵥ ζ t) a) * hexp_zero
  · intro hζ
    have hmul := (hasDerivAt_cexp_ofReal lam t).mul hζ
    convert hmul using 1
    dsimp only
    rw [hvec0]
    simp_rw [hveck]
    rw [hpull1, hpull2]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Finset.sum_apply, smul_eq_mul]
    rw [mul_add, mul_add, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun k _ ↦ hterm_add k _]
    ring

/-- Real excitatory collocation trajectory `(vecTrigPoly M 2 T (S_2⁻¹ X) t 0).re` reconstructed
from sample vector `X`. -/
noncomputable def ringSyncSampleU (M : ℕ) (T : ℝ)
    (X : Fin (2 * M + 1) × Fin 2 → ℝ) (t : ℝ) : ℝ :=
  (vecTrigPoly M 2 T (hbVandermondeInvKron M 2 *ᵥ (Complex.ofReal ∘ X)) t 0).re

/-- Real inhibitory collocation trajectory `(vecTrigPoly M 2 T (S_2⁻¹ X) t 1).re` reconstructed
from sample vector `X`. -/
noncomputable def ringSyncSampleV (M : ℕ) (T : ℝ)
    (X : Fin (2 * M + 1) × Fin 2 → ℝ) (t : ℝ) : ℝ :=
  (vecTrigPoly M 2 T (hbVandermondeInvKron M 2 *ᵥ (Complex.ofReal ∘ X)) t 1).re

/-- Mode-`q` Floquet collocation matrix (`Eq. (3.26)`) for the synchronous ring orbit:
`S_2 ℒ_2(λ) S_2⁻¹ - D J_{-1} - ∑_{k=0}^{N-1} ω_q^k exp(-λ τ_k) D J_k S_2 Γ_2(k) S_2⁻¹`. -/
noncomputable def ringFloquetMatrix (M N : ℕ) [NeZero N]
    (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ) (wProf : ℕ → ℝ) (T : ℝ)
    (X : Fin (2 * M + 1) × Fin 2 → ℝ) (q : Fin N) (lam : ℂ) :
    Matrix (Fin (2 * M + 1) × Fin 2) (Fin (2 * M + 1) × Fin 2) ℂ :=
  let uBar := ringSyncSampleU M T X
  let vBar := ringSyncSampleV M T X
  let dJNeg1 := hbBlockDiag M 2 (fun _ ↦ (-ringUpsilon κ).map Complex.ofReal)
  let dJk : Fin N → Matrix (Fin (2 * M + 1) × Fin 2) (Fin (2 * M + 1) × Fin 2) ℂ :=
    fun k ↦ hbBlockDiag M 2 fun n ↦
      (ringUpsilon κ *
        ringVarBlockAt N β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar k
          (sampleTime M T n)).map Complex.ofReal
  hbVandermondeKron M 2 * hbFloquetLKron M 2 T lam * hbVandermondeInvKron M 2 -
    dJNeg1 -
    ∑ k : Fin N,
      (ringRootOfUnity N q ^ (k : ℕ) *
        Complex.exp (-lam * (ringDelayAt N τ₀ c k : ℂ))) •
        (dJk k * hbVandermondeKron M 2 * hbDelayGammaKron M 2 T (ringDelayAt N τ₀ c k) *
          hbVandermondeInvKron M 2)

/-- Unfolding lemma for `ringFloquetMatrix`. -/
theorem ringFloquetMatrix_def (M N : ℕ) [NeZero N]
    (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ) (wProf : ℕ → ℝ) (T : ℝ)
    (X : Fin (2 * M + 1) × Fin 2 → ℝ) (q : Fin N) (lam : ℂ) :
    ringFloquetMatrix M N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf T X q lam =
      let uBar := ringSyncSampleU M T X
      let vBar := ringSyncSampleV M T X
      let dJNeg1 := hbBlockDiag M 2 (fun _ ↦ (-ringUpsilon κ).map Complex.ofReal)
      let dJk : Fin N → Matrix (Fin (2 * M + 1) × Fin 2) (Fin (2 * M + 1) × Fin 2) ℂ :=
        fun k ↦ hbBlockDiag M 2 fun n ↦
          (ringUpsilon κ *
            ringVarBlockAt N β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar k
              (sampleTime M T n)).map Complex.ofReal
      hbVandermondeKron M 2 * hbFloquetLKron M 2 T lam * hbVandermondeInvKron M 2 -
        dJNeg1 -
        ∑ k : Fin N,
          (ringRootOfUnity N q ^ (k : ℕ) *
            Complex.exp (-lam * (ringDelayAt N τ₀ c k : ℂ))) •
            (dJk k * hbVandermondeKron M 2 * hbDelayGammaKron M 2 T (ringDelayAt N τ₀ c k) *
              hbVandermondeInvKron M 2) := rfl

/-- Mode-`q` Floquet collocation determinant `ℰ_q(λ) = det(ringFloquetMatrix ... q lam)`. -/
noncomputable def ringFloquetDet (M N : ℕ) [NeZero N]
    (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ) (wProf : ℕ → ℝ) (T : ℝ)
    (X : Fin (2 * M + 1) × Fin 2 → ℝ) (q : Fin N) (lam : ℂ) : ℂ :=
  (ringFloquetMatrix M N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf T X q lam).det

/-- Unfolding lemma for `ringFloquetDet`. -/
theorem ringFloquetDet_def (M N : ℕ) [NeZero N]
    (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ) (wProf : ℕ → ℝ) (T : ℝ)
    (X : Fin (2 * M + 1) × Fin 2 → ℝ) (q : Fin N) (lam : ℂ) :
    ringFloquetDet M N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf T X q lam =
      (ringFloquetMatrix M N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf T X q lam).det := rfl

/-- Nontrivial nullspace characterization for mode `q`: `ringFloquetMatrix ... q lam` has a
nonzero nullvector `Z` iff `ℰ_q(λ) = 0`. -/
theorem exists_ne_zero_ringFloquetMatrix_mulVec_iff (M N : ℕ) [NeZero N]
    (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ) (wProf : ℕ → ℝ) (T : ℝ)
    (X : Fin (2 * M + 1) × Fin 2 → ℝ) (q : Fin N) (lam : ℂ) :
    (∃ Z ≠ 0, ringFloquetMatrix M N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf T X q lam *ᵥ Z = 0) ↔
      ringFloquetDet M N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf T X q lam = 0 :=
  Matrix.exists_mulVec_eq_zero_iff

private lemma trigPoly_vecFloquetL_sample_ring (M : ℕ) {T : ℝ} (hT : T ≠ 0)
    (lam : ℂ) (Z : Fin (2 * M + 1) → ℂ) (n : Fin (2 * M + 1)) :
    let z := trigPoly M T (hbVandermondeInv M *ᵥ Z)
    lam * z (sampleTime M T n) + deriv z (sampleTime M T n) =
      ((hbVandermonde M * hbVecFloquetL M T lam * hbVandermondeInv M) *ᵥ Z) n := by
  intro z
  have hdiag : Matrix.diagonal (fun m ↦ lam + Complex.I * (modeFreq M T m : ℂ)) *ᵥ
      (hbVandermondeInv M *ᵥ Z) =
      fun m ↦ (lam + Complex.I * (modeFreq M T m : ℂ)) * (hbVandermondeInv M *ᵥ Z) m :=
    funext fun m ↦ Matrix.mulVec_diagonal _ _ m
  have hsample := congrFun (trigPoly_sample_eq M hT
    (fun m ↦ (lam + Complex.I * (modeFreq M T m : ℂ)) * (hbVandermondeInv M *ᵥ Z) m)) n
  have hL : hbVecFloquetL M T lam =
      Matrix.diagonal (fun m ↦ lam + Complex.I * (modeFreq M T m : ℂ)) := by
    ext a b; rw [hbVecFloquetL_apply, Matrix.diagonal_apply]
  rw [hL, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hdiag, ← hsample, deriv_trigPoly_eq]
  simp only [z, trigPoly_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- Nodal collocation equivalence for mode-`q` Floquet stability: for `T ≠ 0`,
`ringFloquetMatrix ... q lam *ᵥ Z = 0` iff the trigonometric interpolant
`ζ = vecTrigPoly M 2 T (S_2⁻¹ Z)` solves `SolvesRingFloquetMode` along `(ringSyncSampleU,
ringSyncSampleV)` at every collocation node `t_n`. -/
theorem ringTrigPoly_solvesFloquetMode_at_nodes_iff (M N : ℕ) [NeZero N]
    (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ) (wProf : ℕ → ℝ) {T : ℝ} (hT : T ≠ 0)
    (X : Fin (2 * M + 1) × Fin 2 → ℝ) (q : Fin N) (lam : ℂ)
    (Z : Fin (2 * M + 1) × Fin 2 → ℂ) :
    ringFloquetMatrix M N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf T X q lam *ᵥ Z = 0 ↔
      let uBar := ringSyncSampleU M T X
      let vBar := ringSyncSampleV M T X
      let ζ := vecTrigPoly M 2 T (hbVandermondeInvKron M 2 *ᵥ Z)
      ∀ (n : Fin (2 * M + 1)) (a : Fin 2),
        HasDerivAt (fun t ↦ ζ t a)
          ((-lam • ζ (sampleTime M T n) + (ringUpsilon κ).map Complex.ofReal *ᵥ
            (-ζ (sampleTime M T n) + ∑ k : Fin N,
              (ringRootOfUnity N q ^ (k : ℕ) * Complex.exp (-lam * (ringDelayAt N τ₀ c k : ℂ))) •
                ((ringVarBlockAt N β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar k
                  (sampleTime M T n)).map Complex.ofReal *ᵥ
                  ζ (sampleTime M T n - ringDelayAt N τ₀ c k)))) a)
          (sampleTime M T n) := by
  dsimp only
  set uBar := ringSyncSampleU M T X
  set vBar := ringSyncSampleV M T X
  set ζ := vecTrigPoly M 2 T (hbVandermondeInvKron M 2 *ᵥ Z)
  set Υℂ := (ringUpsilon κ).map Complex.ofReal
  set Wk := fun (k : Fin N) (n : Fin (2 * M + 1)) ↦
    (ringVarBlockAt N β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar k
      (sampleTime M T n)).map Complex.ofReal
  set τk := ringDelayAt N τ₀ c
  have hζ_deriv : ∀ (a : Fin 2) (t : ℝ), HasDerivAt (fun s ↦ ζ s a) (deriv (fun s ↦ ζ s a) t) t :=
    fun a t ↦ (hasDerivAt_vecTrigPoly_component M 2 T
      (hbVandermondeInvKron M 2 *ᵥ Z) t a).differentiableAt.hasDerivAt
  have hζ_cur : ∀ (n : Fin (2 * M + 1)) (b : Fin 2), ζ (sampleTime M T n) b = Z (n, b) :=
    fun n b ↦ by
      dsimp only [ζ]; rw [vecTrigPoly_sample_eq M 2 hT, Matrix.mulVec_mulVec,
        hbVandermondeKron_mul_inv, Matrix.one_mulVec]
  have hζ_del : ∀ (k : Fin N) (n : Fin (2 * M + 1)) (b : Fin 2),
      ζ (sampleTime M T n - τk k) b =
        ((hbVandermondeKron M 2 * hbDelayGammaKron M 2 T (τk k) * hbVandermondeInvKron M 2) *ᵥ Z)
          (n, b) := fun k n b ↦ vecTrigPoly_delay_sample_eq M 2 hT (τk k) Z n b
  have hζ_lhs : ∀ (n : Fin (2 * M + 1)) (a : Fin 2),
      lam * ζ (sampleTime M T n) a + deriv (fun s ↦ ζ s a) (sampleTime M T n) =
        ((hbVandermondeKron M 2 * hbFloquetLKron M 2 T lam * hbVandermondeInvKron M 2) *ᵥ Z)
          (n, a) := fun n a ↦ by
    have hslice : (fun m ↦ (hbVandermondeInvKron M 2 *ᵥ Z) (m, a)) =
        hbVandermondeInv M *ᵥ fun k ↦ Z (k, a) :=
      funext fun m ↦ hbVandermondeInvKron_mulVec_slice M 2 Z m a
    rw [hbVandermondeKron_mul_floquetLKron_mul_inv, kronecker_one_mulVec_slice]
    simp only [ζ, vecTrigPoly_def, hslice]; exact trigPoly_vecFloquetL_sample_ring M hT lam _ n
  rw [funext_iff, Prod.forall]
  refine forall_congr' fun n ↦ forall_congr' fun a ↦ ?_
  rw [Pi.zero_apply]
  have hhas : ∀ rhs : ℂ, HasDerivAt (fun s ↦ ζ s a) rhs (sampleTime M T n) ↔
      deriv (fun s ↦ ζ s a) (sampleTime M T n) = rhs :=
    fun rhs ↦ ⟨fun h ↦ (hζ_deriv a (sampleTime M T n)).unique h,
      fun h ↦ h ▸ hζ_deriv a (sampleTime M T n)⟩
  rw [hhas]
  have hmap : ∀ (k : Fin N) (m : Fin (2 * M + 1)),
      (ringUpsilon κ *
        ringVarBlockAt N β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf
          (ringSyncSampleU M T X) (ringSyncSampleV M T X) k
          (sampleTime M T m)).map Complex.ofReal = Υℂ * Wk k m := fun k m ↦
    Matrix.map_mul (f := Complex.ofRealHom)
  have hJNeg1 : (hbBlockDiag M 2 (fun _ ↦ (-ringUpsilon κ).map Complex.ofReal) *ᵥ Z) (n, a) =
      -(Υℂ *ᵥ ζ (sampleTime M T n)) a := by
    rw [hbBlockDiag_mulVec]
    have hneg : (-ringUpsilon κ).map Complex.ofReal = -Υℂ := by
      ext i j; simp [Υℂ]
    rw [hneg, Matrix.neg_mulVec, Pi.neg_apply]
    congr 2; ext b; exact (hζ_cur n b).symm
  have hJk : ∀ k : Fin N,
      ((hbBlockDiag M 2 (fun m ↦ Υℂ * Wk k m) * hbVandermondeKron M 2 *
        hbDelayGammaKron M 2 T (τk k) * hbVandermondeInvKron M 2) *ᵥ Z) (n, a) =
        (Υℂ *ᵥ (Wk k n *ᵥ ζ (sampleTime M T n - τk k))) a := fun k ↦ by
    have hmul : hbBlockDiag M 2 (fun m ↦ Υℂ * Wk k m) * hbVandermondeKron M 2 *
        hbDelayGammaKron M 2 T (τk k) * hbVandermondeInvKron M 2 =
        hbBlockDiag M 2 (fun m ↦ Υℂ * Wk k m) * (hbVandermondeKron M 2 *
          hbDelayGammaKron M 2 T (τk k) * hbVandermondeInvKron M 2) := by
      simp only [Matrix.mul_assoc]
    rw [hmul, ← Matrix.mulVec_mulVec, hbBlockDiag_mulVec, ← Matrix.mulVec_mulVec]
    congr 2; ext b; exact (hζ_del k n b).symm
  have hrow : (ringFloquetMatrix M N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf T X q lam *ᵥ Z)
        (n, a) =
      ((hbVandermondeKron M 2 * hbFloquetLKron M 2 T lam * hbVandermondeInvKron M 2) *ᵥ Z)
          (n, a) +
        (Υℂ *ᵥ ζ (sampleTime M T n)) a -
        ∑ k : Fin N,
          (ringRootOfUnity N q ^ (k : ℕ) * Complex.exp (-lam * (τk k : ℂ))) *
            (Υℂ *ᵥ (Wk k n *ᵥ ζ (sampleTime M T n - τk k))) a := by
    rw [ringFloquetMatrix_def]
    dsimp (config := { zeta := true }) only
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.sum_mulVec]
    simp only [Pi.sub_apply, Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    simp_rw [hmap]
    rw [hJNeg1]
    dsimp only [τk] at hJk
    simp_rw [hJk]
    ring
  have hrhs_expand :
      (-lam • ζ (sampleTime M T n) + Υℂ *ᵥ (-ζ (sampleTime M T n) +
        ∑ k : Fin N, (ringRootOfUnity N q ^ (k : ℕ) * Complex.exp (-lam * (τk k : ℂ))) •
          (Wk k n *ᵥ ζ (sampleTime M T n - τk k)))) a =
      -lam * ζ (sampleTime M T n) a - (Υℂ *ᵥ ζ (sampleTime M T n)) a +
        ∑ k : Fin N, (ringRootOfUnity N q ^ (k : ℕ) * Complex.exp (-lam * (τk k : ℂ))) *
          (Υℂ *ᵥ (Wk k n *ᵥ ζ (sampleTime M T n - τk k))) a := by
    rw [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_sum]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Finset.sum_apply, smul_eq_mul,
      Matrix.mulVec_smul]
    ring
  rw [hrow, hrhs_expand, ← hζ_lhs n a]
  constructor <;> intro h <;> linear_combination h

/-! ### Section 3: Full Network Floquet Block-Diagonalization and Determinant Product -/

/-- Full `2N(2M + 1) × 2N(2M + 1)` coupled network Floquet collocation matrix before Fourier
mode diagonalization. -/
noncomputable def fullRingFloquetMatrix (M N : ℕ) [NeZero N]
    (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ) (wProf : ℕ → ℝ) (T : ℝ)
    (X : Fin (2 * M + 1) × Fin 2 → ℝ) (lam : ℂ) :
    Matrix (Fin N × (Fin (2 * M + 1) × Fin 2)) (Fin N × (Fin (2 * M + 1) × Fin 2)) ℂ :=
  let uBar := ringSyncSampleU M T X
  let vBar := ringSyncSampleV M T X
  let dJNeg1 := hbBlockDiag M 2 (fun _ ↦ (-ringUpsilon κ).map Complex.ofReal)
  let dJk : Fin N → Matrix (Fin (2 * M + 1) × Fin 2) (Fin (2 * M + 1) × Fin 2) ℂ :=
    fun k ↦ hbBlockDiag M 2 fun n ↦
      (ringUpsilon κ *
        ringVarBlockAt N β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar k
          (sampleTime M T n)).map Complex.ofReal
  (1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ
    (hbVandermondeKron M 2 * hbFloquetLKron M 2 T lam * hbVandermondeInvKron M 2 - dJNeg1) -
    ∑ k : Fin N,
      ((ringShiftMatrix N ^ (k : ℕ)).map Complex.ofReal) ⊗ₖ
        (Complex.exp (-lam * (ringDelayAt N τ₀ c k : ℂ)) •
          (dJk k * hbVandermondeKron M 2 * hbDelayGammaKron M 2 T (ringDelayAt N τ₀ c k) *
            hbVandermondeInvKron M 2))

/-- Full network Floquet collocation determinant `det(fullRingFloquetMatrix ... lam)`. -/
noncomputable def fullRingFloquetDet (M N : ℕ) [NeZero N]
    (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ) (wProf : ℕ → ℝ) (T : ℝ)
    (X : Fin (2 * M + 1) × Fin 2 → ℝ) (lam : ℂ) : ℂ :=
  (fullRingFloquetMatrix M N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf T X lam).det

private lemma diagonal_kronecker_eq_reindex_blockDiagonal {ι α : Type*} [DecidableEq ι]
    (d : ι → ℂ) (B : Matrix α α ℂ) :
    Matrix.diagonal d ⊗ₖ B =
      Matrix.reindex (Equiv.prodComm α ι) (Equiv.prodComm α ι)
        (Matrix.blockDiagonal (fun q ↦ d q • B)) := by
  ext ⟨q, i⟩ ⟨r, j⟩
  by_cases hqr : q = r <;>
    simp [Matrix.reindex_apply, Matrix.blockDiagonal_apply, hqr]

/-- Unitary Fourier conjugation block-diagonalizes `fullRingFloquetMatrix` into the `N`
decoupled mode matrices `ringFloquetMatrix ... q lam`. -/
theorem conj_fullRingFloquetMatrix_eq_blockDiagonal (M N : ℕ) [NeZero N]
    (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ) (wProf : ℕ → ℝ) (T : ℝ)
    (X : Fin (2 * M + 1) × Fin 2 → ℝ) (lam : ℂ) :
    let Q := ringEigenMatrix N ⊗ₖ
      (1 : Matrix (Fin (2 * M + 1) × Fin 2) (Fin (2 * M + 1) × Fin 2) ℂ)
    let Qinv := (ringEigenMatrix N)⁻¹ ⊗ₖ
      (1 : Matrix (Fin (2 * M + 1) × Fin 2) (Fin (2 * M + 1) × Fin 2) ℂ)
    Qinv * fullRingFloquetMatrix M N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf T X lam * Q =
      Matrix.reindex (Equiv.prodComm (Fin (2 * M + 1) × Fin 2) (Fin N))
        (Equiv.prodComm (Fin (2 * M + 1) × Fin 2) (Fin N))
        (Matrix.blockDiagonal
          (fun q : Fin N ↦
            ringFloquetMatrix M N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf T X q lam)) := by
  intro Q Qinv
  have hPinvP : (ringEigenMatrix N)⁻¹ * ringEigenMatrix N = 1 := by
    rw [inv_ringEigenMatrix_eq, ringEigenMatrix_conjTranspose_mul_self]
  have hconj_one :
      ∀ B : Matrix (Fin (2 * M + 1) × Fin 2) (Fin (2 * M + 1) × Fin 2) ℂ,
        Qinv * ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ B) * Q =
          Matrix.reindex (Equiv.prodComm (Fin (2 * M + 1) × Fin 2) (Fin N))
            (Equiv.prodComm (Fin (2 * M + 1) × Fin 2) (Fin N))
            (Matrix.blockDiagonal (fun _ : Fin N ↦ B)) := fun B ↦ by
    have h1 : Qinv * ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ B) * Q =
        (1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ B := by
      dsimp only [Q, Qinv]
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hPinvP,
        Matrix.one_mul, Matrix.mul_one]
    rw [h1, ← Matrix.diagonal_one, diagonal_kronecker_eq_reindex_blockDiagonal]
    simp
  have hconj_shift :
      ∀ (k : Fin N) (B : Matrix (Fin (2 * M + 1) × Fin 2) (Fin (2 * M + 1) × Fin 2) ℂ),
        Qinv * (((ringShiftMatrix N ^ (k : ℕ)).map Complex.ofReal) ⊗ₖ B) * Q =
          Matrix.reindex (Equiv.prodComm (Fin (2 * M + 1) × Fin 2) (Fin N))
            (Equiv.prodComm (Fin (2 * M + 1) × Fin 2) (Fin N))
            (Matrix.blockDiagonal
              (fun q : Fin N ↦ (ringRootOfUnity N q ^ (k : ℕ)) • B)) := fun k B ↦ by
    dsimp only [Q, Qinv]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      inv_ringEigenMatrix_mul_shift_pow_mul N k, Matrix.one_mul, Matrix.mul_one,
      diagonal_kronecker_eq_reindex_blockDiagonal]
  rw [fullRingFloquetMatrix]
  dsimp only
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sum, Matrix.sum_mul, hconj_one]
  simp_rw [hconj_shift]
  ext ⟨q, i⟩ ⟨r, j⟩
  by_cases hqr : q = r <;>
    simp [Matrix.sub_apply, Matrix.sum_apply, Matrix.reindex_apply, Matrix.blockDiagonal_apply,
      ringFloquetMatrix_def, hqr, mul_assoc]

/-- Determinant product factorization: the full `2N(2M + 1) × 2N(2M + 1)` network Floquet
determinant equals `∏_{q=0}^{N-1} ℰ_q(λ)`. -/
theorem fullRingFloquetDet_eq_prod (M N : ℕ) [NeZero N]
    (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ) (wProf : ℕ → ℝ) (T : ℝ)
    (X : Fin (2 * M + 1) × Fin 2 → ℝ) (lam : ℂ) :
    fullRingFloquetDet M N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf T X lam =
      ∏ q : Fin N, ringFloquetDet M N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf T X q lam := by
  set Q := ringEigenMatrix N ⊗ₖ
    (1 : Matrix (Fin (2 * M + 1) × Fin 2) (Fin (2 * M + 1) × Fin 2) ℂ)
  set Qinv := (ringEigenMatrix N)⁻¹ ⊗ₖ
    (1 : Matrix (Fin (2 * M + 1) × Fin 2) (Fin (2 * M + 1) × Fin 2) ℂ)
  have hPinvP : (ringEigenMatrix N)⁻¹ * ringEigenMatrix N = 1 := by
    rw [inv_ringEigenMatrix_eq, ringEigenMatrix_conjTranspose_mul_self]
  have hQinvQ : Qinv * Q = 1 := by
    dsimp only [Q, Qinv]
    rw [← Matrix.mul_kronecker_mul, hPinvP, Matrix.mul_one, Matrix.one_kronecker_one]
  have hdet_prod : Qinv.det * Q.det = 1 := by
    rw [← Matrix.det_mul, hQinvQ, Matrix.det_one]
  have hconj := conj_fullRingFloquetMatrix_eq_blockDiagonal M N κ β Iu Iv wuu wvu wuv wvv
    τ₀ ε c wProf T X lam
  have hdet_conj :
      (Qinv * fullRingFloquetMatrix M N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf T X lam * Q).det =
        fullRingFloquetDet M N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf T X lam := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, hdet_prod, one_mul, fullRingFloquetDet]
  rw [← hdet_conj, hconj, Matrix.det_reindex_self, Matrix.det_blockDiagonal]
  rfl

/-! ### Section 4: Mode-Reflection Symmetry, Conjugate Symmetry, and Zero-Eigenvalue Theorems -/

private lemma ringRootOfUnity_neg_pow_neg (N : ℕ) [NeZero N] (q k : Fin N) :
    ringRootOfUnity N (-q) ^ ((-k : Fin N) : ℕ) = ringRootOfUnity N q ^ (k : ℕ) := by
  rw [ringRootOfUnity_def, ringRootOfUnity_def, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have hN_pos : 0 < N := NeZero.pos N
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hmod_q : ((-q : Fin N) : ℤ) ≡ -(q : ℤ) [ZMOD (N : ℤ)] := by
    refine Int.modEq_iff_dvd.mpr ⟨if (q : ℕ) = 0 then 0 else -1, ?_⟩
    rw [Fin.val_neg']
    have hq_lt : (q : ℕ) < N := q.isLt
    by_cases hq0 : (q : ℕ) = 0
    · simp [hq0]
    · rw [Nat.mod_eq_of_lt (by omega)]
      simp [hq0]
      omega
  have hmod_k : ((-k : Fin N) : ℤ) ≡ -(k : ℤ) [ZMOD (N : ℤ)] := by
    refine Int.modEq_iff_dvd.mpr ⟨if (k : ℕ) = 0 then 0 else -1, ?_⟩
    rw [Fin.val_neg']
    have hk_lt : (k : ℕ) < N := k.isLt
    by_cases hk0 : (k : ℕ) = 0
    · simp [hk0]
    · rw [Nat.mod_eq_of_lt (by omega)]
      simp [hk0]
      omega
  have hprod : (((-q : Fin N) : ℤ) * ((-k : Fin N) : ℤ)) ≡ ((q : ℤ) * (k : ℤ)) [ZMOD (N : ℤ)] := by
    calc (((-q : Fin N) : ℤ) * ((-k : Fin N) : ℤ))
        ≡ (-(q : ℤ)) * (-(k : ℤ)) [ZMOD (N : ℤ)] := hmod_q.mul hmod_k
      _ = (q : ℤ) * (k : ℤ) := by ring
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hprod.symm
  have hm_cast : ((((-q : Fin N) : ℕ) * ((-k : Fin N) : ℕ) : ℕ) : ℂ) =
      (((q : ℕ) * (k : ℕ) : ℕ) : ℂ) + (m : ℂ) * (N : ℂ) := by
    have hm' : (((-q : Fin N) : ℤ) * ((-k : Fin N) : ℤ)) = (q : ℤ) * (k : ℤ) + m * (N : ℤ) := by
      linarith
    exact_mod_cast hm'
  have hexp :
      ((-k : Fin N) : ℕ) * (2 * Real.pi * Complex.I * ((-q : Fin N) : ℂ) / (N : ℂ)) =
        (k : ℕ) * (2 * Real.pi * Complex.I * (q : ℂ) / (N : ℂ)) +
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
    have h1 :
        ((-k : Fin N) : ℕ) * (2 * Real.pi * Complex.I * ((-q : Fin N) : ℂ) / (N : ℂ)) =
          2 * Real.pi * Complex.I * ((((-q : Fin N) : ℕ) * ((-k : Fin N) : ℕ) : ℕ) : ℂ) /
            (N : ℂ) := by
      push_cast; ring
    rw [h1, hm_cast]
    push_cast
    field_simp [hN_ne]
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Mode-reflection symmetry of the ring Floquet matrix: `ringFloquetMatrix ... (-q) lam =
ringFloquetMatrix ... q lam` for all `q : Fin N` and `λ ∈ ℂ` (due to cyclic distance symmetry
`dist(-k, 0) = dist(k, 0)`). -/
theorem ringFloquetMatrix_neg_mode (M N : ℕ) [NeZero N]
    (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ) (wProf : ℕ → ℝ) (T : ℝ)
    (X : Fin (2 * M + 1) × Fin 2 → ℝ) (q : Fin N) (lam : ℂ) :
    ringFloquetMatrix M N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf T X (-q) lam =
      ringFloquetMatrix M N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf T X q lam := by
  rw [ringFloquetMatrix_def, ringFloquetMatrix_def]
  dsimp only
  congr 1
  refine Fintype.sum_equiv (Equiv.neg (Fin N))
    (fun k ↦ (ringRootOfUnity N (-q) ^ (k : ℕ) *
        Complex.exp (-lam * (ringDelayAt N τ₀ c k : ℂ))) •
      (hbBlockDiag M 2 (fun n ↦ (ringUpsilon κ *
        ringVarBlockAt N β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf
          (ringSyncSampleU M T X) (ringSyncSampleV M T X) k
          (sampleTime M T n)).map Complex.ofReal) *
        hbVandermondeKron M 2 * hbDelayGammaKron M 2 T (ringDelayAt N τ₀ c k) *
        hbVandermondeInvKron M 2))
    (fun k ↦ (ringRootOfUnity N q ^ (k : ℕ) *
        Complex.exp (-lam * (ringDelayAt N τ₀ c k : ℂ))) •
      (hbBlockDiag M 2 (fun n ↦ (ringUpsilon κ *
        ringVarBlockAt N β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf
          (ringSyncSampleU M T X) (ringSyncSampleV M T X) k
          (sampleTime M T n)).map Complex.ofReal) *
        hbVandermondeKron M 2 * hbDelayGammaKron M 2 T (ringDelayAt N τ₀ c k) *
        hbVandermondeInvKron M 2)) fun k ↦ ?_
  simp only [Equiv.neg_apply]
  have hdist : ringDist N (-k) 0 = ringDist N k 0 := by
    have h := ringDist_eq_ringDist_sub_zero N k 0
    simpa using h.symm
  have hdel : ringDelayAt N τ₀ c (-k) = ringDelayAt N τ₀ c k := by
    by_cases hk : k = 0
    · subst hk; simp
    · have hnk : -k ≠ 0 := neg_ne_zero.mpr hk
      rw [ringDelayAt_of_ne_zero N τ₀ c hnk, ringDelayAt_of_ne_zero N τ₀ c hk, hdist]
  have hblk : ∀ t : ℝ,
      ringVarBlockAt N β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf
        (ringSyncSampleU M T X) (ringSyncSampleV M T X) (-k) t =
      ringVarBlockAt N β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf
        (ringSyncSampleU M T X) (ringSyncSampleV M T X) k t := fun t ↦ by
    by_cases hk : k = 0
    · subst hk; simp
    · have hnk : -k ≠ 0 := neg_ne_zero.mpr hk
      rw [ringVarBlockAt_of_ne_zero N _ _ _ _ _ _ _ _ _ _ _ _ _ hnk,
        ringVarBlockAt_of_ne_zero N _ _ _ _ _ _ _ _ _ _ _ _ _ hk]
      simp only [ringVarBlock_def, hdist]
  have hroot : ringRootOfUnity N q ^ ((-k : Fin N) : ℕ) = ringRootOfUnity N (-q) ^ (k : ℕ) := by
    simpa using (ringRootOfUnity_neg_pow_neg N q (-k)).symm
  rw [hroot, hdel]
  simp_rw [hblk]

/-- Mode-reflection symmetry of the ring Floquet determinant: `ℰ_{-q}(λ) = ℰ_q(λ)` for all
`q : Fin N` and `λ ∈ ℂ`. -/
theorem ringFloquetDet_neg_mode (M N : ℕ) [NeZero N]
    (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ) (wProf : ℕ → ℝ) (T : ℝ)
    (X : Fin (2 * M + 1) × Fin 2 → ℝ) (q : Fin N) (lam : ℂ) :
    ringFloquetDet M N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf T X (-q) lam =
      ringFloquetDet M N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf T X q lam := by
  rw [ringFloquetDet_def, ringFloquetDet_def, ringFloquetMatrix_neg_mode]

private lemma star_hbConj_diag_entry_ring (M : ℕ) (d₁ d₂ : Fin (2 * M + 1) → ℂ)
    (hrev : ∀ m, starRingEnd ℂ (d₁ m) = d₂ (revMode M m)) (n k : Fin (2 * M + 1)) :
    starRingEnd ℂ ((hbVandermonde M * Matrix.diagonal d₁ * hbVandermondeInv M) n k) =
      (hbVandermonde M * Matrix.diagonal d₂ * hbVandermondeInv M) n k := by
  have hS : ∀ a b : Fin (2 * M + 1),
      starRingEnd ℂ (hbVandermonde M a b) = hbVandermonde M a (revMode M b) := fun a b ↦ by
    rw [hbVandermonde_apply, hbVandermonde_apply, modeIndex_revMode, Int.cast_neg,
      ← Complex.exp_conj]
    congr 1; simp only [map_div₀, map_mul, map_add, map_ofNat, map_one, ← Complex.ofReal_intCast,
      ← Complex.ofReal_natCast, Complex.conj_ofReal, Complex.conj_I]; ring
  have hSinv : ∀ a b : Fin (2 * M + 1),
      starRingEnd ℂ (hbVandermondeInv M a b) = hbVandermondeInv M (revMode M a) b := fun a b ↦ by
    rw [hbVandermondeInv_apply, hbVandermondeInv_apply, modeIndex_revMode, Int.cast_neg]
    simp only [map_mul, map_inv₀, map_neg, map_add, map_ofNat, map_one, ← Complex.ofReal_natCast,
      ← Complex.ofReal_intCast, ← Complex.exp_conj, map_div₀, Complex.conj_ofReal, Complex.conj_I]
    ring_nf
  have happly : ∀ d : Fin (2 * M + 1) → ℂ,
      (hbVandermonde M * Matrix.diagonal d * hbVandermondeInv M) n k =
        ∑ m : Fin (2 * M + 1), hbVandermonde M n m * d m * hbVandermondeInv M m k := fun d ↦ by
    rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Matrix.mul_diagonal]
  rw [happly d₁, happly d₂, map_sum]
  have hterm : ∀ m : Fin (2 * M + 1),
      starRingEnd ℂ (hbVandermonde M n m * d₁ m * hbVandermondeInv M m k) =
        hbVandermonde M n (revMode M m) * d₂ (revMode M m) *
          hbVandermondeInv M (revMode M m) k := fun m ↦ by
    simp only [map_mul, hS n m, hrev m, hSinv m k]
  simp_rw [hterm]
  exact Fintype.sum_equiv ⟨revMode M, revMode M, revMode_revMode M, revMode_revMode M⟩
    _ _ fun _ ↦ rfl

private lemma hbBlockDiag_mul_kron_one (M p : ℕ)
    (J : Fin (2 * M + 1) → Matrix (Fin p) (Fin p) ℂ)
    (A : Matrix (Fin (2 * M + 1)) (Fin (2 * M + 1)) ℂ)
    (n k : Fin (2 * M + 1)) (α β : Fin p) :
    (hbBlockDiag M p J * (A ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ))) (n, α) (k, β) =
      J n α β * A n k := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single_of_mem n (Finset.mem_univ n)]
  · rw [Finset.sum_eq_single_of_mem β (Finset.mem_univ β)]
    · simp
    · intro γ _ hγβ; simp [hγβ]
  · intro m _ hmn; exact Finset.sum_eq_zero fun γ _ ↦ by simp [hmn.symm]

/-- Complex-conjugate symmetry of the ring Floquet determinant for every mode `q`:
`ℰ_q(conj λ) = conj (ℰ_q(λ))` for all `λ ∈ ℂ`. -/
theorem ringFloquetDet_conj (M N : ℕ) [NeZero N]
    (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ) (wProf : ℕ → ℝ) (T : ℝ)
    (X : Fin (2 * M + 1) × Fin 2 → ℝ) (q : Fin N) (lam : ℂ) :
    ringFloquetDet M N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf T X q (starRingEnd ℂ lam) =
      starRingEnd ℂ (ringFloquetDet M N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf T X q lam) := by
  rw [← ringFloquetDet_neg_mode M N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf T X q
    (starRingEnd ℂ lam)]
  rw [ringFloquetDet_def, ringFloquetDet_def]
  have hmat :
      ringFloquetMatrix M N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf T X (-q) (starRingEnd ℂ lam) =
        (ringFloquetMatrix M N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf T X q lam).map
          (starRingEnd ℂ) := by
    have hL : ∀ n k : Fin (2 * M + 1),
        (hbVandermonde M * hbVecFloquetL M T (starRingEnd ℂ lam) * hbVandermondeInv M) n k =
          starRingEnd ℂ ((hbVandermonde M * hbVecFloquetL M T lam * hbVandermondeInv M) n k) := by
      intro n k
      have hdiag : ∀ z : ℂ, hbVecFloquetL M T z =
          Matrix.diagonal fun m ↦ z + Complex.I * (modeFreq M T m : ℂ) := fun z ↦ by
        ext a b; rw [hbVecFloquetL_apply, Matrix.diagonal_apply]
      rw [hdiag, hdiag]
      refine (star_hbConj_diag_entry_ring M _ _ (fun m ↦ ?_) n k).symm
      simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, modeFreq_revMode,
        Complex.ofReal_neg]; ring
    have hgamma : ∀ (τ : ℝ) (n k : Fin (2 * M + 1)),
        (hbVandermonde M * hbDelayGamma M T τ * hbVandermondeInv M) n k =
          starRingEnd ℂ ((hbVandermonde M * hbDelayGamma M T τ * hbVandermondeInv M) n k) := by
      intro τ n k
      have hdiag : hbDelayGamma M T τ =
          Matrix.diagonal fun m ↦ Complex.exp (-Complex.I * (modeFreq M T m : ℂ) * (τ : ℂ)) := by
        ext a b; rw [hbDelayGamma_apply, Matrix.diagonal_apply]
      rw [hdiag]
      refine (star_hbConj_diag_entry_ring M _ _ (fun m ↦ ?_) n k).symm
      rw [← Complex.exp_conj]
      simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, modeFreq_revMode,
        Complex.ofReal_neg]; ring_nf
    have hroot : ∀ k : Fin N,
        ringRootOfUnity N (-q) ^ (k : ℕ) =
          starRingEnd ℂ (ringRootOfUnity N q ^ (k : ℕ)) := fun k ↦ by
      rw [ringRootOfUnity_def, ringRootOfUnity_def, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
        ← Complex.exp_conj]
      have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      have hmod_q : ((-q : Fin N) : ℤ) ≡ -(q : ℤ) [ZMOD (N : ℤ)] := by
        refine Int.modEq_iff_dvd.mpr ⟨if (q : ℕ) = 0 then 0 else -1, ?_⟩
        rw [Fin.val_neg']
        have hq_lt : (q : ℕ) < N := q.isLt
        by_cases hq0 : (q : ℕ) = 0
        · simp [hq0]
        · rw [Nat.mod_eq_of_lt (by omega)]
          split_ifs; omega
      obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hmod_q.symm
      have hm_cast : (((-q : Fin N) : ℕ) : ℂ) = -((q : ℕ) : ℂ) + (m : ℂ) * (N : ℂ) := by
        have hm' : ((-q : Fin N) : ℤ) = -(q : ℤ) + m * (N : ℤ) := by linarith
        exact_mod_cast hm'
      have hexp :
          (k : ℕ) * (2 * Real.pi * Complex.I * ((-q : Fin N) : ℂ) / (N : ℂ)) =
            starRingEnd ℂ ((k : ℕ) * (2 * Real.pi * Complex.I * (q : ℂ) / (N : ℂ))) +
              ((m * (k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [hm_cast]
        simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_natCast,
          Complex.conj_I, Int.cast_mul, Int.cast_natCast]
        field_simp [hN_ne]
      rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    ext ⟨n, α⟩ ⟨k, γ⟩
    rw [Matrix.map_apply, ringFloquetMatrix_def, ringFloquetMatrix_def]
    dsimp only
    have hmul_assoc : ∀ J : Matrix (Fin (2 * M + 1) × Fin 2) (Fin (2 * M + 1) × Fin 2) ℂ,
        ∀ τ : ℝ,
          J * hbVandermondeKron M 2 * hbDelayGammaKron M 2 T τ * hbVandermondeInvKron M 2 =
            J * (hbVandermondeKron M 2 * hbDelayGammaKron M 2 T τ * hbVandermondeInvKron M 2) :=
      fun _ _ ↦ by simp only [Matrix.mul_assoc]
    simp_rw [hmul_assoc]
    rw [hbVandermondeKron_mul_floquetLKron_mul_inv, hbVandermondeKron_mul_floquetLKron_mul_inv]
    simp_rw [hbVandermondeKron_mul_delayGammaKron_mul_inv]
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      hbBlockDiag_mul_kron_one, Matrix.kronecker_apply, Matrix.one_apply, map_sub, map_sum,
      map_mul, Matrix.map_apply, Complex.conj_ofReal]
    have hJNeg1 :
        starRingEnd ℂ
          (hbBlockDiag M 2 (fun _ ↦ (-ringUpsilon κ).map Complex.ofReal) (n, α) (k, γ)) =
        hbBlockDiag M 2 (fun _ ↦ (-ringUpsilon κ).map Complex.ofReal) (n, α) (k, γ) := by
      by_cases hnk : n = k <;> simp [hnk]
    have hone : starRingEnd ℂ (if α = γ then (1 : ℂ) else 0) = if α = γ then 1 else 0 := by
      split_ifs <;> simp
    rw [hJNeg1, hone, hL n k]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp :
        Complex.exp (-(starRingEnd ℂ lam) * (ringDelayAt N τ₀ c j : ℂ)) =
          starRingEnd ℂ (Complex.exp (-lam * (ringDelayAt N τ₀ c j : ℂ))) := by
      rw [← Complex.exp_conj]; simp
    rw [hroot j, hexp]
    congr 2
    exact hgamma (ringDelayAt N τ₀ c j) n k
  simpa [hmat] using
    (RingHom.map_det (starRingEnd ℂ)
      (ringFloquetMatrix M N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf T X q lam)).symm

private lemma hasDerivAt_sub_real (f g : ℝ → ℝ) (f' g' t : ℝ)
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s - g s) (f' - g') t :=
  hf.sub hg

/-- Time-translation zero mode for the synchronous orbit: if `(uBar, vBar)` is a `C²` solution
of `SolvesSyncReduced`, then `(deriv uBar, deriv vBar)` solves the `q = 0` decoupled mode
variational equation `SolvesRingVariationalMode ... 0`. -/
theorem deriv_solvesRingVariationalMode_zero (N : ℕ) [NeZero N]
    (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ) (wProf : ℕ → ℝ)
    (uBar vBar : ℝ → ℝ)
    (hsol : SolvesSyncReduced κ β Iu Iv wuu wvu wuv wvv τ₀ ε
      (fun k ↦ wProf (ringDist N k 0)) (ringDelayAt N τ₀ c) uBar vBar)
    (huC2 : ContDiff ℝ 2 uBar) (hvC2 : ContDiff ℝ 2 vBar) :
    SolvesRingVariationalMode N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar 0
      (fun t a ↦ Complex.ofReal (Fin.cases (deriv uBar t) (fun _ ↦ deriv vBar t) a)) := by
  intro t
  have huDiff : Differentiable ℝ uBar := huC2.differentiable (by norm_num)
  have hvDiff : Differentiable ℝ vBar := hvC2.differentiable (by norm_num)
  have huEq : deriv uBar =
      fun s ↦ -uBar s + activation β (ringSyncDriveU N Iu wuu wvu τ₀ ε c wProf uBar vBar s) := by
    ext s; exact (hsol s).1.deriv
  have hvEq : deriv vBar =
      fun s ↦ (-vBar s + activation β (ringSyncDriveV Iv wuv wvv τ₀ uBar vBar s)) / κ := by
    ext s; exact (hsol s).2.deriv
  have hdriveU : HasDerivAt (ringSyncDriveU N Iu wuu wvu τ₀ ε c wProf uBar vBar)
      (wuu * deriv uBar (t - τ₀) - wvu * deriv vBar (t - τ₀) +
        ε * ∑ k : Fin N, wProf (ringDist N k 0) * deriv uBar (t - ringDelayAt N τ₀ c k)) t := by
    have h1 : HasDerivAt (fun s ↦ Iu + wuu * uBar (s - τ₀) - wvu * vBar (s - τ₀))
        (wuu * deriv uBar (t - τ₀) - wvu * deriv vBar (t - τ₀)) t := by
      have ha : HasDerivAt (fun s ↦ wuu * uBar (s - τ₀)) (wuu * deriv uBar (t - τ₀)) t := by
        simpa [Function.comp_def] using
          ((huDiff (t - τ₀)).hasDerivAt.comp t ((hasDerivAt_id t).sub_const τ₀)).const_mul wuu
      have hb : HasDerivAt (fun s ↦ wvu * vBar (s - τ₀)) (wvu * deriv vBar (t - τ₀)) t := by
        simpa [Function.comp_def] using
          ((hvDiff (t - τ₀)).hasDerivAt.comp t ((hasDerivAt_id t).sub_const τ₀)).const_mul wvu
      exact hasDerivAt_sub_real _ _ _ _ t (ha.const_add Iu) hb
    have h2 : HasDerivAt
        (fun s ↦ ε * ∑ k : Fin N, wProf (ringDist N k 0) * uBar (s - ringDelayAt N τ₀ c k))
        (ε * ∑ k : Fin N, wProf (ringDist N k 0) * deriv uBar (t - ringDelayAt N τ₀ c k)) t := by
      have hsum := HasDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦
        ((huDiff (t - ringDelayAt N τ₀ c k)).hasDerivAt.comp t
          ((hasDerivAt_id t).sub_const (ringDelayAt N τ₀ c k))).const_mul (wProf (ringDist N k 0))
      have hfn :
          (∑ k : Fin N, fun s ↦
            wProf (ringDist N k 0) * (uBar ∘ fun x ↦ id x - ringDelayAt N τ₀ c k) s) =
          fun s ↦ ∑ k : Fin N, wProf (ringDist N k 0) * uBar (s - ringDelayAt N τ₀ c k) := by
        ext s; simp
      rw [hfn] at hsum
      simpa [Function.comp_def] using hsum.const_mul ε
    have hfun : ringSyncDriveU N Iu wuu wvu τ₀ ε c wProf uBar vBar =
        fun s ↦ (Iu + wuu * uBar (s - τ₀) - wvu * vBar (s - τ₀)) +
          ε * ∑ k : Fin N, wProf (ringDist N k 0) * uBar (s - ringDelayAt N τ₀ c k) := by
      ext s; rw [ringSyncDriveU_def]; simp_rw [ringDelayAt_def]
    rw [hfun]; exact h1.add h2
  have hdriveV : HasDerivAt (ringSyncDriveV Iv wuv wvv τ₀ uBar vBar)
      (wuv * deriv uBar (t - τ₀) - wvv * deriv vBar (t - τ₀)) t := by
    have ha : HasDerivAt (fun s ↦ wuv * uBar (s - τ₀)) (wuv * deriv uBar (t - τ₀)) t := by
      simpa [Function.comp_def] using
        ((huDiff (t - τ₀)).hasDerivAt.comp t ((hasDerivAt_id t).sub_const τ₀)).const_mul wuv
    have hb : HasDerivAt (fun s ↦ wvv * vBar (s - τ₀)) (wvv * deriv vBar (t - τ₀)) t := by
      simpa [Function.comp_def] using
        ((hvDiff (t - τ₀)).hasDerivAt.comp t ((hasDerivAt_id t).sub_const τ₀)).const_mul wvv
    have hfun : ringSyncDriveV Iv wuv wvv τ₀ uBar vBar =
        fun s ↦ Iv + wuv * uBar (s - τ₀) - wvv * vBar (s - τ₀) := by
      ext s; rw [ringSyncDriveV_def]
    rw [hfun]
    exact hasDerivAt_sub_real _ _ _ _ t (ha.const_add Iv) hb
  have hactU : HasDerivAt (activation β)
      (deriv (activation β) (ringSyncDriveU N Iu wuu wvu τ₀ ε c wProf uBar vBar t))
      (ringSyncDriveU N Iu wuu wvu τ₀ ε c wProf uBar vBar t) := by
    rw [deriv_activation]; exact hasDerivAt_activation β _
  have hactV : HasDerivAt (activation β)
      (deriv (activation β) (ringSyncDriveV Iv wuv wvv τ₀ uBar vBar t))
      (ringSyncDriveV Iv wuv wvv τ₀ uBar vBar t) := by
    rw [deriv_activation]; exact hasDerivAt_activation β _
  have hdu : HasDerivAt (deriv uBar)
      (-deriv uBar t + deriv (activation β) (ringSyncDriveU N Iu wuu wvu τ₀ ε c wProf uBar vBar t) *
        (wuu * deriv uBar (t - τ₀) - wvu * deriv vBar (t - τ₀) +
          ε * ∑ k : Fin N, wProf (ringDist N k 0) * deriv uBar (t - ringDelayAt N τ₀ c k))) t := by
    have hdu0 :
        HasDerivAt
          (fun s ↦ -uBar s + activation β (ringSyncDriveU N Iu wuu wvu τ₀ ε c wProf uBar vBar s))
          (-deriv uBar t +
            deriv (activation β) (ringSyncDriveU N Iu wuu wvu τ₀ ε c wProf uBar vBar t) *
              (wuu * deriv uBar (t - τ₀) - wvu * deriv vBar (t - τ₀) +
                ε * ∑ k : Fin N, wProf (ringDist N k 0) * deriv uBar (t - ringDelayAt N τ₀ c k)))
          t :=
      (huDiff t).hasDerivAt.neg.add (hactU.comp t hdriveU)
    exact (congrArg (fun fn : ℝ → ℝ ↦ HasDerivAt fn _ t) huEq).mpr hdu0
  have hdv : HasDerivAt (deriv vBar)
      (κ⁻¹ * (-deriv vBar t + deriv (activation β) (ringSyncDriveV Iv wuv wvv τ₀ uBar vBar t) *
        (wuv * deriv uBar (t - τ₀) - wvv * deriv vBar (t - τ₀)))) t := by
    have hdiv :
        deriv vBar =
          fun s ↦ κ⁻¹ * (-vBar s + activation β (ringSyncDriveV Iv wuv wvv τ₀ uBar vBar s)) := by
      rw [hvEq]; ext s; simp [div_eq_inv_mul]
    have hdv0 :
        HasDerivAt
          (fun s ↦ κ⁻¹ * (-vBar s + activation β (ringSyncDriveV Iv wuv wvv τ₀ uBar vBar s)))
          (κ⁻¹ * (-deriv vBar t + deriv (activation β) (ringSyncDriveV Iv wuv wvv τ₀ uBar vBar t) *
            (wuv * deriv uBar (t - τ₀) - wvv * deriv vBar (t - τ₀)))) t :=
      ((hvDiff t).hasDerivAt.neg.add (hactV.comp t hdriveV)).const_mul κ⁻¹
    exact (congrArg (fun fn : ℝ → ℝ ↦ HasDerivAt fn _ t) hdiv).mpr hdv0
  rw [hasDerivAt_pi_fin_two, Fin.forall_fin_two]
  have h0_zero : ringRootOfUnity N 0 = 1 := by simp [ringRootOfUnity_def]
  have hcases_zero : ∀ (u v : ℝ),
      Fin.cases u (fun _ : Fin 1 ↦ v) 0 = u := fun _ _ ↦ rfl
  have hcases_one : ∀ (u v : ℝ),
      Fin.cases u (fun _ : Fin 1 ↦ v) 1 = v := fun _ _ ↦ rfl
  constructor
  · simp only [Fin.cases_zero]
    refine hdu.ofReal_comp.congr_deriv ?_
    simp only [h0_zero, one_pow, one_smul, Pi.add_apply, Pi.neg_apply, Finset.sum_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, ringUpsilon_zero_zero,
      ringUpsilon_zero_one, Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, add_zero]
    simp_rw [hcases_zero, hcases_one]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin N)),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin N))]
    simp only [ringVarBlockAt_zero, ringVarBlock0_def, ringDelayAt_zero, ringDist_self,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hrest :
        ∑ x ∈ Finset.univ.erase (0 : Fin N),
          (Complex.ofReal
              (ringVarBlockAt N β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar x t 0 0) *
            Complex.ofReal (deriv uBar (t - ringDelayAt N τ₀ c x)) +
          Complex.ofReal
              (ringVarBlockAt N β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar x t 0 1) *
            Complex.ofReal (deriv vBar (t - ringDelayAt N τ₀ c x))) =
        ∑ x ∈ Finset.univ.erase (0 : Fin N),
          (Complex.ofReal
              (deriv (activation β) (ringSyncDriveU N Iu wuu wvu τ₀ ε c wProf uBar vBar t)) *
            Complex.ofReal ε *
            Complex.ofReal (wProf (ringDist N x 0)) *
            Complex.ofReal (deriv uBar (t - ringDelayAt N τ₀ c x))) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
      rw [ringVarBlockAt_of_ne_zero N _ _ _ _ _ _ _ _ _ _ _ _ _ hk0]
      simp only [ringVarBlock_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_mul]
      ring
    rw [hrest]
    simp only [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_sum]
    simp_rw [mul_add, mul_sub, Finset.mul_sum, mul_assoc]
    ring
  · have hcases1 :
        (fun s ↦ Complex.ofReal (Fin.cases (deriv uBar s) (fun _ ↦ deriv vBar s) (1 : Fin 2))) =
          fun s ↦ Complex.ofReal (deriv vBar s) := rfl
    rw [hcases1]
    refine hdv.ofReal_comp.congr_deriv ?_
    simp only [h0_zero, one_pow, one_smul, Pi.add_apply, Pi.neg_apply, Finset.sum_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, ringUpsilon_one_zero,
      ringUpsilon_one_one, Complex.ofReal_zero, Complex.ofReal_inv, zero_mul, zero_add]
    simp_rw [hcases_zero, hcases_one]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin N))]
    simp only [ringVarBlockAt_zero, ringVarBlock0_def, ringDelayAt_zero,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hrest :
        ∑ x ∈ Finset.univ.erase (0 : Fin N),
          (Complex.ofReal
              (ringVarBlockAt N β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar x t 1 0) *
            Complex.ofReal (deriv uBar (t - ringDelayAt N τ₀ c x)) +
          Complex.ofReal
              (ringVarBlockAt N β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf uBar vBar x t 1 1) *
            Complex.ofReal (deriv vBar (t - ringDelayAt N τ₀ c x))) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
      rw [ringVarBlockAt_of_ne_zero N _ _ _ _ _ _ _ _ _ _ _ _ _ hk0]
      simp [ringVarBlock_def]
    rw [hrest, add_zero]
    simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_neg,
      Complex.ofReal_sub]
    ring

/-- Steady-state mode-`q` bifurcation zero-eigenvalue theorem: at any constant state
`(u₀, v₀)`, if `det(Υ - ∑_{k=0}^{N-1} ω_q^k Υ W_k) = 0`, then `λ = 0` is a root of `ℰ_q(λ)`
for every truncation order `M`. -/
theorem ringFloquetDet_zero_const_eq_zero (M N : ℕ) [NeZero N]
    (κ β Iu Iv wuu wvu wuv wvv τ₀ ε c : ℝ) (wProf : ℕ → ℝ) (T : ℝ)
    (q : Fin N) {u₀ v₀ : ℝ}
    (hdet :
      ((ringUpsilon κ).map Complex.ofReal -
        ∑ k : Fin N,
          (ringRootOfUnity N q ^ (k : ℕ)) •
            (ringUpsilon κ *
              ringVarBlockAt N β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf
                (fun _ ↦ u₀) (fun _ ↦ v₀) k 0).map Complex.ofReal).det = 0) :
    ringFloquetDet M N κ β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf T
      (fun p ↦ ![u₀, v₀] p.2) q 0 = 0 := by
  set X : Fin (2 * M + 1) × Fin 2 → ℝ := fun p ↦ ![u₀, v₀] p.2
  have hconst_u : ringSyncSampleU M T X = fun _ ↦ u₀ := by
    ext t
    have hinv := hbVandermondeInvKron_mulVec_slice M 2 (Complex.ofReal ∘ X)
    have htri : vecTrigPoly M 2 T (hbVandermondeInvKron M 2 *ᵥ (Complex.ofReal ∘ X)) t 0 =
        trigPoly M T (hbVandermondeInv M *ᵥ fun _ ↦ (u₀ : ℂ)) t := by
      rw [vecTrigPoly_def]; congr 1; ext m; exact hinv m 0
    rw [ringSyncSampleU, htri]
    obtain ⟨m₀, hm₀, hvec⟩ := hbVandermondeInv_mulVec_const_ring M (u₀ : ℂ)
    rw [hvec, trigPoly_def, Finset.sum_eq_single m₀]
    · simp [modeFreq_def, hm₀]
    · intro m _ hm; simp [hm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hconst_v : ringSyncSampleV M T X = fun _ ↦ v₀ := by
    ext t
    have hinv := hbVandermondeInvKron_mulVec_slice M 2 (Complex.ofReal ∘ X)
    have htri : vecTrigPoly M 2 T (hbVandermondeInvKron M 2 *ᵥ (Complex.ofReal ∘ X)) t 1 =
        trigPoly M T (hbVandermondeInv M *ᵥ fun _ ↦ (v₀ : ℂ)) t := by
      rw [vecTrigPoly_def]; congr 1; ext m; exact hinv m 1
    rw [ringSyncSampleV, htri]
    obtain ⟨m₀, hm₀, hvec⟩ := hbVandermondeInv_mulVec_const_ring M (v₀ : ℂ)
    rw [hvec, trigPoly_def, Finset.sum_eq_single m₀]
    · simp [modeFreq_def, hm₀]
    · intro m _ hm; simp [hm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hblk_time : ∀ (k : Fin N) (t : ℝ),
      ringVarBlockAt N β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf (fun _ ↦ u₀) (fun _ ↦ v₀) k t =
        ringVarBlockAt N β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf (fun _ ↦ u₀) (fun _ ↦ v₀) k 0 := by
    intro k t
    by_cases hk : k = 0
    · subst hk
      simp [ringVarBlockAt_zero, ringVarBlock0_def, ringSyncDriveU_def, ringSyncDriveV_def]
    · rw [ringVarBlockAt_of_ne_zero N _ _ _ _ _ _ _ _ _ _ _ _ _ hk,
        ringVarBlockAt_of_ne_zero N _ _ _ _ _ _ _ _ _ _ _ _ _ hk]
      simp [ringVarBlock_def, ringSyncDriveU_def]
  obtain ⟨w, hw_ne, hw_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  rw [← exists_ne_zero_ringFloquetMatrix_mulVec_iff]
  refine ⟨fun p ↦ w p.2, fun h ↦ hw_ne (funext fun α ↦ congrFun h (⟨0, by omega⟩, α)), ?_⟩
  have hL : ∀ n α, ((hbVandermondeKron M 2 * hbFloquetLKron M 2 T 0 * hbVandermondeInvKron M 2) *ᵥ
      fun p : Fin (2 * M + 1) × Fin 2 ↦ w p.2) (n, α) = 0 := fun n α ↦ by
    rw [hbVandermondeKron_mul_floquetLKron_mul_inv, kronecker_one_mulVec_slice]
    have hdiag : hbVecFloquetL M T 0 =
        Matrix.diagonal fun m ↦ (0 : ℂ) + Complex.I * (modeFreq M T m : ℂ) := by
      ext a b; rw [hbVecFloquetL_apply, Matrix.diagonal_apply]
    rw [hdiag]
    have h0 := hbConj_diag_mulVec_const_ring M
      (fun m ↦ (0 : ℂ) + Complex.I * (modeFreq M T m : ℂ)) 0 (w α)
      (fun m hm ↦ by simp [modeFreq_def, hm])
    exact (congrFun h0 n).trans (zero_mul _)
  have hG : ∀ k : Fin N,
      (hbVandermondeKron M 2 * hbDelayGammaKron M 2 T (ringDelayAt N τ₀ c k) *
        hbVandermondeInvKron M 2) *ᵥ (fun p : Fin (2 * M + 1) × Fin 2 ↦ w p.2) =
      fun p ↦ w p.2 := fun k ↦
    hbConj_delayGammaKron_const_ring M 2 T (ringDelayAt N τ₀ c k) w
  ext ⟨n, α⟩
  rw [Pi.zero_apply, ringFloquetMatrix_def]
  dsimp only
  rw [hconst_u, hconst_v]
  have hdJk_w : ∀ k : Fin N,
      (hbBlockDiag M 2 (fun m ↦
          (ringUpsilon κ *
            ringVarBlockAt N β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf (fun _ ↦ u₀) (fun _ ↦ v₀) k
              (sampleTime M T m)).map Complex.ofReal) *
        hbVandermondeKron M 2 * hbDelayGammaKron M 2 T (ringDelayAt N τ₀ c k) *
        hbVandermondeInvKron M 2) *ᵥ (fun p : Fin (2 * M + 1) × Fin 2 ↦ w p.2) =
      hbBlockDiag M 2 (fun m ↦
          (ringUpsilon κ *
            ringVarBlockAt N β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf (fun _ ↦ u₀) (fun _ ↦ v₀) k
              (sampleTime M T m)).map Complex.ofReal) *ᵥ (fun p ↦ w p.2) := fun k ↦ by
    have hassoc :
        hbBlockDiag M 2 (fun m ↦
            (ringUpsilon κ *
              ringVarBlockAt N β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf (fun _ ↦ u₀) (fun _ ↦ v₀) k
                (sampleTime M T m)).map Complex.ofReal) *
          hbVandermondeKron M 2 * hbDelayGammaKron M 2 T (ringDelayAt N τ₀ c k) *
          hbVandermondeInvKron M 2 =
        hbBlockDiag M 2 (fun m ↦
            (ringUpsilon κ *
              ringVarBlockAt N β Iu Iv wuu wvu wuv wvv τ₀ ε c wProf (fun _ ↦ u₀) (fun _ ↦ v₀) k
                (sampleTime M T m)).map Complex.ofReal) *
          (hbVandermondeKron M 2 * hbDelayGammaKron M 2 T (ringDelayAt N τ₀ c k) *
            hbVandermondeInvKron M 2) := by simp only [Matrix.mul_assoc]
    rw [hassoc, ← Matrix.mulVec_mulVec, hG k]
  rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.sum_mulVec]
  simp only [Pi.sub_apply, Finset.sum_apply, hL, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  simp_rw [hdJk_w, hbBlockDiag_mulVec, hblk_time]
  have hneg : (-ringUpsilon κ).map Complex.ofReal = -(ringUpsilon κ).map Complex.ofReal := by
    ext i j; simp
  rw [hneg, Matrix.neg_mulVec, Pi.neg_apply]
  have hker_α := congrFun hw_ker α
  rw [Matrix.sub_mulVec, Matrix.sum_mulVec, Pi.sub_apply, Finset.sum_apply] at hker_α
  simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul] at hker_α
  simpa using hker_α

end Papers.arxiv_2509_22495

end
