module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Pacaud, Armin Nurkanović, Anton
   Pozharskiy, Alexis Montoison, and Sungho Shin, "An Augmented Lagrangian Method on GPU for
   Security-Constrained AC Optimal Power Flow", arXiv:2510.13333 (v1, 2025-10-15),
   https://arxiv.org/abs/2510.13333v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_13333.NewtonSystem

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Asymptotic NCL, Barrier-Complementarity, and Reduced-Hessian Witnesses

This module provides unconditional, non-degenerate joint-hypothesis witnesses for the asymptotic
NCL, barrier-complementarity, and strict-complementarity reduced-Hessian theorems in
`NCLSubproblem.lean`, `NCL.lean`, and `NewtonSystem.lean`:

1. **`NCL.exists_infeasible_ncl_feasibility_limit_witness`**: infeasible `Fin 2 × Fin 2 × Fin 2`
   NCL sequence (`r n ≠ 0`) witnessing both `isMin_feasibility_of_tendsto_nclMin_atTop` and
   `isFeasibilityKKT_of_tendsto_subproblemKKT_atTop`.
2. **`NCL.exists_biactive_subproblemKKT_seq_strongStationarity_witness`**: non-constant
   `Fin 1 × Fin 3 × Fin 1` biactive `IsSubproblemKKT` sequence (`r n ≠ 0`, `t n ≠ 0`, `nu0 n ≠ 0`)
   under `HasMPCCLICQ` witnessing `isStronglyStationary_of_tendsto_subproblemKKT_hasMPCCLICQ`.
3. **`NCL.exists_barrierComplementarity_limit_seq_witness`**: `Fin 2 × Fin 2` central-path barrier
   sequence (`μ n → 0`) with both biactive and strictly interior limit components witnessing
   `tendsto_complements_of_barrierComplementarity`.
4. **`NCL.exists_reducedHessian_posDef_strictComplementarity_witness`**: `Fin 1 × Fin 2`
   strict-complementarity reduced-Hessian witness with ambiently indefinite `H` and `blockA` that
   remain strictly positive definite on `ker (blockB J w₁ w₂)`.

## Main declarations

- `NCL.exists_infeasible_ncl_feasibility_limit_witness`,
  `NCL.exists_biactive_subproblemKKT_seq_strongStationarity_witness`,
  `NCL.exists_barrierComplementarity_limit_seq_witness`,
  `NCL.exists_reducedHessian_posDef_strictComplementarity_witness`.

## Source correspondence

- Cross-section intended-domain asymptotic and reduced-Hessian witnesses for
  `arxiv.tex` (`arXiv:2510.13333v1`), Sections III-B–C, IV-A–B,
  and V-B.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_13333

open Matrix
open scoped BigOperators Matrix

namespace NCL

section AsymptoticAndReducedHessianWitnesses

open Filter
open scoped Topology ContDiff

private lemma tendsto_mkVar {ι₀ ιₚ : Type*}
    {w₀ : ℕ → ι₀ → ℝ} {w₁ w₂ : ℕ → ιₚ → ℝ} {w₀Star : ι₀ → ℝ} {w₁Star w₂Star : ιₚ → ℝ}
    (h0 : Tendsto w₀ atTop (𝓝 w₀Star)) (h1 : Tendsto w₁ atTop (𝓝 w₁Star))
    (h2 : Tendsto w₂ atTop (𝓝 w₂Star)) :
    Tendsto (fun n ↦ MPCC.mkVar (w₀ n) (w₁ n) (w₂ n)) atTop
      (𝓝 (MPCC.mkVar w₀Star w₁Star w₂Star)) := by
  have hpi : Tendsto (fun n ↦ Sum.elim (w₀ n) (Sum.elim (w₁ n) (w₂ n))) atTop
      (𝓝 (Sum.elim w₀Star (Sum.elim w₁Star w₂Star))) := by
    rw [tendsto_pi_nhds]
    rintro (j | k | k)
    · exact ((continuous_apply j).tendsto w₀Star).comp h0
    · exact ((continuous_apply k).tendsto w₁Star).comp h1
    · exact ((continuous_apply k).tendsto w₂Star).comp h2
  exact ((PiLp.continuous_toLp 2 (fun _ : MPCC.VarIdx ι₀ ιₚ ↦ ℝ)).tendsto _).comp hpi

private lemma tendsto_one_div_nat_add (c : ℝ) :
    Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + c)) atTop (𝓝 0) := by
  simpa only [one_div, Function.comp_def] using
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma tendsto_one_div_sqrt_nat_add_one :
    Tendsto (fun n : ℕ ↦ 1 / Real.sqrt ((n : ℝ) + 1)) atTop (𝓝 0) := by
  simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))

private lemma contDiff_varCoord {ι₀ ιₚ : Type*} [Fintype ι₀] [Fintype ιₚ]
    (idx : MPCC.VarIdx ι₀ ιₚ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun w : MPCC.VarSpace ι₀ ιₚ ↦ w idx) :=
  (MPCC.coordCLM idx).contDiff

private lemma hasFDerivAt_half_sq_coord {ι₀ ιₚ : Type*} [Fintype ι₀] [Fintype ιₚ]
    (idx : MPCC.VarIdx ι₀ ιₚ) (w : MPCC.VarSpace ι₀ ιₚ) :
    HasFDerivAt (fun v : MPCC.VarSpace ι₀ ιₚ ↦ (1 / 2 : ℝ) * (v idx * v idx))
      (w idx • MPCC.coordCLM idx) w := by
  have hm := (MPCC.hasFDerivAt_coord idx w).mul (MPCC.hasFDerivAt_coord idx w)
  convert hm.const_mul (1 / 2 : ℝ) using 1
  ext d; simp [smul_eq_mul]; ring

private lemma hasMPCCLICQ_biactive_standard (obj : MPCC.VarSpace (Fin 1) (Fin 3) → ℝ) :
    let P : MPCC.VerticalMPCC (Fin 1) (Fin 3) (Fin 1) :=
      { obj := obj, eqCon := fun _ w ↦ MPCC.vecW0 w 0 + MPCC.vecW1 w 0 - 1 }
    let wStar : MPCC.VarSpace (Fin 1) (Fin 3) := MPCC.mkVar ![0] ![1, 0, 0] ![0, 1, 0]
    P.IsFeasible wStar ∧ P.HasMPCCLICQ wStar := by
  intro P wStar
  have hw : P.IsFeasible wStar :=
    ⟨fun i ↦ by fin_cases i; simp [P, wStar], fun j ↦ by fin_cases j; simp [wStar],
      fun k ↦ by fin_cases k <;> simp [SCOPF.complements_iff, wStar]⟩
  refine ⟨hw, ?_⟩
  rw [MPCC.VerticalMPCC.hasMPCCLICQ_iff, (P.relaxedNLP wStar).hasLICQ_iff_forall_sum_eq_zero]
  intro muR lamR hinact hsum
  have hfeq0 : fderiv ℝ (P.eqCon 0) wStar =
      MPCC.coordCLM (.inl 0) + MPCC.coordCLM (.inr (.inl 0)) :=
    (((MPCC.hasFDerivAt_coord (.inl 0) wStar).add
      (MPCC.hasFDerivAt_coord (.inr (.inl 0)) wStar)).sub_const 1).fderiv
  have hfd0 : ∀ j : Fin 1, fderiv ℝ (fun v : MPCC.VarSpace (Fin 1) (Fin 3) ↦
      MPCC.vecW0 v j) wStar = MPCC.coordCLM (.inl j) :=
    fun j ↦ (MPCC.hasFDerivAt_coord (.inl j) wStar).fderiv
  have hfd1 : ∀ k : Fin 3, fderiv ℝ (fun v : MPCC.VarSpace (Fin 1) (Fin 3) ↦
      MPCC.vecW1 v k) wStar = MPCC.coordCLM (.inr (.inl k)) :=
    fun k ↦ (MPCC.hasFDerivAt_coord (.inr (.inl k)) wStar).fderiv
  have hfd2 : ∀ k : Fin 3, fderiv ℝ (fun v : MPCC.VarSpace (Fin 1) (Fin 3) ↦
      MPCC.vecW2 v k) wStar = MPCC.coordCLM (.inr (.inr k)) :=
    fun k ↦ (MPCC.hasFDerivAt_coord (.inr (.inr k)) wStar).fderiv
  have hp0 : (0 : Fin 3) ∈ MPCC.VerticalMPCC.indexPosZero wStar := by simp [wStar]
  have h0p : (1 : Fin 3) ∈ MPCC.VerticalMPCC.indexZeroPos wStar := by simp [wStar]
  have h00 : (2 : Fin 3) ∈ MPCC.VerticalMPCC.indexZeroZero wStar := by simp [wStar]
  have hlam_w1_0 : lamR (.w1Nonneg ⟨0, Or.inl hp0⟩) = 0 :=
    hinact _ (by simp [Optimization.NonlinearProgram.mem_activeSet_iff, wStar])
  have hlam_w2_1 : lamR (.w2Nonneg ⟨1, Or.inl h0p⟩) = 0 :=
    hinact _ (by simp [Optimization.NonlinearProgram.mem_activeSet_iff, wStar])
  have hexp : ∀ d : MPCC.VarSpace (Fin 1) (Fin 3),
      muR (.orig 0) * (d (.inl 0) + d (.inr (.inl 0))) +
        muR (.w1Zero ⟨1, h0p⟩) * d (.inr (.inl 1)) +
        muR (.w2Zero ⟨0, hp0⟩) * d (.inr (.inr 0)) +
        lamR (.w0Nonneg 0) * d (.inl 0) +
        lamR (.w1Nonneg ⟨2, Or.inr h00⟩) * d (.inr (.inl 2)) +
        lamR (.w2Nonneg ⟨2, Or.inr h00⟩) * d (.inr (.inr 2)) = 0 := by
    intro d; classical
    have hd := DFunLike.congr_fun hsum d
    have he1 := Fintype.sum_equiv (MPCC.VerticalMPCC.relaxedEqIdxEquiv wStar)
      (fun i ↦ (muR i • fderiv ℝ ((P.relaxedNLP wStar).eqCon i) wStar) d)
      (fun s ↦ (muR ((MPCC.VerticalMPCC.relaxedEqIdxEquiv wStar).symm s) •
        fderiv ℝ ((P.relaxedNLP wStar).eqCon
          ((MPCC.VerticalMPCC.relaxedEqIdxEquiv wStar).symm s)) wStar) d) fun _ ↦ by simp
    have he2 := Fintype.sum_equiv (MPCC.VerticalMPCC.relaxedIneqIdxEquiv wStar)
      (fun j ↦ (lamR j • fderiv ℝ ((P.relaxedNLP wStar).ineqCon j) wStar) d)
      (fun s ↦ (lamR ((MPCC.VerticalMPCC.relaxedIneqIdxEquiv wStar).symm s) •
        fderiv ℝ ((P.relaxedNLP wStar).ineqCon
          ((MPCC.VerticalMPCC.relaxedIneqIdxEquiv wStar).symm s)) wStar) d) fun _ ↦ by simp
    simp only [add_apply, sum_apply, zero_apply] at hd
    rw [he1, he2, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_sum_type] at hd
    have hs_0p : ∀ g : {k : Fin 3 // k ∈ MPCC.VerticalMPCC.indexZeroPos wStar} → ℝ,
        (∑ k, g k) = g ⟨1, h0p⟩ := fun g ↦ by
      rw [Finset.sum_eq_single ⟨1, h0p⟩]
      · intro ⟨k, hk⟩ _ hne; fin_cases k <;> simp [wStar] at hk; exact absurd rfl hne
      · simp
    have hs_p0 : ∀ g : {k : Fin 3 // k ∈ MPCC.VerticalMPCC.indexPosZero wStar} → ℝ,
        (∑ k, g k) = g ⟨0, hp0⟩ := fun g ↦ by
      rw [Finset.sum_eq_single ⟨0, hp0⟩]
      · intro ⟨k, hk⟩ _ hne; fin_cases k <;> simp [wStar] at hk; exact absurd rfl hne
      · simp
    have hs_p00 : ∀ g : {k : Fin 3 // k ∈ MPCC.VerticalMPCC.indexPosZero wStar ∪
        MPCC.VerticalMPCC.indexZeroZero wStar} → ℝ,
        (∑ k, g k) = g ⟨0, Or.inl hp0⟩ + g ⟨2, Or.inr h00⟩ := fun g ↦ by
      have hp : (Finset.univ : Finset {k : Fin 3 // k ∈ MPCC.VerticalMPCC.indexPosZero wStar ∪
          MPCC.VerticalMPCC.indexZeroZero wStar}) = {⟨0, Or.inl hp0⟩, ⟨2, Or.inr h00⟩} := by
        ext ⟨k, hk⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        fin_cases k <;> [exact Or.inl rfl; simp [wStar] at hk; exact Or.inr rfl]
      rw [hp, Finset.sum_pair (fun h ↦ by have := congr_arg Subtype.val h; norm_num at this)]
    have hs_0p0 : ∀ g : {k : Fin 3 // k ∈ MPCC.VerticalMPCC.indexZeroPos wStar ∪
        MPCC.VerticalMPCC.indexZeroZero wStar} → ℝ,
        (∑ k, g k) = g ⟨1, Or.inl h0p⟩ + g ⟨2, Or.inr h00⟩ := fun g ↦ by
      have hp : (Finset.univ : Finset {k : Fin 3 // k ∈ MPCC.VerticalMPCC.indexZeroPos wStar ∪
          MPCC.VerticalMPCC.indexZeroZero wStar}) = {⟨1, Or.inl h0p⟩, ⟨2, Or.inr h00⟩} := by
        ext ⟨k, hk⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        fin_cases k <;> [simp [wStar] at hk; exact Or.inl rfl; exact Or.inr rfl]
      rw [hp, Finset.sum_pair (fun h ↦ by have := congr_arg Subtype.val h; norm_num at this)]
    rw [Fin.sum_univ_one, Fin.sum_univ_one, hs_0p, hs_p0, hs_p00, hs_0p0] at hd
    simp only [MPCC.VerticalMPCC.relaxedEqIdxEquiv_symm_inl,
      MPCC.VerticalMPCC.relaxedEqIdxEquiv_symm_inr_inl,
      MPCC.VerticalMPCC.relaxedEqIdxEquiv_symm_inr_inr,
      MPCC.VerticalMPCC.relaxedIneqIdxEquiv_symm_inl,
      MPCC.VerticalMPCC.relaxedIneqIdxEquiv_symm_inr_inl,
      MPCC.VerticalMPCC.relaxedIneqIdxEquiv_symm_inr_inr,
      MPCC.VerticalMPCC.relaxedNLP_eqCon_orig, MPCC.VerticalMPCC.relaxedNLP_eqCon_w1Zero,
      MPCC.VerticalMPCC.relaxedNLP_eqCon_w2Zero, MPCC.VerticalMPCC.relaxedNLP_ineqCon_w0Nonneg,
      MPCC.VerticalMPCC.relaxedNLP_ineqCon_w1Nonneg,
      MPCC.VerticalMPCC.relaxedNLP_ineqCon_w2Nonneg, hfeq0, hfd0, hfd1, hfd2,
      smul_apply, add_apply, MPCC.coordCLM_apply, smul_eq_mul,
      hlam_w1_0, hlam_w2_1, zero_mul, zero_add] at hd
    linarith
  have h_mu_orig : muR (.orig 0) = 0 := by
    simpa using hexp (MPCC.mkVar ![0] ![1, 0, 0] ![0, 0, 0])
  have h_lam_w0 : lamR (.w0Nonneg 0) = 0 := by
    simpa [h_mu_orig] using hexp (MPCC.mkVar ![1] ![0, 0, 0] ![0, 0, 0])
  have h_mu_w1 : muR (.w1Zero ⟨1, h0p⟩) = 0 := by
    simpa using hexp (MPCC.mkVar ![0] ![0, 1, 0] ![0, 0, 0])
  have h_mu_w2 : muR (.w2Zero ⟨0, hp0⟩) = 0 := by
    simpa using hexp (MPCC.mkVar ![0] ![0, 0, 0] ![1, 0, 0])
  have h_lam_w1_2 : lamR (.w1Nonneg ⟨2, Or.inr h00⟩) = 0 := by
    simpa using hexp (MPCC.mkVar ![0] ![0, 0, 1] ![0, 0, 0])
  have h_lam_w2_2 : lamR (.w2Nonneg ⟨2, Or.inr h00⟩) = 0 := by
    simpa using hexp (MPCC.mkVar ![0] ![0, 0, 0] ![0, 0, 1])
  refine ⟨funext fun idx ↦ ?_, funext fun idx ↦ ?_⟩
  · rcases idx with i | ⟨k, hk⟩ | ⟨k, hk⟩
    · fin_cases i; exact h_mu_orig
    · fin_cases k <;> [simp [wStar] at hk; exact h_mu_w1; simp [wStar] at hk]
    · fin_cases k <;> [exact h_mu_w2; simp [wStar] at hk; simp [wStar] at hk]
  · rcases idx with j | ⟨k, hk⟩ | ⟨k, hk⟩
    · fin_cases j; exact h_lam_w0
    · fin_cases k <;> [exact hlam_w1_0; simp [wStar] at hk; exact h_lam_w1_2]
    · fin_cases k <;> [simp [wStar] at hk; exact hlam_w2_1; exact h_lam_w2_2]

/-- **Joint-hypothesis infeasible NCL feasibility-fallback witness on `Fin 2 × Fin 2 × Fin 2`**:
On the infeasible vertical MPCC minimizing `w₀ 0 + w₁ 0 + w₁ 1 + w₂ 0 + w₂ 1` subject to
`w₀ 0 + w₀ 1 - 1 = 0`, `w₀ 0 - w₀ 1 - 3 = 0`, `w ≥ 0`, `0 ≤ w₁ ⊥ w₂ ≥ 0`, with `ρ n = n + 1 → +∞`
and `lamBar = 0, nu0Bar = 0`:
- the explicit sequence `(w n, r n, t n) → (wStar, rStar, 0)` with `w n = ((2 - 1/(2ρ_n), 0), 0, 0)`
  and `r n = (1 - 1/(2ρ_n), -1 - 1/(2ρ_n)) ≠ 0` globally minimizes `nclObjective` at every `n` and
  satisfies `IsSubproblemKKT` with `(2/ρ_n) • (lam n, xi n, nu1 n, nu2 n, nu0 n) →
  ((2, -2), (0, 4), 0, 0, 0)` (`lamS ≠ 0`, `xiS ≠ 0`);
- simultaneously witnesses every hypothesis and conclusion of both
  `isMin_feasibility_of_tendsto_nclMin_atTop` and `isFeasibilityKKT_of_tendsto_subproblemKKT_atTop`,
  with `0 < feasibilityObjective rStar tStar = 2`. -/
theorem exists_infeasible_ncl_feasibility_limit_witness :
    ∃ (P : MPCC.VerticalMPCC (Fin 2) (Fin 2) (Fin 2))
      (lamBar : ℕ → Fin 2 → ℝ) (nu0Bar : ℕ → Fin 2 → ℝ) (ρ : ℕ → ℝ)
      (w : ℕ → MPCC.VarSpace (Fin 2) (Fin 2)) (r : ℕ → Fin 2 → ℝ) (t : ℕ → Fin 2 → ℝ)
      (lam : ℕ → Fin 2 → ℝ) (xi : ℕ → Fin 2 → ℝ) (nu1 nu2 nu0 : ℕ → Fin 2 → ℝ)
      (wStar : MPCC.VarSpace (Fin 2) (Fin 2)) (rStar : Fin 2 → ℝ) (tStar : Fin 2 → ℝ)
      (lamS : Fin 2 → ℝ) (xiS : Fin 2 → ℝ) (nu1S nu2S nu0S : Fin 2 → ℝ),
      (¬ ∃ w', P.IsFeasible w') ∧
      (∀ n, ρ n = (n : ℝ) + 1) ∧ lamBar = 0 ∧ nu0Bar = 0 ∧
      Tendsto ρ atTop atTop ∧
      Tendsto (fun n i ↦ lamBar n i / ρ n) atTop (𝓝 0) ∧
      Tendsto (fun n k ↦ nu0Bar n k / ρ n) atTop (𝓝 0) ∧
      ContinuousAt P.obj wStar ∧ (∀ i, ContinuousAt (P.eqCon i) wStar) ∧
      ContDiffAt ℝ 1 P.obj wStar ∧ (∀ i, ContDiffAt ℝ 1 (P.eqCon i) wStar) ∧
      (∀ n, IsSubproblemFeasible P (w n) (r n) (t n)) ∧
      (∀ n w' r' t', IsSubproblemFeasible P w' r' t' →
        nclObjective P (lamBar n) (nu0Bar n) (ρ n) (w n) (r n) (t n) ≤
          nclObjective P (lamBar n) (nu0Bar n) (ρ n) w' r' t') ∧
      (∀ n, IsSubproblemKKT P (lamBar n) (nu0Bar n) (ρ n) (w n) (r n) (t n)
        (lam n) (xi n) (nu1 n) (nu2 n) (nu0 n)) ∧
      (∀ n, r n ≠ 0) ∧ rStar ≠ 0 ∧ lamS ≠ 0 ∧ xiS ≠ 0 ∧
      Tendsto w atTop (𝓝 wStar) ∧ Tendsto r atTop (𝓝 rStar) ∧ Tendsto t atTop (𝓝 tStar) ∧
      Tendsto (fun n i ↦ (2 / ρ n) * lam n i) atTop (𝓝 lamS) ∧
      Tendsto (fun n j ↦ (2 / ρ n) * xi n j) atTop (𝓝 xiS) ∧
      Tendsto (fun n k ↦ (2 / ρ n) * nu1 n k) atTop (𝓝 nu1S) ∧
      Tendsto (fun n k ↦ (2 / ρ n) * nu2 n k) atTop (𝓝 nu2S) ∧
      Tendsto (fun n k ↦ (2 / ρ n) * nu0 n k) atTop (𝓝 nu0S) ∧
      IsSubproblemFeasible P wStar rStar tStar ∧
      (∀ w' r' t', IsSubproblemFeasible P w' r' t' →
        feasibilityObjective rStar tStar ≤ feasibilityObjective r' t') ∧
      IsFeasibilityKKT P wStar rStar tStar lamS xiS nu1S nu2S nu0S ∧
      0 < feasibilityObjective rStar tStar := by
  let P : MPCC.VerticalMPCC (Fin 2) (Fin 2) (Fin 2) :=
    { obj := fun w ↦ MPCC.vecW0 w 0 + MPCC.vecW1 w 0 + MPCC.vecW1 w 1 +
        MPCC.vecW2 w 0 + MPCC.vecW2 w 1
      eqCon := fun
        | 0 => fun w ↦ MPCC.vecW0 w 0 + MPCC.vecW0 w 1 - 1
        | 1 => fun w ↦ MPCC.vecW0 w 0 - MPCC.vecW0 w 1 - 3 }
  let lamBar : ℕ → Fin 2 → ℝ := 0
  let nu0Bar : ℕ → Fin 2 → ℝ := 0
  let ρ : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  let w : ℕ → MPCC.VarSpace (Fin 2) (Fin 2) := fun n ↦
    MPCC.mkVar ![2 - 1 / (2 * ρ n), 0] 0 0
  let r : ℕ → Fin 2 → ℝ := fun n ↦ ![1 - 1 / (2 * ρ n), -1 - 1 / (2 * ρ n)]
  let t : ℕ → Fin 2 → ℝ := 0
  let lam : ℕ → Fin 2 → ℝ := fun n ↦ ![ρ n - 1 / 2, -ρ n - 1 / 2]
  let xi : ℕ → Fin 2 → ℝ := fun n ↦ ![0, 2 * ρ n]
  let nu1 : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1
  let nu2 : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1
  let nu0 : ℕ → Fin 2 → ℝ := 0
  let wStar : MPCC.VarSpace (Fin 2) (Fin 2) := MPCC.mkVar ![2, 0] 0 0
  let rStar : Fin 2 → ℝ := ![1, -1]
  let tStar : Fin 2 → ℝ := 0
  let lamS : Fin 2 → ℝ := ![2, -2]
  let xiS : Fin 2 → ℝ := ![0, 4]
  let nu1S : Fin 2 → ℝ := 0
  let nu2S : Fin 2 → ℝ := 0
  let nu0S : Fin 2 → ℝ := 0
  have hρ_ge : ∀ n, 1 ≤ ρ n := fun n ↦ by dsimp [ρ]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hρ_pos : ∀ n, 0 < ρ n := fun n ↦ by linarith [hρ_ge n]
  have hρ_tend : Tendsto ρ atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hinfeas : ¬ ∃ w', P.IsFeasible w' := by
    rintro ⟨w', heq, hw0, -⟩
    have h0 := heq 0; have h1 := heq 1; have h2 := hw0 1
    simp only [P, MPCC.vecW0_apply] at h0 h1 h2; linarith
  have hObj_cd : ContDiff ℝ (⊤ : ℕ∞) P.obj :=
    ((((contDiff_varCoord (.inl 0)).add (contDiff_varCoord (.inr (.inl 0)))).add
      (contDiff_varCoord (.inr (.inl 1)))).add (contDiff_varCoord (.inr (.inr 0)))).add
      (contDiff_varCoord (.inr (.inr 1)))
  have hEq_cd : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (P.eqCon i) := fun i ↦ by
    fin_cases i
    · exact ((contDiff_varCoord (.inl 0)).add (contDiff_varCoord (.inl 1))).sub contDiff_const
    · exact ((contDiff_varCoord (.inl 0)).sub (contDiff_varCoord (.inl 1))).sub contDiff_const
  have hObj1 : ContDiffAt ℝ 1 P.obj wStar :=
    (hObj_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  have hEq1 : ∀ i, ContDiffAt ℝ 1 (P.eqCon i) wStar := fun i ↦
    ((hEq_cd i).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  have hfeas : ∀ n, IsSubproblemFeasible P (w n) (r n) (t n) := fun n ↦ by
    refine ⟨fun i ↦ by fin_cases i <;> simp [P, w, r] <;> ring,
      fun k ↦ by simp [w, t], fun j ↦ ?_, fun k ↦ by simp [w], fun k ↦ by simp [w]⟩
    fin_cases j
    · have hle : 1 / (2 * ρ n) ≤ 1 / 2 :=
        div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith [hρ_ge n])
      simp only [w, MPCC.vecW0_mkVar]; change 0 ≤ 2 - 1 / (2 * ρ n); linarith
    · simp [w]
  have hmin : ∀ n w' r' t', IsSubproblemFeasible P w' r' t' →
      nclObjective P (lamBar n) (nu0Bar n) (ρ n) (w n) (r n) (t n) ≤
        nclObjective P (lamBar n) (nu0Bar n) (ρ n) w' r' t' := by
    intro n w' r' t' ⟨hr', _, hw0', hw1', hw2'⟩
    have hr0' : r' 0 = MPCC.vecW0 w' 0 + MPCC.vecW0 w' 1 - 1 := by
      have := hr' 0; simp only [P, MPCC.vecW0_apply] at this ⊢; linarith
    have hr1' : r' 1 = MPCC.vecW0 w' 0 - MPCC.vecW0 w' 1 - 3 := by
      have := hr' 1; simp only [P, MPCC.vecW0_apply] at this ⊢; linarith
    have hρne : ρ n ≠ 0 := (hρ_pos n).ne'
    have hLHS : nclObjective P (lamBar n) (nu0Bar n) (ρ n) (w n) (r n) (t n) =
        ρ n + 2 - 1 / (4 * ρ n) := by
      rw [nclObjective_def]; simp [lamBar, nu0Bar, dotProduct, Fin.sum_univ_two, P, w, r, t]
      field_simp [hρne]; ring
    have hRHS : nclObjective P (lamBar n) (nu0Bar n) (ρ n) w' r' t' =
        (MPCC.vecW0 w' 0 + MPCC.vecW1 w' 0 + MPCC.vecW1 w' 1 +
          MPCC.vecW2 w' 0 + MPCC.vecW2 w' 1) +
        (ρ n / 2) * ((r' 0 * r' 0 + r' 1 * r' 1) + (t' 0 * t' 0 + t' 1 * t' 1)) := by
      rw [nclObjective_def]; simp [lamBar, nu0Bar, dotProduct, Fin.sum_univ_two, P]
    have hdiff :
        nclObjective P (lamBar n) (nu0Bar n) (ρ n) w' r' t' -
          nclObjective P (lamBar n) (nu0Bar n) (ρ n) (w n) (r n) (t n) =
        ρ n * (MPCC.vecW0 w' 0 - (2 - 1 / (2 * ρ n))) ^ 2 +
          (ρ n * MPCC.vecW0 w' 1 ^ 2 + 2 * ρ n * MPCC.vecW0 w' 1) +
          (ρ n / 2) * (t' 0 * t' 0 + t' 1 * t' 1) +
          (MPCC.vecW1 w' 0 + MPCC.vecW1 w' 1 + MPCC.vecW2 w' 0 + MPCC.vecW2 w' 1) := by
      rw [hLHS, hRHS, hr0', hr1']; field_simp [hρne]; ring
    have h1 : 0 ≤ ρ n * (MPCC.vecW0 w' 0 - (2 - 1 / (2 * ρ n))) ^ 2 :=
      mul_nonneg (hρ_pos n).le (sq_nonneg _)
    have h2 : 0 ≤ ρ n * MPCC.vecW0 w' 1 ^ 2 + 2 * ρ n * MPCC.vecW0 w' 1 :=
      add_nonneg (mul_nonneg (hρ_pos n).le (sq_nonneg _))
        (mul_nonneg (mul_nonneg zero_le_two (hρ_pos n).le) (hw0' 1))
    have h3 : 0 ≤ (ρ n / 2) * (t' 0 * t' 0 + t' 1 * t' 1) :=
      mul_nonneg (half_pos (hρ_pos n)).le (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
    linarith [hw1' 0, hw1' 1, hw2' 0, hw2' 1]
  have hkkt : ∀ n, IsSubproblemKKT P (lamBar n) (nu0Bar n) (ρ n) (w n) (r n) (t n)
      (lam n) (xi n) (nu1 n) (nu2 n) (nu0 n) := fun n ↦ by
    have hρne : ρ n ≠ 0 := (hρ_pos n).ne'
    have hfobj : fderiv ℝ P.obj (w n) =
        MPCC.coordCLM (.inl 0) + MPCC.coordCLM (.inr (.inl 0)) +
          MPCC.coordCLM (.inr (.inl 1)) + MPCC.coordCLM (.inr (.inr 0)) +
          MPCC.coordCLM (.inr (.inr 1)) :=
      (((((MPCC.hasFDerivAt_coord (.inl 0) (w n)).add
        (MPCC.hasFDerivAt_coord (.inr (.inl 0)) (w n))).add
        (MPCC.hasFDerivAt_coord (.inr (.inl 1)) (w n))).add
        (MPCC.hasFDerivAt_coord (.inr (.inr 0)) (w n))).add
        (MPCC.hasFDerivAt_coord (.inr (.inr 1)) (w n))).fderiv
    have hfeq0 : fderiv ℝ (P.eqCon 0) (w n) =
        MPCC.coordCLM (.inl 0) + MPCC.coordCLM (.inl 1) :=
      (((MPCC.hasFDerivAt_coord (.inl 0) (w n)).add
        (MPCC.hasFDerivAt_coord (.inl 1) (w n))).sub_const 1).fderiv
    have hfeq1 : fderiv ℝ (P.eqCon 1) (w n) =
        MPCC.coordCLM (.inl 0) - MPCC.coordCLM (.inl 1) :=
      (((MPCC.hasFDerivAt_coord (.inl 0) (w n)).sub
        (MPCC.hasFDerivAt_coord (.inl 1) (w n))).sub_const 3).fderiv
    refine ⟨?_, fun i ↦ ?_, fun k ↦ by simp [nu0Bar, t, nu0],
      fun i ↦ (hfeas n).1 i, fun j ↦ ?_, fun k ↦ by simp [SCOPF.complements_iff, t, w, nu0],
      fun k ↦ by simp [SCOPF.complements_iff, w, nu1],
      fun k ↦ by simp [SCOPF.complements_iff, w, nu2]⟩
    · ext d
      simp only [Fin.sum_univ_two, hfobj, hfeq0, hfeq1, add_apply, sub_apply, smul_apply,
        MPCC.coordCLM_apply, smul_eq_mul, lam, xi, nu1, nu2, nu0, w, MPCC.vecW1_mkVar,
        MPCC.vecW2_mkVar, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, zero_apply]
      ring
    · fin_cases i <;> simp [lamBar, r, lam] <;> field_simp [hρne] <;> ring
    · fin_cases j
      · exact ⟨(hfeas n).2.2.1 0, le_rfl, by simp [xi]⟩
      · exact ⟨le_rfl, by change 0 ≤ 2 * ρ n; linarith [hρ_pos n], by simp [w]⟩
  have hhalf_inv : Tendsto (fun n ↦ 1 / (2 * ρ n)) atTop (𝓝 0) := by
    simpa [ρ, mul_zero, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      (tendsto_one_div_nat_add (1 : ℝ)).const_mul (1 / 2 : ℝ)
  have hw_tend : Tendsto w atTop (𝓝 wStar) := by
    refine tendsto_mkVar ?_ tendsto_const_nhds tendsto_const_nhds
    rw [tendsto_pi_nhds]; intro j; fin_cases j
    · simpa using tendsto_const_nhds.sub hhalf_inv
    · simp
  have hr_tend : Tendsto r atTop (𝓝 rStar) := by
    rw [tendsto_pi_nhds]; intro i; fin_cases i
    · simpa [r, rStar] using tendsto_const_nhds.sub hhalf_inv
    · simpa [r, rStar] using (tendsto_const_nhds (x := (-1 : ℝ))).sub hhalf_inv
  have hlam_tend : Tendsto (fun n i ↦ (2 / ρ n) * lam n i) atTop (𝓝 lamS) := by
    rw [tendsto_pi_nhds]; intro i
    have hev : (fun n ↦ (2 / ρ n) * lam n i) =
        fun n ↦ (if i = 0 then (2 : ℝ) else -2) - 1 / ρ n := by
      ext n; have hne : ρ n ≠ 0 := (hρ_pos n).ne'
      fin_cases i <;> simp [lam] <;> field_simp [hne]
    rw [hev]; fin_cases i <;> simpa [lamS] using tendsto_const_nhds.sub (tendsto_one_div_nat_add 1)
  have hxi_tend : Tendsto (fun n j ↦ (2 / ρ n) * xi n j) atTop (𝓝 xiS) := by
    rw [tendsto_pi_nhds]; intro j
    have hev : (fun n ↦ (2 / ρ n) * xi n j) = fun _ ↦ xiS j := by
      ext n; have hne : ρ n ≠ 0 := (hρ_pos n).ne'
      fin_cases j <;> simp [xi, xiS]; field_simp [hne]; ring
    rw [hev]; exact tendsto_const_nhds
  have hnu1_tend : Tendsto (fun n k ↦ (2 / ρ n) * nu1 n k) atTop (𝓝 nu1S) := by
    rw [tendsto_pi_nhds]; intro k
    simpa [ρ, nu1, nu1S, div_eq_mul_inv] using (tendsto_one_div_nat_add (1 : ℝ)).const_mul (2 : ℝ)
  have hnu2_tend : Tendsto (fun n k ↦ (2 / ρ n) * nu2 n k) atTop (𝓝 nu2S) := by
    rw [tendsto_pi_nhds]; intro k
    simpa [ρ, nu2, nu2S, div_eq_mul_inv] using (tendsto_one_div_nat_add (1 : ℝ)).const_mul (2 : ℝ)
  have hnu0_tend : Tendsto (fun n k ↦ (2 / ρ n) * nu0 n k) atTop (𝓝 nu0S) := by
    have : (fun n k ↦ (2 / ρ n) * nu0 n k) = fun _ ↦ nu0S := by ext n k; simp [nu0, nu0S]
    rw [this]; exact tendsto_const_nhds
  have hlamBar_tend : Tendsto (fun n i ↦ lamBar n i / ρ n) atTop (𝓝 0) := by
    have : (fun n i ↦ lamBar n i / ρ n) = fun _ ↦ 0 := by ext n i; simp [lamBar]
    rw [this]; exact tendsto_const_nhds
  have hnu0Bar_tend : Tendsto (fun n k ↦ nu0Bar n k / ρ n) atTop (𝓝 0) := by
    have : (fun n k ↦ nu0Bar n k / ρ n) = fun _ ↦ 0 := by ext n k; simp [nu0Bar]
    rw [this]; exact tendsto_const_nhds
  have ⟨hfeas_star, hmin_star⟩ := isMin_feasibility_of_tendsto_nclMin_atTop P hρ_tend hlamBar_tend
    hnu0Bar_tend hw_tend hr_tend tendsto_const_nhds hObj1.continuousAt
    (fun i ↦ (hEq1 i).continuousAt) hfeas hmin
  have hkkt_star := isFeasibilityKKT_of_tendsto_subproblemKKT_atTop P hρ_tend hlamBar_tend
    hnu0Bar_tend hObj1 hEq1 hkkt hw_tend hr_tend tendsto_const_nhds
    hlam_tend hxi_tend hnu1_tend hnu2_tend hnu0_tend
  refine ⟨P, lamBar, nu0Bar, ρ, w, r, t, lam, xi, nu1, nu2, nu0,
    wStar, rStar, tStar, lamS, xiS, nu1S, nu2S, nu0S,
    hinfeas, fun _ ↦ rfl, rfl, rfl, hρ_tend, hlamBar_tend, hnu0Bar_tend,
    hObj1.continuousAt, fun i ↦ (hEq1 i).continuousAt, hObj1, hEq1,
    hfeas, hmin, hkkt, fun n h0 ↦ ?_, fun h0 ↦ ?_, fun h0 ↦ ?_, fun h0 ↦ ?_,
    hw_tend, hr_tend, tendsto_const_nhds,
    hlam_tend, hxi_tend, hnu1_tend, hnu2_tend, hnu0_tend,
    hfeas_star, hmin_star, hkkt_star, ?_⟩
  · have hle : 1 / (2 * ρ n) ≤ 1 / 2 :=
      div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith [hρ_ge n])
    have hev := congr_fun h0 0; simp only [r, Pi.zero_apply, Matrix.cons_val_zero] at hev; linarith
  · have := congr_fun h0 0; simp [rStar] at this
  · have := congr_fun h0 0; simp [lamS] at this
  · have := congr_fun h0 1; simp [xiS] at this
  · rw [feasibilityObjective_def]; simp [dotProduct, Fin.sum_univ_two, rStar, tStar]

/-- **Joint-hypothesis biactive NCL-KKT sequence strong-stationarity witness on
`Fin 1 × Fin 3 × Fin 1`**:
Exhibits a smooth vertical MPCC `P` with all three complementarity strata simultaneously
nonempty at `wStar = ((0), (1, 0, 0), (0, 1, 0))` (`0 ∈ indexPosZero wStar`,
`1 ∈ indexZeroPos wStar`, `2 ∈ indexZeroZero wStar`) and satisfying `P.IsFeasible wStar` and
`P.HasMPCCLICQ wStar`, together with a non-constant converging sequence `(w n, r n, t n) →
(wStar, 0, 0)` (`r n ≠ 0`, `t n ≠ 0`, `nu0 n ≠ 0`, `‖nu0 n‖ ≤ 1`) of `IsSubproblemKKT` points,
concluding `P.IsStronglyStationary wStar` via
`isStronglyStationary_of_tendsto_subproblemKKT_hasMPCCLICQ`. -/
theorem exists_biactive_subproblemKKT_seq_strongStationarity_witness :
    ∃ (P : MPCC.VerticalMPCC (Fin 1) (Fin 3) (Fin 1))
      (lamBar : ℕ → Fin 1 → ℝ) (nu0Bar : ℕ → Fin 3 → ℝ) (ρ : ℕ → ℝ)
      (w : ℕ → MPCC.VarSpace (Fin 1) (Fin 3)) (r : ℕ → Fin 1 → ℝ) (t : ℕ → Fin 3 → ℝ)
      (lam : ℕ → Fin 1 → ℝ) (xi : ℕ → Fin 1 → ℝ) (nu1 nu2 nu0 : ℕ → Fin 3 → ℝ)
      (wStar : MPCC.VarSpace (Fin 1) (Fin 3)) (M : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) P.obj ∧ (∀ i, ContDiff ℝ (⊤ : ℕ∞) (P.eqCon i)) ∧
      P.IsFeasible wStar ∧
      (0 : Fin 3) ∈ MPCC.VerticalMPCC.indexPosZero wStar ∧
      (1 : Fin 3) ∈ MPCC.VerticalMPCC.indexZeroPos wStar ∧
      (2 : Fin 3) ∈ MPCC.VerticalMPCC.indexZeroZero wStar ∧
      ContDiffAt ℝ 1 P.obj wStar ∧ (∀ i, ContDiffAt ℝ 1 (P.eqCon i) wStar) ∧
      P.HasMPCCLICQ wStar ∧
      (∀ m n, m ≠ n → w m ≠ w n) ∧
      (∀ n, r n ≠ 0) ∧ (∀ n, t n ≠ 0) ∧ (∀ n, nu0 n ≠ 0) ∧
      (∀ n, IsSubproblemKKT P (lamBar n) (nu0Bar n) (ρ n) (w n) (r n) (t n)
        (lam n) (xi n) (nu1 n) (nu2 n) (nu0 n)) ∧
      Tendsto w atTop (𝓝 wStar) ∧ Tendsto r atTop (𝓝 0) ∧ Tendsto t atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (w n, r n, t n)) atTop (𝓝 (wStar, 0, 0)) ∧
      (∀ n, ‖nu0 n‖ ≤ M) ∧
      P.IsStronglyStationary wStar := by
  let P : MPCC.VerticalMPCC (Fin 1) (Fin 3) (Fin 1) :=
    { obj := fun w ↦ MPCC.vecW0 w 0 + MPCC.vecW1 w 0 + MPCC.vecW1 w 1 + MPCC.vecW2 w 0 -
        (1 / 2 : ℝ) * (MPCC.vecW1 w 2 * MPCC.vecW1 w 2) -
        (1 / 2 : ℝ) * (MPCC.vecW2 w 2 * MPCC.vecW2 w 2)
      eqCon := fun _ w ↦ MPCC.vecW0 w 0 + MPCC.vecW1 w 0 - 1 }
  let a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  let lamBar : ℕ → Fin 1 → ℝ := 0
  let nu0Bar : ℕ → Fin 3 → ℝ := 0
  let ρ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2) ^ 2
  let w : ℕ → MPCC.VarSpace (Fin 1) (Fin 3) := fun n ↦
    MPCC.mkVar ![a n ^ 2] ![1 - 2 * a n ^ 2, 0, a n] ![0, 1 + a n, a n]
  let r : ℕ → Fin 1 → ℝ := fun n ↦ ![-(a n ^ 2)]
  let t : ℕ → Fin 3 → ℝ := fun n ↦ ![0, 0, a n ^ 2]
  let lam : ℕ → Fin 1 → ℝ := fun _ ↦ ![-1]
  let xi : ℕ → Fin 1 → ℝ := 0
  let nu1 : ℕ → Fin 3 → ℝ := fun _ ↦ ![0, 1, 0]
  let nu2 : ℕ → Fin 3 → ℝ := fun _ ↦ ![1, 0, 0]
  let nu0 : ℕ → Fin 3 → ℝ := fun _ ↦ ![0, 0, 1]
  let wStar : MPCC.VarSpace (Fin 1) (Fin 3) := MPCC.mkVar ![0] ![1, 0, 0] ![0, 1, 0]
  have ha_pos : ∀ n, 0 < a n := fun n ↦ by dsimp [a]; positivity
  have ha_le : ∀ n, a n ≤ 1 / 2 := fun n ↦ by
    dsimp [a]
    exact div_le_div_of_nonneg_left zero_le_one zero_lt_two
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hObj_cd : ContDiff ℝ (⊤ : ℕ∞) P.obj :=
    (((((contDiff_varCoord (.inl 0)).add (contDiff_varCoord (.inr (.inl 0)))).add
      (contDiff_varCoord (.inr (.inl 1)))).add (contDiff_varCoord (.inr (.inr 0)))).sub
      (contDiff_const.mul ((contDiff_varCoord (.inr (.inl 2))).mul
        (contDiff_varCoord (.inr (.inl 2)))))).sub
      (contDiff_const.mul ((contDiff_varCoord (.inr (.inr 2))).mul
        (contDiff_varCoord (.inr (.inr 2)))))
  have hEq_cd : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (P.eqCon i) := fun _ ↦
    ((contDiff_varCoord (.inl 0)).add (contDiff_varCoord (.inr (.inl 0)))).sub contDiff_const
  have hObj1 : ContDiffAt ℝ 1 P.obj wStar :=
    (hObj_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  have hEq1 : ∀ i, ContDiffAt ℝ 1 (P.eqCon i) wStar := fun i ↦
    ((hEq_cd i).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  obtain ⟨hwStar, hlicq⟩ := hasMPCCLICQ_biactive_standard P.obj
  have hkkt : ∀ n, IsSubproblemKKT P (lamBar n) (nu0Bar n) (ρ n) (w n) (r n) (t n)
      (lam n) (xi n) (nu1 n) (nu2 n) (nu0 n) := fun n ↦ by
    have hfobj : fderiv ℝ P.obj (w n) =
        MPCC.coordCLM (.inl 0) + MPCC.coordCLM (.inr (.inl 0)) +
          MPCC.coordCLM (.inr (.inl 1)) + MPCC.coordCLM (.inr (.inr 0)) -
          (w n) (.inr (.inl 2)) • MPCC.coordCLM (.inr (.inl 2)) -
          (w n) (.inr (.inr 2)) • MPCC.coordCLM (.inr (.inr 2)) :=
      ((((((MPCC.hasFDerivAt_coord (.inl 0) (w n)).add
        (MPCC.hasFDerivAt_coord (.inr (.inl 0)) (w n))).add
        (MPCC.hasFDerivAt_coord (.inr (.inl 1)) (w n))).add
        (MPCC.hasFDerivAt_coord (.inr (.inr 0)) (w n))).sub
        (hasFDerivAt_half_sq_coord (.inr (.inl 2)) (w n))).sub
        (hasFDerivAt_half_sq_coord (.inr (.inr 2)) (w n))).fderiv
    have hfeq0 : fderiv ℝ (P.eqCon 0) (w n) =
        MPCC.coordCLM (.inl 0) + MPCC.coordCLM (.inr (.inl 0)) :=
      (((MPCC.hasFDerivAt_coord (.inl 0) (w n)).add
        (MPCC.hasFDerivAt_coord (.inr (.inl 0)) (w n))).sub_const 1).fderiv
    have hne_n : (n : ℝ) + 2 ≠ 0 := by positivity
    have hw1_0_pos : 0 ≤ 1 - 2 * a n ^ 2 := by
      have hsq : a n ^ 2 ≤ 1 / 4 := by nlinarith [ha_pos n, ha_le n]
      linarith
    refine ⟨?_, fun i ↦ ?_, fun k ↦ ?_, fun i ↦ ?_,
      fun j ↦ by fin_cases j; simp [SCOPF.complements_iff, w, xi, (ha_pos n).le],
      fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · ext d
      simp only [Fin.sum_univ_one, Fin.sum_univ_three, hfobj, hfeq0, add_apply, sub_apply,
        smul_apply, MPCC.coordCLM_apply, smul_eq_mul, lam, xi, nu1, nu2, nu0, w,
        MPCC.vecW1_mkVar, MPCC.vecW2_mkVar, MPCC.mkVar_apply_inr_inl, MPCC.mkVar_apply_inr_inr,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, Pi.zero_apply, zero_mul, sub_zero, zero_apply]
      ring
    · fin_cases i; simp [lamBar, ρ, r, a, lam]; field_simp [hne_n]; ring
    · fin_cases k <;> [simp [nu0Bar, t, nu0]; simp [nu0Bar, t, nu0];
        (simp [nu0Bar, ρ, t, a, nu0]; field_simp [hne_n]; ring)]
    · fin_cases i; simp [P, w, r]; ring
    · fin_cases k <;> simp [SCOPF.complements_iff, t, w, nu0, sq]
    · fin_cases k <;> simp [SCOPF.complements_iff, w, nu1, hw1_0_pos, (ha_pos n).le]
    · fin_cases k
      · simp [SCOPF.complements_iff, w, nu2]
      · simp [SCOPF.complements_iff, w, nu2]; linarith [ha_pos n]
      · simp [SCOPF.complements_iff, w, nu2, (ha_pos n).le]
  have ha_tend : Tendsto a atTop (𝓝 0) := tendsto_one_div_nat_add 2
  have ha_sq_tend : Tendsto (fun n ↦ a n ^ 2) atTop (𝓝 0) := by simpa using ha_tend.pow 2
  have hw_tend : Tendsto w atTop (𝓝 wStar) := by
    refine tendsto_mkVar ?_ ?_ ?_
    · rw [tendsto_pi_nhds]; intro j; fin_cases j; simpa using ha_sq_tend
    · rw [tendsto_pi_nhds]; intro k; fin_cases k <;>
        [simpa using tendsto_const_nhds.sub (ha_sq_tend.const_mul 2);
         exact tendsto_const_nhds; simpa using ha_tend]
    · rw [tendsto_pi_nhds]; intro k; fin_cases k <;>
        [exact tendsto_const_nhds; simpa using tendsto_const_nhds.add ha_tend;
         simpa using ha_tend]
  have hr_tend : Tendsto r atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro i; fin_cases i; simpa [r] using ha_sq_tend.neg
  have ht_tend : Tendsto t atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro k; fin_cases k <;>
      [simp [t]; simp [t]; simpa [t] using ha_sq_tend]
  have hnu0_bdd : ∀ n, ‖nu0 n‖ ≤ (1 : ℝ) := fun n ↦ by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro k; fin_cases k <;> norm_num [nu0]
  have hss := isStronglyStationary_of_tendsto_subproblemKKT_hasMPCCLICQ P
    hwStar hObj1 hEq1 hlicq hkkt hw_tend hnu0_bdd
  refine ⟨P, lamBar, nu0Bar, ρ, w, r, t, lam, xi, nu1, nu2, nu0, wStar, 1,
    hObj_cd, hEq_cd, hwStar, by simp [wStar], by simp [wStar], by simp [wStar],
    hObj1, hEq1, hlicq, ?_, ?_, ?_, ?_, hkkt, hw_tend, hr_tend, ht_tend,
    hw_tend.prodMk_nhds (hr_tend.prodMk_nhds ht_tend), hnu0_bdd, hss⟩
  · intro m n hmn heq
    have hc := congr_arg (fun v : MPCC.VarSpace (Fin 1) (Fin 3) ↦ MPCC.vecW1 v 2) heq
    simp only [w, MPCC.vecW1_mkVar, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      a, one_div] at hc
    exact hmn (Nat.cast_injective (by linarith [inv_injective hc] : (m : ℝ) = n))
  · intro n h0; have := congr_fun h0 0; simp only [r, Pi.zero_apply, Matrix.cons_val_zero,
      neg_eq_zero] at this
    exact (sq_pos_of_pos (ha_pos n)).ne' this
  · intro n h0; have := congr_fun h0 2; simp only [t, Pi.zero_apply, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at this
    exact (sq_pos_of_pos (ha_pos n)).ne' this
  · intro n h0; have := congr_fun h0 2; simp [nu0] at this

/-- **Joint-hypothesis central-path barrier complementarity limit witness on `Fin 2 × Fin 2`**:
For `μ n = 1 / (n + 1 : ℝ) → 0`, constructs strictly positive barrier iterates
`(w n, s n, xi n, nu0 n, nu1 n, nu2 n)` satisfying `IsBarrierComplementarity (μ n)` at every `n`
and converging to `(wStar, sStar, xiStar, nu0Star, nu1Star, nu2Star)` with both a biactive
boundary component (`sStar 0 = 0`, `nu0Star 0 = 0`, `vecW1 wStar 0 = 0`, `vecW2 wStar 0 = 0`)
and a strict interior component (`0 < vecW1 wStar 1`, `0 < sStar 1`), concluding all four
`SCOPF.VecComplements` via `tendsto_complements_of_barrierComplementarity`. -/
theorem exists_barrierComplementarity_limit_seq_witness :
    ∃ (μ : ℕ → ℝ) (w : ℕ → MPCC.VarSpace (Fin 2) (Fin 2)) (s : ℕ → Fin 2 → ℝ)
      (xi : ℕ → Fin 2 → ℝ) (nu0 nu1 nu2 : ℕ → Fin 2 → ℝ)
      (wStar : MPCC.VarSpace (Fin 2) (Fin 2)) (sStar : Fin 2 → ℝ) (xiStar : Fin 2 → ℝ)
      (nu0Star nu1Star nu2Star : Fin 2 → ℝ),
      (∀ n, μ n = 1 / ((n : ℝ) + 1)) ∧
      Tendsto μ atTop (𝓝 0) ∧
      (∀ n, IsBarrierComplementarity (μ n) (w n) (s n) (xi n) (nu0 n) (nu1 n) (nu2 n)) ∧
      Tendsto w atTop (𝓝 wStar) ∧ Tendsto s atTop (𝓝 sStar) ∧
      Tendsto xi atTop (𝓝 xiStar) ∧ Tendsto nu0 atTop (𝓝 nu0Star) ∧
      Tendsto nu1 atTop (𝓝 nu1Star) ∧ Tendsto nu2 atTop (𝓝 nu2Star) ∧
      (sStar 0 = 0 ∧ nu0Star 0 = 0 ∧ MPCC.vecW1 wStar 0 = 0 ∧ MPCC.vecW2 wStar 0 = 0) ∧
      (0 < MPCC.vecW1 wStar 1 ∧ 0 < sStar 1) ∧
      (SCOPF.VecComplements (MPCC.vecW0 wStar) xiStar ∧
        SCOPF.VecComplements sStar nu0Star ∧
        SCOPF.VecComplements (MPCC.vecW1 wStar) nu1Star ∧
        SCOPF.VecComplements (MPCC.vecW2 wStar) nu2Star) := by
  let μ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let ε : ℕ → ℝ := fun n ↦ 1 / Real.sqrt ((n : ℝ) + 1)
  let w : ℕ → MPCC.VarSpace (Fin 2) (Fin 2) := fun n ↦
    MPCC.mkVar ![1, μ n] ![ε n, 1] ![ε n, μ n]
  let s : ℕ → Fin 2 → ℝ := fun n ↦ ![ε n, 1]
  let xi : ℕ → Fin 2 → ℝ := fun n ↦ ![μ n, 1]
  let nu0 : ℕ → Fin 2 → ℝ := fun n ↦ ![ε n, μ n]
  let nu1 : ℕ → Fin 2 → ℝ := fun n ↦ ![ε n, μ n]
  let nu2 : ℕ → Fin 2 → ℝ := fun n ↦ ![ε n, 1]
  let wStar : MPCC.VarSpace (Fin 2) (Fin 2) := MPCC.mkVar ![1, 0] ![0, 1] ![0, 0]
  let sStar : Fin 2 → ℝ := ![0, 1]
  let xiStar : Fin 2 → ℝ := ![0, 1]
  let nu0Star : Fin 2 → ℝ := ![0, 0]
  let nu1Star : Fin 2 → ℝ := ![0, 0]
  let nu2Star : Fin 2 → ℝ := ![0, 1]
  have hμ_pos : ∀ n, 0 < μ n := fun n ↦ by dsimp [μ]; positivity
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
  have hε_sq : ∀ n, ε n * ε n = μ n := fun n ↦ by
    have hnn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    dsimp [ε, μ]; rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hnn]
  have hbar : ∀ n, IsBarrierComplementarity (μ n) (w n) (s n) (xi n) (nu0 n) (nu1 n) (nu2 n) :=
    fun n ↦ ⟨fun j ↦ by fin_cases j <;> simp [w, xi, hμ_pos n],
      fun k ↦ by fin_cases k <;> simp [s, nu0, hε_pos n, hμ_pos n, hε_sq n],
      fun k ↦ by fin_cases k <;> simp [w, nu1, hε_pos n, hμ_pos n, hε_sq n],
      fun k ↦ by fin_cases k <;> simp [w, nu2, hε_pos n, hμ_pos n, hε_sq n]⟩
  have hμ_tend : Tendsto μ atTop (𝓝 0) := tendsto_one_div_nat_add 1
  have hε_tend : Tendsto ε atTop (𝓝 0) := tendsto_one_div_sqrt_nat_add_one
  have hw_tend : Tendsto w atTop (𝓝 wStar) := by
    refine tendsto_mkVar ?_ ?_ ?_
    · rw [tendsto_pi_nhds]; intro j; fin_cases j <;> [exact tendsto_const_nhds; exact hμ_tend]
    · rw [tendsto_pi_nhds]; intro k; fin_cases k <;> [exact hε_tend; exact tendsto_const_nhds]
    · rw [tendsto_pi_nhds]; intro k; fin_cases k <;> [exact hε_tend; exact hμ_tend]
  have hs_tend : Tendsto s atTop (𝓝 sStar) := by
    rw [tendsto_pi_nhds]; intro k; fin_cases k <;> [exact hε_tend; exact tendsto_const_nhds]
  have hxi_tend : Tendsto xi atTop (𝓝 xiStar) := by
    rw [tendsto_pi_nhds]; intro j; fin_cases j <;> [exact hμ_tend; exact tendsto_const_nhds]
  have hnu0_tend : Tendsto nu0 atTop (𝓝 nu0Star) := by
    rw [tendsto_pi_nhds]; intro k; fin_cases k <;> [exact hε_tend; exact hμ_tend]
  have hnu1_tend : Tendsto nu1 atTop (𝓝 nu1Star) := by
    rw [tendsto_pi_nhds]; intro k; fin_cases k <;> [exact hε_tend; exact hμ_tend]
  have hnu2_tend : Tendsto nu2 atTop (𝓝 nu2Star) := by
    rw [tendsto_pi_nhds]; intro k; fin_cases k <;> [exact hε_tend; exact tendsto_const_nhds]
  exact ⟨μ, w, s, xi, nu0, nu1, nu2, wStar, sStar, xiStar, nu0Star, nu1Star, nu2Star,
    fun _ ↦ rfl, hμ_tend, hbar, hw_tend, hs_tend, hxi_tend, hnu0_tend, hnu1_tend, hnu2_tend,
    by simp [sStar, nu0Star, wStar], by simp [wStar, sStar],
    tendsto_complements_of_barrierComplementarity hμ_tend hbar hw_tend hs_tend hxi_tend hnu0_tend
      hnu1_tend hnu2_tend⟩

/-- **Joint-hypothesis strict-complementarity reduced-Hessian positive-definiteness witness on
`Fin 1 × Fin 2` (`ι₀ = Fin 1`, `ιₚ = Fin 2`, `ιEq = Fin 1`)**:
With `w₁ = ![1, 0]`, `w₂ = ![0, 1]` (satisfying `SCOPF.VecComplements` and strict complementarity,
with both `(>0, 0)` and `(0, >0)` strata), strictly positive interior point
`w₀ = ![1], w₁Int = ![1, 1/2], w₂Int = ![1/2, 1]`, ambiently indefinite `H = diag(-1, 3, -1, -1, 2)`
positive definite on the nontrivial 2-dimensional nullspace `ker (blockB J w₁ w₂)`, and
`nu0 = ![5, 5]` (rendering `blockA` ambiently indefinite), verifies all hypotheses of
`reducedHessian_posDef_of_strictComplementarity` and concludes positive definiteness of
`blockA H w₀ w₁Int w₂Int xi nu0 nu1 nu2` on `ker (blockB J w₁ w₂)`. -/
theorem exists_reducedHessian_posDef_strictComplementarity_witness :
    ∃ (H : Matrix (MPCC.VarIdx (Fin 1) (Fin 2)) (MPCC.VarIdx (Fin 1) (Fin 2)) ℝ)
      (J : Matrix (Fin 1) (MPCC.VarIdx (Fin 1) (Fin 2)) ℝ)
      (w₀ : Fin 1 → ℝ) (w₁ w₂ w₁Int w₂Int : Fin 2 → ℝ) (xi : Fin 1 → ℝ) (nu0 nu1 nu2 : Fin 2 → ℝ),
      SCOPF.VecComplements w₁ w₂ ∧
      (0 < w₁ 0 ∧ w₂ 0 = 0) ∧ (w₁ 1 = 0 ∧ 0 < w₂ 1) ∧
      (∀ k, 0 < w₁ k ∨ 0 < w₂ k) ∧
      (∀ j, 0 < w₀ j) ∧ (∀ k, 0 < w₁Int k) ∧ (∀ k, 0 < w₂Int k) ∧
      (∀ j, 0 ≤ xi j) ∧ (∀ k, 0 ≤ nu1 k) ∧ (∀ k, 0 ≤ nu2 k) ∧
      (∃ d ≠ 0, blockB J w₁ w₂ *ᵥ d = 0) ∧
      (∃ dNeg : MPCC.VarIdx (Fin 1) (Fin 2) → ℝ,
        dNeg ⬝ᵥ (blockA H w₀ w₁Int w₂Int xi nu0 nu1 nu2 *ᵥ dNeg) < 0) ∧
      (∀ d : MPCC.VarIdx (Fin 1) (Fin 2) → ℝ, d ≠ 0 → blockB J w₁ w₂ *ᵥ d = 0 →
        0 < d ⬝ᵥ (H *ᵥ d)) ∧
      (∀ d : MPCC.VarIdx (Fin 1) (Fin 2) → ℝ, d ≠ 0 → blockB J w₁ w₂ *ᵥ d = 0 →
        0 < d ⬝ᵥ (blockA H w₀ w₁Int w₂Int xi nu0 nu1 nu2 *ᵥ d)) := by
  let H : Matrix (MPCC.VarIdx (Fin 1) (Fin 2)) (MPCC.VarIdx (Fin 1) (Fin 2)) ℝ :=
    Matrix.diagonal (Sum.elim (fun _ ↦ (-1 : ℝ)) (Sum.elim ![3, -1] ![-1, 2]))
  let J : Matrix (Fin 1) (MPCC.VarIdx (Fin 1) (Fin 2)) ℝ :=
    Matrix.of fun _ c ↦ match c with | .inl _ => 1 | .inr (.inl 0) => 1 | _ => 0
  let w₀ : Fin 1 → ℝ := ![1]
  let w₁ : Fin 2 → ℝ := ![1, 0]
  let w₂ : Fin 2 → ℝ := ![0, 1]
  let w₁Int : Fin 2 → ℝ := ![1, 1 / 2]
  let w₂Int : Fin 2 → ℝ := ![1 / 2, 1]
  let xi : Fin 1 → ℝ := ![0]
  let nu0 : Fin 2 → ℝ := ![5, 5]
  let nu1 : Fin 2 → ℝ := ![0, 1]
  let nu2 : Fin 2 → ℝ := ![1, 0]
  have hcomp : SCOPF.VecComplements w₁ w₂ := fun k ↦ by
    fin_cases k <;> simp [SCOPF.complements_iff, w₁, w₂]
  have hstrict : ∀ k, 0 < w₁ k ∨ 0 < w₂ k := fun k ↦ by
    fin_cases k <;> [exact Or.inl zero_lt_one; exact Or.inr zero_lt_one]
  have hw₀ : ∀ j, 0 < w₀ j := fun j ↦ by fin_cases j; norm_num [w₀]
  have hw₁Int : ∀ k, 0 < w₁Int k := fun k ↦ by fin_cases k <;> norm_num [w₁Int]
  have hw₂Int : ∀ k, 0 < w₂Int k := fun k ↦ by fin_cases k <;> norm_num [w₂Int]
  have hxi : ∀ j, 0 ≤ xi j := fun j ↦ by fin_cases j; norm_num [xi]
  have hnu1 : ∀ k, 0 ≤ nu1 k := fun k ↦ by fin_cases k <;> norm_num [nu1]
  have hnu2 : ∀ k, 0 ≤ nu2 k := fun k ↦ by fin_cases k <;> norm_num [nu2]
  have hH : ∀ d : MPCC.VarIdx (Fin 1) (Fin 2) → ℝ, d ≠ 0 → blockB J w₁ w₂ *ᵥ d = 0 →
      0 < d ⬝ᵥ (H *ᵥ d) := by
    intro d hd_ne hker
    have hr0 : d (.inl 0) + d (.inr (.inl 0)) = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
        Fin.sum_univ_two, blockB_def, J] using congr_fun hker (.inl 0)
    have hr1 : d (.inr (.inr 0)) = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
        Fin.sum_univ_two, blockB_def, w₁, w₂] using congr_fun hker (.inr 0)
    have hr2 : d (.inr (.inl 1)) = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
        Fin.sum_univ_two, blockB_def, w₁, w₂] using congr_fun hker (.inr 1)
    have hquad : d ⬝ᵥ (H *ᵥ d) =
        2 * d (.inr (.inl 0)) ^ 2 + 2 * d (.inr (.inr 1)) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal, Fintype.sum_sum_type, Fin.sum_univ_one,
        Fin.sum_univ_two, H, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [show d (.inl 0) = -d (.inr (.inl 0)) by linarith, hr1, hr2]; ring
    rw [hquad]
    by_cases h10 : d (.inr (.inl 0)) = 0
    · have h21 : d (.inr (.inr 1)) ≠ 0 := by
        intro h21; apply hd_ne; ext (j | k | k)
        · have hj : j = 0 := Subsingleton.elim j 0; subst hj; simp only [Pi.zero_apply]; linarith
        · fin_cases k <;> assumption
        · fin_cases k <;> assumption
      have := sq_pos_of_ne_zero h21; nlinarith [sq_nonneg (d (.inr (.inl 0)))]
    · have := sq_pos_of_ne_zero h10; nlinarith [sq_nonneg (d (.inr (.inr 1)))]
  have hker_ex : ∃ d ≠ 0, blockB J w₁ w₂ *ᵥ d = 0 := by
    let d0 : MPCC.VarIdx (Fin 1) (Fin 2) → ℝ :=
      fun | .inl 0 => -1 | .inr (.inl 0) => 1 | _ => 0
    refine ⟨d0, fun h ↦ by have := congr_fun h (.inr (.inl 0)); norm_num [d0] at this, ?_⟩
    ext (i | k)
    · fin_cases i
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, blockB_def, J, d0]
    · fin_cases k <;>
        simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, blockB_def, w₁, w₂, d0]
  have hneg_ex : ∃ dNeg : MPCC.VarIdx (Fin 1) (Fin 2) → ℝ,
      dNeg ⬝ᵥ (blockA H w₀ w₁Int w₂Int xi nu0 nu1 nu2 *ᵥ dNeg) < 0 := by
    let dNeg : MPCC.VarIdx (Fin 1) (Fin 2) → ℝ :=
      fun | .inr (.inl 0) => 1 | .inr (.inr 0) => -1 | _ => 0
    refine ⟨dNeg, ?_⟩
    rw [blockA_def, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add,
      dotProduct_bilinearMatrix_mulVec]
    simp only [dotProduct, Matrix.mulVec_diagonal, Fintype.sum_sum_type, Fin.sum_univ_one,
      Fin.sum_univ_two, H, w₀, w₁Int, w₂Int, xi, nu0, nu1, nu2, dNeg]
    norm_num
  exact ⟨H, J, w₀, w₁, w₂, w₁Int, w₂Int, xi, nu0, nu1, nu2, hcomp,
    by norm_num [w₁, w₂], by norm_num [w₁, w₂], hstrict,
    hw₀, hw₁Int, hw₂Int, hxi, hnu1, hnu2, hker_ex, hneg_ex, hH,
    reducedHessian_posDef_of_strictComplementarity H J hcomp hstrict hw₀ hw₁Int hw₂Int
      hxi hnu1 hnu2 hH⟩

end AsymptoticAndReducedHessianWitnesses

end NCL

end Papers.arxiv_2510_13333
