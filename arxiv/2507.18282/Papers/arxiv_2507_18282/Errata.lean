module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Appelö, Jeffrey W. Banks, William D.
   Henshaw, Ngan Le, Donald W. Schwendeman, "EigenWave: An Optimal O(N) Method for Computing
   Eigenvalues and Eigenvectors by Time-Filtering the Wave Equation", arXiv:2507.18282,
   https://arxiv.org/abs/2507.18282. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Arnoldi
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import Papers.arxiv_2507_18282.ContinuousWaveHoltz
public import Papers.arxiv_2507_18282.KrylovArnoldi

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Compiled-Source Discrepancies and Sharp Repairs for EigenWave (`arXiv:2507.18282`)

This module formalizes counterexamples on genuine carriers together with sharp repaired statements
for four algebraic and algorithmic statement discrepancies in the compiled source of
`arXiv:2507.18282`, under standard Lean axioms:

1. **Implicit-versus-explicit CPU cost ratio** (`tex/implicitVersusExplicit.tex:35-42`,
   `eq:CPUimpExp`): with $N_t = N_p N_{\mathrm{ITS}}$, $T_f = N_p (2\pi / \omega)$, and
   $N_{\mathrm{PPW}} = 2\pi c / (\omega h)$, the factor $N_p$ cancels between $N_t$ and $T_f$,
   and the physical explicit CFL time-step is $\Delta t = K_{\mathrm{CFL}} h / c$ rather than
   $\Delta t = K_{\mathrm{CFL}} h$. We prove the exact scale factor $c / N_p$, exhibit positive
   counterexamples isolating each discrepancy ($c = 1, N_p = 2$ and $N_p = 1, c = 2$), and prove
   the sharp repaired ratio $(C_{\mathrm{imp}} / C_{\mathrm{exp}}) (N_{\mathrm{ITS}}
   K_{\mathrm{CFL}} / N_{\mathrm{PPW}})$.
2. **Wave-solves-per-eigenpair lower bound** (`tex/convergenceProperties.tex:47-53`): with
   $N_e = N_r + 1$ and $N_a = 2 N_r + 1$, performing the stated minimum $N_a - 1 = 2 N_r$
   wave-solves yields $(N_a - 1) / N_r = 2 < 2 + 1 / N_r$ for every $N_r \ge 1$ (and concretely
   at $N_r = 16, N_a = 33, N_{\mathrm{mv}} = 32$). We prove the sharp lower bound $2$ for
   $N_{\mathrm{mv}} \ge N_a - 1$ alongside $N_a / N_r = 2 + 1 / N_r$.
3. **Arnoldi pseudocode matrix-vector product** (`tex/arnoldi.tex:75, 80`, `alg:arnoldi`):
   applying $A$ to the fixed starting vector $v$ at every iteration $j$ instead of $v_j$ leaves
   $A v$ inside $\mathrm{span}\{v_1, v_2\}$ after step $1$, causing modified Gram–Schmidt
   orthogonalization to produce a zero residual at step $2$. We prove this collapse generally
   whenever $\dim \mathcal{K}_2(A, v) = 2$, exhibit it on the symmetric positive-definite matrix
   $A = \mathrm{diag}(1, 2, 3)$ with $v = (1, 1, 1)$ (whose full Krylov space has dimension $3$),
   and verify that the repaired update $w = A v_j$ (with subdiagonal $h_{j+1, j} = \|w\|_2$)
   produces a full $3$-step Arnoldi decomposition spanning $\mathbb{R}^3$.
4. **IRAM restarted residual update** (`tex/arnoldi.tex:120-125`, `alg:IRAM`): forming
   $f_{N_r} = v_{N_r + 1} \beta_{N_r} + f_{N_a} \sigma_{N_r}$ using the unrotated column
   $v_{N_r + 1}$ of $V_{N_a}$ rather than column $N_r + 1$ of $V_{N_a} Q$ breaks the restarted
   $N_r$-step Arnoldi relation whenever $\beta_{N_r} \ne 0$ and $(V_{N_a} Q)_{:, N_r + 1} \ne
   (V_{N_a})_{:, N_r + 1}$. We prove this exact characterization, exhibit a concrete $2 \times 2$
   symmetric counterexample $A = \bigl[\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr]$
   with shift $\mu = 2$ (where both the restarted Arnoldi identity and residual orthogonality fail
   for the unrotated column), and prove the repaired restarted Arnoldi factorization using the
   rotated column $(V_{N_a} Q)_{:, N_r + 1}$.
-/

public section

namespace Papers.arxiv_2507_18282

open Matrix Real
open scoped Matrix

/-! ### 1. Implicit-versus-Explicit CPU Cost Ratio Discrepancies and Repair -/

section CpuRatioErrata

/-- Exact algebraic relation between the implicit-to-explicit CPU cost ratio under literal
`Δt = K_CFL * h` and the right-hand side retaining `N_t = N_p * N_ITS` and `1 / c`: the left-hand
side equals `(c / N_p)` times the stated right-hand side. -/
theorem cpuRatio_literal_eq_scale_claimed {C_imp C_exp c ω h K_CFL : ℝ} {N N_p N_ITS : ℕ}
    (hCexp : C_exp ≠ 0) (hc : c ≠ 0) (hω : ω ≠ 0) (hh : h ≠ 0) (hK : K_CFL ≠ 0)
    (hN : 0 < N) (hNp : 0 < N_p) :
    (C_imp * (N : ℝ) * ((N_p : ℝ) * (N_ITS : ℝ))) /
        (C_exp * (N : ℝ) * (waveHoltzFinalTime N_p ω / (K_CFL * h))) =
      (c / (N_p : ℝ)) *
        ((C_imp / C_exp) *
          (((N_p : ℝ) * (N_ITS : ℝ)) * K_CFL * ω * h / (2 * Real.pi * c))) := by
  rw [waveHoltzFinalTime_def]
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNpR : (N_p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNp.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- General discrepancy for positive parameters: whenever `c ≠ N_p`, the literal implicit-to-
explicit CPU ratio with `Δt = K_CFL * h` differs from the expression containing both `N_t` and
`1 / c`. -/
theorem cpuRatio_literal_ne_claimed {C_imp C_exp c ω h K_CFL : ℝ} {N N_p N_ITS : ℕ}
    (hCimp : 0 < C_imp) (hCexp : 0 < C_exp) (hc : 0 < c) (hω : 0 < ω) (hh : 0 < h)
    (hK : 0 < K_CFL) (hN : 0 < N) (hNp : 0 < N_p) (hNits : 0 < N_ITS) (hne : c ≠ (N_p : ℝ)) :
    (C_imp * (N : ℝ) * ((N_p : ℝ) * (N_ITS : ℝ))) /
        (C_exp * (N : ℝ) * (waveHoltzFinalTime N_p ω / (K_CFL * h))) ≠
      (C_imp / C_exp) *
        (((N_p : ℝ) * (N_ITS : ℝ)) * K_CFL * ω * h / (2 * Real.pi * c)) := by
  rw [cpuRatio_literal_eq_scale_claimed hCexp.ne' hc.ne' hω.ne' hh.ne' hK.ne' hN hNp]
  have hNpR : (0 : ℝ) < (N_p : ℝ) := Nat.cast_pos.mpr hNp
  have hNitsR : (0 : ℝ) < (N_ITS : ℝ) := Nat.cast_pos.mpr hNits
  have hrhs_pos :
      0 < (C_imp / C_exp) * (((N_p : ℝ) * (N_ITS : ℝ)) * K_CFL * ω * h / (2 * Real.pi * c)) := by
    positivity
  intro heq
  have hscale : c / (N_p : ℝ) = 1 :=
    mul_right_cancel₀ hrhs_pos.ne' (by simpa using heq)
  exact hne ((div_eq_one_iff_eq hNpR.ne').mp hscale)

/-- Concrete positive counterexample isolating `N_p` cancellation (`c = 1`, `N_p = 2`): with
`N_p = 2`, `N_ITS = 10`, `ω = 12`, `h = 1 / 128`, `K_CFL = 1 / 2`, `C_imp = C_exp = 1`, `N = 100`,
and `c = 1` (so `Δt = K_CFL * h = K_CFL * h / c`), the left-hand CPU ratio equals half of the
unadjusted right-hand side and is strictly smaller than it. -/
theorem cpuRatio_np_cancellation_counterexample :
    let lhs : ℝ :=
      (1 * (100 : ℕ) * ((2 : ℕ) * (10 : ℕ))) /
        (1 * (100 : ℕ) * (waveHoltzFinalTime 2 12 / ((1 / 2 : ℝ) * (1 / 128 : ℝ))))
    let rhs : ℝ :=
      (1 / 1 : ℝ) *
        (((2 : ℕ) * (10 : ℕ)) * (1 / 2 : ℝ) * 12 * (1 / 128 : ℝ) / (2 * Real.pi * 1))
    (1 / 2 : ℝ) * (1 / 128 : ℝ) = (1 / 2 : ℝ) * (1 / 128 : ℝ) / 1 ∧
      lhs = (1 / 2 : ℝ) * rhs ∧ lhs < rhs ∧ lhs ≠ rhs := by
  intro lhs rhs
  have heq : lhs = (1 / 2 : ℝ) * rhs := by
    have h1 := cpuRatio_literal_eq_scale_claimed (C_imp := 1) (C_exp := 1) (c := 1) (ω := 12)
      (h := 1 / 128) (K_CFL := 1 / 2) (N := 100) (N_p := 2) (N_ITS := 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide)
    simpa [lhs, rhs] using h1
  have hrhs_pos : 0 < rhs := by simp only [rhs]; positivity
  have hlt : lhs < rhs := by linarith
  exact ⟨by norm_num, heq, hlt, hlt.ne⟩

/-- Concrete positive counterexample isolating the omitted wave-speed factor `c` in
`Δt = K_CFL * h` (`N_p = 1`, `c = 2`): with `N_p = 1`, `N_ITS = 10`, `ω = 12`, `h = 1 / 128`,
`K_CFL = 1 / 2`, `C_imp = C_exp = 1`, `N = 100`, and `c = 2`, the left-hand CPU ratio equals twice
the right-hand side and is strictly larger than it. -/
theorem cpuRatio_waveSpeed_counterexample :
    let lhs : ℝ :=
      (1 * (100 : ℕ) * ((1 : ℕ) * (10 : ℕ))) /
        (1 * (100 : ℕ) * (waveHoltzFinalTime 1 12 / ((1 / 2 : ℝ) * (1 / 128 : ℝ))))
    let rhs : ℝ :=
      (1 / 1 : ℝ) *
        (((1 : ℕ) * (10 : ℕ)) * (1 / 2 : ℝ) * 12 * (1 / 128 : ℝ) / (2 * Real.pi * 2))
    lhs = 2 * rhs ∧ rhs < lhs ∧ lhs ≠ rhs := by
  intro lhs rhs
  have heq : lhs = 2 * rhs := by
    have h1 := cpuRatio_literal_eq_scale_claimed (C_imp := 1) (C_exp := 1) (c := 2) (ω := 12)
      (h := 1 / 128) (K_CFL := 1 / 2) (N := 100) (N_p := 1) (N_ITS := 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide)
    simpa [lhs, rhs] using h1
  have hrhs_pos : 0 < rhs := by simp only [rhs]; positivity
  have hgt : rhs < lhs := by linarith
  exact ⟨heq, hgt, hgt.ne'⟩

/-- Sharp repaired implicit-to-explicit CPU ratio under the physical CFL condition
`Δt = K_CFL * h / c` with `T_f = N_p * (2 * π / ω)` and `N_t = N_p * N_ITS`: both `N` and `N_p`
cancel identically, yielding `(C_imp / C_exp) * (N_ITS * K_CFL / N_PPW)`. -/
theorem cpuRatio_repaired_eq {C_imp C_exp c ω h K_CFL : ℝ} {N N_p N_ITS : ℕ}
    (hCexp : C_exp ≠ 0) (hc : c ≠ 0) (hω : ω ≠ 0) (hh : h ≠ 0) (hK : K_CFL ≠ 0)
    (hN : 0 < N) (hNp : 0 < N_p) :
    let lhs : ℝ :=
      (C_imp * (N : ℝ) * ((N_p : ℝ) * (N_ITS : ℝ))) /
        (C_exp * (N : ℝ) * (waveHoltzFinalTime N_p ω / (K_CFL * h / c)))
    let N_PPW : ℝ := 2 * Real.pi * c / (ω * h)
    lhs = (C_imp / C_exp) * ((N_ITS : ℝ) * K_CFL * ω * h / (2 * Real.pi * c)) ∧
      lhs = (C_imp / C_exp) * ((N_ITS : ℝ) * K_CFL / N_PPW) := by
  intro lhs N_PPW
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNpR : (N_p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNp.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor <;> simp only [lhs, N_PPW, waveHoltzFinalTime_def] <;> field_simp

end CpuRatioErrata

/-! ### 2. Wave-Solves-per-Eigenpair Lower Bound Discrepancy and Repair -/

section WaveSolvesErrata

/-- Universal counterexample to the `2 + 1 / N_r` lower bound when `N_e = N_r + 1`,
`N_a = N_r + N_e = 2 * N_r + 1`, and the minimum `N_mv = N_a - 1` wave-solves are performed: for
every `N_r ≥ 1`, `N_mv / N_r = 2 < 2 + 1 / N_r`. -/
theorem waveSolvesPerEigenpair_disproof_forall {N_r : ℕ} (hNr : 1 ≤ N_r) :
    let N_a : ℕ := N_r + (N_r + 1)
    let N_mv : ℕ := N_a - 1
    N_a = 2 * N_r + 1 ∧ N_mv = 2 * N_r ∧
      (N_mv : ℝ) / (N_r : ℝ) = 2 ∧
      (N_mv : ℝ) / (N_r : ℝ) < 2 + 1 / (N_r : ℝ) ∧
      ¬ (2 + 1 / (N_r : ℝ) ≤ (N_mv : ℝ) / (N_r : ℝ)) := by
  intro N_a N_mv
  have hNa : N_a = 2 * N_r + 1 := by simp only [N_a]; omega
  have hNmv : N_mv = 2 * N_r := by simp only [N_mv, hNa]; omega
  have hNr_pos : (0 : ℝ) < (N_r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio : (N_mv : ℝ) / (N_r : ℝ) = 2 := by rw [hNmv]; push_cast; field_simp
  have hlt : (N_mv : ℝ) / (N_r : ℝ) < 2 + 1 / (N_r : ℝ) := by
    rw [hratio]; linarith [one_div_pos.mpr hNr_pos]
  exact ⟨hNa, hNmv, hratio, hlt, not_le.mpr hlt⟩

/-- Concrete witness at `N_r = 16`, `N_e = 17`, `N_a = 33`, `N_mv = N_a - 1 = 32`: the ratio of
wave-solves per eigenpair equals `2`, strictly below `2 + 1 / 16`. -/
theorem waveSolvesPerEigenpair_counterexample_16 :
    let N_a : ℕ := 16 + (16 + 1)
    let N_mv : ℕ := N_a - 1
    N_a = 33 ∧ N_mv = 32 ∧
      (N_mv : ℝ) / (16 : ℝ) = 2 ∧
      (N_mv : ℝ) / (16 : ℝ) < 2 + 1 / (16 : ℝ) := by
  have h := waveSolvesPerEigenpair_disproof_forall (N_r := 16) (by decide)
  exact ⟨by norm_num, by norm_num, by simpa using h.2.2.1, by simpa using h.2.2.2.1⟩

/-- Sharp repaired wave-solves-per-eigenpair bounds for `N_a = N_r + (N_r + 1)` and `N_r ≥ 1`:
`(N_a - 1) / N_r = 2` (so `N_mv ≥ N_a - 1` yields `N_mv / N_r ≥ 2`), whereas
`N_a / N_r = 2 + 1 / N_r` (so `N_mv ≥ N_a` yields `N_mv / N_r ≥ 2 + 1 / N_r`). -/
theorem waveSolvesPerEigenpair_repaired_bound {N_r N_mv : ℕ} (hNr : 1 ≤ N_r) :
    let N_a : ℕ := N_r + (N_r + 1)
    ((N_a - 1 : ℕ) : ℝ) / (N_r : ℝ) = 2 ∧
      (N_a : ℝ) / (N_r : ℝ) = 2 + 1 / (N_r : ℝ) ∧
      (N_a - 1 ≤ N_mv → (2 : ℝ) ≤ (N_mv : ℝ) / (N_r : ℝ)) ∧
      (N_a ≤ N_mv → 2 + 1 / (N_r : ℝ) ≤ (N_mv : ℝ) / (N_r : ℝ)) := by
  intro N_a
  have hNr_pos : (0 : ℝ) < (N_r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNr0 : (N_r : ℝ) ≠ 0 := hNr_pos.ne'
  have hsub : ((N_a - 1 : ℕ) : ℝ) / (N_r : ℝ) = 2 := by
    rw [show N_a - 1 = 2 * N_r by simp only [N_a]; omega]; push_cast; field_simp
  have hfull : (N_a : ℝ) / (N_r : ℝ) = 2 + 1 / (N_r : ℝ) := by
    rw [show N_a = 2 * N_r + 1 by simp only [N_a]; omega]; push_cast; field_simp
  refine ⟨hsub, hfull, fun hge ↦ ?_, fun hge ↦ ?_⟩
  · rw [← hsub]; exact div_le_div_of_nonneg_right (by exact_mod_cast hge) hNr_pos.le
  · rw [← hfull]; exact div_le_div_of_nonneg_right (by exact_mod_cast hge) hNr_pos.le

end WaveSolvesErrata

/-! ### 3. Arnoldi Pseudocode Fixed-Vector Collapse and Repair -/

section ArnoldiPseudocodeErrata

private lemma mgsFinalRes_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {j : ℕ} (q : Fin j → E) (hq : Orthonormal ℝ q) (a : ℝ) (w : E) :
    InnerProductSpace.mgsFinalRes ℝ q (a • w) = a • InnerProductSpace.mgsFinalRes ℝ q w := by
  have hpair : Pairwise fun s t : Fin j ↦ inner ℝ (q s) (q t) = 0 := fun _ _ hst ↦ hq.2 hst
  rw [InnerProductSpace.mgsFinalRes_eq_sub_sum, InnerProductSpace.mgsFinalRes_eq_sub_sum,
    smul_sub, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [InnerProductSpace.mgsCoeff_eq_inner_of_pairwise_orthogonal hpair,
    InnerProductSpace.mgsCoeff_eq_inner_of_pairwise_orthogonal hpair,
    inner_smul_right, smul_smul]

private lemma mgsFinalRes_linearComb_fin2 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {q : Fin 2 → E} (hq : Orthonormal ℝ q) (c₀ c₁ : ℝ) :
    InnerProductSpace.mgsFinalRes ℝ q (c₀ • q 0 + c₁ • q 1) = 0 := by
  have hpair : Pairwise fun s t : Fin 2 ↦ inner ℝ (q s) (q t) = 0 := fun _ _ hst ↦ hq.2 hst
  have h00 : inner ℝ (q 0) (q 0) = 1 := by rw [real_inner_self_eq_norm_sq, hq.1 0, one_pow]
  have h11 : inner ℝ (q 1) (q 1) = 1 := by rw [real_inner_self_eq_norm_sq, hq.1 1, one_pow]
  have h01 : inner ℝ (q 0) (q 1) = 0 := hq.2 (by decide)
  have h10 : inner ℝ (q 1) (q 0) = 0 := hq.2 (by decide)
  rw [InnerProductSpace.mgsFinalRes_eq_sub_sum, Fin.sum_univ_two,
    InnerProductSpace.mgsCoeff_eq_inner_of_pairwise_orthogonal hpair,
    InnerProductSpace.mgsCoeff_eq_inner_of_pairwise_orthogonal hpair,
    inner_add_right, inner_smul_right, inner_smul_right,
    inner_add_right, inner_smul_right, inner_smul_right, h00, h01, h10, h11]
  simp

/-- At iteration `j = 1`, orthogonalizing the literal fixed-vector product `A v` against `v₁`
produces `‖v‖` times the standard Arnoldi residual, so normalizing yields the identical second
Arnoldi vector `v₂ = Matrix.arnoldiVec A v 1`. -/
theorem literalArnoldiStep1_eq_arnoldiVec {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) {v : EuclideanSpace ℝ I} (hv : v ≠ 0) :
    let r_lit : EuclideanSpace ℝ I :=
      InnerProductSpace.mgsFinalRes ℝ (fun s : Fin 1 ↦ Matrix.arnoldiVec A v s)
        (A.toEuclideanLin v)
    r_lit = ‖v‖ • Matrix.arnoldiRes A v 0 ∧
      (‖r_lit‖)⁻¹ • r_lit = Matrix.arnoldiVec A v 1 := by
  intro r_lit
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hv_eq : v = ‖v‖ • Matrix.arnoldiVec A v 0 := by
    simp [Matrix.arnoldiVec_zero, smul_smul, mul_inv_cancel₀ hv_pos.ne']
  have horth1 : Orthonormal ℝ (fun s : Fin 1 ↦ Matrix.arnoldiVec A v s) := by
    refine ⟨fun s ↦ ?_, fun s t hst ↦ absurd (Subsingleton.elim s t) hst⟩
    dsimp only
    rw [Fin.eq_zero s, Fin.val_zero, Matrix.arnoldiVec_zero]
    simp [norm_smul, inv_mul_cancel₀ hv_pos.ne']
  have hAv : A.toEuclideanLin v = ‖v‖ • A.toEuclideanLin (Matrix.arnoldiVec A v 0) := by
    conv_lhs => rw [hv_eq]
    exact map_smul _ _ _
  have hres : r_lit = ‖v‖ • Matrix.arnoldiRes A v 0 := by
    change InnerProductSpace.mgsFinalRes ℝ (fun s : Fin 1 ↦ Matrix.arnoldiVec A v s)
      (A.toEuclideanLin v) = ‖v‖ • Matrix.arnoldiRes A v 0
    rw [hAv, mgsFinalRes_smul _ horth1, Matrix.arnoldiRes_def]
  refine ⟨hres, ?_⟩
  rw [hres, norm_smul, Real.norm_eq_abs, abs_of_pos hv_pos, mul_inv, smul_smul,
    mul_right_comm, inv_mul_cancel₀ hv_pos.ne', one_mul, ← Matrix.arnoldiSubdiag_def]
  simp [Matrix.arnoldiVec_succ]

/-- General step-2 collapse of the literal `w = A v` Arnoldi loop: whenever `K_2(A, v)` has full
dimension `2`, `A v` already lies in `span {v₁, v₂}`, so orthogonalizing `w = A v` against
`{v₁, v₂}` yields an identically zero residual at step `2`. -/
theorem literalArnoldiStep2_res_eq_zero {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} {v : EuclideanSpace ℝ I}
    (hdim2 : Module.finrank ℝ (Module.End.krylovSubspace A.toEuclideanLin v 2) = 2) :
    A.toEuclideanLin v ∈
        Submodule.span ℝ (Set.range fun s : Fin 2 ↦ Matrix.arnoldiVec A v s) ∧
      InnerProductSpace.mgsFinalRes ℝ (fun s : Fin 2 ↦ Matrix.arnoldiVec A v s)
        (A.toEuclideanLin v) = 0 := by
  have hv : v ≠ 0 :=
    ((Matrix.finrank_krylovSubspace_eq_iff_arnoldiSubdiag_ne_zero (by decide)).mp hdim2).1
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hv_eq : v = ‖v‖ • Matrix.arnoldiVec A v 0 := by
    simp [Matrix.arnoldiVec_zero, smul_smul, mul_inv_cancel₀ hv_pos.ne']
  have horth2 : Orthonormal ℝ (fun s : Fin 2 ↦ Matrix.arnoldiVec A v s) :=
    Matrix.orthonormal_arnoldiVec hdim2
  have hAv0 : A.toEuclideanLin v = ‖v‖ • A.toEuclideanLin (Matrix.arnoldiVec A v 0) := by
    conv_lhs => rw [hv_eq]
    exact map_smul _ _ _
  have hAv : A.toEuclideanLin v =
      (‖v‖ * Matrix.arnoldiColCoeff A v 0 0) • Matrix.arnoldiVec A v 0 +
        (‖v‖ * Matrix.arnoldiSubdiag A v 0) • Matrix.arnoldiVec A v 1 := by
    rw [hAv0, Matrix.toEuclideanLin_arnoldiVec_eq A v 0, Fin.sum_univ_one,
      smul_add, smul_smul, smul_smul]
    simp
  refine ⟨?_, ?_⟩
  · rw [hAv]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(0 : Fin 2), rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(1 : Fin 2), rfl⟩))
  · rw [hAv]
    exact mgsFinalRes_linearComb_fin2 horth2 _ _

/-- Concrete `3 × 3` symmetric positive-definite counterexample for the fixed-vector Arnoldi loop:
for `A = diag(1, 2, 3)` and `v = (1, 1, 1)`, the full Krylov space `K_3(A, v)` has dimension `3`,
yet the literal `w = A v` step produces a zero residual at step `2` (collapsing to dimension `2`),
whereas the repaired `w = A v_j` Arnoldi process has nonzero residual at step `2`, spans all of
`ℝ³`, and satisfies the exact `3`-step Arnoldi decomposition `V₃ᵀ A V₃ = H₃`. -/
theorem arnoldi_fixedVector_counterexample_fin3 :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 3]
    let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
    A.IsSymm ∧
      Module.finrank ℝ (Module.End.krylovSubspace A.toEuclideanLin v 3) = 3 ∧
      InnerProductSpace.mgsFinalRes ℝ (fun s : Fin 2 ↦ Matrix.arnoldiVec A v s)
        (A.toEuclideanLin v) = 0 ∧
      Matrix.arnoldiRes A v 1 ≠ 0 ∧
      0 < Matrix.arnoldiSubdiag A v 1 ∧
      Submodule.span ℝ (Set.range fun r : Fin 3 ↦ Matrix.arnoldiVec A v r) = ⊤ ∧
      A.IsArnoldiDecomp (Matrix.arnoldiQ A v 3) (Matrix.arnoldiH A v 3)
        (Matrix.arnoldiSubdiag A v 2) (Matrix.arnoldiVec A v 3) ∧
      (Matrix.arnoldiQ A v 3)ᵀ * A * Matrix.arnoldiQ A v 3 = Matrix.arnoldiH A v 3 := by
  intro A v
  have hv0 : v.ofLp = ![1, 1, 1] := by rfl
  have hAv : (A.toEuclideanLin v).ofLp = ![1, 2, 3] := by
    have hlin : (A.toEuclideanLin v).ofLp = A *ᵥ v.ofLp := by rfl
    rw [hlin, hv0]; ext i; fin_cases i <;> simp [A, Matrix.mulVec_diagonal]
  have hA2v : ((A.toEuclideanLin ^ 2) v).ofLp = ![1, 4, 9] := by
    have hlin : ((A.toEuclideanLin ^ 2) v).ofLp = A *ᵥ (A.toEuclideanLin v).ofLp := by
      rw [sq]; rfl
    rw [hlin, hAv]; ext i; fin_cases i <;> simp [A, Matrix.mulVec_diagonal] <;> norm_num
  have hli3 : LinearIndependent ℝ (fun r : Fin 3 ↦ (A.toEuclideanLin ^ (r : ℕ)) v) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u.ofLp 0) hg
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u.ofLp 1) hg
    have h2 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u.ofLp 2) hg
    simp [Fin.sum_univ_three, one_apply_eq_self, hv0, hAv, hA2v] at h0 h1 h2
    intro i; fin_cases i <;> dsimp <;> linarith
  have hdim3 : Module.finrank ℝ (Module.End.krylovSubspace A.toEuclideanLin v 3) = 3 :=
    (Matrix.finrank_krylovSubspace_eq_iff_linearIndependent A v 3).mpr hli3
  have hdim2 : Module.finrank ℝ (Module.End.krylovSubspace A.toEuclideanLin v 2) = 2 :=
    (Matrix.finrank_krylovSubspace_eq_iff_linearIndependent A v 2).mpr
      (hli3.comp (Fin.castLE (by decide : 2 ≤ 3)) (Fin.castLE_injective _))
  have hsub_pos : 0 < Matrix.arnoldiSubdiag A v 1 :=
    Matrix.arnoldiSubdiag_pos_of_lt hdim3 (by decide)
  have hspan_top :
      Submodule.span ℝ (Set.range fun r : Fin 3 ↦ Matrix.arnoldiVec A v r) = ⊤ := by
    rw [Matrix.span_arnoldiVec_eq_krylovSubspace hdim3]
    exact Submodule.eq_top_of_finrank_eq (by rw [hdim3, finrank_euclideanSpace_fin])
  refine ⟨Matrix.isSymm_diagonal _, hdim3, (literalArnoldiStep2_res_eq_zero hdim2).2,
    (Matrix.arnoldiSubdiag_eq_zero_iff.not).mp hsub_pos.ne', hsub_pos, hspan_top,
    Matrix.isArnoldiDecomp_arnoldi (by decide : 1 ≤ 3) hdim3, ?_⟩
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.conjTranspose_arnoldiQ_mul_mul (by decide : 1 ≤ 3) hdim3

/-- Sharp repaired `m`-step Arnoldi theorem (`w = A v_j`, `h_{j+1, j} = ‖w‖_2`): whenever the
`m`-dimensional Krylov subspace has full dimension `m ≥ 1`, every intermediate residual is
nonzero, the generated orthonormal vectors span `K_m(A, v)`, and `(V_m, H_m)` forms an exact
`m`-step Arnoldi decomposition with orthogonal projection `H_m = V_mᵀ A V_m`. -/
theorem arnoldi_repaired_full_krylov {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} {v : EuclideanSpace ℝ I} {m : ℕ} (hm : 1 ≤ m)
    (hdim : Module.finrank ℝ (Module.End.krylovSubspace A.toEuclideanLin v m) = m) :
    (∀ r : ℕ, r + 1 < m → Matrix.arnoldiRes A v r ≠ 0 ∧ 0 < Matrix.arnoldiSubdiag A v r) ∧
      Submodule.span ℝ (Set.range fun r : Fin m ↦ Matrix.arnoldiVec A v r) =
        Module.End.krylovSubspace A.toEuclideanLin v m ∧
      A.IsArnoldiDecomp (Matrix.arnoldiQ A v m) (Matrix.arnoldiH A v m)
        (Matrix.arnoldiSubdiag A v (m - 1)) (Matrix.arnoldiVec A v m) ∧
      (Matrix.arnoldiQ A v m)ᵀ * A * Matrix.arnoldiQ A v m = Matrix.arnoldiH A v m := by
  refine ⟨fun r hr ↦ ?_, Matrix.span_arnoldiVec_eq_krylovSubspace hdim,
    Matrix.isArnoldiDecomp_arnoldi hm hdim, ?_⟩
  · have hpos := Matrix.arnoldiSubdiag_pos_of_lt hdim hr
    exact ⟨(Matrix.arnoldiSubdiag_eq_zero_iff.not).mp hpos.ne', hpos⟩
  · simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.conjTranspose_arnoldiQ_mul_mul hm hdim

end ArnoldiPseudocodeErrata

/-! ### 4. IRAM Restarted Residual Update Discrepancy and Repair -/

section IramResidualErrata

/-- Sharp repaired IRAM residual update and exact failure characterization for the unrotated
update: under orthogonal IRAM compression `Vplus = V * Q`, `Hplus = Qᵀ * H * Q`, the rotated
residual `f_rot = β_k • col(V * Q, k) + σ_k • f` satisfies orthogonality `V_kᵀ f_rot = 0` and the
restarted `k`-step Arnoldi decomposition, whereas replacing `col(V * Q, k)` by the unrotated
column `col(V, k)` satisfies the restarted relation if and only if `β_k = 0` or
`col(V * Q, k) = col(V, k)`. -/
theorem iram_repaired_and_unrotated_residual_iff {I : Type*} [Fintype I] [DecidableEq I] {k p : ℕ}
    (hk : 1 ≤ k) (hp : 1 ≤ p)
    {A : Matrix I I ℝ} {V : Matrix I (Fin (k + p)) ℝ}
    {H Q : Matrix (Fin (k + p)) (Fin (k + p)) ℝ} {f : I → ℝ}
    (hV : Vᵀ * V = 1) (hf : Vᵀ *ᵥ f = 0)
    (hAV : A * V = V * H + Matrix.vecMulVec f (Pi.single ⟨k + p - 1, by omega⟩ 1))
    (hQ : Q ∈ Matrix.unitaryGroup (Fin (k + p)) ℝ)
    (hQ_bw : ∀ i j : Fin (k + p), (j : ℕ) + p < (i : ℕ) → Q i j = 0)
    (hHplus : (Qᵀ * H * Q).IsUpperHessenberg) :
    let Vplus := V * Q
    let Hplus := Qᵀ * H * Q
    let V_k : Matrix I (Fin k) ℝ := Vplus.submatrix id (Fin.castAdd p)
    let H_k : Matrix (Fin k) (Fin k) ℝ := Hplus.submatrix (Fin.castAdd p) (Fin.castAdd p)
    let β_k : ℝ := Hplus ⟨k, by omega⟩ ⟨k - 1, by omega⟩
    let σ_k : ℝ := Q ⟨k + p - 1, by omega⟩ ⟨k - 1, by omega⟩
    let f_rot : I → ℝ := β_k • (fun i ↦ Vplus i ⟨k, by omega⟩) + σ_k • f
    let f_unrot : I → ℝ := β_k • (fun i ↦ V i ⟨k, by omega⟩) + σ_k • f
    V_kᵀ * V_k = 1 ∧
      V_kᵀ *ᵥ f_rot = 0 ∧
      A * V_k = V_k * H_k + Matrix.vecMulVec f_rot (Pi.single ⟨k - 1, by omega⟩ 1) ∧
      A.IsArnoldiDecomp V_k H_k ‖WithLp.toLp 2 f_rot‖
        ((‖WithLp.toLp 2 f_rot‖)⁻¹ • WithLp.toLp 2 f_rot) ∧
      (A * V_k = V_k * H_k + Matrix.vecMulVec f_unrot (Pi.single ⟨k - 1, by omega⟩ 1) ↔
        β_k = 0 ∨ (fun i ↦ Vplus i ⟨k, by omega⟩) = (fun i ↦ V i ⟨k, by omega⟩)) := by
  intro Vplus Hplus V_k H_k β_k σ_k f_rot f_unrot
  have hcomp := iram_compression hk hp hV hf hAV hQ hQ_bw hHplus
  have hAVk :
      A * V_k = V_k * H_k + Matrix.vecMulVec f_rot (Pi.single (⟨k - 1, by omega⟩ : Fin k) 1) :=
    hcomp.2.2.2.2.1
  refine ⟨hcomp.2.1, hcomp.2.2.1, hAVk, hcomp.2.2.2.2.2, ?_⟩
  have hiff_vec :
      A * V_k = V_k * H_k + Matrix.vecMulVec f_unrot (Pi.single (⟨k - 1, by omega⟩ : Fin k) 1) ↔
        f_rot = f_unrot := by
    rw [hAVk]
    constructor
    · intro heq
      have hmat :
          Matrix.vecMulVec f_rot (Pi.single (⟨k - 1, by omega⟩ : Fin k) (1 : ℝ)) =
            Matrix.vecMulVec f_unrot (Pi.single (⟨k - 1, by omega⟩ : Fin k) 1) :=
        add_left_cancel heq
      ext i
      have hi := congrFun (congrFun hmat i) ⟨k - 1, by omega⟩
      simpa [Matrix.vecMulVec_apply] using hi
    · intro hfeq
      rw [hfeq]
  rw [hiff_vec]
  constructor
  · intro hfeq
    have hsmul : β_k • (fun i ↦ Vplus i ⟨k, by omega⟩) = β_k • (fun i ↦ V i ⟨k, by omega⟩) :=
      add_right_cancel hfeq
    by_cases hβ : β_k = 0
    · exact Or.inl hβ
    · exact Or.inr (funext fun i ↦ mul_left_cancel₀ hβ (congrFun hsmul i))
  · rintro (hβ | hcol)
    · simp [f_rot, f_unrot, hβ]
    · simp [f_rot, f_unrot, hcol]

/-- Concrete `2 × 2` symmetric tridiagonal counterexample for the unrotated IRAM residual update
(`N_a = 2`, `N_r = 1`, `N_e = 1`, `A = !![0, 1; 1, 0]`, `V = I_2`, `H = A`, `f = 0`, shift
`μ = 2`): the shifted QR factorization `H - 2 I = Q R` yields `β_1 = 3 / 5 ≠ 0`, the unrotated
residual `f_unrot = β_1 • col(V, 1)` fails both the restarted Arnoldi identity and orthogonality
to `V_1`, while the repaired rotated residual `f_rot = β_1 • col(V * Q, 1)` satisfies the exact
restarted `1`-step Arnoldi decomposition. -/
theorem iram_unrotated_residual_counterexample_fin2 :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let V : Matrix (Fin 2) (Fin 2) ℝ := 1
    let H : Matrix (Fin 2) (Fin 2) ℝ := A
    let f : Fin 2 → ℝ := 0
    let Q : Matrix (Fin 2) (Fin 2) ℝ := (Real.sqrt 5)⁻¹ • !![-2, -1; 1, -2]
    let R : Matrix (Fin 2) (Fin 2) ℝ := (Real.sqrt 5)⁻¹ • !![5, -4; 0, 3]
    let Vplus : Matrix (Fin 2) (Fin 2) ℝ := V * Q
    let Hplus : Matrix (Fin 2) (Fin 2) ℝ := Qᵀ * H * Q
    let V_1 : Matrix (Fin 2) (Fin 1) ℝ := Vplus.submatrix id (Fin.castAdd 1)
    let H_1 : Matrix (Fin 1) (Fin 1) ℝ := Hplus.submatrix (Fin.castAdd 1) (Fin.castAdd 1)
    let β_1 : ℝ := Hplus 1 0
    let σ_1 : ℝ := Q 1 0
    let f_unrot : Fin 2 → ℝ := β_1 • (fun i ↦ V i 1) + σ_1 • f
    let f_rot : Fin 2 → ℝ := β_1 • (fun i ↦ Vplus i 1) + σ_1 • f
    A.IsSymm ∧
      A.IsArnoldiDecomp V H 0 0 ∧
      Q ∈ Matrix.unitaryGroup (Fin 2) ℝ ∧
      R.IsUpperTriangular ∧
      H - (2 : ℝ) • 1 = Q * R ∧
      β_1 = 3 / 5 ∧
      A * V_1 ≠ V_1 * H_1 + Matrix.vecMulVec f_unrot (Pi.single 0 1) ∧
      V_1ᵀ *ᵥ f_unrot ≠ 0 ∧
      V_1ᵀ * V_1 = 1 ∧
      V_1ᵀ *ᵥ f_rot = 0 ∧
      A * V_1 = V_1 * H_1 + Matrix.vecMulVec f_rot (Pi.single 0 1) ∧
      A.IsArnoldiDecomp V_1 H_1 ‖WithLp.toLp 2 f_rot‖
        ((‖WithLp.toLp 2 f_rot‖)⁻¹ • WithLp.toLp 2 f_rot) := by
  intro A V H f Q R Vplus Hplus V_1 H_1 β_1 σ_1 f_unrot f_rot
  have hinv5 : (Real.sqrt 5)⁻¹ * (Real.sqrt 5)⁻¹ = (5 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have hsymm : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hinit_dec : A.IsArnoldiDecomp V H 0 0 := by
    rw [Matrix.isArnoldiDecomp_iff]
    refine ⟨by simp [V], by simp [V], Or.inl norm_zero, ?_, by ext i j; simp [V, H]⟩
    rw [Matrix.isUpperHessenberg_fin_iff]; intro i j hij; omega
  have hQ_mem : Q ∈ Matrix.unitaryGroup (Fin 2) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, Fin.sum_univ_two] <;>
      nlinarith [hinv5]
  have hR_tri : R.IsUpperTriangular := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [R]
  have hQR : H - (2 : ℝ) • 1 = Q * R := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, A, Q, R, Matrix.mul_apply, Fin.sum_univ_two] <;>
      nlinarith [hinv5]
  have hβ : β_1 = 3 / 5 := by
    have h1 : Hplus 1 0 = (Real.sqrt 5)⁻¹ * (Real.sqrt 5)⁻¹ * 3 := by
      simp only [Hplus, H, A, Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        smul_eq_mul, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [show β_1 = Hplus 1 0 by rfl, h1, hinv5]; norm_num
  have hAV : A * V = V * H + Matrix.vecMulVec f (Pi.single ⟨1 + 1 - 1, by omega⟩ 1) := by
    ext i j; simp [V, H, f]
  have hHplus_hess : Hplus.IsUpperHessenberg := by
    rw [Matrix.isUpperHessenberg_fin_iff]; intro i j hij; omega
  have hrep := iram_repaired_and_unrotated_residual_iff (k := 1) (p := 1) (by decide) (by decide)
    (A := A) (V := V) (H := H) (Q := Q) (f := f) (by simp [V]) (by simp [f]) hAV hQ_mem
    (fun i j hij ↦ by omega) hHplus_hess
  have hne_arnoldi : A * V_1 ≠ V_1 * H_1 + Matrix.vecMulVec f_unrot (Pi.single 0 1) := by
    intro heq
    rcases hrep.2.2.2.2.mp heq with hβ0 | hcol
    · exact (by norm_num : (3 / 5 : ℝ) ≠ 0) (hβ ▸ hβ0)
    · have h0 := congrFun hcol 0; simp [V, Q] at h0
  have hne_orth : V_1ᵀ *ᵥ f_unrot ≠ 0 := by
    intro horth
    have h0 := congrFun horth 0
    have hval : (V_1ᵀ *ᵥ f_unrot) 0 = (Real.sqrt 5)⁻¹ * (3 / 5 : ℝ) := by
      simp [V_1, Vplus, V, Q, f_unrot, f, hβ, mulVec, dotProduct, Fin.sum_univ_two]
    rw [hval] at h0
    exact (by positivity : (0 : ℝ) < (Real.sqrt 5)⁻¹ * (3 / 5 : ℝ)).ne' h0
  exact ⟨hsymm, hinit_dec, hQ_mem, hR_tri, hQR, hβ, hne_arnoldi, hne_orth,
    hrep.1, hrep.2.1, hrep.2.2.1, hrep.2.2.2.1⟩

end IramResidualErrata

end Papers.arxiv_2507_18282
