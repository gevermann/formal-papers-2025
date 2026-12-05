module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Chen, Tejas Kotwal, Govind Menon,
   "Entropic Regularization in the Deep Linear Network", arXiv:2512.06137 (v1),
   https://arxiv.org/abs/2512.06137. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2512_06137.MatrixEquilibria
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Dual Entropy Maximization, Matrix Completion, and Mean-Field Equations

Constrained dual entropy maximization for Schatten-`p` energies (`\label{eq:dual-problem}`–
`\label{eq:dual-solution}`), non-spectral matrix completion loss geometry (Subsection 8.2),
finite-`d` equilibrium first-order condition (`\label{eq:FOC-finite-d}`), mean-field log and
kernel integral equations (`\label{eq:log-form}`–`\label{eq:diag-limit}`), and exact Dirac
equilibrium characterization (`arXiv:2512.06137v1`).

## Main declarations

* `Papers.arxiv_2512_06137.dualEquilibriumSigma`,
  `Papers.arxiv_2512_06137.dualLagrangeMultiplier`,
  `Papers.arxiv_2512_06137.dual_lagrange_condition`,
  `Papers.arxiv_2512_06137.dual_maximize_dlnEntropyChamber`,
  `Papers.arxiv_2512_06137.dual_maximize_dlnEntropyMatrix`,
  `Papers.arxiv_2512_06137.dual_nonunique_schatten_one_two_two`: constrained dual maximization of
  `S_N` under `E_p(X) = 1`, explicit Lagrange multiplier `λ_⋆`, unique maximizer orbit outside
  `(N, d, p) = (2, 2, 1)`, and non-uniqueness counterexample at `(2, 2, 1)`.
* `Papers.arxiv_2512_06137.matrixCompletionLoss`,
  `Papers.arxiv_2512_06137.matrixCompletionZeroAffineSubspace`,
  `Papers.arxiv_2512_06137.hasFDerivAt_matrixCompletionLoss`,
  `Papers.arxiv_2512_06137.frobeniusGrad_matrixCompletionLoss`,
  `Papers.arxiv_2512_06137.not_orthogonal_invariant_matrixCompletionLoss`,
  `Papers.arxiv_2512_06137.matrixCompletionLoss_not_spectral_coupling`: matrix completion loss,
  affine minimizer subspace spanning multiple rank strata, failure of `O_d × O_d` invariance,
  and non-closure of the gradient flow on `svChamber d`.
* `Papers.arxiv_2512_06137.finiteD_equilibrium_foc`,
  `Papers.arxiv_2512_06137.meanFieldKernel`, `Papers.arxiv_2512_06137.meanFieldLogKernel`,
  `Papers.arxiv_2512_06137.tendsto_meanFieldKernel_diag`,
  `Papers.arxiv_2512_06137.hasDerivAt_meanFieldLogKernel`,
  `Papers.arxiv_2512_06137.IsMeanFieldLogSolution`,
  `Papers.arxiv_2512_06137.IsMeanFieldKernelSolution`,
  `Papers.arxiv_2512_06137.meanFieldDiracPoint`,
  `Papers.arxiv_2512_06137.dirac_solves_meanFieldKernelEq_iff`,
  `Papers.arxiv_2512_06137.dirac_solves_meanFieldLogEq`: finite-`d` first-order condition,
  rescaling to `K_N`, kernel differentiation and diagonal limit, and Dirac-mass solutions.

## Source correspondence

* Section 1 (`\label{subsec:results}`, `chen_kotwal_menon-v2.tex`, lines 407–434):
  - Eqs. `\label{eq:dual-problem}`–`\label{eq:dual-solution}`: `dualEquilibriumSigma`,
    `dualLagrangeMultiplier`, `dual_lagrange_condition`, `dual_maximize_dlnEntropyChamber`,
    `dual_maximize_dlnEntropyMatrix`.
* Section 8 (`\label{sec:discussion}`, `chen_kotwal_menon-v2.tex`, lines 1829–1889):
  - Subsection 8.2 (`lines 1836–1844`): `matrixCompletionLoss`,
    `matrixCompletionZeroAffineSubspace`, `hasFDerivAt_matrixCompletionLoss`,
    `frobeniusGrad_matrixCompletionLoss`, `not_orthogonal_invariant_matrixCompletionLoss`,
    `matrixCompletionLoss_not_spectral_coupling`.
  - Subsection 8.3 (`\label{subsec:disc-rmt}`, `lines 1845–1889`): Eqs. `\label{eq:FOC-finite-d}`,
    `\label{eq:log-form}`, `\label{eq:mf-finiteN}`, `\label{eq:diag-limit}` via
    `finiteD_equilibrium_foc`, `meanFieldKernel`, `meanFieldLogKernel`,
    `tendsto_meanFieldKernel_diag`, `hasDerivAt_meanFieldLogKernel`, `IsMeanFieldLogSolution`,
    `IsMeanFieldKernelSolution`, `dirac_solves_meanFieldKernelEq_iff`,
    `dirac_solves_meanFieldLogEq`.

## Formalization notes

* In Section 1.4 (`\label{eq:dual-solution}`, `chen_kotwal_menon-v2.tex`, lines 429–433), as in
  Theorem 1.2 and Corollary 1.5, the maximizer of `S_N` subject to `E_p(X) = 1` is unique up to
  orthogonal factors whenever `(N, d) ≠ (2, 2)` or `1 < p`, whereas at `(N, d, p) = (2, 2, 1)`,
  `S_2(σ) = c_2 + (1 / 2) log (σ₁ + σ₂)` is constant on `E_1(X) = 1`, so anisotropic invertible
  matrices such as `diag(3 / 4, 1 / 4)` also maximize `S_2` subject to `E_1(X) = 1`
  (`dual_nonunique_schatten_one_two_two`).
-/

public section
noncomputable section

namespace Papers.arxiv_2512_06137

open Filter Function Matrix MeasureTheory TopologicalSpace
open scoped BigOperators ContDiff InnerProductSpace Matrix.Norms.Frobenius Topology

/-! ### 1. Constrained Dual Entropy Maximization (Section 1.4) -/

/-- Dual equilibrium singular value `σ_⋆ = (p / d)^{1/p}` under the normalized Schatten-`p`
constraint `E_p(X) = 1`. -/
def dualEquilibriumSigma (d : ℕ) (p : ℝ) : ℝ :=
  (p / (d : ℝ)) ^ ((1 : ℝ) / p)

/-- Definitional expansion of `dualEquilibriumSigma`. -/
theorem dualEquilibriumSigma_def (d : ℕ) (p : ℝ) :
    dualEquilibriumSigma d p = (p / (d : ℝ)) ^ ((1 : ℝ) / p) := by rfl

/-- Positivity `0 < dualEquilibriumSigma d p` for `1 ≤ d` and `0 < p`. -/
theorem dualEquilibriumSigma_pos {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) :
    0 < dualEquilibriumSigma d p := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  exact Real.rpow_pos_of_pos (div_pos hp hd_pos) _

/-- Dual Lagrange multiplier `λ_⋆ = (1 / p) * C(d, 2) * (1 - 1 / N)` (`\label{eq:dual-lambda}`). -/
def dualLagrangeMultiplier (N d : ℕ) (p : ℝ) : ℝ :=
  (1 / p) * ((Nat.choose d 2 : ℕ) : ℝ) * (1 - 1 / (N : ℝ))

/-- Definitional expansion of `dualLagrangeMultiplier`. -/
theorem dualLagrangeMultiplier_def (N d : ℕ) (p : ℝ) :
    dualLagrangeMultiplier N d p = (1 / p) * ((Nat.choose d 2 : ℕ) : ℝ) * (1 - 1 / (N : ℝ)) := by
  rfl

private lemma choose_two_cast (d : ℕ) :
    ((Nat.choose d 2 : ℕ) : ℝ) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
  rw [Nat.choose_two_right]
  rcases d with _ | k
  · simp
  · have hev : Even ((k + 1) * k) := by
      simpa [Nat.add_sub_cancel] using Nat.even_mul_pred_self (k + 1)
    rcases hev with ⟨m, hm⟩
    have hdiv : (k + 1) * (k + 1 - 1) / 2 = m := by
      rw [Nat.add_sub_cancel]; omega
    rw [hdiv]
    have hm_real : ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) = 2 * (m : ℝ) := by
      have hnat : (k + 1) * k = 2 * m := hm.trans (two_mul m).symm
      have hcast := congrArg (Nat.cast (R := ℝ)) hnat
      push_cast at hcast ⊢
      linarith
    linarith

/-- Positivity `0 < dualLagrangeMultiplier N d p` for `2 ≤ N`, `2 ≤ d`, and `0 < p`. -/
theorem dualLagrangeMultiplier_pos {N d : ℕ} (hN : 2 ≤ N) (hd : 2 ≤ d) {p : ℝ} (hp : 0 < p) :
    0 < dualLagrangeMultiplier N d p := by
  rw [dualLagrangeMultiplier_def, choose_two_cast]
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hN_cast : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : 0 < 1 - 1 / (N : ℝ) := by
    linarith [(div_lt_one (by linarith : (0 : ℝ) < N)).mpr (by linarith : (1 : ℝ) < N)]
  exact mul_pos
    (mul_pos (div_pos one_pos hp) (div_pos (mul_pos (by linarith) (by linarith)) two_pos)) hN1

/-- Equivalence between the two expressions in `\label{eq:dual-lambda}`:
`λ_⋆ = ((d - 1) / (2 σ_⋆^p)) * (1 - 1 / N)`. -/
theorem dualLagrangeMultiplier_eq_balance (N : ℕ) {d : ℕ} (hd : 2 ≤ d) {p : ℝ}
    (hp : 0 < p) :
    dualLagrangeMultiplier N d p =
      ((d : ℝ) - 1) / (2 * dualEquilibriumSigma d p ^ p) * (1 - 1 / (N : ℝ)) := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow : dualEquilibriumSigma d p ^ p = p / (d : ℝ) := by
    rw [dualEquilibriumSigma_def, ← Real.rpow_mul (div_pos hp hd_pos).le,
      one_div_mul_cancel hp.ne', Real.rpow_one]
  rw [dualLagrangeMultiplier_def, choose_two_cast, hpow]
  field_simp [hp.ne', hd_pos.ne']

/-- Scalar Lagrange multiplier condition `(d - 1) / (2 σ_⋆) * (1 - 1 / N) = λ_⋆ σ_⋆^{p - 1}`
for `2 ≤ d` and `0 < p`. -/
theorem dual_lagrange_condition (N : ℕ) {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 0 < p) :
    ((d : ℝ) - 1) / (2 * dualEquilibriumSigma d p) * (1 - 1 / (N : ℝ)) =
      dualLagrangeMultiplier N d p * dualEquilibriumSigma d p ^ (p - 1) := by
  have hs_pos := dualEquilibriumSigma_pos (by omega : 1 ≤ d) hp
  rw [dualLagrangeMultiplier_eq_balance N hd hp]
  have hpow : dualEquilibriumSigma d p ^ p =
      dualEquilibriumSigma d p ^ (p - 1) * dualEquilibriumSigma d p := by
    rw [← Real.rpow_add_one hs_pos.ne', sub_add_cancel]
  rw [hpow]
  have hp_ne : dualEquilibriumSigma d p ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hs_pos _).ne'
  field_simp [hs_pos.ne', hp_ne]

/-- Normalization `E_p(vecDiag d (dualEquilibriumSigma d p)) = 1` for `1 ≤ d` and `1 ≤ p`. -/
theorem schattenEnergy_dualEquilibriumSigma {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 1 ≤ p) :
    (schattenEnergy p hp).evalChamber (vecDiag d (dualEquilibriumSigma d p)) = 1 := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < p := by linarith
  have hpow : dualEquilibriumSigma d p ^ p = p / (d : ℝ) := by
    rw [dualEquilibriumSigma_def, ← Real.rpow_mul (div_pos hp_pos hd_pos).le,
      one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  rw [schattenEnergy_evalChamber]
  simp only [vecDiag_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    hpow]
  field_simp [hp_pos.ne', hd_pos.ne']

/-- Every matrix on `matrixEquilibriumOrbit d (dualEquilibriumSigma d p)` satisfies `E_p(X) = 1`. -/
theorem schattenEnergy_evalMatrix_dualOrbit {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 1 ≤ p)
    {X : Matrix (Fin d) (Fin d) ℝ} (hX : X ∈ matrixEquilibriumOrbit d (dualEquilibriumSigma d p)) :
    (schattenEnergy p hp).evalMatrix X = 1 := by
  have hs_pos := dualEquilibriumSigma_pos hd (by linarith : 0 < p)
  rw [SpectralEnergy.evalMatrix_def,
    (singularValues_eq_vecDiag_iff_mem_matrixEquilibriumOrbit hs_pos.le).mpr hX]
  exact schattenEnergy_dualEquilibriumSigma hd hp

/-- Identification `dualEquilibriumSigma d p = schattenEquilibriumSigma N d p λ_⋆`. -/
theorem dualEquilibriumSigma_eq_schattenEquilibriumSigma {N d : ℕ} (hN : 2 ≤ N) (hd : 2 ≤ d)
    {p : ℝ} (hp : 0 < p) :
    dualEquilibriumSigma d p = schattenEquilibriumSigma N d p (dualLagrangeMultiplier N d p) := by
  have hN_cast : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlam_pos := dualLagrangeMultiplier_pos hN hd hp
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hN_sub : (N : ℝ) - 1 ≠ 0 := by linarith
  have hN1 : 1 - 1 / (N : ℝ) ≠ 0 := by
    have hlt : 1 / (N : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  rw [schattenEquilibriumSigma_def, dualEquilibriumSigma_def]
  congr 1
  rw [dualLagrangeMultiplier_def, choose_two_cast]
  field_simp [hp.ne', hlam_pos.ne', hd1, hN1, hN_sub]

private lemma contDiffOn_schattenEnergy_f {p : ℝ} (hp : 1 ≤ p) :
    ContDiffOn ℝ 1 (schattenEnergy p hp).f (Set.Ioi 0) := by
  have hrpow : ContDiffOn ℝ 1 (fun x : ℝ ↦ x ^ p) (Set.Ioi 0) := by
    have hexp : ContDiffOn ℝ 1 (fun x : ℝ ↦ Real.exp (Real.log x * p)) (Set.Ioi 0) :=
      (Real.contDiff_exp.comp_contDiffOn
        ((Real.contDiffOn_log.mono fun _ hx ↦ ne_of_gt hx).mul contDiffOn_const))
    exact hexp.congr fun x hx ↦ Real.rpow_def_of_pos hx p
  exact ((contDiffOn_const (c := (1 / p : ℝ))).mul hrpow).congr fun x _ ↦
    schattenEnergy_f p hp x

private lemma fderiv_schattenEnergy_evalChamber_vecDiag {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {s : ℝ} (hs : 0 < s) :
    fderiv ℝ (schattenEnergy p hp).evalChamber (vecDiag d s) =
      ∑ i : Fin d, (s ^ (p - 1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i := by
  have hp_pos : 0 < p := by linarith
  have hg_diff : DifferentiableAt ℝ (schattenEnergy p hp).g
      (∑ i : Fin d, (schattenEnergy p hp).f (vecDiag d s i)) := by
    rw [schattenEnergy_g]; exact differentiableAt_id
  have hf_diff : ∀ i : Fin d, DifferentiableAt ℝ (schattenEnergy p hp).f (vecDiag d s i) := fun _ ↦
    ((contDiffOn_schattenEnergy_f hp).contDiffAt
      (isOpen_Ioi.mem_nhds (by simpa using hs))).differentiableAt (by norm_num)
  have hfderiv := (hasFDerivAt_evalChamber (E := schattenEnergy p hp)
    (σ := vecDiag d s) hg_diff hf_diff).fderiv
  rw [hfderiv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  have hdg : deriv (schattenEnergy p hp).g (∑ j : Fin d, (schattenEnergy p hp).f (vecDiag d s j)) =
      1 := by rw [schattenEnergy_g, deriv_id]
  have hdf : deriv (schattenEnergy p hp).f s = s ^ (p - 1) := by
    have h := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hs.ne')).const_mul (1 / p)
    have h1 : HasDerivAt (schattenEnergy p hp).f (s ^ (p - 1)) s := by
      refine (h.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ schattenEnergy_f p hp y)).congr_deriv ?_
      field_simp [hp_pos.ne']
    exact h1.deriv
  simp [vecDiag_apply, hdf]

/-- Fréchet Lagrange multiplier equation on the chamber:
`∇ S_N(vecDiag d σ_⋆) = λ_⋆ • ∇ E_p(vecDiag d σ_⋆)` (`2 ≤ N`, `2 ≤ d`, `1 ≤ p`). -/
theorem fderiv_dlnEntropyChamber_vecDiag_dual {N d : ℕ} (hN : 2 ≤ N) (hd : 2 ≤ d)
    {p : ℝ} (hp : 1 ≤ p) :
    fderiv ℝ (dlnEntropyChamber N d) (vecDiag d (dualEquilibriumSigma d p)) =
      dualLagrangeMultiplier N d p •
        fderiv ℝ (schattenEnergy p hp).evalChamber (vecDiag d (dualEquilibriumSigma d p)) := by
  have hp_pos : 0 < p := by linarith
  set σStar := dualEquilibriumSigma d p
  have hs_pos : 0 < σStar := dualEquilibriumSigma_pos (by omega : 1 ≤ d) hp_pos
  have hS := (hasFDerivAt_dlnEntropyChamber (d := d) (by omega : 1 ≤ N)
    (fun _ ↦ by simpa using hs_pos : ∀ i : Fin d, 0 < vecDiag d σStar i)).fderiv
  rw [hS, fderiv_schattenEnergy_evalChamber_vecDiag hp hs_pos, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul]
  congr 1
  simp only [vecDiag_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.card_erase_of_mem (Finset.mem_univ i), nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ d),
    Nat.cast_one, rN_self]
  have hcond := dual_lagrange_condition N hd hp_pos
  have hrewrite : ((d : ℝ) - 1) * ((2 * σStar)⁻¹ * (1 - ((N : ℝ))⁻¹)) =
      ((d : ℝ) - 1) / (2 * σStar) * (1 - 1 / (N : ℝ)) := by ring
  rw [hrewrite, hcond]

private lemma vecDiag_isMinOn_schatten_freeEnergy {N d : ℕ} (hN : 2 ≤ N) (hd : 2 ≤ d)
    {p : ℝ} (hp : 1 ≤ p) {β : ℝ} (hβ : 0 < β) :
    IsMinOn (freeEnergyChamber (schattenEnergy p hp) N d β) (svChamber d)
      (vecDiag d (schattenEquilibriumSigma N d p β)) := by
  set E := schattenEnergy p hp
  set σStar := schattenEquilibriumSigma N d p β
  have hs_pos : 0 < σStar := schattenEquilibriumSigma_pos hN hd p hβ
  have hp_pos : 0 < p := by linarith
  have hmem : vecDiag d σStar ∈ svChamber d := vecDiag_mem_svChamber hs_pos
  have hg_conv : ConvexOn ℝ Set.univ E.g := by
    rw [schattenEnergy_g]; exact convexOn_id convex_univ
  have hg_diff : Differentiable ℝ E.g := by
    rw [schattenEnergy_g]; exact differentiable_id
  have hf_diff : DifferentiableOn ℝ E.f (Set.Ioi 0) :=
    (contDiffOn_schattenEnergy_f hp).differentiableOn (by norm_num)
  have hf_hasDeriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt E.f (x ^ (p - 1)) x := fun x hx ↦ by
    have h := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')).const_mul (1 / p)
    refine (h.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ schattenEnergy_f p hp y)).congr_deriv ?_
    field_simp [hp_pos.ne']
  have hsol := schattenEquilibriumSigma_isBalanceSolution hN hd hp hβ
  have hfoc_vec : ∀ i : Fin d, chamberFlowRHS E N d β (vecDiag d σStar) i = 0 := fun i ↦ by
    have hvec_pos : ∀ j : Fin d, 0 < vecDiag d σStar j := fun _ ↦ by
      rw [vecDiag_apply]; exact hs_pos
    rw [chamberFlowRHS_eq_zero_iff_partial_eq_zero (by omega) β hvec_pos i,
      partial_freeEnergyChamber_eq (by omega) β hvec_pos (hg_diff _)
        (fun j ↦ (hf_hasDeriv _ (hvec_pos j)).differentiableAt)]
    simp only [vecDiag_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ i), Nat.cast_sub (by omega : 1 ≤ d),
      Nat.cast_one, rN_self]
    rw [(isBalanceSolution_iff E N d β σStar).mp hsol]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hβ.ne', hs_pos.ne', hN0]
    ring
  have hf0 : fderiv ℝ (freeEnergyChamber E N d β) (vecDiag d σStar) = 0 :=
    (chamberFlowRHS_eq_zero_iff_fderiv_eq_zero (by omega) β hmem).mp hfoc_vec
  have hconv : ConvexOn ℝ (svChamber d) (freeEnergyChamber E N d β) :=
    convexOn_freeEnergyChamber (by omega) hβ hg_conv
  have hpos : ∀ i, 0 < vecDiag d σStar i := (mem_svChamber_iff.mp hmem).2
  have hf_at : DifferentiableAt ℝ (freeEnergyChamber E N d β) (vecDiag d σStar) :=
    (hasFDerivAt_freeEnergyChamber (by omega) β hpos (hg_diff _) fun k ↦
      (hf_diff _ (hpos k)).differentiableAt (isOpen_Ioi.mem_nhds (hpos k))).differentiableAt
  have hF_fderiv : HasFDerivAt (freeEnergyChamber E N d β) 0 (vecDiag d σStar) :=
    hf0 ▸ hf_at.hasFDerivAt
  intro τ hτ
  change freeEnergyChamber E N d β (vecDiag d σStar) ≤ freeEnergyChamber E N d β τ
  let γ : ℝ → Fin d → ℝ := fun t ↦ vecDiag d σStar + t • (τ - vecDiag d σStar)
  have hγ : HasDerivAt γ (τ - vecDiag d σStar) 0 := by
    have h0 : HasDerivAt (fun t : ℝ ↦ vecDiag d σStar + t • (τ - vecDiag d σStar))
        ((0 : Fin d → ℝ) + (1 : ℝ) • (τ - vecDiag d σStar)) 0 :=
      (hasDerivAt_const (0 : ℝ) (vecDiag d σStar)).add
        ((hasDerivAt_id (0 : ℝ)).smul_const (τ - vecDiag d σStar))
    exact h0.congr_deriv (by simp)
  have hγ0 : γ 0 = vecDiag d σStar := by simp [γ]
  have hcomp : HasDerivAt (fun t : ℝ ↦ freeEnergyChamber E N d β (γ t)) 0 0 := by
    simpa [Function.comp_def] using (hγ0 ▸ hF_fderiv).comp_hasDerivAt 0 hγ
  have htend : Tendsto (fun t : ℝ ↦
      t⁻¹ * (freeEnergyChamber E N d β (γ t) - freeEnergyChamber E N d β (vecDiag d σStar)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa [γ, smul_eq_mul] using hcomp.tendsto_slope_zero_right
  have hIoo_mem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, zero_lt_one, fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
  have hle_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t⁻¹ * (freeEnergyChamber E N d β (γ t) - freeEnergyChamber E N d β (vecDiag d σStar)) ≤
        freeEnergyChamber E N d β τ - freeEnergyChamber E N d β (vecDiag d σStar) := by
    refine Filter.eventually_of_mem hIoo_mem fun t ht ↦ ?_
    have hγ_eq : γ t = (1 - t) • vecDiag d σStar + t • τ := by ext i; simp [γ]; ring
    have hle := hconv.2 hmem hτ (by linarith [ht.2] : 0 ≤ 1 - t) ht.1.le (by ring)
    rw [← hγ_eq, smul_eq_mul, smul_eq_mul] at hle
    have hsub : freeEnergyChamber E N d β (γ t) - freeEnergyChamber E N d β (vecDiag d σStar) ≤
        t * (freeEnergyChamber E N d β τ - freeEnergyChamber E N d β (vecDiag d σStar)) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsub (inv_pos.mpr ht.1).le
    rwa [← mul_assoc, inv_mul_cancel₀ ht.1.ne', one_mul] at hmul
  linarith [le_of_tendsto htend hle_ev]

/-- Fréchet Lagrange multiplier equation on the matrix equilibrium orbit:
`∇ S_N(X) = λ_⋆ • ∇ E_p(X)` for every `X ∈ matrixEquilibriumOrbit d (dualEquilibriumSigma d p)`
(`2 ≤ N`, `2 ≤ d`, `1 ≤ p`). -/
theorem fderiv_dlnEntropyMatrix_dualOrbit {N d : ℕ} (hN : 2 ≤ N) (hd : 2 ≤ d)
    {p : ℝ} (hp : 1 ≤ p) {X : Matrix (Fin d) (Fin d) ℝ}
    (hX : X ∈ matrixEquilibriumOrbit d (dualEquilibriumSigma d p)) :
    fderiv ℝ (dlnEntropyMatrix N d) X =
      dualLagrangeMultiplier N d p • fderiv ℝ (schattenEnergy p hp).evalMatrix X := by
  have hp_pos : 0 < p := by linarith
  set E := schattenEnergy p hp
  set lam := dualLagrangeMultiplier N d p
  set σStar := dualEquilibriumSigma d p
  have hlam_pos : 0 < lam := dualLagrangeMultiplier_pos hN hd hp_pos
  have hs_pos : 0 < σStar := dualEquilibriumSigma_pos (by omega : 1 ≤ d) hp_pos
  have hX_mem : X ∈ (invertibleMatricesOpen d : Set _) := by
    rcases mem_matrixEquilibriumOrbit_iff.mp hX with ⟨Q, hQ, rfl⟩
    rw [SetLike.mem_coe, mem_invertibleMatricesOpen_iff, Matrix.det_smul, Fintype.card_fin]
    have hQdet : IsUnit Q.det := by
      have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hQ)
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
      exact isUnit_iff_exists_inv.mpr ⟨Q.det, h⟩
    exact IsUnit.mul (isUnit_iff_ne_zero.mpr (pow_ne_zero d hs_pos.ne')) hQdet
  have hX_unit : IsUnit X.det := mem_invertibleMatricesOpen_iff.mp hX_mem
  have hσX : singularValues X = vecDiag d σStar :=
    (singularValues_eq_vecDiag_iff_mem_matrixEquilibriumOrbit hs_pos.le).mpr hX
  have hmin_mat : IsMinOn (freeEnergyMatrix E N d lam) (invertibleMatricesOpen d : Set _) X := by
    intro Y hY
    have hY' := mem_invertibleMatricesOpen_iff.mp hY
    have hσY : singularValues Y ∈ svChamber d :=
      singularValues_mem_svChamber (Matrix.nonsingInvUnit Y hY')
    change freeEnergyMatrix E N d lam X ≤ freeEnergyMatrix E N d lam Y
    rw [freeEnergyMatrix_eq_freeEnergyChamber, freeEnergyMatrix_eq_freeEnergyChamber, hσX,
      show σStar = schattenEquilibriumSigma N d p lam from
        dualEquilibriumSigma_eq_schattenEquilibriumSigma hN hd hp_pos]
    exact vecDiag_isMinOn_schatten_freeEnergy hN hd hp hlam_pos hσY
  have hf_c1 : ContDiffOn ℝ 1 E.f (Set.Ioi 0) := contDiffOn_schattenEnergy_f hp
  have hg_diff : Differentiable ℝ E.g := by rw [schattenEnergy_g]; exact differentiable_id
  have hE_diff : DifferentiableAt ℝ E.evalMatrix X :=
    differentiableAt_evalMatrix_of_c1 hg_diff hf_c1 hX_unit
  have hS_diff : DifferentiableAt ℝ (dlnEntropyMatrix N d) X :=
    ((contDiffOn_dlnEntropyMatrix (by omega : 1 ≤ N)).contDiffAt
      ((invertibleMatricesOpen d).isOpen.mem_nhds hX_mem)).differentiableAt (by simp)
  have hF_fderiv : fderiv ℝ (freeEnergyMatrix E N d lam) X = 0 :=
    (hmin_mat.isLocalMin ((invertibleMatricesOpen d).isOpen.mem_nhds hX_mem)).fderiv_eq_zero
  have hsub : fderiv ℝ (freeEnergyMatrix E N d lam) X =
      fderiv ℝ E.evalMatrix X - lam⁻¹ • fderiv ℝ (dlnEntropyMatrix N d) X := by
    have h := hE_diff.hasFDerivAt.fun_sub (hS_diff.hasFDerivAt.const_smul lam⁻¹)
    exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun Y ↦ by
      dsimp only; rw [freeEnergyMatrix_def]; simp only [Pi.smul_apply, smul_eq_mul])).fderiv
  rw [hsub, sub_eq_zero] at hF_fderiv
  rw [hF_fderiv, smul_smul, mul_inv_cancel₀ hlam_pos.ne', one_smul]

/-- Constrained dual maximization on the chamber `svChamber d`
(`\label{eq:dual-problem}`–`\label{eq:dual-solution}`): for all `2 ≤ N`, `2 ≤ d`, `1 ≤ p`,
`vecDiag d (dualEquilibriumSigma d p)` maximizes `dlnEntropyChamber N d` subject to
`(schattenEnergy p hp).evalChamber σ ≤ 1` (and `= 1`); moreover, whenever `(N, d) ≠ (2, 2)` or
`1 < p`, it is the unique maximizer on `svChamber d`. -/
theorem dual_maximize_dlnEntropyChamber {N d : ℕ} (hN : 2 ≤ N) (hd : 2 ≤ d)
    {p : ℝ} (hp : 1 ≤ p) :
    let σStar := dualEquilibriumSigma d p
    let C := {σ ∈ svChamber d | (schattenEnergy p hp).evalChamber σ = 1}
    let C_le := {σ ∈ svChamber d | (schattenEnergy p hp).evalChamber σ ≤ 1}
    vecDiag d σStar ∈ C ∧
      IsMaxOn (dlnEntropyChamber N d) C_le (vecDiag d σStar) ∧
      IsMaxOn (dlnEntropyChamber N d) C (vecDiag d σStar) ∧
      ((N, d) ≠ (2, 2) ∨ 1 < p →
        {σ ∈ C | IsMaxOn (dlnEntropyChamber N d) C σ} = {vecDiag d σStar}) := by
  dsimp only
  set E := schattenEnergy p hp
  set σStar := dualEquilibriumSigma d p
  set lam := dualLagrangeMultiplier N d p
  have hp_pos : 0 < p := by linarith
  have hs_pos : 0 < σStar := dualEquilibriumSigma_pos (by omega : 1 ≤ d) hp_pos
  have hlam_pos : 0 < lam := dualLagrangeMultiplier_pos hN hd hp_pos
  have hmem : vecDiag d σStar ∈ svChamber d := vecDiag_mem_svChamber hs_pos
  have heq1 : E.evalChamber (vecDiag d σStar) = 1 :=
    schattenEnergy_dualEquilibriumSigma (by omega) hp
  have hmin : IsMinOn (freeEnergyChamber E N d lam) (svChamber d) (vecDiag d σStar) := by
    rw [show σStar = schattenEquilibriumSigma N d p lam from
      dualEquilibriumSigma_eq_schattenEquilibriumSigma hN hd hp_pos]
    exact vecDiag_isMinOn_schatten_freeEnergy hN hd hp hlam_pos
  have hmax_le : IsMaxOn (dlnEntropyChamber N d)
      {σ ∈ svChamber d | E.evalChamber σ ≤ 1} (vecDiag d σStar) := by
    rintro σ ⟨hσ_mem, hσ_le⟩
    change dlnEntropyChamber N d σ ≤ dlnEntropyChamber N d (vecDiag d σStar)
    have hF := hmin hσ_mem
    change freeEnergyChamber E N d lam (vecDiag d σStar) ≤ freeEnergyChamber E N d lam σ at hF
    rw [freeEnergyChamber_def, freeEnergyChamber_def, heq1] at hF
    have hmul :
        lam⁻¹ * dlnEntropyChamber N d σ ≤ lam⁻¹ * dlnEntropyChamber N d (vecDiag d σStar) := by
      linarith
    exact le_of_mul_le_mul_left hmul (inv_pos.mpr hlam_pos)
  have hmax_eq : IsMaxOn (dlnEntropyChamber N d)
      {σ ∈ svChamber d | E.evalChamber σ = 1} (vecDiag d σStar) :=
    fun σ ⟨hσ_mem, hσ_eq⟩ ↦ hmax_le ⟨hσ_mem, hσ_eq.le⟩
  refine ⟨⟨hmem, heq1⟩, hmax_le, hmax_eq, fun hstrict ↦ ?_⟩
  have hstrict_E : (N, d) ≠ (2, 2) ∨
      (StrictConvexOn ℝ (Set.Ioi 0) E.f ∧ ∀ x : ℝ, 0 < deriv E.g x) := by
    rcases hstrict with hNd | hp1
    · exact Or.inl hNd
    · refine Or.inr ⟨?_, fun x ↦ by rw [schattenEnergy_g, deriv_id]; exact zero_lt_one⟩
      have hsc : StrictConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ x ^ p) := strictConvexOn_rpow hp1
      have hsub : StrictConvexOn ℝ (Set.Ioi 0) (fun x : ℝ ↦ x ^ p) :=
        hsc.subset (fun _ hx ↦ le_of_lt hx) (convex_Ioi 0)
      have hsm : StrictConvexOn ℝ (Set.Ioi 0) (fun x : ℝ ↦ (1 / p) * x ^ p) := by
        refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
        have h := hsub.2 hx hy hxy ha hb hab
        simp only [smul_eq_mul] at h ⊢
        have hmul := mul_lt_mul_of_pos_left h (div_pos one_pos hp_pos)
        linarith
      exact hsm.congr fun x _ ↦ (schattenEnergy_f p hp x).symm
  have hF_sconv : StrictConvexOn ℝ (svChamber d) (freeEnergyChamber E N d lam) := by
    rcases hstrict_E with hNd | ⟨hf_sconv, hg_pos⟩
    · refine strictConvexOn_freeEnergyChamber_of_ne hN hd hNd hlam_pos ?_
      rw [schattenEnergy_g]; exact convexOn_id convex_univ
    · refine strictConvexOn_freeEnergyChamber_of_strictConvexOn (by omega) hlam_pos ?_
        (strictMono_of_deriv_pos hg_pos) hf_sconv
      rw [schattenEnergy_g]; exact convexOn_id convex_univ
  ext σ
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hσ_mem, hσ_eq⟩, hσ_max⟩
    have hσ_min : IsMinOn (freeEnergyChamber E N d lam) (svChamber d) σ := by
      intro τ hτ
      have hF : freeEnergyChamber E N d lam (vecDiag d σStar) ≤ freeEnergyChamber E N d lam τ :=
        hmin hτ
      have hS : dlnEntropyChamber N d (vecDiag d σStar) ≤ dlnEntropyChamber N d σ :=
        hσ_max ⟨hmem, heq1⟩
      have hS_le : dlnEntropyChamber N d σ ≤ dlnEntropyChamber N d (vecDiag d σStar) :=
        hmax_eq ⟨hσ_mem, hσ_eq⟩
      have hS_eq : dlnEntropyChamber N d σ = dlnEntropyChamber N d (vecDiag d σStar) :=
        le_antisymm hS_le hS
      change freeEnergyChamber E N d lam σ ≤ freeEnergyChamber E N d lam τ
      have hF_eq :
          freeEnergyChamber E N d lam σ = freeEnergyChamber E N d lam (vecDiag d σStar) := by
        rw [freeEnergyChamber_def, freeEnergyChamber_def, hσ_eq, heq1, hS_eq]
      exact hF_eq ▸ hF
    exact hF_sconv.eq_of_isMinOn hσ_min hmin hσ_mem hmem
  · rintro rfl
    exact ⟨⟨hmem, heq1⟩, hmax_eq⟩

/-- Constrained dual maximization on `GL_d(ℝ)`
(`\label{eq:dual-problem}`–`\label{eq:dual-solution}`): for `2 ≤ N`, `2 ≤ d`, `1 ≤ p`, every
`X ∈ matrixEquilibriumOrbit d (dualEquilibriumSigma d p)` maximizes `dlnEntropyMatrix N d` subject
to `(schattenEnergy p hp).evalMatrix Y ≤ 1` (and `= 1`), and whenever `(N, d) ≠ (2, 2)` or
`1 < p`, the set of constrained maximizers equals
`matrixEquilibriumOrbit d (dualEquilibriumSigma d p)`. -/
theorem dual_maximize_dlnEntropyMatrix {N d : ℕ} (hN : 2 ≤ N) (hd : 2 ≤ d)
    {p : ℝ} (hp : 1 ≤ p) :
    let σStar := dualEquilibriumSigma d p
    let C := {X ∈ (invertibleMatricesOpen d : Set _) | (schattenEnergy p hp).evalMatrix X = 1}
    let C_le := {X ∈ (invertibleMatricesOpen d : Set _) | (schattenEnergy p hp).evalMatrix X ≤ 1}
    matrixEquilibriumOrbit d σStar ⊆ C ∧
      (∀ X ∈ matrixEquilibriumOrbit d σStar, IsMaxOn (dlnEntropyMatrix N d) C_le X) ∧
      (∀ X ∈ matrixEquilibriumOrbit d σStar, IsMaxOn (dlnEntropyMatrix N d) C X) ∧
      ((N, d) ≠ (2, 2) ∨ 1 < p →
        {X ∈ C | IsMaxOn (dlnEntropyMatrix N d) C X} = matrixEquilibriumOrbit d σStar) := by
  dsimp only
  set E := schattenEnergy p hp
  set σStar := dualEquilibriumSigma d p
  have hp_pos : 0 < p := by linarith
  have hs_pos : 0 < σStar := dualEquilibriumSigma_pos (by omega : 1 ≤ d) hp_pos
  have hcham := dual_maximize_dlnEntropyChamber hN hd hp
  rcases hcham with ⟨hvec_mem, hmax_le, hmax_eq, huniq⟩
  have horb_sub : matrixEquilibriumOrbit d σStar ⊆
      {X ∈ (invertibleMatricesOpen d : Set _) | E.evalMatrix X = 1} := by
    intro X hX
    refine ⟨?_, schattenEnergy_evalMatrix_dualOrbit (by omega) hp hX⟩
    rcases mem_matrixEquilibriumOrbit_iff.mp hX with ⟨Q, hQ, rfl⟩
    rw [SetLike.mem_coe, mem_invertibleMatricesOpen_iff, Matrix.det_smul, Fintype.card_fin]
    have hQdet : IsUnit Q.det := by
      have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hQ)
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
      exact isUnit_iff_exists_inv.mpr ⟨Q.det, h⟩
    exact IsUnit.mul (isUnit_iff_ne_zero.mpr (pow_ne_zero d hs_pos.ne')) hQdet
  have horb_max_le : ∀ X ∈ matrixEquilibriumOrbit d σStar,
      IsMaxOn (dlnEntropyMatrix N d)
        {Y ∈ (invertibleMatricesOpen d : Set _) | E.evalMatrix Y ≤ 1} X := by
    intro X hX Y ⟨hY, hY_le⟩
    have hY' := mem_invertibleMatricesOpen_iff.mp hY
    have hσY : singularValues Y ∈ svChamber d :=
      singularValues_mem_svChamber (Matrix.nonsingInvUnit Y hY')
    have hσY_le : E.evalChamber (singularValues Y) ≤ 1 := by
      simpa only [SpectralEnergy.evalMatrix_def] using hY_le
    have hσX := (singularValues_eq_vecDiag_iff_mem_matrixEquilibriumOrbit hs_pos.le).mpr hX
    change dlnEntropyMatrix N d Y ≤ dlnEntropyMatrix N d X
    rw [dlnEntropyMatrix_def, dlnEntropyMatrix_def, hσX]
    exact hmax_le ⟨hσY, hσY_le⟩
  have horb_max_eq : ∀ X ∈ matrixEquilibriumOrbit d σStar,
      IsMaxOn (dlnEntropyMatrix N d)
        {Y ∈ (invertibleMatricesOpen d : Set _) | E.evalMatrix Y = 1} X :=
    fun X hX Y ⟨hY, hY_eq⟩ ↦ horb_max_le X hX ⟨hY, hY_eq.le⟩
  refine ⟨horb_sub, horb_max_le, horb_max_eq, fun hstrict ↦ ?_⟩
  ext X
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hX, hX_eq⟩, hX_max⟩
    have hX' := mem_invertibleMatricesOpen_iff.mp hX
    have hσ_mem : singularValues X ∈ svChamber d :=
      singularValues_mem_svChamber (Matrix.nonsingInvUnit X hX')
    have hσ_eq : E.evalChamber (singularValues X) = 1 := by
      simpa only [SpectralEnergy.evalMatrix_def] using hX_eq
    have hσ_max : IsMaxOn (dlnEntropyChamber N d)
        {σ ∈ svChamber d | E.evalChamber σ = 1} (singularValues X) := by
      intro τ ⟨hτ_mem, hτ_eq⟩
      have hτ_pos : ∀ i, 0 < τ i := (mem_svChamber_iff.mp hτ_mem).2
      have hτ_anti : Antitone τ := (mem_svChamber_iff.mp hτ_mem).1
      have hdiag_mem : Matrix.diagonal τ ∈ (invertibleMatricesOpen d : Set _) := by
        rw [SetLike.mem_coe, mem_invertibleMatricesOpen_iff, Matrix.det_diagonal]
        exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hτ_pos i).ne')
      have hdiag_eq : E.evalMatrix (Matrix.diagonal τ) = 1 := by
        rw [SpectralEnergy.evalMatrix_def, singularValues_diagonal hτ_anti fun i ↦ (hτ_pos i).le]
        exact hτ_eq
      have hle := hX_max ⟨hdiag_mem, hdiag_eq⟩
      change dlnEntropyMatrix N d (Matrix.diagonal τ) ≤ dlnEntropyMatrix N d X at hle
      rwa [dlnEntropyMatrix_def, dlnEntropyMatrix_def,
        singularValues_diagonal hτ_anti fun i ↦ (hτ_pos i).le] at hle
    have hσ_in : singularValues X ∈
        {σ ∈ {σ ∈ svChamber d | E.evalChamber σ = 1} |
          IsMaxOn (dlnEntropyChamber N d) {σ ∈ svChamber d | E.evalChamber σ = 1} σ} :=
      ⟨⟨hσ_mem, hσ_eq⟩, hσ_max⟩
    rw [huniq hstrict, Set.mem_singleton_iff] at hσ_in
    exact (singularValues_eq_vecDiag_iff_mem_matrixEquilibriumOrbit hs_pos.le).mp hσ_in
  · intro hX
    exact ⟨horb_sub hX, horb_max_eq X hX⟩

/-- Erratum counterexample for the dual uniqueness claim (`\label{eq:dual-solution}`) at
`(N, d, p) = (2, 2, 1)`: `X_anis = diagonal ![3 / 4, 1 / 4]` is invertible, satisfies
`E_1(X_anis) = 1`, achieves the global maximum of `dlnEntropyMatrix 2 2` subject to `E_1(Y) = 1`,
and lies outside `matrixEquilibriumOrbit 2 (dualEquilibriumSigma 2 1)`. -/
theorem dual_nonunique_schatten_one_two_two :
    let E := schattenEnergy 1 le_rfl
    let X_anis : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3 / 4, 1 / 4]
    X_anis ∈ (invertibleMatricesOpen 2 : Set _) ∧
      E.evalMatrix X_anis = 1 ∧
      X_anis ∉ matrixEquilibriumOrbit 2 (dualEquilibriumSigma 2 1) ∧
      IsMaxOn (dlnEntropyMatrix 2 2)
        {Y ∈ (invertibleMatricesOpen 2 : Set _) | E.evalMatrix Y = 1} X_anis := by
  dsimp only
  set E := schattenEnergy 1 le_rfl
  let X_anis : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3 / 4, 1 / 4]
  have hβ : (0 : ℝ) < 1 / 2 := by norm_num
  have hce := anisotropic_equilibrium_and_minimizer_matrix_schatten_one_two_two hβ
  have hnorm_eq : Matrix.diagonal ![3 / (8 * (1 / 2 : ℝ)), 1 / (8 * (1 / 2 : ℝ))] = X_anis := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X_anis] <;> norm_num
  have hschatten_eq : schattenEquilibriumSigma 2 2 1 (1 / 2) = dualEquilibriumSigma 2 1 := by
    rw [schattenEquilibriumSigma_def, dualEquilibriumSigma_def]
    norm_num
  rw [hnorm_eq, hschatten_eq] at hce
  rcases hce with ⟨hX_mem, hnot_orb, _, hmin⟩
  have hpos : ∀ i : Fin 2, 0 ≤ (![3 / 4, 1 / 4] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  have hanti : Antitone (![3 / 4, 1 / 4] : Fin 2 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · simp
    · norm_num
    · exact absurd hij (by decide)
    · simp
  have hE_eq : E.evalMatrix X_anis = 1 := by
    rw [SpectralEnergy.evalMatrix_def, singularValues_diagonal hanti hpos,
      schattenEnergy_evalChamber, Fin.sum_univ_two]
    norm_num
  refine ⟨hX_mem, hE_eq, hnot_orb, fun Y ⟨hY_mem, hY_eq⟩ ↦ ?_⟩
  have hle := hmin hY_mem
  change freeEnergyMatrix E 2 2 (1 / 2) X_anis ≤ freeEnergyMatrix E 2 2 (1 / 2) Y at hle
  rw [freeEnergyMatrix_def, freeEnergyMatrix_def, hE_eq, hY_eq] at hle
  change dlnEntropyMatrix 2 2 Y ≤ dlnEntropyMatrix 2 2 X_anis
  linarith

/-! ### 2. Matrix Completion Loss and Non-Spectral Coupling (Subsection 8.2) -/

/-- Matrix completion quadratic loss `E(X) = (1 / 2) ∑_{(i, j) ∈ Ω} (X_{ij} - a_{ij})^2`. -/
def matrixCompletionLoss {d : ℕ} (Ω : Finset (Fin d × Fin d))
    (a X : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ p ∈ Ω, (X p.1 p.2 - a p.1 p.2) ^ 2

/-- Definitional expansion of `matrixCompletionLoss`. -/
theorem matrixCompletionLoss_def {d : ℕ} (Ω : Finset (Fin d × Fin d))
    (a X : Matrix (Fin d) (Fin d) ℝ) :
    matrixCompletionLoss Ω a X = (1 / 2 : ℝ) * ∑ p ∈ Ω, (X p.1 p.2 - a p.1 p.2) ^ 2 := by rfl

/-- Nonnegativity `0 ≤ matrixCompletionLoss Ω a X`. -/
theorem matrixCompletionLoss_nonneg {d : ℕ} (Ω : Finset (Fin d × Fin d))
    (a X : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ matrixCompletionLoss Ω a X := by
  rw [matrixCompletionLoss_def]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Zero-loss characterization `matrixCompletionLoss Ω a X = 0 ↔ ∀ p ∈ Ω, X p.1 p.2 = a p.1 p.2`. -/
theorem matrixCompletionLoss_eq_zero_iff {d : ℕ} (Ω : Finset (Fin d × Fin d))
    (a X : Matrix (Fin d) (Fin d) ℝ) :
    matrixCompletionLoss Ω a X = 0 ↔ ∀ p ∈ Ω, X p.1 p.2 = a p.1 p.2 := by
  rw [matrixCompletionLoss_def, mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [sq_eq_zero_iff, sub_eq_zero]

/-- Affine subspace `{X : Matrix (Fin d) (Fin d) ℝ | ∀ p ∈ Ω, X p.1 p.2 = a p.1 p.2}` of
zero-loss minimizers for `matrixCompletionLoss Ω a`. -/
def matrixCompletionZeroAffineSubspace {d : ℕ} (Ω : Finset (Fin d × Fin d))
    (a : Matrix (Fin d) (Fin d) ℝ) : AffineSubspace ℝ (Matrix (Fin d) (Fin d) ℝ) where
  carrier := {X | ∀ p ∈ Ω, X p.1 p.2 = a p.1 p.2}
  smul_vsub_vadd_mem' c X₁ X₂ X₃ h₁ h₂ h₃ p hp := by
    simp only [Set.mem_ofPred_eq] at h₁ h₂ h₃ ⊢
    simp only [vsub_eq_sub, vadd_eq_add, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul, h₁ p hp, h₂ p hp, h₃ p hp, sub_self, mul_zero, zero_add]

@[simp]
theorem mem_matrixCompletionZeroAffineSubspace_iff {d : ℕ} (Ω : Finset (Fin d × Fin d))
    (a X : Matrix (Fin d) (Fin d) ℝ) :
    X ∈ matrixCompletionZeroAffineSubspace Ω a ↔ ∀ p ∈ Ω, X p.1 p.2 = a p.1 p.2 := by rfl

/-- The affine subspace `matrixCompletionZeroAffineSubspace Ω a` equals the exact set of global
minimizers of `matrixCompletionLoss Ω a` on `Matrix (Fin d) (Fin d) ℝ`. -/
theorem mem_matrixCompletionZeroAffineSubspace_iff_isMinOn {d : ℕ} (Ω : Finset (Fin d × Fin d))
    (a X : Matrix (Fin d) (Fin d) ℝ) :
    X ∈ matrixCompletionZeroAffineSubspace Ω a ↔ IsMinOn (matrixCompletionLoss Ω a) Set.univ X := by
  constructor
  · intro hX Y _
    change matrixCompletionLoss Ω a X ≤ matrixCompletionLoss Ω a Y
    rw [(matrixCompletionLoss_eq_zero_iff Ω a X).mpr
      ((mem_matrixCompletionZeroAffineSubspace_iff Ω a X).mp hX)]
    exact matrixCompletionLoss_nonneg Ω a Y
  · intro hmin
    have ha_le := hmin (Set.mem_univ a)
    change matrixCompletionLoss Ω a X ≤ matrixCompletionLoss Ω a a at ha_le
    have ha0 : matrixCompletionLoss Ω a a = 0 :=
      (matrixCompletionLoss_eq_zero_iff Ω a a).mpr fun _ _ ↦ rfl
    rw [ha0] at ha_le
    exact (mem_matrixCompletionZeroAffineSubspace_iff Ω a X).mpr
      ((matrixCompletionLoss_eq_zero_iff Ω a X).mp
        (le_antisymm ha_le (matrixCompletionLoss_nonneg Ω a X)))

/-- Rank foliation example in `matrixCompletionZeroAffineSubspace`: for `2 ≤ d` and single-entry
observation `Ω = {(0, 0)}` with `a = Matrix.single 0 0 1`, the affine minimizer subspace contains
both the rank-`≤ 1` (rank-deficient) matrix `a` and the full-rank invertible matrix `1`. -/
theorem matrixCompletionZeroAffineSubspace_rank_foliation {d : ℕ} (hd : 2 ≤ d) :
    let i₀ : Fin d := ⟨0, by omega⟩
    let Ω : Finset (Fin d × Fin d) := {(i₀, i₀)}
    let a : Matrix (Fin d) (Fin d) ℝ := Matrix.single i₀ i₀ (1 : ℝ)
    a ∈ matrixCompletionZeroAffineSubspace Ω a ∧
      (1 : Matrix (Fin d) (Fin d) ℝ) ∈ matrixCompletionZeroAffineSubspace Ω a ∧
      a.rank ≤ 1 ∧ a.rank < d ∧ (1 : Matrix (Fin d) (Fin d) ℝ).rank = d := by
  dsimp only
  let i₀ : Fin d := ⟨0, by omega⟩
  let Ω : Finset (Fin d × Fin d) := {(i₀, i₀)}
  let a : Matrix (Fin d) (Fin d) ℝ := Matrix.single i₀ i₀ (1 : ℝ)
  have ha_mem : a ∈ matrixCompletionZeroAffineSubspace Ω a := by
    rw [mem_matrixCompletionZeroAffineSubspace_iff]; intro p _; rfl
  have h1_mem : (1 : Matrix (Fin d) (Fin d) ℝ) ∈ matrixCompletionZeroAffineSubspace Ω a := by
    rw [mem_matrixCompletionZeroAffineSubspace_iff]
    intro p hp
    rcases Finset.mem_singleton.mp hp with rfl
    simp [a]
  have ha_vec : a = Matrix.vecMulVec (Pi.single i₀ (1 : ℝ)) (Pi.single i₀ (1 : ℝ)) := by
    ext i j
    simp only [a, Matrix.single_apply, Matrix.vecMulVec_apply, Pi.single_apply]
    by_cases hi : i = i₀
    · subst hi; by_cases hj : j = i₀ <;> simp [hj, Ne.symm]
    · simp [hi, Ne.symm hi]
  have ha_rank : a.rank ≤ 1 := by
    rw [ha_vec]; exact Matrix.rank_vecMulVec_le _ _
  have h1_rank : (1 : Matrix (Fin d) (Fin d) ℝ).rank = d := by
    rw [Matrix.rank_one, Fintype.card_fin]
  exact ⟨ha_mem, h1_mem, ha_rank, lt_of_le_of_lt ha_rank hd, h1_rank⟩

/-- Fréchet derivative of `matrixCompletionLoss Ω a` at any `X`. -/
theorem hasFDerivAt_matrixCompletionLoss {d : ℕ} (Ω : Finset (Fin d × Fin d))
    (a X : Matrix (Fin d) (Fin d) ℝ) :
    HasFDerivAt (matrixCompletionLoss Ω a)
      (∑ p ∈ Ω, (X p.1 p.2 - a p.1 p.2) • matrixEntryCLM d p.1 p.2) X := by
  have hterm : ∀ p ∈ Ω,
      HasFDerivAt (fun Y : Matrix (Fin d) (Fin d) ℝ ↦ (Y p.1 p.2 - a p.1 p.2) ^ 2)
        ((2 * (X p.1 p.2 - a p.1 p.2)) • matrixEntryCLM d p.1 p.2) X := fun p _ ↦ by
    have hp := ((matrixEntryCLM d p.1 p.2).hasFDerivAt (x := X)).sub_const (a p.1 p.2)
    have hsq :=
      (hasDerivAt_pow 2 (matrixEntryCLM d p.1 p.2 X - a p.1 p.2)).comp_hasFDerivAt X hp
    have hev : (fun Y : Matrix (Fin d) (Fin d) ℝ ↦ (Y p.1 p.2 - a p.1 p.2) ^ 2) =
        (fun x : ℝ ↦ x ^ 2) ∘ (fun Y ↦ matrixEntryCLM d p.1 p.2 Y - a p.1 p.2) := by
      ext Y; simp [matrixEntryCLM_apply]
    rw [hev]
    simpa [matrixEntryCLM_apply] using hsq
  have hsum : HasFDerivAt
      (fun Y : Matrix (Fin d) (Fin d) ℝ ↦ ∑ p ∈ Ω, (Y p.1 p.2 - a p.1 p.2) ^ 2)
      (∑ p ∈ Ω, (2 * (X p.1 p.2 - a p.1 p.2)) • matrixEntryCLM d p.1 p.2) X := by
    induction Ω using Finset.induction_on with
    | empty => simp [hasFDerivAt_const]
    | @insert p s hp ih =>
      simp_rw [Finset.sum_insert hp]
      exact (hterm p (Finset.mem_insert_self p s)).add
        (ih fun q hq ↦ hterm q (Finset.mem_insert_of_mem hq))
  have hscaled := hsum.const_mul (1 / 2 : ℝ)
  refine (hscaled.congr_of_eventuallyEq (Filter.Eventually.of_forall fun Y ↦
    (matrixCompletionLoss_def Ω a Y).symm)).congr_fderiv ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [smul_smul]
  congr 1
  ring

/-- Frobenius gradient of `matrixCompletionLoss Ω a` at `X`:
`(grad E(X))_{ij} = X_{ij} - a_{ij}` for `(i, j) ∈ Ω` and `0` otherwise. -/
theorem frobeniusGrad_matrixCompletionLoss {d : ℕ} (Ω : Finset (Fin d × Fin d))
    (a X : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusGrad (matrixCompletionLoss Ω a) X =
      ∑ p ∈ Ω, (X p.1 p.2 - a p.1 p.2) • Matrix.single p.1 p.2 (1 : ℝ) := by
  have hf := (hasFDerivAt_matrixCompletionLoss Ω a X).fderiv
  rw [frobeniusGrad_def, hf]
  ext i j
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    matrixEntryCLM_apply, smul_eq_mul, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply]
  have hsingle : ∀ p : Fin d × Fin d,
      (∑ k : Fin d, ∑ l : Fin d,
        (X p.1 p.2 - a p.1 p.2) * (if k = p.1 ∧ l = p.2 then (1 : ℝ) else 0) *
          (if k = i ∧ l = j then (1 : ℝ) else 0)) =
        (X p.1 p.2 - a p.1 p.2) * if p.1 = i ∧ p.2 = j then 1 else 0 := fun p ↦ by
    by_cases hp : p.1 = i ∧ p.2 = j
    · rcases hp with ⟨rfl, rfl⟩
      simp only [true_and, ↓reduceIte, mul_one]
      rw [Finset.sum_eq_single p.1]
      · rw [Finset.sum_eq_single p.2]
        · simp
        · intro l _ hl; simp [hl]
        · intro hl; exact False.elim (hl (Finset.mem_univ _))
      · intro k _ hk; exact Finset.sum_eq_zero fun l _ ↦ by simp [hk]
      · intro hk; exact False.elim (hk (Finset.mem_univ _))
    · simp only [hp, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases h1 : k = p.1 ∧ l = p.2
      · by_cases h2 : k = i ∧ l = j
        · exact False.elim (hp ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩)
        · simp [h2]
      · simp [h1]
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Ω)]
  refine Finset.sum_congr rfl fun p _ ↦ hsingle p

/-- Failure of `O_d × O_d` orthogonal invariance for `matrixCompletionLoss Ω a`: whenever `Ω` is
nonempty and either proper (`Ω ≠ Finset.univ`) or `a` is nonzero on `Ω`, there exist
`P, Q ∈ O_d` and `X : Matrix (Fin d) (Fin d) ℝ` with
`matrixCompletionLoss Ω a (P * X * Q) ≠ matrixCompletionLoss Ω a X`. -/
theorem not_orthogonal_invariant_matrixCompletionLoss {d : ℕ}
    {Ω : Finset (Fin d × Fin d)} {a : Matrix (Fin d) (Fin d) ℝ}
    (hΩ : Ω.Nonempty) (hne : Ω ≠ Finset.univ ∨ ∃ p ∈ Ω, a p.1 p.2 ≠ 0) :
    ∃ P ∈ Matrix.orthogonalGroup (Fin d) ℝ, ∃ Q ∈ Matrix.orthogonalGroup (Fin d) ℝ,
      ∃ X : Matrix (Fin d) (Fin d) ℝ,
        matrixCompletionLoss Ω a (P * X * Q) ≠ matrixCompletionLoss Ω a X := by
  classical
  rcases hne with hprop | ⟨⟨i₀, j₀⟩, hp₀, ha₀⟩
  · rcases hΩ with ⟨⟨i₀, j₀⟩, hp₀⟩
    have hex_not : ∃ p : Fin d × Fin d, p ∉ Ω := by
      by_contra hall
      push Not at hall
      apply hprop
      ext p
      exact ⟨fun _ ↦ Finset.mem_univ p, fun _ ↦ hall p⟩
    rcases hex_not with ⟨⟨i₁, j₁⟩, hp₁⟩
    let X : Matrix (Fin d) (Fin d) ℝ :=
      Matrix.of fun i j ↦ if (i, j) ∈ Ω then a i j else a i₀ j₀ + 1
    let σ₁ : Equiv.Perm (Fin d) := Equiv.swap i₀ i₁
    let σ₂ : Equiv.Perm (Fin d) := Equiv.swap j₀ j₁
    let P : Matrix (Fin d) (Fin d) ℝ := σ₁.permMatrix ℝ
    let Q : Matrix (Fin d) (Fin d) ℝ := σ₂.permMatrix ℝ
    have hP : P ∈ Matrix.orthogonalGroup (Fin d) ℝ := Matrix.permMatrix_mem_orthogonalGroup ℝ σ₁
    have hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ := Matrix.permMatrix_mem_orthogonalGroup ℝ σ₂
    refine ⟨P, hP, Q, hQ, X, ?_⟩
    have hX0 : matrixCompletionLoss Ω a X = 0 := by
      rw [matrixCompletionLoss_eq_zero_iff]
      intro p hp
      simp [X, hp]
    have hPXQ_entry : (P * X * Q) i₀ j₀ = a i₀ j₀ + 1 := by
      have hmul : (P * X * Q) i₀ j₀ = X (σ₁ i₀) (σ₂.symm j₀) := by
        rw [Matrix.mul_assoc, Matrix.mul_apply]
        have hProw : ∀ k : Fin d, P i₀ k = if k = σ₁ i₀ then 1 else 0 := fun k ↦ by
          simp [P, eq_comm]
        simp_rw [hProw]
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [Matrix.mul_apply]
        have hQcol : ∀ l : Fin d, Q l j₀ = if l = σ₂.symm j₀ then 1 else 0 := fun l ↦ by
          simp [Q, (Equiv.eq_symm_apply σ₂).symm]
        simp_rw [hQcol]
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hs1 : σ₁ i₀ = i₁ := Equiv.swap_apply_left i₀ i₁
      have hs2 : σ₂.symm j₀ = j₁ := by simp [σ₂]
      rw [hmul, hs1, hs2]
      simp [X, hp₁]
    have hpos_loss : 0 < matrixCompletionLoss Ω a (P * X * Q) := by
      rw [matrixCompletionLoss_def]
      refine mul_pos (by norm_num) ?_
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) hp₀)
      rw [hPXQ_entry]
      norm_num
    rw [hX0]
    exact hpos_loss.ne'
  · refine ⟨-1, ?_, 1, Submonoid.one_mem _, a, ?_⟩
    · rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_neg, Matrix.transpose_one,
        neg_mul_neg, mul_one]
    · have ha_loss : matrixCompletionLoss Ω a a = 0 :=
        (matrixCompletionLoss_eq_zero_iff Ω a a).mpr fun _ _ ↦ rfl
      have hneg_loss : 0 < matrixCompletionLoss Ω a (-1 * a * 1) := by
        rw [matrixCompletionLoss_def]
        refine mul_pos (by norm_num) ?_
        refine lt_of_lt_of_le ?_
          (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) hp₀)
        simp only [neg_mul, one_mul, mul_one, Matrix.neg_apply]
        have hne_sq : 0 < (-a i₀ j₀ - a i₀ j₀) ^ 2 := by
          refine sq_pos_of_ne_zero ?_
          have h2 : -a i₀ j₀ - a i₀ j₀ = -2 * a i₀ j₀ := by ring
          rw [h2]
          exact mul_ne_zero (by norm_num) ha₀
        exact hne_sq
      rw [ha_loss]
      exact hneg_loss.ne'

/-- Non-closure of matrix completion gradient flow on `svChamber d` (`2 ≤ d`, `1 ≤ N`):
with `Ω = {(0, 0)}` and `a = 0`, the invertible diagonal matrices `X₁ = diag(2, 1, …, 1)` and
`X₂ = diag(1, 2, 1, …, 1)` share the exact same singular values
`singularValues X₁ = singularValues X₂`, yet have distinct losses
`matrixCompletionLoss Ω a X₁ ≠ matrixCompletionLoss Ω a X₂` and distinct top-singular-value metric
gradients `(dlnMetricOpCLM N d X₁ (frobeniusGrad L X₁)) 0 0 ≠ 0 =
(dlnMetricOpCLM N d X₂ (frobeniusGrad L X₂)) 1 1`. -/
theorem matrixCompletionLoss_not_spectral_coupling {N d : ℕ} (hN : 1 ≤ N) (hd : 2 ≤ d) :
    let i₀ : Fin d := ⟨0, by omega⟩
    let i₁ : Fin d := ⟨1, by omega⟩
    let Ω : Finset (Fin d × Fin d) := {(i₀, i₀)}
    let a : Matrix (Fin d) (Fin d) ℝ := 0
    let X₁ : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (Function.update (fun _ ↦ 1) i₀ 2)
    let X₂ : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (Function.update (fun _ ↦ 1) i₁ 2)
    X₁ ∈ (invertibleMatricesOpen d : Set _) ∧
      X₂ ∈ (invertibleMatricesOpen d : Set _) ∧
      singularValues X₁ = singularValues X₂ ∧
      matrixCompletionLoss Ω a X₁ ≠ matrixCompletionLoss Ω a X₂ ∧
      dlnMetricOpCLM N d X₁ (frobeniusGrad (matrixCompletionLoss Ω a) X₁) i₀ i₀ ≠
        dlnMetricOpCLM N d X₂ (frobeniusGrad (matrixCompletionLoss Ω a) X₂) i₁ i₁ := by
  dsimp only
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  let Ω : Finset (Fin d × Fin d) := {(i₀, i₀)}
  let a : Matrix (Fin d) (Fin d) ℝ := 0
  let v₁ : Fin d → ℝ := Function.update (fun _ ↦ 1) i₀ 2
  let v₂ : Fin d → ℝ := Function.update (fun _ ↦ 1) i₁ 2
  let X₁ : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal v₁
  let X₂ : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal v₂
  have hne01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hv1_pos : ∀ i, 0 < v₁ i := fun i ↦ by
    by_cases hi : i = i₀ <;> simp [v₁, hi]
  have hv2_pos : ∀ i, 0 < v₂ i := fun i ↦ by
    by_cases hi : i = i₁ <;> simp [v₂, hi]
  have hX₁_mem : X₁ ∈ (invertibleMatricesOpen d : Set _) := by
    rw [SetLike.mem_coe, mem_invertibleMatricesOpen_iff, Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hv1_pos i).ne')
  have hX₂_mem : X₂ ∈ (invertibleMatricesOpen d : Set _) := by
    rw [SetLike.mem_coe, mem_invertibleMatricesOpen_iff, Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hv2_pos i).ne')
  have hperm_orth : (Equiv.swap i₀ i₁).permMatrix ℝ ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
    Matrix.permMatrix_mem_orthogonalGroup ℝ (Equiv.swap i₀ i₁)
  have hX₂_conj : X₂ = (Equiv.swap i₀ i₁).permMatrix ℝ * X₁ *
      (Equiv.swap i₀ i₁).permMatrix ℝ := by
    ext i j
    have h1 : ∀ k, (Equiv.swap i₀ i₁).permMatrix ℝ i k =
        if k = Equiv.swap i₀ i₁ i then 1 else 0 := fun k ↦ by
      simp [eq_comm]
    have h2 : ∀ l, (Equiv.swap i₀ i₁).permMatrix ℝ l j =
        if l = Equiv.swap i₀ i₁ j then 1 else 0 := fun l ↦ by
      simp [Equiv.swap_apply_eq_iff]
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp_rw [h1]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Matrix.mul_apply]
    simp_rw [h2]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [X₁, X₂, Matrix.diagonal_apply, Equiv.apply_eq_iff_eq]
    split_ifs with hij
    · subst hij
      simp only [v₁, v₂]
      by_cases hi0 : i = i₀
      · subst hi0; simp [Equiv.swap_apply_left, hne01, hne01.symm]
      · by_cases hi1 : i = i₁
        · subst hi1; simp [Equiv.swap_apply_right]
        · simp [Equiv.swap_apply_of_ne_of_ne hi0 hi1, hi0, hi1]
    · rfl
  have hsv_eq : singularValues X₁ = singularValues X₂ := by
    rw [hX₂_conj, singularValues_orthogonal_mul hperm_orth hperm_orth]
  have hL_ne : matrixCompletionLoss Ω a X₁ ≠ matrixCompletionLoss Ω a X₂ := by
    simp only [matrixCompletionLoss_def, Ω, Finset.sum_singleton, a, Matrix.zero_apply, sub_zero]
    have hX10 : X₁ i₀ i₀ = 2 := by simp [X₁, v₁]
    have hX20 : X₂ i₀ i₀ = 1 := by simp [X₂, v₂, hne01]
    rw [hX10, hX20]
    norm_num
  have hgrad1 : frobeniusGrad (matrixCompletionLoss Ω a) X₁ =
      (2 : ℝ) • Matrix.single i₀ i₀ (1 : ℝ) := by
    rw [frobeniusGrad_matrixCompletionLoss]
    simp [Ω, a, X₁, v₁]
  have hgrad2 : frobeniusGrad (matrixCompletionLoss Ω a) X₂ =
      (1 : ℝ) • Matrix.single i₀ i₀ (1 : ℝ) := by
    rw [frobeniusGrad_matrixCompletionLoss]
    simp [Ω, a, X₂, v₂, hne01]
  have hX₁_unit : IsUnit X₁.det := mem_invertibleMatricesOpen_iff.mp hX₁_mem
  have hX₂_unit : IsUnit X₂.det := mem_invertibleMatricesOpen_iff.mp hX₂_mem
  have hflow1 :
      dlnMetricOpCLM N d X₁ (frobeniusGrad (matrixCompletionLoss Ω a) X₁) i₀ i₀ =
        2 * phiN N (2 ^ ((1 : ℝ) / N)) (2 ^ ((1 : ℝ) / N)) := by
    rw [hgrad1, dlnMetricOpCLM_apply_of_isUnit_det hX₁_unit, map_smul,
      dlnMetricOp_apply, show (↑(X₁.nonsingInvUnit hX₁_unit) : Matrix (Fin d) (Fin d) ℝ) = X₁
        from rfl, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
    have hterm : ∀ p ∈ Finset.range N,
        (Matrix.posSemidefRpow (((N - 1 - p : ℕ) : ℝ) / (N : ℝ)) (X₁ * X₁ᵀ) *
          Matrix.single i₀ i₀ (1 : ℝ) *
          Matrix.posSemidefRpow ((p : ℝ) / (N : ℝ)) (X₁ᵀ * X₁)) i₀ i₀ =
          (2 ^ ((1 : ℝ) / N)) ^ (2 * (N - 1 - p)) * (2 ^ ((1 : ℝ) / N)) ^ (2 * p) := by
      intro p _
      have hXX : X₁ * X₁ᵀ =
          (1 : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal (fun k ↦ v₁ k ^ 2) *
            (1 : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
        rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.diagonal_transpose,
          Matrix.diagonal_mul_diagonal]
        simp [sq]
      have hXtX : X₁ᵀ * X₁ =
          (1 : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal (fun k ↦ v₁ k ^ 2) *
            (1 : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
        rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.diagonal_transpose,
          Matrix.diagonal_mul_diagonal]
        simp [sq]
      rw [hXX, hXtX, posSemidefRpow_orthogonal_conj_diagonal_sq (Submonoid.one_mem _) hv1_pos,
        posSemidefRpow_orthogonal_conj_diagonal_sq (Submonoid.one_mem _) hv1_pos]
      simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [Matrix.single_apply, ↓reduceIte, and_self, mul_one]
      have hv10 : v₁ i₀ = 2 := by simp [v₁]
      rw [hv10]
      have h1 : (2 : ℝ) ^ (2 * (((N - 1 - p : ℕ) : ℝ) / (N : ℝ))) =
          (2 ^ ((1 : ℝ) / N)) ^ (2 * (N - 1 - p)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
      have h2 : (2 : ℝ) ^ (2 * ((p : ℝ) / (N : ℝ))) = (2 ^ ((1 : ℝ) / N)) ^ (2 * p) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
      rw [h1, h2]
    rw [Finset.sum_congr rfl hterm, ← phiN_def]
  have hflow2 :
      dlnMetricOpCLM N d X₂ (frobeniusGrad (matrixCompletionLoss Ω a) X₂) i₁ i₁ = 0 := by
    rw [hgrad2, one_smul, dlnMetricOpCLM_apply_of_isUnit_det hX₂_unit, dlnMetricOp_apply,
      show (↑(X₂.nonsingInvUnit hX₂_unit) : Matrix (Fin d) (Fin d) ℝ) = X₂ from rfl,
      Matrix.sum_apply]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hXX : X₂ * X₂ᵀ =
        (1 : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal (fun k ↦ v₂ k ^ 2) *
          (1 : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
      rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.diagonal_transpose,
        Matrix.diagonal_mul_diagonal]
      simp [sq]
    have hXtX : X₂ᵀ * X₂ =
        (1 : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal (fun k ↦ v₂ k ^ 2) *
          (1 : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
      rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.diagonal_transpose,
        Matrix.diagonal_mul_diagonal]
      simp [sq]
    rw [hXX, hXtX, posSemidefRpow_orthogonal_conj_diagonal_sq (Submonoid.one_mem _) hv2_pos,
      posSemidefRpow_orthogonal_conj_diagonal_sq (Submonoid.one_mem _) hv2_pos]
    simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp [hne01]
  have hphi_pos : 0 < 2 * phiN N (2 ^ ((1 : ℝ) / N)) (2 ^ ((1 : ℝ) / N)) :=
    mul_pos two_pos (phiN_pos hN (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos two_pos _))
  refine ⟨hX₁_mem, hX₂_mem, hsv_eq, hL_ne, ?_⟩
  rw [hflow1, hflow2]
  exact hphi_pos.ne'

/-! ### 3. Finite-`d` Equilibrium First-Order Condition and Mean-Field Equations (Subsection 8.3) -/

/-- Finite-`d` Schatten-`p` equilibrium first-order condition (`\label{eq:FOC-finite-d}`), both
globally via `rN` and explicitly on distinct positive singular values (`1 ≤ N`, `1 ≤ p`,
`0 < β`). -/
theorem finiteD_equilibrium_foc {N d : ℕ} (hN : 1 ≤ N) {p β : ℝ} (hp : 1 ≤ p)
    {σ : Fin d → ℝ} (hpos : ∀ i, 0 < σ i) (i : Fin d) :
    (chamberFlowRHS (schattenEnergy p hp) N d β σ i = 0 ↔
      σ i ^ (p - 1) = β⁻¹ * ∑ j ∈ Finset.univ.erase i, rN N (σ i) (σ j)) ∧
    ((∀ k l, k ≠ l → σ k ≠ σ l) →
      (chamberFlowRHS (schattenEnergy p hp) N d β σ i = 0 ↔
        σ i ^ (p - 1) = β⁻¹ * ∑ j ∈ Finset.univ.erase i,
          (σ i / (σ i ^ 2 - σ j ^ 2) -
            σ i ^ ((2 : ℝ) / N - 1) /
              ((N : ℝ) * (σ i ^ ((2 : ℝ) / N) - σ j ^ ((2 : ℝ) / N)))))) := by
  have hp_pos : 0 < p := by linarith
  set E := schattenEnergy p hp
  have hdg : deriv E.g (∑ m : Fin d, E.f (σ m)) = 1 := by
    rw [schattenEnergy_g, deriv_id]
  have hf_diff : ∀ k : Fin d, DifferentiableAt ℝ E.f (σ k) := fun k ↦ by
    have hd1 := (Real.hasDerivAt_rpow_const (p := p) (Or.inl (hpos k).ne')).const_mul (1 / p)
    exact (hd1.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ schattenEnergy_f p hp y)).differentiableAt
  have hdf : deriv E.f (σ i) = σ i ^ (p - 1) := by
    have hd1 := (Real.hasDerivAt_rpow_const (p := p) (Or.inl (hpos i).ne')).const_mul (1 / p)
    have hd2 : HasDerivAt E.f (σ i ^ (p - 1)) (σ i) := by
      refine (hd1.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ schattenEnergy_f p hp y)).congr_deriv ?_
      field_simp [hp_pos.ne']
    exact hd2.deriv
  have hbase : chamberFlowRHS E N d β σ i = 0 ↔
      σ i ^ (p - 1) = β⁻¹ * ∑ j ∈ Finset.univ.erase i, rN N (σ i) (σ j) := by
    rw [chamberFlowRHS_eq_zero_iff_partial_eq_zero hN β hpos i,
      partial_freeEnergyChamber_eq hN β hpos (by rw [schattenEnergy_g]; exact differentiableAt_id)
        hf_diff i, hdg, hdf, one_mul, sub_eq_zero]
  refine ⟨hbase, fun hdist ↦ ?_⟩
  rw [hbase]
  have hsum : ∑ j ∈ Finset.univ.erase i, rN N (σ i) (σ j) =
      ∑ j ∈ Finset.univ.erase i, (σ i / (σ i ^ 2 - σ j ^ 2) -
        σ i ^ ((2 : ℝ) / N - 1) /
          ((N : ℝ) * (σ i ^ ((2 : ℝ) / N) - σ j ^ ((2 : ℝ) / N)))) :=
    Finset.sum_congr rfl fun j hj ↦ rN_of_ne N (hdist i j (Finset.mem_erase.mp hj).1.symm)
  rw [hsum]

/-- Mean-field kernel `K_N(x, y) = r_N(x, y)` (`\label{eq:mf-finiteN}`–`\label{eq:diag-limit}`):
`x / (x^2 - y^2) - x^{2/N - 1} / (N (x^{2/N} - y^{2/N}))` for `x ≠ y`, continuously extended by
`(2 x)⁻¹ (1 - 1 / N)` on `y = x`. -/
def meanFieldKernel (N : ℕ) (x y : ℝ) : ℝ := rN N x y

/-- Definitional expansion of `meanFieldKernel`. -/
theorem meanFieldKernel_def (N : ℕ) (x y : ℝ) : meanFieldKernel N x y = rN N x y := by rfl

/-- Off-diagonal formula for `meanFieldKernel` (`\label{eq:mf-finiteN}`). -/
theorem meanFieldKernel_of_ne (N : ℕ) {x y : ℝ} (hxy : x ≠ y) :
    meanFieldKernel N x y =
      x / (x ^ 2 - y ^ 2) -
        x ^ ((2 : ℝ) / N - 1) / ((N : ℝ) * (x ^ ((2 : ℝ) / N) - y ^ ((2 : ℝ) / N))) :=
  rN_of_ne N hxy

/-- Diagonal value `K_N(x, x) = (2 x)⁻¹ (1 - 1 / N)` (`\label{eq:diag-limit}`). -/
@[simp]
theorem meanFieldKernel_self (N : ℕ) (x : ℝ) :
    meanFieldKernel N x x = (2 * x)⁻¹ * (1 - ((N : ℝ))⁻¹) :=
  rN_self N x

/-- Diagonal limit `lim_{y → x} K_N(x, y) = (2 x)⁻¹ (1 - 1 / N)` (`\label{eq:diag-limit}`) for
`1 ≤ N` and `0 < x`. -/
theorem tendsto_meanFieldKernel_diag {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun y : ℝ ↦ meanFieldKernel N x y) (𝓝 x) (𝓝 ((2 * x)⁻¹ * (1 - ((N : ℝ))⁻¹))) :=
  tendsto_rN_diag hN hx

/-- Punctured off-diagonal limit of the explicit Vandermonde difference quotient in
`\label{eq:diag-limit}`. -/
theorem tendsto_meanFieldKernel_offDiag {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun y : ℝ ↦
      x / (x ^ 2 - y ^ 2) -
        x ^ ((2 : ℝ) / N - 1) / ((N : ℝ) * (x ^ ((2 : ℝ) / N) - y ^ ((2 : ℝ) / N))))
      (𝓝[≠] x) (𝓝 ((2 * x)⁻¹ * (1 - ((N : ℝ))⁻¹))) :=
  tendsto_rN_offDiag hN hx

/-- Scaling homogeneity `K_N(c x, c y) = c⁻¹ K_N(x, y)` for `c, x, y > 0`. -/
theorem meanFieldKernel_smul (N : ℕ) {c x y : ℝ} (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) :
    meanFieldKernel N (c * x) (c * y) = c⁻¹ * meanFieldKernel N x y := by
  rw [meanFieldKernel_def, meanFieldKernel_def]
  by_cases hxy : x = y
  · subst hxy
    rw [rN_self, rN_self]
    field_simp [hc.ne', hx.ne']
  · have hcx_ne : c * x ≠ c * y := fun h ↦ hxy (mul_left_cancel₀ hc.ne' h)
    rw [rN_of_ne N hcx_ne, rN_of_ne N hxy, Real.mul_rpow hc.le hx.le,
      Real.mul_rpow hc.le hx.le, Real.mul_rpow hc.le hy.le]
    have hcx_sq : (c * x) ^ 2 - (c * y) ^ 2 = c ^ 2 * (x ^ 2 - y ^ 2) := by ring
    have hpow_split : c ^ ((2 : ℝ) / N - 1) = c ^ ((2 : ℝ) / N) * c⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hc]; congr 1
    have hc_pow : c ^ ((2 : ℝ) / N) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
    have hsub_sq : x ^ 2 - y ^ 2 ≠ 0 := fun h ↦ hxy ((sq_eq_sq₀ hx.le hy.le).mp (sub_eq_zero.mp h))
    rw [hcx_sq, hpow_split]
    field_simp [hc.ne', hc_pow]

/-- Rescaled finite-`d` first-order condition connecting `\label{eq:FOC-finite-d}` to
`\label{eq:mf-finiteN}`: under `σ_i = ((d - 1) / (2 β))^{1/p} x_i` (`2 ≤ d`, `1 ≤ p`, `0 < β`),
`chamberFlowRHS (schattenEnergy p hp) N d β σ = 0` holds if and only if
`x_i^{p - 1} = 2 * ((d - 1)⁻¹ ∑_{j ≠ i} K_N(x_i, x_j))`. -/
theorem rescaled_finiteD_foc_iff {N d : ℕ} (hN : 1 ≤ N) (hd : 2 ≤ d) {p β : ℝ}
    (hp : 1 ≤ p) (hβ : 0 < β) {x : Fin d → ℝ} (hx : ∀ i, 0 < x i) :
    let scale := (((d : ℝ) - 1) / (2 * β)) ^ ((1 : ℝ) / p)
    let σ : Fin d → ℝ := fun i ↦ scale * x i
    (∀ i : Fin d, chamberFlowRHS (schattenEnergy p hp) N d β σ i = 0) ↔
      (∀ i : Fin d, x i ^ (p - 1) =
        2 * (((d : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase i, meanFieldKernel N (x i) (x j))) := by
  dsimp only
  have hp_pos : 0 < p := by linarith
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hc_pos : 0 < ((d : ℝ) - 1) / (2 * β) := div_pos (by linarith) (by positivity)
  set scale := (((d : ℝ) - 1) / (2 * β)) ^ ((1 : ℝ) / p)
  have hscale_pos : 0 < scale := Real.rpow_pos_of_pos hc_pos _
  have hσ_pos : ∀ i : Fin d, 0 < scale * x i := fun i ↦ mul_pos hscale_pos (hx i)
  have hscale_p : scale ^ p = ((d : ℝ) - 1) / (2 * β) := by
    rw [← Real.rpow_mul hc_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have hscale_p1 : scale ^ (p - 1) * scale = ((d : ℝ) - 1) / (2 * β) := by
    rw [← Real.rpow_add_one hscale_pos.ne', sub_add_cancel, hscale_p]
  have hscale_p1_ne : scale ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hscale_pos _).ne'
  refine forall_congr' fun i ↦ ?_
  rw [(finiteD_equilibrium_foc hN hp hσ_pos i).1]
  have hmul_sum : ∑ j ∈ Finset.univ.erase i, rN N (scale * x i) (scale * x j) =
      scale⁻¹ * ∑ j ∈ Finset.univ.erase i, meanFieldKernel N (x i) (x j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact meanFieldKernel_smul N hscale_pos (hx i) (hx j)
  rw [hmul_sum, Real.mul_rpow hscale_pos.le (hx i).le]
  constructor
  · intro h
    have hmul := congrArg (fun t ↦ t * scale) h
    have hL : scale ^ (p - 1) * x i ^ (p - 1) * scale =
        (((d : ℝ) - 1) / (2 * β)) * x i ^ (p - 1) := by
      calc scale ^ (p - 1) * x i ^ (p - 1) * scale
          = (scale ^ (p - 1) * scale) * x i ^ (p - 1) := by ring
        _ = (((d : ℝ) - 1) / (2 * β)) * x i ^ (p - 1) := by rw [hscale_p1]
    have hR : β⁻¹ * (scale⁻¹ * ∑ j ∈ Finset.univ.erase i, meanFieldKernel N (x i) (x j)) *
        scale = β⁻¹ * ∑ j ∈ Finset.univ.erase i, meanFieldKernel N (x i) (x j) := by
      field_simp [hscale_pos.ne']
    rw [hL, hR] at hmul
    have hd1_ne : (d : ℝ) - 1 ≠ 0 := by linarith
    have hdiv := congrArg (fun t ↦ ((2 * β) / ((d : ℝ) - 1)) * t) hmul
    calc x i ^ (p - 1)
        = (2 * β / ((d : ℝ) - 1)) * (((d : ℝ) - 1) / (2 * β) * x i ^ (p - 1)) := by
          field_simp [hβ.ne', hd1_ne]
      _ = (2 * β / ((d : ℝ) - 1)) *
            (β⁻¹ * ∑ j ∈ Finset.univ.erase i, meanFieldKernel N (x i) (x j)) := hdiv
      _ = 2 * (((d : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase i, meanFieldKernel N (x i) (x j)) := by
          field_simp [hβ.ne', hd1_ne]
  · intro h
    have hd1_ne : (d : ℝ) - 1 ≠ 0 := by linarith
    rw [h]
    have hinv : scale ^ (p - 1) * scale = ((d : ℝ) - 1) / (2 * β) := hscale_p1
    have hdiv : scale ^ (p - 1) = (((d : ℝ) - 1) / (2 * β)) * scale⁻¹ := by
      rw [← hinv, mul_inv_cancel_right₀ hscale_pos.ne']
    rw [hdiv]
    field_simp [hβ.ne', hd1_ne, hscale_pos.ne']

/-- Mean-field logarithmic kernel `log ((x^2 - y^2) / (x^{2/N} - y^{2/N}))`, represented smoothly
across the diagonal via `phiN N (x^{1/N}) (y^{1/N})`. -/
def meanFieldLogKernel (N : ℕ) (x y : ℝ) : ℝ :=
  Real.log (phiN N (x ^ ((1 : ℝ) / N)) (y ^ ((1 : ℝ) / N)))

/-- Definitional expansion of `meanFieldLogKernel`. -/
theorem meanFieldLogKernel_def (N : ℕ) (x y : ℝ) :
    meanFieldLogKernel N x y = Real.log (phiN N (x ^ ((1 : ℝ) / N)) (y ^ ((1 : ℝ) / N))) := by rfl

/-- Off-diagonal identification of `meanFieldLogKernel` with the integrand of `\label{eq:log-form}`
for `1 ≤ N` and `0 < x, y` with `x ≠ y`. -/
theorem meanFieldLogKernel_of_ne {N : ℕ} (hN : 1 ≤ N) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    meanFieldLogKernel N x y =
      Real.log ((x ^ 2 - y ^ 2) / (x ^ ((2 : ℝ) / N) - y ^ ((2 : ℝ) / N))) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set a := x ^ ((1 : ℝ) / N)
  set b := y ^ ((1 : ℝ) / N)
  have ha2 : a ^ 2 = x ^ ((2 : ℝ) / N) := by
    dsimp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; congr 1; ring
  have hb2 : b ^ 2 = y ^ ((2 : ℝ) / N) := by
    dsimp only [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]; congr 1; ring
  have ha2N : a ^ (2 * N) = x ^ 2 := by
    dsimp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    have hexp : (1 : ℝ) / (N : ℝ) * ((2 * N : ℕ) : ℝ) = (2 : ℕ) := by
      push_cast; field_simp [hN0]
    rw [hexp, Real.rpow_natCast]
  have hb2N : b ^ (2 * N) = y ^ 2 := by
    dsimp only [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
    have hexp : (1 : ℝ) / (N : ℝ) * ((2 * N : ℕ) : ℝ) = (2 : ℕ) := by
      push_cast; field_simp [hN0]
    rw [hexp, Real.rpow_natCast]
  have hab2 : a ^ 2 ≠ b ^ 2 := by
    rw [ha2, hb2]
    intro heq
    exact hxy ((Real.rpow_left_inj hx.le hy.le (div_ne_zero two_ne_zero hN0)).mp heq)
  rw [meanFieldLogKernel_def, phiN_eq_div N hab2, ha2, hb2, ha2N, hb2N]

/-- Diagonal value `meanFieldLogKernel N x x = log (N * x^{2 - 2/N})` for `1 ≤ N` and `0 < x`. -/
theorem meanFieldLogKernel_self {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : 0 < x) :
    meanFieldLogKernel N x x = Real.log ((N : ℝ) * x ^ (2 - (2 : ℝ) / N)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [meanFieldLogKernel_def, phiN_diag hN, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  congr 2
  have h2N : 2 ≤ 2 * N := by omega
  rw [Nat.cast_sub h2N]
  push_cast
  field_simp [hN0]

/-- Exact derivative connecting `\label{eq:log-form}` to `\label{eq:mf-finiteN}`:
`d/dx meanFieldLogKernel N x y = 2 * meanFieldKernel N x y` for all `1 ≤ N` and `0 < x, y`. -/
theorem hasDerivAt_meanFieldLogKernel {N : ℕ} (hN : 1 ≤ N) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ meanFieldLogKernel N t y) (2 * meanFieldKernel N x y) x := by
  have hroot : HasDerivAt (fun t : ℝ ↦ t ^ ((1 : ℝ) / N))
      ((1 : ℝ) / N * x ^ ((1 : ℝ) / N - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  set a := x ^ ((1 : ℝ) / N)
  set b := y ^ ((1 : ℝ) / N)
  have hphi : HasDerivAt (fun t : ℝ ↦ phiN N (t ^ ((1 : ℝ) / N)) b)
      (dPhiN1 N a b * ((1 : ℝ) / N * x ^ ((1 : ℝ) / N - 1))) x :=
    ((hasDerivAt_phiN_left N a b).comp x hroot).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hphipos : 0 < phiN N a b :=
    phiN_pos hN (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy _)
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (phiN N (t ^ ((1 : ℝ) / N)) b))
      ((dPhiN1 N a b * ((1 : ℝ) / N * x ^ ((1 : ℝ) / N - 1))) / phiN N a b) x :=
    hphi.log hphipos.ne'
  refine (hlog.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦
    (meanFieldLogKernel_def N t y).symm)).congr_deriv ?_
  rw [meanFieldKernel_def, rN_eq_dPhiN1 hN hx hy]
  ring

/-- Formal differentiation of empirical log-potential sums: for any finite weights `w` and positive
points `y : ι → ℝ`, the derivative of `∑ j ∈ s, w j * meanFieldLogKernel N x (y j)` in `x` equals
`2 * ∑ j ∈ s, w j * meanFieldKernel N x (y j)`. -/
theorem hasDerivAt_sum_meanFieldLogKernel {ι : Type*} {N : ℕ} (hN : 1 ≤ N)
    (s : Finset ι) (w y : ι → ℝ) (hy : ∀ j ∈ s, 0 < y j) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ ∑ j ∈ s, w j * meanFieldLogKernel N t (y j))
      (2 * ∑ j ∈ s, w j * meanFieldKernel N x (y j)) x := by
  have hterm : ∀ j ∈ s,
      HasDerivAt (fun t : ℝ ↦ w j * meanFieldLogKernel N t (y j))
        (w j * (2 * meanFieldKernel N x (y j))) x := fun j hj ↦
    (hasDerivAt_meanFieldLogKernel hN hx (hy j hj)).const_mul (w j)
  refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Logarithmic form of the mean-field equilibrium equation (`\label{eq:log-form}`):
for `1 ≤ N` and `0 < p`, `μ` is a probability measure supported on `(0, ∞)` whose kernel is
`μ`-integrable on `(0, ∞)` and satisfies
`x^p / p = λ + ∫_{y > 0} log((x^2 - y^2) / (x^{2/N} - y^{2/N})) μ(dy)` (`μ`-a.e.). -/
def IsMeanFieldLogSolution (N : ℕ) (p lam : ℝ) (μ : Measure ℝ) : Prop :=
  1 ≤ N ∧ 0 < p ∧ IsProbabilityMeasure μ ∧
    (∀ᵐ x ∂μ, 0 < x) ∧
    (∀ᵐ x ∂μ, IntegrableOn (meanFieldLogKernel N x) (Set.Ioi (0 : ℝ)) μ) ∧
    (∀ᵐ x ∂μ, x ^ p / p = lam + ∫ y in Set.Ioi (0 : ℝ), meanFieldLogKernel N x y ∂μ)

/-- Definitional expansion of `IsMeanFieldLogSolution`. -/
theorem isMeanFieldLogSolution_def (N : ℕ) (p lam : ℝ) (μ : Measure ℝ) :
    IsMeanFieldLogSolution N p lam μ ↔
      1 ≤ N ∧ 0 < p ∧ IsProbabilityMeasure μ ∧
        (∀ᵐ x ∂μ, 0 < x) ∧
        (∀ᵐ x ∂μ, IntegrableOn (meanFieldLogKernel N x) (Set.Ioi (0 : ℝ)) μ) ∧
        (∀ᵐ x ∂μ, x ^ p / p = lam + ∫ y in Set.Ioi (0 : ℝ), meanFieldLogKernel N x y ∂μ) := by
  rfl

/-- Kernel form of the mean-field equilibrium equation (`\label{eq:mf-finiteN}`):
for `1 ≤ N` and `0 < p`, `μ` is a probability measure supported on `(0, ∞)` whose kernel is
`μ`-integrable on `(0, ∞)` and satisfies `x^{p - 1} = 2 ∫_{y > 0} K_N(x, y) μ(dy)` (`μ`-a.e.). -/
def IsMeanFieldKernelSolution (N : ℕ) (p : ℝ) (μ : Measure ℝ) : Prop :=
  1 ≤ N ∧ 0 < p ∧ IsProbabilityMeasure μ ∧
    (∀ᵐ x ∂μ, 0 < x) ∧
    (∀ᵐ x ∂μ, IntegrableOn (meanFieldKernel N x) (Set.Ioi (0 : ℝ)) μ) ∧
    (∀ᵐ x ∂μ, x ^ (p - 1) = 2 * ∫ y in Set.Ioi (0 : ℝ), meanFieldKernel N x y ∂μ)

/-- Definitional expansion of `IsMeanFieldKernelSolution`. -/
theorem isMeanFieldKernelSolution_def (N : ℕ) (p : ℝ) (μ : Measure ℝ) :
    IsMeanFieldKernelSolution N p μ ↔
      1 ≤ N ∧ 0 < p ∧ IsProbabilityMeasure μ ∧
        (∀ᵐ x ∂μ, 0 < x) ∧
        (∀ᵐ x ∂μ, IntegrableOn (meanFieldKernel N x) (Set.Ioi (0 : ℝ)) μ) ∧
        (∀ᵐ x ∂μ, x ^ (p - 1) = 2 * ∫ y in Set.Ioi (0 : ℝ), meanFieldKernel N x y ∂μ) := by
  rfl

/-- Conjectured Dirac collapse point `x_⋆ = (1 - 1 / N)^{1 / p}` in Subsection 8.3. -/
def meanFieldDiracPoint (N : ℕ) (p : ℝ) : ℝ :=
  (1 - 1 / (N : ℝ)) ^ ((1 : ℝ) / p)

/-- Definitional expansion of `meanFieldDiracPoint`. -/
theorem meanFieldDiracPoint_def (N : ℕ) (p : ℝ) :
    meanFieldDiracPoint N p = (1 - 1 / (N : ℝ)) ^ ((1 : ℝ) / p) := by rfl

/-- Positivity `0 < meanFieldDiracPoint N p` for `2 ≤ N`. -/
theorem meanFieldDiracPoint_pos {N : ℕ} (hN : 2 ≤ N) (p : ℝ) : 0 < meanFieldDiracPoint N p := by
  have hN_cast : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : 0 < 1 - 1 / (N : ℝ) := by
    linarith [(div_lt_one (by linarith : (0 : ℝ) < N)).mpr (by linarith : (1 : ℝ) < N)]
  exact Real.rpow_pos_of_pos h1 _

/-- Exact rescaling relation `schattenEquilibriumSigma N d p β / ((d - 1)/(2 β))^{1/p} = x_⋆`. -/
theorem rescaled_equilibrium_eq_meanFieldDiracPoint {N d : ℕ} (hN : 2 ≤ N) (hd : 2 ≤ d)
    {p β : ℝ} (hβ : 0 < β) :
    schattenEquilibriumSigma N d p β / (((d : ℝ) - 1) / (2 * β)) ^ ((1 : ℝ) / p) =
      meanFieldDiracPoint N p := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hc_pos : 0 < ((d : ℝ) - 1) / (2 * β) := div_pos (by linarith) (by positivity)
  have hN_cast : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : 0 < 1 - 1 / (N : ℝ) := by
    linarith [(div_lt_one (by linarith : (0 : ℝ) < N)).mpr (by linarith : (1 : ℝ) < N)]
  rw [schattenEquilibriumSigma_def, meanFieldDiracPoint_def,
    show ((d : ℝ) - 1) / (2 * β) * (1 - 1 / (N : ℝ)) =
      (((d : ℝ) - 1) / (2 * β)) * (1 - 1 / (N : ℝ)) from rfl,
    Real.mul_rpow hc_pos.le hN1.le]
  have hden : (((d : ℝ) - 1) / (2 * β)) ^ ((1 : ℝ) / p) ≠ 0 :=
    (Real.rpow_pos_of_pos hc_pos _).ne'
  field_simp [hden]

/-- Characterization of Dirac solutions to the mean-field kernel equation `\label{eq:mf-finiteN}`
(`2 ≤ N`, `0 < p`): `Measure.dirac a` solves `IsMeanFieldKernelSolution N p` if and only if
`a = meanFieldDiracPoint N p`. -/
theorem dirac_solves_meanFieldKernelEq_iff {N : ℕ} (hN : 2 ≤ N) {p : ℝ} (hp : 0 < p) (a : ℝ) :
    IsMeanFieldKernelSolution N p (Measure.dirac a) ↔ a = meanFieldDiracPoint N p := by
  have hN_cast : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : 0 < 1 - 1 / (N : ℝ) := by
    linarith [(div_lt_one (by linarith : (0 : ℝ) < N)).mpr (by linarith : (1 : ℝ) < N)]
  rw [isMeanFieldKernelSolution_def, ae_dirac_eq]
  simp only [Filter.eventually_pure, setIntegral_dirac]
  constructor
  · rintro ⟨_, _, _, ha_pos, _, heq⟩
    have ha_mem : a ∈ Set.Ioi (0 : ℝ) := ha_pos
    simp only [ha_mem, ↓reduceIte, meanFieldKernel_self] at heq
    have hp_eq : a ^ p = 1 - ((N : ℝ))⁻¹ := by
      have hmul := congrArg (fun t ↦ t * a) heq
      have hL : a ^ (p - 1) * a = a ^ p := by
        rw [← Real.rpow_add_one ha_pos.ne', sub_add_cancel]
      have hR : 2 * ((2 * a)⁻¹ * (1 - ((N : ℝ))⁻¹)) * a = 1 - ((N : ℝ))⁻¹ := by
        field_simp [ha_pos.ne']
      rwa [hL, hR] at hmul
    rw [meanFieldDiracPoint_def]
    simp only [one_div]
    calc
      a = (a ^ p) ^ p⁻¹ := by rw [← Real.rpow_mul ha_pos.le, mul_inv_cancel₀ hp.ne', Real.rpow_one]
      _ = (1 - ((N : ℝ))⁻¹) ^ p⁻¹ := by rw [hp_eq]
  · rintro rfl
    have hx_pos := meanFieldDiracPoint_pos hN p
    have hx_mem : meanFieldDiracPoint N p ∈ Set.Ioi (0 : ℝ) := hx_pos
    refine ⟨by omega, hp, inferInstance, hx_pos,
      (MeasureTheory.integrable_dirac eNorm_lt_top).integrableOn, ?_⟩
    simp only [hx_mem, ↓reduceIte, meanFieldKernel_self]
    have hx_p : meanFieldDiracPoint N p ^ p = 1 - ((N : ℝ))⁻¹ := by
      rw [meanFieldDiracPoint_def, ← Real.rpow_mul hN1.le, one_div_mul_cancel hp.ne',
        Real.rpow_one, one_div]
    have hmul : meanFieldDiracPoint N p ^ (p - 1) * meanFieldDiracPoint N p =
        1 - ((N : ℝ))⁻¹ := by
      rw [← Real.rpow_add_one hx_pos.ne', sub_add_cancel, hx_p]
    have hdiv : meanFieldDiracPoint N p ^ (p - 1) =
        (1 - ((N : ℝ))⁻¹) / meanFieldDiracPoint N p :=
      (eq_div_iff hx_pos.ne').mpr hmul
    rw [hdiv]
    field_simp [hx_pos.ne']

/-- The Dirac measure at `x_⋆ = meanFieldDiracPoint N p` also solves the logarithmic mean-field
equation `\label{eq:log-form}` with `λ = x_⋆^p / p - log (N x_⋆^{2 - 2/N})`. -/
theorem dirac_solves_meanFieldLogEq {N : ℕ} (hN : 2 ≤ N) {p : ℝ} (hp : 0 < p) :
    let xStar := meanFieldDiracPoint N p
    let lam := (1 - 1 / (N : ℝ)) / p - Real.log ((N : ℝ) * xStar ^ (2 - (2 : ℝ) / N))
    IsMeanFieldLogSolution N p lam (Measure.dirac xStar) := by
  dsimp only
  have hN_cast : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : 0 < 1 - 1 / (N : ℝ) := by
    linarith [(div_lt_one (by linarith : (0 : ℝ) < N)).mpr (by linarith : (1 : ℝ) < N)]
  set xStar := meanFieldDiracPoint N p
  have hx_pos : 0 < xStar := meanFieldDiracPoint_pos hN p
  have hx_mem : xStar ∈ Set.Ioi (0 : ℝ) := hx_pos
  have hx_p : xStar ^ p = 1 - 1 / (N : ℝ) := by
    rw [show xStar = (1 - 1 / (N : ℝ)) ^ ((1 : ℝ) / p) from rfl,
      ← Real.rpow_mul hN1.le, one_div_mul_cancel hp.ne', Real.rpow_one]
  rw [isMeanFieldLogSolution_def, ae_dirac_eq]
  simp only [Filter.eventually_pure, setIntegral_dirac, hx_mem, ↓reduceIte]
  refine ⟨by omega, hp, inferInstance, hx_pos,
    (MeasureTheory.integrable_dirac eNorm_lt_top).integrableOn, ?_⟩
  rw [hx_p, meanFieldLogKernel_self (by omega : 1 ≤ N) hx_pos]
  ring

end Papers.arxiv_2512_06137
