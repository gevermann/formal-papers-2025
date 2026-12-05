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

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2512_06137.LocalRates

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Infinite-Depth Hessian Smoothness and Strict Euclidean Concavity

Smooth/real-analytic continuation of the infinite-depth Hessian kernels `p_∞` and `q_∞`,
unrestricted second Fréchet differentiability of `S_∞`, `2 × 2` block decomposition, and strict
Euclidean concavity of `S_∞` on `svChamber d` for all `2 ≤ d` without any `(2, 2)` exception
(`arXiv:2512.06137v1`, Remark 1.4 and Sections 3–4 infinite-depth counterparts).

## Main declarations

* `Papers.«arxiv-2512.06137».analyticOnNhd_pInf`,
  `Papers.«arxiv-2512.06137».analyticOnNhd_qInf`,
  `Papers.«arxiv-2512.06137».hasFDerivAt_rInf`: real-analyticity of `pInf` and `qInf` on
  `(0, ∞) × (0, ∞)` and unrestricted joint Fréchet differentiability of `rInf`.
* `Papers.«arxiv-2512.06137».entropyInfEuclideanHessian`,
  `Papers.«arxiv-2512.06137».hasFDerivAt_fderiv_dlnEntropyInfChamber`,
  `Papers.«arxiv-2512.06137».continuousOn_entropyInfEuclideanHessian_svChamber`,
  `Papers.«arxiv-2512.06137».hessianBlockInf`,
  `Papers.«arxiv-2512.06137».entropyInfEuclideanHessian_eq_sum_blocks`: unrestricted Euclidean
  Hessian of `S_∞`, continuous extension across repeated singular values, and `2 × 2` block
  decomposition.
* `Papers.«arxiv-2512.06137».pInf_neg`, `Papers.«arxiv-2512.06137».qInf_neg`,
  `Papers.«arxiv-2512.06137».det_hessianBlockInf_pos`,
  `Papers.«arxiv-2512.06137».posDef_neg_entropyInfEuclideanHessian`,
  `Papers.«arxiv-2512.06137».concaveOn_dlnEntropyInfChamber`,
  `Papers.«arxiv-2512.06137».strictConcaveOn_dlnEntropyInfChamber`: strict negative definiteness of
  `2 × 2` blocks and strict Euclidean concavity of `S_∞` on `svChamber d` for all `2 ≤ d`.

## Source correspondence

* Remark 1.4 (`chen_kotwal_menon-v2.tex`, lines 296–309) applied to:
  - Theorem 1.8 (`\label{thm:analyticity}`), Sections 3–4 (`\label{eq:gradSinf-sigma}`,
    `\label{eq:HessSInf-sigma}`): `analyticOnNhd_pInf`, `analyticOnNhd_qInf`,
    `hasFDerivAt_fderiv_dlnEntropyInfChamber`, `continuousOn_entropyInfEuclideanHessian_svChamber`.
  - Theorem 1.9 (`\label{thm:concavity-gap}`), Section 4: `det_hessianBlockInf_pos`,
    `posDef_neg_entropyInfEuclideanHessian`, `strictConcaveOn_dlnEntropyInfChamber` (holds
    unconditionally for all `2 ≤ d`, without the finite-depth `(2, 2)` exception).

## Formalization notes

None in this module (infinite-depth equilibria/local rates appear in `InfiniteDepthEquilibria.lean`,
and the Remark 1.4 counterexample to `thm:concavity-gap2` is proved in
`InfiniteDepthGeometry.lean`).
-/

public section
noncomputable section

namespace Papers.arxiv_2512_06137

open Filter Matrix Topology
open scoped BigOperators ContDiff

/-! ### 1. Real-Analyticity of `pInf` and `qInf` and Unrestricted `HasFDerivAt rInf` -/

private lemma pInf_eq_fderiv_rInf {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    pInf a b = fderiv ℝ (fun p : ℝ × ℝ ↦ rInf p.1 p.2) (a, b) (0, 1) := by
  by_cases hab : a = b
  · subst hab
    have hcont : ContinuousAt (fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ rInf q.1 q.2) p)
        (a, a) :=
      (analyticOnNhd_rInf (a, a) ⟨ha, ha⟩).fderiv.continuousAt
    let seq : ℕ → ℝ := fun n ↦ a + 1 / ((n : ℝ) + 1)
    have hseq_lim : Tendsto seq atTop (𝓝 a) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [seq] using (tendsto_const_nhds (x := a)).add h0
    have hpair_lim : Tendsto (fun n ↦ (a, seq n)) atTop (𝓝 (a, a)) :=
      tendsto_const_nhds.prodMk_nhds hseq_lim
    have hLHS : Tendsto (fun n ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ rInf q.1 q.2) (a, seq n) (0, 1))
        atTop (𝓝 (fderiv ℝ (fun q : ℝ × ℝ ↦ rInf q.1 q.2) (a, a) (0, 1))) :=
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.continuousAt.comp
        hcont).tendsto.comp hpair_lim
    have hRHS : Tendsto (fun n ↦ pInf a (seq n)) atTop (𝓝 (pInf a a)) := by
      rw [pInf_self]
      exact (tendsto_pInf_diag ha).comp hseq_lim
    have heq : ∀ n : ℕ, fderiv ℝ (fun q : ℝ × ℝ ↦ rInf q.1 q.2) (a, seq n) (0, 1) =
        pInf a (seq n) := fun n ↦ by
      have hbn_pos : 0 < seq n := by dsimp [seq]; positivity
      have hne : a ≠ seq n := by
        dsimp [seq]
        have hpos1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      rw [(hasFDerivAt_rInf_of_ne ha hbn_pos hne).fderiv]
      simp
    exact (tendsto_nhds_unique (hLHS.congr heq) hRHS).symm
  · rw [(hasFDerivAt_rInf_of_ne ha hb hab).fderiv]
    simp

private lemma qInf_eq_fderiv_rInf {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    qInf a b = fderiv ℝ (fun p : ℝ × ℝ ↦ rInf p.1 p.2) (a, b) (1, 0) := by
  by_cases hab : a = b
  · subst hab
    have hcont : ContinuousAt (fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ rInf q.1 q.2) p)
        (a, a) :=
      (analyticOnNhd_rInf (a, a) ⟨ha, ha⟩).fderiv.continuousAt
    let seq : ℕ → ℝ := fun n ↦ a + 1 / ((n : ℝ) + 1)
    have hseq_lim : Tendsto seq atTop (𝓝 a) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [seq] using (tendsto_const_nhds (x := a)).add h0
    have hpair_lim : Tendsto (fun n ↦ (a, seq n)) atTop (𝓝 (a, a)) :=
      tendsto_const_nhds.prodMk_nhds hseq_lim
    have hLHS : Tendsto (fun n ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ rInf q.1 q.2) (a, seq n) (1, 0))
        atTop (𝓝 (fderiv ℝ (fun q : ℝ × ℝ ↦ rInf q.1 q.2) (a, a) (1, 0))) :=
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.continuousAt.comp
        hcont).tendsto.comp hpair_lim
    have hRHS : Tendsto (fun n ↦ qInf a (seq n)) atTop (𝓝 (qInf a a)) := by
      rw [qInf_self]
      exact (tendsto_qInf_diag ha).comp hseq_lim
    have heq : ∀ n : ℕ, fderiv ℝ (fun q : ℝ × ℝ ↦ rInf q.1 q.2) (a, seq n) (1, 0) =
        qInf a (seq n) := fun n ↦ by
      have hbn_pos : 0 < seq n := by dsimp [seq]; positivity
      have hne : a ≠ seq n := by
        dsimp [seq]
        have hpos1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      rw [(hasFDerivAt_rInf_of_ne ha hbn_pos hne).fderiv]
      simp
    exact (tendsto_nhds_unique (hLHS.congr heq) hRHS).symm
  · rw [(hasFDerivAt_rInf_of_ne ha hb hab).fderiv]
    simp

/-- Real-analyticity (`AnalyticOnNhd`) of `(a, b) ↦ pInf a b` on `(0, ∞) × (0, ∞)` across
coincidences `a = b`. -/
theorem analyticOnNhd_pInf :
    AnalyticOnNhd ℝ (fun p : ℝ × ℝ ↦ pInf p.1 p.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  intro ⟨a, b⟩ ⟨ha, hb⟩
  have hana : AnalyticAt ℝ
      (fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ rInf q.1 q.2) p (0, 1)) (a, b) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).analyticAt
      (fderiv ℝ (fun q : ℝ × ℝ ↦ rInf q.1 q.2) (a, b))).comp
      (analyticOnNhd_rInf (a, b) ⟨ha, hb⟩).fderiv
  have hnhd : Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) ∈ 𝓝 (a, b) :=
    (isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨ha, hb⟩
  exact hana.congr (Filter.eventually_of_mem hnhd fun p hp ↦ (pInf_eq_fderiv_rInf hp.1 hp.2).symm)

/-- Real-analyticity (`AnalyticOnNhd`) of `(a, b) ↦ qInf a b` on `(0, ∞) × (0, ∞)` across
coincidences `a = b`. -/
theorem analyticOnNhd_qInf :
    AnalyticOnNhd ℝ (fun p : ℝ × ℝ ↦ qInf p.1 p.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  intro ⟨a, b⟩ ⟨ha, hb⟩
  have hana : AnalyticAt ℝ
      (fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ rInf q.1 q.2) p (1, 0)) (a, b) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).analyticAt
      (fderiv ℝ (fun q : ℝ × ℝ ↦ rInf q.1 q.2) (a, b))).comp
      (analyticOnNhd_rInf (a, b) ⟨ha, hb⟩).fderiv
  have hnhd : Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) ∈ 𝓝 (a, b) :=
    (isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨ha, hb⟩
  exact hana.congr (Filter.eventually_of_mem hnhd fun p hp ↦ (qInf_eq_fderiv_rInf hp.1 hp.2).symm)

/-- Smoothness (`C^∞`) of `(a, b) ↦ pInf a b` on `(0, ∞) × (0, ∞)`. -/
theorem contDiffOn_pInf {k : ℕ∞ω} :
    ContDiffOn ℝ k (fun p : ℝ × ℝ ↦ pInf p.1 p.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
  analyticOnNhd_pInf.contDiffOn (isOpen_Ioi.prod isOpen_Ioi).uniqueDiffOn

/-- Continuity of `(a, b) ↦ pInf a b` on `(0, ∞) × (0, ∞)`. -/
theorem continuousOn_pInf :
    ContinuousOn (fun p : ℝ × ℝ ↦ pInf p.1 p.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
  (contDiffOn_pInf (k := 0)).continuousOn

/-- Smoothness (`C^∞`) of `(a, b) ↦ qInf a b` on `(0, ∞) × (0, ∞)`. -/
theorem contDiffOn_qInf {k : ℕ∞ω} :
    ContDiffOn ℝ k (fun p : ℝ × ℝ ↦ qInf p.1 p.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
  analyticOnNhd_qInf.contDiffOn (isOpen_Ioi.prod isOpen_Ioi).uniqueDiffOn

/-- Continuity of `(a, b) ↦ qInf a b` on `(0, ∞) × (0, ∞)`. -/
theorem continuousOn_qInf :
    ContinuousOn (fun p : ℝ × ℝ ↦ qInf p.1 p.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
  (contDiffOn_qInf (k := 0)).continuousOn

/-- Unrestricted joint Fréchet derivative of `(a, b) ↦ rInf a b` on `(0, ∞) × (0, ∞)`. -/
theorem hasFDerivAt_rInf {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ rInf p.1 p.2)
      (qInf a b • ContinuousLinearMap.fst ℝ ℝ ℝ +
        pInf a b • ContinuousLinearMap.snd ℝ ℝ ℝ) (a, b) := by
  have hd := (analyticOnNhd_rInf (a, b) ⟨ha, hb⟩).differentiableAt.hasFDerivAt
  refine hd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← qInf_eq_fderiv_rInf ha hb, ← pInf_eq_fderiv_rInf ha hb]
  simp [mul_comm]

/-! ### 2. Unrestricted Euclidean Hessian of `S_∞` and `2 × 2` Block Decomposition -/

/-- Coordinate Euclidean Hessian matrix `∇²_σ S_∞(σ)` of `dlnEntropyInfChamber d`. -/
def entropyInfEuclideanHessian (d : ℕ) (σ : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fderiv ℝ (dlnEntropyInfChamber d)) σ (Pi.single i 1) (Pi.single j 1)

/-- Definitional expansion of `entropyInfEuclideanHessian`. -/
theorem entropyInfEuclideanHessian_def (d : ℕ) (σ : Fin d → ℝ) :
    entropyInfEuclideanHessian d σ = Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ (dlnEntropyInfChamber d)) σ (Pi.single i 1) (Pi.single j 1) := by rfl

/-- Coordinate `(i, j)` entry of `entropyInfEuclideanHessian`. -/
@[simp]
theorem entropyInfEuclideanHessian_apply (d : ℕ) (σ : Fin d → ℝ) (i j : Fin d) :
    entropyInfEuclideanHessian d σ i j =
      fderiv ℝ (fderiv ℝ (dlnEntropyInfChamber d)) σ (Pi.single i 1) (Pi.single j 1) := by rfl

private lemma hasFDerivAt_sum_erase_proj_inf {d : ℕ}
    {g : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {U : Set (Fin d → ℝ)} {σ : Fin d → ℝ}
    (hU : U ∈ 𝓝 σ) (Q P : ℝ → ℝ → ℝ)
    (hg : ∀ τ ∈ U, g τ = ∑ j : Fin d, ∑ k ∈ Finset.univ.erase j,
      (rInf (τ j) (τ k)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j)
    (hK : ∀ j : Fin d, ∀ k ∈ Finset.univ.erase j,
      HasFDerivAt (fun p : ℝ × ℝ ↦ rInf p.1 p.2)
        (Q (σ j) (σ k) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          P (σ j) (σ k) • ContinuousLinearMap.snd ℝ ℝ ℝ) (σ j, σ k)) :
    HasFDerivAt g
      (∑ j : Fin d, ∑ k ∈ Finset.univ.erase j,
        ContinuousLinearMap.smulRight
          (Q (σ j) (σ k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j +
            P (σ j) (σ k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j)) σ := by
  have hterm : ∀ j : Fin d, ∀ k ∈ Finset.univ.erase j,
      HasFDerivAt (fun τ : Fin d → ℝ ↦
        (rInf (τ j) (τ k)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j)
        (ContinuousLinearMap.smulRight
          (Q (σ j) (σ k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j +
            P (σ j) (σ k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j)) σ := fun j k hk ↦ by
    have hpair :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).hasFDerivAt (x := σ)).prodMk
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k).hasFDerivAt (x := σ))
    refine (((hK j k hk).comp σ hpair).smul_const
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j)).congr_fderiv ?_
    ext x y
    simp [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  exact (HasFDerivAt.fun_sum fun j _ ↦
    HasFDerivAt.fun_sum fun k hk ↦ hterm j k hk).congr_of_eventuallyEq
      (Filter.eventually_of_mem hU fun τ hτ ↦ hg τ hτ)

private lemma sum_erase_smulRight_diag_inf {d : ℕ} (Q P : ℝ → ℝ → ℝ) (σ : Fin d → ℝ) (i : Fin d) :
    (∑ j : Fin d, ∑ k ∈ Finset.univ.erase j,
      ContinuousLinearMap.smulRight
        (Q (σ j) (σ k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j +
          P (σ j) (σ k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j))
      (Pi.single i 1) (Pi.single i 1) = ∑ k ∈ Finset.univ.erase i, Q (σ i) (σ k) := by
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, add_apply, smul_apply,
    ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte, mul_one]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1]
  · intro j _ hji; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hji]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma sum_erase_smulRight_offDiag_inf {d : ℕ} (Q P : ℝ → ℝ → ℝ) (σ : Fin d → ℝ)
    {i j : Fin d} (hij : i ≠ j) (hsymm : P (σ j) (σ i) = P (σ i) (σ j)) :
    (∑ m : Fin d, ∑ k ∈ Finset.univ.erase m,
      ContinuousLinearMap.smulRight
        (Q (σ m) (σ k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) m +
          P (σ m) (σ k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) m))
      (Pi.single i 1) (Pi.single j 1) = P (σ i) (σ j) := by
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, add_apply, smul_apply,
    ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single i]
    · simp [hij.symm, hsymm]
    · intro k _ hki; simp [hij.symm, hki]
    · intro hi; exact False.elim (hi (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩))
  · intro m _ hmj; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hmj]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Unrestricted second Fréchet derivative of `dlnEntropyInfChamber d` at any `σ` with
`∀ i, 0 < σ i` (across both distinct and repeated singular values). -/
theorem hasFDerivAt_fderiv_dlnEntropyInfChamber {d : ℕ} {σ : Fin d → ℝ} (hpos : ∀ i, 0 < σ i) :
    HasFDerivAt (fderiv ℝ (dlnEntropyInfChamber d))
      (∑ j : Fin d, ∑ k ∈ Finset.univ.erase j,
        ContinuousLinearMap.smulRight
          (qInf (σ j) (σ k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j +
            pInf (σ j) (σ k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j)) σ := by
  have hopen : IsOpen {τ : Fin d → ℝ | ∀ i, 0 < τ i} := by
    rw [show {τ : Fin d → ℝ | ∀ i, 0 < τ i} = ⋂ i : Fin d, {τ : Fin d → ℝ | 0 < τ i} by ext; simp]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)
  refine hasFDerivAt_sum_erase_proj_inf (hopen.mem_nhds hpos) qInf pInf (fun τ hτ ↦ ?_)
    (fun j k _ ↦ hasFDerivAt_rInf (hpos j) (hpos k))
  rw [(hasFDerivAt_dlnEntropyInfChamber hτ).fderiv]; simp only [Finset.sum_smul]

/-- Unrestricted diagonal second derivative `(∇²_σ S_∞(σ))_{ii} = ∑_{k ≠ i} q_∞(σ_i, σ_k)`. -/
theorem entropyInfEuclideanHessian_apply_diag {d : ℕ} {σ : Fin d → ℝ} (hpos : ∀ i, 0 < σ i)
    (i : Fin d) :
    entropyInfEuclideanHessian d σ i i = ∑ k ∈ Finset.univ.erase i, qInf (σ i) (σ k) := by
  rw [entropyInfEuclideanHessian_apply, (hasFDerivAt_fderiv_dlnEntropyInfChamber hpos).fderiv]
  exact sum_erase_smulRight_diag_inf qInf pInf σ i

/-- Unrestricted off-diagonal second derivative `(∇²_σ S_∞(σ))_{ij} = p_∞(σ_i, σ_j)` (`i ≠ j`). -/
theorem entropyInfEuclideanHessian_apply_offDiag {d : ℕ} {σ : Fin d → ℝ} (hpos : ∀ i, 0 < σ i)
    {i j : Fin d} (hij : i ≠ j) :
    entropyInfEuclideanHessian d σ i j = pInf (σ i) (σ j) := by
  rw [entropyInfEuclideanHessian_apply, (hasFDerivAt_fderiv_dlnEntropyInfChamber hpos).fderiv]
  exact sum_erase_smulRight_offDiag_inf qInf pInf σ hij (pInf_symm (hpos j) (hpos i))

/-- Symmetry (`IsHermitian` over `ℝ`) of `entropyInfEuclideanHessian d σ`. -/
theorem isHermitian_entropyInfEuclideanHessian {d : ℕ} {σ : Fin d → ℝ} (hpos : ∀ i, 0 < σ i) :
    (entropyInfEuclideanHessian d σ).IsHermitian := by
  ext i j; rw [Matrix.conjTranspose_apply, star_trivial]
  by_cases hij : j = i
  · subst hij; rfl
  · rw [entropyInfEuclideanHessian_apply_offDiag hpos hij,
      entropyInfEuclideanHessian_apply_offDiag hpos (Ne.symm hij), pInf_symm (hpos j) (hpos i)]

/-- Bilinear second Fréchet derivative of `dlnEntropyInfChamber d` as quadratic form of
`entropyInfEuclideanHessian d σ`. -/
theorem fderiv_fderiv_dlnEntropyInfChamber_apply (d : ℕ) (σ u v : Fin d → ℝ) :
    fderiv ℝ (fderiv ℝ (dlnEntropyInfChamber d)) σ u v =
      ∑ i : Fin d, ∑ j : Fin d, entropyInfEuclideanHessian d σ i j * u i * v j := by
  have hu : u = ∑ i : Fin d, u i • Pi.single i (1 : ℝ) := by ext k; simp [Pi.single_apply]
  have hv : v = ∑ j : Fin d, v j • Pi.single j (1 : ℝ) := by ext k; simp [Pi.single_apply]
  conv_lhs => rw [hu]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, entropyInfEuclideanHessian_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Isotropic diagonal entry `(∇²_σ S_∞(vecDiag d s))_{ii} = (d - 1) * (-(1 / (3 s^2)))`. -/
theorem entropyInfEuclideanHessian_vecDiag_diag {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s)
    (i : Fin d) :
    entropyInfEuclideanHessian d (vecDiag d s) i i = ((d : ℝ) - 1) * -(1 / (3 * s ^ 2)) := by
  rw [entropyInfEuclideanHessian_apply_diag (fun _ ↦ by simpa using hs) i]
  simp [Finset.card_erase_of_mem (Finset.mem_univ i), Nat.cast_sub hd]

/-- Isotropic off-diagonal entry `(∇²_σ S_∞(vecDiag d s))_{ij} = -(1 / (6 s^2))` (`i ≠ j`). -/
theorem entropyInfEuclideanHessian_vecDiag_offDiag {d : ℕ} {s : ℝ} (hs : 0 < s)
    {i j : Fin d} (hij : i ≠ j) :
    entropyInfEuclideanHessian d (vecDiag d s) i j = -(1 / (6 * s ^ 2)) := by
  rw [entropyInfEuclideanHessian_apply_offDiag (fun _ ↦ by simpa using hs) hij]; simp

private lemma continuousOn_sum_finset_inf {α X : Type*} [TopologicalSpace X]
    (s : Finset α) {f : α → X → ℝ} {U : Set X} (hf : ∀ a ∈ s, ContinuousOn (f a) U) :
    ContinuousOn (fun x ↦ ∑ a ∈ s, f a x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Continuity of `entropyInfEuclideanHessian d` on `{σ | ∀ i, 0 < σ i}`. -/
theorem continuousOn_entropyInfEuclideanHessian (d : ℕ) :
    ContinuousOn (entropyInfEuclideanHessian d) {σ : Fin d → ℝ | ∀ i, 0 < σ i} := by
  let U : Set (Fin d → ℝ) := {σ | ∀ m, 0 < σ m}
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  by_cases hij : i = j
  · subst hij
    have hcont : ContinuousOn (fun σ : Fin d → ℝ ↦ ∑ k ∈ Finset.univ.erase i, qInf (σ i) (σ k))
        U :=
      continuousOn_sum_finset_inf (Finset.univ.erase i) fun k _ ↦
        continuousOn_qInf.comp (s := U)
          ((continuous_apply i).continuousOn.prodMk (continuous_apply k).continuousOn)
          fun _ hσ ↦ ⟨hσ i, hσ k⟩
    exact hcont.congr fun _ hσ ↦ entropyInfEuclideanHessian_apply_diag hσ i
  · have hcont : ContinuousOn (fun σ : Fin d → ℝ ↦ pInf (σ i) (σ j)) U :=
      continuousOn_pInf.comp (s := U)
        ((continuous_apply i).continuousOn.prodMk (continuous_apply j).continuousOn)
        fun _ hσ ↦ ⟨hσ i, hσ j⟩
    exact hcont.congr fun _ hσ ↦ entropyInfEuclideanHessian_apply_offDiag hσ hij

/-- Continuity of `entropyInfEuclideanHessian d` across repeated singular values on
`svChamber d`. -/
theorem continuousOn_entropyInfEuclideanHessian_svChamber (d : ℕ) :
    ContinuousOn (entropyInfEuclideanHessian d) (svChamber d) :=
  (continuousOn_entropyInfEuclideanHessian d).mono fun _ h ↦ (mem_svChamber_iff.mp h).2

/-- `2 × 2` pairwise Euclidean Hessian block `B_∞^{(ij)}(σ)` of `S_∞`. -/
noncomputable def hessianBlockInf {d : ℕ} (i j : Fin d) (σ : Fin d → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  ![![qInf (σ i) (σ j), pInf (σ i) (σ j)], ![pInf (σ i) (σ j), qInf (σ j) (σ i)]]

@[simp]
theorem hessianBlockInf_zero_zero {d : ℕ} (i j : Fin d) (σ : Fin d → ℝ) :
    hessianBlockInf i j σ 0 0 = qInf (σ i) (σ j) := by rfl

@[simp]
theorem hessianBlockInf_zero_one {d : ℕ} (i j : Fin d) (σ : Fin d → ℝ) :
    hessianBlockInf i j σ 0 1 = pInf (σ i) (σ j) := by rfl

@[simp]
theorem hessianBlockInf_one_zero {d : ℕ} (i j : Fin d) (σ : Fin d → ℝ) :
    hessianBlockInf i j σ 1 0 = pInf (σ i) (σ j) := by rfl

@[simp]
theorem hessianBlockInf_one_one {d : ℕ} (i j : Fin d) (σ : Fin d → ℝ) :
    hessianBlockInf i j σ 1 1 = qInf (σ j) (σ i) := by rfl

/-- Symmetry (`IsHermitian`) of `hessianBlockInf i j σ`. -/
theorem isHermitian_hessianBlockInf {d : ℕ} (i j : Fin d) (σ : Fin d → ℝ) :
    (hessianBlockInf i j σ).IsHermitian := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.conjTranspose_apply]

/-- Pairwise `2 × 2` block decomposition `∇²_σ S_∞(σ) = ∑_{i < j} ι_{ij} B_∞^{(ij)}(σ) ι_{ij}ᵀ`. -/
theorem entropyInfEuclideanHessian_eq_sum_blocks {d : ℕ} {σ : Fin d → ℝ} (hpos : ∀ i, 0 < σ i) :
    entropyInfEuclideanHessian d σ =
      ∑ i : Fin d, ∑ j ∈ Finset.Ioi i,
        iotaPair i j * hessianBlockInf i j σ * (iotaPair i j)ᵀ := by
  have hblock_entry : ∀ i j k l : Fin d,
      (iotaPair i j * hessianBlockInf i j σ * (iotaPair i j)ᵀ) k l =
        (if k = i then 1 else 0) * qInf (σ i) (σ j) * (if l = i then 1 else 0) +
        (if k = i then 1 else 0) * pInf (σ i) (σ j) * (if l = j then 1 else 0) +
        (if k = j then 1 else 0) * pInf (σ i) (σ j) * (if l = i then 1 else 0) +
        (if k = j then 1 else 0) * qInf (σ j) (σ i) * (if l = j then 1 else 0) := by
    intro i j k l
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.transpose_apply, iotaPair_apply_zero, iotaPair_apply_one,
      hessianBlockInf_zero_zero, hessianBlockInf_zero_one, hessianBlockInf_one_zero,
      hessianBlockInf_one_one]
    ring
  have hoff_lt : ∀ a b : Fin d, a < b →
      (∑ i : Fin d, ∑ j ∈ Finset.Ioi i,
        (iotaPair i j * hessianBlockInf i j σ * (iotaPair i j)ᵀ) a b) = pInf (σ a) (σ b) := by
    intro a b hab
    have hne : a ≠ b := ne_of_lt hab
    simp only [hblock_entry]; rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp [hne, hne.symm]
      · intro j _ hjb; simp [hne.symm, Ne.symm hjb]
      · intro hb; exact False.elim (hb (Finset.mem_Ioi.mpr hab))
    · intro i _ hia; refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hai : a ≠ i := Ne.symm hia
      by_cases haj : a = j
      · subst haj; simp [hai, ne_of_gt (lt_trans (Finset.mem_Ioi.mp hj) hab), hne.symm]
      · simp [hai, haj]
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
  ext k l; rw [Matrix.sum_apply]; simp_rw [Matrix.sum_apply]
  by_cases hkl : k = l
  · subst hkl; simp only [hblock_entry]; rw [entropyInfEuclideanHessian_apply_diag hpos k]
    have hsimp : ∀ i : Fin d, ∀ j ∈ Finset.Ioi i,
        (if k = i then (1 : ℝ) else 0) * qInf (σ i) (σ j) * (if k = i then 1 else 0) +
          (if k = i then 1 else 0) * pInf (σ i) (σ j) * (if k = j then 1 else 0) +
          (if k = j then 1 else 0) * pInf (σ i) (σ j) * (if k = i then 1 else 0) +
          (if k = j then 1 else 0) * qInf (σ j) (σ i) * (if k = j then 1 else 0) =
        (if i = k then qInf (σ k) (σ j) else 0) +
          (if j = k then qInf (σ k) (σ i) else 0) := fun i j hj ↦ by
      have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
      by_cases hik : i = k
      · subst hik; simp [hij, hij.symm]
      · by_cases hjk : j = k
        · subst hjk; simp [hij, hij.symm]
        · simp [Ne.symm hik, Ne.symm hjk, hik, hjk]
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ hsimp i j hj]
    simp_rw [Finset.sum_add_distrib]
    have h1 : (∑ i : Fin d, ∑ j ∈ Finset.Ioi i, if i = k then qInf (σ k) (σ j) else 0) =
        ∑ j ∈ Finset.Ioi k, qInf (σ k) (σ j) := by
      rw [Finset.sum_eq_single k]; · simp
      · intro i _ hik; simp [hik]
      · intro hk; exact False.elim (hk (Finset.mem_univ k))
    have h2 : (∑ i : Fin d, ∑ j ∈ Finset.Ioi i, if j = k then qInf (σ k) (σ i) else 0) =
        ∑ i ∈ Finset.Iio k, qInf (σ k) (σ i) := by
      have hinner : ∀ i : Fin d,
          (∑ j ∈ Finset.Ioi i, if j = k then qInf (σ k) (σ i) else 0) =
            if i < k then qInf (σ k) (σ i) else 0 := fun i ↦ by
        by_cases hik : i < k
        · rw [Finset.sum_eq_single k]; · simp [hik]
          · intro j _ hjk; simp [hjk]
          · intro hk; exact False.elim (hk (Finset.mem_Ioi.mpr hik))
        · simp only [hik, ↓reduceIte]; exact Finset.sum_eq_zero fun j hj ↦ by
            simp [show j ≠ k from fun h ↦ hik (h ▸ Finset.mem_Ioi.mp hj)]
      simp_rw [hinner, ← Finset.sum_filter]; congr 1; ext i; simp
    have hunion : Finset.Ioi k ∪ Finset.Iio k = Finset.univ.erase k := by
      ext m; simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_erase,
        Finset.mem_univ, and_true]
      exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ (lt_or_gt_of_ne h).symm⟩
    have hdisj : Disjoint (Finset.Ioi k) (Finset.Iio k) :=
      Finset.disjoint_left.mpr fun _ hm1 hm2 ↦
        lt_asymm (Finset.mem_Ioi.mp hm1) (Finset.mem_Iio.mp hm2)
    rw [h1, h2, ← Finset.sum_union hdisj, hunion]
  · rw [entropyInfEuclideanHessian_apply_offDiag hpos hkl]
    rcases lt_or_gt_of_ne hkl with hlt | hgt
    · exact (hoff_lt k l hlt).symm
    · have hsymm_entry : ∀ i j : Fin d,
          (iotaPair i j * hessianBlockInf i j σ * (iotaPair i j)ᵀ) k l =
            (iotaPair i j * hessianBlockInf i j σ * (iotaPair i j)ᵀ) l k := by
        intro i j; simp only [hblock_entry]; ring
      simp_rw [hsymm_entry]; rw [hoff_lt l k hgt, pInf_symm (hpos l) (hpos k)]

/-! ### 3. Strict Euclidean Concavity of `S_∞` for All `2 ≤ d` -/

private lemma cosh_gt_one_of_ne {t : ℝ} (ht : t ≠ 0) : 1 < Real.cosh t := by
  have hne : Real.exp (t / 2) - Real.exp (-(t / 2)) ≠ 0 := fun h ↦ by
    have heq : Real.exp (t / 2) = Real.exp (-(t / 2)) := sub_eq_zero.mp h
    have h1 := Real.exp_injective heq
    exact ht (by linarith)
  have hsq : 0 < (Real.exp (t / 2) - Real.exp (-(t / 2))) ^ 2 := sq_pos_of_ne_zero hne
  have hid : Real.cosh t = 1 + (Real.exp (t / 2) - Real.exp (-(t / 2))) ^ 2 / 2 := by
    rw [Real.cosh_eq]
    have h1 : Real.exp (t / 2) ^ 2 = Real.exp t := by
      rw [sq, ← Real.exp_add, add_halves]
    have h2 : Real.exp (-(t / 2)) ^ 2 = Real.exp (-t) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [sub_sq, h1, h2, mul_assoc, h3]
    ring
  linarith

/-- Strict hyperbolic inequality `t < sinh t` for `t > 0`. -/
theorem sinh_gt_self_of_pos {t : ℝ} (ht : 0 < t) : t < Real.sinh t := by
  let φ : ℝ → ℝ := fun u ↦ Real.sinh u - u
  have hφ_cont : ContinuousOn φ (Set.Ici 0) :=
    (Real.continuous_sinh.sub continuous_id).continuousOn
  have hφ_deriv : ∀ u ∈ interior (Set.Ici (0 : ℝ)), 0 < deriv φ u := fun u hu ↦ by
    rw [interior_Ici] at hu
    have hd : HasDerivAt φ (Real.cosh u - 1) u := (Real.hasDerivAt_sinh u).sub (hasDerivAt_id u)
    rw [hd.deriv]
    exact sub_pos.mpr (cosh_gt_one_of_ne (Set.mem_Ioi.mp hu).ne')
  have hsmono : StrictMonoOn φ (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hφ_cont hφ_deriv
  have hlt := hsmono Set.self_mem_Ici (le_of_lt ht) ht
  simpa [φ] using hlt

/-- Strict negativity `pInf a b < 0` for all `0 < a, b` (including `a = b`). -/
theorem pInf_neg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : pInf a b < 0 := by
  by_cases hab : a = b
  · subst hab; rw [pInf_self]; exact neg_lt_zero.mpr (by positivity)
  · rw [pInf_of_ne hab]
    set t := Real.log (a / b)
    have ht : t ≠ 0 := fun h0 ↦ by
      have heq := Real.exp_log (div_pos ha hb)
      rw [← show t = Real.log (a / b) from rfl, h0, Real.exp_zero] at heq
      exact hab ((div_eq_one_iff_eq hb.ne').mp heq.symm)
    have hexp_t : Real.exp t = a / b := Real.exp_log (div_pos ha hb)
    have hexp_neg : Real.exp (-t) = b / a := by rw [Real.exp_neg, hexp_t, inv_div]
    have hsinh : Real.sinh t = (a / b - b / a) / 2 := by rw [Real.sinh_eq, hexp_t, hexp_neg]
    have hsq_lt : t ^ 2 < Real.sinh t ^ 2 := by
      rcases lt_or_gt_of_ne ht with hneg | hpos
      · have hgt := sinh_gt_self_of_pos (neg_pos.mpr hneg)
        rw [Real.sinh_neg] at hgt
        have hpos_sum : 0 < (-t) + (-Real.sinh t) := by linarith
        nlinarith
      · have hgt := sinh_gt_self_of_pos hpos
        nlinarith
    have ha2b2 : a ^ 2 - b ^ 2 ≠ 0 := sub_ne_zero.mpr fun h ↦
      hab ((sq_eq_sq₀ ha.le hb.le).mp h)
    have hrew : 2 * a * b / (a ^ 2 - b ^ 2) ^ 2 - a⁻¹ * b⁻¹ / (2 * t ^ 2) =
        (t ^ 2 - Real.sinh t ^ 2) / (2 * a * b * t ^ 2 * Real.sinh t ^ 2) := by
      rw [hsinh]
      have hdiff : a / b - b / a = (a ^ 2 - b ^ 2) / (a * b) := by
        field_simp [ha.ne', hb.ne']
      have hdiff_ne : a / b - b / a ≠ 0 := by
        rw [hdiff]; exact div_ne_zero ha2b2 (mul_pos ha hb).ne'
      field_simp [ha.ne', hb.ne', ht, ha2b2, hdiff_ne]
    rw [hrew]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hsq_lt) (by positivity)

private lemma psi_neg_of_ne {w : ℝ} (hw : w ≠ 0) :
    (w + 2) * Real.exp (-w) + (-w ^ 2 + w + 2) * Real.exp w - (w ^ 2 + 2 * w + 4) < 0 := by
  let ψ : ℝ → ℝ := fun u ↦
    (u + 2) * Real.exp (-u) + (-u ^ 2 + u + 2) * Real.exp u - (u ^ 2 + 2 * u + 4)
  let ψ₁ : ℝ → ℝ := fun u ↦ (-u - 1) * Real.exp (-u) + (-u ^ 2 - u + 3) * Real.exp u - (2 * u + 2)
  let ψ₂ : ℝ → ℝ := fun u ↦ u * Real.exp (-u) + (-u ^ 2 - 3 * u + 2) * Real.exp u - 2
  let ψ₃ : ℝ → ℝ := fun u ↦ (1 - u) * Real.exp (-u) - (u ^ 2 + 5 * u + 1) * Real.exp u
  have hd_neg : ∀ u : ℝ, HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) u := fun u ↦
    ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)).congr_deriv (by ring)
  have hd0 : ∀ u : ℝ, HasDerivAt ψ (ψ₁ u) u := fun u ↦ by
    have h1 := ((hasDerivAt_id u).add (hasDerivAt_const u (2 : ℝ))).mul (hd_neg u)
    have h2 := (((((hasDerivAt_pow 2 u).neg).add (hasDerivAt_id u)).add
      (hasDerivAt_const u (2 : ℝ)))).mul (Real.hasDerivAt_exp u)
    have h3 := ((hasDerivAt_pow 2 u).add ((hasDerivAt_id u).const_mul 2)).add
      (hasDerivAt_const u (4 : ℝ))
    refine ((h1.add h2).sub h3).congr_deriv ?_
    simp only [ψ₁, Pi.add_apply, Pi.neg_apply, id_eq]; ring
  have hd1 : ∀ u : ℝ, HasDerivAt ψ₁ (ψ₂ u) u := fun u ↦ by
    have h1 := (((hasDerivAt_id u).neg).sub (hasDerivAt_const u (1 : ℝ))).mul (hd_neg u)
    have h2 := (((((hasDerivAt_pow 2 u).neg).sub (hasDerivAt_id u)).add
      (hasDerivAt_const u (3 : ℝ)))).mul (Real.hasDerivAt_exp u)
    have h3 := ((hasDerivAt_id u).const_mul 2).add (hasDerivAt_const u (2 : ℝ))
    refine ((h1.add h2).sub h3).congr_deriv ?_
    simp only [ψ₂, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, id_eq]; ring
  have hd2 : ∀ u : ℝ, HasDerivAt ψ₂ (ψ₃ u) u := fun u ↦ by
    have h1 := (hasDerivAt_id u).mul (hd_neg u)
    have h2 := (((((hasDerivAt_pow 2 u).neg).sub ((hasDerivAt_id u).const_mul 3)).add
      (hasDerivAt_const u (2 : ℝ)))).mul (Real.hasDerivAt_exp u)
    have h3 := hasDerivAt_const u (2 : ℝ)
    refine ((h1.add h2).sub h3).congr_deriv ?_
    simp only [ψ₃, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, id_eq]; ring
  have hψ0 : ψ 0 = 0 := by dsimp only [ψ]; norm_num
  have hψ10 : ψ₁ 0 = 0 := by dsimp only [ψ₁]; norm_num
  have hψ20 : ψ₂ 0 = 0 := by dsimp only [ψ₂]; norm_num
  have hψ₂_neg : ∀ u : ℝ, u ≠ 0 → ψ₂ u < 0 := fun u hu ↦ by
    rcases lt_or_gt_of_ne hu with hneg | hpos
    · have hmono : StrictMonoOn ψ₂ (Set.Iic 0) :=
        strictMonoOn_of_deriv_pos (convex_Iic 0)
          (fun x _ ↦ (hd2 x).continuousAt.continuousWithinAt) fun x hx ↦ by
          rw [interior_Iic] at hx
          rw [(hd2 x).deriv]
          let y := -x
          have hy : 0 < y := neg_pos.mpr (Set.mem_Iio.mp hx)
          have hrew : ψ₃ x = Real.exp (-y) *
              ((1 + y) * Real.exp (2 * y) - (y ^ 2 - 5 * y + 1)) := by
            have he2 : Real.exp (-y) * Real.exp (2 * y) = Real.exp y := by
              rw [← Real.exp_add]; congr 1; ring
            have he3 : Real.exp (-y) = Real.exp x := by dsimp [y]; rw [neg_neg]
            have he4 : Real.exp y = Real.exp (-x) := rfl
            dsimp only [ψ₃]
            calc (1 - x) * Real.exp (-x) - (x ^ 2 + 5 * x + 1) * Real.exp x
                = (1 + y) * Real.exp y - (y ^ 2 - 5 * y + 1) * Real.exp (-y) := by
                  rw [he3, he4]; dsimp only [y]; ring
              _ = (1 + y) * (Real.exp (-y) * Real.exp (2 * y)) -
                    (y ^ 2 - 5 * y + 1) * Real.exp (-y) := by rw [he2]
              _ = Real.exp (-y) * ((1 + y) * Real.exp (2 * y) - (y ^ 2 - 5 * y + 1)) := by ring
          have hexp_ge : 1 + 2 * y ≤ Real.exp (2 * y) := by
            linarith [Real.add_one_le_exp (2 * y)]
          have hmul : (1 + y) * (1 + 2 * y) ≤ (1 + y) * Real.exp (2 * y) :=
            mul_le_mul_of_nonneg_left hexp_ge (by linarith)
          have hdiff : 0 < (1 + y) * Real.exp (2 * y) - (y ^ 2 - 5 * y + 1) := by nlinarith
          rw [hrew]
          exact mul_pos (Real.exp_pos _) hdiff
      have hlt := hmono (le_of_lt hneg) Set.self_mem_Iic hneg
      rwa [hψ20] at hlt
    · have hanti : StrictAntiOn ψ₂ (Set.Ici 0) :=
        strictAntiOn_of_deriv_neg (convex_Ici 0)
          (fun x _ ↦ (hd2 x).continuousAt.continuousWithinAt) fun x hx ↦ by
          rw [interior_Ici] at hx
          rw [(hd2 x).deriv]
          have hx_pos : 0 < x := Set.mem_Ioi.mp hx
          have h1 : (1 - x) * Real.exp (-x) < 1 := by
            rcases le_or_gt (1 - x) 0 with hle | hgt
            · exact (mul_nonpos_of_nonpos_of_nonneg hle (Real.exp_pos _).le).trans_lt zero_lt_one
            · have hexp_lt : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx_pos)
              nlinarith
          have h2 : 1 < (x ^ 2 + 5 * x + 1) * Real.exp x := by
            have hexp_gt : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx_pos
            nlinarith [sq_nonneg x]
          dsimp only [ψ₃]
          linarith
      have hlt := hanti Set.self_mem_Ici (le_of_lt hpos) hpos
      rwa [hψ20] at hlt
  rcases lt_or_gt_of_ne hw with hneg | hpos
  · have hanti1 : StrictAntiOn ψ₁ (Set.Iic 0) :=
      strictAntiOn_of_deriv_neg (convex_Iic 0)
        (fun x _ ↦ (hd1 x).continuousAt.continuousWithinAt) fun x hx ↦ by
        rw [interior_Iic] at hx
        rw [(hd1 x).deriv]
        exact hψ₂_neg x (Set.mem_Iio.mp hx).ne
    have hmono0 : StrictMonoOn ψ (Set.Iic 0) :=
      strictMonoOn_of_deriv_pos (convex_Iic 0)
        (fun x _ ↦ (hd0 x).continuousAt.continuousWithinAt) fun x hx ↦ by
        rw [interior_Iic] at hx
        rw [(hd0 x).deriv]
        have hlt := hanti1 (le_of_lt (Set.mem_Iio.mp hx)) Set.self_mem_Iic (Set.mem_Iio.mp hx)
        rwa [hψ10] at hlt
    have hlt := hmono0 (le_of_lt hneg) Set.self_mem_Iic hneg
    rwa [hψ0] at hlt
  · have hanti1 : StrictAntiOn ψ₁ (Set.Ici 0) :=
      strictAntiOn_of_deriv_neg (convex_Ici 0)
        (fun x _ ↦ (hd1 x).continuousAt.continuousWithinAt) fun x hx ↦ by
        rw [interior_Ici] at hx
        rw [(hd1 x).deriv]
        exact hψ₂_neg x (Set.mem_Ioi.mp hx).ne'
    have hanti0 : StrictAntiOn ψ (Set.Ici 0) :=
      strictAntiOn_of_deriv_neg (convex_Ici 0)
        (fun x _ ↦ (hd0 x).continuousAt.continuousWithinAt) fun x hx ↦ by
        rw [interior_Ici] at hx
        rw [(hd0 x).deriv]
        have hlt := hanti1 Set.self_mem_Ici (le_of_lt (Set.mem_Ioi.mp hx)) (Set.mem_Ioi.mp hx)
        rwa [hψ10] at hlt
    have hlt := hanti0 Set.self_mem_Ici (le_of_lt hpos) hpos
    rwa [hψ0] at hlt

/-- Strict negativity `qInf a b < 0` for all `0 < a, b` (including `a = b`). -/
theorem qInf_neg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : qInf a b < 0 := by
  by_cases hab : a = b
  · subst hab; rw [qInf_self]; exact neg_lt_zero.mpr (by positivity)
  · rw [qInf_of_ne hab]
    set t := Real.log (a / b)
    set w := 2 * t
    have ht : t ≠ 0 := fun h0 ↦ by
      have heq := Real.exp_log (div_pos ha hb)
      rw [← show t = Real.log (a / b) from rfl, h0, Real.exp_zero] at heq
      exact hab ((div_eq_one_iff_eq hb.ne').mp heq.symm)
    have hw : w ≠ 0 := mul_ne_zero two_ne_zero ht
    have hexp_w : Real.exp w = a ^ 2 / b ^ 2 := by
      rw [show w = ((2 : ℕ) : ℝ) * Real.log (a / b) by dsimp only [w, t]; norm_num,
        Real.exp_nat_mul, Real.exp_log (div_pos ha hb), div_pow]
    have ha2b2 : a ^ 2 - b ^ 2 ≠ 0 := sub_ne_zero.mpr fun h ↦
      hab ((sq_eq_sq₀ ha.le hb.le).mp h)
    have hrew : -(a ^ 2 + b ^ 2) / (a ^ 2 - b ^ 2) ^ 2 +
          (a ^ 2)⁻¹ * (t + 1) / (2 * t ^ 2) =
        (((w + 2) * Real.exp (-w) + (-w ^ 2 + w + 2) * Real.exp w - (w ^ 2 + 2 * w + 4)) *
          Real.exp w) / (a ^ 2 * w ^ 2 * (Real.exp w - 1) ^ 2) := by
      have hnum : ((w + 2) * Real.exp (-w) + (-w ^ 2 + w + 2) * Real.exp w -
            (w ^ 2 + 2 * w + 4)) * Real.exp w =
          (w + 2) * (Real.exp w - 1) ^ 2 - w ^ 2 * Real.exp w * (Real.exp w + 1) := by
        have h1 : Real.exp (-w) * Real.exp w = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        have hexp2 : Real.exp w ^ 2 = Real.exp w * Real.exp w := sq _
        linear_combination (w + 2) * h1
      rw [hnum, hexp_w]
      have hw_t : w = 2 * t := rfl
      rw [hw_t]
      field_simp [ha.ne', hb.ne', ht, ha2b2]
      ring
    rw [hrew]
    have hexp_ne : Real.exp w - 1 ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hw (Real.exp_injective (by simpa using h))
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (psi_neg_of_ne hw) (Real.exp_pos w))
      (by positivity)

private lemma phi_det_pos_of_ne {u : ℝ} (hu : u ≠ 0) :
    0 < u ^ 2 + 6 - 6 * Real.cosh u + 2 * u * Real.sinh u := by
  let φ : ℝ → ℝ := fun x ↦ x ^ 2 + 6 - 6 * Real.cosh x + 2 * x * Real.sinh x
  let φ₁ : ℝ → ℝ := fun x ↦ 2 * x - 4 * Real.sinh x + 2 * x * Real.cosh x
  let φ₂ : ℝ → ℝ := fun x ↦ 2 - 2 * Real.cosh x + 2 * x * Real.sinh x
  let φ₃ : ℝ → ℝ := fun x ↦ 2 * x * Real.cosh x
  have hd0 : ∀ x : ℝ, HasDerivAt φ (φ₁ x) x := fun x ↦ by
    have h := (((hasDerivAt_pow 2 x).add (hasDerivAt_const x (6 : ℝ))).sub
      ((Real.hasDerivAt_cosh x).const_mul 6)).add
      (((hasDerivAt_id x).const_mul 2).mul (Real.hasDerivAt_sinh x))
    refine h.congr_deriv ?_; simp only [φ₁, id_eq]; ring
  have hd1 : ∀ x : ℝ, HasDerivAt φ₁ (φ₂ x) x := fun x ↦ by
    have h := (((hasDerivAt_id x).const_mul 2).sub ((Real.hasDerivAt_sinh x).const_mul 4)).add
      (((hasDerivAt_id x).const_mul 2).mul (Real.hasDerivAt_cosh x))
    refine h.congr_deriv ?_; simp only [φ₂, id_eq]; ring
  have hd2 : ∀ x : ℝ, HasDerivAt φ₂ (φ₃ x) x := fun x ↦ by
    have h := ((hasDerivAt_const x (2 : ℝ)).sub ((Real.hasDerivAt_cosh x).const_mul 2)).add
      (((hasDerivAt_id x).const_mul 2).mul (Real.hasDerivAt_sinh x))
    refine h.congr_deriv ?_; simp only [φ₃, id_eq]; ring
  have hpos_of_pos : ∀ x : ℝ, 0 < x → 0 < φ x := fun x hx ↦ by
    have hm2 : StrictMonoOn φ₂ (Set.Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0)
        (fun y _ ↦ (hd2 y).continuousAt.continuousWithinAt) fun y hy ↦ by
        rw [interior_Ici] at hy; rw [(hd2 y).deriv]
        have hy_pos : 0 < y := Set.mem_Ioi.mp hy
        exact mul_pos (mul_pos two_pos hy_pos) (Real.cosh_pos y)
    have hm1 : StrictMonoOn φ₁ (Set.Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0)
        (fun y _ ↦ (hd1 y).continuousAt.continuousWithinAt) fun y hy ↦ by
        rw [interior_Ici] at hy; rw [(hd1 y).deriv]
        have hlt := hm2 Set.self_mem_Ici (le_of_lt (Set.mem_Ioi.mp hy)) (Set.mem_Ioi.mp hy)
        simpa [φ₂] using hlt
    have hm0 : StrictMonoOn φ (Set.Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0)
        (fun y _ ↦ (hd0 y).continuousAt.continuousWithinAt) fun y hy ↦ by
        rw [interior_Ici] at hy; rw [(hd0 y).deriv]
        have hlt := hm1 Set.self_mem_Ici (le_of_lt (Set.mem_Ioi.mp hy)) (Set.mem_Ioi.mp hy)
        simpa [φ₁] using hlt
    have hlt := hm0 Set.self_mem_Ici (le_of_lt hx) hx
    simpa [φ] using hlt
  rcases lt_or_gt_of_ne hu with hneg | hpos
  · have hpos' := hpos_of_pos (-u) (neg_pos.mpr hneg)
    have heven : φ u = φ (-u) := by dsimp only [φ]; rw [Real.cosh_neg, Real.sinh_neg]; ring
    change 0 < φ u
    rw [heven]
    exact hpos'
  · exact hpos_of_pos u hpos

/-- Strict positivity `0 < det (hessianBlockInf i j σ)` for all `σ_i, σ_j > 0`
(including `σ_i = σ_j`). -/
theorem det_hessianBlockInf_pos {d : ℕ} (i j : Fin d) {σ : Fin d → ℝ}
    (hi : 0 < σ i) (hj : 0 < σ j) :
    0 < (hessianBlockInf i j σ).det := by
  rw [Matrix.det_fin_two, hessianBlockInf_zero_zero, hessianBlockInf_one_one,
    hessianBlockInf_zero_one, hessianBlockInf_one_zero, ← sq]
  set a := σ i; set b := σ j
  by_cases hab : a = b
  · rw [hab, qInf_self, pInf_self]
    have hval : -(1 / (3 * b ^ 2)) * -(1 / (3 * b ^ 2)) - (-(1 / (6 * b ^ 2))) ^ 2 =
        1 / (12 * b ^ 4) := by field_simp [hj.ne']; ring
    rw [hval]
    positivity
  · rw [qInf_of_ne hab, qInf_of_ne (Ne.symm hab), pInf_of_ne hab]
    set t := Real.log (a / b)
    have ht : t ≠ 0 := fun h0 ↦ by
      have heq := Real.exp_log (div_pos hi hj)
      rw [← show t = Real.log (a / b) from rfl, h0, Real.exp_zero] at heq
      exact hab ((div_eq_one_iff_eq hj.ne').mp heq.symm)
    have hexp_t : Real.exp t = a / b := Real.exp_log (div_pos hi hj)
    have hexp_neg : Real.exp (-t) = b / a := by rw [Real.exp_neg, hexp_t, inv_div]
    have hsinh : Real.sinh t = (a / b - b / a) / 2 := by rw [Real.sinh_eq, hexp_t, hexp_neg]
    have hcosh : Real.cosh t = (a / b + b / a) / 2 := by rw [Real.cosh_eq, hexp_t, hexp_neg]
    have hsinh2 : Real.sinh (2 * t) = 2 * Real.sinh t * Real.cosh t := Real.sinh_two_mul t
    have hcosh2 : Real.cosh (2 * t) = 1 + 2 * Real.sinh t ^ 2 := by
      rw [Real.cosh_two_mul]
      linarith [Real.cosh_sq_sub_sinh_sq t]
    have hphi : 0 < 4 * (t ^ 2 - 3 * Real.sinh t ^ 2 + 2 * t * Real.cosh t * Real.sinh t) := by
      have hid : 4 * (t ^ 2 - 3 * Real.sinh t ^ 2 + 2 * t * Real.cosh t * Real.sinh t) =
          (2 * t) ^ 2 + 6 - 6 * Real.cosh (2 * t) + 2 * (2 * t) * Real.sinh (2 * t) := by
        rw [hsinh2, hcosh2]; ring
      rw [hid]
      exact phi_det_pos_of_ne (mul_ne_zero two_ne_zero ht)
    have hlog_ba : Real.log (b / a) = -t := by rw [← Real.log_inv, inv_div]
    have ha2b2 : a ^ 2 - b ^ 2 ≠ 0 := sub_ne_zero.mpr fun h ↦
      hab ((sq_eq_sq₀ hi.le hj.le).mp h)
    have hdiff_ne : a / b - b / a ≠ 0 := by
      rw [show a / b - b / a = (a ^ 2 - b ^ 2) / (a * b) by field_simp [hi.ne', hj.ne']]
      exact div_ne_zero ha2b2 (mul_pos hi hj).ne'
    have hrew : (-(a ^ 2 + b ^ 2) / (a ^ 2 - b ^ 2) ^ 2 +
            (a ^ 2)⁻¹ * (Real.log (a / b) + 1) / (2 * Real.log (a / b) ^ 2)) *
          (-(b ^ 2 + a ^ 2) / (b ^ 2 - a ^ 2) ^ 2 +
            (b ^ 2)⁻¹ * (Real.log (b / a) + 1) / (2 * Real.log (b / a) ^ 2)) -
          (2 * a * b / (a ^ 2 - b ^ 2) ^ 2 - a⁻¹ * b⁻¹ / (2 * Real.log (a / b) ^ 2)) ^ 2 =
        (4 * (t ^ 2 - 3 * Real.sinh t ^ 2 + 2 * t * Real.cosh t * Real.sinh t)) /
          (16 * a ^ 2 * b ^ 2 * t ^ 2 * Real.sinh t ^ 2) := by
      rw [hlog_ba, ← show t = Real.log (a / b) from rfl, hsinh, hcosh,
        show (b ^ 2 - a ^ 2) ^ 2 = (a ^ 2 - b ^ 2) ^ 2 by ring,
        show (-t) ^ 2 = t ^ 2 by ring]
      field_simp [hi.ne', hj.ne', ht, ha2b2, hdiff_ne]
      ring
    rw [hrew]
    exact div_pos hphi (by positivity)

/-- Strict positive definiteness of `-hessianBlockInf i j σ` for all `σ_i, σ_j > 0`. -/
theorem posDef_neg_hessianBlockInf {d : ℕ} (i j : Fin d) {σ : Fin d → ℝ}
    (hi : 0 < σ i) (hj : 0 < σ j) :
    (-hessianBlockInf i j σ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_hessianBlockInf i j σ).neg fun v hv ↦ ?_
  have hquad_eq : star v ⬝ᵥ ((-hessianBlockInf i j σ) *ᵥ v) =
      -qInf (σ i) (σ j) * v 0 ^ 2 - 2 * pInf (σ i) (σ j) * v 0 * v 1 -
        qInf (σ j) (σ i) * v 1 ^ 2 := by
    rw [Matrix.neg_mulVec, dotProduct_neg]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial,
      hessianBlockInf_zero_zero, hessianBlockInf_zero_one, hessianBlockInf_one_zero,
      hessianBlockInf_one_one]
    ring
  rw [hquad_eq]
  set q₀ := qInf (σ i) (σ j); set q₁ := qInf (σ j) (σ i); set p := pInf (σ i) (σ j)
  have hq₀ : q₀ < 0 := qInf_neg hi hj
  have hdet : 0 < q₀ * q₁ - p ^ 2 := by
    have hd := det_hessianBlockInf_pos i j hi hj
    rwa [Matrix.det_fin_two, hessianBlockInf_zero_zero, hessianBlockInf_one_one,
      hessianBlockInf_zero_one, hessianBlockInf_one_zero, ← sq] at hd
  have hid : (-q₀) * (-q₀ * v 0 ^ 2 - 2 * p * v 0 * v 1 - q₁ * v 1 ^ 2) =
      (q₀ * v 0 + p * v 1) ^ 2 + (q₀ * q₁ - p ^ 2) * v 1 ^ 2 := by ring
  have hrhs_pos : 0 < (q₀ * v 0 + p * v 1) ^ 2 + (q₀ * q₁ - p ^ 2) * v 1 ^ 2 := by
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := by
        intro hv0; apply hv; ext c; fin_cases c <;> simp [hv0, hv1]
      rw [hv1]
      exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (by simp [hq₀.ne, hv0])) (by simp)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdet (sq_pos_of_ne_zero hv1))
  nlinarith

/-- Strict negative definiteness (`(-H).PosDef`) of `entropyInfEuclideanHessian d σ` for all
`2 ≤ d` and `∀ i, 0 < σ i` (without any `(2, 2)` exception). -/
theorem posDef_neg_entropyInfEuclideanHessian {d : ℕ} (hd : 2 ≤ d) {σ : Fin d → ℝ}
    (hpos : ∀ i, 0 < σ i) :
    (-entropyInfEuclideanHessian d σ).PosDef := by
  rw [entropyInfEuclideanHessian_eq_sum_blocks hpos]
  exact posDef_neg_sum_blocks hd fun i j _ ↦ posDef_neg_hessianBlockInf i j (hpos i) (hpos j)

/-- Negative semidefiniteness of `entropyInfEuclideanHessian d σ` for all `d` and `∀ i, 0 < σ i`. -/
theorem posSemidef_neg_entropyInfEuclideanHessian {d : ℕ} {σ : Fin d → ℝ} (hpos : ∀ i, 0 < σ i) :
    (-entropyInfEuclideanHessian d σ).PosSemidef := by
  by_cases hd : 2 ≤ d
  · exact (posDef_neg_entropyInfEuclideanHessian hd hpos).posSemidef
  · rw [entropyInfEuclideanHessian_eq_sum_blocks hpos]
    have hzero : (∑ i : Fin d, ∑ j ∈ Finset.Ioi i,
        iotaPair i j * hessianBlockInf i j σ * (iotaPair i j)ᵀ) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ by
        have hij : i < j := Finset.mem_Ioi.mp hj
        omega
    rw [hzero, neg_zero]
    exact Matrix.PosSemidef.zero

private lemma segment_derivs_dlnEntropyInfChamber {d : ℕ} {x y : Fin d → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ dlnEntropyInfChamber d ((1 - s) • x + s • y))
        (fderiv ℝ (dlnEntropyInfChamber d) ((1 - t) • x + t • y) (y - x)) t ∧
      HasDerivAt (fun s : ℝ ↦ fderiv ℝ (dlnEntropyInfChamber d) ((1 - s) • x + s • y) (y - x))
        (-(star (y - x) ⬝ᵥ
          ((-entropyInfEuclideanHessian d ((1 - t) • x + t • y)) *ᵥ (y - x)))) t := by
  let γ : ℝ → Fin d → ℝ := fun s ↦ (1 - s) • x + s • y
  have hpos : ∀ i, 0 < γ t i := fun i ↦ by
    rcases Set.mem_Icc.mp ht with ⟨ht0, ht1⟩
    dsimp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hxi := hx i; have hyi := hy i
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · simpa using hxi
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hxi.le) (mul_pos ht0' hyi)
  have hγ : HasDerivAt γ (y - x) t := by
    have hraw : HasDerivAt γ (((0 : ℝ) - 1) • x + (1 : ℝ) • y) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const x).add
        ((hasDerivAt_id t).smul_const y)
    have hvec : ((0 : ℝ) - 1) • x + (1 : ℝ) • y = y - x := by ext i; simp; ring
    rwa [hvec] at hraw
  have hf1 := hasFDerivAt_dlnEntropyInfChamber hpos
  have hd1 : HasDerivAt (fun s ↦ dlnEntropyInfChamber d (γ s))
      (fderiv ℝ (dlnEntropyInfChamber d) (γ t) (y - x)) t := by
    rw [hf1.fderiv]
    exact hf1.comp_hasDerivAt t hγ
  let ev : ((Fin d → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (y - x)
  have hf2 := hasFDerivAt_fderiv_dlnEntropyInfChamber hpos
  have hd2_raw : HasDerivAt (fun s ↦ ev (fderiv ℝ (dlnEntropyInfChamber d) (γ s)))
      (ev (fderiv ℝ (fderiv ℝ (dlnEntropyInfChamber d)) (γ t) (y - x))) t := by
    have hc := (ev.hasFDerivAt.comp (γ t) hf2).comp_hasDerivAt t hγ
    rwa [← hf2.fderiv] at hc
  have hquad : ev (fderiv ℝ (fderiv ℝ (dlnEntropyInfChamber d)) (γ t) (y - x)) =
      -(star (y - x) ⬝ᵥ ((-entropyInfEuclideanHessian d (γ t)) *ᵥ (y - x))) := by
    change fderiv ℝ (fderiv ℝ (dlnEntropyInfChamber d)) (γ t) (y - x) (y - x) = _
    rw [fderiv_fderiv_dlnEntropyInfChamber_apply, Matrix.neg_mulVec, dotProduct_neg, neg_neg,
      star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hquad] at hd2_raw
  exact ⟨hd1, hd2_raw⟩

/-- Euclidean concavity of `dlnEntropyInfChamber d` on `{σ : Fin d → ℝ | ∀ i, 0 < σ i}`. -/
theorem concaveOn_dlnEntropyInfChamber_posOrthant (d : ℕ) :
    ConcaveOn ℝ {σ : Fin d → ℝ | ∀ i, 0 < σ i} (dlnEntropyInfChamber d) := by
  have hU_conv : Convex ℝ {σ : Fin d → ℝ | ∀ i, 0 < σ i} := by
    intro x hx y hy a b ha hb hab i
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; subst hab; simpa using hy i
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx i)) (mul_nonneg hb (hy i).le)
  refine ⟨hU_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let γ : ℝ → Fin d → ℝ := fun s ↦ (1 - s) • x + s • y
  let g : ℝ → ℝ := fun s ↦ dlnEntropyInfChamber d (γ s)
  have hpos_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin d, 0 < γ t i := fun t ht i ↦ by
    dsimp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simpa using hx i
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr ht.2) (hx i).le) (mul_pos ht0 (hy i))
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := fun t ht ↦
    (segment_derivs_dlnEntropyInfChamber hx hy ht).1.continuousAt.continuousWithinAt
  have hg_conc : ConcaveOn ℝ (Set.Icc 0 1) g :=
    concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1) hg_cont
      (fun t ht ↦
        (segment_derivs_dlnEntropyInfChamber hx hy (interior_subset ht)).1.hasDerivWithinAt)
      (fun t ht ↦
        (segment_derivs_dlnEntropyInfChamber hx hy (interior_subset ht)).2.hasDerivWithinAt)
      fun t ht ↦ neg_nonpos.mpr ((posSemidef_neg_entropyInfEuclideanHessian
        (hpos_seg t (interior_subset ht))).dotProduct_mulVec_nonneg (y - x))
  have hineq := hg_conc.2 (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) ha hb hab
  have hg0 : g 0 = dlnEntropyInfChamber d x := by simp [g, γ]
  have hg1 : g 1 = dlnEntropyInfChamber d y := by simp [g, γ]
  have hgb : g (a • (0 : ℝ) + b • (1 : ℝ)) = dlnEntropyInfChamber d (a • x + b • y) := by
    have h1b : 1 - (a • (0 : ℝ) + b • (1 : ℝ)) = a := by simp; linarith
    have hb' : a • (0 : ℝ) + b • (1 : ℝ) = b := by simp
    dsimp only [g, γ]; rw [h1b, hb']
  rwa [hg0, hg1, hgb] at hineq

/-- Euclidean concavity of `dlnEntropyInfChamber d` on `svChamber d`. -/
theorem concaveOn_dlnEntropyInfChamber (d : ℕ) :
    ConcaveOn ℝ (svChamber d) (dlnEntropyInfChamber d) :=
  (concaveOn_dlnEntropyInfChamber_posOrthant d).subset
    (fun _ h ↦ (mem_svChamber_iff.mp h).2) (convex_svChamber d)

/-- Strict Euclidean concavity of `dlnEntropyInfChamber d` on `svChamber d` for all `2 ≤ d`
(Theorem 1.9 infinite-depth counterpart, holding without any `(2, 2)` exception). -/
theorem strictConcaveOn_dlnEntropyInfChamber {d : ℕ} (hd : 2 ≤ d) :
    StrictConcaveOn ℝ (svChamber d) (dlnEntropyInfChamber d) := by
  refine ⟨convex_svChamber d, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hx_pos := (mem_svChamber_iff.mp hx).2
  have hy_pos := (mem_svChamber_iff.mp hy).2
  have hv_ne : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  let g : ℝ → ℝ := fun s ↦ dlnEntropyInfChamber d ((1 - s) • x + s • y)
  let g₁ : ℝ → ℝ := fun s ↦ fderiv ℝ (dlnEntropyInfChamber d) ((1 - s) • x + s • y) (y - x)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := fun t ht ↦
    (segment_derivs_dlnEntropyInfChamber hx_pos hy_pos ht).1.continuousAt.continuousWithinAt
  have hg₁_anti : StrictAntiOn g₁ (Set.Ioo 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
      (fun t ht ↦ (segment_derivs_dlnEntropyInfChamber hx_pos hy_pos
        (Set.Ioo_subset_Icc_self ht)).2.continuousAt.continuousWithinAt)
      fun t ht ↦ ?_
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self (interior_subset ht)
    rw [(segment_derivs_dlnEntropyInfChamber hx_pos hy_pos ht_icc).2.deriv]
    have hseg_mem := convex_svChamber d hx hy (sub_nonneg.mpr (Set.mem_Icc.mp ht_icc).2)
      (Set.mem_Icc.mp ht_icc).1 (sub_add_cancel 1 t)
    have hpd := posDef_neg_entropyInfEuclideanHessian hd (mem_svChamber_iff.mp hseg_mem).2
    exact neg_lt_zero.mpr (hpd.dotProduct_mulVec_pos hv_ne)
  have hderiv_anti : StrictAntiOn (deriv g) (interior (Set.Icc 0 1)) := by
    rw [interior_Icc]
    exact hg₁_anti.congr fun t ht ↦
      ((segment_derivs_dlnEntropyInfChamber hx_pos hy_pos
        (Set.Ioo_subset_Icc_self ht)).1.deriv).symm
  have hg_sconc : StrictConcaveOn ℝ (Set.Icc 0 1) g :=
    hderiv_anti.strictConcaveOn_of_deriv (convex_Icc 0 1) hg_cont
  have hineq := hg_sconc.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_ne_one ha hb hab
  have hg0 : g 0 = dlnEntropyInfChamber d x := by simp [g]
  have hg1 : g 1 = dlnEntropyInfChamber d y := by simp [g]
  have hgb : g (a • (0 : ℝ) + b • (1 : ℝ)) = dlnEntropyInfChamber d (a • x + b • y) := by
    have h1b : 1 - (a • (0 : ℝ) + b • (1 : ℝ)) = a := by simp; linarith
    have hb' : a • (0 : ℝ) + b • (1 : ℝ) = b := by simp
    dsimp only [g]; rw [h1b, hb']
  rwa [hg0, hg1, hgb] at hineq

end Papers.arxiv_2512_06137
