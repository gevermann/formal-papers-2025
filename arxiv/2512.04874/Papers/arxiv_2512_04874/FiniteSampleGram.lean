module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Shorting Dynamics and
   Structured Kernel Regularization", arXiv:2512.04874 (v1), https://arxiv.org/abs/2512.04874.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04874.InvarianceMaximality

/-!
# Finite-Sample Gram Operators and Dynamic RKHS Geometry

Formalization of Lemma 4.1 and Proposition 4.2 of James Tian, *Shorting Dynamics and Structured
Kernel Regularization* (`arXiv:2512.04874v1`):

1. **Gram operators and their dynamic evolution (Lemma 4.1)**:
   sampling operator `V_X : H^m →L[𝕜] RKHS.OfKernel K`, finite-sample Gram operators
   `G_n = V_X† ∘L R_n ∘L V_X`, residual Gram operators `ΔG^{(k)} = V_X† ∘L R_k^{1/2} T_{k+1}
   R_k^{1/2} ∘L V_X`, limit Gram operator `G_∞ = V_X† ∘L R_∞ ∘L V_X`, positivity `0 ≤ G_n`,
   Loewner monotonicity `G_{n+1} ≤ G_n`, strong operator convergence `G_n h → G_∞ h`, and
   telescoping decompositions `G_0 - G_N = ∑_{k=0}^{N-1} ΔG^{(k)}` and
   `G_0 h - G_∞ h = ∑_{k=0}^∞ ΔG^{(k)} h`.
2. **RKHS norms, square-root range characterization, and dynamic Aronszajn inclusion
   (Proposition 4.2)**:
   monotonicity `RKHS.extNorm K_n (fun t ↦ V(t)† u) ≤ RKHS.extNorm K_{n+1} (fun t ↦ V(t)† u)`,
   square-root range norm evaluation, finiteness equivalence
   `RKHS.extNorm K_n (fun t ↦ V(t)† u) < ⊤ ↔ u ∈ range R_n^{1/2}`, and Aronszajn inclusion
   `RKHS.OfKernel K_{n+1} ↪ RKHS.OfKernel K_n`.

## Main declarations

* `Papers.«arxiv-2512.04874».SampleSpace`, `Papers.«arxiv-2512.04874».samplingOp`,
  `Papers.«arxiv-2512.04874».kernelGramOp`, `Papers.«arxiv-2512.04874».shortingGramOp`,
  `Papers.«arxiv-2512.04874».shortingResidualGramOp`,
  `Papers.«arxiv-2512.04874».shortingLimitGramOp`,
  `Papers.«arxiv-2512.04874».shortingGramOp_nonneg`,
  `Papers.«arxiv-2512.04874».shortingLimitGramOp_nonneg`,
  `Papers.«arxiv-2512.04874».shortingGramOp_succ_le`,
  `Papers.«arxiv-2512.04874».shortingGramOp_antitone`,
  `Papers.«arxiv-2512.04874».tendsto_shortingGramOp_apply`,
  `Papers.«arxiv-2512.04874».shortingResidualGramOp_nonneg`,
  `Papers.«arxiv-2512.04874».shortingGramOp_sub_succ`,
  `Papers.«arxiv-2512.04874».shortingGramOp_zero_sub_eq_sum`,
  `Papers.«arxiv-2512.04874».hasSum_shortingResidualGramOp_apply`.
* `Papers.«arxiv-2512.04874».extNorm_shortingKernel_mono`,
  `Papers.«arxiv-2512.04874».extNorm_shortingKernel_le_of_le`,
  `Papers.«arxiv-2512.04874».extNorm_shortingKernel_posSqrt`,
  `Papers.«arxiv-2512.04874».extNorm_shortingKernel_lt_top_iff_mem_range_posSqrt`,
  `Papers.«arxiv-2512.04874».existsUnique_of_mem_shortingKernel_succ`.

## Source correspondence

* `skernel.tex` (`arXiv:2512.04874v1`, `\label{sec:4}`):
  - Lemma 4.1 (`skernel.tex:711-747`, `\label{lem:4-1}`): `SampleSpace`, `samplingOp`,
    `kernelGramOp`, `shortingGramOp`, `shortingResidualGramOp`, `shortingLimitGramOp`,
    `shortingGramOp_nonneg`, `shortingLimitGramOp_nonneg`, `shortingGramOp_succ_le`,
    `shortingGramOp_antitone`, `tendsto_shortingGramOp_apply`, `shortingResidualGramOp_nonneg`,
    `shortingGramOp_sub_succ`, `shortingGramOp_zero_sub_eq_sum`,
    `hasSum_shortingResidualGramOp_apply`.
  - Proposition 4.2 (`skernel.tex:763-800`, `\label{prop:4-2}`): `extNorm_shortingKernel_mono`,
    `extNorm_shortingKernel_le_of_le`, `extNorm_shortingKernel_posSqrt`,
    `extNorm_shortingKernel_lt_top_iff_mem_range_posSqrt`,
    `existsUnique_of_mem_shortingKernel_succ`.
-/

public section

noncomputable section

open Filter Topology InnerProductSpace
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2512_04874

/-! ### 1. Finite-sample Hilbert spaces, sampling operators, and Gram evolution -/

section GramEvolution

variable {𝕜 S H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Product Hilbert space `H^m` equipped with the `L^2` inner product for a finite sample of size
`m`. -/
abbrev SampleSpace (H : Type*) (m : ℕ) : Type _ :=
  PiLp 2 (fun _ : Fin m ↦ H)

/-- Sampling operator `V_X : H^m →L[𝕜] RKHS.OfKernel K` mapping `(h_1, …, h_m)` to
`∑ i, V(s_i) h_i`. -/
@[expose] def samplingOp (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    {m : ℕ} (s : Fin m → S) :
    SampleSpace H m →L[𝕜] RKHS.OfKernel K :=
  let e := PiLp.continuousLinearEquiv 2 𝕜 (fun _ : Fin m ↦ H)
  (∑ i : Fin m, RKHS.canonicalFeatureMap K (s i) ∘L ContinuousLinearMap.proj i) ∘L
    (e : SampleSpace H m →L[𝕜] Fin m → H)

/-- Definitional unfolding of `samplingOp`. -/
theorem samplingOp_def (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    {m : ℕ} (s : Fin m → S) :
    samplingOp K s =
      (∑ i : Fin m, RKHS.canonicalFeatureMap K (s i) ∘L ContinuousLinearMap.proj i) ∘L
        (PiLp.continuousLinearEquiv 2 𝕜 (fun _ : Fin m ↦ H) :
          SampleSpace H m →L[𝕜] Fin m → H) := rfl

/-- Pointwise evaluation of `samplingOp`. -/
@[simp]
theorem samplingOp_apply (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    {m : ℕ} (s : Fin m → S) (h : SampleSpace H m) :
    samplingOp K s h = ∑ i : Fin m, RKHS.canonicalFeatureMap K (s i) (h.ofLp i) := by
  simp [samplingOp_def]

/-- Adjoint of the sampling operator: `((samplingOp K s).adjoint x).ofLp i = V(s_i)† x`. -/
@[simp]
theorem samplingOp_adjoint_apply (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    {m : ℕ} (s : Fin m → S) (x : RKHS.OfKernel K) (i : Fin m) :
    ((samplingOp K s).adjoint x).ofLp i = (RKHS.canonicalFeatureMap K (s i)).adjoint x := by
  refine ext_inner_right 𝕜 fun v ↦ ?_
  let hv : SampleSpace H m :=
    (PiLp.continuousLinearEquiv 2 𝕜 (fun _ : Fin m ↦ H)).symm (Pi.single i v)
  have hv_ofLp (j : Fin m) : hv.ofLp j = (Pi.single i v : Fin m → H) j := rfl
  have hcoord : ∀ j : Fin m, ⟪((samplingOp K s).adjoint x).ofLp j, hv.ofLp j⟫_𝕜 =
      if j = i then ⟪((samplingOp K s).adjoint x).ofLp i, v⟫_𝕜 else 0 := fun j ↦ by
    by_cases hj : j = i
    · subst hj
      rw [hv_ofLp, Pi.single_eq_same, ite_eq_left rfl]
    · rw [hv_ofLp, Pi.single_eq_of_ne hj, inner_zero_right, ite_eq_right]
      exact fun h ↦ absurd h hj
  have h1 : ⟪(samplingOp K s).adjoint x, hv⟫_𝕜 = ⟪((samplingOp K s).adjoint x).ofLp i, v⟫_𝕜 := by
    rw [PiLp.inner_apply]
    simp_rw [hcoord]
    simp
  have hsamp : samplingOp K s hv = RKHS.canonicalFeatureMap K (s i) v := by
    rw [samplingOp_apply]
    have hterm : ∀ j : Fin m, RKHS.canonicalFeatureMap K (s j) (hv.ofLp j) =
        if j = i then RKHS.canonicalFeatureMap K (s i) v else 0 := fun j ↦ by
      by_cases hj : j = i
      · subst hj
        rw [hv_ofLp, Pi.single_eq_same, ite_eq_left rfl]
      · rw [hv_ofLp, Pi.single_eq_of_ne hj, map_zero, ite_eq_right]
        exact fun h ↦ absurd h hj
    simp_rw [hterm]
    simp
  rw [← h1, ContinuousLinearMap.adjoint_inner_left, hsamp,
    ContinuousLinearMap.adjoint_inner_left]

/-- Finite-sample Gram operator `G : H^m →L[𝕜] H^m` induced by an operator-valued kernel `K` on
points `s : Fin m → S`, defined coordinatewise by `(G h)_i = ∑ j, K (s i) (s j) (h j)`. -/
@[expose] def kernelGramOp {m : ℕ} (K : Matrix S S (H →L[𝕜] H)) (s : Fin m → S) :
    SampleSpace H m →L[𝕜] SampleSpace H m :=
  let e := PiLp.continuousLinearEquiv 2 𝕜 (fun _ : Fin m ↦ H)
  let M : (Fin m → H) →L[𝕜] (Fin m → H) :=
    ContinuousLinearMap.pi fun i ↦ ∑ j : Fin m, K (s i) (s j) ∘L ContinuousLinearMap.proj j
  (e.symm : (Fin m → H) →L[𝕜] SampleSpace H m) ∘L M ∘L (e : SampleSpace H m →L[𝕜] Fin m → H)

omit [CompleteSpace H] in
/-- Definitional unfolding of `kernelGramOp`. -/
theorem kernelGramOp_def {m : ℕ} (K : Matrix S S (H →L[𝕜] H)) (s : Fin m → S) :
    kernelGramOp K s =
      ((PiLp.continuousLinearEquiv 2 𝕜 (fun _ : Fin m ↦ H)).symm :
          (Fin m → H) →L[𝕜] SampleSpace H m) ∘L
        (ContinuousLinearMap.pi fun i ↦
          ∑ j : Fin m, K (s i) (s j) ∘L ContinuousLinearMap.proj j) ∘L
        (PiLp.continuousLinearEquiv 2 𝕜 (fun _ : Fin m ↦ H) :
          SampleSpace H m →L[𝕜] Fin m → H) := rfl

omit [CompleteSpace H] in
/-- Coordinatewise evaluation of `kernelGramOp`. -/
@[simp]
theorem kernelGramOp_apply {m : ℕ} (K : Matrix S S (H →L[𝕜] H)) (s : Fin m → S)
    (h : SampleSpace H m) (i : Fin m) :
    (kernelGramOp K s h).ofLp i = ∑ j : Fin m, K (s i) (s j) (h.ofLp j) := by
  simp [kernelGramOp_def]

/-- Feature-conjugation identity: for any operator `Q` on `RKHS.OfKernel K`, the Gram operator of
`(a, b) ↦ V(a)† ∘L Q ∘L V(b)` equals `V_X† ∘L Q ∘L V_X`. -/
theorem kernelGramOp_featureConj_eq (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (Q : RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) {m : ℕ} (s : Fin m → S) :
    kernelGramOp (Matrix.of fun a b : S ↦
      (RKHS.canonicalFeatureMap K a).adjoint ∘L Q ∘L RKHS.canonicalFeatureMap K b) s =
      (samplingOp K s).adjoint ∘L Q ∘L samplingOp K s := by
  ext h i
  simp [map_sum]

/-- Shorted finite-sample Gram operator `G_n` induced by `shortingKernel K T n`. -/
@[expose] def shortingGramOp (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) {m : ℕ} (s : Fin m → S) (n : ℕ) :
    SampleSpace H m →L[𝕜] SampleSpace H m :=
  kernelGramOp (shortingKernel K T n) s

/-- Definitional unfolding of `shortingGramOp`. -/
theorem shortingGramOp_def (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) {m : ℕ} (s : Fin m → S) (n : ℕ) :
    shortingGramOp K T s n = kernelGramOp (shortingKernel K T n) s := rfl

/-- Coordinatewise evaluation of `shortingGramOp`. -/
@[simp]
theorem shortingGramOp_apply (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) {m : ℕ} (s : Fin m → S) (n : ℕ)
    (h : SampleSpace H m) (i : Fin m) :
    (shortingGramOp K T s n h).ofLp i =
      ∑ j : Fin m, shortingKernel K T n (s i) (s j) (h.ofLp j) :=
  kernelGramOp_apply (shortingKernel K T n) s h i

/-- Factorization `G_n = V_X† ∘L R_n ∘L V_X`. -/
theorem shortingGramOp_eq_adjoint_conj (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) {m : ℕ} (s : Fin m → S) (n : ℕ) :
    shortingGramOp K T s n =
      (samplingOp K s).adjoint ∘L shortingSeq T n ∘L samplingOp K s := by
  rw [shortingGramOp_def, shortingKernel_def]
  exact kernelGramOp_featureConj_eq K (shortingSeq T n) s

/-- Residual finite-sample Gram increment `ΔG^{(k)} = V_X† ∘L R_k^{1/2} T_{k+1} R_k^{1/2} ∘L V_X`.
-/
@[expose] def shortingResidualGramOp (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) {m : ℕ} (s : Fin m → S) (k : ℕ) :
    SampleSpace H m →L[𝕜] SampleSpace H m :=
  kernelGramOp (shortingResidualKernel K T k) s

/-- Definitional unfolding of `shortingResidualGramOp`. -/
theorem shortingResidualGramOp_def (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) {m : ℕ} (s : Fin m → S) (k : ℕ) :
    shortingResidualGramOp K T s k = kernelGramOp (shortingResidualKernel K T k) s := rfl

/-- Coordinatewise evaluation of `shortingResidualGramOp`. -/
@[simp]
theorem shortingResidualGramOp_apply (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) {m : ℕ} (s : Fin m → S) (k : ℕ)
    (h : SampleSpace H m) (i : Fin m) :
    (shortingResidualGramOp K T s k h).ofLp i =
      ∑ j : Fin m, shortingResidualKernel K T k (s i) (s j) (h.ofLp j) :=
  kernelGramOp_apply (shortingResidualKernel K T k) s h i

/-- Factorization `ΔG^{(k)} = V_X† ∘L R_k^{1/2} T_{k+1} R_k^{1/2} ∘L V_X`. -/
theorem shortingResidualGramOp_eq_adjoint_conj (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) {m : ℕ} (s : Fin m → S) (k : ℕ) :
    shortingResidualGramOp K T s k =
      (samplingOp K s).adjoint ∘L shortingResidualOp T k ∘L samplingOp K s := by
  rw [shortingResidualGramOp_def, shortingResidualKernel_def]
  exact kernelGramOp_featureConj_eq K (shortingResidualOp T k) s

/-- Limit finite-sample Gram operator `G_∞ = V_X† ∘L R_∞ ∘L V_X`. -/
@[expose] def shortingLimitGramOp (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    {m : ℕ} (s : Fin m → S) :
    SampleSpace H m →L[𝕜] SampleSpace H m :=
  kernelGramOp (shortingLimitKernel K T hT) s

/-- Definitional unfolding of `shortingLimitGramOp`. -/
theorem shortingLimitGramOp_def (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    {m : ℕ} (s : Fin m → S) :
    shortingLimitGramOp K T hT s = kernelGramOp (shortingLimitKernel K T hT) s := rfl

/-- Coordinatewise evaluation of `shortingLimitGramOp`. -/
@[simp]
theorem shortingLimitGramOp_apply (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    {m : ℕ} (s : Fin m → S) (h : SampleSpace H m) (i : Fin m) :
    (shortingLimitGramOp K T hT s h).ofLp i =
      ∑ j : Fin m, shortingLimitKernel K T hT (s i) (s j) (h.ofLp j) :=
  kernelGramOp_apply (shortingLimitKernel K T hT) s h i

/-- Factorization `G_∞ = V_X† ∘L R_∞ ∘L V_X`. -/
theorem shortingLimitGramOp_eq_adjoint_conj (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    {m : ℕ} (s : Fin m → S) :
    shortingLimitGramOp K T hT s =
      (samplingOp K s).adjoint ∘L shortingLimit T hT ∘L samplingOp K s := by
  rw [shortingLimitGramOp_def, shortingLimitKernel_def]
  exact kernelGramOp_featureConj_eq K (shortingLimit T hT) s

/-- Positivity of the finite-sample Gram operator: `0 ≤ shortingGramOp K T s n`. -/
theorem shortingGramOp_nonneg (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    {m : ℕ} (s : Fin m → S) (n : ℕ) :
    0 ≤ shortingGramOp K T s n := by
  rw [shortingGramOp_eq_adjoint_conj, ContinuousLinearMap.nonneg_iff_isPositive]
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (shortingSeq_nonneg T hT n)).adjoint_conj (samplingOp K s)

/-- Positivity of the limit Gram operator `0 ≤ shortingLimitGramOp K T hT s`. -/
theorem shortingLimitGramOp_nonneg (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    {m : ℕ} (s : Fin m → S) :
    0 ≤ shortingLimitGramOp K T hT s := by
  rw [shortingLimitGramOp_eq_adjoint_conj, ContinuousLinearMap.nonneg_iff_isPositive]
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (shortingLimit_nonneg T hT)).adjoint_conj (samplingOp K s)

/-- Stepwise Loewner monotonicity `shortingGramOp K T s (n + 1) ≤ shortingGramOp K T s n`. -/
theorem shortingGramOp_succ_le (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    {m : ℕ} (s : Fin m → S) (n : ℕ) :
    shortingGramOp K T s (n + 1) ≤ shortingGramOp K T s n := by
  rw [shortingGramOp_eq_adjoint_conj, shortingGramOp_eq_adjoint_conj, ContinuousLinearMap.le_def]
  have hsub : (samplingOp K s).adjoint ∘L shortingSeq T n ∘L samplingOp K s -
      (samplingOp K s).adjoint ∘L shortingSeq T (n + 1) ∘L samplingOp K s =
      (samplingOp K s).adjoint ∘L (shortingSeq T n - shortingSeq T (n + 1)) ∘L samplingOp K s := by
    ext h i
    simp [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
  rw [hsub]
  exact (ContinuousLinearMap.le_def.mp (shortingSeq_succ_le T hT n)).adjoint_conj (samplingOp K s)

/-- Full Loewner antitonicity `Antitone (shortingGramOp K T s)`. -/
theorem shortingGramOp_antitone (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    {m : ℕ} (s : Fin m → S) :
    Antitone (shortingGramOp K T s) :=
  antitone_nat_of_succ_le (shortingGramOp_succ_le K T hT s)

/-- Strong operator convergence `G_n h → G_∞ h` for every `h : H^m`. -/
theorem tendsto_shortingGramOp_apply (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    {m : ℕ} (s : Fin m → S) (h : SampleSpace H m) :
    Tendsto (fun n ↦ shortingGramOp K T s n h) atTop (𝓝 (shortingLimitGramOp K T hT s h)) := by
  have hrew : (fun n ↦ shortingGramOp K T s n h) =
      fun n ↦ (samplingOp K s).adjoint (shortingSeq T n (samplingOp K s h)) := by
    ext n
    simp [shortingGramOp_eq_adjoint_conj]
  rw [hrew, shortingLimitGramOp_eq_adjoint_conj, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  exact ((samplingOp K s).adjoint.continuous.tendsto _).comp
    (tendsto_shortingSeq_apply T hT (samplingOp K s h))

/-- Positivity of each residual Gram operator: `0 ≤ shortingResidualGramOp K T s k`. -/
theorem shortingResidualGramOp_nonneg (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    {m : ℕ} (s : Fin m → S) (k : ℕ) :
    0 ≤ shortingResidualGramOp K T s k := by
  rw [shortingResidualGramOp_eq_adjoint_conj, ContinuousLinearMap.nonneg_iff_isPositive]
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (shortingResidualOp_nonneg T hT k)).adjoint_conj (samplingOp K s)

/-- Single-step Gram increment identity `G_k - G_{k+1} = ΔG^{(k)}`. -/
theorem shortingGramOp_sub_succ (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    {m : ℕ} (s : Fin m → S) (k : ℕ) :
    shortingGramOp K T s k - shortingGramOp K T s (k + 1) = shortingResidualGramOp K T s k := by
  ext h i
  simp [shortingGramOp_eq_adjoint_conj, shortingResidualGramOp_eq_adjoint_conj,
    ← shortingSeq_sub_succ T hT k]

/-- Telescoping finite Gram decomposition `G_0 - G_N = ∑ k ∈ Finset.range N, ΔG^{(k)}`. -/
theorem shortingGramOp_zero_sub_eq_sum (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    {m : ℕ} (s : Fin m → S) (N : ℕ) :
    shortingGramOp K T s 0 - shortingGramOp K T s N =
      ∑ k ∈ Finset.range N, shortingResidualGramOp K T s k := by
  have hsum : ∑ k ∈ Finset.range N, shortingResidualGramOp K T s k =
      ∑ k ∈ Finset.range N, (shortingGramOp K T s k - shortingGramOp K T s (k + 1)) :=
    Finset.sum_congr rfl fun k _ ↦ (shortingGramOp_sub_succ K T hT s k).symm
  rw [hsum, Finset.sum_range_sub' (shortingGramOp K T s) N]

/-- Strong series decomposition of the Gram defect `(G_0 - G_∞) h = ∑_{k=0}^∞ ΔG^{(k)} h`. -/
theorem hasSum_shortingResidualGramOp_apply (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    {m : ℕ} (s : Fin m → S) (h : SampleSpace H m) :
    HasSum (fun k ↦ shortingResidualGramOp K T s k h)
      ((shortingGramOp K T s 0 - shortingLimitGramOp K T hT s) h) := by
  have hrew : (fun k ↦ shortingResidualGramOp K T s k h) =
      fun k ↦ (samplingOp K s).adjoint (shortingResidualOp T k (samplingOp K s h)) := by
    ext k
    simp [shortingResidualGramOp_eq_adjoint_conj]
  have htarget : ((shortingGramOp K T s 0 - shortingLimitGramOp K T hT s) h) =
      (samplingOp K s).adjoint ((1 - shortingLimit T hT) (samplingOp K s h)) := by
    simp [shortingGramOp_eq_adjoint_conj, shortingLimitGramOp_eq_adjoint_conj]
  rw [hrew, htarget]
  exact (hasSum_shortingResidualOp_apply T hT (samplingOp K s h)).mapL (samplingOp K s).adjoint

end GramEvolution

/-! ### 2. Extended RKHS norms and dynamic Aronszajn inclusion -/

section DynamicRKHSGeometry

variable {𝕜 S H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Stepwise monotonicity of extended RKHS norms: for any fixed feature vector
`u : RKHS.OfKernel K`, the section `t ↦ V(t)† u` has nondecreasing extended RKHS norm
`‖f‖_{K_n} ≤ ‖f‖_{K_{n+1}}`. -/
theorem extNorm_shortingKernel_mono (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    (u : RKHS.OfKernel K) (n : ℕ) :
    RKHS.extNorm (shortingKernel K T n) (fun t ↦ (RKHS.canonicalFeatureMap K t).adjoint u) ≤
      RKHS.extNorm (shortingKernel K T (n + 1))
        (fun t ↦ (RKHS.canonicalFeatureMap K t).adjoint u) :=
  RKHS.extNorm_antitone_of_kernel_le (shortingKernel_loewner_antitone K T hT n) _

/-- Monotonicity of extended RKHS norms along arbitrary steps `m ≤ n` for any function
`g : S → H`. -/
theorem extNorm_shortingKernel_le_of_le (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    {m n : ℕ} (hmn : m ≤ n) (g : S → H) :
    RKHS.extNorm (shortingKernel K T m) g ≤ RKHS.extNorm (shortingKernel K T n) g := by
  refine RKHS.extNorm_antitone_of_kernel_le ?_ g
  rw [shortingKernel_def, shortingKernel_def]
  exact RKHS.featureConj_loewner_mono (RKHS.canonicalFeatureMap K)
    (shortingSeq_antitone T hT hmn)

/-- Exact extended RKHS norm formula on the square-root range closure: for
`w ∈ (R_n^{1/2}).range.topologicalClosure`, `‖t ↦ V(t)† (R_n^{1/2} w)‖_{K_n} = ‖w‖₊`. -/
theorem extNorm_shortingKernel_posSqrt (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    (n : ℕ) {w : RKHS.OfKernel K}
    (hw : w ∈ (shortingSeq T n).posSqrt.range.topologicalClosure) :
    RKHS.extNorm (shortingKernel K T n)
      (fun t ↦ (RKHS.canonicalFeatureMap K t).adjoint ((shortingSeq T n).posSqrt w)) =
      (‖w‖₊ : ℝ≥0∞) := by
  rw [shortingKernel_def]
  exact RKHS.extNorm_featureEval_posSqrt (RKHS.canonicalFeatureMap K)
    (RKHS.denseRange_finsuppLsum_canonicalFeatureMap K) (shortingSeq_nonneg T hT n) hw

/-- Finiteness characterization of the extended RKHS norm along the shorting trajectory:
`‖t ↦ V(t)† u‖_{K_n} < ⊤` if and only if `u ∈ range R_n^{1/2}`. -/
theorem extNorm_shortingKernel_lt_top_iff_mem_range_posSqrt
    (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    (n : ℕ) [Fact (shortingKernel K T n).PosSemidef] (u : RKHS.OfKernel K) :
    RKHS.extNorm (shortingKernel K T n)
      (fun t ↦ (RKHS.canonicalFeatureMap K t).adjoint u) < ⊤ ↔
      u ∈ LinearMap.range ((shortingSeq T n).posSqrt :
        RKHS.OfKernel K →ₗ[𝕜] RKHS.OfKernel K) := by
  let Rn := shortingSeq T n
  have hRn : 0 ≤ Rn := shortingSeq_nonneg T hT n
  let V := RKHS.canonicalFeatureMap K
  constructor
  · intro hlt
    obtain ⟨f, hf⟩ := (RKHS.extNorm_lt_top_iff (shortingKernel K T n) _).mp hlt
    let Kn := shortingKernel K T n
    let E : (S →₀ H) →ₗ[𝕜] RKHS.OfKernel Kn :=
      Finsupp.lsum 𝕜 fun s ↦ (RKHS.canonicalFeatureMap Kn s).toLinearMap
    let F : (S →₀ H) →ₗ[𝕜] RKHS.OfKernel K :=
      Finsupp.lsum 𝕜 fun s ↦ (Rn.posSqrt ∘L V s).toLinearMap
    have hdense : DenseRange E := RKHS.denseRange_finsuppLsum_canonicalFeatureMap Kn
    have hinner_eq (vv₁ vv₂ : S →₀ H) : ⟪F vv₁, F vv₂⟫_𝕜 = ⟪E vv₁, E vv₂⟫_𝕜 := by
      change ⟪vv₁.sum fun s h ↦ Rn.posSqrt (V s h), vv₂.sum fun s' h' ↦ Rn.posSqrt (V s' h')⟫_𝕜 =
        ⟪vv₁.sum fun s h ↦ RKHS.canonicalFeatureMap Kn s h,
          vv₂.sum fun s' h' ↦ RKHS.canonicalFeatureMap Kn s' h'⟫_𝕜
      rw [Finsupp.sum_inner, Finsupp.sum_inner]
      refine Finsupp.sum_congr fun s _ ↦ ?_
      rw [Finsupp.inner_sum, Finsupp.inner_sum]
      refine Finsupp.sum_congr fun s' _ ↦ ?_
      calc ⟪Rn.posSqrt (V s (vv₁ s)), Rn.posSqrt (V s' (vv₂ s'))⟫_𝕜
          = ⟪(Rn.posSqrt).adjoint (Rn.posSqrt (V s (vv₁ s))), V s' (vv₂ s')⟫_𝕜 :=
            (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
        _ = ⟪Rn.posSqrt (Rn.posSqrt (V s (vv₁ s))), V s' (vv₂ s')⟫_𝕜 := by
            rw [ContinuousLinearMap.adjoint_posSqrt]
        _ = ⟪Rn (V s (vv₁ s)), V s' (vv₂ s')⟫_𝕜 := by
            rw [ContinuousLinearMap.posSqrt_posSqrt_apply hRn]
        _ = ⟪(V s').adjoint (Rn (V s (vv₁ s))), vv₂ s'⟫_𝕜 :=
            (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
        _ = ⟪Kn s' s (vv₁ s), vv₂ s'⟫_𝕜 := by
            simp [Kn, shortingKernel_def, V, Rn]
        _ = ⟪(RKHS.canonicalFeatureMap Kn s').adjoint
              (RKHS.canonicalFeatureMap Kn s (vv₁ s)), vv₂ s'⟫_𝕜 := by
            rw [← RKHS.canonicalFeatureMap_adjoint_comp Kn s' s, ContinuousLinearMap.comp_apply]
        _ = ⟪RKHS.canonicalFeatureMap Kn s (vv₁ s),
              RKHS.canonicalFeatureMap Kn s' (vv₂ s')⟫_𝕜 :=
            ContinuousLinearMap.adjoint_inner_left _ _ _
    have hnorm_eq (vv : S →₀ H) : ‖F vv‖ = ‖E vv‖ := by
      have hsq : ‖F vv‖ ^ 2 = ‖E vv‖ ^ 2 := by
        rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), ← inner_self_eq_norm_sq (𝕜 := 𝕜), hinner_eq]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    let Φ : RKHS.OfKernel Kn →L[𝕜] RKHS.OfKernel K := F.extendOfNorm E
    have hΦ_bound : ∀ vv : S →₀ H, ‖F vv‖ ≤ 1 * ‖E vv‖ := fun vv ↦ by
      rw [one_mul, hnorm_eq]
    have hΦ_apply (vv : S →₀ H) : Φ (E vv) = F vv :=
      LinearMap.extendOfNorm_eq hdense ⟨1, hΦ_bound⟩ vv
    have hΦ_inner (x y : RKHS.OfKernel Kn) : ⟪Φ x, Φ y⟫_𝕜 = ⟪x, y⟫_𝕜 := by
      have h1 (vv : S →₀ H) (z : RKHS.OfKernel Kn) : ⟪Φ (E vv), Φ z⟫_𝕜 = ⟪E vv, z⟫_𝕜 := by
        have heq : (fun w : RKHS.OfKernel Kn ↦ ⟪Φ (E vv), Φ w⟫_𝕜) =
            (fun w : RKHS.OfKernel Kn ↦ ⟪E vv, w⟫_𝕜) :=
          hdense.equalizer (continuous_const.inner Φ.continuous)
            (continuous_const.inner continuous_id)
            (funext fun vv' ↦ by
              dsimp only [Function.comp_apply]
              rw [hΦ_apply, hΦ_apply, hinner_eq])
        exact congrFun heq z
      have heq : (fun w : RKHS.OfKernel Kn ↦ ⟪Φ w, Φ y⟫_𝕜) =
          (fun w : RKHS.OfKernel Kn ↦ ⟪w, y⟫_𝕜) :=
        hdense.equalizer (Φ.continuous.inner continuous_const)
          (continuous_id.inner continuous_const)
          (funext fun vv ↦ h1 vv y)
      exact congrFun heq x
    refine ⟨Φ f, ?_⟩
    change Rn.posSqrt (Φ f) = u
    refine RKHS.ext fun t ↦ ext_inner_left 𝕜 fun h ↦ ?_
    have hΦ_ker : Φ (RKHS.canonicalFeatureMap Kn t h) = Rn.posSqrt (V t h) := by
      have hE1 : E (Finsupp.single t h) = RKHS.canonicalFeatureMap Kn t h := by simp [E]
      have hF1 : F (Finsupp.single t h) = Rn.posSqrt (V t h) := by simp [F]
      rw [← hE1, hΦ_apply, hF1]
    calc ⟪h, (Rn.posSqrt (Φ f)) t⟫_𝕜
        = ⟪V t h, Rn.posSqrt (Φ f)⟫_𝕜 := by
          dsimp only [V]
          rw [RKHS.canonicalFeatureMap_def, RKHS.kerFun_inner]
      _ = ⟪(Rn.posSqrt).adjoint (V t h), Φ f⟫_𝕜 :=
          (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
      _ = ⟪Rn.posSqrt (V t h), Φ f⟫_𝕜 := by
          rw [ContinuousLinearMap.adjoint_posSqrt]
      _ = ⟪Φ (RKHS.canonicalFeatureMap Kn t h), Φ f⟫_𝕜 := by rw [hΦ_ker]
      _ = ⟪RKHS.canonicalFeatureMap Kn t h, f⟫_𝕜 := hΦ_inner _ _
      _ = ⟪h, f t⟫_𝕜 := by rw [RKHS.canonicalFeatureMap_def, RKHS.kerFun_inner]
      _ = ⟪h, (V t).adjoint u⟫_𝕜 := by rw [congrFun hf t]
      _ = ⟪V t h, u⟫_𝕜 := ContinuousLinearMap.adjoint_inner_right _ _ _
      _ = ⟪h, u t⟫_𝕜 := by
          dsimp only [V]
          rw [RKHS.canonicalFeatureMap_def, RKHS.kerFun_inner]
  · rintro ⟨w, hw⟩
    let C : Submodule 𝕜 (RKHS.OfKernel K) :=
      (Rn.posSqrt : RKHS.OfKernel K →ₗ[𝕜] RKHS.OfKernel K).range.topologicalClosure
    let w₁ : RKHS.OfKernel K := C.starProjection w
    have hw₁_mem : w₁ ∈ C := C.starProjection_apply_mem w
    have hw₂_orth : w - w₁ ∈ Cᗮ := C.sub_starProjection_mem_orthogonal w
    have hw₂_zero : Rn.posSqrt (w - w₁) = 0 := by
      refine ext_inner_left 𝕜 fun x ↦ ?_
      have hx_mem : Rn.posSqrt x ∈ C :=
        Submodule.le_topologicalClosure _ ⟨x, rfl⟩
      rw [inner_zero_right, ← ContinuousLinearMap.adjoint_inner_left,
        ContinuousLinearMap.adjoint_posSqrt]
      exact (Submodule.mem_orthogonal C (w - w₁)).mp hw₂_orth (Rn.posSqrt x) hx_mem
    have hw₁_eq : Rn.posSqrt w₁ = u := by
      have hsub : Rn.posSqrt w - Rn.posSqrt w₁ = 0 := by
        simpa [map_sub] using hw₂_zero
      rw [← sub_eq_zero.mp hsub]
      exact hw
    have hnorm := extNorm_shortingKernel_posSqrt K T hT n hw₁_mem
    change RKHS.extNorm (shortingKernel K T n) (fun t ↦ (V t).adjoint (Rn.posSqrt w₁)) =
      (‖w₁‖₊ : ℝ≥0∞) at hnorm
    rw [hw₁_eq] at hnorm
    rw [hnorm]
    exact ENNReal.coe_lt_top

/-- Aronszajn inclusion along shorting steps: every element `f₁ : RKHS.OfKernel (shortingKernel
K T (n + 1))` is represented by a unique `f₀ : RKHS.OfKernel (shortingKernel K T n)` with
`∀ t, f₀ t = f₁ t` and `‖f₀‖ ≤ ‖f₁‖`. -/
theorem existsUnique_of_mem_shortingKernel_succ (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    (n : ℕ) [Fact (shortingKernel K T n).PosSemidef]
    [Fact (shortingKernel K T (n + 1)).PosSemidef]
    (f₁ : RKHS.OfKernel (shortingKernel K T (n + 1))) :
    ∃! f₀ : RKHS.OfKernel (shortingKernel K T n), (∀ t, f₀ t = f₁ t) ∧ ‖f₀‖ ≤ ‖f₁‖ :=
  RKHS.existsUnique_coe_eq_and_norm_le_of_kernel_le
    (shortingKernel_loewner_antitone K T hT n) f₁

end DynamicRKHSGeometry

end Papers.arxiv_2512_04874
