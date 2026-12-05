module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isin M. Balci, Efstathios Bakolas,
   "Constrained Multi-Modal Density Control of Linear Systems via Covariance Steering Theory",
   arXiv:2501.02866v1, https://arxiv.org/abs/2501.02866. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.OrthogonalProcrustes
public import PaperLib.MeasureTheory.OptimalTransport.GaussianBures

/-!
# Semidefinite Programming Lemmas for Covariance and Multi-Modal Density Steering

Matrix-analytic orthogonal factorization, nuclear-norm semidefinite programming (SDP)
representations, repaired block-SDP equivalences with an explicit non-symmetric counterexample,
and two-sided covariance and Bures–Wasserstein SDP epigraph characterizations for
`arXiv:2501.02866v1` under standard Lean axioms.

## Main declarations

- **Orthogonal equivalence of equal Gram products**:
  `Papers.arxiv_2501_02866.mul_transpose_eq_iff_exists_orthogonal_mul`.
- **Nuclear-norm SDP variational characterization and uniqueness**:
  `Papers.arxiv_2501_02866.nucNormSdpFeasible`,
  `Papers.arxiv_2501_02866.nucNormSdpFeasible_def`,
  `Papers.arxiv_2501_02866.mem_nucNormSdpFeasible_iff`,
  `Papers.arxiv_2501_02866.isLeast_trace_nucNormSdpFeasible`,
  `Papers.arxiv_2501_02866.existsUnique_isMinOn_trace_nucNormSdpFeasible_of_isUnit_det`.
- **Block-SDP congruence, repaired equivalences, and non-symmetric counterexample**:
  `Papers.arxiv_2501_02866.sdpLeftFeasible`,
  `Papers.arxiv_2501_02866.sdpRightAAtFeasible`,
  `Papers.arxiv_2501_02866.sdpRightAtAFeasible`,
  `Papers.arxiv_2501_02866.isLeast_trace_sdpLeftFeasible`,
  `Papers.arxiv_2501_02866.isLeast_trace_sdpRightAtAFeasible`,
  `Papers.arxiv_2501_02866.isLeast_trace_sdpRightAAtFeasible`,
  `Papers.arxiv_2501_02866.mem_sdpLeftFeasible_mul_inv_iff`,
  `Papers.arxiv_2501_02866.sdpLeft_equiv_sdpRightAtA_of_isUnit_det`,
  `Papers.arxiv_2501_02866.isLeast_trace_sdpRightAAtFeasible_of_isSymm`,
  `Papers.arxiv_2501_02866.sInf_trace_sdpLeft_eq_sdpRightAAt_of_isSymm`,
  `Papers.arxiv_2501_02866.nuclearNorm_sq_fin_two`,
  `Papers.arxiv_2501_02866.lemma2_nonsymmetric_counterexample`.
- **Two-sided covariance SDP and Bures–Wasserstein SDP epigraph**:
  `Papers.arxiv_2501_02866.twoSidedSdpFeasible`,
  `Papers.arxiv_2501_02866.twoSidedSdpFeasible_def`,
  `Papers.arxiv_2501_02866.mem_twoSidedSdpFeasible_iff`,
  `Papers.arxiv_2501_02866.isLeast_trace_add_transpose_twoSidedSdpFeasible`,
  `Papers.arxiv_2501_02866.isLeast_bures_sdp_epigraph`.

## Source correspondence

- Section 3, Proposition 2 (`\eqref{eq:prop-opt-cov-steer-rewritten-constr-cov}`):
  `mul_transpose_eq_iff_exists_orthogonal_mul`.
- Section 3, Lemma 1:
  `nucNormSdpFeasible`, `isLeast_trace_nucNormSdpFeasible`,
  `existsUnique_isMinOn_trace_nucNormSdpFeasible_of_isUnit_det`.
- Section 3, Lemma 2:
  `sdpLeftFeasible`, `sdpRightAAtFeasible`, `sdpRightAtAFeasible`,
  `isLeast_trace_sdpLeftFeasible`, `isLeast_trace_sdpRightAtAFeasible`,
  `isLeast_trace_sdpRightAAtFeasible`, `sdpLeft_equiv_sdpRightAtA_of_isUnit_det`,
  `isLeast_trace_sdpRightAAtFeasible_of_isSymm`,
  `sInf_trace_sdpLeft_eq_sdpRightAAt_of_isSymm`, `lemma2_nonsymmetric_counterexample`.
- Section 3, Corollary 1 and Section 5,
  Theorems 2–4 (`\label{theorem:soft-to-bilinear}`,
  `\eqref{eq:softBilinear-constr2}`–`\eqref{eq:softBilinear-constr5}`):
  `twoSidedSdpFeasible`, `isLeast_trace_add_transpose_twoSidedSdpFeasible`,
  `isLeast_bures_sdp_epigraph`.

## Formalization notes

- **Statement discrepancy in Lemma 2 (`\label{lemma:spd-equivalent-form}`, `arXiv:2501.02866v1`)**:
  Under the change of variables $L = A Y A^{-1}$ for non-singular $A \in \mathbb{R}^{n \times n}$
  and $M \in \mathbb{S}^n_{++}$, the Schur complement $M - A^{-1} L L^\top A^{-\top} \succeq 0$
  becomes $M - Y A^{-1} A^{-\top} Y^\top = M - Y (A^\top A)^{-1} Y^\top \succeq 0$, so the
  bottom-right block of the transformed SDP is $A^\top A$ (`sdpRightAtAFeasible`, minimum value
  $-\lVert A M^{1/2} \rVert_*$) rather than $A A^\top$ (`sdpRightAAtFeasible`, minimum value
  $-\lVert A^\top M^{1/2} \rVert_*$). For non-symmetric $A$, the two optimal values differ in
  general (`lemma2_nonsymmetric_counterexample`). When $A$ is symmetric (`A.IsSymm`), as in
  Corollary 1 where $A = \Sigma_0^{1/2}$, one has
  $A^\top A = A A^\top$ and the stated SDP equivalence holds without change
  (`sInf_trace_sdpLeft_eq_sdpRightAAt_of_isSymm`).
-/

@[expose] public section

noncomputable section

open scoped Matrix InnerProductSpace MatrixOrder ComplexOrder

namespace Papers.arxiv_2501_02866

/-! ### Private Helpers -/

section Helpers

section SqrtHelpers

attribute [local instance] Classical.decEq

private lemma sqrt_transpose_eq {ι : Type*} [Fintype ι] (S : Matrix ι ι ℝ) :
    (CFC.sqrt S)ᵀ = CFC.sqrt S := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq

private lemma sqrt_mul_transpose_self {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) : CFC.sqrt S * (CFC.sqrt S)ᵀ = S := by
  rw [sqrt_transpose_eq]; exact CFC.sqrt_mul_sqrt_self S hS.nonneg

end SqrtHelpers

open scoped Matrix.Norms.L2Operator in
private lemma posSemidef_fromBlocks_iff_exists_contraction {ι : Type*} [Fintype ι]
    [DecidableEq ι] (L M C : Matrix ι ι ℝ) :
    (Matrix.fromBlocks (L * Lᵀ) C Cᵀ (M * Mᵀ)).PosSemidef ↔
      ∃ P : Matrix ι ι ℝ, ‖P‖ ≤ 1 ∧ C = L * P * Mᵀ := by
  refine ⟨MeasureTheory.exists_contraction_of_posSemidef_fromBlocks L M, ?_⟩
  rintro ⟨P, hP, rfl⟩
  have h1 := (Matrix.posSemidef_fromBlocks_one_iff_opNorm_le_one P).mpr hP
  have hconj := h1.mul_mul_conjTranspose_same (Matrix.fromBlocks L 0 0 M)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.fromBlocks_transpose,
    Matrix.transpose_zero, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc] using hconj

private lemma isLeast_trace_fromBlocks_gram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L M : Matrix ι ι ℝ) :
    IsLeast (Matrix.trace '' {C : Matrix ι ι ℝ |
      (Matrix.fromBlocks (L * Lᵀ) C Cᵀ (M * Mᵀ)).PosSemidef})
      (-Matrix.nuclearNorm (Mᵀ * L)) := by
  open scoped Matrix.Norms.L2Operator in
  refine ⟨?_, ?_⟩
  · obtain ⟨Q, _, hQmax⟩ := Matrix.exists_orthogonal_mem_traceMaximizerSet (Mᵀ * L)
    rw [Matrix.mem_traceMaximizerSet_iff] at hQmax
    refine ⟨L * (-Q) * Mᵀ, ?_, ?_⟩
    · exact (posSemidef_fromBlocks_iff_exists_contraction L M _).mpr
        ⟨-Q, by simpa only [norm_neg] using hQmax.1, rfl⟩
    · rw [Matrix.trace_mul_comm (L * (-Q)) Mᵀ, ← Matrix.mul_assoc, Matrix.mul_neg,
        Matrix.trace_neg, hQmax.2]
  · rintro _ ⟨C, hC, rfl⟩
    obtain ⟨P, hP, rfl⟩ := (posSemidef_fromBlocks_iff_exists_contraction L M C).mp hC
    rw [Matrix.trace_mul_comm (L * P) Mᵀ, ← Matrix.mul_assoc]
    have habs := Matrix.abs_trace_mul_le_nuclearNorm_of_opNorm_le_one (C := Mᵀ * L) hP
    linarith [(abs_le.mp habs).1]

end Helpers

/-! ### 1. Orthogonal Equivalence of Equal Gram Products -/

section OrthogonalGram

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Two square real matrices `F` and `G` satisfy `F * Fᵀ = G * Gᵀ` if and only if `F = G * T` for
some real orthogonal matrix `T` (`T * Tᵀ = 1`), including when `F` and `G` are singular. -/
theorem mul_transpose_eq_iff_exists_orthogonal_mul (F G : Matrix ι ι ℝ) :
    F * Fᵀ = G * Gᵀ ↔ ∃ T : Matrix ι ι ℝ, T * Tᵀ = 1 ∧ F = G * T := by
  constructor
  · intro hFG
    open scoped Matrix.Norms.Frobenius in
    have hleast := Matrix.isLeast_frobenius_sub_sq_orthogonal_eq_gaussianWassersteinSq F G
    have hF_psd : (F * Fᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose F
    rw [← hFG, MeasureTheory.gaussianWassersteinSq_self hF_psd] at hleast
    obtain ⟨T, hT, hsq⟩ := hleast.1
    have hzero : F - G * T = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    exact ⟨T, mul_eq_one_comm.mp hT, sub_eq_zero.mp hzero⟩
  · rintro ⟨T, hT, rfl⟩
    calc (G * T) * (G * T)ᵀ = G * (T * Tᵀ) * Gᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = G * Gᵀ := by rw [hT, Matrix.mul_one]

end OrthogonalGram

/-! ### 2. Nuclear-Norm Semidefinite Program -/

section NucNormSdp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Feasible set `{L | (Matrix.fromBlocks (Ω * Ωᵀ) L Lᵀ 1).PosSemidef}` of the nuclear-norm
semidefinite program. -/
def nucNormSdpFeasible (Ω : Matrix ι ι ℝ) : Set (Matrix ι ι ℝ) :=
  {L | (Matrix.fromBlocks (Ω * Ωᵀ) L Lᵀ 1).PosSemidef}

/-- Definitional expansion of `nucNormSdpFeasible`. -/
theorem nucNormSdpFeasible_def (Ω : Matrix ι ι ℝ) :
    nucNormSdpFeasible Ω = {L | (Matrix.fromBlocks (Ω * Ωᵀ) L Lᵀ 1).PosSemidef} := rfl

@[simp, grind =]
theorem mem_nucNormSdpFeasible_iff {Ω L : Matrix ι ι ℝ} :
    L ∈ nucNormSdpFeasible Ω ↔ (Matrix.fromBlocks (Ω * Ωᵀ) L Lᵀ 1).PosSemidef := by rfl

/-- For every square real matrix `Ω`, the minimum value of `Matrix.trace` over
`nucNormSdpFeasible Ω` is `-Matrix.nuclearNorm Ω`. -/
theorem isLeast_trace_nucNormSdpFeasible (Ω : Matrix ι ι ℝ) :
    IsLeast (Matrix.trace '' nucNormSdpFeasible Ω) (-Matrix.nuclearNorm Ω) := by
  simpa only [nucNormSdpFeasible_def, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul] using
    isLeast_trace_fromBlocks_gram Ω (1 : Matrix ι ι ℝ)

end NucNormSdp

section NucNormSdpUnique

/-- When `Ω` is non-singular (`IsUnit Ω.det`), the nuclear-norm SDP admits a unique optimal
matrix `L ∈ nucNormSdpFeasible Ω` minimizing `Matrix.trace`. -/
theorem existsUnique_isMinOn_trace_nucNormSdpFeasible_of_isUnit_det {n : ℕ}
    {Ω : Matrix (Fin n) (Fin n) ℝ} (hΩ : IsUnit Ω.det) :
    ∃! L : Matrix (Fin n) (Fin n) ℝ,
      L ∈ nucNormSdpFeasible Ω ∧ IsMinOn Matrix.trace (nucNormSdpFeasible Ω) L := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨Q, _, hQset⟩ :=
    Matrix.exists_orthogonal_traceMaximizerSet_eq_singleton_of_det_ne_zero hΩ.ne_zero
  have hQmem : Q ∈ Matrix.traceMaximizerSet Ω := hQset ▸ Set.mem_singleton Q
  rw [Matrix.mem_traceMaximizerSet_iff] at hQmem
  have hleast := isLeast_trace_nucNormSdpFeasible Ω
  refine ⟨Ω * (-Q), ⟨?_, ?_⟩, ?_⟩
  · have hblk := (posSemidef_fromBlocks_iff_exists_contraction Ω 1 (Ω * (-Q) * 1ᵀ)).mpr
      ⟨-Q, by simpa only [norm_neg] using hQmem.1, rfl⟩
    simpa only [mem_nucNormSdpFeasible_iff, Matrix.transpose_one, Matrix.mul_one] using hblk
  · intro M hM
    change (Ω * (-Q)).trace ≤ M.trace
    rw [Matrix.mul_neg, Matrix.trace_neg, hQmem.2]
    exact hleast.2 ⟨M, hM, rfl⟩
  · rintro L ⟨hL_feas, hL_min⟩
    have hL_tr : L.trace = -Matrix.nuclearNorm Ω := by
      refine le_antisymm ?_ (hleast.2 ⟨L, hL_feas, rfl⟩)
      obtain ⟨L₀, hL₀_feas, hL₀_eq⟩ := hleast.1
      exact (hL_min hL₀_feas).trans_eq hL₀_eq
    have hblk :
        (Matrix.fromBlocks (Ω * Ωᵀ) L Lᵀ (1 * (1 : Matrix (Fin n) (Fin n) ℝ)ᵀ)).PosSemidef := by
      simpa only [mem_nucNormSdpFeasible_iff, Matrix.transpose_one, Matrix.mul_one] using hL_feas
    obtain ⟨P, hP_norm, hLP⟩ := MeasureTheory.exists_contraction_of_posSemidef_fromBlocks Ω 1 hblk
    rw [Matrix.transpose_one, Matrix.mul_one] at hLP
    have hnegP : -P ∈ Matrix.traceMaximizerSet Ω := by
      rw [Matrix.mem_traceMaximizerSet_iff]
      refine ⟨by simpa only [norm_neg] using hP_norm, ?_⟩
      rw [Matrix.mul_neg, Matrix.trace_neg, ← hLP, hL_tr, neg_neg]
    rw [hQset, Set.mem_singleton_iff] at hnegP
    have hPQ : P = -Q := by rw [← hnegP, neg_neg]
    rw [hLP, hPQ]

end NucNormSdpUnique

/-! ### 3. Repaired Block-SDP Equivalences and Non-Symmetric Counterexample -/

section SdpRightDefs

variable {ι : Type*} [Fintype ι]

/-- Feasible set `{L | (Matrix.fromBlocks M L Lᵀ (A * Aᵀ)).PosSemidef}` with bottom-right block
`A * Aᵀ`. -/
def sdpRightAAtFeasible (A M : Matrix ι ι ℝ) : Set (Matrix ι ι ℝ) :=
  {L | (Matrix.fromBlocks M L Lᵀ (A * Aᵀ)).PosSemidef}

/-- Definitional expansion of `sdpRightAAtFeasible`. -/
theorem sdpRightAAtFeasible_def (A M : Matrix ι ι ℝ) :
    sdpRightAAtFeasible A M = {L | (Matrix.fromBlocks M L Lᵀ (A * Aᵀ)).PosSemidef} := rfl

@[simp, grind =]
theorem mem_sdpRightAAtFeasible_iff {A M L : Matrix ι ι ℝ} :
    L ∈ sdpRightAAtFeasible A M ↔ (Matrix.fromBlocks M L Lᵀ (A * Aᵀ)).PosSemidef := by rfl

/-- Feasible set `{L | (Matrix.fromBlocks M L Lᵀ (Aᵀ * A)).PosSemidef}` with bottom-right block
`Aᵀ * A`. -/
def sdpRightAtAFeasible (A M : Matrix ι ι ℝ) : Set (Matrix ι ι ℝ) :=
  {L | (Matrix.fromBlocks M L Lᵀ (Aᵀ * A)).PosSemidef}

/-- Definitional expansion of `sdpRightAtAFeasible`. -/
theorem sdpRightAtAFeasible_def (A M : Matrix ι ι ℝ) :
    sdpRightAtAFeasible A M = {L | (Matrix.fromBlocks M L Lᵀ (Aᵀ * A)).PosSemidef} := rfl

@[simp, grind =]
theorem mem_sdpRightAtAFeasible_iff {A M L : Matrix ι ι ℝ} :
    L ∈ sdpRightAtAFeasible A M ↔ (Matrix.fromBlocks M L Lᵀ (Aᵀ * A)).PosSemidef := by rfl

end SdpRightDefs

section SdpEquivalenceGeneral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Feasible set `{L | (Matrix.fromBlocks (A * M * Aᵀ) L Lᵀ 1).PosSemidef}` with top-left block
`A * M * Aᵀ` and bottom-right block `1`. -/
def sdpLeftFeasible (A M : Matrix ι ι ℝ) : Set (Matrix ι ι ℝ) :=
  {L | (Matrix.fromBlocks (A * M * Aᵀ) L Lᵀ 1).PosSemidef}

/-- Definitional expansion of `sdpLeftFeasible`. -/
theorem sdpLeftFeasible_def (A M : Matrix ι ι ℝ) :
    sdpLeftFeasible A M = {L | (Matrix.fromBlocks (A * M * Aᵀ) L Lᵀ 1).PosSemidef} := rfl

@[simp, grind =]
theorem mem_sdpLeftFeasible_iff {A M L : Matrix ι ι ℝ} :
    L ∈ sdpLeftFeasible A M ↔ (Matrix.fromBlocks (A * M * Aᵀ) L Lᵀ 1).PosSemidef := by rfl

/-- For arbitrary `A` and positive semidefinite `M`, the minimum of `Matrix.trace` over
`sdpLeftFeasible A M` is `-Matrix.nuclearNorm (A * CFC.sqrt M)`. -/
theorem isLeast_trace_sdpLeftFeasible (A : Matrix ι ι ℝ) {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) :
    IsLeast (Matrix.trace '' sdpLeftFeasible A M) (-Matrix.nuclearNorm (A * CFC.sqrt M)) := by
  have hgram : (A * CFC.sqrt M) * (A * CFC.sqrt M)ᵀ = A * M * Aᵀ := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (CFC.sqrt M) (CFC.sqrt M)ᵀ Aᵀ, sqrt_mul_transpose_self hM]
    simp only [Matrix.mul_assoc]
  have hset : sdpLeftFeasible A M = nucNormSdpFeasible (A * CFC.sqrt M) := by
    ext L; simp only [mem_sdpLeftFeasible_iff, mem_nucNormSdpFeasible_iff, hgram]
  rw [hset]
  exact isLeast_trace_nucNormSdpFeasible (A * CFC.sqrt M)

/-- For arbitrary `A` and positive semidefinite `M`, the minimum of `Matrix.trace` over
`sdpRightAtAFeasible A M` (with bottom-right block `Aᵀ * A`) is
`-Matrix.nuclearNorm (A * CFC.sqrt M)`. -/
theorem isLeast_trace_sdpRightAtAFeasible (A : Matrix ι ι ℝ) {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) :
    IsLeast (Matrix.trace '' sdpRightAtAFeasible A M) (-Matrix.nuclearNorm (A * CFC.sqrt M)) := by
  have hset : sdpRightAtAFeasible A M =
      {L | (Matrix.fromBlocks (CFC.sqrt M * (CFC.sqrt M)ᵀ) L Lᵀ (Aᵀ * (Aᵀ)ᵀ)).PosSemidef} := by
    ext L
    simp only [mem_sdpRightAtAFeasible_iff, sqrt_mul_transpose_self hM,
      Matrix.transpose_transpose, Set.mem_ofPred]
  rw [hset]
  simpa only [Matrix.transpose_transpose] using isLeast_trace_fromBlocks_gram (CFC.sqrt M) Aᵀ

/-- For arbitrary `A` and positive semidefinite `M`, the minimum of `Matrix.trace` over
`sdpRightAAtFeasible A M` (with bottom-right block `A * Aᵀ`) is
`-Matrix.nuclearNorm (Aᵀ * CFC.sqrt M)`. -/
theorem isLeast_trace_sdpRightAAtFeasible (A : Matrix ι ι ℝ) {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) :
    IsLeast (Matrix.trace '' sdpRightAAtFeasible A M) (-Matrix.nuclearNorm (Aᵀ * CFC.sqrt M)) := by
  have hset : sdpRightAAtFeasible A M = sdpRightAtAFeasible Aᵀ M := by
    ext L; simp only [mem_sdpRightAAtFeasible_iff, mem_sdpRightAtAFeasible_iff,
      Matrix.transpose_transpose]
  rw [hset]
  exact isLeast_trace_sdpRightAtAFeasible Aᵀ hM

/-- When `A` is symmetric (`A.IsSymm`) and `M` is positive semidefinite, `sdpRightAAtFeasible A M`
attains the minimum `-Matrix.nuclearNorm (A * CFC.sqrt M)`. -/
theorem isLeast_trace_sdpRightAAtFeasible_of_isSymm {A M : Matrix ι ι ℝ}
    (hA_symm : A.IsSymm) (hM : M.PosSemidef) :
    IsLeast (Matrix.trace '' sdpRightAAtFeasible A M) (-Matrix.nuclearNorm (A * CFC.sqrt M)) := by
  have h := isLeast_trace_sdpRightAAtFeasible A hM
  rwa [hA_symm.eq] at h

/-- Block congruence equivalence: for non-singular `A` (`IsUnit A.det`), `A * Y * A⁻¹` belongs to
`sdpLeftFeasible A M` if and only if `Y` belongs to `sdpRightAtAFeasible A M`. -/
theorem mem_sdpLeftFeasible_mul_inv_iff {A : Matrix ι ι ℝ} (hA : IsUnit A.det)
    (M Y : Matrix ι ι ℝ) :
    A * Y * A⁻¹ ∈ sdpLeftFeasible A M ↔ Y ∈ sdpRightAtAFeasible A M := by
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have hAinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA
  have hAtAinvt : (A⁻¹)ᵀ * Aᵀ = 1 := by
    rw [← Matrix.transpose_mul, hAAinv, Matrix.transpose_one]
  constructor
  · intro hL
    have hconj := hL.mul_mul_conjTranspose_same (Matrix.fromBlocks A⁻¹ 0 0 Aᵀ)
    have h11 : A⁻¹ * (A * M * Aᵀ) * (A⁻¹)ᵀ = M := by
      calc A⁻¹ * (A * M * Aᵀ) * (A⁻¹)ᵀ
          = (A⁻¹ * A) * M * (A⁻¹ * A)ᵀ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = M := by rw [hAinvA, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    have h12 : A⁻¹ * (A * Y * A⁻¹) * A = Y := by
      calc A⁻¹ * (A * Y * A⁻¹) * A
          = (A⁻¹ * A) * Y * (A⁻¹ * A) := by simp only [Matrix.mul_assoc]
        _ = Y := by rw [hAinvA, Matrix.one_mul, Matrix.mul_one]
    have h21 : Aᵀ * (A * Y * A⁻¹)ᵀ * (A⁻¹)ᵀ = Yᵀ := by
      have ht := congrArg Matrix.transpose h12
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using ht
    simpa only [mem_sdpRightAtAFeasible_iff, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_transpose,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_one, h11, h12, h21] using hconj
  · intro hR
    have hconj := hR.mul_mul_conjTranspose_same (Matrix.fromBlocks A 0 0 (A⁻¹)ᵀ)
    have h22 : (A⁻¹)ᵀ * (Aᵀ * A) * A⁻¹ = 1 := by
      calc (A⁻¹)ᵀ * (Aᵀ * A) * A⁻¹
          = ((A⁻¹)ᵀ * Aᵀ) * (A * A⁻¹) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hAtAinvt, hAAinv, Matrix.one_mul]
    have h21 : (A⁻¹)ᵀ * Yᵀ * Aᵀ = (A * Y * A⁻¹)ᵀ := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    simpa only [mem_sdpLeftFeasible_iff, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_transpose,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      h22, h21] using hconj

end SdpEquivalenceGeneral

section SdpEquivalenceFin

/-- For non-singular `A` (`IsUnit A.det`) and positive definite `M` (`M.PosDef`), the similarity
transformation `Y ↦ A * Y * A⁻¹` maps `sdpRightAtAFeasible A M` bijectively onto
`sdpLeftFeasible A M` while preserving `Matrix.trace`, and both semidefinite programs attain the
common minimum `-Matrix.nuclearNorm (A * CFC.sqrt M)`. -/
theorem sdpLeft_equiv_sdpRightAtA_of_isUnit_det {n : ℕ} {A M : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A.det) (hM : M.PosDef) :
    Set.BijOn (fun Y ↦ A * Y * A⁻¹) (sdpRightAtAFeasible A M) (sdpLeftFeasible A M) ∧
      (∀ Y : Matrix (Fin n) (Fin n) ℝ, (A * Y * A⁻¹).trace = Y.trace) ∧
      IsLeast (Matrix.trace '' sdpLeftFeasible A M) (-Matrix.nuclearNorm (A * CFC.sqrt M)) ∧
      IsLeast (Matrix.trace '' sdpRightAtAFeasible A M) (-Matrix.nuclearNorm (A * CFC.sqrt M)) := by
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have hAinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA
  refine ⟨⟨?_, ?_, ?_⟩, fun Y ↦ ?_,
    isLeast_trace_sdpLeftFeasible A hM.posSemidef,
    isLeast_trace_sdpRightAtAFeasible A hM.posSemidef⟩
  · intro Y hY
    exact (mem_sdpLeftFeasible_mul_inv_iff hA M Y).mpr hY
  · intro Y₁ _ Y₂ _ hEq
    dsimp only at hEq
    calc Y₁ = (A⁻¹ * A) * Y₁ * (A⁻¹ * A) := by rw [hAinvA, Matrix.one_mul, Matrix.mul_one]
      _ = A⁻¹ * (A * Y₁ * A⁻¹) * A := by simp only [Matrix.mul_assoc]
      _ = A⁻¹ * (A * Y₂ * A⁻¹) * A := by rw [hEq]
      _ = (A⁻¹ * A) * Y₂ * (A⁻¹ * A) := by simp only [Matrix.mul_assoc]
      _ = Y₂ := by rw [hAinvA, Matrix.one_mul, Matrix.mul_one]
  · intro L hL
    have hY_eq : A * (A⁻¹ * L * A) * A⁻¹ = L := by
      calc A * (A⁻¹ * L * A) * A⁻¹
          = (A * A⁻¹) * L * (A * A⁻¹) := by simp only [Matrix.mul_assoc]
        _ = L := by rw [hAAinv, Matrix.one_mul, Matrix.mul_one]
    refine ⟨A⁻¹ * L * A, ?_, hY_eq⟩
    exact (mem_sdpLeftFeasible_mul_inv_iff hA M (A⁻¹ * L * A)).mp (by rwa [hY_eq])
  · rw [Matrix.trace_mul_comm (A * Y) A⁻¹, ← Matrix.mul_assoc, hAinvA, Matrix.one_mul]

/-- When `A` is symmetric (`A.IsSymm`) and `M` is positive semidefinite, `sdpLeftFeasible A M`
and `sdpRightAAtFeasible A M` have equal optimal trace values. -/
theorem sInf_trace_sdpLeft_eq_sdpRightAAt_of_isSymm {n : ℕ} {A M : Matrix (Fin n) (Fin n) ℝ}
    (hA_symm : A.IsSymm) (hM : M.PosSemidef) :
    sInf (Matrix.trace '' sdpLeftFeasible A M) =
      sInf (Matrix.trace '' sdpRightAAtFeasible A M) := by
  rw [(isLeast_trace_sdpLeftFeasible A hM).csInf_eq,
    (isLeast_trace_sdpRightAAtFeasible_of_isSymm hA_symm hM).csInf_eq]

/-- Closed-form squared nuclear norm of any `2 × 2` real matrix `B`:
`Matrix.nuclearNorm B ^ 2 = (Bᵀ * B).trace + 2 * |B.det|`. -/
theorem nuclearNorm_sq_fin_two (B : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.nuclearNorm B ^ 2 = (Bᵀ * B).trace + 2 * |B.det| := by
  obtain ⟨U, V, σ, hU, hV, hσ, rfl⟩ := Matrix.exists_real_svd B
  have hU_abs : |U.det| = 1 := by
    have hdet := congrArg Matrix.det hU
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at hdet
    exact (sq_eq_one_iff.mp hdet).elim (fun h ↦ by rw [h, abs_one])
      (fun h ↦ by rw [h, abs_neg, abs_one])
  have hV_abs : |V.det| = 1 := by
    have hdet := congrArg Matrix.det hV
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at hdet
    exact (sq_eq_one_iff.mp hdet).elim (fun h ↦ by rw [h, abs_one])
      (fun h ↦ by rw [h, abs_neg, abs_one])
  have hnuc : Matrix.nuclearNorm (U * Matrix.diagonal σ * Vᵀ) = σ 0 + σ 1 := by
    rw [Matrix.nuclearNorm_of_svd hU hV hσ, Fin.sum_univ_two]
  have htr : ((U * Matrix.diagonal σ * Vᵀ)ᵀ * (U * Matrix.diagonal σ * Vᵀ)).trace =
      σ 0 ^ 2 + σ 1 ^ 2 := by
    have hgram : (U * Matrix.diagonal σ * Vᵀ)ᵀ * (U * Matrix.diagonal σ * Vᵀ) =
        V * (Matrix.diagonal σ * Matrix.diagonal σ) * Vᵀ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
      calc V * (Matrix.diagonal σ * Uᵀ) * (U * Matrix.diagonal σ * Vᵀ)
          = V * Matrix.diagonal σ * (Uᵀ * U) * Matrix.diagonal σ * Vᵀ := by
            simp only [Matrix.mul_assoc]
        _ = V * (Matrix.diagonal σ * Matrix.diagonal σ) * Vᵀ := by
            rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hgram, Matrix.trace_mul_comm (V * (Matrix.diagonal σ * Matrix.diagonal σ)) Vᵀ,
      ← Matrix.mul_assoc, hV, Matrix.one_mul, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, Fin.sum_univ_two, sq, sq]
  have hdet : |(U * Matrix.diagonal σ * Vᵀ).det| = σ 0 * σ 1 := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
      Fin.prod_univ_two, abs_mul, abs_mul, hU_abs, hV_abs, one_mul, mul_one,
      abs_of_nonneg (mul_nonneg (hσ 0) (hσ 1))]
  rw [hnuc, htr, hdet]
  ring

/-- Explicit `2 × 2` counterexample with `A = [1, 1; 0, 1]` (`IsUnit A.det`) and
`M = diag(4, 1)` (`M.PosDef`) for which `sdpLeftFeasible A M` and `sdpRightAAtFeasible A M` have
strictly different optimal trace values (`-√10` versus `-√13`). -/
theorem lemma2_nonsymmetric_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = 0 then 1 else if j = 1 then 1 else 0
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (4 : ℝ) else 1
    IsUnit A.det ∧ M.PosDef ∧
      sInf (Matrix.trace '' sdpLeftFeasible A M) ≠
        sInf (Matrix.trace '' sdpRightAAtFeasible A M) := by
  intro A M
  have hAdet : A.det = 1 := by
    rw [Matrix.det_fin_two]
    norm_num [A]
  have hA : IsUnit A.det := by rw [hAdet]; exact isUnit_one
  have hM : M.PosDef := by
    refine Matrix.PosDef.diagonal fun i ↦ ?_
    fin_cases i <;> norm_num
  refine ⟨hA, hM, ?_⟩
  rw [(isLeast_trace_sdpLeftFeasible A hM.posSemidef).csInf_eq,
    (isLeast_trace_sdpRightAAtFeasible A hM.posSemidef).csInf_eq]
  intro heq
  have hnuc_eq : Matrix.nuclearNorm (A * CFC.sqrt M) = Matrix.nuclearNorm (Aᵀ * CFC.sqrt M) :=
    neg_inj.mp heq
  have hsq_eq : Matrix.nuclearNorm (A * CFC.sqrt M) ^ 2 =
      Matrix.nuclearNorm (Aᵀ * CFC.sqrt M) ^ 2 := congrArg (· ^ 2) hnuc_eq
  rw [nuclearNorm_sq_fin_two, nuclearNorm_sq_fin_two] at hsq_eq
  have hdet_eq : |(A * CFC.sqrt M).det| = |(Aᵀ * CFC.sqrt M).det| := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have hS := sqrt_mul_transpose_self hM.posSemidef
  have htr₁ : ((A * CFC.sqrt M)ᵀ * (A * CFC.sqrt M)).trace = 6 := by
    calc ((A * CFC.sqrt M)ᵀ * (A * CFC.sqrt M)).trace
        = ((CFC.sqrt M)ᵀ * (Aᵀ * A) * CFC.sqrt M).trace := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (CFC.sqrt M * (CFC.sqrt M)ᵀ * (Aᵀ * A)).trace := by
          rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = (M * (Aᵀ * A)).trace := by rw [hS]
      _ = 6 := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
            Fin.sum_univ_two, A, M, Matrix.diagonal_apply, Matrix.of_apply]
          norm_num
  have htr₂ : ((Aᵀ * CFC.sqrt M)ᵀ * (Aᵀ * CFC.sqrt M)).trace = 9 := by
    calc ((Aᵀ * CFC.sqrt M)ᵀ * (Aᵀ * CFC.sqrt M)).trace
        = ((CFC.sqrt M)ᵀ * (A * Aᵀ) * CFC.sqrt M).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = (CFC.sqrt M * (CFC.sqrt M)ᵀ * (A * Aᵀ)).trace := by
          rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = (M * (A * Aᵀ)).trace := by rw [hS]
      _ = 9 := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
            Fin.sum_univ_two, A, M, Matrix.diagonal_apply, Matrix.of_apply]
          norm_num
  linarith

end SdpEquivalenceFin

/-! ### 4. Two-Sided Covariance SDP and Bures–Wasserstein SDP Epigraph -/

section TwoSidedSdpDef

variable {ι : Type*} [Fintype ι]

/-- Feasible set `{L | (Matrix.fromBlocks (H * S₂ * Hᵀ) L Lᵀ S₁).PosSemidef}` of the two-sided
covariance semidefinite program. -/
def twoSidedSdpFeasible (H S₂ S₁ : Matrix ι ι ℝ) : Set (Matrix ι ι ℝ) :=
  {L | (Matrix.fromBlocks (H * S₂ * Hᵀ) L Lᵀ S₁).PosSemidef}

/-- Definitional expansion of `twoSidedSdpFeasible`. -/
theorem twoSidedSdpFeasible_def (H S₂ S₁ : Matrix ι ι ℝ) :
    twoSidedSdpFeasible H S₂ S₁ = {L | (Matrix.fromBlocks (H * S₂ * Hᵀ) L Lᵀ S₁).PosSemidef} := rfl

@[simp, grind =]
theorem mem_twoSidedSdpFeasible_iff {H S₂ S₁ L : Matrix ι ι ℝ} :
    L ∈ twoSidedSdpFeasible H S₂ S₁ ↔
      (Matrix.fromBlocks (H * S₂ * Hᵀ) L Lᵀ S₁).PosSemidef := by rfl

end TwoSidedSdpDef

section TwoSidedSdpMin

/-- For any square matrix `H` and positive semidefinite matrices `S₁, S₂`, the minimum value of
`L ↦ (L + Lᵀ).trace` over `twoSidedSdpFeasible H S₂ S₁` is
`-2 * Matrix.nuclearNorm (CFC.sqrt S₁ * H * CFC.sqrt S₂)`. -/
theorem isLeast_trace_add_transpose_twoSidedSdpFeasible {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    IsLeast ((fun L ↦ (L + Lᵀ).trace) '' twoSidedSdpFeasible H S₂ S₁)
      (-2 * Matrix.nuclearNorm (CFC.sqrt S₁ * H * CFC.sqrt S₂)) := by
  have hgram : (H * CFC.sqrt S₂) * (H * CFC.sqrt S₂)ᵀ = H * S₂ * Hᵀ := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (CFC.sqrt S₂) (CFC.sqrt S₂)ᵀ Hᵀ, sqrt_mul_transpose_self hS₂]
    simp only [Matrix.mul_assoc]
  have hset : twoSidedSdpFeasible H S₂ S₁ =
      {L | (Matrix.fromBlocks ((H * CFC.sqrt S₂) * (H * CFC.sqrt S₂)ᵀ) L Lᵀ
        (CFC.sqrt S₁ * (CFC.sqrt S₁)ᵀ)).PosSemidef} := by
    ext L
    simp only [mem_twoSidedSdpFeasible_iff, hgram, sqrt_mul_transpose_self hS₁, Set.mem_ofPred]
  have hbase := isLeast_trace_fromBlocks_gram (H * CFC.sqrt S₂) (CFC.sqrt S₁)
  rw [← hset, sqrt_transpose_eq, ← Matrix.mul_assoc] at hbase
  refine ⟨?_, ?_⟩
  · obtain ⟨L₀, hL₀, htr₀⟩ := hbase.1
    refine ⟨L₀, hL₀, ?_⟩
    dsimp only
    rw [Matrix.trace_add, Matrix.trace_transpose, htr₀]
    ring
  · rintro _ ⟨L, hL, rfl⟩
    have hle := hbase.2 ⟨L, hL, rfl⟩
    dsimp only
    rw [Matrix.trace_add, Matrix.trace_transpose]
    linarith

/-- **Bures–Wasserstein SDP epigraph characterization**: for arbitrary means
`μ₁, μ₂ : EuclideanSpace ℝ (Fin n)` and positive semidefinite covariances `S₁, S₂`, the minimum
of `‖μ₂ - μ₁‖ ^ 2 + S₁.trace + S₂.trace + (Y + Yᵀ).trace` over
`{Y | (fromBlocks S₁ Y Yᵀ S₂).PosSemidef}` equals `TauCeti.gaussianWassersteinSq μ₁ μ₂ S₁ S₂`. -/
theorem isLeast_bures_sdp_epigraph {n : ℕ} (μ₁ μ₂ : EuclideanSpace ℝ (Fin n))
    {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    IsLeast
      ((fun Y : Matrix (Fin n) (Fin n) ℝ ↦
          ‖μ₂ - μ₁‖ ^ 2 + S₁.trace + S₂.trace + (Y + Yᵀ).trace) ''
        {Y | (Matrix.fromBlocks S₁ Y Yᵀ S₂).PosSemidef})
      (TauCeti.gaussianWassersteinSq μ₁ μ₂ S₁ S₂) := by
  have hset : {Y : Matrix (Fin n) (Fin n) ℝ | (Matrix.fromBlocks S₁ Y Yᵀ S₂).PosSemidef} =
      twoSidedSdpFeasible 1 S₁ S₂ := by
    ext Y
    simp only [Set.mem_ofPred, mem_twoSidedSdpFeasible_iff, Matrix.one_mul, Matrix.transpose_one,
      Matrix.mul_one]
  have hbase := isLeast_trace_add_transpose_twoSidedSdpFeasible (1 : Matrix (Fin n) (Fin n) ℝ)
    hS₂ hS₁
  rw [← hset, Matrix.mul_one] at hbase
  have hbures : Matrix.nuclearNorm (CFC.sqrt S₂ * CFC.sqrt S₁) =
      (CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁)).trace := by
    have h1 := Matrix.trace_sqrt_sqrt_mul_transpose_mul_self_eq_nuclearNorm
      (CFC.sqrt S₁) (CFC.sqrt S₂)
    rw [sqrt_mul_transpose_self hS₁, sqrt_mul_transpose_self hS₂] at h1
    rw [← Matrix.nuclearNorm_transpose (CFC.sqrt S₂ * CFC.sqrt S₁), Matrix.transpose_mul,
      sqrt_transpose_eq S₂, h1]
  rw [TauCeti.gaussianWassersteinSq_def, norm_sub_rev μ₁ μ₂, ← hbures]
  refine ⟨?_, ?_⟩
  · obtain ⟨Y₀, hY₀, htr₀⟩ := hbase.1
    refine ⟨Y₀, hY₀, ?_⟩
    linarith
  · rintro _ ⟨Y, hY, rfl⟩
    have hle := hbase.2 ⟨Y, hY, rfl⟩
    linarith

end TwoSidedSdpMin

end Papers.arxiv_2501_02866

end

end
