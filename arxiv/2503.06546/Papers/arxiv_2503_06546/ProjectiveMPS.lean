module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdessatar Souissi, Amenallah Andolsi,
   "Dynamics of Matrix Product States in the Heisenberg Picture: Projectivity, Ergodicity, and
   Mixing", arXiv:2503.06546 (v1), https://arxiv.org/abs/2503.06546. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_06546.Defs

import Mathlib.Data.Matrix.Basis

/-!
# Projective Matrix Product States and the GHZ Infinite-Volume Limit

Formalizes Section 4 of Abdessatar Souissi and
Amenallah Andolsi, *Dynamics of Matrix Product States in the Heisenberg Picture: Projectivity,
Ergodicity, and Mixing*, `arXiv:2503.06546v1`, under standard Lean axioms.

## Source correspondence & errata

- **Lemma 4.1 (`\label{eq_trkl}`, `main.tex` lines 288–323)**:
  `conj_trace_mpsWord_mul_trace_mpsWord_eq_trace_kron`. *Erratum (lines 295, 320)*: RHS writes
  $A_{i_{n+1}}^{[n+1]} \cdots A_{i_{n+k}}^{[n+k]}$ instead of $A_{j_{n+1}}^{[n+1]} \cdots
  A_{j_{n+k}}^{[n+k]}$ (`exists_mpsWord_trace_kron_source_typo_ne`).
- **Theorem 4.2 (`\label{thm_main}`, `main.tex` lines 327–409)**:
  `SatisfiesMPSProjectiveCondition`, `siteCPMap_comp_siteCPMap_eq`, `superopTrace_siteCPMap_comp`,
  `superopTrace_siteMapRegion_succ_comp`, `mpsNormConst_succ_eq`,
  `mpsHeisenbergState_cstarSpinInclusion_eq_of_projective`,
  `isProjectiveStateSeq_of_satisfiesMPSProjectiveCondition`,
  `isInfiniteVolumeMPS_of_satisfiesMPSProjectiveCondition`,
  `projectiveState_mpsHeisenbergState_embed_eq`, `eq_projectiveState_of_isInfiniteVolumeMPS`.
  *Erratum (lines 339, 405)*: division by $\mathrm{Tr}(\Phi_1)$ omits
  $\mathrm{Tr}(\Phi_1) \neq 0$, which fails even under `\eqref{eq_operator_identity}` and
  `\eqref{eq_sumAkAkd1}` (`exists_projective_gauge_zero_norm_not_state`).
- **Section 4.1 (`\label{Sect_GHZ}`, `main.tex` lines 414–469)**: `ghzTensors`,
  `satisfiesMPSGauge_ghzTensors`, `satisfiesMPSProjectiveCondition_ghzTensors`,
  `siteCPMap_ghzTensors`, `superopTrace_siteCPMap_ghzTensors`, `ghzStateVec`, `ghzLimitState`,
  `isInfiniteVolumeMPS_ghzLimitState`, `ghzLimitState_prefixProductObs`,
  `ghzLimitState_prod_singleSiteObs`. *Erratum (line 455)*: for `\eqref{eq_A1}`,
  $\mathrm{Tr}(A_{i_1}^{[1]} \cdots A_{i_N}^{[N]} A_\ell^{[N+1]}) = \delta_{i_1,\dots,i_N,\ell}
  \neq \frac{1}{\sqrt{2}}\delta_{i_1,\dots,i_N,\ell}$ (`exists_ghzTensors_trace_ne_inv_sqrt_two`).
-/

public section

noncomputable section

namespace Papers.arxiv_2503_06546

open Filter Matrix CStarAlgebra
open scoped BigOperators ComplexOrder Kronecker Matrix Topology

/-! ### 1. Lemma 4.1: Trace-Kronecker Splitting Identity -/

/-- Repaired Lemma 4.1: splitting the trace product at site `n` into a single
trace of a Kronecker-product product. -/
theorem conj_trace_mpsWord_mul_trace_mpsWord_eq_trace_kron
    {S D : Type*} [Fintype D] [DecidableEq D]
    (A : ℕ → S → Matrix D D ℂ) (n k : ℕ) (idx_i idx_j : ℕ → S) :
    star (mpsWord A 0 (n + k) idx_i).trace * (mpsWord A 0 (n + k) idx_j).trace =
      ((mpsWord A 0 n idx_i)ᴴ ⊗ₖ mpsWord A 0 n idx_j *
        ((mpsWord A n k idx_i)ᴴ ⊗ₖ mpsWord A n k idx_j)).trace := by
  rw [mpsWord_add A 0 n k idx_i, mpsWord_add A 0 n k idx_j, zero_add,
    ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, ← Matrix.trace_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.trace_mul_comm]

/-- Counterexample to the literal un-repaired RHS of Lemma 4.1 (`main.tex` lines 295, 320),
where the second right tensor factor uses `idx_i` instead of `idx_j`. -/
theorem exists_mpsWord_trace_kron_source_typo_ne :
    ∃ (A : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (n k : ℕ) (idx_i idx_j : ℕ → Fin 2),
      star (mpsWord A 0 (n + k) idx_i).trace * (mpsWord A 0 (n + k) idx_j).trace ≠
        ((mpsWord A 0 n idx_i)ᴴ ⊗ₖ mpsWord A 0 n idx_j *
          ((mpsWord A n k idx_i)ᴴ ⊗ₖ mpsWord A n k idx_i)).trace := by
  let A : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ i ↦ Matrix.single i i 1
  let idx_i : ℕ → Fin 2 := fun _ ↦ 0
  let idx_j : ℕ → Fin 2 := fun t ↦ if t = 0 then 0 else 1
  refine ⟨A, 1, 1, idx_i, idx_j, ?_⟩
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]; simp [A, idx_i, idx_j]

/-! ### 2. Projective Consistency Condition and Theorem 4.2 -/

/-- Projective MPS consistency condition `\label{eq_operator_identity}` (`main.tex` line 330):
$\sum_j A_j^{[n+1]\dagger} A_i^{[n]\dagger} \otimes A_i^{[n]} A_j^{[n+1]} =
A_i^{[n]\dagger} \otimes A_i^{[n]}$ for all `n : ℕ` and `i : S`. -/
def SatisfiesMPSProjectiveCondition {S D : Type*} [Fintype S] [Fintype D]
    (A : ℕ → S → Matrix D D ℂ) : Prop :=
  ∀ (n : ℕ) (i : S),
    (∑ j : S, ((A (n + 1) j)ᴴ * (A n i)ᴴ) ⊗ₖ (A n i * A (n + 1) j)) = (A n i)ᴴ ⊗ₖ A n i

theorem satisfiesMPSProjectiveCondition_def {S D : Type*} [Fintype S] [Fintype D]
    (A : ℕ → S → Matrix D D ℂ) :
    SatisfiesMPSProjectiveCondition A =
      (∀ (n : ℕ) (i : S),
        (∑ j : S, ((A (n + 1) j)ᴴ * (A n i)ᴴ) ⊗ₖ (A n i * A (n + 1) j)) =
          (A n i)ᴴ ⊗ₖ A n i) := by rfl

@[simp, grind =]
theorem satisfiesMPSProjectiveCondition_iff {S D : Type*} [Fintype S] [Fintype D]
    {A : ℕ → S → Matrix D D ℂ} :
    SatisfiesMPSProjectiveCondition A ↔
      ∀ (n : ℕ) (i : S),
        (∑ j : S, ((A (n + 1) j)ᴴ * (A n i)ᴴ) ⊗ₖ (A n i * A (n + 1) j)) =
          (A n i)ᴴ ⊗ₖ A n i := by rfl

private theorem matrix_sandwich_apply {D : Type*} [Fintype D] (B M C : Matrix D D ℂ) (k l : D) :
    (B * M * C) k l = ∑ a : D, ∑ b : D, M a b * (B k a * C b l) := by
  rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_; ring

/-- Under `SatisfiesMPSProjectiveCondition A`, sequential composition absorbs the trailing site
map at the operator level: $\Phi_{n+1} \circ \Phi_n = \Phi_n$. -/
theorem siteCPMap_comp_siteCPMap_eq {S D : Type*} [Fintype S] [Fintype D]
    {A : ℕ → S → Matrix D D ℂ} (hA : SatisfiesMPSProjectiveCondition A) (n : ℕ) :
    (siteCPMap A (n + 1)).comp (siteCPMap A n) = siteCPMap A n := by
  ext M k l
  rw [LinearMap.comp_apply, siteCPMap_apply, siteCPMap_apply]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlhs : (∑ j : S, ((A (n + 1) j)ᴴ * ((A n i)ᴴ * M * A n i) * A (n + 1) j) k l) =
      ∑ a : D, ∑ b : D, M a b *
        ∑ j : S, ((A (n + 1) j)ᴴ * (A n i)ᴴ) k a * (A n i * A (n + 1) j) b l := by
    have hterm : ∀ j : S, ((A (n + 1) j)ᴴ * ((A n i)ᴴ * M * A n i) * A (n + 1) j) k l =
        ∑ a : D, ∑ b : D, M a b *
          (((A (n + 1) j)ᴴ * (A n i)ᴴ) k a * (A n i * A (n + 1) j) b l) := fun j ↦ by
      rw [show (A (n + 1) j)ᴴ * ((A n i)ᴴ * M * A n i) * A (n + 1) j =
          ((A (n + 1) j)ᴴ * (A n i)ᴴ) * M * (A n i * A (n + 1) j) from by
        simp only [Matrix.mul_assoc], matrix_sandwich_apply]
    simp_rw [hterm]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [← Finset.mul_sum]
  rw [hlhs, matrix_sandwich_apply]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hc := congrArg (fun T : Matrix (D × D) (D × D) ℂ ↦ T (k, b) (a, l))
    ((satisfiesMPSProjectiveCondition_iff.mp hA) n i)
  simp only [Matrix.sum_apply, kronecker_apply] at hc; rw [hc]

/-- Theorem 4.2, superoperator trace invariance `\label{eq-Phnn1}` for all linear maps
$\Phi : \mathbb{M}_D(\mathbb{C}) \to \mathbb{M}_D(\mathbb{C})$ (in particular all CP maps). -/
theorem superopTrace_siteCPMap_comp {S D : Type*} [Fintype S] [Fintype D] [DecidableEq D]
    {A : ℕ → S → Matrix D D ℂ} (hA : SatisfiesMPSProjectiveCondition A) (n : ℕ)
    (Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ) :
    superopTrace (((siteCPMap A (n + 1)).comp (siteCPMap A n)).comp Φ) =
      superopTrace ((siteCPMap A n).comp Φ) := by
  rw [siteCPMap_comp_siteCPMap_eq hA n]

/-- Inductive region reduction: $\Phi_{m+k} \circ \cdots \circ \Phi_m = \Phi_m$. -/
theorem siteMapRegion_succ_eq_siteCPMap {S D : Type*} [Fintype S] [Fintype D] [DecidableEq D]
    {A : ℕ → S → Matrix D D ℂ} (hA : SatisfiesMPSProjectiveCondition A) (m k : ℕ) :
    siteMapRegion A m (k + 1) = siteCPMap A m := by
  induction k generalizing m with
  | zero => simp [siteMapRegion_succ, siteMapRegion_zero]
  | succ k ih => rw [siteMapRegion_succ, ih (m + 1), siteCPMap_comp_siteCPMap_eq hA m]

/-- Iterative trace reduction (`main.tex` line 396):
$\mathrm{Tr}(\Phi_{m+k} \circ \cdots \circ \Phi_m \circ \Phi) = \mathrm{Tr}(\Phi_m \circ \Phi)$.
-/
theorem superopTrace_siteMapRegion_succ_comp {S D : Type*} [Fintype S] [Fintype D] [DecidableEq D]
    {A : ℕ → S → Matrix D D ℂ} (hA : SatisfiesMPSProjectiveCondition A) (m k : ℕ)
    (Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ) :
    superopTrace ((siteMapRegion A m (k + 1)).comp Φ) =
      superopTrace ((siteCPMap A m).comp Φ) := by
  rw [siteMapRegion_succ_eq_siteCPMap hA m k]

/-- Constant normalization (`main.tex` line 401): $\mathcal{N}(n + 1) = \mathcal{N}(1)$. -/
theorem mpsNormConst_succ_eq {S D : Type*} [Fintype S] [Nonempty S] [Fintype D] [DecidableEq D]
    {A : ℕ → S → Matrix D D ℂ} (hA : SatisfiesMPSProjectiveCondition A) (n : ℕ) :
    mpsNormConst A (n + 1) = mpsNormConst A 1 := by
  apply Complex.ofReal_injective
  rw [mpsNormConst_eq_superopTrace, mpsNormConst_eq_superopTrace,
    siteMapRegion_succ_eq_siteCPMap hA 0 n, siteMapRegion_succ_eq_siteCPMap hA 0 0]

/-- Normalization at length `1` equals the real superoperator trace $\mathrm{Tr}(\Phi_0)$. -/
theorem mpsNormConst_one_eq_superopTrace {S D : Type*} [Fintype S] [Nonempty S] [Fintype D]
    [DecidableEq D] (A : ℕ → S → Matrix D D ℂ) :
    ((mpsNormConst A 1 : ℝ) : ℂ) = superopTrace (siteCPMap A 0) := by
  rw [mpsNormConst_eq_superopTrace, siteMapRegion_succ, siteMapRegion_zero, LinearMap.id_comp]

theorem mpsNormConst_one_pos_iff_superopTrace_ne_zero {S D : Type*} [Fintype S] [Nonempty S]
    [Fintype D] [DecidableEq D] (A : ℕ → S → Matrix D D ℂ) :
    0 < mpsNormConst A 1 ↔ superopTrace (siteCPMap A 0) ≠ 0 := by
  rw [← mpsNormConst_one_eq_superopTrace A, ne_eq, Complex.ofReal_eq_zero, lt_iff_le_and_ne]
  exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨mpsNormConst_nonneg A 1, Ne.symm h⟩⟩

theorem mpsNormConst_succ_pos_of_superopTrace_ne_zero {S D : Type*} [Fintype S] [Nonempty S]
    [Fintype D] [DecidableEq D] {A : ℕ → S → Matrix D D ℂ}
    (hA : SatisfiesMPSProjectiveCondition A) (h0 : superopTrace (siteCPMap A 0) ≠ 0) (n : ℕ) :
    0 < mpsNormConst A (n + 1) := by
  rw [mpsNormConst_succ_eq hA n]; exact (mpsNormConst_one_pos_iff_superopTrace_ne_zero A).mpr h0

/-- Raw local expectation invariance under `SatisfiesMPSProjectiveCondition A`. -/
theorem mpsLocalExpectationNum_cstarSpinInclusion_eq_of_projective {S D : Type*} [Fintype S]
    [Nonempty S] [DecidableEq S] [Fintype D] [DecidableEq D] {A : ℕ → S → Matrix D D ℂ}
    (hA : SatisfiesMPSProjectiveCondition A) (N k : ℕ) (X : prefixLocalAlgebra S N) :
    mpsLocalExpectationNum A (N + k)
        (cstarSpinInclusion (prefixRegion_mono (Nat.le_add_right N k)) X) =
      mpsLocalExpectationNum A N X := by
  rw [mpsLocalExpectationNum_cstarSpinInclusion_eq_superopTrace,
    superopTrace_siteMapRegion_succ_comp hA N k, ← mpsLocalExpectationNum_eq_superopTrace]

/-- Exact finite-step stabilization (`main.tex` line 405): $\varphi_{N+k}(X) = \varphi_N(X)$. -/
theorem mpsHeisenbergState_cstarSpinInclusion_eq_of_projective {S D : Type*} [Fintype S]
    [Nonempty S] [DecidableEq S] [Fintype D] [DecidableEq D] {A : ℕ → S → Matrix D D ℂ}
    (hA : SatisfiesMPSProjectiveCondition A) (N k : ℕ) (X : prefixLocalAlgebra S N) :
    mpsHeisenbergState A (N + k)
        (cstarSpinInclusion (prefixRegion_mono (Nat.le_add_right N k)) X) =
      mpsHeisenbergState A N X := by
  rw [mpsHeisenbergState_apply, mpsHeisenbergFunctional_apply, mpsHeisenbergState_apply,
    mpsHeisenbergFunctional_apply, mpsLocalExpectationNum_cstarSpinInclusion_eq_of_projective hA,
    mpsNormConst_succ_eq hA (N + k), mpsNormConst_succ_eq hA N]

/-- Theorem 4.2 (projectivity): `{mpsHeisenbergState A n}_n` is a projective sequence of states
under `SatisfiesMPSProjectiveCondition A` and
`superopTrace (siteCPMap A 0) ≠ 0`. -/
theorem isProjectiveStateSeq_of_satisfiesMPSProjectiveCondition {S D : Type*} [Fintype S]
    [Nonempty S] [DecidableEq S] [Fintype D] [DecidableEq D] {A : ℕ → S → Matrix D D ℂ}
    (hA : SatisfiesMPSProjectiveCondition A) (h0 : superopTrace (siteCPMap A 0) ≠ 0) :
    IsProjectiveStateSeq (mpsHeisenbergState A) := by
  rw [isProjectiveStateSeq_iff]
  exact ⟨fun n ↦ mpsHeisenbergState_mem_stateSpace
      (mpsNormConst_succ_pos_of_superopTrace_ne_zero hA h0 n),
    fun n X ↦ mpsHeisenbergState_cstarSpinInclusion_eq_of_projective hA n 1 X⟩

/-- Explicit formula `\label{eq_state_limit}` on local observables:
$\varphi(X) = \mathrm{Tr}(\Phi_N \circ \hat{X}) / \mathrm{Tr}(\Phi_0)$. -/
theorem projectiveState_mpsHeisenbergState_embed_eq {S D : Type*} [Fintype S] [Nonempty S]
    [DecidableEq S] [Fintype D] [DecidableEq D] {A : ℕ → S → Matrix D D ℂ}
    (hA : SatisfiesMPSProjectiveCondition A) (h0 : superopTrace (siteCPMap A 0) ≠ 0)
    (N : ℕ) (X : prefixLocalAlgebra S N) :
    (isProjectiveStateSeq_of_satisfiesMPSProjectiveCondition hA h0).projectiveState
        (quasiLocalSpinEmbed (prefixRegion N) X) =
      superopTrace ((siteCPMap A N).comp
          (obsTransferOp A 0 N ((finToPrefixStarAlgEquiv S N).symm X))) /
        superopTrace (siteCPMap A 0) := by
  rw [IsProjectiveStateSeq.projectiveState_embed, mpsHeisenbergState_apply,
    mpsHeisenbergFunctional_apply, mpsLocalExpectationNum_eq_superopTrace,
    mpsNormConst_succ_eq hA N, mpsNormConst_one_eq_superopTrace]

/-- Theorem 4.2 (existence of infinite-volume MPS state `\label{eq_state_limit}`). -/
theorem isInfiniteVolumeMPS_of_satisfiesMPSProjectiveCondition {S D : Type*} [Fintype S]
    [Nonempty S] [DecidableEq S] [Fintype D] [DecidableEq D] {A : ℕ → S → Matrix D D ℂ}
    (hA : SatisfiesMPSProjectiveCondition A) (h0 : superopTrace (siteCPMap A 0) ≠ 0) :
    IsInfiniteVolumeMPS A
      (isProjectiveStateSeq_of_satisfiesMPSProjectiveCondition hA h0).projectiveState := by
  rw [isInfiniteVolumeMPS_def]
  refine ⟨(isProjectiveStateSeq_of_satisfiesMPSProjectiveCondition
      hA h0).projectiveState_mem_stateSpace, fun N X ↦ ?_⟩
  rw [IsProjectiveStateSeq.projectiveState_embed, show (fun k : ℕ ↦ mpsHeisenbergState A (N + k)
      (cstarSpinInclusion (prefixRegion_mono (Nat.le_add_right N k)) X)) =
      fun _ ↦ mpsHeisenbergState A N X from
    funext fun k ↦ mpsHeisenbergState_cstarSpinInclusion_eq_of_projective hA N k X]
  exact tendsto_const_nhds

/-- Weak-* convergence of canonical local state extensions to the infinite-volume MPS state. -/
theorem tendsto_localSpinStateExtend_of_satisfiesMPSProjectiveCondition {S D : Type*} [Fintype S]
    [Nonempty S] [DecidableEq S] [Fintype D] [DecidableEq D] {A : ℕ → S → Matrix D D ℂ}
    (hA : SatisfiesMPSProjectiveCondition A) (h0 : superopTrace (siteCPMap A 0) ≠ 0) :
    Tendsto (fun n : ℕ ↦ localSpinStateExtend (prefixRegion n) (mpsHeisenbergState A n)
        (mpsHeisenbergState_mem_stateSpace
          (mpsNormConst_succ_pos_of_superopTrace_ne_zero hA h0 n))) atTop
      (𝓝 (isProjectiveStateSeq_of_satisfiesMPSProjectiveCondition hA h0).projectiveState) :=
  (isInfiniteVolumeMPS_iff_tendsto_weakStar
    (mpsNormConst_succ_pos_of_superopTrace_ne_zero hA h0)
    (isProjectiveStateSeq_of_satisfiesMPSProjectiveCondition
      hA h0).projectiveState_mem_stateSpace).mp
    (isInfiniteVolumeMPS_of_satisfiesMPSProjectiveCondition hA h0)

/-- Uniqueness of the infinite-volume MPS state `\label{eq_state_limit}` on
`spinChainAlgebra S`. -/
theorem eq_projectiveState_of_isInfiniteVolumeMPS {S D : Type*} [Fintype S] [Nonempty S]
    [DecidableEq S] [Fintype D] [DecidableEq D] {A : ℕ → S → Matrix D D ℂ}
    (hA : SatisfiesMPSProjectiveCondition A) (h0 : superopTrace (siteCPMap A 0) ≠ 0)
    {φ : WeakDual ℂ (spinChainAlgebra S)} (hφ : IsInfiniteVolumeMPS A φ) :
    φ = (isProjectiveStateSeq_of_satisfiesMPSProjectiveCondition hA h0).projectiveState := by
  let ψ := (isProjectiveStateSeq_of_satisfiesMPSProjectiveCondition hA h0).projectiveState
  have hdense : Dense
      (⋃ n : ℕ, Set.range (quasiLocalSpinEmbed (L := ℕ) (S := S) (prefixRegion n))) :=
    dense_iUnion_range_quasiLocalSpinEmbed_of_exhausting prefixRegion_covering prefixRegion_mono
  have hsub : (⋃ n : ℕ, Set.range (quasiLocalSpinEmbed (L := ℕ) (S := S) (prefixRegion n))) ⊆
      {a : spinChainAlgebra S | φ a = ψ a} := by
    intro a ha; obtain ⟨n, X, rfl⟩ := Set.mem_iUnion.mp ha
    have ht := ((isInfiniteVolumeMPS_def A φ).mp hφ).2 n X
    rw [show (fun k : ℕ ↦ mpsHeisenbergState A (n + k)
          (cstarSpinInclusion (prefixRegion_mono (Nat.le_add_right n k)) X)) =
        fun _ ↦ mpsHeisenbergState A n X from
      funext fun k ↦ mpsHeisenbergState_cstarSpinInclusion_eq_of_projective hA n k X] at ht
    change φ (quasiLocalSpinEmbed (prefixRegion n) X) = ψ (quasiLocalSpinEmbed (prefixRegion n) X)
    rw [show ψ (quasiLocalSpinEmbed (prefixRegion n) X) = mpsHeisenbergState A n X from
      IsProjectiveStateSeq.projectiveState_embed _ n X]
    exact tendsto_nhds_unique ht tendsto_const_nhds
  exact DFunLike.ext φ ψ fun a ↦
    (isClosed_eq φ.continuous ψ.continuous).closure_subset_iff.mpr hsub (hdense a)

/-- Counterexample showing the necessity of `superopTrace (siteCPMap A 0) ≠ 0` in Theorem 4.2
(`main.tex` lines 339, 405): even under both `SatisfiesMPSProjectiveCondition` and
`SatisfiesMPSGauge`, $\mathrm{Tr}(\Phi_0) = 0$ forces all `mpsHeisenbergState A n` outside
`stateSpace` and precludes any `IsInfiniteVolumeMPS` limit. -/
theorem exists_projective_gauge_zero_norm_not_state :
    ∃ (A : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
      SatisfiesMPSProjectiveCondition A ∧ SatisfiesMPSGauge A ∧
      superopTrace (siteCPMap A 0) = 0 ∧
      (∀ n : ℕ, mpsHeisenbergState A n ∉ TauCeti.stateSpace (prefixLocalAlgebra (Fin 2) n)) ∧
      ¬ ∃ φ : WeakDual ℂ (spinChainAlgebra (Fin 2)), IsInfiniteVolumeMPS A φ := by
  let A : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun k i ↦
    if k = 0 then (if i = 0 then Matrix.single 0 1 1 else Matrix.single 1 0 1)
    else (if i = 0 then 1 else 0)
  have hproj : SatisfiesMPSProjectiveCondition A := fun n i ↦ by simp [A, Fin.sum_univ_two]
  have hgauge : SatisfiesMPSGauge A := satisfiesMPSGauge_iff.mpr fun k ↦ by
    rcases k with _ | k
    · ext r s; fin_cases r <;> fin_cases s <;> simp [A, Fin.sum_univ_two]
    · simp [A]
  have htr0 : superopTrace (siteCPMap A 0) = 0 := by
    rw [superopTrace_def]; simp [siteCPMap_apply, A, Fin.sum_univ_two]
  have hnorm_all : ∀ n : ℕ, mpsNormConst A (n + 1) = 0 := fun n ↦ by
    rw [mpsNormConst_succ_eq hproj n]
    exact Complex.ofReal_eq_zero.mp (by rw [mpsNormConst_one_eq_superopTrace, htr0])
  have hnot_state : ∀ n : ℕ, mpsHeisenbergState A n ∉
      TauCeti.stateSpace (prefixLocalAlgebra (Fin 2) n) := fun n hmem ↦ by
    have h1 := (TauCeti.mem_stateSpace_iff_map_one.mp hmem).2
    rw [mpsHeisenbergState_apply, mpsHeisenbergFunctional_apply, hnorm_all n] at h1; simp at h1
  refine ⟨A, hproj, hgauge, htr0, hnot_state, fun ⟨φ, hφ⟩ ↦ ?_⟩
  obtain ⟨hφ_st, hlim⟩ := (isInfiniteVolumeMPS_def A φ).mp hφ
  have ht := hlim 0 (1 : prefixLocalAlgebra (Fin 2) 0)
  have hφ1 : φ (quasiLocalSpinEmbed (prefixRegion 0) (1 : prefixLocalAlgebra (Fin 2) 0)) = 1 := by
    rw [map_one]; exact (TauCeti.mem_stateSpace_iff_map_one.mp hφ_st).2
  have hzero : ∀ n : ℕ, mpsHeisenbergState A (0 + n) (cstarSpinInclusion
      (prefixRegion_mono (Nat.le_add_right 0 n)) (1 : prefixLocalAlgebra (Fin 2) 0)) = 0 :=
    fun n ↦ by
      rw [mpsHeisenbergState_apply, mpsHeisenbergFunctional_apply, hnorm_all (0 + n)]; simp
  simp_rw [hzero, hφ1] at ht; exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds ht)

/-! ### 3. Subsection 4.1: Application to the GHZ State -/

/-- MPS site matrices `\label{eq_A1}` (`main.tex` line 435):
$A_0^{[n]} = |0\rangle\langle 0|$ and $A_1^{[n]} = |1\rangle\langle 1|$. -/
def ghzTensors (_ : ℕ) (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single i i 1

theorem ghzTensors_def (n : ℕ) (i : Fin 2) : ghzTensors n i = Matrix.single i i 1 := by rfl
@[simp] theorem ghzTensors_zero (n : ℕ) : ghzTensors n 0 = Matrix.single 0 0 1 := by rfl
@[simp] theorem ghzTensors_one (n : ℕ) : ghzTensors n 1 = Matrix.single 1 1 1 := by rfl
theorem ghzTensors_zero_eq_of (n : ℕ) : ghzTensors n 0 = !![1, 0; 0, 0] := by
  ext r s; fin_cases r <;> fin_cases s <;> simp
theorem ghzTensors_one_eq_of (n : ℕ) : ghzTensors n 1 = !![0, 0; 0, 1] := by
  ext r s; fin_cases r <;> fin_cases s <;> simp

@[simp] theorem ghzTensors_conjTranspose (n : ℕ) (i : Fin 2) :
    (ghzTensors n i)ᴴ = ghzTensors n i := by
  rw [ghzTensors_def, Matrix.conjTranspose_single, star_one]

theorem ghzTensors_mul_ghzTensors (n m : ℕ) (i j : Fin 2) :
    ghzTensors n i * ghzTensors m j = if i = j then ghzTensors n i else 0 := by
  rw [ghzTensors_def, ghzTensors_def]; by_cases hij : i = j <;> simp [hij]

theorem satisfiesMPSGauge_ghzTensors : SatisfiesMPSGauge ghzTensors :=
  satisfiesMPSGauge_iff.mpr fun k ↦ by
    rw [Fin.sum_univ_two, ghzTensors_conjTranspose, ghzTensors_conjTranspose,
      ghzTensors_mul_ghzTensors, ghzTensors_mul_ghzTensors]
    ext r s; fin_cases r <;> fin_cases s <;> simp

theorem satisfiesMPSProjectiveCondition_ghzTensors : SatisfiesMPSProjectiveCondition ghzTensors :=
  fun n i ↦ by rw [Fin.sum_univ_two]; fin_cases i <;> simp

/-- Explicit action of `siteCPMap ghzTensors k` (`main.tex` line 446):
$\Phi(M) = \mathrm{diag}(M_{00}, M_{11})$. -/
theorem siteCPMap_ghzTensors (k : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    siteCPMap ghzTensors k M = Matrix.diagonal fun i ↦ M i i := by
  rw [siteCPMap_apply, Fin.sum_univ_two]
  ext r s; fin_cases r <;> fin_cases s <;> simp [ghzTensors_def]

theorem siteCPMap_ghzTensors_of (k : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    siteCPMap ghzTensors k M = !![M 0 0, 0; 0, M 1 1] := by
  rw [siteCPMap_ghzTensors]; ext r s; fin_cases r <;> fin_cases s <;> simp

@[simp] theorem superopTrace_siteCPMap_ghzTensors (k : ℕ) :
    superopTrace (siteCPMap ghzTensors k) = 2 := by
  rw [superopTrace_def]; simp only [siteCPMap_ghzTensors]; simp [Matrix.diagonal_apply]

theorem superopTrace_siteCPMap_ghzTensors_ne_zero :
    superopTrace (siteCPMap ghzTensors 0) ≠ 0 := by
  rw [superopTrace_siteCPMap_ghzTensors]; norm_num

/-- Product of GHZ tensors along `[m, m + len + 1)` equals `Matrix.single (idx m) (idx m) 1`
when constant on `[m, m + len + 1)`, and `0` otherwise. -/
theorem mpsWord_ghzTensors_eq (m len : ℕ) (idx : ℕ → Fin 2) :
    mpsWord ghzTensors m (len + 1) idx =
      if ∀ t : ℕ, m ≤ t → t < m + (len + 1) → idx t = idx m then
        Matrix.single (idx m) (idx m) 1
      else 0 := by
  induction len generalizing m with
  | zero =>
    have hc : ∀ t : ℕ, m ≤ t → t < m + 1 → idx t = idx m := fun t ht₁ ht₂ ↦ by
      rw [show t = m from by omega]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]
    simp [mpsWord_succ, mpsWord_zero, ghzTensors_def]
  | succ len ih =>
    rw [mpsWord_succ, ih (m + 1)]
    by_cases hstep : idx (m + 1) = idx m
    · by_cases htail : ∀ t : ℕ, m + 1 ≤ t → t < m + 1 + (len + 1) → idx t = idx (m + 1)
      · have hall : ∀ t : ℕ, m ≤ t → t < m + (len + 1 + 1) → idx t = idx m := fun t ht₁ ht₂ ↦ by
          rcases eq_or_lt_of_le ht₁ with rfl | hlt
          · rfl
          · exact (htail t hlt (by omega)).trans hstep
        rw [ite_eq_left_iff.mpr fun h ↦ absurd htail h,
          ite_eq_left_iff.mpr fun h ↦ absurd hall h, ghzTensors_def, hstep]; simp
      · have hnot : ¬ ∀ t : ℕ, m ≤ t → t < m + (len + 1 + 1) → idx t = idx m := fun hall ↦ htail
          fun t ht₁ ht₂ ↦ (hall t (by omega) (by omega)).trans
            (hall (m + 1) (by omega) (by omega)).symm
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h htail,
          ite_eq_right_iff.mpr fun h ↦ absurd h hnot, Matrix.mul_zero]
    · have hnot : ¬ ∀ t : ℕ, m ≤ t → t < m + (len + 1 + 1) → idx t = idx m := fun hall ↦
        hstep (hall (m + 1) (by omega) (by omega))
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      split_ifs <;> simp [ghzTensors_def, Ne.symm hstep]

/-- Trace of the GHZ MPS word over `N + 1` sites equals `1` if all indices match, else `0`. -/
theorem trace_mpsWord_ghzTensors_eq (N : ℕ) (idx : ℕ → Fin 2) :
    (mpsWord ghzTensors 0 (N + 1) idx).trace =
      if ∀ t : ℕ, t ≤ N → idx t = idx 0 then 1 else 0 := by
  rw [mpsWord_ghzTensors_eq]
  have hiff : (∀ t : ℕ, 0 ≤ t → t < 0 + (N + 1) → idx t = idx 0) ↔
      (∀ t : ℕ, t ≤ N → idx t = idx 0) :=
    ⟨fun h t ht ↦ h t (Nat.zero_le t) (by omega), fun h t _ ht ↦ h t (by omega)⟩
  rw [if_congr hiff rfl rfl]; split_ifs <;> simp

private theorem extendFin_const_iff {S : Type*} [Nonempty S] (N : ℕ) (f : Fin (N + 1) → S) :
    (∀ t : ℕ, t ≤ N → extendFin f t = extendFin f 0) ↔ (∀ t : Fin (N + 1), f t = f 0) := by
  refine ⟨fun h t ↦ ?_, fun h t ht ↦ ?_⟩
  · have h0 := h t.1 (Nat.lt_succ_iff.mp t.2)
    rwa [extendFin_lt f t.2, extendFin_lt f (Nat.zero_lt_succ N)] at h0
  · have ht' : t < N + 1 := Nat.lt_succ_of_le ht
    rw [extendFin_lt f ht', extendFin_lt f (Nat.zero_lt_succ N)]; exact h ⟨t, ht'⟩

private theorem mpsWord_ghzTensors_extendFin_succ (N : ℕ) (f : Fin (N + 1) → Fin 2) :
    mpsWord ghzTensors 0 (N + 1) (fun k ↦ extendFin f (k - 0)) =
      if f = fun _ ↦ 0 then Matrix.single 0 0 1
      else if f = fun _ ↦ 1 then Matrix.single 1 1 1 else 0 := by
  simp only [Nat.sub_zero, mpsWord_ghzTensors_eq]
  have hiff : (∀ t : ℕ, 0 ≤ t → t < 0 + (N + 1) → extendFin f t = extendFin f 0) ↔
      (∀ t : Fin (N + 1), f t = f 0) :=
    ⟨fun h ↦ (extendFin_const_iff N f).mp fun t ht ↦ h t (Nat.zero_le t) (by omega),
      fun h t _ ht ↦ (extendFin_const_iff N f).mpr h t (by omega)⟩
  rw [if_congr hiff rfl rfl]
  by_cases hf0 : f = fun _ ↦ 0; · subst hf0; simp
  by_cases hf1 : f = fun _ ↦ 1; · subst hf1; simp [hf0]
  have hnot : ¬ ∀ t : Fin (N + 1), f t = f 0 := fun h ↦ by
    have h01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    rcases h01 (f 0) with hc | hc
    · exact hf0 (funext fun t ↦ (h t).trans hc)
    · exact hf1 (funext fun t ↦ (h t).trans hc)
  simp [hf0, hf1, hnot]

theorem mpsAmplitude_ghzTensors_succ (N : ℕ) (f : Fin (N + 1) → Fin 2) :
    mpsAmplitude ghzTensors (N + 1) f = if ∀ t : Fin (N + 1), f t = f 0 then 1 else 0 := by
  rw [mpsAmplitude_def, trace_mpsWord_ghzTensors_eq, if_congr (extendFin_const_iff N f) rfl rfl]

theorem mpsNormConst_ghzTensors_succ (n : ℕ) : mpsNormConst ghzTensors (n + 1) = 2 := by
  apply Complex.ofReal_injective
  rw [mpsNormConst_succ_eq satisfiesMPSProjectiveCondition_ghzTensors n,
    mpsNormConst_one_eq_superopTrace, superopTrace_siteCPMap_ghzTensors]; norm_num

/-- Counterexample to `main.tex` line 455: for `\eqref{eq_A1}`, the unnormalized amplitude
$\mathrm{Tr}(A_{i_1}^{[1]} \cdots A_{i_N}^{[N]} A_\ell^{[N+1]})$ equals `1` on matching indices,
not `1 / √2`. -/
theorem exists_ghzTensors_trace_ne_inv_sqrt_two :
    ∃ (N : ℕ) (idx : ℕ → Fin 2), (∀ t : ℕ, t ≤ N → idx t = idx 0) ∧
      (mpsWord ghzTensors 0 (N + 1) idx).trace ≠ ((Real.sqrt 2)⁻¹ : ℂ) := by
  refine ⟨1, fun _ ↦ 0, fun _ _ ↦ rfl, fun h ↦ ?_⟩
  rw [trace_mpsWord_ghzTensors_eq, ite_eq_left_iff.mpr fun h ↦ absurd (fun _ _ ↦ rfl) h] at h
  have hre := congrArg Complex.re h
  rw [Complex.one_re, ← Complex.ofReal_inv, Complex.ofReal_re] at hre
  have h2 := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [inv_eq_one.mp hre.symm, mul_one] at h2; norm_num at h2

/-- Normalized $n$-qubit GHZ state vector (`main.tex` line 428):
$|\mathrm{GHZ}\rangle_n = \frac{1}{\sqrt{2}} (|0\rangle^{\otimes n} + |1\rangle^{\otimes n})$. -/
def ghzStateVec (n : ℕ) : EuclideanSpace ℂ (prefixRegion n → Fin 2) :=
  ((Real.sqrt 2)⁻¹ : ℂ) • ((WithLp.equiv 2 ((prefixRegion n → Fin 2) → ℂ)).symm
    (fun σ ↦ (if σ = fun _ ↦ 0 then (1 : ℂ) else 0) + (if σ = fun _ ↦ 1 then (1 : ℂ) else 0)))

theorem ghzStateVec_def (n : ℕ) : ghzStateVec n = ((Real.sqrt 2)⁻¹ : ℂ) •
    ((WithLp.equiv 2 ((prefixRegion n → Fin 2) → ℂ)).symm
      (fun σ ↦ (if σ = fun _ ↦ 0 then (1 : ℂ) else 0) +
        (if σ = fun _ ↦ 1 then (1 : ℂ) else 0))) := by rfl

theorem ghzStateVec_eq_normalized_mpsStateVec (n : ℕ) :
    ghzStateVec (n + 1) = ((Real.sqrt 2)⁻¹ : ℂ) • mpsStateVec ghzTensors (n + 1) := by
  rw [ghzStateVec_def]; congr 1
  apply (WithLp.equiv 2 ((prefixRegion (n + 1) → Fin 2) → ℂ)).injective; ext σ
  change (if σ = fun _ ↦ 0 then (1 : ℂ) else 0) + (if σ = fun _ ↦ 1 then (1 : ℂ) else 0) =
    (mpsStateVec ghzTensors (n + 1)).ofLp σ
  rw [mpsStateVec_apply, mpsAmplitude_ghzTensors_succ]
  have h01 : (fun _ : prefixRegion (n + 1) ↦ (0 : Fin 2)) ≠ fun _ ↦ 1 := fun h ↦
    absurd (congrFun h ⟨0, mem_prefixRegion.mpr (Nat.zero_lt_succ n)⟩) (by decide)
  by_cases h0 : σ = fun _ ↦ 0; · subst h0; simp [h01]
  by_cases h1 : σ = fun _ ↦ 1; · subst h1; simp [h0]
  have hnot : ¬ ∀ t : Fin (n + 1), prefixConfigEquiv (Fin 2) (n + 1) σ t =
      prefixConfigEquiv (Fin 2) (n + 1) σ 0 := fun hall ↦ by
    let c0 : Fin 2 := σ ⟨0, mem_prefixRegion.mpr (Nat.zero_lt_succ n)⟩
    have hconst : ∀ k, σ k = c0 := fun k ↦ by simpa [c0] using hall ⟨k.1, mem_prefixRegion.mp k.2⟩
    have hc2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    rcases hc2 c0 with hc | hc
    · exact h0 (funext fun k ↦ (hconst k).trans hc)
    · exact h1 (funext fun k ↦ (hconst k).trans hc)
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]; simp [h0, h1]

theorem norm_ghzStateVec (n : ℕ) : ‖ghzStateVec (n + 1)‖ = 1 := by
  rw [ghzStateVec_eq_normalized_mpsStateVec, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  have hnorm_mps : ‖mpsStateVec ghzTensors (n + 1)‖ = Real.sqrt 2 := by
    have hinner := inner_mpsStateVec_self ghzTensors (n + 1)
    rw [mpsNormConst_ghzTensors_succ, inner_self_eq_norm_sq_to_K] at hinner
    have hsq : ‖mpsStateVec ghzTensors (n + 1)‖ ^ 2 = 2 := by simpa using congrArg norm hinner
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  rw [hnorm_mps, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]

/-- Infinite-volume GHZ state $\varphi_{\mathrm{GHZ}}$ (`main.tex` line 448). -/
def ghzLimitState : WeakDual ℂ (spinChainAlgebra (Fin 2)) :=
  (isProjectiveStateSeq_of_satisfiesMPSProjectiveCondition
    satisfiesMPSProjectiveCondition_ghzTensors
    superopTrace_siteCPMap_ghzTensors_ne_zero).projectiveState

theorem ghzLimitState_def :
    ghzLimitState =
      (isProjectiveStateSeq_of_satisfiesMPSProjectiveCondition
        satisfiesMPSProjectiveCondition_ghzTensors
        superopTrace_siteCPMap_ghzTensors_ne_zero).projectiveState := by rfl

theorem isInfiniteVolumeMPS_ghzLimitState : IsInfiniteVolumeMPS ghzTensors ghzLimitState :=
  isInfiniteVolumeMPS_of_satisfiesMPSProjectiveCondition
    satisfiesMPSProjectiveCondition_ghzTensors superopTrace_siteCPMap_ghzTensors_ne_zero

/-- Explicit evaluation of `ghzLimitState` on any local prefix observable `X`:
$\varphi_{\mathrm{GHZ}}(X) = \frac{1}{2}(X_{0\cdots 0, 0\cdots 0} + X_{1\cdots 1, 1\cdots 1})$. -/
theorem ghzLimitState_embed_eq (N : ℕ) (X : prefixLocalAlgebra (Fin 2) N) :
    ghzLimitState (quasiLocalSpinEmbed (prefixRegion N) X) =
      (1 / 2 : ℂ) * (X (fun _ ↦ 0) (fun _ ↦ 0) + X (fun _ ↦ 1) (fun _ ↦ 1)) := by
  rw [ghzLimitState_def, projectiveState_mpsHeisenbergState_embed_eq
      satisfiesMPSProjectiveCondition_ghzTensors superopTrace_siteCPMap_ghzTensors_ne_zero,
    superopTrace_siteCPMap_ghzTensors, superopTrace_def, Fin.sum_univ_two]
  simp only [LinearMap.comp_apply]
  have hdiag : ∀ k : Fin 2, (∑ l : Fin 2, (siteCPMap ghzTensors N) (obsTransferOp ghzTensors 0 N
      ((finToPrefixStarAlgEquiv (Fin 2) N).symm X) (Matrix.single k l (1 : ℂ))) k l) =
      obsTransferOp ghzTensors 0 N ((finToPrefixStarAlgEquiv (Fin 2) N).symm X)
        (Matrix.single k k (1 : ℂ)) k k := fun k ↦ by
    simp only [siteCPMap_ghzTensors, Matrix.diagonal_apply]; fin_cases k <;> simp
  rw [hdiag 0, hdiag 1]
  have hterm : ∀ a : Fin 2,
      obsTransferOp ghzTensors 0 N ((finToPrefixStarAlgEquiv (Fin 2) N).symm X)
        (Matrix.single a a (1 : ℂ)) a a = X (fun _ ↦ a) (fun _ ↦ a) := by
    intro a; rw [obsTransferOp_apply]
    rcases N with _ | N
    · have hX : (finToPrefixStarAlgEquiv (Fin 2) 0).symm X (fun _ ↦ 0) (fun _ ↦ 0) =
          X (fun _ ↦ a) (fun _ ↦ a) := by
        rw [finToPrefixStarAlgEquiv_symm_apply]
        congr 1 <;> exact funext fun ⟨_, hk⟩ ↦ absurd hk (by simp)
      rw [Fintype.sum_eq_single (fun _ : Fin 0 ↦ (0 : Fin 2))
          (fun f hf ↦ absurd (Subsingleton.elim f _) hf),
        Fintype.sum_eq_single (fun _ : Fin 0 ↦ (0 : Fin 2))
          (fun f hf ↦ absurd (Subsingleton.elim f _) hf), hX]
      simp [mpsWord_zero]
    · let c (b : Fin 2) : Fin (N + 1) → Fin 2 := fun _ ↦ b
      let W : (Fin (N + 1) → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ := fun f ↦
        if f = c 0 then Matrix.single 0 0 1 else if f = c 1 then Matrix.single 1 1 1 else 0
      have h01 : c 0 ≠ c 1 := fun h ↦ absurd (congrFun h 0) (by decide)
      have hL : ∀ f ≠ c a, (W f)ᴴ * Matrix.single a a (1 : ℂ) = 0 := fun f hf ↦ by
        fin_cases a <;> dsimp [W] <;> split_ifs <;> first | contradiction | simp
      have hR : ∀ g ≠ c a, Matrix.single a a (1 : ℂ) * W g = 0 := fun g hg ↦ by
        fin_cases a <;> dsimp [W] <;> split_ifs <;> first | contradiction | simp
      have hW_eq : ∀ f : Fin (N + 1) → Fin 2,
          mpsWord ghzTensors 0 (N + 1) (fun k ↦ extendFin f (k - 0)) = W f :=
        mpsWord_ghzTensors_extendFin_succ N
      simp_rw [hW_eq]; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Fintype.sum_eq_single (c a) fun f hf ↦ Finset.sum_eq_zero fun g _ ↦ by
        rw [hL f hf, Matrix.zero_mul, Matrix.zero_apply, mul_zero]]
      rw [Fintype.sum_eq_single (c a) fun g hg ↦ by
        rw [Matrix.mul_assoc, hR g hg, Matrix.mul_zero, Matrix.zero_apply, mul_zero]]
      have hWa : W (c a) = Matrix.single a a 1 := by fin_cases a <;> simp [W, h01.symm]
      have hXa : (finToPrefixStarAlgEquiv (Fin 2) (N + 1)).symm X (c a) (c a) =
          X (fun _ ↦ a) (fun _ ↦ a) := by
        rw [finToPrefixStarAlgEquiv_symm_apply]
        congr 1 <;> exact funext fun _ ↦ prefixConfigEquiv_symm_apply _ _
      rw [hWa, hXa]; simp
  rw [hterm 0, hterm 1]; ring

/-- `mpsHeisenbergState ghzTensors N X` equals the expectation value of `X ⊗ id` in
`ghzStateVec (N + 1)`. -/
theorem mpsHeisenbergState_ghzTensors_eq_inner (N : ℕ) (X : prefixLocalAlgebra (Fin 2) N) :
    mpsHeisenbergState ghzTensors N X =
      inner ℂ (ghzStateVec (N + 1))
        ((WithLp.equiv 2 ((prefixRegion (N + 1) → Fin 2) → ℂ)).symm <|
          CStarMatrix.ofMatrix.symm
            (cstarSpinInclusion (prefixRegion_mono (Nat.le_succ N)) X) *ᵥ
            (ghzStateVec (N + 1)).ofLp) := by
  have hL : mpsHeisenbergState ghzTensors N X =
      (1 / 2 : ℂ) * (X (fun _ ↦ 0) (fun _ ↦ 0) + X (fun _ ↦ 1) (fun _ ↦ 1)) := by
    rw [← (isProjectiveStateSeq_of_satisfiesMPSProjectiveCondition
        satisfiesMPSProjectiveCondition_ghzTensors
        superopTrace_siteCPMap_ghzTensors_ne_zero).projectiveState_embed N X,
      ← ghzLimitState_def, ghzLimitState_embed_eq]
  let z (a : Fin 2) : prefixRegion (N + 1) → Fin 2 := fun _ ↦ a
  let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  let M := CStarMatrix.ofMatrix.symm (cstarSpinInclusion (prefixRegion_mono (Nat.le_succ N)) X)
  have hz01 : z 0 ≠ z 1 := fun h ↦
    absurd (congrFun h ⟨N, mem_prefixRegion.mpr (Nat.lt_succ_self N)⟩) (by decide)
  have hsum : ∀ F : (prefixRegion (N + 1) → Fin 2) → ℂ,
      (∑ σ, (ghzStateVec (N + 1)).ofLp σ * F σ) = c * (F (z 0) + F (z 1)) := fun F ↦ by
    rw [Finset.sum_eq_add (z 0) (z 1) hz01]
    · have hz : ∀ a : Fin 2, (ghzStateVec (N + 1)).ofLp (z a) = c := fun a ↦ by
        fin_cases a <;> simp [ghzStateVec_def, z, c, hz01, hz01.symm]
      rw [hz 0, hz 1, mul_add]
    · intro σ _ ⟨h0, h1⟩; simp [ghzStateVec_def, z, h0, h1]
    · intro h; simp at h
    · intro h; simp at h
  have hstar : ∀ σ, star ((ghzStateVec (N + 1)).ofLp σ) = (ghzStateVec (N + 1)).ofLp σ :=
    fun σ ↦ by
      simp only [ghzStateVec_def, PiLp.smul_apply, WithLp.equiv_symm_apply_ofLp, smul_eq_mul]
      split_ifs <;> simp
  have hM : ∀ a b : Fin 2, M (z a) (z b) = if a = b then X (fun _ ↦ a) (fun _ ↦ a) else 0 := by
    intro a b
    change CStarMatrix.ofMatrix.symm
      (cstarSpinInclusion (prefixRegion_mono (Nat.le_succ N)) X) (z a) (z b) = _
    rw [CStarAlgebra.ofMatrix_symm_cstarSpinInclusion, TauCeti.QuantumSpin.inclusion_apply]
    by_cases hab : a = b
    · subst hab; rw [ite_eq_left_iff.mpr fun h ↦ absurd (fun _ _ ↦ rfl) h,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; rfl
    · have hnot : ¬ ∀ i : prefixRegion (N + 1), (i : ℕ) ∉ prefixRegion N → z a i = z b i :=
        fun h ↦ hab (h ⟨N, mem_prefixRegion.mpr (Nat.lt_succ_self N)⟩
          (by simp [mem_prefixRegion]))
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, ite_eq_right_iff.mpr fun h ↦ absurd h hab]
  have hrow : ∀ a : Fin 2,
      (M *ᵥ (ghzStateVec (N + 1)).ofLp) (z a) = c * X (fun _ ↦ a) (fun _ ↦ a) := fun a ↦ by
    have heq : (M *ᵥ (ghzStateVec (N + 1)).ofLp) (z a) =
        ∑ τ, (ghzStateVec (N + 1)).ofLp τ * M (z a) τ := by
      simp only [Matrix.mulVec, dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [heq, hsum, hM a 0, hM a 1]; fin_cases a <;> simp
  have hs : c * c = (1 / 2 : ℂ) := by
    simp only [c, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [hL, PiLp.inner_apply]
  have heq : (∑ σ, inner ℂ ((ghzStateVec (N + 1)).ofLp σ)
      (((WithLp.equiv 2 _).symm (M *ᵥ (ghzStateVec (N + 1)).ofLp)).ofLp σ)) =
      ∑ σ, (ghzStateVec (N + 1)).ofLp σ * (M *ᵥ (ghzStateVec (N + 1)).ofLp) σ := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [RCLike.inner_apply, ← Complex.star_def, hstar, mul_comm]; rfl
  rw [heq, hsum, hrow 0, hrow 1, ← mul_add, ← mul_assoc, hs]

/-- Single-site observable `X : CStarMatrix S S ℂ` placed on site `{k}`. -/
def singleSiteObs {S : Type*} (k : ℕ) (X : CStarMatrix S S ℂ) :
    CStarMatrix (({k} : Finset ℕ) → S) (({k} : Finset ℕ) → S) ℂ :=
  CStarMatrix.ofMatrix <| Matrix.of fun σ τ ↦
    X (σ ⟨k, Finset.mem_singleton_self k⟩) (τ ⟨k, Finset.mem_singleton_self k⟩)

theorem singleSiteObs_def {S : Type*} (k : ℕ) (X : CStarMatrix S S ℂ) :
    singleSiteObs k X = CStarMatrix.ofMatrix (Matrix.of fun σ τ ↦
      X (σ ⟨k, Finset.mem_singleton_self k⟩) (τ ⟨k, Finset.mem_singleton_self k⟩)) := by rfl

@[simp, grind =]
theorem singleSiteObs_apply {S : Type*} (k : ℕ) (X : CStarMatrix S S ℂ)
    (σ τ : ({k} : Finset ℕ) → S) : singleSiteObs k X σ τ =
      X (σ ⟨k, Finset.mem_singleton_self k⟩) (τ ⟨k, Finset.mem_singleton_self k⟩) := by rfl

/-- Product observable $X_0 \otimes X_1 \otimes \cdots \otimes X_{N-1}$ in
`prefixLocalAlgebra S N`. -/
def prefixProductObs {S : Type*} (N : ℕ) (X : Fin N → CStarMatrix S S ℂ) :
    prefixLocalAlgebra S N :=
  CStarMatrix.ofMatrix <| Matrix.of fun σ τ ↦
    ∏ m : Fin N, X m (σ ⟨m.1, mem_prefixRegion.mpr m.2⟩) (τ ⟨m.1, mem_prefixRegion.mpr m.2⟩)

theorem prefixProductObs_def {S : Type*} (N : ℕ) (X : Fin N → CStarMatrix S S ℂ) :
    prefixProductObs N X = CStarMatrix.ofMatrix (Matrix.of fun σ τ ↦ ∏ m : Fin N,
      X m (σ ⟨m.1, mem_prefixRegion.mpr m.2⟩) (τ ⟨m.1, mem_prefixRegion.mpr m.2⟩)) := by rfl

@[simp, grind =]
theorem prefixProductObs_apply {S : Type*} (N : ℕ) (X : Fin N → CStarMatrix S S ℂ)
    (σ τ : prefixRegion N → S) : prefixProductObs N X σ τ = ∏ m : Fin N,
      X m (σ ⟨m.1, mem_prefixRegion.mpr m.2⟩) (τ ⟨m.1, mem_prefixRegion.mpr m.2⟩) := by rfl

/-- `prefixProductObs N X` equals the ordered product of single-site inclusions inside
`prefixLocalAlgebra S N`. -/
theorem prefixProductObs_eq_listProd_cstarSpinInclusion {S : Type*} [Fintype S] [DecidableEq S]
    (N : ℕ) (X : Fin N → CStarMatrix S S ℂ) :
    prefixProductObs N X =
      (List.ofFn fun m : Fin N ↦
        cstarSpinInclusion (Finset.singleton_subset_iff.mpr (mem_prefixRegion.mpr m.2))
          (singleSiteObs m.1 (X m))).prod := by
  classical
  let mask (s : Finset (Fin N)) (σ τ : prefixRegion N → S) : ℂ :=
    if ∀ i : prefixRegion N, (∃ m ∈ s, m.1 = i.1) ∨ σ i = τ i then
      ∏ m ∈ s, X m (σ ⟨m.1, mem_prefixRegion.mpr m.2⟩) (τ ⟨m.1, mem_prefixRegion.mpr m.2⟩)
    else 0
  have hgen : ∀ l : List (Fin N), l.Nodup →
      (l.map fun m : Fin N ↦
        cstarSpinInclusion (Finset.singleton_subset_iff.mpr (mem_prefixRegion.mpr m.2))
          (singleSiteObs m.1 (X m))).prod =
        CStarMatrix.ofMatrix (Matrix.of (mask l.toFinset)) := by
    intro l hl; induction l with
    | nil =>
      apply CStarMatrix.ofMatrix.symm.injective; ext σ τ
      change (1 : Matrix (prefixRegion N → S) (prefixRegion N → S) ℂ) σ τ = mask ∅ σ τ
      rw [Matrix.one_apply]
      have hiff : σ = τ ↔ ∀ i : prefixRegion N,
          (∃ m ∈ (∅ : Finset (Fin N)), m.1 = i.1) ∨ σ i = τ i := by simp [funext_iff]
      simp [mask, hiff]
    | cons m₀ l ih =>
      rw [List.nodup_cons] at hl; have hm₀ : m₀ ∉ l.toFinset := by simpa using hl.1
      rw [List.map_cons, List.prod_cons, ih hl.2, List.toFinset_cons]
      apply CStarMatrix.ofMatrix.symm.injective; rw [CStarMatrix.ofMatrix_symm_mul]
      ext σ τ; simp only [Matrix.mul_apply, Equiv.symm_apply_apply, Matrix.of_apply]
      have hL : ∀ ρ : prefixRegion N → S, CStarMatrix.ofMatrix.symm (cstarSpinInclusion
            (Finset.singleton_subset_iff.mpr (mem_prefixRegion.mpr m₀.2))
            (singleSiteObs m₀.1 (X m₀))) σ ρ =
          if ∀ i : prefixRegion N, i.1 ≠ m₀.1 → σ i = ρ i then
            X m₀ (σ ⟨m₀.1, mem_prefixRegion.mpr m₀.2⟩) (ρ ⟨m₀.1, mem_prefixRegion.mpr m₀.2⟩)
          else 0 := fun ρ ↦ by
        rw [CStarAlgebra.ofMatrix_symm_cstarSpinInclusion, TauCeti.QuantumSpin.inclusion_apply]
        simp [singleSiteObs_apply]
      simp_rw [hL]
      let ρ₀ : prefixRegion N → S := fun i ↦ if i.1 = m₀.1 then τ i else σ i
      have hzero : ∀ ρ : prefixRegion N → S, ρ ≠ ρ₀ → (if ∀ i : prefixRegion N,
          i.1 ≠ m₀.1 → σ i = ρ i then X m₀ (σ ⟨m₀.1, mem_prefixRegion.mpr m₀.2⟩)
            (ρ ⟨m₀.1, mem_prefixRegion.mpr m₀.2⟩) else 0) * mask l.toFinset ρ τ = 0 :=
        fun ρ hne ↦ by
          simp only [mask]; split_ifs with h1 h2
          · exfalso; apply hne; ext i
            by_cases him : i.1 = m₀.1
            · rcases h2 i with ⟨m, hms, hme⟩ | heq
              · exact absurd (Fin.ext (hme.trans him) ▸ hms) hm₀
              · simpa [ρ₀, him] using heq
            · simp [ρ₀, him, (h1 i him).symm]
          all_goals simp
      rw [Fintype.sum_eq_single ρ₀ (fun ρ hne ↦ hzero ρ hne)]
      have hcond1 : ∀ i : prefixRegion N, i.1 ≠ m₀.1 → σ i = ρ₀ i := fun i hi ↦ by simp [ρ₀, hi]
      have hcond2 : (∀ i : prefixRegion N, (∃ m ∈ l.toFinset, m.1 = i.1) ∨ ρ₀ i = τ i) ↔
          (∀ i : prefixRegion N, (∃ m ∈ insert m₀ l.toFinset, m.1 = i.1) ∨ σ i = τ i) :=
        forall_congr' fun i ↦ by
          by_cases him : i.1 = m₀.1
          · exact iff_of_true (Or.inr (by simp [ρ₀, him]))
              (Or.inl ⟨m₀, Finset.mem_insert_self m₀ l.toFinset, him.symm⟩)
          · refine or_congr ⟨fun ⟨m, hm, hme⟩ ↦ ⟨m, Finset.mem_insert_of_mem hm, hme⟩, ?_⟩
              (by simp [ρ₀, him])
            rintro ⟨m, hm, hme⟩; rcases Finset.mem_insert.mp hm with rfl | hm'
            · exact absurd hme.symm him
            · exact ⟨m, hm', hme⟩
      have hs_val : (∏ m ∈ l.toFinset, X m (ρ₀ ⟨m.1, mem_prefixRegion.mpr m.2⟩)
          (τ ⟨m.1, mem_prefixRegion.mpr m.2⟩)) = ∏ m ∈ l.toFinset,
            X m (σ ⟨m.1, mem_prefixRegion.mpr m.2⟩) (τ ⟨m.1, mem_prefixRegion.mpr m.2⟩) :=
        Finset.prod_congr rfl fun m hm ↦ by
          simp [ρ₀, show m.1 ≠ m₀.1 from fun h ↦ hm₀ (Fin.ext h ▸ hm)]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond1 h]; simp only [mask, if_congr hcond2 rfl rfl]
      rw [show ρ₀ ⟨m₀.1, mem_prefixRegion.mpr m₀.2⟩ = τ ⟨m₀.1, mem_prefixRegion.mpr m₀.2⟩ by
        simp [ρ₀], hs_val, mul_ite, mul_zero, Finset.prod_insert hm₀]
  have hmap := hgen (List.finRange N) (List.nodup_finRange N)
  rw [← List.ofFn_eq_map, List.toFinset_finRange] at hmap; rw [hmap]
  apply CStarMatrix.ofMatrix.symm.injective; ext σ τ
  have hall : ∀ i : prefixRegion N, (∃ m ∈ (Finset.univ : Finset (Fin N)), m.1 = i.1) ∨
      σ i = τ i := fun i ↦ Or.inl ⟨⟨i.1, mem_prefixRegion.mp i.2⟩, Finset.mem_univ _, rfl⟩
  simp only [Equiv.symm_apply_apply, Matrix.of_apply, mask,
    ite_eq_left_iff.mpr fun h ↦ absurd hall h]; rfl

theorem quasiLocalSpinEmbed_prefixProductObs_eq_listProd {S : Type*} [Fintype S] [DecidableEq S]
    (N : ℕ) (X : Fin N → CStarMatrix S S ℂ) :
    quasiLocalSpinEmbed (prefixRegion N) (prefixProductObs N X) =
      (List.ofFn fun m : Fin N ↦
        quasiLocalSpinEmbed ({m.1} : Finset ℕ) (singleSiteObs m.1 (X m))).prod := by
  rw [prefixProductObs_eq_listProd_cstarSpinInclusion, map_list_prod, List.map_ofFn]
  refine congrArg (fun f ↦ (List.ofFn f).prod) (funext fun m ↦ ?_)
  exact quasiLocalSpinEmbed_cstarSpinInclusion _ _

/-- Product-observable GHZ correlation formula `\label{eq_phi_GHZ}` (`main.tex` line 466):
$\varphi_{\mathrm{GHZ}}(X_0 \otimes \cdots \otimes X_{N-1}) =
\frac{1}{2}\big(\prod_m X_{m; 00} + \prod_m X_{m; 11}\big)$. -/
theorem ghzLimitState_prefixProductObs (N : ℕ) (X : Fin N → CStarMatrix (Fin 2) (Fin 2) ℂ) :
    ghzLimitState (quasiLocalSpinEmbed (prefixRegion N) (prefixProductObs N X)) =
      (1 / 2 : ℂ) * ((∏ m : Fin N, X m 0 0) + (∏ m : Fin N, X m 1 1)) := by
  rw [ghzLimitState_embed_eq, prefixProductObs_apply, prefixProductObs_apply]

theorem ghzLimitState_prod_singleSiteObs (N : ℕ) (X : Fin N → CStarMatrix (Fin 2) (Fin 2) ℂ) :
    ghzLimitState (List.ofFn fun m : Fin N ↦
        quasiLocalSpinEmbed ({m.1} : Finset ℕ) (singleSiteObs m.1 (X m))).prod =
      (1 / 2 : ℂ) * ((∏ m : Fin N, X m 0 0) + (∏ m : Fin N, X m 1 1)) := by
  rw [← quasiLocalSpinEmbed_prefixProductObs_eq_listProd, ghzLimitState_prefixProductObs]

end Papers.arxiv_2503_06546
