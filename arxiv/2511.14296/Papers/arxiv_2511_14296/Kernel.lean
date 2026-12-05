module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinonso Onah, Roman Firt, Kristel
   Michielsen, "Empirical Quantum Advantage in Constrained Optimization from Encoded Unitary
   Designs", arXiv:2511.14296 (v1), https://arxiv.org/abs/2511.14296. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import PaperLib.LinearAlgebra.QuantumInformation.StabilizerState
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Data.Finset.Powerset
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# CE-QAOA Kernel, One-Hot Encoding Isometries, XY Mixers, and Permutation Group Actions

This module formalizes the foundational constrained-encoding subspaces, qubit-qudit encoding
isometries, Dicke states, block-XY mixer and encoded CE-QAOA circuit operators, the CE-QAOA kernel
structure, feasible zero-penalty level sets, and global $S_m \times S_n$ feasibility-preserving
permutation actions from `arXiv:2511.14296v1` under standard Lean axioms.

## Main declarations

- **Single-block one-hot subspace, qudit encoding isometry, and Dicke states**
  (`\ref{def:isometry}`, `main-ce-qaoa.tex:301, 338–348, 791–801`):
  `oneHotSubspace`, `mem_oneHotSubspace_iff`, `finrank_oneHotSubspace`, `quditKet`,
  `uniformQuditState`, `quditEncodingIsometry`, `quditEncodingIsometry_adjoint_comp_self`,
  `range_quditEncodingIsometry`, `quditEncodingIsometry_comp_adjoint`, `dickeState`,
  `dickeState_one`, `isNormalizedState_dickeState`.
- **Multi-block encoded one-hot space $\mathcal{H}_{\mathrm{OH}} = (\mathcal{H}_1)^{\otimes m}$**
  (`\ref{def:kernel-requirement}`, `\eqref{eq:init}`, `\ref{app:blocks}`):
  `blockWireEquiv`, `blockOneHotBitstring`, `card_filter_blockOneHotBitstring`,
  `forall_card_filter_block_eq_one_iff_exists_blockOneHotBitstring`, `blockOneHotKet`,
  `encodedOneHotSubspace`, `finrank_encodedOneHotSubspace`, `blockEncodingIsometry`,
  `uniformBlockState`, `ceQaoaInitState`, `isNormalizedState_ceQaoaInitState`,
  `bornProb_ceQaoaInitState_blockOneHotBitstring`.
- **Block-XY mixer and encoded CE-QAOA protocol unitaries**
  (`main-ce-qaoa.tex:595–602, 639–655, 870–876`):
  `xyPairOp`, `blockXYMixerOp`, `hoppingXYMixerOp`, `degNormalizedXYMixerOp`,
  `gapNormalizedXYMixerOp`, `multiBlockXYMixerOp`, `encodedCostMatrix`,
  `encodedBlockMixerMatrix`, `encodedMultiBlockMixerMatrix`, `encodedCEQAOALayer`,
  `encodedCEQAOAMatrix`, `encodedCEQAOAState`, `diagPhaseUnitary_mem_encodedOneHotSubspace`.
- **CE-QAOA kernel, feasible basis vectors, and $S_m \times S_n$ permutation actions**
  (`\ref{def:kernel-requirement}`, `\ref{def:feasible-basis}`, Remark `407–421`,
  `\ref{prop:feasibility-preserved}`, `app_ceqaoa.tex:90–210`):
  `rowColPermAction`, `matrixRowColPerm`, `CEQAOAKernel`, `CEQAOAKernel.cost`,
  `CEQAOAKernel.levelSet`, `CEQAOAKernel.feasibleSet`, `assignmentMatrix`,
  `IsBinaryPermMatrix`, `isBinaryPermMatrix_assignmentMatrix_iff_bijective`,
  `IsBinaryPermMatrix.matrixRowColPerm`, `matrixRowColPerm_assignmentMatrix_perm`,
  `permConstraintKernel`, `benchmark_three_by_three_perm_action`.
-/

@[expose] public section

namespace Papers.arxiv_2511_14296

open QuantumInformation
open scoped BigOperators InnerProductSpace Matrix MatrixGroups

/-! ### 1. Single-block one-hot subspace, qudit encoding isometry, and Dicke states -/

section SingleBlockEncoding

/-- Single-block one-hot subspace $\mathcal{H}_1 = \mathrm{span}\{|e_0\rangle, \dots,
|e_{n-1}\rangle\}$ of `QubitSpace n` (`main-ce-qaoa.tex:301`). -/
noncomputable def oneHotSubspace (n : ℕ) : Submodule ℂ (QubitSpace n) :=
  Submodule.span ℂ (Set.range (oneHotKet (n := n)))

lemma oneHotSubspace_def (n : ℕ) :
    oneHotSubspace n = Submodule.span ℂ (Set.range (oneHotKet (n := n))) := rfl

@[simp] lemma oneHotKet_mem_oneHotSubspace {n : ℕ} (k : Fin n) :
    oneHotKet k ∈ oneHotSubspace n := Submodule.subset_span ⟨k, rfl⟩

@[simp] lemma wState_mem_oneHotSubspace (n : ℕ) : wState n ∈ oneHotSubspace n :=
  Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ ↦ oneHotKet_mem_oneHotSubspace k)

theorem orthonormal_oneHotKet (n : ℕ) : Orthonormal ℂ (oneHotKet (n := n)) :=
  orthonormal_iff_ite.mpr inner_oneHotKet_oneHotKet

/-- A vector $\psi \in \mathrm{QubitSpace}(n)$ belongs to `oneHotSubspace n` iff all amplitudes
outside one-hot bitstrings vanish. -/
theorem mem_oneHotSubspace_iff {n : ℕ} (ψ : QubitSpace n) :
    ψ ∈ oneHotSubspace n ↔
      ∀ x : Fin n → Bool, (∀ k : Fin n, x ≠ oneHotBitstring k) → ψ.ofLp x = 0 := by
  refine ⟨fun hψ ↦ ?_, fun hψ ↦ ?_⟩
  · refine Submodule.span_induction ?_ (fun _ _ ↦ rfl)
      (fun u v _ _ hu hv x hx ↦ by simp [hu x hx, hv x hx])
      (fun c u _ hu x hx ↦ by simp [hu x hx]) hψ
    rintro _ ⟨k, rfl⟩ x hx; simp [hx k]
  · have hexp : ψ = ∑ k : Fin n, ψ.ofLp (oneHotBitstring k) • oneHotKet k := by
      ext x
      by_cases hx : ∃ k : Fin n, x = oneHotBitstring k
      · obtain ⟨k₀, rfl⟩ := hx; simp
      · push Not at hx; simp [hψ x hx, hx]
    rw [hexp]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (oneHotKet_mem_oneHotSubspace k)

lemma eq_sum_oneHotKet_of_mem_oneHotSubspace {n : ℕ} {ψ : QubitSpace n}
    (hψ : ψ ∈ oneHotSubspace n) :
    ψ = ∑ k : Fin n, ψ.ofLp (oneHotBitstring k) • oneHotKet k := by
  ext x
  by_cases hx : ∃ k : Fin n, x = oneHotBitstring k
  · obtain ⟨k₀, rfl⟩ := hx; simp
  · push Not at hx; simp [(mem_oneHotSubspace_iff ψ).mp hψ x hx, hx]

/-- The single-block one-hot subspace $\mathcal{H}_1$ has complex dimension $n$. -/
@[simp] theorem finrank_oneHotSubspace (n : ℕ) : Module.finrank ℂ (oneHotSubspace n) = n := by
  rw [oneHotSubspace_def, finrank_span_eq_card (orthonormal_oneHotKet n).linearIndependent,
    Fintype.card_fin]

/-- Standard computational basis ket $|j\rangle$ of `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def quditKet {n : ℕ} (j : Fin n) : EuclideanSpace ℂ (Fin n) :=
  EuclideanSpace.single j 1

lemma quditKet_def {n : ℕ} (j : Fin n) : quditKet j = EuclideanSpace.single j 1 := rfl

@[simp] lemma quditKet_apply {n : ℕ} (j i : Fin n) :
    (quditKet j).ofLp i = if i = j then 1 else 0 := by simp [quditKet_def]

theorem isNormalizedState_quditKet {n : ℕ} (j : Fin n) : IsNormalizedState (quditKet j) := by
  simp [quditKet_def]

/-- Uniform qudit state $\frac{1}{\sqrt{n}}\sum_{j=0}^{n-1} |j\rangle$ in
`EuclideanSpace ℂ (Fin n)`. -/
noncomputable def uniformQuditState (n : ℕ) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (fun _ : Fin n ↦ ((Real.sqrt n : ℝ) : ℂ)⁻¹)

lemma uniformQuditState_def (n : ℕ) :
    uniformQuditState n = WithLp.toLp 2 (fun _ : Fin n ↦ ((Real.sqrt n : ℝ) : ℂ)⁻¹) := rfl

@[simp] lemma uniformQuditState_apply {n : ℕ} (j : Fin n) :
    (uniformQuditState n).ofLp j = ((Real.sqrt n : ℝ) : ℂ)⁻¹ := rfl

/-- Qubit-qudit encoding linear isometry $V : \mathbb{C}^n \to (\mathbb{C}^2)^{\otimes n}$ sending
$|j\rangle \mapsto |e_j\rangle$ (`\label{def:isometry}`, `main-ce-qaoa.tex:791–801`). -/
noncomputable def quditEncodingIsometry (n : ℕ) : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] QubitSpace n where
  toLinearMap :=
    { toFun := fun φ ↦ ∑ j : Fin n, φ.ofLp j • oneHotKet j
      map_add' := fun φ ψ ↦ by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c φ ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
  norm_map' φ := by
    have hinner : ⟪∑ j : Fin n, φ.ofLp j • oneHotKet j,
        ∑ j : Fin n, φ.ofLp j • oneHotKet j⟫_ℂ = ⟪φ, φ⟫_ℂ := by
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        inner_oneHotKet_oneHotKet, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [RCLike.inner_apply, mul_comm]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact congrArg Complex.re hinner

lemma quditEncodingIsometry_apply {n : ℕ} (φ : EuclideanSpace ℂ (Fin n)) :
    quditEncodingIsometry n φ = ∑ j : Fin n, φ.ofLp j • oneHotKet j := rfl

@[simp] lemma quditEncodingIsometry_ofLp_oneHotBitstring {n : ℕ}
    (φ : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    (quditEncodingIsometry n φ).ofLp (oneHotBitstring j) = φ.ofLp j := by
  simp [quditEncodingIsometry_apply]

lemma quditEncodingIsometry_ofLp_of_ne {n : ℕ} (φ : EuclideanSpace ℂ (Fin n))
    {x : Fin n → Bool} (hx : ∀ j : Fin n, x ≠ oneHotBitstring j) :
    (quditEncodingIsometry n φ).ofLp x = 0 := by simp [quditEncodingIsometry_apply, hx]

@[simp] theorem quditEncodingIsometry_quditKet {n : ℕ} (j : Fin n) :
    quditEncodingIsometry n (quditKet j) = oneHotKet j := by
  simp [quditEncodingIsometry_apply, ite_smul]

@[simp] lemma quditEncodingIsometry_adjoint_apply {n : ℕ} (ψ : QubitSpace n) (j : Fin n) :
    ((quditEncodingIsometry n).toLinearMap.adjoint ψ).ofLp j = ψ.ofLp (oneHotBitstring j) := by
  have h : ⟪quditKet j, (quditEncodingIsometry n).toLinearMap.adjoint ψ⟫_ℂ =
      ψ.ofLp (oneHotBitstring j) := by
    rw [LinearMap.adjoint_inner_right, LinearIsometry.coe_toLinearMap,
      quditEncodingIsometry_quditKet, oneHotKet_def, inner_ket_left]
  simpa [quditKet_def, EuclideanSpace.inner_single_left] using h

@[simp] lemma quditEncodingIsometry_adjoint_oneHotKet {n : ℕ} (j : Fin n) :
    (quditEncodingIsometry n).toLinearMap.adjoint (oneHotKet j) = quditKet j := by
  ext i; simp [eq_comm]

/-- Isometric left-inverse identity $V^\dagger V = I_n$. -/
theorem quditEncodingIsometry_adjoint_comp_self (n : ℕ) :
    (quditEncodingIsometry n).toLinearMap.adjoint ∘ₗ (quditEncodingIsometry n).toLinearMap =
      LinearMap.id := by ext φ j; simp

/-- The range of `quditEncodingIsometry n` equals `oneHotSubspace n`. -/
@[simp] theorem range_quditEncodingIsometry (n : ℕ) :
    LinearMap.range (quditEncodingIsometry n).toLinearMap = oneHotSubspace n := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨φ, rfl⟩
    rw [LinearIsometry.coe_toLinearMap, quditEncodingIsometry_apply]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (oneHotKet_mem_oneHotSubspace j)
  · rw [oneHotSubspace_def, Submodule.span_le]
    rintro _ ⟨j, rfl⟩; exact ⟨quditKet j, quditEncodingIsometry_quditKet j⟩

/-- Projector identity $V V^\dagger = \Pi_{\mathcal{H}_1}$. -/
theorem quditEncodingIsometry_comp_adjoint (n : ℕ) :
    (quditEncodingIsometry n).toLinearMap ∘ₗ (quditEncodingIsometry n).toLinearMap.adjoint =
      ((oneHotSubspace n).starProjection : QubitSpace n →ₗ[ℂ] QubitSpace n) := by
  ext1 ψ; symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw ↦ ?_
  · rw [← range_quditEncodingIsometry]
    exact ⟨(quditEncodingIsometry n).toLinearMap.adjoint ψ, rfl⟩
  · rw [← range_quditEncodingIsometry] at hw
    obtain ⟨φ, rfl⟩ := hw
    rw [inner_sub_left, ← LinearMap.adjoint_inner_left, LinearMap.comp_apply,
      ← LinearMap.adjoint_inner_left, ← LinearMap.comp_apply,
      quditEncodingIsometry_adjoint_comp_self, LinearMap.id_apply, sub_self]

@[simp] theorem quditEncodingIsometry_uniformQuditState (n : ℕ) :
    quditEncodingIsometry n (uniformQuditState n) = wState n := by
  rw [quditEncodingIsometry_apply, wState_def, Finset.smul_sum]; rfl

theorem isNormalizedState_uniformQuditState {n : ℕ} (hn : 0 < n) :
    IsNormalizedState (uniformQuditState n) := by
  rw [isNormalizedState_iff, ← (quditEncodingIsometry n).norm_map,
    quditEncodingIsometry_uniformQuditState]
  exact isNormalizedState_wState hn

/-- The $n$-qubit $k$-hot Dicke state $|D_k^{(n)}\rangle = \binom{n}{k}^{-1/2}
\sum_{\|x\|_1 = k} |x\rangle$ (`main-ce-qaoa.tex:344`). -/
noncomputable def dickeState (n k : ℕ) : QubitSpace n :=
  ((Real.sqrt (Nat.choose n k) : ℝ) : ℂ)⁻¹ •
    ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ (Finset.univ.filter (fun i ↦ x i)).card = k),
      ket x

lemma dickeState_def (n k : ℕ) :
    dickeState n k =
      ((Real.sqrt (Nat.choose n k) : ℝ) : ℂ)⁻¹ •
        ∑ x ∈ Finset.univ.filter
          (fun x : Fin n → Bool ↦ (Finset.univ.filter (fun i ↦ x i)).card = k), ket x := rfl

private lemma card_filter_hammingWeight_eq (n k : ℕ) :
    (Finset.univ.filter
      (fun x : Fin n → Bool ↦ (Finset.univ.filter (fun i ↦ x i)).card = k)).card =
      Nat.choose n k := by
  have hcard : ((Finset.univ : Finset (Fin n)).powersetCard k).card = Nat.choose n k := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hcard]
  refine Finset.card_bij (fun x _ ↦ Finset.univ.filter fun i : Fin n ↦ x i)
    (fun x hx ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩)
    (fun x₁ _ x₂ _ h ↦ funext fun i ↦ ?_)
    (fun s hs ↦ ⟨fun i ↦ decide (i ∈ s), ?_, by ext i; simp⟩)
  · have hm := Finset.ext_iff.mp h i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact Bool.eq_iff_iff.mpr hm
  · rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    convert (Finset.mem_powersetCard.mp hs).2 using 1
    congr 1; ext i; simp

/-- The $1$-hot Dicke state $|D_1^{(n)}\rangle$ coincides with `wState n`. -/
@[simp] theorem dickeState_one (n : ℕ) : dickeState n 1 = wState n := by
  rw [dickeState_def, wState_def, Nat.choose_one_right]
  congr 1
  have hset : Finset.univ.filter
      (fun x : Fin n → Bool ↦ (Finset.univ.filter (fun i ↦ x i)).card = 1) =
      Finset.univ.image (oneHotBitstring (n := n)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      card_filter_eq_one_iff_exists_oneHotBitstring]
    exact exists_congr fun _ ↦ eq_comm
  rw [hset, Finset.sum_image (fun _ _ _ _ h ↦ oneHotBitstring_injective h)]; rfl

/-- For $k \le n$, the Dicke state `dickeState n k` is normalized. -/
theorem isNormalizedState_dickeState {n k : ℕ} (hk : k ≤ n) :
    IsNormalizedState (dickeState n k) := by
  set S := Finset.univ.filter
    (fun x : Fin n → Bool ↦ (Finset.univ.filter (fun i ↦ x i)).card = k)
  rw [← isProbDist_bornProb_iff, ProbabilityTheory.isProbDist_iff]
  refine ⟨bornProb_nonneg _, ?_⟩
  have hsum_ket : ∀ x : Fin n → Bool, (∑ y ∈ S, ket y).ofLp x = if x ∈ S then 1 else 0 :=
    fun x ↦ by simp [ket_apply]
  have hcoord : ∀ x : Fin n → Bool, bornProb (dickeState n k) x =
      if x ∈ S then (Nat.choose n k : ℝ)⁻¹ else 0 := fun x ↦ by
    rw [bornProb_apply, dickeState_def, PiLp.smul_apply, hsum_ket, smul_eq_mul]
    split_ifs with hx
    · rw [mul_one, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    · simp
  simp_rw [hcoord]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    card_filter_hammingWeight_eq, nsmul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne')]

end SingleBlockEncoding

/-! ### 2. Multi-block encoded one-hot space -/

section MultiBlockEncoding

/-- Canonical wire indexing `(b, j) ↦ b * n + j` identifying block $b \in \mathrm{Fin}\,m$ and
local wire $j \in \mathrm{Fin}\,n$ with global wire $w \in \mathrm{Fin}\,(m \cdot n)$
(`main-ce-qaoa.tex:522, 668`). -/
def blockWireEquiv (m n : ℕ) : Fin m × Fin n ≃ Fin (m * n) := finProdFinEquiv

lemma blockWireEquiv_def (m n : ℕ) : blockWireEquiv m n = finProdFinEquiv := rfl

@[simp] lemma val_blockWireEquiv {m n : ℕ} (b : Fin m) (j : Fin n) :
    (blockWireEquiv m n (b, j)).val = b.val * n + j.val := by
  simp [blockWireEquiv_def, Nat.mul_comm, Nat.add_comm]

/-- Multi-block one-hot bitstring encoding $z : \mathrm{Fin}\,m \to \mathrm{Fin}\,n$, active on
wire $(b, j)$ iff $j = z(b)$. -/
def blockOneHotBitstring {m n : ℕ} (z : Fin m → Fin n) : Fin (m * n) → Bool :=
  fun w ↦ decide (((blockWireEquiv m n).symm w).2 = z ((blockWireEquiv m n).symm w).1)

lemma blockOneHotBitstring_def {m n : ℕ} (z : Fin m → Fin n) :
    blockOneHotBitstring z =
      fun w ↦ decide (((blockWireEquiv m n).symm w).2 = z ((blockWireEquiv m n).symm w).1) := rfl

@[simp] lemma blockOneHotBitstring_blockWireEquiv {m n : ℕ} (z : Fin m → Fin n)
    (b : Fin m) (j : Fin n) :
    blockOneHotBitstring z (blockWireEquiv m n (b, j)) = decide (j = z b) := by
  simp [blockOneHotBitstring_def]

lemma blockOneHotBitstring_comp_blockWireEquiv {m n : ℕ} (z : Fin m → Fin n) (b : Fin m) :
    (fun j : Fin n ↦ blockOneHotBitstring z (blockWireEquiv m n (b, j))) =
      oneHotBitstring (z b) := by ext j; simp

/-- The assignment $z \mapsto \mathrm{blockOneHotBitstring}\,z$ is injective. -/
theorem blockOneHotBitstring_injective {m n : ℕ} :
    Function.Injective (blockOneHotBitstring (m := m) (n := n)) := by
  intro z₁ z₂ h; funext b
  simpa using (congrFun h (blockWireEquiv m n (b, z₁ b))).symm

@[simp] lemma blockOneHotBitstring_inj {m n : ℕ} {z₁ z₂ : Fin m → Fin n} :
    blockOneHotBitstring z₁ = blockOneHotBitstring z₂ ↔ z₁ = z₂ :=
  blockOneHotBitstring_injective.eq_iff

/-- Every multi-block one-hot bitstring has total Hamming weight $m$. -/
@[simp] theorem card_filter_blockOneHotBitstring {m n : ℕ} (z : Fin m → Fin n) :
    (Finset.univ.filter (fun w : Fin (m * n) ↦ blockOneHotBitstring z w)).card = m := by
  trans (Finset.univ : Finset (Fin m)).card
  · symm
    refine Finset.card_bij (fun b _ ↦ blockWireEquiv m n (b, z b))
      (fun b _ ↦ by simp)
      (fun b₁ _ b₂ _ h ↦ by simpa using congrArg Prod.fst ((blockWireEquiv m n).injective h))
      (fun w hw ↦ ?_)
    obtain ⟨⟨b, j⟩, rfl⟩ := (blockWireEquiv m n).surjective w
    have hj : j = z b := by simpa using hw
    exact ⟨b, Finset.mem_univ b, by simp [hj]⟩
  · simp

/-- A bitstring $x : \mathrm{Fin}\,(m \cdot n) \to \mathrm{Bool}$ has Hamming weight $1$ in every
block iff $x = \mathrm{blockOneHotBitstring}\,z$ for some $z$. -/
theorem forall_card_filter_block_eq_one_iff_exists_blockOneHotBitstring {m n : ℕ}
    (x : Fin (m * n) → Bool) :
    (∀ b : Fin m, (Finset.univ.filter (fun j : Fin n ↦ x (blockWireEquiv m n (b, j)))).card = 1) ↔
      ∃ z : Fin m → Fin n, x = blockOneHotBitstring z := by
  refine ⟨fun h ↦ ?_, fun ⟨z, hz⟩ b ↦ ?_⟩
  · have hex : ∀ b : Fin m, ∃ k : Fin n,
        (fun j : Fin n ↦ x (blockWireEquiv m n (b, j))) = oneHotBitstring k := fun b ↦
      (card_filter_eq_one_iff_exists_oneHotBitstring _).mp (h b)
    choose z hz using hex
    refine ⟨z, funext fun w ↦ ?_⟩
    obtain ⟨⟨b, j⟩, rfl⟩ := (blockWireEquiv m n).surjective w
    simpa using congrFun (hz b) j
  · subst hz
    simp_rw [blockOneHotBitstring_blockWireEquiv, ← oneHotBitstring_apply]
    exact (card_filter_eq_one_iff_exists_oneHotBitstring _).mpr ⟨z b, rfl⟩

/-- Encoded computational basis ket $|e_{z_0}\rangle \otimes \cdots \otimes |e_{z_{m-1}}\rangle$
in `QubitSpace (m * n)`. -/
noncomputable def blockOneHotKet {m n : ℕ} (z : Fin m → Fin n) : QubitSpace (m * n) :=
  ket (blockOneHotBitstring z)

lemma blockOneHotKet_def {m n : ℕ} (z : Fin m → Fin n) :
    blockOneHotKet z = ket (blockOneHotBitstring z) := rfl

@[simp] lemma blockOneHotKet_apply {m n : ℕ} (z : Fin m → Fin n) (x : Fin (m * n) → Bool) :
    (blockOneHotKet z).ofLp x = if x = blockOneHotBitstring z then 1 else 0 := by
  rw [blockOneHotKet_def, ket_apply]

theorem inner_blockOneHotKet_blockOneHotKet {m n : ℕ} (z₁ z₂ : Fin m → Fin n) :
    ⟪blockOneHotKet z₁, blockOneHotKet z₂⟫_ℂ = if z₁ = z₂ then 1 else 0 := by
  simp [blockOneHotKet_def, inner_ket_left, @eq_comm _ z₁ z₂]

theorem orthonormal_blockOneHotKet (m n : ℕ) :
    Orthonormal ℂ (blockOneHotKet (m := m) (n := n)) :=
  orthonormal_iff_ite.mpr inner_blockOneHotKet_blockOneHotKet

/-- Multi-block encoded one-hot subspace $\mathcal{H}_{\mathrm{OH}} = (\mathcal{H}_1)^{\otimes m}$
of `QubitSpace (m * n)` (`\label{def:kernel-requirement}`, `main-ce-qaoa.tex:299`). -/
noncomputable def encodedOneHotSubspace (m n : ℕ) : Submodule ℂ (QubitSpace (m * n)) :=
  Submodule.span ℂ (Set.range (blockOneHotKet (m := m) (n := n)))

lemma encodedOneHotSubspace_def (m n : ℕ) :
    encodedOneHotSubspace m n =
      Submodule.span ℂ (Set.range (blockOneHotKet (m := m) (n := n))) := rfl

@[simp] lemma blockOneHotKet_mem_encodedOneHotSubspace {m n : ℕ} (z : Fin m → Fin n) :
    blockOneHotKet z ∈ encodedOneHotSubspace m n := Submodule.subset_span ⟨z, rfl⟩

/-- Coordinate characterization of membership in `encodedOneHotSubspace m n`. -/
theorem mem_encodedOneHotSubspace_iff {m n : ℕ} (ψ : QubitSpace (m * n)) :
    ψ ∈ encodedOneHotSubspace m n ↔
      ∀ x : Fin (m * n) → Bool,
        (∀ z : Fin m → Fin n, x ≠ blockOneHotBitstring z) → ψ.ofLp x = 0 := by
  refine ⟨fun hψ ↦ ?_, fun hψ ↦ ?_⟩
  · refine Submodule.span_induction ?_ (fun _ _ ↦ rfl)
      (fun u v _ _ hu hv x hx ↦ by simp [hu x hx, hv x hx])
      (fun c u _ hu x hx ↦ by simp [hu x hx]) hψ
    rintro _ ⟨z, rfl⟩ x hx; simp [hx z]
  · have hexp : ψ = ∑ z : Fin m → Fin n, ψ.ofLp (blockOneHotBitstring z) • blockOneHotKet z := by
      ext x
      by_cases hx : ∃ z : Fin m → Fin n, x = blockOneHotBitstring z
      · obtain ⟨z₀, rfl⟩ := hx; simp
      · push Not at hx; simp [hψ x hx, hx]
    rw [hexp]
    exact Submodule.sum_mem _ fun z _ ↦
      Submodule.smul_mem _ _ (blockOneHotKet_mem_encodedOneHotSubspace z)

/-- The multi-block encoded one-hot subspace has complex dimension $n^m$ (`app_ceqaoa.tex:31`). -/
@[simp] theorem finrank_encodedOneHotSubspace (m n : ℕ) :
    Module.finrank ℂ (encodedOneHotSubspace m n) = n ^ m := by
  rw [encodedOneHotSubspace_def,
    finrank_span_eq_card (orthonormal_blockOneHotKet m n).linearIndependent, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

/-- Multi-block encoding linear isometry mapping `EuclideanSpace.single z 1` to
`blockOneHotKet z`. -/
noncomputable def blockEncodingIsometry (m n : ℕ) :
    EuclideanSpace ℂ (Fin m → Fin n) →ₗᵢ[ℂ] QubitSpace (m * n) where
  toLinearMap :=
    { toFun := fun φ ↦ ∑ z : Fin m → Fin n, φ.ofLp z • blockOneHotKet z
      map_add' := fun φ ψ ↦ by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c φ ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
  norm_map' φ := by
    have hinner : ⟪∑ z : Fin m → Fin n, φ.ofLp z • blockOneHotKet z,
        ∑ z : Fin m → Fin n, φ.ofLp z • blockOneHotKet z⟫_ℂ = ⟪φ, φ⟫_ℂ := by
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        inner_blockOneHotKet_blockOneHotKet, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun z _ ↦ by rw [RCLike.inner_apply, mul_comm]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact congrArg Complex.re hinner

lemma blockEncodingIsometry_apply {m n : ℕ} (φ : EuclideanSpace ℂ (Fin m → Fin n)) :
    blockEncodingIsometry m n φ = ∑ z : Fin m → Fin n, φ.ofLp z • blockOneHotKet z := rfl

@[simp] lemma blockEncodingIsometry_ofLp_blockOneHotBitstring {m n : ℕ}
    (φ : EuclideanSpace ℂ (Fin m → Fin n)) (z : Fin m → Fin n) :
    (blockEncodingIsometry m n φ).ofLp (blockOneHotBitstring z) = φ.ofLp z := by
  simp [blockEncodingIsometry_apply]

lemma blockEncodingIsometry_ofLp_of_ne {m n : ℕ} (φ : EuclideanSpace ℂ (Fin m → Fin n))
    {x : Fin (m * n) → Bool} (hx : ∀ z : Fin m → Fin n, x ≠ blockOneHotBitstring z) :
    (blockEncodingIsometry m n φ).ofLp x = 0 := by simp [blockEncodingIsometry_apply, hx]

@[simp] theorem blockEncodingIsometry_single {m n : ℕ} (z : Fin m → Fin n) :
    blockEncodingIsometry m n (EuclideanSpace.single z 1) = blockOneHotKet z := by
  simp [blockEncodingIsometry_apply, ite_smul]

@[simp] lemma blockEncodingIsometry_adjoint_apply {m n : ℕ}
    (ψ : QubitSpace (m * n)) (z : Fin m → Fin n) :
    ((blockEncodingIsometry m n).toLinearMap.adjoint ψ).ofLp z =
      ψ.ofLp (blockOneHotBitstring z) := by
  have h : ⟪EuclideanSpace.single z (1 : ℂ), (blockEncodingIsometry m n).toLinearMap.adjoint ψ⟫_ℂ =
      ψ.ofLp (blockOneHotBitstring z) := by
    rw [LinearMap.adjoint_inner_right, LinearIsometry.coe_toLinearMap,
      blockEncodingIsometry_single, blockOneHotKet_def, inner_ket_left]
  simpa [EuclideanSpace.inner_single_left] using h

/-- Left-inverse identity $(V^{\otimes m})^\dagger V^{\otimes m} = I_{n^m}$. -/
theorem blockEncodingIsometry_adjoint_comp_self (m n : ℕ) :
    (blockEncodingIsometry m n).toLinearMap.adjoint ∘ₗ (blockEncodingIsometry m n).toLinearMap =
      LinearMap.id := by ext φ z; simp

@[simp] theorem range_blockEncodingIsometry (m n : ℕ) :
    LinearMap.range (blockEncodingIsometry m n).toLinearMap = encodedOneHotSubspace m n := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨φ, rfl⟩
    rw [LinearIsometry.coe_toLinearMap, blockEncodingIsometry_apply]
    exact Submodule.sum_mem _ fun z _ ↦
      Submodule.smul_mem _ _ (blockOneHotKet_mem_encodedOneHotSubspace z)
  · rw [encodedOneHotSubspace_def, Submodule.span_le]
    rintro _ ⟨z, rfl⟩; exact ⟨EuclideanSpace.single z 1, blockEncodingIsometry_single z⟩

/-- Orthogonal projector identity $V^{\otimes m} (V^{\otimes m})^\dagger =
\Pi_{\mathcal{H}_{\mathrm{OH}}}$ (`app_ceqaoa.tex:27`). -/
theorem blockEncodingIsometry_comp_adjoint (m n : ℕ) :
    (blockEncodingIsometry m n).toLinearMap ∘ₗ (blockEncodingIsometry m n).toLinearMap.adjoint =
      ((encodedOneHotSubspace m n).starProjection :
        QubitSpace (m * n) →ₗ[ℂ] QubitSpace (m * n)) := by
  ext1 ψ; symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw ↦ ?_
  · rw [← range_blockEncodingIsometry]
    exact ⟨(blockEncodingIsometry m n).toLinearMap.adjoint ψ, rfl⟩
  · rw [← range_blockEncodingIsometry] at hw
    obtain ⟨φ, rfl⟩ := hw
    rw [inner_sub_left, ← LinearMap.adjoint_inner_left, LinearMap.comp_apply,
      ← LinearMap.adjoint_inner_left, ← LinearMap.comp_apply,
      blockEncodingIsometry_adjoint_comp_self, LinearMap.id_apply, sub_self]

/-- Uniform encoded state $n^{-m/2} \sum_{z \in [n]^m} |z\rangle$ in
`EuclideanSpace ℂ (Fin m → Fin n)`. -/
noncomputable def uniformBlockState (m n : ℕ) : EuclideanSpace ℂ (Fin m → Fin n) :=
  WithLp.toLp 2 (fun _ : Fin m → Fin n ↦ ((Real.sqrt ((n : ℝ) ^ m) : ℝ) : ℂ)⁻¹)

lemma uniformBlockState_def (m n : ℕ) :
    uniformBlockState m n =
      WithLp.toLp 2 (fun _ : Fin m → Fin n ↦ ((Real.sqrt ((n : ℝ) ^ m) : ℝ) : ℂ)⁻¹) := rfl

@[simp] lemma uniformBlockState_apply {m n : ℕ} (z : Fin m → Fin n) :
    (uniformBlockState m n).ofLp z = ((Real.sqrt ((n : ℝ) ^ m) : ℝ) : ℂ)⁻¹ := rfl

/-- Initial multi-block $W_n^{\otimes m}$ product state $|s_0\rangle$ of CE-QAOA
(`\label{eq:init}`, `main-ce-qaoa.tex:328, 432`). -/
noncomputable def ceQaoaInitState (m n : ℕ) : QubitSpace (m * n) :=
  ((Real.sqrt ((n : ℝ) ^ m) : ℝ) : ℂ)⁻¹ • ∑ z : Fin m → Fin n, blockOneHotKet z

lemma ceQaoaInitState_def (m n : ℕ) :
    ceQaoaInitState m n =
      ((Real.sqrt ((n : ℝ) ^ m) : ℝ) : ℂ)⁻¹ • ∑ z : Fin m → Fin n, blockOneHotKet z := rfl

@[simp] theorem blockEncodingIsometry_uniformBlockState (m n : ℕ) :
    blockEncodingIsometry m n (uniformBlockState m n) = ceQaoaInitState m n := by
  rw [blockEncodingIsometry_apply, ceQaoaInitState_def, Finset.smul_sum]; rfl

@[simp] theorem ceQaoaInitState_mem_encodedOneHotSubspace (m n : ℕ) :
    ceQaoaInitState m n ∈ encodedOneHotSubspace m n :=
  Submodule.smul_mem _ _ (Submodule.sum_mem _ fun z _ ↦ blockOneHotKet_mem_encodedOneHotSubspace z)

/-- Born-rule probability of `ceQaoaInitState m n` on `blockOneHotBitstring z` equals $n^{-m}$. -/
theorem bornProb_ceQaoaInitState_blockOneHotBitstring {m n : ℕ} (z : Fin m → Fin n) :
    bornProb (ceQaoaInitState m n) (blockOneHotBitstring z) = ((n : ℝ) ^ m)⁻¹ := by
  rw [← blockEncodingIsometry_uniformBlockState, bornProb_apply,
    blockEncodingIsometry_ofLp_blockOneHotBitstring, uniformBlockState_apply, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt (pow_nonneg (Nat.cast_nonneg n) m)]

/-- Born-rule probability of `ceQaoaInitState m n` vanishes off block-one-hot bitstrings. -/
theorem bornProb_ceQaoaInitState_of_ne_blockOneHotBitstring {m n : ℕ}
    {x : Fin (m * n) → Bool} (hx : ∀ z : Fin m → Fin n, x ≠ blockOneHotBitstring z) :
    bornProb (ceQaoaInitState m n) x = 0 := by
  rw [← blockEncodingIsometry_uniformBlockState, bornProb_apply,
    blockEncodingIsometry_ofLp_of_ne _ hx, norm_zero, sq, zero_mul]

/-- When $n > 0$, `ceQaoaInitState m n` is a normalized quantum state. -/
theorem isNormalizedState_ceQaoaInitState {m n : ℕ} (hn : 0 < n) :
    IsNormalizedState (ceQaoaInitState m n) := by
  rw [← isProbDist_bornProb_iff, ProbabilityTheory.isProbDist_iff]
  refine ⟨bornProb_nonneg _, ?_⟩
  have hite : ∀ x : Fin (m * n) → Bool, bornProb (ceQaoaInitState m n) x =
      if x ∈ Finset.univ.image (blockOneHotBitstring (m := m) (n := n)) then ((n : ℝ) ^ m)⁻¹
      else 0 := fun x ↦ by
    split_ifs with hx
    · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
      exact bornProb_ceQaoaInitState_blockOneHotBitstring z
    · exact bornProb_ceQaoaInitState_of_ne_blockOneHotBitstring fun z hz ↦
        hx (Finset.mem_image.mpr ⟨z, Finset.mem_univ z, hz.symm⟩)
  simp_rw [hite]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    Finset.card_image_of_injective _ blockOneHotBitstring_injective, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    mul_inv_cancel₀ (pow_ne_zero m (Nat.cast_ne_zero.mpr hn.ne'))]

theorem isNormalizedState_uniformBlockState {m n : ℕ} (hn : 0 < n) :
    IsNormalizedState (uniformBlockState m n) := by
  rw [isNormalizedState_iff, ← (blockEncodingIsometry m n).norm_map,
    blockEncodingIsometry_uniformBlockState]
  exact isNormalizedState_ceQaoaInitState hn

end MultiBlockEncoding

/-! ### 3. Block-XY mixer and encoded CE-QAOA protocol unitaries -/

section BlockXYMixerAndCircuit

/-- Two-local XY pair operator $X_i X_j + Y_i Y_j$ on `QubitSpace n` (`main-ce-qaoa.tex:596`). -/
noncomputable def xyPairOp {n : ℕ} (i j : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  pauliXOp i ∘ₗ pauliXOp j + pauliYOp i ∘ₗ pauliYOp j

lemma xyPairOp_def {n : ℕ} (i j : Fin n) :
    xyPairOp i j = pauliXOp i ∘ₗ pauliXOp j + pauliYOp i ∘ₗ pauliYOp j := rfl

@[simp] lemma xyPairOp_apply {n : ℕ} (i j : Fin n) (ψ : QubitSpace n) :
    xyPairOp i j ψ = pauliXOp i (pauliXOp j ψ) + pauliYOp i (pauliYOp j ψ) := rfl

/-- Unnormalized single-block XY mixer Hamiltonian
$H_M^{(b)} = \sum_{0 \le i < j \le n - 1} (X_i X_j + Y_i Y_j)$ (`\eqref{eq:mixer}`). -/
noncomputable def blockXYMixerOp (n : ℕ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), xyPairOp p.1 p.2

lemma blockXYMixerOp_def (n : ℕ) :
    blockXYMixerOp n =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), xyPairOp p.1 p.2 := rfl

/-- Hopping-normalized single-block XY mixer $\frac{1}{2} H_M^{(b)}$. -/
noncomputable def hoppingXYMixerOp (n : ℕ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  (2 : ℂ)⁻¹ • blockXYMixerOp n

lemma hoppingXYMixerOp_def (n : ℕ) : hoppingXYMixerOp n = (2 : ℂ)⁻¹ • blockXYMixerOp n := rfl

/-- Degree-normalized single-block XY mixer $\frac{1}{n - 1} H_M^{(b)}$ (`Def. 1(c)`). -/
noncomputable def degNormalizedXYMixerOp (n : ℕ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  ((n - 1 : ℝ) : ℂ)⁻¹ • blockXYMixerOp n

lemma degNormalizedXYMixerOp_def (n : ℕ) :
    degNormalizedXYMixerOp n = ((n - 1 : ℝ) : ℂ)⁻¹ • blockXYMixerOp n := rfl

/-- Spectral-gap-normalized single-block XY mixer $\frac{1}{n} H_M^{(b)}$ (`Prop. 2`). -/
noncomputable def gapNormalizedXYMixerOp (n : ℕ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  ((n : ℝ) : ℂ)⁻¹ • blockXYMixerOp n

lemma gapNormalizedXYMixerOp_def (n : ℕ) :
    gapNormalizedXYMixerOp n = ((n : ℝ) : ℂ)⁻¹ • blockXYMixerOp n := rfl

/-- Multi-block XY mixer Hamiltonian on `QubitSpace (m * n)` (`main-ce-qaoa.tex:668, 893`). -/
noncomputable def multiBlockXYMixerOp (m n : ℕ) : QubitSpace (m * n) →ₗ[ℂ] QubitSpace (m * n) :=
  ∑ b : Fin m, ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
    xyPairOp (blockWireEquiv m n (b, p.1)) (blockWireEquiv m n (b, p.2))

lemma multiBlockXYMixerOp_def (m n : ℕ) :
    multiBlockXYMixerOp m n =
      ∑ b : Fin m, ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        xyPairOp (blockWireEquiv m n (b, p.1)) (blockWireEquiv m n (b, p.2)) := rfl

/-- Encoded-space diagonal cost unitary $U_C(\gamma) = \mathrm{diag}(e^{-i\gamma C(z)})$ on
`Fin m → Fin n` (`main-ce-qaoa.tex:868–872`). -/
noncomputable def encodedCostMatrix {m n : ℕ} (C : (Fin m → Fin n) → ℝ) (γ : ℝ) :
    Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ :=
  Matrix.diagonal fun z ↦ Complex.exp (-Complex.I * γ * C z)

lemma encodedCostMatrix_def {m n : ℕ} (C : (Fin m → Fin n) → ℝ) (γ : ℝ) :
    encodedCostMatrix C γ = Matrix.diagonal fun z ↦ Complex.exp (-Complex.I * γ * C z) := rfl

@[simp] lemma encodedCostMatrix_apply_same {m n : ℕ} (C : (Fin m → Fin n) → ℝ) (γ : ℝ)
    (z : Fin m → Fin n) :
    encodedCostMatrix C γ z z = Complex.exp (-Complex.I * γ * C z) := by
  simp [encodedCostMatrix_def]

lemma encodedCostMatrix_apply_ne {m n : ℕ} (C : (Fin m → Fin n) → ℝ) (γ : ℝ)
    {z w : Fin m → Fin n} (h : z ≠ w) : encodedCostMatrix C γ z w = 0 := by
  simp [encodedCostMatrix_def, h]

@[simp] lemma encodedCostMatrix_zero_right {m n : ℕ} (C : (Fin m → Fin n) → ℝ) :
    encodedCostMatrix C 0 = 1 := by simp [encodedCostMatrix_def]

/-- `encodedCostMatrix C γ` is a unitary matrix on `Fin m → Fin n`. -/
theorem encodedCostMatrix_mem_unitaryGroup {m n : ℕ} (C : (Fin m → Fin n) → ℝ) (γ : ℝ) :
    encodedCostMatrix C γ ∈ Matrix.unitaryGroup (Fin m → Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, encodedCostMatrix_def,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2
  ext z
  have hre : (-Complex.I * (γ : ℂ) * (C z : ℂ)).re = 0 := by simp [mul_assoc]
  have hnorm : ‖Complex.exp (-Complex.I * (γ : ℂ) * (C z : ℂ))‖ = 1 := by
    rw [Complex.norm_exp, hre, Real.exp_zero]
  rw [Pi.star_apply, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; simp

/-- Single-block encoded qudit XY mixer unitary $e^{-i\beta A(K_n)}$ on `Fin n`
(`\label{prop:quditization}`, `main-ce-qaoa.tex:824`). -/
noncomputable def encodedBlockMixerMatrix (n : ℕ) (β : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  NormedSpace.exp (-Complex.I • (β : ℂ) • ((SimpleGraph.completeGraph (Fin n)).adjMatrix ℂ))

lemma encodedBlockMixerMatrix_def (n : ℕ) (β : ℝ) :
    encodedBlockMixerMatrix n β =
      NormedSpace.exp (-Complex.I • (β : ℂ) • ((SimpleGraph.completeGraph (Fin n)).adjMatrix ℂ)) :=
  rfl

@[simp] lemma encodedBlockMixerMatrix_zero (n : ℕ) : encodedBlockMixerMatrix n 0 = 1 := by
  simp [encodedBlockMixerMatrix_def]

theorem encodedBlockMixerMatrix_add (n : ℕ) (β₁ β₂ : ℝ) :
    encodedBlockMixerMatrix n (β₁ + β₂) =
      encodedBlockMixerMatrix n β₁ * encodedBlockMixerMatrix n β₂ := by
  rw [encodedBlockMixerMatrix_def, encodedBlockMixerMatrix_def, encodedBlockMixerMatrix_def]
  have hadd : -Complex.I • ((β₁ + β₂ : ℝ) : ℂ) • (SimpleGraph.completeGraph (Fin n)).adjMatrix ℂ =
      (-Complex.I • (β₁ : ℂ) • (SimpleGraph.completeGraph (Fin n)).adjMatrix ℂ) +
        (-Complex.I • (β₂ : ℂ) • (SimpleGraph.completeGraph (Fin n)).adjMatrix ℂ) := by
    rw [Complex.ofReal_add, add_smul, smul_add]
  rw [hadd]
  exact Matrix.exp_add_of_commute _ _ ((Commute.refl _).smul_left _ |>.smul_left _
    |>.smul_right _ |>.smul_right _)

/-- `encodedBlockMixerMatrix n β` is a unitary matrix in $\mathrm{U}(n)$. -/
theorem encodedBlockMixerMatrix_mem_unitaryGroup (n : ℕ) (β : ℝ) :
    encodedBlockMixerMatrix n β ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  set A : Matrix (Fin n) (Fin n) ℂ :=
    -Complex.I • (β : ℂ) • (SimpleGraph.completeGraph (Fin n)).adjMatrix ℂ
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, encodedBlockMixerMatrix_def,
    ← Matrix.exp_conjTranspose]
  have hskew : Aᴴ = -A := by
    simp only [A, Matrix.conjTranspose_smul,
      (SimpleGraph.isHermitian_adjMatrix ℂ (SimpleGraph.completeGraph (Fin n))).eq]
    simp
  change NormedSpace.exp A * NormedSpace.exp Aᴴ = 1
  rw [hskew, ← Matrix.exp_add_of_commute A (-A) (Commute.neg_right (Commute.refl A)),
    add_neg_cancel, NormedSpace.exp_zero]

/-- Multi-block encoded XY mixer unitary $\bigotimes_{b=0}^{m-1} e^{-i\beta A(K_n)}$ on
`Fin m → Fin n` (`main-ce-qaoa.tex:601`). -/
noncomputable def encodedMultiBlockMixerMatrix (m n : ℕ) (β : ℝ) :
    Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ :=
  Matrix.piKronecker fun _ : Fin m ↦ encodedBlockMixerMatrix n β

lemma encodedMultiBlockMixerMatrix_def (m n : ℕ) (β : ℝ) :
    encodedMultiBlockMixerMatrix m n β =
      Matrix.piKronecker fun _ : Fin m ↦ encodedBlockMixerMatrix n β := rfl

@[simp] lemma encodedMultiBlockMixerMatrix_zero (m n : ℕ) :
    encodedMultiBlockMixerMatrix m n 0 = 1 := by simp [encodedMultiBlockMixerMatrix_def]

/-- `encodedMultiBlockMixerMatrix m n β` is a unitary matrix on `Fin m → Fin n`. -/
theorem encodedMultiBlockMixerMatrix_mem_unitaryGroup (m n : ℕ) (β : ℝ) :
    encodedMultiBlockMixerMatrix m n β ∈ Matrix.unitaryGroup (Fin m → Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, encodedMultiBlockMixerMatrix_def,
    Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]
  have hunit : (encodedBlockMixerMatrix n β) * (encodedBlockMixerMatrix n β)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (encodedBlockMixerMatrix_mem_unitaryGroup n β)
  simp [hunit]

/-- Single alternating layer $U_M(\beta) U_C(\gamma)$ of the encoded CE-QAOA protocol. -/
noncomputable def encodedCEQAOALayer {m n : ℕ} (C : (Fin m → Fin n) → ℝ) (γ β : ℝ) :
    Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ :=
  encodedMultiBlockMixerMatrix m n β * encodedCostMatrix C γ

lemma encodedCEQAOALayer_def {m n : ℕ} (C : (Fin m → Fin n) → ℝ) (γ β : ℝ) :
    encodedCEQAOALayer C γ β = encodedMultiBlockMixerMatrix m n β * encodedCostMatrix C γ := rfl

theorem encodedCEQAOALayer_mem_unitaryGroup {m n : ℕ} (C : (Fin m → Fin n) → ℝ) (γ β : ℝ) :
    encodedCEQAOALayer C γ β ∈ Matrix.unitaryGroup (Fin m → Fin n) ℂ :=
  Submonoid.mul_mem _ (encodedMultiBlockMixerMatrix_mem_unitaryGroup m n β)
    (encodedCostMatrix_mem_unitaryGroup C γ)

/-- Depth-$p$ encoded CE-QAOA unitary $\prod_{\ell=0}^{p-1} U_M(\beta_\ell) U_C(\gamma_\ell)$
matching Eq. (6) (`main-ce-qaoa.tex:871`). -/
noncomputable def encodedCEQAOAMatrix {m n : ℕ} (C : (Fin m → Fin n) → ℝ) :
    {p : ℕ} → (Fin p → ℝ) → (Fin p → ℝ) → Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ
  | 0, _, _ => 1
  | p + 1, γ, β =>
    encodedCEQAOALayer C (γ (Fin.last p)) (β (Fin.last p)) *
      encodedCEQAOAMatrix C (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc)

@[simp] lemma encodedCEQAOAMatrix_zero {m n : ℕ} (C : (Fin m → Fin n) → ℝ) (γ β : Fin 0 → ℝ) :
    encodedCEQAOAMatrix C γ β = 1 := rfl

lemma encodedCEQAOAMatrix_succ {m n p : ℕ} (C : (Fin m → Fin n) → ℝ)
    (γ β : Fin (p + 1) → ℝ) :
    encodedCEQAOAMatrix C γ β =
      encodedCEQAOALayer C (γ (Fin.last p)) (β (Fin.last p)) *
        encodedCEQAOAMatrix C (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc) := rfl

/-- Every depth-$p$ encoded CE-QAOA circuit matrix is unitary. -/
theorem encodedCEQAOAMatrix_mem_unitaryGroup {m n p : ℕ} (C : (Fin m → Fin n) → ℝ)
    (γ β : Fin p → ℝ) :
    encodedCEQAOAMatrix C γ β ∈ Matrix.unitaryGroup (Fin m → Fin n) ℂ := by
  induction p with
  | zero => exact Submonoid.one_mem _
  | succ p ih =>
    rw [encodedCEQAOAMatrix_succ]
    exact Submonoid.mul_mem _ (encodedCEQAOALayer_mem_unitaryGroup C _ _) (ih _ _)

/-- Depth-$p$ encoded CE-QAOA state $|\psi_p(\vec{\gamma}, \vec{\beta})\rangle$ in
`EuclideanSpace ℂ (Fin m → Fin n)` (`main-ce-qaoa.tex:871`). -/
noncomputable def encodedCEQAOAState {m n p : ℕ} (C : (Fin m → Fin n) → ℝ)
    (γ β : Fin p → ℝ) : EuclideanSpace ℂ (Fin m → Fin n) :=
  Matrix.toEuclideanLin (encodedCEQAOAMatrix C γ β) (uniformBlockState m n)

lemma encodedCEQAOAState_def {m n p : ℕ} (C : (Fin m → Fin n) → ℝ) (γ β : Fin p → ℝ) :
    encodedCEQAOAState C γ β =
      Matrix.toEuclideanLin (encodedCEQAOAMatrix C γ β) (uniformBlockState m n) := rfl

private lemma norm_toEuclideanLin_of_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanLin U ψ‖ = ‖ψ‖ := by
  have hmul : Matrix.toEuclideanLin Uᴴ (Matrix.toEuclideanLin U ψ) = ψ := by
    ext a
    exact (congrFun (Matrix.mulVec_mulVec ψ.ofLp Uᴴ U) a).trans
      (by rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hU]
          exact congrFun (Matrix.one_mulVec ψ.ofLp) a)
  have hinner : ⟪Matrix.toEuclideanLin U ψ, Matrix.toEuclideanLin U ψ⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hmul]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), hinner]

/-- When $n > 0$, `encodedCEQAOAState C γ β` is a normalized state. -/
theorem isNormalizedState_encodedCEQAOAState {m n p : ℕ} (hn : 0 < n)
    (C : (Fin m → Fin n) → ℝ) (γ β : Fin p → ℝ) :
    IsNormalizedState (encodedCEQAOAState C γ β) := by
  rw [isNormalizedState_iff, encodedCEQAOAState_def,
    norm_toEuclideanLin_of_mem_unitaryGroup (encodedCEQAOAMatrix_mem_unitaryGroup C γ β)]
  exact isNormalizedState_uniformBlockState hn

theorem diagPhaseUnitary_mem_oneHotSubspace {n : ℕ} (γ : ℝ) (f : (Fin n → Bool) → ℝ)
    {ψ : QubitSpace n} (hψ : ψ ∈ oneHotSubspace n) :
    diagPhaseUnitary γ f ψ ∈ oneHotSubspace n := by
  rw [mem_oneHotSubspace_iff] at hψ ⊢; intro x hx; simp [hψ x hx]

/-- Ambient diagonal phase unitaries leave `encodedOneHotSubspace m n` invariant
(`main-ce-qaoa.tex:876`). -/
theorem diagPhaseUnitary_mem_encodedOneHotSubspace {m n : ℕ} (γ : ℝ)
    (f : (Fin (m * n) → Bool) → ℝ) {ψ : QubitSpace (m * n)}
    (hψ : ψ ∈ encodedOneHotSubspace m n) :
    diagPhaseUnitary γ f ψ ∈ encodedOneHotSubspace m n := by
  rw [mem_encodedOneHotSubspace_iff] at hψ ⊢; intro x hx; simp [hψ x hx]

/-- Intertwining of ambient `diagPhaseUnitary` with `encodedCostMatrix`. -/
theorem diagPhaseUnitary_blockEncodingIsometry {m n : ℕ} (γ : ℝ)
    (f : (Fin (m * n) → Bool) → ℝ) (φ : EuclideanSpace ℂ (Fin m → Fin n)) :
    diagPhaseUnitary γ f (blockEncodingIsometry m n φ) =
      blockEncodingIsometry m n
        (Matrix.toEuclideanLin (encodedCostMatrix (fun z ↦ f (blockOneHotBitstring z)) γ) φ) := by
  ext x
  by_cases hx : ∃ z : Fin m → Fin n, x = blockOneHotBitstring z
  · obtain ⟨z, rfl⟩ := hx
    simp only [diagPhaseUnitary_apply, blockEncodingIsometry_ofLp_blockOneHotBitstring]
    change _ = ((encodedCostMatrix (fun z ↦ f (blockOneHotBitstring z)) γ) *ᵥ φ.ofLp) z
    rw [encodedCostMatrix_def, Matrix.mulVec_diagonal]
  · push Not at hx
    rw [diagPhaseUnitary_apply, blockEncodingIsometry_ofLp_of_ne _ hx,
      blockEncodingIsometry_ofLp_of_ne _ hx, mul_zero]

end BlockXYMixerAndCircuit

/-! ### 4. CE-QAOA kernel, feasible basis vectors, and permutation group actions -/

section KernelAndPermutationActions

/-- Global row-and-column action $(\pi, \tau) \cdot z = \tau \circ z \circ \pi^{-1}$ of
$S_m \times S_n$ on encoded block assignments $z : \mathrm{Fin}\,m \to \mathrm{Fin}\,n$
(`\eqref{eq:A-action}`, `app_ceqaoa.tex:98`). -/
def rowColPermAction {m n : ℕ} (π : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n))
    (z : Fin m → Fin n) : Fin m → Fin n :=
  fun b ↦ τ (z (π.symm b))

lemma rowColPermAction_def {m n : ℕ} (π : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n))
    (z : Fin m → Fin n) : rowColPermAction π τ z = fun b ↦ τ (z (π.symm b)) := rfl

@[simp] lemma rowColPermAction_apply {m n : ℕ} (π : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n))
    (z : Fin m → Fin n) (b : Fin m) : rowColPermAction π τ z b = τ (z (π.symm b)) := rfl

@[simp] lemma rowColPermAction_one_one {m n : ℕ} (z : Fin m → Fin n) :
    rowColPermAction 1 1 z = z := rfl

lemma rowColPermAction_mul {m n : ℕ} (π₁ π₂ : Equiv.Perm (Fin m))
    (τ₁ τ₂ : Equiv.Perm (Fin n)) (z : Fin m → Fin n) :
    rowColPermAction (π₁ * π₂) (τ₁ * τ₂) z =
      rowColPermAction π₁ τ₁ (rowColPermAction π₂ τ₂ z) := rfl

/-- Equivalence bundled version of `rowColPermAction π τ` on `Fin m → Fin n`. -/
def rowColPermEquiv {m n : ℕ} (π : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    (Fin m → Fin n) ≃ (Fin m → Fin n) where
  toFun := rowColPermAction π τ
  invFun := rowColPermAction π.symm τ.symm
  left_inv z := by ext b; simp
  right_inv z := by ext b; simp

/-- Combined row-and-column permutation $(R_\pi C_\tau X)_{b, j} = X_{\pi^{-1}(b), \tau^{-1}(j)}$
on $m \times n$ integer matrices (`app_ceqaoa.tex:137–141`). -/
def matrixRowColPerm {m n : ℕ} (π : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n))
    (X : Matrix (Fin m) (Fin n) ℕ) : Matrix (Fin m) (Fin n) ℕ :=
  Matrix.of fun b j ↦ X (π.symm b) (τ.symm j)

lemma matrixRowColPerm_def {m n : ℕ} (π : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n))
    (X : Matrix (Fin m) (Fin n) ℕ) :
    matrixRowColPerm π τ X = Matrix.of fun b j ↦ X (π.symm b) (τ.symm j) := rfl

@[simp] lemma matrixRowColPerm_apply {m n : ℕ} (π : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n))
    (X : Matrix (Fin m) (Fin n) ℕ) (b : Fin m) (j : Fin n) :
    matrixRowColPerm π τ X b j = X (π.symm b) (τ.symm j) := rfl

/-- CE-QAOA optimization kernel instance on $m$ one-hot blocks of local dimension $n$
(`\label{def:kernel-requirement}`, `main-ce-qaoa.tex:293–334`). -/
structure CEQAOAKernel (m n : ℕ) where
  /-- Diagonal penalty Hamiltonian eigenvalues $H_{\mathrm{pen}} : [n]^m \to \mathbb{R}$. -/
  pen : (Fin m → Fin n) → ℝ
  /-- Diagonal objective Hamiltonian eigenvalues $H_{\mathrm{obj}} : [n]^m \to \mathbb{R}$. -/
  obj : (Fin m → Fin n) → ℝ
  /-- Upper bound $t_{\max} \in \mathbb{N}$ on the integer penalty spectrum. -/
  tMax : ℕ
  /-- Def. 1(a): $\mathrm{spec}(H_{\mathrm{pen}}) \subseteq \{0, 1, \dots, t_{\max}\}$. -/
  pen_mem_nat_range : ∀ z : Fin m → Fin n, ∃ t ≤ tMax, pen z = (t : ℝ)
  /-- Def. 1(b): $S_m \times S_n$ pattern symmetry of $H_{\mathrm{pen}}$. -/
  pen_invariant : ∀ (π : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) (z : Fin m → Fin n),
    pen (rowColPermAction π τ z) = pen z

/-- Total diagonal problem Hamiltonian $H_C(z) = H_{\mathrm{pen}}(z) + H_{\mathrm{obj}}(z)$
(`main-ce-qaoa.tex:306`). -/
def CEQAOAKernel.cost {m n : ℕ} (K : CEQAOAKernel m n) (z : Fin m → Fin n) : ℝ :=
  K.pen z + K.obj z

lemma CEQAOAKernel.cost_def {m n : ℕ} (K : CEQAOAKernel m n) :
    K.cost = fun z ↦ K.pen z + K.obj z := rfl

@[simp] lemma CEQAOAKernel.cost_apply {m n : ℕ} (K : CEQAOAKernel m n) (z : Fin m → Fin n) :
    K.cost z = K.pen z + K.obj z := rfl

lemma CEQAOAKernel.pen_nonneg {m n : ℕ} (K : CEQAOAKernel m n) (z : Fin m → Fin n) :
    0 ≤ K.pen z := by
  obtain ⟨t, _, ht⟩ := K.pen_mem_nat_range z; rw [ht]; exact Nat.cast_nonneg t

lemma CEQAOAKernel.pen_le_tMax {m n : ℕ} (K : CEQAOAKernel m n) (z : Fin m → Fin n) :
    K.pen z ≤ K.tMax := by
  obtain ⟨t, hle, ht⟩ := K.pen_mem_nat_range z; rw [ht]; exact Nat.cast_le.mpr hle

lemma CEQAOAKernel.one_le_pen_of_ne_zero {m n : ℕ} (K : CEQAOAKernel m n) {z : Fin m → Fin n}
    (hz : K.pen z ≠ 0) : 1 ≤ K.pen z := by
  obtain ⟨t, _, ht⟩ := K.pen_mem_nat_range z
  rw [ht] at hz ⊢
  exact Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp hz))

/-- Penalty level set $L_t = \{z \in [n]^m \mid H_{\mathrm{pen}}(z) = t\}$
(`main-ce-qaoa.tex:318`). -/
def CEQAOAKernel.levelSet {m n : ℕ} (K : CEQAOAKernel m n) (t : ℝ) : Set (Fin m → Fin n) :=
  {z | K.pen z = t}

@[simp] lemma CEQAOAKernel.mem_levelSet_iff {m n : ℕ} (K : CEQAOAKernel m n) (t : ℝ)
    (z : Fin m → Fin n) : z ∈ K.levelSet t ↔ K.pen z = t := Iff.rfl

/-- Zero-penalty feasible set $L_0(H_{\mathrm{pen}}) = \{z \mid H_{\mathrm{pen}}(z) = 0\}$
(`\label{def:feasible-basis}`, `main-ce-qaoa.tex:387–405`). -/
noncomputable def CEQAOAKernel.feasibleSet {m n : ℕ} (K : CEQAOAKernel m n) :
    Finset (Fin m → Fin n) :=
  Finset.univ.filter fun z ↦ K.pen z = 0

@[simp] lemma CEQAOAKernel.mem_feasibleSet_iff {m n : ℕ} (K : CEQAOAKernel m n)
    (z : Fin m → Fin n) : z ∈ K.feasibleSet ↔ K.pen z = 0 := by simp [CEQAOAKernel.feasibleSet]

/-- Setwise $S_m \times S_n$-invariance of `K.levelSet t` (`main-ce-qaoa.tex:318`). -/
theorem CEQAOAKernel.mem_levelSet_iff_rowColPermAction {m n : ℕ} (K : CEQAOAKernel m n)
    (π : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) (t : ℝ) (z : Fin m → Fin n) :
    z ∈ K.levelSet t ↔ rowColPermAction π τ z ∈ K.levelSet t := by
  simp [K.pen_invariant π τ z]

lemma CEQAOAKernel.mem_levelSet_rowColPermAction_iff {m n : ℕ} (K : CEQAOAKernel m n)
    (π : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) (t : ℝ) (z : Fin m → Fin n) :
    rowColPermAction π τ z ∈ K.levelSet t ↔ z ∈ K.levelSet t :=
  (K.mem_levelSet_iff_rowColPermAction π τ t z).symm

/-- Setwise $S_m \times S_n$-invariance of `K.feasibleSet` (`app_ceqaoa.tex:105–109`). -/
theorem CEQAOAKernel.mem_feasibleSet_iff_rowColPermAction {m n : ℕ} (K : CEQAOAKernel m n)
    (π : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) (z : Fin m → Fin n) :
    z ∈ K.feasibleSet ↔ rowColPermAction π τ z ∈ K.feasibleSet := by
  simp [K.pen_invariant π τ z]

lemma CEQAOAKernel.mem_feasibleSet_rowColPermAction_iff {m n : ℕ}
    (K : CEQAOAKernel m n) (π : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n))
    (z : Fin m → Fin n) :
    rowColPermAction π τ z ∈ K.feasibleSet ↔ z ∈ K.feasibleSet :=
  (K.mem_feasibleSet_iff_rowColPermAction π τ z).symm

/-- Row-one-hot binary assignment matrix $X_{b, j} = \mathbf{1}_{j = z(b)}$ associated with
$z : \mathrm{Fin}\,m \to \mathrm{Fin}\,n$ (`main-ce-qaoa.tex:408`, `app_ceqaoa.tex:150`). -/
def assignmentMatrix {m n : ℕ} (z : Fin m → Fin n) : Matrix (Fin m) (Fin n) ℕ :=
  Matrix.of fun b j ↦ if j = z b then 1 else 0

lemma assignmentMatrix_def {m n : ℕ} (z : Fin m → Fin n) :
    assignmentMatrix z = Matrix.of fun b j ↦ if j = z b then 1 else 0 := rfl

@[simp] lemma assignmentMatrix_apply {m n : ℕ} (z : Fin m → Fin n) (b : Fin m) (j : Fin n) :
    assignmentMatrix z b j = if j = z b then 1 else 0 := rfl

theorem assignmentMatrix_injective {m n : ℕ} :
    Function.Injective (assignmentMatrix (m := m) (n := n)) := by
  intro z₁ z₂ h; funext b
  simpa [eq_comm] using congrArg (fun M : Matrix (Fin m) (Fin n) ℕ ↦ M b (z₁ b)) h

/-- Binary permutation matrix predicate: `{0, 1}` entries with row sums $1$ and column sums $1$
(`main-ce-qaoa.tex:412–416`, `app_ceqaoa.tex:135`). -/
def IsBinaryPermMatrix {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℕ) : Prop :=
  (∀ b j, X b j = 0 ∨ X b j = 1) ∧ (∀ b, ∑ j, X b j = 1) ∧ (∀ j, ∑ b, X b j = 1)

lemma isBinaryPermMatrix_iff {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℕ) :
    IsBinaryPermMatrix X ↔
      (∀ b j, X b j = 0 ∨ X b j = 1) ∧ (∀ b, ∑ j, X b j = 1) ∧ (∀ j, ∑ b, X b j = 1) :=
  Iff.rfl

/-- Equivariance of `assignmentMatrix` under `matrixRowColPerm` and `rowColPermAction`. -/
@[simp] theorem matrixRowColPerm_assignmentMatrix {m n : ℕ} (π : Equiv.Perm (Fin m))
    (τ : Equiv.Perm (Fin n)) (z : Fin m → Fin n) :
    matrixRowColPerm π τ (assignmentMatrix z) = assignmentMatrix (rowColPermAction π τ z) := by
  ext b j
  by_cases h : j = τ (z (π.symm b)) <;> simp [h, Equiv.symm_apply_eq]

/-- Remark (`main-ce-qaoa.tex:407–421`): for $m = n$, `assignmentMatrix z` is a binary permutation
matrix iff $z : \mathrm{Fin}\,n \to \mathrm{Fin}\,n$ is bijective. -/
@[simp] theorem isBinaryPermMatrix_assignmentMatrix_iff_bijective {n : ℕ} (z : Fin n → Fin n) :
    IsBinaryPermMatrix (assignmentMatrix z) ↔ Function.Bijective z := by
  refine ⟨fun ⟨_, _, hcol⟩ ↦ ?_, fun hz ↦ ?_⟩
  · have hsurj : Function.Surjective z := fun j ↦ by
      by_contra hj
      push Not at hj
      have h0 : ∑ b : Fin n, assignmentMatrix z b j = 0 :=
        Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm (hj b)]
      exact Nat.zero_ne_one (h0.symm.trans (hcol j))
    exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  · let e : Fin n ≃ Fin n := Equiv.ofBijective z hz
    refine ⟨fun b j ↦ by simp only [assignmentMatrix_apply]; split_ifs <;> simp,
      fun b ↦ by simp, fun j ↦ ?_⟩
    have heq : ∀ b : Fin n, (j = z b) ↔ (b = e.symm j) := fun b ↦
      ⟨fun h ↦ e.injective (by simpa [e] using h.symm),
        fun h ↦ by subst h; exact (Equiv.ofBijective_apply_symm_apply z hz j).symm⟩
    simp [heq]

/-- **Proposition `\ref{prop:feasibility-preserved}`** (`app_ceqaoa.tex:144–163`): global
row-column permutations $R_\pi C_\tau$ preserve binary permutation matrices. -/
theorem IsBinaryPermMatrix.matrixRowColPerm {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℕ}
    (hX : IsBinaryPermMatrix X) (π : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    IsBinaryPermMatrix (matrixRowColPerm π τ X) := by
  rcases hX with ⟨hbin, hrow, hcol⟩
  refine ⟨fun b j ↦ hbin (π.symm b) (τ.symm j), fun b ↦ ?_, fun j ↦ ?_⟩
  · exact (Equiv.sum_comp τ.symm (fun j' ↦ X (π.symm b) j')).trans (hrow (π.symm b))
  · exact (Equiv.sum_comp π.symm (fun b' ↦ X b' (τ.symm j))).trans (hcol (τ.symm j))

/-- **Proposition `\ref{prop:feasibility-preserved}` (explicit permutation composition)**
(`app_ceqaoa.tex:161`): $R_\pi C_\tau$ transforms `assignmentMatrix σ` into
`assignmentMatrix (τ * σ * π⁻¹)`. -/
theorem matrixRowColPerm_assignmentMatrix_perm {n : ℕ} (π τ σ : Equiv.Perm (Fin n)) :
    matrixRowColPerm π τ (assignmentMatrix ⇑σ) = assignmentMatrix ⇑(τ * σ * π⁻¹) := by
  rw [matrixRowColPerm_assignmentMatrix]; rfl

/-- Squared column-collision penalty $\sum_{j=0}^{n-1} (\sum_{b=0}^{n-1} X_{b,j} - 1)^2$ realizing
the permutation manifold $S_n$ (`main-ce-qaoa.tex:310–314, 412–420`). -/
def colCollisionPenalty (n : ℕ) (z : Fin n → Fin n) : ℝ :=
  ∑ j : Fin n, (((Finset.univ.filter (fun b : Fin n ↦ z b = j)).card : ℝ) - 1) ^ 2

lemma colCollisionPenalty_def (n : ℕ) (z : Fin n → Fin n) :
    colCollisionPenalty n z =
      ∑ j : Fin n, (((Finset.univ.filter (fun b : Fin n ↦ z b = j)).card : ℝ) - 1) ^ 2 := rfl

@[simp] lemma colCollisionPenalty_apply (n : ℕ) (z : Fin n → Fin n) :
    colCollisionPenalty n z =
      ∑ j : Fin n, (((Finset.univ.filter (fun b : Fin n ↦ z b = j)).card : ℝ) - 1) ^ 2 := rfl

/-- Canonical `CEQAOAKernel n n` instance equipping `obj` with `colCollisionPenalty n`. -/
def permConstraintKernel (n : ℕ) (obj : (Fin n → Fin n) → ℝ) : CEQAOAKernel n n where
  pen := colCollisionPenalty n
  obj := obj
  tMax := n ^ 3
  pen_mem_nat_range z := by
    let term : Fin n → ℕ := fun j ↦
      let c := (Finset.univ.filter (fun b : Fin n ↦ z b = j)).card
      if c = 0 then 1 else (c - 1) ^ 2
    refine ⟨∑ j : Fin n, term j, ?_, ?_⟩
    · calc ∑ j : Fin n, term j
          ≤ ∑ _j : Fin n, n ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            dsimp only [term]
            have hc : (Finset.univ.filter (fun b : Fin n ↦ z b = j)).card ≤ n := by
              simpa using Finset.card_le_univ (Finset.univ.filter fun b : Fin n ↦ z b = j)
            have hn : 0 < n := Fin.pos j
            split_ifs with h0
            · exact Nat.one_le_pow 2 n hn
            · exact Nat.pow_le_pow_left (by omega) 2
        _ = n ^ 3 := by simp [pow_succ']
    · simp only [colCollisionPenalty, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [term]
      set c := (Finset.univ.filter (fun b : Fin n ↦ z b = j)).card
      split_ifs with h0
      · simp [h0]
      · have hc1 : 1 ≤ c := Nat.pos_of_ne_zero h0
        rw [Nat.cast_pow, Nat.cast_sub hc1, Nat.cast_one]
  pen_invariant π τ z := by
    simp only [colCollisionPenalty]
    rw [← Equiv.sum_comp τ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 3
    refine Finset.card_bij (fun b _ ↦ π.symm b)
      (fun b hb ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowColPermAction_apply,
          τ.injective.eq_iff] at hb ⊢
        exact hb)
      (fun _ _ _ _ h ↦ π.symm.injective h)
      (fun b hb ↦ ⟨π b, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowColPermAction_apply,
          τ.injective.eq_iff, Equiv.symm_apply_apply] at hb ⊢
        exact hb, by simp⟩)

@[simp] lemma permConstraintKernel_pen (n : ℕ) (obj : (Fin n → Fin n) → ℝ) :
    (permConstraintKernel n obj).pen = colCollisionPenalty n := rfl

@[simp] lemma permConstraintKernel_obj (n : ℕ) (obj : (Fin n → Fin n) → ℝ) :
    (permConstraintKernel n obj).obj = obj := rfl

/-- A configuration is feasible for `permConstraintKernel n obj` iff it is a permutation. -/
theorem mem_feasibleSet_permConstraintKernel_iff {n : ℕ} (obj : (Fin n → Fin n) → ℝ)
    (z : Fin n → Fin n) :
    z ∈ (permConstraintKernel n obj).feasibleSet ↔ Function.Bijective z := by
  rw [CEQAOAKernel.mem_feasibleSet_iff, ← isBinaryPermMatrix_assignmentMatrix_iff_bijective]
  change colCollisionPenalty n z = 0 ↔ _
  rw [colCollisionPenalty_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h ↦ ⟨fun b j ↦ by simp only [assignmentMatrix_apply]; split_ifs <;> simp,
      fun b ↦ by simp, fun j ↦ ?_⟩, fun ⟨_, _, hcol⟩ j _ ↦ ?_⟩
  · have hj := sub_eq_zero.mp (sq_eq_zero_iff.mp (h j (Finset.mem_univ j)))
    have hcard : (Finset.univ.filter (fun b : Fin n ↦ z b = j)).card = 1 := by exact_mod_cast hj
    simpa [assignmentMatrix_apply, eq_comm, Finset.sum_boole] using hcard
  · have hcard : (Finset.univ.filter (fun b : Fin n ↦ z b = j)).card = 1 := by
      simpa [assignmentMatrix_apply, eq_comm, Finset.sum_boole] using hcol j
    simp [hcard]

/-- Concrete $3 \times 3$ (9-qubit) benchmark (`app_ceqaoa.tex:178–210`): starting from
$\sigma = \mathrm{id}$, row cycles and global column swaps preserve `IsBinaryPermMatrix` and yield
the exact $3 \times 3$ permutation matrices of the paper. -/
theorem benchmark_three_by_three_perm_action :
    let π : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2
    let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    assignmentMatrix (⇑(1 : Equiv.Perm (Fin 3))) =
        Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] ∧
      matrixRowColPerm π 1 (assignmentMatrix (⇑(1 : Equiv.Perm (Fin 3)))) =
        Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]] ∧
      matrixRowColPerm 1 τ (assignmentMatrix (⇑(1 : Equiv.Perm (Fin 3)))) =
        Matrix.of ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]] ∧
      IsBinaryPermMatrix
        (matrixRowColPerm π τ (assignmentMatrix (⇑(1 : Equiv.Perm (Fin 3))))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext b j; fin_cases b <;> fin_cases j <;> decide
  · ext b j; fin_cases b <;> fin_cases j <;> decide
  · ext b j; fin_cases b <;> fin_cases j <;> decide
  · rw [matrixRowColPerm_assignmentMatrix_perm]
    exact (isBinaryPermMatrix_assignmentMatrix_iff_bijective _).mpr (Equiv.bijective _)

end KernelAndPermutationActions

end Papers.arxiv_2511_14296
