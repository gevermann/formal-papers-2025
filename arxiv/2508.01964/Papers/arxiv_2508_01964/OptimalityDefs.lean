module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shankhadeep Mondal, Deguang Han, R. N.
   Mohapatra, "Optimal K dual frames and pairs in the presence of erasures", arXiv:2508.01964
   (v1), https://arxiv.org/abs/2508.01964. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_01964.Defs

/-!
# Pairwise and Fixed-Frame Optimality Hierarchies and Canonical Decompositions

Pairwise and fixed-frame operator-norm and recursive `m`-erasure spectral-radius optimality
hierarchies (`\widetilde{\mathbb{O}}_1`, `\tilde{r}_m`, `\mathcal{R}_m`,
`\widetilde{\mathbb{O}}_1(F)`, `\tilde{r}_m(F)`, `\mathcal{R}_m(F)`) and canonical maximal-error
index and subspace decompositions (`L`, `I_1`, `I_2`, `V_1`, `V_2`, `M`, `J_1`, `J_2`, `W_1`,
`W_2`) for Mondal, Han, and Mohapatra (`arXiv:2508.01964v1`).

## Main declarations

* Pairwise optimality: `minPairOpNormErrorOne`, `IsOpNormOptimalPairOne`,
  `minPairSpectralError`, `SpectrallyOptimalPair`.
* Fixed-frame optimality: `minDualOpNormErrorOne`, `IsOpNormOptimalDualOne`,
  `minDualSpectralError`, `SpectrallyOptimalDual`.
* Canonical decompositions: `canonicalOpNormMax`, `canonicalOpNormMaxIndices`,
  `canonicalOpNormSubIndices`, `canonicalOpNormMaxSubspace`, `canonicalOpNormSubSubspace`,
  `canonicalSpectralMax`, `canonicalSpectralMaxIndices`, `canonicalSpectralSubIndices`,
  `canonicalSpectralMaxSubspace`, `canonicalSpectralSubSubspace`.

## Source correspondence

Corresponds to `arxiv_new_Optimal_dual_k-frame_for_erasures___2_.tex`
(`arXiv:2508.01964v1`):
* Section 3 (ll. 172–176, 239–245): `\widetilde{\mathbb{O}}_1`, `\tilde{r}_m`, `\mathcal{R}_m`.
* Section 4 (ll. 455–473, 654–663, 895): `\widetilde{\mathbb{O}}_1(F)`, `L`, `I_1`, `I_2`, `V_1`,
  `V_2`, `\tilde{r}_m(F)`, `\mathcal{R}_m(F)`, `M`, `J_1`, `J_2`, `W_1`, and `W_2`.

## Formalization notes

None in this module; see `Papers/arxiv_2508_01964/README.md` (`## Formalization Notes`) for
downstream statement and example notes.
-/

public section
noncomputable section

namespace Papers.arxiv_2508_01964

open scoped InnerProductSpace InnerProduct

/-! ### Pairwise Erasure Optimality -/

mutual

/-- Recursive pairwise minimal `m`-erasure spectral radius `\tilde{r}_m`, with base `0`. -/
def minPairSpectralError (𝕜 : Type*) (ι : Type*) [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] [Fintype ι] (K : E →L[𝕜] E) : ℕ → ℝ
  | 0 => 0
  | m + 1 => sInf {r : ℝ | ∃ F G : ι → E,
      SpectrallyOptimalPair 𝕜 ι K m F G ∧ r = spectralError 𝕜 (m + 1) F G}

/-- Recursive pairwise `m`-erasure spectral optimality predicate `\mathcal{R}_m`, with base
`KFrame.IsDualPair 𝕜 K`. -/
def SpectrallyOptimalPair (𝕜 : Type*) (ι : Type*) [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] [Fintype ι] (K : E →L[𝕜] E) :
    ℕ → (ι → E) → (ι → E) → Prop
  | 0, F, G => KFrame.IsDualPair 𝕜 K F G
  | m + 1, F, G => SpectrallyOptimalPair 𝕜 ι K m F G ∧
      spectralError 𝕜 (m + 1) F G = minPairSpectralError 𝕜 ι K (m + 1)

end

section PairOptimality

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [Fintype ι]

variable (𝕜 ι) in
/-- Infimal pairwise `1`-erasure operator-norm error `\widetilde{\mathbb{O}}_1`. -/
def minPairOpNormErrorOne (K : E →L[𝕜] E) : ℝ :=
  sInf {r : ℝ | ∃ F G : ι → E, KFrame.IsDualPair 𝕜 K F G ∧ r = opNormErrorOne 𝕜 F G}

variable (𝕜 ι) in
theorem minPairOpNormErrorOne_def (K : E →L[𝕜] E) :
    minPairOpNormErrorOne 𝕜 ι K =
      sInf {r : ℝ | ∃ F G : ι → E, KFrame.IsDualPair 𝕜 K F G ∧ r = opNormErrorOne 𝕜 F G} := by
  rfl

variable (𝕜) in
/-- Pairwise `1`-erasure operator-norm optimality `\mathbb{O}_1(F, G) = \widetilde{\mathbb{O}}_1`.
-/
def IsOpNormOptimalPairOne (K : E →L[𝕜] E) (F G : ι → E) : Prop :=
  KFrame.IsDualPair 𝕜 K F G ∧ opNormErrorOne 𝕜 F G = minPairOpNormErrorOne 𝕜 ι K

variable (𝕜) in
theorem isOpNormOptimalPairOne_def (K : E →L[𝕜] E) (F G : ι → E) :
    IsOpNormOptimalPairOne 𝕜 K F G =
      (KFrame.IsDualPair 𝕜 K F G ∧ opNormErrorOne 𝕜 F G = minPairOpNormErrorOne 𝕜 ι K) := by rfl

@[simp, grind =]
theorem isOpNormOptimalPairOne_iff {K : E →L[𝕜] E} {F G : ι → E} :
    IsOpNormOptimalPairOne 𝕜 K F G ↔
      KFrame.IsDualPair 𝕜 K F G ∧ opNormErrorOne 𝕜 F G = minPairOpNormErrorOne 𝕜 ι K := by rfl

/-- Characterization of `IsOpNormOptimalPairOne` by comparison against all `K`-dual pairs. -/
theorem isOpNormOptimalPairOne_iff_le {K : E →L[𝕜] E} {F G : ι → E} :
    IsOpNormOptimalPairOne 𝕜 K F G ↔
      KFrame.IsDualPair 𝕜 K F G ∧
        ∀ F' G' : ι → E, KFrame.IsDualPair 𝕜 K F' G' →
          opNormErrorOne 𝕜 F G ≤ opNormErrorOne 𝕜 F' G' := by
  rw [isOpNormOptimalPairOne_iff]
  refine and_congr_right fun hFG ↦ ?_
  have hbdd : BddBelow {r : ℝ | ∃ F' G' : ι → E,
      KFrame.IsDualPair 𝕜 K F' G' ∧ r = opNormErrorOne 𝕜 F' G'} :=
    ⟨0, by rintro _ ⟨F', G', _, rfl⟩; exact opNormErrorOne_nonneg F' G'⟩
  refine ⟨fun heq F' G' hF'G' ↦ ?_, fun hle ↦ le_antisymm ?_ ?_⟩
  · rw [heq, minPairOpNormErrorOne_def]
    exact csInf_le hbdd ⟨F', G', hF'G', rfl⟩
  · rw [minPairOpNormErrorOne_def]
    exact le_csInf ⟨opNormErrorOne 𝕜 F G, F, G, hFG, rfl⟩
      (by rintro _ ⟨F', G', hF'G', rfl⟩; exact hle F' G' hF'G')
  · rw [minPairOpNormErrorOne_def]
    exact csInf_le hbdd ⟨F, G, hFG, rfl⟩

@[simp]
theorem minPairSpectralError_zero (K : E →L[𝕜] E) :
    minPairSpectralError 𝕜 ι K 0 = 0 := by
  rw [minPairSpectralError]

@[simp]
theorem spectrallyOptimalPair_zero_iff {K : E →L[𝕜] E} {F G : ι → E} :
    SpectrallyOptimalPair 𝕜 ι K 0 F G ↔ KFrame.IsDualPair 𝕜 K F G := by
  rw [SpectrallyOptimalPair]

theorem minPairSpectralError_succ_def (K : E →L[𝕜] E) (m : ℕ) :
    minPairSpectralError 𝕜 ι K (m + 1) = sInf {r : ℝ | ∃ F G : ι → E,
      SpectrallyOptimalPair 𝕜 ι K m F G ∧ r = spectralError 𝕜 (m + 1) F G} := by
  rw [minPairSpectralError]

theorem spectrallyOptimalPair_succ_iff {K : E →L[𝕜] E} {m : ℕ} {F G : ι → E} :
    SpectrallyOptimalPair 𝕜 ι K (m + 1) F G ↔
      SpectrallyOptimalPair 𝕜 ι K m F G ∧
        spectralError 𝕜 (m + 1) F G = minPairSpectralError 𝕜 ι K (m + 1) := by
  rw [SpectrallyOptimalPair]

/-- Universal lower-bound characterization of `\mathcal{R}_{m+1}`. -/
theorem spectrallyOptimalPair_succ_iff_le {K : E →L[𝕜] E} {m : ℕ} {F G : ι → E} :
    SpectrallyOptimalPair 𝕜 ι K (m + 1) F G ↔
      SpectrallyOptimalPair 𝕜 ι K m F G ∧
        ∀ F' G' : ι → E, SpectrallyOptimalPair 𝕜 ι K m F' G' →
          spectralError 𝕜 (m + 1) F G ≤ spectralError 𝕜 (m + 1) F' G' := by
  rw [spectrallyOptimalPair_succ_iff]
  refine and_congr_right fun hFG ↦ ?_
  have hbdd : BddBelow {r : ℝ | ∃ F' G' : ι → E,
      SpectrallyOptimalPair 𝕜 ι K m F' G' ∧ r = spectralError 𝕜 (m + 1) F' G'} :=
    ⟨0, by rintro _ ⟨F', G', _, rfl⟩; exact spectralError_nonneg (m + 1) F' G'⟩
  refine ⟨fun heq F' G' hF'G' ↦ ?_, fun hle ↦ le_antisymm ?_ ?_⟩
  · rw [heq, minPairSpectralError_succ_def]
    exact csInf_le hbdd ⟨F', G', hF'G', rfl⟩
  · rw [minPairSpectralError_succ_def]
    exact le_csInf ⟨spectralError 𝕜 (m + 1) F G, F, G, hFG, rfl⟩
      (by rintro _ ⟨F', G', hF'G', rfl⟩; exact hle F' G' hF'G')
  · rw [minPairSpectralError_succ_def]
    exact csInf_le hbdd ⟨F, G, hFG, rfl⟩

end PairOptimality

/-! ### Fixed-Frame Optimality and Canonical Subspace Decompositions -/

mutual

/-- Recursive fixed-frame minimal `m`-erasure spectral radius `\tilde{r}_m(F)`, with base `0`.
-/
def minDualSpectralError (𝕜 : Type*) [RCLike 𝕜] {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] (K : E →L[𝕜] E) (F : ι → E) : ℕ → ℝ
  | 0 => 0
  | m + 1 => sInf {r : ℝ | ∃ G : ι → E,
      SpectrallyOptimalDual 𝕜 K F m G ∧ r = spectralError 𝕜 (m + 1) F G}

/-- Recursive fixed-frame `m`-erasure spectral optimality predicate `\mathcal{R}_m(F)`, with base
`KFrame.IsDual 𝕜 K F`. -/
def SpectrallyOptimalDual (𝕜 : Type*) [RCLike 𝕜] {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] (K : E →L[𝕜] E) (F : ι → E) : ℕ → (ι → E) → Prop
  | 0, G => KFrame.IsDual 𝕜 K F G
  | m + 1, G => SpectrallyOptimalDual 𝕜 K F m G ∧
      spectralError 𝕜 (m + 1) F G = minDualSpectralError 𝕜 K F (m + 1)

end

section FixedFrameOptimality

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

variable (𝕜) in
/-- Infimal fixed-frame `1`-erasure operator-norm error `\widetilde{\mathbb{O}}_1(F)`. -/
def minDualOpNormErrorOne (K : E →L[𝕜] E) (F : ι → E) : ℝ :=
  sInf {r : ℝ | ∃ G : ι → E, KFrame.IsDual 𝕜 K F G ∧ r = opNormErrorOne 𝕜 F G}

variable (𝕜) in
theorem minDualOpNormErrorOne_def (K : E →L[𝕜] E) (F : ι → E) :
    minDualOpNormErrorOne 𝕜 K F =
      sInf {r : ℝ | ∃ G : ι → E, KFrame.IsDual 𝕜 K F G ∧ r = opNormErrorOne 𝕜 F G} := by rfl

variable (𝕜) in
/-- Fixed-frame `1`-erasure operator-norm optimality
`\mathbb{O}_1(F, G) = \widetilde{\mathbb{O}}_1(F)`. -/
def IsOpNormOptimalDualOne (K : E →L[𝕜] E) (F G : ι → E) : Prop :=
  KFrame.IsDual 𝕜 K F G ∧ opNormErrorOne 𝕜 F G = minDualOpNormErrorOne 𝕜 K F

variable (𝕜) in
theorem isOpNormOptimalDualOne_def (K : E →L[𝕜] E) (F G : ι → E) :
    IsOpNormOptimalDualOne 𝕜 K F G =
      (KFrame.IsDual 𝕜 K F G ∧ opNormErrorOne 𝕜 F G = minDualOpNormErrorOne 𝕜 K F) := by rfl

@[simp, grind =]
theorem isOpNormOptimalDualOne_iff {K : E →L[𝕜] E} {F G : ι → E} :
    IsOpNormOptimalDualOne 𝕜 K F G ↔
      KFrame.IsDual 𝕜 K F G ∧ opNormErrorOne 𝕜 F G = minDualOpNormErrorOne 𝕜 K F := by rfl

/-- Characterization of `IsOpNormOptimalDualOne` by comparison against all `K`-duals of `F`. -/
theorem isOpNormOptimalDualOne_iff_le {K : E →L[𝕜] E} {F G : ι → E} :
    IsOpNormOptimalDualOne 𝕜 K F G ↔
      KFrame.IsDual 𝕜 K F G ∧
        ∀ G' : ι → E, KFrame.IsDual 𝕜 K F G' → opNormErrorOne 𝕜 F G ≤ opNormErrorOne 𝕜 F G' := by
  rw [isOpNormOptimalDualOne_iff]
  refine and_congr_right fun hG ↦ ?_
  have hbdd : BddBelow {r : ℝ | ∃ G' : ι → E,
      KFrame.IsDual 𝕜 K F G' ∧ r = opNormErrorOne 𝕜 F G'} :=
    ⟨0, by rintro _ ⟨G', _, rfl⟩; exact opNormErrorOne_nonneg F G'⟩
  refine ⟨fun heq G' hG' ↦ ?_, fun hle ↦ le_antisymm ?_ ?_⟩
  · rw [heq, minDualOpNormErrorOne_def]
    exact csInf_le hbdd ⟨G', hG', rfl⟩
  · rw [minDualOpNormErrorOne_def]
    exact le_csInf ⟨opNormErrorOne 𝕜 F G, G, hG, rfl⟩
      (by rintro _ ⟨G', hG', rfl⟩; exact hle G' hG')
  · rw [minDualOpNormErrorOne_def]
    exact csInf_le hbdd ⟨G, hG, rfl⟩

@[simp]
theorem minDualSpectralError_zero (K : E →L[𝕜] E) (F : ι → E) :
    minDualSpectralError 𝕜 K F 0 = 0 := by
  rw [minDualSpectralError]

@[simp]
theorem spectrallyOptimalDual_zero_iff {K : E →L[𝕜] E} {F G : ι → E} :
    SpectrallyOptimalDual 𝕜 K F 0 G ↔ KFrame.IsDual 𝕜 K F G := by
  rw [SpectrallyOptimalDual]

theorem minDualSpectralError_succ_def (K : E →L[𝕜] E) (F : ι → E) (m : ℕ) :
    minDualSpectralError 𝕜 K F (m + 1) = sInf {r : ℝ | ∃ G : ι → E,
      SpectrallyOptimalDual 𝕜 K F m G ∧ r = spectralError 𝕜 (m + 1) F G} := by
  rw [minDualSpectralError]

theorem spectrallyOptimalDual_succ_iff {K : E →L[𝕜] E} {F G : ι → E} {m : ℕ} :
    SpectrallyOptimalDual 𝕜 K F (m + 1) G ↔
      SpectrallyOptimalDual 𝕜 K F m G ∧
        spectralError 𝕜 (m + 1) F G = minDualSpectralError 𝕜 K F (m + 1) := by
  rw [SpectrallyOptimalDual]

/-- Universal lower-bound characterization of `\mathcal{R}_{m+1}(F)`. -/
theorem spectrallyOptimalDual_succ_iff_le {K : E →L[𝕜] E} {F G : ι → E} {m : ℕ} :
    SpectrallyOptimalDual 𝕜 K F (m + 1) G ↔
      SpectrallyOptimalDual 𝕜 K F m G ∧
        ∀ G' : ι → E, SpectrallyOptimalDual 𝕜 K F m G' →
          spectralError 𝕜 (m + 1) F G ≤ spectralError 𝕜 (m + 1) F G' := by
  rw [spectrallyOptimalDual_succ_iff]
  refine and_congr_right fun hG ↦ ?_
  have hbdd : BddBelow {r : ℝ | ∃ G' : ι → E,
      SpectrallyOptimalDual 𝕜 K F m G' ∧ r = spectralError 𝕜 (m + 1) F G'} :=
    ⟨0, by rintro _ ⟨G', _, rfl⟩; exact spectralError_nonneg (m + 1) F G'⟩
  refine ⟨fun heq G' hG' ↦ ?_, fun hle ↦ le_antisymm ?_ ?_⟩
  · rw [heq, minDualSpectralError_succ_def]
    exact csInf_le hbdd ⟨G', hG', rfl⟩
  · rw [minDualSpectralError_succ_def]
    exact le_csInf ⟨spectralError 𝕜 (m + 1) F G, G, hG, rfl⟩
      (by rintro _ ⟨G', hG', rfl⟩; exact hle G' hG')
  · rw [minDualSpectralError_succ_def]
    exact csInf_le hbdd ⟨G, hG, rfl⟩

end FixedFrameOptimality

section CanonicalDecompositions

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [FiniteDimensional 𝕜 E] [Fintype ι]

variable (𝕜) in
/-- Maximum `1`-erasure operator-norm weight `L := \mathbb{O}_1(F, K^\dag F)`. -/
def canonicalOpNormMax (K : E →L[𝕜] E) (F : ι → E) : ℝ :=
  opNormErrorOne 𝕜 F (canonicalKDual 𝕜 K F)

variable (𝕜) in
theorem canonicalOpNormMax_def (K : E →L[𝕜] E) (F : ι → E) :
    canonicalOpNormMax 𝕜 K F = opNormErrorOne 𝕜 F (canonicalKDual 𝕜 K F) := by rfl

variable (𝕜) in
/-- Maximal operator-norm index set `I_1 := {i : ‖F i‖ * ‖K^\dag (F i)‖ = L}`. -/
def canonicalOpNormMaxIndices (K : E →L[𝕜] E) (F : ι → E) : Finset ι := by
  classical
  exact Finset.univ.filter fun i ↦ ‖F i‖ * ‖canonicalKDual 𝕜 K F i‖ = canonicalOpNormMax 𝕜 K F

@[simp, grind =]
theorem mem_canonicalOpNormMaxIndices_iff {K : E →L[𝕜] E} {F : ι → E} {i : ι} :
    i ∈ canonicalOpNormMaxIndices 𝕜 K F ↔
      ‖F i‖ * ‖canonicalKDual 𝕜 K F i‖ = canonicalOpNormMax 𝕜 K F := by
  simp [canonicalOpNormMaxIndices]

variable (𝕜) in
/-- Sub-maximal operator-norm index set `I_2 := univ \ I_1`. -/
def canonicalOpNormSubIndices (K : E →L[𝕜] E) (F : ι → E) : Finset ι := by
  classical
  exact Finset.univ \ canonicalOpNormMaxIndices 𝕜 K F

@[simp, grind =]
theorem mem_canonicalOpNormSubIndices_iff {K : E →L[𝕜] E} {F : ι → E} {i : ι} :
    i ∈ canonicalOpNormSubIndices 𝕜 K F ↔
      ‖F i‖ * ‖canonicalKDual 𝕜 K F i‖ < canonicalOpNormMax 𝕜 K F := by
  classical
  simp only [canonicalOpNormSubIndices, Finset.mem_sdiff, Finset.mem_univ, true_and,
    mem_canonicalOpNormMaxIndices_iff]
  exact ⟨fun hne ↦ lt_of_le_of_ne (le_opNormErrorOne 𝕜 F (canonicalKDual 𝕜 K F) i) hne, ne_of_lt⟩

theorem canonicalOpNormMaxIndices_nonempty [Nonempty ι] (K : E →L[𝕜] E) (F : ι → E) :
    (canonicalOpNormMaxIndices 𝕜 K F).Nonempty := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j : ι ↦ ‖F j‖ * ‖canonicalKDual 𝕜 K F j‖)
  refine ⟨i, mem_canonicalOpNormMaxIndices_iff.mpr ?_⟩
  rw [canonicalOpNormMax_def, opNormErrorOne_eq_sup', hi]

variable (𝕜) in
/-- Subspace `V_1 := Submodule.span 𝕜 (F '' I_1)`. -/
def canonicalOpNormMaxSubspace (K : E →L[𝕜] E) (F : ι → E) : Submodule 𝕜 E :=
  Submodule.span 𝕜 (F '' (canonicalOpNormMaxIndices 𝕜 K F : Set ι))

variable (𝕜) in
theorem canonicalOpNormMaxSubspace_def (K : E →L[𝕜] E) (F : ι → E) :
    canonicalOpNormMaxSubspace 𝕜 K F =
      Submodule.span 𝕜 (F '' (canonicalOpNormMaxIndices 𝕜 K F : Set ι)) := by rfl

variable (𝕜) in
/-- Subspace `V_2 := Submodule.span 𝕜 (F '' I_2)`. -/
def canonicalOpNormSubSubspace (K : E →L[𝕜] E) (F : ι → E) : Submodule 𝕜 E :=
  Submodule.span 𝕜 (F '' (canonicalOpNormSubIndices 𝕜 K F : Set ι))

variable (𝕜) in
theorem canonicalOpNormSubSubspace_def (K : E →L[𝕜] E) (F : ι → E) :
    canonicalOpNormSubSubspace 𝕜 K F =
      Submodule.span 𝕜 (F '' (canonicalOpNormSubIndices 𝕜 K F : Set ι)) := by rfl

variable (𝕜) in
/-- Maximum `1`-erasure spectral weight `M := r_1(F, K^\dag F)`. -/
def canonicalSpectralMax (K : E →L[𝕜] E) (F : ι → E) : ℝ :=
  spectralError 𝕜 1 F (canonicalKDual 𝕜 K F)

variable (𝕜) in
theorem canonicalSpectralMax_def (K : E →L[𝕜] E) (F : ι → E) :
    canonicalSpectralMax 𝕜 K F = spectralError 𝕜 1 F (canonicalKDual 𝕜 K F) := by rfl

/-- For `0 ≤ K` and `[Nonempty ι]`, `canonicalSpectralMax 𝕜 K F` coincides with
`max_i ‖(K^\dag)^{1/2} (F i)‖ ^ 2`. -/
theorem canonicalSpectralMax_eq_sup_norm_sqrt_sq [Nonempty ι] {K : E →L[𝕜] E} (hK : 0 ≤ K)
    (F : ι → E) :
    canonicalSpectralMax 𝕜 K F = Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦
      ‖((isPositive_moorePenrose_of_nonneg hK).toLinearMap.sqrt (F i) : E)‖ ^ 2) := by
  rw [canonicalSpectralMax_def, spectralError_one_eq_sup']
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
  rw [norm_inner_canonicalKDual_eq_re hK F i, re_inner_canonicalKDual_eq_norm_sqrt_sq hK F i]

variable (𝕜) in
/-- Maximal spectral index set `J_1 := {i : ‖⟪K^\dag (F i), F i⟫_𝕜‖ = M}`. -/
def canonicalSpectralMaxIndices (K : E →L[𝕜] E) (F : ι → E) : Finset ι := by
  classical
  exact Finset.univ.filter fun i ↦
    ‖⟪canonicalKDual 𝕜 K F i, F i⟫_𝕜‖ = canonicalSpectralMax 𝕜 K F

@[simp, grind =]
theorem mem_canonicalSpectralMaxIndices_iff {K : E →L[𝕜] E} {F : ι → E} {i : ι} :
    i ∈ canonicalSpectralMaxIndices 𝕜 K F ↔
      ‖⟪canonicalKDual 𝕜 K F i, F i⟫_𝕜‖ = canonicalSpectralMax 𝕜 K F := by
  simp [canonicalSpectralMaxIndices]

variable (𝕜) in
/-- Sub-maximal spectral index set `J_2 := univ \ J_1`. -/
def canonicalSpectralSubIndices (K : E →L[𝕜] E) (F : ι → E) : Finset ι := by
  classical
  exact Finset.univ \ canonicalSpectralMaxIndices 𝕜 K F

@[simp, grind =]
theorem mem_canonicalSpectralSubIndices_iff {K : E →L[𝕜] E} {F : ι → E} {i : ι} :
    i ∈ canonicalSpectralSubIndices 𝕜 K F ↔
      ‖⟪canonicalKDual 𝕜 K F i, F i⟫_𝕜‖ < canonicalSpectralMax 𝕜 K F := by
  classical
  simp only [canonicalSpectralSubIndices, Finset.mem_sdiff, Finset.mem_univ, true_and,
    mem_canonicalSpectralMaxIndices_iff]
  exact ⟨fun hne ↦ lt_of_le_of_ne (le_spectralError_one F (canonicalKDual 𝕜 K F) i) hne, ne_of_lt⟩

theorem canonicalSpectralMaxIndices_nonempty [Nonempty ι] (K : E →L[𝕜] E) (F : ι → E) :
    (canonicalSpectralMaxIndices 𝕜 K F).Nonempty := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j : ι ↦ ‖⟪canonicalKDual 𝕜 K F j, F j⟫_𝕜‖)
  refine ⟨i, mem_canonicalSpectralMaxIndices_iff.mpr ?_⟩
  rw [canonicalSpectralMax_def, spectralError_one_eq_sup', hi]

variable (𝕜) in
/-- Subspace `W_1 := Submodule.span 𝕜 (F '' J_1)`. -/
def canonicalSpectralMaxSubspace (K : E →L[𝕜] E) (F : ι → E) : Submodule 𝕜 E :=
  Submodule.span 𝕜 (F '' (canonicalSpectralMaxIndices 𝕜 K F : Set ι))

variable (𝕜) in
theorem canonicalSpectralMaxSubspace_def (K : E →L[𝕜] E) (F : ι → E) :
    canonicalSpectralMaxSubspace 𝕜 K F =
      Submodule.span 𝕜 (F '' (canonicalSpectralMaxIndices 𝕜 K F : Set ι)) := by rfl

variable (𝕜) in
/-- Subspace `W_2 := Submodule.span 𝕜 (F '' J_2)`. -/
def canonicalSpectralSubSubspace (K : E →L[𝕜] E) (F : ι → E) : Submodule 𝕜 E :=
  Submodule.span 𝕜 (F '' (canonicalSpectralSubIndices 𝕜 K F : Set ι))

variable (𝕜) in
theorem canonicalSpectralSubSubspace_def (K : E →L[𝕜] E) (F : ι → E) :
    canonicalSpectralSubSubspace 𝕜 K F =
      Submodule.span 𝕜 (F '' (canonicalSpectralSubIndices 𝕜 K F : Set ι)) := by rfl

end CanonicalDecompositions

end Papers.arxiv_2508_01964

end
