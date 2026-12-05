module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Xu, Haibin Kan, Guangyue Han, "An
   Elementary Approach to MacWilliams Extension Property and Constant Weight Code with Respect
   to Weighted Hamming Metric", arXiv:2511.00809 (v1), https://arxiv.org/abs/2511.00809.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.Bonisoli
public import PaperLib.InformationTheory.GeneralizedHammingWeight.Hierarchy
public import Mathlib.Analysis.Normed.Field.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.Matrix

/-!
# Preliminaries and Weighted Hamming Metric Definitions (`arXiv:2511.00809v1`, Section 2 & 2.1)

This module formalizes Section 2 and Section 2.1 of Yang Xu, Haibin Kan, and Guangyue Han,
*"An Elementary Approach to MacWilliams Extension Property and Constant Weight Code with Respect
to Weighted Hamming Metric"* (`arXiv:2511.00809v1`):

1. **Hamming supports, orthogonal subspaces, and column maps (Equations 2.1–2.4)**:
   * `supp` (eq. 2.1): the coordinate support $\mathrm{supp}(\alpha) = \{i \in \Omega \mid
     \alpha_i \neq 0\}$ of a word $\alpha \in \mathbb{F}^\Omega$.
   * `chi` and `subspaceChi` (eq. 2.2): the set support $\chi(A) = \{i \in \Omega \mid \exists
     \beta \in A,\ \beta_i \neq 0\}$ of a subset $A \subseteq \mathbb{F}^\Omega$ or linear code
     $C \le \mathbb{F}^\Omega$, with bridges `coe_subspaceChi_eq_subcodeSupport` and
     `card_subspaceChi_eq_ncard_subcodeSupport` to `TauCeti.subcodeSupport`.
   * `orthogonalSubspace` (eq. 2.3): the orthogonal subspace $A^\perp = \{\beta \in
     \mathbb{F}^{[k]} \mid \forall \alpha \in A,\ \sum_{i=1}^k \alpha_i \beta_i = 0\}$ defined via
     `Submodule.euclideanDual`, with bridge `orthogonalSubspace_coe_eq_euclideanDual`.
   * `colMap` (eq. 2.4): the column map $\tau : \Omega \to \mathbb{F}^{[k]}$ of a matrix
     $G \in \mathrm{Mat}_{k,\Omega}(\mathbb{F})$.
2. **Weighted Hamming weight and metric (Equations 2.5–2.6)**:
   * `wt`, `setWt`, and `subspaceWt` (eqs. 2.5–2.6): the $\omega$-weight of a word, subset, or
     subspace with respect to a weight function $\omega : \Omega \to \mathbb{R}$, with
     specialization `subspaceWt_const_one` at $\omega \equiv 1$.
   * `weightedHammingDist` and `weightedHammingMetricSpace`: the weighted Hamming distance
     $d_{wH}(\alpha, \beta) = \mathrm{wt}(\beta - \alpha)$, its `MetricSpace` structure under
     $\omega(i) > 0$, and specialization to `hammingNorm` and `hammingDist` when $\omega \equiv 1$.
3. **Weight isometries, MacWilliams extension property, transitivity, local/global equivalence,
   constant weight codes, and unique decomposition property (Definitions 2.1–2.4)**:
   * `PreservesWeight`, `IsWeightIsometry`, `SatisfiesMEP`, `IsTransitiveWeight` (Definition 2.1).
   * `LocallyEquivalent`, `GloballyEquivalent`, and their relationship to `PreservesWeight` and
     `SatisfiesMEP` (Definition 2.2).
   * `IsConstantWeightCode` and its equivalence with `TauCeti.IsEquidistantCode` at $\omega \equiv
     1$ (Definition 2.3).
   * `SatisfiesUDP` and `SatisfiesSingleUDP` (Definition 2.4).
-/

@[expose] public section

namespace Papers.arxiv_2511_00809

open Finset Function Matrix Submodule TauCeti

/-! ### Equations (2.1)–(2.4): Supports, orthogonal subspaces, and column maps -/

section SupportsAndMatrices

variable {F Ω : Type*}

/-- **Equation (2.1)**: For $\alpha \in \mathbf{H} = \mathbb{F}^\Omega$, the Hamming support
$\mathrm{supp}(\alpha) = \{i \in \Omega \mid \alpha_i \neq 0\}$ as a finite set. -/
noncomputable def supp [Zero F] [Fintype Ω] (α : Ω → F) : Finset Ω := by
  classical
  exact Finset.univ.filter (fun i ↦ α i ≠ 0)

theorem supp_def [Zero F] [Fintype Ω] [DecidableEq F] (α : Ω → F) :
    supp α = Finset.univ.filter (fun i ↦ α i ≠ 0) := by
  unfold supp
  congr

@[simp, grind =]
theorem mem_supp [Zero F] [Fintype Ω] {α : Ω → F} {i : Ω} :
    i ∈ supp α ↔ α i ≠ 0 := by
  classical
  simp [supp_def]

@[simp, grind =]
theorem coe_supp [Zero F] [Fintype Ω] (α : Ω → F) :
    (supp α : Set Ω) = Function.support α := by
  ext i
  simp [Function.mem_support]

@[simp, grind =]
theorem supp_zero [Zero F] [Fintype Ω] :
    supp (0 : Ω → F) = ∅ := by
  ext i
  simp

@[simp]
theorem supp_eq_empty_iff [Zero F] [Fintype Ω] {α : Ω → F} :
    supp α = ∅ ↔ α = 0 := by
  constructor
  · intro h
    ext i
    by_contra hi
    have : i ∈ (∅ : Finset Ω) := h ▸ mem_supp.mpr hi
    exact notMem_empty i this
  · rintro rfl
    exact supp_zero

@[simp]
theorem supp_neg [AddGroup F] [Fintype Ω] (α : Ω → F) :
    supp (-α) = supp α := by
  ext i
  simp

theorem supp_smul_of_ne_zero [Semiring F] [NoZeroDivisors F] [Fintype Ω]
    {c : F} (hc : c ≠ 0) (α : Ω → F) :
    supp (c • α) = supp α := by
  ext i
  simp [Pi.smul_apply, smul_eq_mul, hc]

theorem supp_add_subset [AddZeroClass F] [Fintype Ω] [DecidableEq Ω] (α β : Ω → F) :
    supp (α + β) ⊆ supp α ∪ supp β := by
  intro i hi
  rw [mem_union, mem_supp, mem_supp]
  rw [mem_supp, Pi.add_apply] at hi
  by_contra h
  push Not at h
  exact hi (by rw [h.1, h.2, add_zero])

theorem supp_sub_subset [AddGroup F] [Fintype Ω] [DecidableEq Ω] (α β : Ω → F) :
    supp (α - β) ⊆ supp α ∪ supp β := by
  simpa [sub_eq_add_neg] using supp_add_subset α (-β)

theorem card_supp_eq_hammingNorm [Zero F] [Fintype Ω] [DecidableEq F] (α : Ω → F) :
    (supp α).card = hammingNorm α := by
  rw [supp_def, hammingNorm]

/-- **Equation (2.2)**: For $A \subseteq \mathbf{H} = \mathbb{F}^\Omega$, the Hamming support
$\chi(A) = \{i \in \Omega \mid \exists \beta \in A,\ \beta_i \neq 0\}$ as a finite set. -/
noncomputable def chi [Zero F] [Fintype Ω] (A : Set (Ω → F)) : Finset Ω := by
  classical
  exact Finset.univ.filter (fun i ↦ ∃ β ∈ A, β i ≠ 0)

theorem chi_def [Zero F] [Fintype Ω] (A : Set (Ω → F))
    [DecidablePred (fun i : Ω ↦ ∃ β ∈ A, β i ≠ 0)] :
    chi A = Finset.univ.filter (fun i ↦ ∃ β ∈ A, β i ≠ 0) := by
  unfold chi
  congr

@[simp, grind =]
theorem mem_chi [Zero F] [Fintype Ω] {A : Set (Ω → F)} {i : Ω} :
    i ∈ chi A ↔ ∃ β ∈ A, β i ≠ 0 := by
  classical
  simp [chi]

/-- Hamming support $\chi(C)$ of a linear code $C \le \mathbb{F}^\Omega$. -/
noncomputable abbrev subspaceChi [Semiring F] [Fintype Ω] (C : LinearCode F Ω) : Finset Ω :=
  chi (C : Set (Ω → F))

theorem mem_subspaceChi [Semiring F] [Fintype Ω] {C : LinearCode F Ω} {i : Ω} :
    i ∈ subspaceChi C ↔ ∃ β ∈ C, β i ≠ 0 :=
  mem_chi

/-- Bridge between `subspaceChi` and `TauCeti.subcodeSupport`. -/
@[simp]
theorem coe_subspaceChi_eq_subcodeSupport [Semiring F] [Fintype Ω] (C : LinearCode F Ω) :
    (subspaceChi C : Set Ω) = TauCeti.subcodeSupport C := by
  ext i
  simp [TauCeti.mem_subcodeSupport]

/-- Cardinality bridge between `subspaceChi` and `TauCeti.subcodeSupport`. -/
theorem card_subspaceChi_eq_ncard_subcodeSupport [Semiring F] [Fintype Ω] (C : LinearCode F Ω) :
    (subspaceChi C).card = (TauCeti.subcodeSupport C).ncard := by
  rw [← coe_subspaceChi_eq_subcodeSupport, Set.ncard_coe_finset]

@[simp, grind =]
theorem chi_empty [Zero F] [Fintype Ω] :
    chi (∅ : Set (Ω → F)) = ∅ := by
  ext i
  simp

@[simp, grind =]
theorem chi_singleton_zero [Zero F] [Fintype Ω] :
    chi ({(0 : Ω → F)} : Set (Ω → F)) = ∅ := by
  ext i
  simp

@[simp, grind =]
theorem subspaceChi_bot [Semiring F] [Fintype Ω] :
    subspaceChi (⊥ : LinearCode F Ω) = ∅ := by
  ext i
  simp

theorem supp_subset_chi [Zero F] [Fintype Ω] {A : Set (Ω → F)} {α : Ω → F} (hα : α ∈ A) :
    supp α ⊆ chi A :=
  fun _ hi ↦ mem_chi.mpr ⟨α, hα, mem_supp.mp hi⟩

theorem chi_mono [Zero F] [Fintype Ω] {A B : Set (Ω → F)} (hAB : A ⊆ B) :
    chi A ⊆ chi B :=
  fun _ hi ↦ by
    rcases mem_chi.mp hi with ⟨β, hβ, hβi⟩
    exact mem_chi.mpr ⟨β, hAB hβ, hβi⟩

@[simp]
theorem subspaceChi_span_singleton [DivisionRing F] [Fintype Ω] (α : Ω → F) :
    subspaceChi (F ∙ α) = supp α := by
  ext i
  rw [mem_subspaceChi, mem_supp]
  constructor
  · rintro ⟨β, hβ, hβi⟩
    rcases Submodule.mem_span_singleton.mp hβ with ⟨c, rfl⟩
    intro hαi
    apply hβi
    simp [Pi.smul_apply, hαi]
  · intro hαi
    exact ⟨α, Submodule.mem_span_singleton_self α, hαi⟩

/-- **Equation (2.3)**: For $A \subseteq \mathbb{F}^k$, the orthogonal subspace
$A^\perp = \{\beta \in \mathbb{F}^{[k]} \mid \forall \alpha \in A,\ \sum_{i=1}^k \alpha_i \beta_i
= 0\}$, defined via the Euclidean dual `Submodule.euclideanDual` of the span of $A$. -/
def orthogonalSubspace [CommSemiring F] {k : ℕ} (A : Set (Fin k → F)) :
    Submodule F (Fin k → F) :=
  (Submodule.span F A).euclideanDual

@[simp, grind =]
theorem mem_orthogonalSubspace [CommSemiring F] {k : ℕ} {A : Set (Fin k → F)} {β : Fin k → F} :
    β ∈ orthogonalSubspace A ↔ ∀ α ∈ A, α ⬝ᵥ β = 0 := by
  simp only [orthogonalSubspace, Submodule.mem_euclideanDual_span]

/-- Bridge connecting `orthogonalSubspace` on a submodule $U \le \mathbb{F}^k$ to
`Submodule.euclideanDual U`. -/
@[simp]
theorem orthogonalSubspace_coe_eq_euclideanDual [CommSemiring F] {k : ℕ}
    (U : Submodule F (Fin k → F)) :
    orthogonalSubspace (U : Set (Fin k → F)) = U.euclideanDual := by
  rw [orthogonalSubspace, Submodule.span_eq]

/-- **Equation (2.4)**: For $G \in \mathrm{Mat}_{k,\Omega}(\mathbb{F})$, the column map
$\tau : \Omega \to \mathbb{F}^{[k]}$ sends $i \in \Omega$ to the $i$-th column of $G$. -/
def colMap {k : ℕ} (G : Matrix (Fin k) Ω F) : Ω → (Fin k → F) :=
  fun i r ↦ G r i

@[simp, grind =]
theorem colMap_apply {k : ℕ} (G : Matrix (Fin k) Ω F) (i : Ω) (r : Fin k) :
    colMap G i r = G r i :=
  rfl

theorem colMap_eq_transpose {k : ℕ} (G : Matrix (Fin k) Ω F) (i : Ω) :
    colMap G i = Gᵀ i :=
  rfl

/-- Evaluating a row-vector matrix product $\gamma G$ at coordinate $i \in \Omega$ equals the dot
product $\gamma \cdot \tau(i)$ with the $i$-th column of $G$. -/
theorem vecMul_apply_eq_dotProduct_colMap [Semiring F] {k : ℕ}
    (γ : Fin k → F) (G : Matrix (Fin k) Ω F) (i : Ω) :
    (γ ᵥ* G) i = γ ⬝ᵥ colMap G i :=
  rfl

end SupportsAndMatrices

/-! ### Equations (2.5)–(2.6): Weighted Hamming weight and metric -/

section WeightedHammingMetric

variable {F Ω : Type*} [Fintype Ω]

/-- **Equation (2.5)**: For $\omega : \Omega \to \mathbb{R}$ and $\beta \in \mathbf{H} =
\mathbb{F}^\Omega$, the $\omega$-weight of $\beta$ is
$\mathrm{wt}(\beta) = \sum_{i \in \mathrm{supp}(\beta)} \omega(i)$. -/
noncomputable def wt [Zero F] (ω : Ω → ℝ) (β : Ω → F) : ℝ :=
  ∑ i ∈ supp β, ω i

theorem wt_def [Zero F] (ω : Ω → ℝ) (β : Ω → F) :
    wt ω β = ∑ i ∈ supp β, ω i :=
  rfl

/-- **Equation (2.6)**: For $\omega : \Omega \to \mathbb{R}$ and $A \subseteq \mathbf{H} =
\mathbb{F}^\Omega$, the $\omega$-weight of $A$ is
$\mathrm{Wt}(A) = \sum_{i \in \chi(A)} \omega(i)$. -/
noncomputable def setWt [Zero F] (ω : Ω → ℝ) (A : Set (Ω → F)) : ℝ :=
  ∑ i ∈ chi A, ω i

theorem setWt_def [Zero F] (ω : Ω → ℝ) (A : Set (Ω → F)) :
    setWt ω A = ∑ i ∈ chi A, ω i :=
  rfl

/-- The $\omega$-weight $\mathrm{Wt}(C)$ of a linear code $C \le \mathbb{F}^\Omega$. -/
noncomputable abbrev subspaceWt [Semiring F] (ω : Ω → ℝ) (C : LinearCode F Ω) : ℝ :=
  setWt ω (C : Set (Ω → F))

theorem subspaceWt_def [Semiring F] (ω : Ω → ℝ) (C : LinearCode F Ω) :
    subspaceWt ω C = ∑ i ∈ subspaceChi C, ω i :=
  rfl

@[simp]
theorem setWt_image_coe_eq_subspaceWt_map [Semiring F] {X : Type*} [AddCommMonoid X] [Module F X]
    (ω : Ω → ℝ) (f : X →ₗ[F] (Ω → F)) (B : Submodule F X) :
    setWt ω (f '' (B : Set X)) = subspaceWt ω (B.map f) :=
  rfl

@[simp, grind =]
theorem wt_zero [Zero F] (ω : Ω → ℝ) :
    wt ω (0 : Ω → F) = 0 := by
  simp [wt_def]

@[simp, grind =]
theorem setWt_empty [Zero F] (ω : Ω → ℝ) :
    setWt ω (∅ : Set (Ω → F)) = 0 := by
  simp [setWt_def]

@[simp, grind =]
theorem subspaceWt_bot [Semiring F] (ω : Ω → ℝ) :
    subspaceWt ω (⊥ : LinearCode F Ω) = 0 := by
  simp [subspaceWt_def]

@[simp]
theorem wt_neg [AddGroup F] (ω : Ω → ℝ) (α : Ω → F) :
    wt ω (-α) = wt ω α := by
  simp [wt_def]

theorem wt_smul_of_ne_zero [Semiring F] [NoZeroDivisors F] (ω : Ω → ℝ)
    {c : F} (hc : c ≠ 0) (α : Ω → F) :
    wt ω (c • α) = wt ω α := by
  simp [wt_def, supp_smul_of_ne_zero hc]

@[simp]
theorem subspaceWt_span_singleton [DivisionRing F] (ω : Ω → ℝ) (α : Ω → F) :
    subspaceWt ω (F ∙ α) = wt ω α := by
  simp [subspaceWt_def, wt_def]

theorem wt_nonneg [Zero F] {ω : Ω → ℝ} (hω : ∀ i, 0 < ω i) (α : Ω → F) :
    0 ≤ wt ω α :=
  Finset.sum_nonneg fun i _ ↦ le_of_lt (hω i)

theorem setWt_nonneg [Zero F] {ω : Ω → ℝ} (hω : ∀ i, 0 < ω i) (A : Set (Ω → F)) :
    0 ≤ setWt ω A :=
  Finset.sum_nonneg fun i _ ↦ le_of_lt (hω i)

theorem wt_eq_zero_iff [Zero F] {ω : Ω → ℝ} (hω : ∀ i, 0 < ω i) {α : Ω → F} :
    wt ω α = 0 ↔ α = 0 := by
  rw [wt_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ le_of_lt (hω i))]
  constructor
  · intro h
    rw [← supp_eq_empty_iff, Finset.eq_empty_iff_forall_notMem]
    intro i hi
    exact ne_of_gt (hω i) (h i hi)
  · rintro rfl _ hi
    simp at hi

theorem wt_pos_iff [Zero F] {ω : Ω → ℝ} (hω : ∀ i, 0 < ω i) {α : Ω → F} :
    0 < wt ω α ↔ α ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (wt_nonneg hω α), ne_comm, Ne, wt_eq_zero_iff hω]

theorem wt_add_le [AddZeroClass F] {ω : Ω → ℝ} (hω : ∀ i, 0 < ω i) (α β : Ω → F) :
    wt ω (α + β) ≤ wt ω α + wt ω β := by
  classical
  have h1 : wt ω (α + β) ≤ ∑ i ∈ supp α ∪ supp β, ω i :=
    Finset.sum_le_sum_of_subset_of_nonneg (supp_add_subset α β) (fun i _ _ ↦ le_of_lt (hω i))
  have h2 := Finset.sum_union_inter (s₁ := supp α) (s₂ := supp β) (f := ω)
  have h3 : 0 ≤ ∑ i ∈ supp α ∩ supp β, ω i :=
    Finset.sum_nonneg (fun i _ ↦ le_of_lt (hω i))
  linarith [wt_def ω α, wt_def ω β]

/-- When $\omega(i) = 1$ for all $i \in \Omega$, the $\omega$-weight of $\beta$ coincides with its
Hamming weight `hammingNorm β`. -/
@[simp]
theorem wt_const_one [Zero F] [DecidableEq F] (β : Ω → F) :
    wt (fun _ : Ω ↦ (1 : ℝ)) β = (hammingNorm β : ℝ) := by
  rw [wt_def, Finset.sum_const, nsmul_eq_mul, mul_one, card_supp_eq_hammingNorm]

/-- When $\omega(i) = 1$ for all $i \in \Omega$, the $\omega$-weight of a code $C$ equals the
cardinality $|\chi(C)|$ of its support. -/
@[simp]
theorem subspaceWt_const_one [Semiring F] (C : LinearCode F Ω) :
    subspaceWt (fun _ : Ω ↦ (1 : ℝ)) C = ((subspaceChi C).card : ℝ) := by
  rw [subspaceWt_def, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- When $\omega(i) = 1$ for all $i \in \Omega$, the $\omega$-weight of a code $C$ equals
`(TauCeti.subcodeSupport C).ncard`. -/
theorem subspaceWt_const_one_eq_ncard_subcodeSupport [Semiring F] (C : LinearCode F Ω) :
    subspaceWt (fun _ : Ω ↦ (1 : ℝ)) C = ((TauCeti.subcodeSupport C).ncard : ℝ) := by
  rw [subspaceWt_const_one, card_subspaceChi_eq_ncard_subcodeSupport]

/-- **Weighted Hamming distance (Section 2.1, p. 2)**:
$d_{wH}(\alpha, \beta) = \mathrm{wt}(\beta - \alpha)$. -/
noncomputable def weightedHammingDist [AddGroup F] (ω : Ω → ℝ) (α β : Ω → F) : ℝ :=
  wt ω (β - α)

theorem weightedHammingDist_def [AddGroup F] (ω : Ω → ℝ) (α β : Ω → F) :
    weightedHammingDist ω α β = wt ω (β - α) :=
  rfl

@[simp, grind =]
theorem weightedHammingDist_self [AddGroup F] (ω : Ω → ℝ) (α : Ω → F) :
    weightedHammingDist ω α α = 0 := by
  simp [weightedHammingDist_def]

theorem weightedHammingDist_comm [AddGroup F] (ω : Ω → ℝ) (α β : Ω → F) :
    weightedHammingDist ω α β = weightedHammingDist ω β α := by
  rw [weightedHammingDist_def, weightedHammingDist_def, ← neg_sub, wt_neg]

theorem weightedHammingDist_nonneg [AddGroup F] {ω : Ω → ℝ} (hω : ∀ i, 0 < ω i) (α β : Ω → F) :
    0 ≤ weightedHammingDist ω α β :=
  wt_nonneg hω (β - α)

theorem weightedHammingDist_eq_zero_iff [AddGroup F] {ω : Ω → ℝ} (hω : ∀ i, 0 < ω i)
    {α β : Ω → F} :
    weightedHammingDist ω α β = 0 ↔ α = β := by
  rw [weightedHammingDist_def, wt_eq_zero_iff hω, sub_eq_zero, eq_comm]

theorem weightedHammingDist_triangle [AddGroup F] {ω : Ω → ℝ} (hω : ∀ i, 0 < ω i)
    (α β γ : Ω → F) :
    weightedHammingDist ω α γ ≤ weightedHammingDist ω α β + weightedHammingDist ω β γ := by
  rw [weightedHammingDist_def, weightedHammingDist_def, weightedHammingDist_def,
    add_comm (wt ω (β - α)), ← sub_add_sub_cancel γ β α]
  exact wt_add_le hω (γ - β) (β - α)

/-- When $\omega(i) = 1$ for all $i \in \Omega$, the weighted Hamming distance coincides with the
classical Hamming distance `hammingDist α β`. -/
@[simp]
theorem weightedHammingDist_const_one [AddGroup F] [DecidableEq F] (α β : Ω → F) :
    weightedHammingDist (fun _ : Ω ↦ (1 : ℝ)) α β = (hammingDist α β : ℝ) := by
  rw [weightedHammingDist_def, wt_const_one, TauCeti.hammingDist_eq_hammingNorm_sub']

/-- **Metric structure on $\mathbf{H} = \mathbb{F}^\Omega$ (Section 2.1, p. 2)**: when
$\omega(i) > 0$ for all $i \in \Omega$, $d_{wH}$ induces a `MetricSpace` structure on
$\mathbb{F}^\Omega$ (bundled explicitly rather than registered globally to avoid typeclass
diamonds on function spaces). -/
@[instance_reducible]
noncomputable def weightedHammingMetricSpace [AddGroup F] {ω : Ω → ℝ} (hω : ∀ i, 0 < ω i) :
    MetricSpace (Ω → F) where
  dist := weightedHammingDist ω
  dist_self := weightedHammingDist_self ω
  dist_comm := weightedHammingDist_comm ω
  dist_triangle := weightedHammingDist_triangle hω
  eq_of_dist_eq_zero h := (weightedHammingDist_eq_zero_iff hω).mp h
  toUniformSpace := ⊥
  uniformity_dist := by
    let ε : ℝ := if h : (Finset.univ : Finset Ω).Nonempty then Finset.univ.inf' h ω else 1
    have hε_pos : 0 < ε := by
      dsimp only [ε]
      split_ifs with h
      · exact (Finset.lt_inf'_iff h).mpr fun i _ ↦ hω i
      · exact zero_lt_one
    refine uniformity_dist_of_mem_uniformity _ _ fun s ↦ ?_
    constructor
    · intro hs
      refine ⟨ε, hε_pos, fun {a b} hab ↦ hs ?_⟩
      have hab_eq : a = b := by
        by_contra hne
        have hdiff : ∃ i : Ω, (b - a) i ≠ 0 := by
          by_contra h0
          push Not at h0
          apply hne
          ext i
          exact (sub_eq_zero.mp (h0 i)).symm
        rcases hdiff with ⟨i, hi⟩
        have hne_univ : (Finset.univ : Finset Ω).Nonempty := ⟨i, Finset.mem_univ i⟩
        have hωi : ε ≤ ω i := by
          dsimp only [ε]
          split_ifs
          exact Finset.inf'_le ω (Finset.mem_univ i)
        have hisupp : i ∈ supp (b - a) := mem_supp.mpr hi
        have hle : ω i ≤ weightedHammingDist ω a b := by
          rw [weightedHammingDist_def, wt_def]
          exact Finset.single_le_sum (fun j _ ↦ le_of_lt (hω j)) hisupp
        linarith
      subst hab_eq
      exact rfl
    · rintro ⟨δ, hδ, hs⟩ ⟨a, b⟩ hmem
      have heq : a = b := hmem
      subst heq
      exact hs (by simpa using hδ)
  toBornology := ⟨⊥, bot_le⟩
  cobounded_sets := by
    ext s
    refine iff_of_true (Filter.mem_sets.mpr Filter.mem_bot) ⟨∑ i : Ω, ω i, fun a _ b _ ↦ ?_⟩
    rw [weightedHammingDist_def, wt_def]
    exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ le_of_lt (hω i)

theorem weightedHammingMetricSpace_dist [AddGroup F] {ω : Ω → ℝ} (hω : ∀ i, 0 < ω i)
    (α β : Ω → F) :
    let _ := weightedHammingMetricSpace (F := F) hω
    dist α β = weightedHammingDist ω α β :=
  rfl

end WeightedHammingMetric

/-! ### Definitions 2.1–2.4: Isometries, MEP, local/global equivalence, constant weight, UDP -/

section Definitions

variable {F Ω : Type*} [Field F] [Fintype Ω]

/-- **Definition 2.1(1) (weight-preserving linear map)**: For $C \le_{\mathbb{F}} \mathbf{H}$ and
$f \in \mathrm{Hom}_{\mathbb{F}}(C, \mathbf{H})$, $f$ preserves $\omega$-weight if
$\mathrm{wt}(f(\alpha)) = \mathrm{wt}(\alpha)$ for all $\alpha \in C$. -/
def PreservesWeight (ω : Ω → ℝ) {C : LinearCode F Ω} (f : C →ₗ[F] (Ω → F)) : Prop :=
  ∀ α : C, wt ω (f α) = wt ω (α : Ω → F)

theorem preservesWeight_def (ω : Ω → ℝ) {C : LinearCode F Ω} (f : C →ₗ[F] (Ω → F)) :
    PreservesWeight ω f ↔ ∀ α : C, wt ω (f α) = wt ω (α : Ω → F) :=
  Iff.rfl

@[simp, grind =]
theorem preservesWeight_iff (ω : Ω → ℝ) {C : LinearCode F Ω} {f : C →ₗ[F] (Ω → F)} :
    PreservesWeight ω f ↔ ∀ α : C, wt ω (f α) = wt ω (α : Ω → F) :=
  Iff.rfl

/-- **Definition 2.1(1) ($\omega$-weight isometry)**: An $\mathbb{F}$-automorphism
$\varphi \in \mathrm{End}_{\mathbb{F}}(\mathbf{H})$ which preserves $\omega$-weight is called an
$\omega$-weight isometry. -/
def IsWeightIsometry (ω : Ω → ℝ) (φ : Module.End F (Ω → F)) : Prop :=
  Function.Bijective φ ∧ ∀ α : Ω → F, wt ω (φ α) = wt ω α

theorem isWeightIsometry_def (ω : Ω → ℝ) (φ : Module.End F (Ω → F)) :
    IsWeightIsometry ω φ ↔ Function.Bijective φ ∧ ∀ α : Ω → F, wt ω (φ α) = wt ω α :=
  Iff.rfl

@[simp, grind =]
theorem isWeightIsometry_iff (ω : Ω → ℝ) {φ : Module.End F (Ω → F)} :
    IsWeightIsometry ω φ ↔ Function.Bijective φ ∧ ∀ α : Ω → F, wt ω (φ α) = wt ω α :=
  Iff.rfl

/-- Promote an $\omega$-weight isometry $\varphi \in \mathrm{End}_{\mathbb{F}}(\mathbf{H})$ to
a bundled linear automorphism `((Ω → F) ≃ₗ[F] (Ω → F))`. -/
noncomputable def IsWeightIsometry.toLinearEquiv {ω : Ω → ℝ} {φ : Module.End F (Ω → F)}
    (hφ : IsWeightIsometry ω φ) : (Ω → F) ≃ₗ[F] (Ω → F) :=
  LinearEquiv.ofBijective φ hφ.1

@[simp]
theorem IsWeightIsometry.coe_toLinearEquiv {ω : Ω → ℝ} {φ : Module.End F (Ω → F)}
    (hφ : IsWeightIsometry ω φ) : (hφ.toLinearEquiv : Module.End F (Ω → F)) = φ :=
  rfl

/-- When $\omega(i) > 0$ for all $i \in \Omega$, any linear endomorphism $\varphi \in
\mathrm{End}_{\mathbb{F}}(\mathbf{H})$ preserving $\omega$-weight has trivial kernel and is
therefore automatically bijective, hence an $\omega$-weight isometry. -/
theorem isWeightIsometry_iff_forall_wt_eq {ω : Ω → ℝ} (hω : ∀ i, 0 < ω i)
    {φ : Module.End F (Ω → F)} :
    IsWeightIsometry ω φ ↔ ∀ α : Ω → F, wt ω (φ α) = wt ω α := by
  refine ⟨fun h ↦ h.2, fun hwt ↦ ⟨?_, hwt⟩⟩
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro α hα
    rw [LinearMap.mem_ker] at hα
    have h0 : wt ω α = 0 := by rw [← hwt α, hα, wt_zero]
    exact (wt_eq_zero_iff hω).mp h0
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

theorem isWeightIsometry_id (ω : Ω → ℝ) :
    IsWeightIsometry ω (LinearMap.id : Module.End F (Ω → F)) :=
  ⟨Function.bijective_id, fun _ ↦ rfl⟩

variable (F) in
/-- **Definition 2.1(2) (MacWilliams extension property)**: $\mathbf{H} = \mathbb{F}^\Omega$
satisfies the MacWilliams extension property (MEP) with respect to $\omega$-weight if for every
subcode $C \le_{\mathbb{F}} \mathbf{H}$ and $\omega$-weight preserving linear map
$f \in \mathrm{Hom}_{\mathbb{F}}(C, \mathbf{H})$, there exists an $\omega$-weight isometry
$\varphi \in \mathrm{End}_{\mathbb{F}}(\mathbf{H})$ such that $\varphi|_C = f$. -/
def SatisfiesMEP (ω : Ω → ℝ) : Prop :=
  ∀ (C : LinearCode F Ω) (f : C →ₗ[F] (Ω → F)),
    PreservesWeight ω f →
      ∃ φ : Module.End F (Ω → F), IsWeightIsometry ω φ ∧ φ.comp C.subtype = f

variable (F) in
theorem satisfiesMEP_def (ω : Ω → ℝ) :
    SatisfiesMEP F ω ↔
      ∀ (C : LinearCode F Ω) (f : C →ₗ[F] (Ω → F)),
        PreservesWeight ω f →
          ∃ φ : Module.End F (Ω → F), IsWeightIsometry ω φ ∧ φ.comp C.subtype = f :=
  Iff.rfl

variable (F) in
/-- **Definition 2.1(3) (Transitivity with respect to $\omega$-weight)**: $\mathbf{H} =
\mathbb{F}^\Omega$ is transitive with respect to $\omega$-weight if for any $\alpha, \beta \in
\mathbf{H}$ with $\mathrm{wt}(\alpha) = \mathrm{wt}(\beta)$, there exists an $\omega$-weight
isometry $\varphi \in \mathrm{End}_{\mathbb{F}}(\mathbf{H})$ such that $\beta = \varphi(\alpha)$. -/
def IsTransitiveWeight (ω : Ω → ℝ) : Prop :=
  ∀ α β : Ω → F, wt ω α = wt ω β →
    ∃ φ : Module.End F (Ω → F), IsWeightIsometry ω φ ∧ β = φ α

variable (F) in
theorem isTransitiveWeight_def (ω : Ω → ℝ) :
    IsTransitiveWeight F ω ↔
      ∀ α β : Ω → F, wt ω α = wt ω β →
        ∃ φ : Module.End F (Ω → F), IsWeightIsometry ω φ ∧ β = φ α :=
  Iff.rfl

/-- **Definition 2.2 (Local $\omega$-equivalence)**: Two linear maps $f, g \in
\mathrm{Hom}_{\mathbb{F}}(X, \mathbf{H})$ are locally $\omega$-equivalent if
$\mathrm{wt}(f(\theta)) = \mathrm{wt}(g(\theta))$ for all $\theta \in X$. -/
def LocallyEquivalent {X : Type*} [AddCommGroup X] [Module F X]
    (ω : Ω → ℝ) (f g : X →ₗ[F] (Ω → F)) : Prop :=
  ∀ θ : X, wt ω (f θ) = wt ω (g θ)

theorem locallyEquivalent_def {X : Type*} [AddCommGroup X] [Module F X]
    (ω : Ω → ℝ) (f g : X →ₗ[F] (Ω → F)) :
    LocallyEquivalent ω f g ↔ ∀ θ : X, wt ω (f θ) = wt ω (g θ) :=
  Iff.rfl

@[simp, grind =]
theorem locallyEquivalent_iff {X : Type*} [AddCommGroup X] [Module F X]
    (ω : Ω → ℝ) {f g : X →ₗ[F] (Ω → F)} :
    LocallyEquivalent ω f g ↔ ∀ θ : X, wt ω (f θ) = wt ω (g θ) :=
  Iff.rfl

@[refl]
theorem LocallyEquivalent.refl {X : Type*} [AddCommGroup X] [Module F X]
    (ω : Ω → ℝ) (f : X →ₗ[F] (Ω → F)) :
    LocallyEquivalent ω f f :=
  fun _ ↦ rfl

@[symm]
theorem LocallyEquivalent.symm {X : Type*} [AddCommGroup X] [Module F X]
    {ω : Ω → ℝ} {f g : X →ₗ[F] (Ω → F)} (h : LocallyEquivalent ω f g) :
    LocallyEquivalent ω g f :=
  fun θ ↦ (h θ).symm

@[trans]
theorem LocallyEquivalent.trans {X : Type*} [AddCommGroup X] [Module F X]
    {ω : Ω → ℝ} {f g h : X →ₗ[F] (Ω → F)}
    (hfg : LocallyEquivalent ω f g) (hgh : LocallyEquivalent ω g h) :
    LocallyEquivalent ω f h :=
  fun θ ↦ (hfg θ).trans (hgh θ)

/-- **Definition 2.2 (Global $\omega$-equivalence)**: Two linear maps $f, g \in
\mathrm{Hom}_{\mathbb{F}}(X, \mathbf{H})$ are globally $\omega$-equivalent if $g = \varphi \circ f$
for some $\omega$-weight isometry $\varphi \in \mathrm{End}_{\mathbb{F}}(\mathbf{H})$. -/
def GloballyEquivalent {X : Type*} [AddCommGroup X] [Module F X]
    (ω : Ω → ℝ) (f g : X →ₗ[F] (Ω → F)) : Prop :=
  ∃ φ : Module.End F (Ω → F), IsWeightIsometry ω φ ∧ g = φ.comp f

theorem globallyEquivalent_def {X : Type*} [AddCommGroup X] [Module F X]
    (ω : Ω → ℝ) (f g : X →ₗ[F] (Ω → F)) :
    GloballyEquivalent ω f g ↔
      ∃ φ : Module.End F (Ω → F), IsWeightIsometry ω φ ∧ g = φ.comp f :=
  Iff.rfl

/-- **Section 2.1 (p. 3)**: For $C \le_{\mathbb{F}} \mathbf{H}$ and $f \in
\mathrm{Hom}_{\mathbb{F}}(C, \mathbf{H})$, $f$ preserves $\omega$-weight if and only if $f$ and
$\mathrm{id}_C$ (`C.subtype`) are locally $\omega$-equivalent. -/
theorem preservesWeight_iff_locallyEquivalent_subtype (ω : Ω → ℝ) {C : LinearCode F Ω}
    (f : C →ₗ[F] (Ω → F)) :
    PreservesWeight ω f ↔ LocallyEquivalent ω f C.subtype :=
  Iff.rfl

/-- **Section 2.1 (p. 3)**: For $C \le_{\mathbb{F}} \mathbf{H}$ and $f \in
\mathrm{Hom}_{\mathbb{F}}(C, \mathbf{H})$, $f$ extends to an $\omega$-weight isometry if and only
if $\mathrm{id}_C$ (`C.subtype`) and $f$ are globally $\omega$-equivalent. -/
theorem extendsToIsometry_iff_globallyEquivalent_subtype (ω : Ω → ℝ) {C : LinearCode F Ω}
    (f : C →ₗ[F] (Ω → F)) :
    (∃ φ : Module.End F (Ω → F), IsWeightIsometry ω φ ∧ φ.comp C.subtype = f) ↔
      GloballyEquivalent ω C.subtype f := by
  simp [GloballyEquivalent, eq_comm]

/-- **Section 2.1 (p. 3)**: Global $\omega$-equivalence always implies local
$\omega$-equivalence. -/
theorem GloballyEquivalent.locallyEquivalent {X : Type*} [AddCommGroup X] [Module F X]
    {ω : Ω → ℝ} {f g : X →ₗ[F] (Ω → F)} (h : GloballyEquivalent ω f g) :
    LocallyEquivalent ω f g := by
  rcases h with ⟨φ, hφ, rfl⟩
  intro θ
  exact (hφ.2 (f θ)).symm

/-- **Definition 2.3 (Constant weight code)**: A code $C \le_{\mathbb{F}} \mathbf{H}$ is a
constant weight code with respect to $\omega$ if $\mathrm{wt}(\alpha) = \mathrm{wt}(\beta)$ for all
$\alpha, \beta \in C \setminus \{0\}$. -/
def IsConstantWeightCode (ω : Ω → ℝ) (C : LinearCode F Ω) : Prop :=
  ∀ α ∈ C, α ≠ 0 → ∀ β ∈ C, β ≠ 0 → wt ω α = wt ω β

theorem isConstantWeightCode_def (ω : Ω → ℝ) (C : LinearCode F Ω) :
    IsConstantWeightCode ω C ↔
      ∀ α ∈ C, α ≠ 0 → ∀ β ∈ C, β ≠ 0 → wt ω α = wt ω β :=
  Iff.rfl

@[simp, grind =]
theorem isConstantWeightCode_iff (ω : Ω → ℝ) {C : LinearCode F Ω} :
    IsConstantWeightCode ω C ↔
      ∀ α ∈ C, α ≠ 0 → ∀ β ∈ C, β ≠ 0 → wt ω α = wt ω β :=
  Iff.rfl

/-- Bridge connecting `IsConstantWeightCode` at $\omega \equiv 1$ to `TauCeti.IsEquidistantCode`. -/
theorem isConstantWeightCode_const_one_iff_exists_isEquidistantCode [DecidableEq F]
    (C : LinearCode F Ω) :
    IsConstantWeightCode (fun _ : Ω ↦ (1 : ℝ)) C ↔ ∃ w : ℕ, TauCeti.IsEquidistantCode C w := by
  simp only [TauCeti.isEquidistantCode_iff]
  constructor
  · intro hC
    by_cases h : ∃ α ∈ C, α ≠ 0
    · rcases h with ⟨α₀, hα₀, hα₀0⟩
      refine ⟨hammingNorm α₀, fun c hc hc0 ↦ ?_⟩
      have hwt := hC c hc hc0 α₀ hα₀ hα₀0
      rw [wt_const_one, wt_const_one] at hwt
      exact Nat.cast_injective hwt
    · push Not at h
      exact ⟨0, fun c hc hc0 ↦ False.elim (hc0 (h c hc))⟩
  · rintro ⟨w, hw⟩ α hα hα0 β hβ hβ0
    rw [wt_const_one, wt_const_one, hw α hα hα0, hw β hβ hβ0]

end Definitions

section UDP

variable {Ω : Type*}

/-- **Definition 2.4 (Unique decomposition property, UDP)**: For $H, K \subseteq \Omega$,
$(H, K, \omega)$ satisfies the unique decomposition property (UDP) if for any $I \subseteq H$ and
$J \subseteq K$ with $\sum_{i \in I} \omega(i) = \sum_{j \in J} \omega(j)$, it holds that
$\forall b \in \mathbb{R} : |\{i \in I \mid \omega(i) = b\}| = |\{j \in J \mid \omega(j) = b\}|$. -/
def SatisfiesUDP (ω : Ω → ℝ) (H K : Finset Ω) : Prop :=
  ∀ I ⊆ H, ∀ J ⊆ K, ∑ i ∈ I, ω i = ∑ j ∈ J, ω j →
    ∀ b : ℝ,
      (@Finset.filter Ω (fun i ↦ ω i = b) (Classical.decPred _) I).card =
        (@Finset.filter Ω (fun j ↦ ω j = b) (Classical.decPred _) J).card

theorem satisfiesUDP_def (ω : Ω → ℝ) (H K : Finset Ω) :
    SatisfiesUDP ω H K ↔
      ∀ I ⊆ H, ∀ J ⊆ K, ∑ i ∈ I, ω i = ∑ j ∈ J, ω j →
        ∀ b : ℝ,
          (@Finset.filter Ω (fun i ↦ ω i = b) (Classical.decPred _) I).card =
            (@Finset.filter Ω (fun j ↦ ω j = b) (Classical.decPred _) J).card :=
  Iff.rfl

/-- **Definition 2.4 (Single-set UDP)**: For $H \subseteq \Omega$, $(H, \omega)$ satisfies UDP if
$(H, H, \omega)$ satisfies UDP. -/
def SatisfiesSingleUDP (ω : Ω → ℝ) (H : Finset Ω) : Prop :=
  SatisfiesUDP ω H H

theorem satisfiesSingleUDP_def (ω : Ω → ℝ) (H : Finset Ω) :
    SatisfiesSingleUDP ω H ↔ SatisfiesUDP ω H H :=
  Iff.rfl

theorem SatisfiesUDP.mono {ω : Ω → ℝ} {H H' K K' : Finset Ω}
    (h : SatisfiesUDP ω H' K') (hH : H ⊆ H') (hK : K ⊆ K') :
    SatisfiesUDP ω H K :=
  fun I hIH J hJK hsum b ↦ h I (hIH.trans hH) J (hJK.trans hK) hsum b

/-- When $\omega(i) = c > 0$ is constant on $\Omega$, $(H, K, \omega)$ always satisfies UDP. -/
theorem satisfiesUDP_const {c : ℝ} (hc : c ≠ 0) (H K : Finset Ω) :
    SatisfiesUDP (fun _ : Ω ↦ c) H K := by
  intro I _ J _ hsum b
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard : I.card = J.card := by
    exact Nat.cast_injective (mul_right_cancel₀ hc hsum)
  by_cases hcb : c = b
  · simp [hcb, hcard]
  · simp [hcb]

/-- When $\omega(i) = 1$ for all $i \in \Omega$, $(\Omega, \omega)$ satisfies UDP
(Remark 2.1(3)). -/
theorem satisfiesSingleUDP_const_one [Fintype Ω] :
    SatisfiesSingleUDP (fun _ : Ω ↦ (1 : ℝ)) (Finset.univ : Finset Ω) :=
  satisfiesUDP_const one_ne_zero Finset.univ Finset.univ

end UDP

end Papers.arxiv_2511_00809
