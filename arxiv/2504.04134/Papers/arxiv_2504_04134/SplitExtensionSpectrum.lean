module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Chen, Xuanrui Hu, "Spectra and
   eigenspaces of non-normal Cayley graphs", arXiv:2504.04134 (v1),
   https://arxiv.org/abs/2504.04134, DOI: https://doi.org/10.1016/j.disc.2025.114666. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Papers.arxiv_2504_04134.CosetBlock
public import Papers.arxiv_2504_04134.NormalCayleySpectrum

import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import TauCeti.Algebra.Group.Conj
import TauCeti.RepresentationTheory.CharacterTable.ClassFunction

/-!
# Spectra and Eigenspaces of Split-Extension Cayley Color Graphs

Formalizes Section 3 (`lines 125–177`: Theorem 3.1 `\label{thm31}` with proof steps on `lines
140–171`, external `K ⋊[φ] H` specialization, Remark 3.2 `\label{rem32}`, and a non-abelian
non-normal $D_4$ witness) of Yang Chen and Xuanrui Hu (`arXiv:2504.04134v1`).

## Main declarations

- **Split-extension weight condition and coset-slice reductions (`lines 131–152`)**:
  `IsSplitExtWeight`, `sliceWeight`, `complementProdEquiv`, `cosetBlockWeight_eq_one_div`,
  `sliceWeight_mem_classFunction`, `cosetBlockWeight_mem_classFunction`,
  `sliceWeight_eq_of_conjClasses`, `adjMatrix_cayley_reindex_eq_sum_kronecker_leftRegular`,
  `adjMatrix_cayley_reindex_eq_sum_conjClasses`, `conjClassIndicator`.
- **Theorem 3.1 — Eigenvalues, diagonalization, spectrum, and eigenspaces (`\label{thm31}`)**:
  `splitExtEigenvalue`, `splitExtEigenvalue_eq_sum_mul_classEigenvalue`, `splitExtEigenvector`,
  `peterWeylMatrix_kronecker_diagonalize_of_isSplitExtWeight`, `basisSplitExtEigenvector`,
  `mulVec_adjMatrix_cayley_splitExtEigenvector`, `charpoly_adjMatrix_cayley_of_isSplitExtWeight`,
  `spectrum_adjMatrix_cayley_of_isSplitExtWeight`,
  `eigenspace_adjMatrix_cayley_of_isSplitExtWeight`.
- **External semidirect-product specialization (`K ⋊[φ] H`)**:
  `isComplement_range_inr_range_inl`, `isSplitExtWeight_semidirectProduct_iff`,
  `spectrum_adjMatrix_cayley_semidirectProduct`, `eigenspace_adjMatrix_cayley_semidirectProduct`.
- **Remark 3.2 and $D_4$ witness (`\label{rem32}`, `lines 173–177`)**:
  `isSplitExtWeight_of_mem_classFunction_of_comm`, `isComplement_zpowers_swap01_alternatingGroup`,
  `perm_fin_four_rem32_not_isConj`, `exists_classFunction_perm_fin_four_not_isSplitExtWeight`,
  `dihedralFour_semidirect_cayley_witness`.

## Source correspondence

- `main.tex` (`arXiv:2504.04134v1`):
  - Theorem 3.1 (`\label{thm31}`, `lines 125–171`): `IsSplitExtWeight`, `sliceWeight`,
    `adjMatrix_cayley_reindex_eq_sum_kronecker_leftRegular`,
    `adjMatrix_cayley_reindex_eq_sum_conjClasses`, `splitExtEigenvalue`, `splitExtEigenvector`,
    `peterWeylMatrix_kronecker_diagonalize_of_isSplitExtWeight`,
    `spectrum_adjMatrix_cayley_of_isSplitExtWeight`,
    `eigenspace_adjMatrix_cayley_of_isSplitExtWeight`.
  - Remark 3.2 (`\label{rem32}`, `lines 173–177`): `perm_fin_four_rem32_not_isConj`,
    `exists_classFunction_perm_fin_four_not_isSplitExtWeight`,
    `isSplitExtWeight_of_mem_classFunction_of_comm`, `dihedralFour_semidirect_cayley_witness`.
-/

public section
namespace Papers.arxiv_2504_04134
open scoped BigOperators InnerProductSpace Kronecker Matrix Pointwise
private lemma sum_kronecker_left {α' m n p q : Type*} (s : Finset α') (f : α' → Matrix m n ℂ) (B :
    Matrix p q ℂ) : (∑ a ∈ s, f a) ⊗ₖ B = ∑ a ∈ s, f a ⊗ₖ B := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Matrix.zero_kronecker B
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_kronecker, ih]

/-! ### 1. Split-Extension Weight Condition and Coset-Slice Identities -/
section SplitExtWeightAndBlocks
variable {G : Type*} [Group G]
/-- Split-extension Cayley color weight condition (`main.tex` `line 133`). -/
def IsSplitExtWeight (K H : Subgroup G) (α : G → ℂ) : Prop := (∀ (g : G) (k : K) (h : H), α ((h :
    G) * (g * (k : G) * g⁻¹)) = α ((h : G) * (k : G))) ∧ (∀ (k : K) (h h' : H), α (((h' : G) * (h :
    G) * (h' : G)⁻¹) * (k : G)) = α ((h : G) * (k : G)))
/-- Definitional formula for `IsSplitExtWeight`. -/
theorem isSplitExtWeight_def (K H : Subgroup G) (α : G → ℂ) : IsSplitExtWeight K H α = ((∀ (g : G)
    (k : K) (h : H), α ((h : G) * (g * (k : G) * g⁻¹)) = α ((h : G) * (k : G))) ∧ (∀ (k : K) (h h'
    : H), α (((h' : G) * (h : G) * (h' : G)⁻¹) * (k : G)) = α ((h : G) * (k : G)))) := (rfl)
@[simp, grind =] theorem isSplitExtWeight_iff (K H : Subgroup G) (α : G → ℂ) : IsSplitExtWeight K H
    α ↔ (∀ (g : G) (k : K) (h : H), α ((h : G) * (g * (k : G) * g⁻¹)) = α ((h : G) * (k : G))) ∧ (∀
    (k : K) (h h' : H), α (((h' : G) * (h : G) * (h' : G)⁻¹) * (k : G)) = α ((h : G) * (k : G))) :=
    Iff.rfl
/-- The `(1, h)`-slice weight $\beta_{1, h}(k) = \alpha(h k)$ on `K` (`main.tex` `line 142`). -/
def sliceWeight (K H : Subgroup G) (α : G → ℂ) (h : H) (k : K) : ℂ := α ((h : G) * (k : G))
@[simp, grind =] theorem sliceWeight_apply (K H : Subgroup G) (α : G → ℂ) (h : H) (k : K) :
    sliceWeight K H α h k = α ((h : G) * (k : G)) := (rfl)
section WithSubgroups
variable {K H : Subgroup G}
/-- Product equivalence `G ≃ H × K` sending `g` to `(h, k)` with `(h : G) * (k : G) = g`. -/
noncomputable def complementProdEquiv (hHK : Subgroup.IsComplement (H : Set G) (K : Set G)) : G ≃ H
    × K := hHK.equiv
@[simp] theorem complementProdEquiv_mul (hHK : Subgroup.IsComplement (H : Set G) (K : Set G)) (h :
    H) (k : K) : complementProdEquiv hHK ((h : G) * (k : G)) = (h, k) := (complementProdEquiv
    hHK).apply_symm_apply (h, k)
/-- Coset-block translation identity $\beta_{h_1, h_2} = \beta_{1, h_2 h_1^{-1}}$ (`line 142`). -/
theorem cosetBlockWeight_eq_one_div {α : G → ℂ} (hα : IsSplitExtWeight K H α) (h₁ h₂ : H) (k : K) :
    ColorGraph.cosetBlockWeight K α (h₁ : G) (h₂ : G) k = ColorGraph.cosetBlockWeight K α ((1 : H)
    : G) ((h₂ * h₁⁻¹ : H) : G) k := by
  rw [ColorGraph.cosetBlockWeight_eq_conj, Subgroup.coe_one, ColorGraph.cosetBlockWeight_one_left,
      show (h₂ : G) * (h₁ : G)⁻¹ = ((h₂ * h₁⁻¹ : H) : G) by simp]; exact hα.1 (h₁ : G) k (h₂ *
      h₁⁻¹)
private lemma cosetBlockWeight_eq_sliceWeight {α : G → ℂ} (hα : IsSplitExtWeight K H α) (h₁ h₂ : H)
    : ColorGraph.cosetBlockWeight K α (h₁ : G) (h₂ : G) = sliceWeight K H α (h₂ * h₁⁻¹) := by
  ext k; rw [cosetBlockWeight_eq_one_div hα h₁ h₂ k, Subgroup.coe_one,
    ColorGraph.cosetBlockWeight_one_left, sliceWeight_apply]
/-- Every `sliceWeight K H α h` is a class function on `K` (`main.tex` `line 144`). -/
theorem sliceWeight_mem_classFunction {α : G → ℂ} (hα : IsSplitExtWeight K H α) (h : H) :
    sliceWeight K H α h ∈ TauCeti.ClassFunction ℂ K := TauCeti.ClassFunction.mem_iff.mpr fun k k' ↦
    by simpa [sliceWeight_apply] using hα.1 (k' : G) k h
/-- Every coset block weight $\beta_{h_1, h_2}$ is a class function on `K` (`line 145`). -/
theorem cosetBlockWeight_mem_classFunction {α : G → ℂ} (hα : IsSplitExtWeight K H α) (h₁ h₂ : H) :
    ColorGraph.cosetBlockWeight K α (h₁ : G) (h₂ : G) ∈ TauCeti.ClassFunction ℂ K :=
    cosetBlockWeight_eq_sliceWeight hα h₁ h₂ ▸ sliceWeight_mem_classFunction hα (h₂ * h₁⁻¹)
/-- Representative invariance $\beta_{1, h} = \beta_{1, h_c}$ (`main.tex` `lines 149–150`). -/
theorem sliceWeight_eq_of_conjClasses {α : G → ℂ} (hα : IsSplitExtWeight K H α) {hrep : ConjClasses
    H → H} (hhrep : ∀ c : ConjClasses H, ConjClasses.mk (hrep c) = c) {h : H} {c : ConjClasses H}
    (hc : ConjClasses.mk h = c) : sliceWeight K H α h = sliceWeight K H α (hrep c) := by
  obtain ⟨h', hh'⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp (hc.trans (hhrep c).symm))
  ext k; simpa only [← hh', sliceWeight_apply, Subgroup.coe_mul, Subgroup.coe_inv] using
    (hα.2 k h h').symm
/-- Left-regular Kronecker decomposition of `(ColorGraph.cayley G α).adjMatrix` (`line 146`). -/
theorem adjMatrix_cayley_reindex_eq_sum_kronecker_leftRegular [DecidableEq G] [Fintype H] [Fintype
    K] (hHK : Subgroup.IsComplement (H : Set G) (K : Set G)) {α : G → ℂ} (hα : IsSplitExtWeight K H
    α) : Matrix.reindex (complementProdEquiv hHK) (complementProdEquiv hHK) (ColorGraph.cayley G
    α).adjMatrix = ∑ h : H, (LinearMap.toMatrix (MonoidAlgebra.basis H ℂ) (MonoidAlgebra.basis H ℂ)
    (Representation.leftRegular ℂ H h))ᵀ ⊗ₖ (LinearMap.toMatrix (MonoidAlgebra.basis K ℂ)
    (MonoidAlgebra.basis K ℂ) (TauCeti.fourierTransform (sliceWeight K H α h)
    (Representation.leftRegular ℂ K)))ᵀ := by
  ext ⟨h₁, k₁⟩ ⟨h₂, k₂⟩; rw [show complementProdEquiv hHK = hHK.equiv from rfl,
    ColorGraph.adjMatrix_cayley_reindex_isComplement_apply hHK α, cosetBlockWeight_eq_sliceWeight
    hα, ColorGraph.adjMatrix_cayley_eq_transpose_toMatrix_fourierTransform, Matrix.sum_apply]
  simp_rw [Matrix.kronecker_apply, ColorGraph.transpose_toMatrix_leftRegular_apply, ite_mul,
      one_mul, zero_mul]; rw [Finset.sum_eq_single (h₂ * h₁⁻¹)]
  · simp
  · exact fun h _ hne ↦ by simp [show h * h₁ ≠ h₂ from fun heq ↦ hne (eq_mul_inv_of_mul_eq heq)]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm
/-- Conjugacy-class grouped Kronecker decomposition (`main.tex` `line 152`). -/
theorem adjMatrix_cayley_reindex_eq_sum_conjClasses [DecidableEq G] [Fintype H] [Fintype K]
    [Fintype (ConjClasses H)] [DecidableEq (ConjClasses H)] (hHK : Subgroup.IsComplement (H : Set
    G) (K : Set G)) {α : G → ℂ} (hα : IsSplitExtWeight K H α) {hrep : ConjClasses H → H} (hhrep : ∀
    c : ConjClasses H, ConjClasses.mk (hrep c) = c) : Matrix.reindex (complementProdEquiv hHK)
    (complementProdEquiv hHK) (ColorGraph.cayley G α).adjMatrix = ∑ c : ConjClasses H, (∑ h ∈
    Finset.univ.filter (fun h : H ↦ ConjClasses.mk h = c), (LinearMap.toMatrix (MonoidAlgebra.basis
    H ℂ) (MonoidAlgebra.basis H ℂ) (Representation.leftRegular ℂ H h))ᵀ) ⊗ₖ (LinearMap.toMatrix
    (MonoidAlgebra.basis K ℂ) (MonoidAlgebra.basis K ℂ) (TauCeti.fourierTransform (sliceWeight K H
    α (hrep c)) (Representation.leftRegular ℂ K)))ᵀ := by
  rw [adjMatrix_cayley_reindex_eq_sum_kronecker_leftRegular hHK hα, ←
      Finset.sum_fiberwise_of_maps_to (g := ConjClasses.mk) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [sum_kronecker_left]
  exact Finset.sum_congr rfl fun h hh ↦ by
    rw [sliceWeight_eq_of_conjClasses hα hhrep (Finset.mem_filter.mp hh).2]
/-- Evaluation of `classEigenvalue` on `sliceWeight K H α h` (`main.tex` `line 166`). -/
theorem classEigenvalue_sliceWeight [Fintype K] {ιK : Type*} {VK : ιK → Type*} [∀ v, AddCommGroup
    (VK v)] [∀ v, Module ℂ (VK v)] (ρK : ∀ v, Representation ℂ K (VK v)) (α : G → ℂ) (v : ιK) (h :
    H) : classEigenvalue ρK v (sliceWeight K H α h) = ((ρK v).character 1)⁻¹ * ∑ k : K, α ((h : G)
    * (k : G)) * (ρK v).character k := by
  simp only [classEigenvalue_def, sliceWeight_apply]
end WithSubgroups
/-- Indicator function $\mathbf{1}_c : M \to \mathbb{C}$ of `c : ConjClasses M`. -/
noncomputable def conjClassIndicator {M : Type*} [Group M] (c : ConjClasses M) : M → ℂ := {h : M |
    ConjClasses.mk h = c}.indicator 1
/-- Definitional formula for `conjClassIndicator`. -/
theorem conjClassIndicator_def {M : Type*} [Group M] (c : ConjClasses M) : conjClassIndicator c =
    {h : M | ConjClasses.mk h = c}.indicator 1 := (rfl)
/-- Every conjugacy-class indicator `conjClassIndicator c` is a class function. -/
theorem conjClassIndicator_mem_classFunction {M : Type*} [Group M] (c : ConjClasses M) :
    conjClassIndicator c ∈ TauCeti.ClassFunction ℂ M := by
  rw [conjClassIndicator_def, ColorGraph.indicator_one_mem_classFunction_iff_isConj]
  exact fun _ _ hxy ↦ by simp only [Set.mem_ofPred_eq, ConjClasses.mk_eq_mk_iff_isConj.mpr hxy]
/-- Cayley adjacency matrix of `conjClassIndicator c` as a sum of transposed left-regular maps. -/
theorem adjMatrix_cayley_conjClassIndicator {M : Type*} [Group M] [Fintype M] [DecidableEq M]
    [DecidableEq (ConjClasses M)] (c : ConjClasses M) : (ColorGraph.cayley M (conjClassIndicator
    c)).adjMatrix = ∑ h ∈ Finset.univ.filter (fun h : M ↦ ConjClasses.mk h = c),
    (LinearMap.toMatrix (MonoidAlgebra.basis M ℂ) (MonoidAlgebra.basis M ℂ)
    (Representation.leftRegular ℂ M h))ᵀ := by
  rw [ColorGraph.adjMatrix_cayley_eq_sum_smul_transpose, Finset.sum_filter]
  exact Finset.sum_congr rfl fun h _ ↦ by
    by_cases hc : ConjClasses.mk h = c <;> simp [conjClassIndicator_def, hc]
/-- Evaluation of `classEigenvalue` on `conjClassIndicator c` (`main.tex` `line 166`). -/
theorem classEigenvalue_conjClassIndicator {M : Type*} [Group M] [Fintype M] {ιM : Type*} {VM : ιM
    → Type*} [∀ u, AddCommGroup (VM u)] [∀ u, Module ℂ (VM u)] (ρM : ∀ u, Representation ℂ M (VM
    u)) {hrep : ConjClasses M → M} (hhrep : ∀ c : ConjClasses M, ConjClasses.mk (hrep c) = c) (u :
    ιM) (c : ConjClasses M) : classEigenvalue ρM u (conjClassIndicator c) = ((ρM u).character 1)⁻¹
    * (Nat.card {h : M // ConjClasses.mk h = c} : ℂ) * (ρM u).character (hrep c) := by
  classical
  rw [classEigenvalue_def, mul_assoc]; congr 1
  trans ∑ _h ∈ Finset.univ.filter (fun h : M ↦ ConjClasses.mk h = c), (ρM u).character (hrep c)
  · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun h _ ↦ ?_
    by_cases hc : ConjClasses.mk h = c
    · obtain ⟨x, rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
        ((hhrep c).trans hc.symm)); simp [conjClassIndicator_def, hc, Representation.char_conj]
    · simp [conjClassIndicator_def, hc]
  · rw [Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card, Fintype.card_of_subtype _ (fun _
        ↦ Finset.mem_filter_univ _)]
end SplitExtWeightAndBlocks

/-! ### 2. Split-Extension Eigenvalues, Kronecker Diagonalization, and Eigenspaces -/
section SplitExtSpectrum
variable {G : Type*} [Group G]
section EigenvalueFormula
variable {K H : Subgroup G} [Fintype K] [Fintype (ConjClasses H)] {ιH : Type*} {VH : ιH → Type*} [∀
    u, AddCommGroup (VH u)] [∀ u, Module ℂ (VH u)] (ρH : ∀ u, Representation ℂ H (VH u)) {ιK :
    Type*} {VK : ιK → Type*} [∀ v, AddCommGroup (VK v)] [∀ v, Module ℂ (VK v)] (ρK : ∀ v,
    Representation ℂ K (VK v))
variable (K H) in
/-- The `(u, v)`-eigenvalue of a split-extension Cayley color graph (`main.tex` `line 135`). -/
noncomputable def splitExtEigenvalue (hrep : ConjClasses H → H) (α : G → ℂ) (u : ιH) (v : ιK) : ℂ
    := ((ρH u).character 1 * (ρK v).character 1)⁻¹ * ∑ c : ConjClasses H, (Nat.card {h : H //
    ConjClasses.mk h = c} : ℂ) * (ρH u).character (hrep c) * ∑ k : K, α ((hrep c : G) * (k : G)) *
    (ρK v).character k
variable (K H) in
/-- Definitional formula for `splitExtEigenvalue`. -/
theorem splitExtEigenvalue_def (hrep : ConjClasses H → H) (α : G → ℂ) (u : ιH) (v : ιK) :
    splitExtEigenvalue K H ρH ρK hrep α u v = ((ρH u).character 1 * (ρK v).character 1)⁻¹ * ∑ c :
    ConjClasses H, (Nat.card {h : H // ConjClasses.mk h = c} : ℂ) * (ρH u).character (hrep c) * ∑ k
    : K, α ((hrep c : G) * (k : G)) * (ρK v).character k := (rfl)
variable (K H) in
/-- Rewriting `splitExtEigenvalue` with degree denominator $d_u^H d_v^K$ (`main.tex` `line 135`). -/
theorem splitExtEigenvalue_eq_div_finrank [∀ u, FiniteDimensional ℂ (VH u)] [∀ v, FiniteDimensional
    ℂ (VK v)] (hrep : ConjClasses H → H) (α : G → ℂ) (u : ιH) (v : ιK) : splitExtEigenvalue K H ρH
    ρK hrep α u v = (∑ c : ConjClasses H, (Nat.card {h : H // ConjClasses.mk h = c} : ℂ) * (ρH
    u).character (hrep c) * ∑ k : K, α ((hrep c : G) * (k : G)) * (ρK v).character k) /
    ((Module.finrank ℂ (VH u) : ℂ) * (Module.finrank ℂ (VK v) : ℂ)) := by
  rw [splitExtEigenvalue_def, character_one_eq_finrank, character_one_eq_finrank, div_eq_inv_mul]
/-- Factorization of `splitExtEigenvalue` (`main.tex` `line 168`). -/
theorem splitExtEigenvalue_eq_sum_mul_classEigenvalue [Fintype H] {hrep : ConjClasses H → H} (hhrep
    : ∀ c : ConjClasses H, ConjClasses.mk (hrep c) = c) (α : G → ℂ) (u : ιH) (v : ιK) :
    splitExtEigenvalue K H ρH ρK hrep α u v = ∑ c : ConjClasses H, classEigenvalue ρH u
    (conjClassIndicator c) * classEigenvalue ρK v (sliceWeight K H α (hrep c)) := by
  rw [splitExtEigenvalue_def, mul_inv_rev, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [classEigenvalue_conjClassIndicator ρH hhrep u c, classEigenvalue_sliceWeight]; ring
/-- Representative-independent group-sum formula for `splitExtEigenvalue`. -/
theorem splitExtEigenvalue_eq_sum [Fintype H] {hrep : ConjClasses H → H} (hhrep : ∀ c : ConjClasses
    H, ConjClasses.mk (hrep c) = c) {α : G → ℂ} (hα : IsSplitExtWeight K H α) (u : ιH) (v : ιK) :
    splitExtEigenvalue K H ρH ρK hrep α u v = ((ρH u).character 1 * (ρK v).character 1)⁻¹ * ∑ h :
    H, (ρH u).character h * ∑ k : K, α ((h : G) * (k : G)) * (ρK v).character k := by
  classical
  rw [splitExtEigenvalue_def]; congr 1; conv_rhs =>
    rw [← Finset.sum_fiberwise_of_maps_to (g := ConjClasses.mk) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  symm; trans ∑ _h ∈ Finset.univ.filter (fun h : H ↦ ConjClasses.mk h = c),
      (ρH u).character (hrep c) * ∑ k : K, α ((hrep c : G) * (k : G)) * (ρK v).character k
  · refine Finset.sum_congr rfl fun h hh ↦ ?_
    have hc : ConjClasses.mk h = c := (Finset.mem_filter.mp hh).2
    obtain ⟨x, hx⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp ((hhrep c).trans hc.symm))
    have hsl := sliceWeight_eq_of_conjClasses hα hhrep hc
    rw [show (ρH u).character h = (ρH u).character (hrep c) by rw [← hx, Representation.char_conj]]
    refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
    simpa only [sliceWeight_apply] using congrArg (· * (ρK v).character k) (congrFun hsl k)
  · rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, Nat.card_eq_fintype_card,
        Fintype.card_of_subtype _ (fun _ ↦ Finset.mem_filter_univ _)]
end EigenvalueFormula
section UnitaryKronecker
variable {K H : Subgroup G} [Fintype K] {ιH : Type*} {VH : ιH → Type*} [∀ u, NormedAddCommGroup (VH
    u)] [∀ u, InnerProductSpace ℂ (VH u)] (ρH : ∀ u, Representation ℂ H (VH u)) {ιK : Type*} {VK :
    ιK → Type*} [∀ v, NormedAddCommGroup (VK v)] [∀ v, InnerProductSpace ℂ (VK v)] (ρK : ∀ v,
    Representation ℂ K (VK v))
section EigenvectorDefs
variable {κH : ιH → Type*} [∀ u, Fintype (κH u)] [∀ u, DecidableEq (κH u)] (bH : ∀ u,
    OrthonormalBasis (κH u) ℂ (VH u)) {κK : ιK → Type*} [∀ v, Fintype (κK v)] [∀ v, DecidableEq (κK
    v)] (bK : ∀ v, OrthonormalBasis (κK v) ℂ (VK v))
/-- Kronecker-product eigenvector $(\rho_u^H)_{ij} \otimes (\rho_v^K)_{i'j'}$ (`line 137`). -/
noncomputable def splitExtEigenvector [Fintype H] (hHK : Subgroup.IsComplement (H : Set G) (K : Set
    G)) (u : ιH) (i j : κH u) (v : ιK) (i' j' : κK v) : G → ℂ := fun g ↦ irrepMatrixCol ρH bH u i j
    (complementProdEquiv hHK g).1 * irrepMatrixCol ρK bK v i' j' (complementProdEquiv hHK g).2
@[simp, grind =] theorem splitExtEigenvector_apply [Fintype H] (hHK : Subgroup.IsComplement (H :
    Set G) (K : Set G)) (u : ιH) (i j : κH u) (v : ιK) (i' j' : κK v) (g : G) : splitExtEigenvector
    ρH ρK bH bK hHK u i j v i' j' g = irrepMatrixCol ρH bH u i j (complementProdEquiv hHK g).1 *
    irrepMatrixCol ρK bK v i' j' (complementProdEquiv hHK g).2 := (rfl)
/-- Evaluation of `splitExtEigenvector` on a product `(h : G) * (k : G)`. -/
theorem splitExtEigenvector_mul [Fintype H] (hHK : Subgroup.IsComplement (H : Set G) (K : Set G))
    (u : ιH) (i j : κH u) (v : ιK) (i' j' : κK v) (h : H) (k : K) :
    splitExtEigenvector ρH ρK bH bK hHK u i j v i' j' ((h : G) * (k : G)) =
      irrepMatrixCol ρH bH u i j h * irrepMatrixCol ρK bK v i' j' k := by
  rw [splitExtEigenvector_apply, complementProdEquiv_mul]
end EigenvectorDefs
variable [∀ u, FiniteDimensional ℂ (VH u)] [∀ u, (ρH u).IsIrreducible] [∀ v, FiniteDimensional ℂ
    (VK v)] [∀ v, (ρK v).IsIrreducible] (hindH : Pairwise fun u₁ u₂ ↦ IsEmpty ((ρH u₁).Equiv (ρH
    u₂))) (hcardH : Nat.card ιH = Nat.card (ConjClasses H)) (hunitH : ∀ u h (x y : VH u), ⟪ρH u h
    x, ρH u h y⟫_ℂ = ⟪x, y⟫_ℂ) (hindK : Pairwise fun v₁ v₂ ↦ IsEmpty ((ρK v₁).Equiv (ρK v₂)))
    (hcardK : Nat.card ιK = Nat.card (ConjClasses K)) (hunitK : ∀ v k (x y : VK v), ⟪ρK v k x, ρK v
    k y⟫_ℂ = ⟪x, y⟫_ℂ)
section WithBasis
variable {κH : ιH → Type*} [∀ u, Fintype (κH u)] [∀ u, DecidableEq (κH u)] (bH : ∀ u,
    OrthonormalBasis (κH u) ℂ (VH u)) {κK : ιK → Type*} [∀ v, Fintype (κK v)] [∀ v, DecidableEq (κK
    v)] (bK : ∀ v, OrthonormalBasis (κK v) ℂ (VK v))
include hindH hunitH hindK hunitK
/-- Unitary Kronecker diagonalization of the reindexed Cayley adjacency matrix (`lines 158–166`). -/
theorem peterWeylMatrix_kronecker_diagonalize_of_isSplitExtWeight [Fintype H] [Fintype (ConjClasses
    H)] [Finite ιH] [DecidableEq ιH] [Finite ιK] [DecidableEq ιK] (hHK : Subgroup.IsComplement (H :
    Set G) (K : Set G)) {hrep : ConjClasses H → H} (hhrep : ∀ c : ConjClasses H, ConjClasses.mk
    (hrep c) = c) {α : G → ℂ} (hα : IsSplitExtWeight K H α) : (peterWeylMatrix ρH bH ⊗ₖ
    peterWeylMatrix ρK bK)ᴴ * Matrix.reindex (complementProdEquiv hHK) (complementProdEquiv hHK)
    (ColorGraph.cayley G α).adjMatrix * (peterWeylMatrix ρH bH ⊗ₖ peterWeylMatrix ρK bK) =
    Matrix.diagonal (fun q : (Σ p : (Σ u : ιH, κH u), κH p.1) × (Σ p : (Σ v : ιK, κK v), κK p.1) ↦
    splitExtEigenvalue K H ρH ρK hrep α q.1.1.1 q.2.1.1) := by
  classical
  cases nonempty_fintype ιH; cases nonempty_fintype ιK
  have hd : Matrix.diagonal (fun q : (Σ p : (Σ u : ιH, κH u), κH p.1) × (Σ p : (Σ v : ιK, κK v), κK
      p.1) ↦ splitExtEigenvalue K H ρH ρK hrep α q.1.1.1 q.2.1.1) =
      ∑ c : ConjClasses H, Matrix.diagonal fun q ↦ classEigenvalue ρH q.1.1.1
        (conjClassIndicator c) * classEigenvalue ρK q.2.1.1 (sliceWeight K H α (hrep c)) := by
    ext q₁ q₂; rw [Matrix.sum_apply, Matrix.diagonal_apply]
    by_cases hq : q₁ = q₂ <;> simp [hq, splitExtEigenvalue_eq_sum_mul_classEigenvalue ρH ρK hhrep α]
  rw [adjMatrix_cayley_reindex_eq_sum_conjClasses hHK hα hhrep, Matrix.mul_sum, Matrix.sum_mul, hd]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← adjMatrix_cayley_conjClassIndicator c, ←
      ColorGraph.adjMatrix_cayley_eq_transpose_toMatrix_fourierTransform,
      Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      peterWeylMatrix_diagonalize_cayley_of_mem_classFunction ρH bH hindH hunitH
      (conjClassIndicator_mem_classFunction c),
      peterWeylMatrix_diagonalize_cayley_of_mem_classFunction ρK bK hindK hunitK
      (sliceWeight_mem_classFunction hα (hrep c)), Matrix.diagonal_kronecker_diagonal]
include hcardH hcardK
private lemma kronecker_unitary [Fintype H] [Fintype ιH] [DecidableEq ιH] [Fintype ιK] [DecidableEq
    ιK] [DecidableEq H] [DecidableEq K] : (peterWeylMatrix ρH bH ⊗ₖ peterWeylMatrix ρK bK)ᴴ *
    (peterWeylMatrix ρH bH ⊗ₖ peterWeylMatrix ρK bK) = 1 ∧ (peterWeylMatrix ρH bH ⊗ₖ
    peterWeylMatrix ρK bK) * (peterWeylMatrix ρH bH ⊗ₖ peterWeylMatrix ρK bK)ᴴ = 1 := by
  rcases peterWeylMatrix_unitary ρH bH hindH hcardH hunitH with ⟨hHtH, hHHt, -, -⟩
  rcases peterWeylMatrix_unitary ρK bK hindK hcardK hunitK with ⟨hKtK, hKKt, -, -⟩
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hHtH,
      hKtK, hHHt, hKKt]; exact ⟨Matrix.one_kronecker_one, Matrix.one_kronecker_one⟩
/-- Every Kronecker eigenvector `splitExtEigenvector` is nonzero. -/
theorem splitExtEigenvector_ne_zero [Fintype H] [Finite ιH] [Finite ιK] (hHK :
    Subgroup.IsComplement (H : Set G) (K : Set G)) (u : ιH) (i j : κH u) (v : ιK) (i' j' : κK v) :
    splitExtEigenvector ρH ρK bH bK hHK u i j v i' j' ≠ 0 := by
  obtain ⟨h, hh⟩ := Function.ne_iff.mp (irrepMatrixCol_ne_zero ρH bH hindH hcardH hunitH u i j)
  obtain ⟨k, hk⟩ := Function.ne_iff.mp (irrepMatrixCol_ne_zero ρK bK hindK hcardK hunitK v i' j')
  exact fun h0 ↦ mul_ne_zero hh hk (by simpa using congrFun h0 ((h : G) * (k : G)))
/-- Eigenvector equation for `splitExtEigenvector` on `(ColorGraph.cayley G α).adjMatrix`. -/
theorem mulVec_adjMatrix_cayley_splitExtEigenvector [Fintype G] [Fintype H] [Fintype (ConjClasses
    H)] [Finite ιH] [Finite ιK] (hHK : Subgroup.IsComplement (H : Set G) (K : Set G)) {hrep :
    ConjClasses H → H} (hhrep : ∀ c : ConjClasses H, ConjClasses.mk (hrep c) = c) {α : G → ℂ} (hα :
    IsSplitExtWeight K H α) (u : ιH) (i j : κH u) (v : ιK) (i' j' : κK v) : (ColorGraph.cayley G
    α).adjMatrix *ᵥ splitExtEigenvector ρH ρK bH bK hHK u i j v i' j' = splitExtEigenvalue K H ρH
    ρK hrep α u v • splitExtEigenvector ρH ρK bH bK hHK u i j v i' j' := by
  classical
  cases nonempty_fintype ιH; cases nonempty_fintype ιK
  let P := peterWeylMatrix ρH bH ⊗ₖ peterWeylMatrix ρK bK
  let A := Matrix.reindex (complementProdEquiv hHK) (complementProdEquiv hHK)
    (ColorGraph.cayley G α).adjMatrix
  have hdiag := peterWeylMatrix_kronecker_diagonalize_of_isSplitExtWeight ρH ρK hindH hunitH
    hindK hunitK bH bK hHK hhrep hα
  have hPPt := (kronecker_unitary ρH ρK hindH hcardH hunitH hindK hcardK hunitK bH bK).2
  have hAP : A * P = P * Matrix.diagonal (fun q : (Σ p : (Σ u : ιH, κH u), κH p.1) × (Σ p : (Σ v :
      ιK, κK v), κK p.1) ↦ splitExtEigenvalue K H ρH ρK hrep α q.1.1.1 q.2.1.1) := by
    rw [← Matrix.one_mul (A * P), ← hPPt, Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ, hdiag]
  let q₀ : (Σ p : (Σ u : ιH, κH u), κH p.1) × (Σ p : (Σ v : ιK, κK v), κK p.1) :=
    (⟨⟨u, j⟩, i⟩, ⟨⟨v, j'⟩, i'⟩)
  let w : H × K → ℂ := fun hk ↦ P hk q₀
  have hw_eq : w ∘ complementProdEquiv hHK = splitExtEigenvector ρH ρK bH bK hHK u i j v i' j' := by
    ext g; simp [w, P, q₀, peterWeylMatrix_apply, splitExtEigenvector_apply]
  have hw_eig : ((ColorGraph.cayley G α).comap (complementProdEquiv hHK).symm).adjMatrix *ᵥ w =
      splitExtEigenvalue K H ρH ρK hrep α u v • w := by
    rw [ColorGraph.adjMatrix_comap_equiv, Equiv.symm_symm]; ext hk
    have hentry := congrFun₂ hAP hk q₀; rw [Matrix.mul_apply, Matrix.mul_diagonal] at hentry
    simpa [Matrix.mulVec, dotProduct, A, w, q₀, Pi.smul_apply, smul_eq_mul, mul_comm] using hentry
  simpa [hw_eq] using (ColorGraph.mulVec_adjMatrix_comap_equiv_iff (complementProdEquiv hHK).symm
      (ColorGraph.cayley G α) (splitExtEigenvalue K H ρH ρK hrep α u v) w).mp hw_eig
/-- Complete `ℂ`-basis of `G → ℂ` formed by `splitExtEigenvector`. -/
noncomputable def basisSplitExtEigenvector [Fintype H] [Fintype ιH] [Fintype ιK] (hHK :
    Subgroup.IsComplement (H : Set G) (K : Set G)) : Module.Basis ((Σ p : (Σ u : ιH, κH u), κH p.1)
    × (Σ p : (Σ v : ιK, κK v), κK p.1)) ℂ (G → ℂ) := by
  classical
  let P := peterWeylMatrix ρH bH ⊗ₖ peterWeylMatrix ρK bK
  rcases kronecker_unitary ρH ρK hindH hcardH hunitH hindK hcardK hunitK bH bK with ⟨hPtP, hPPt⟩
  let eHK : (((Σ p : (Σ u : ιH, κH u), κH p.1) × (Σ p : (Σ v : ιK, κK v), κK p.1)) → ℂ) ≃ₗ[ℂ] (H ×
      K → ℂ) :=
    { toFun c := P.mulVecLin c, invFun v := Pᴴ.mulVecLin v
      left_inv c := by
        change Pᴴ *ᵥ (P *ᵥ c) = c; rw [Matrix.mulVec_mulVec, hPtP, Matrix.one_mulVec]
      right_inv v := by
        change P *ᵥ (Pᴴ *ᵥ v) = v; rw [Matrix.mulVec_mulVec, hPPt, Matrix.one_mulVec]
      map_add' := P.mulVecLin.map_add, map_smul' := P.mulVecLin.map_smul }
  exact (Pi.basisFun ℂ _).map (eHK.trans (LinearEquiv.funCongrLeft ℂ ℂ (complementProdEquiv hHK)))
@[simp] theorem basisSplitExtEigenvector_apply [Fintype H] [Fintype ιH] [Fintype ιK]
    (hHK : Subgroup.IsComplement (H : Set G) (K : Set G)) (q : (Σ p : (Σ u : ιH, κH u), κH p.1) ×
    (Σ p : (Σ v : ιK, κK v), κK p.1)) : basisSplitExtEigenvector ρH ρK hindH hcardH hunitH hindK
    hcardK hunitK bH bK hHK q = splitExtEigenvector ρH ρK bH bK hHK q.1.1.1 q.1.2 q.1.1.2 q.2.1.1
    q.2.2 q.2.1.2 := by
  classical
  ext g; simp only [basisSplitExtEigenvector, Module.Basis.map_apply, Pi.basisFun_apply,
    LinearEquiv.trans_apply, LinearEquiv.coe_mk, LinearEquiv.funCongrLeft_apply]
  change ((peterWeylMatrix ρH bH ⊗ₖ peterWeylMatrix ρK bK).mulVecLin (Pi.single q 1))
      (complementProdEquiv hHK g) = _
  rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single q]
  · rw [Pi.single_eq_same, mul_one, Matrix.kronecker_apply, peterWeylMatrix_apply,
        peterWeylMatrix_apply, splitExtEigenvector_apply]
  · exact fun r _ hr ↦ by rw [Pi.single_eq_of_ne hr, mul_zero]
  · exact fun hq ↦ absurd (Finset.mem_univ q) hq
private lemma toMatrix_basisSplitExtEigenvector [Fintype G] [DecidableEq G] [Fintype H] [Fintype
    (ConjClasses H)] [Fintype ιH] [DecidableEq ιH] [Fintype ιK] [DecidableEq ιK] (hHK :
    Subgroup.IsComplement (H : Set G) (K : Set G)) {hrep : ConjClasses H → H} (hhrep : ∀ c :
    ConjClasses H, ConjClasses.mk (hrep c) = c) {α : G → ℂ} (hα : IsSplitExtWeight K H α) :
    let B := basisSplitExtEigenvector ρH ρK hindH hcardH hunitH hindK hcardK hunitK bH bK hHK;
    LinearMap.toMatrix B B (ColorGraph.cayley G α).adjMatrix.toLin' = Matrix.diagonal (fun q ↦
      splitExtEigenvalue K H ρH ρK hrep α q.1.1.1 q.2.1.1) := by
  intro B; ext q₁ q₂; rw [LinearMap.toMatrix_apply, Matrix.toLin'_apply,
    basisSplitExtEigenvector_apply ρH ρK hindH hcardH hunitH hindK hcardK hunitK bH bK hHK q₂,
    mulVec_adjMatrix_cayley_splitExtEigenvector ρH ρK hindH hcardH hunitH hindK hcardK hunitK
      bH bK hHK hhrep hα,
    ← basisSplitExtEigenvector_apply ρH ρK hindH hcardH hunitH hindK hcardK hunitK bH bK hHK q₂,
    map_smul, B.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply,
    Matrix.diagonal_apply]; by_cases hq : q₁ = q₂ <;> simp [hq, Ne.symm]
/-- **Eigenspace decomposition for split-extension Cayley color graphs** (`\label{thm31}`). -/
theorem eigenspace_adjMatrix_cayley_of_isSplitExtWeight [Fintype G] [DecidableEq G] [Fintype H]
    [Fintype (ConjClasses H)] [Finite ιH] [Finite ιK] (hHK : Subgroup.IsComplement (H : Set G) (K :
    Set G)) {hrep : ConjClasses H → H} (hhrep : ∀ c : ConjClasses H, ConjClasses.mk (hrep c) = c)
    {α : G → ℂ} (hα : IsSplitExtWeight K H α) (μ : ℂ) : Module.End.eigenspace (ColorGraph.cayley G
    α).adjMatrix.toLin' μ = Submodule.span ℂ { w : G → ℂ | ∃ (u : ιH) (v : ιK) (i j : κH u) (i' j'
    : κK v), splitExtEigenvalue K H ρH ρK hrep α u v = μ ∧ w = splitExtEigenvector ρH ρK bH bK hHK
    u i j v i' j' } := by
  classical
  cases nonempty_fintype ιH; cases nonempty_fintype ιK
  let B := basisSplitExtEigenvector ρH ρK hindH hcardH hunitH hindK hcardK hunitK bH bK hHK
  apply le_antisymm
  · intro w hw; have hmat := toMatrix_basisSplitExtEigenvector ρH ρK hindH hcardH hunitH hindK
      hcardK hunitK bH bK hHK hhrep hα
    rw [← B.sum_repr w]; refine Submodule.sum_mem _ fun q _ ↦ ?_
    by_cases hq : splitExtEigenvalue K H ρH ρK hrep α q.1.1.1 q.2.1.1 = μ
    · exact Submodule.smul_mem _ (B.repr w q) (Submodule.subset_span ⟨q.1.1.1, q.2.1.1, q.1.2,
          q.1.1.2, q.2.2, q.2.1.2, hq, basisSplitExtEigenvector_apply ρH ρK hindH hcardH hunitH
          hindK hcardK hunitK bH bK hHK q⟩)
    · have hlhs := congrFun
        (LinearMap.toMatrix_mulVec_repr B B (ColorGraph.cayley G α).adjMatrix.toLin' w) q
      rw [hmat, Matrix.mulVec_diagonal, Module.End.mem_eigenspace_iff.mp hw, map_smul,
          Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hlhs
      have hsub : (splitExtEigenvalue K H ρH ρK hrep α q.1.1.1 q.2.1.1 - μ) * B.repr w q = 0 := by
        linear_combination hlhs
      simp [(mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hq)]
  · rw [Submodule.span_le]; rintro w ⟨u, v, i, j, i', j', rfl, rfl⟩
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    exact mulVec_adjMatrix_cayley_splitExtEigenvector ρH ρK hindH hcardH hunitH hindK hcardK
      hunitK bH bK hHK hhrep hα u i j v i' j'
end WithBasis
include hindH hcardH hunitH hindK hcardK hunitK
/-- **Characteristic polynomial of a split-extension Cayley color graph**. -/
theorem charpoly_adjMatrix_cayley_of_isSplitExtWeight [Fintype G] [DecidableEq G] [Finite H]
    [Fintype (ConjClasses H)] [Fintype ιH] [Fintype ιK] (hHK : Subgroup.IsComplement (H : Set G) (K
    : Set G)) {hrep : ConjClasses H → H} (hhrep : ∀ c : ConjClasses H, ConjClasses.mk (hrep c) = c)
    {α : G → ℂ} (hα : IsSplitExtWeight K H α) : (ColorGraph.cayley G α).adjMatrix.charpoly = ∏ u :
    ιH, ∏ v : ιK, (Polynomial.X - Polynomial.C (splitExtEigenvalue K H ρH ρK hrep α u v)) ^
    ((Module.finrank ℂ (VH u) * Module.finrank ℂ (VK v)) ^ 2) := by
  classical
  cases nonempty_fintype H
  let B := basisSplitExtEigenvector ρH ρK hindH hcardH hunitH hindK hcardK hunitK
    (fun u ↦ stdOrthonormalBasis ℂ (VH u)) (fun v ↦ stdOrthonormalBasis ℂ (VK v)) hHK
  rw [← Matrix.charpoly_toLin', ← LinearMap.charpoly_toMatrix _ B,
      toMatrix_basisSplitExtEigenvector ρH ρK hindH hcardH hunitH hindK hcardK hunitK _ _ hHK hhrep
      hα, Matrix.charpoly_diagonal, Fintype.prod_prod_type]
  simp_rw [Fintype.prod_sigma]; refine Finset.prod_congr rfl fun u _ ↦ ?_
  have hprod : (∏ _j : Fin (Module.finrank ℂ (VH u)), ∏ _i : Fin (Module.finrank ℂ (VH u)), ∏ v :
      ιK, ∏ _j' : Fin (Module.finrank ℂ (VK v)), ∏ _i' : Fin (Module.finrank ℂ (VK v)),
      (Polynomial.X - Polynomial.C (splitExtEigenvalue K H ρH ρK hrep α u v))) =
      ∏ _j : Fin (Module.finrank ℂ (VH u)), ∏ _i : Fin (Module.finrank ℂ (VH u)), ∏ v : ιK,
        (Polynomial.X - Polynomial.C (splitExtEigenvalue K H ρH ρK hrep α u v)) ^
          (Module.finrank ℂ (VK v) ^ 2) :=
    Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦
      Finset.prod_congr rfl fun v _ ↦ by simp [Finset.prod_const, sq, pow_mul]
  rw [hprod]; simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun v _ ↦ by simp only [← pow_mul]; exact congrArg _ (by ring)
/-- **Spectrum of a split-extension Cayley color graph** (`\label{thm31}`). -/
theorem spectrum_adjMatrix_cayley_of_isSplitExtWeight [Fintype G] [DecidableEq G] [Finite H]
    [Fintype (ConjClasses H)] [Finite ιH] [Finite ιK] (hHK : Subgroup.IsComplement (H : Set G) (K :
    Set G)) {hrep : ConjClasses H → H} (hhrep : ∀ c : ConjClasses H, ConjClasses.mk (hrep c) = c)
    {α : G → ℂ} (hα : IsSplitExtWeight K H α) : spectrum ℂ (ColorGraph.cayley G α).adjMatrix = { μ
    : ℂ | ∃ (u : ιH) (v : ιK), splitExtEigenvalue K H ρH ρK hrep α u v = μ } := by
  cases nonempty_fintype ιH; cases nonempty_fintype ιK; ext μ
  have hpos (u : ιH) (v : ιK) : 0 < (Module.finrank ℂ (VH u) * Module.finrank ℂ (VK v)) ^ 2 :=
    pow_pos (mul_pos
      (Representation.IsIrreducible.finrank_pos (inferInstance : (ρH u).IsIrreducible))
      (Representation.IsIrreducible.finrank_pos (inferInstance : (ρK v).IsIrreducible))) 2
  rw [ColorGraph.mem_spectrum_adjMatrix_iff_isRoot_charpoly,
      charpoly_adjMatrix_cayley_of_isSplitExtWeight ρH ρK hindH hcardH hunitH hindK hcardK hunitK
      hHK hhrep hα, Polynomial.IsRoot.def, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, Polynomial.eval_prod, Finset.prod_eq_zero_iff,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Set.mem_ofPred_eq]; exact exists_congr fun u ↦ exists_congr fun v ↦ by
      rw [pow_eq_zero_iff (hpos u v).ne', sub_eq_zero, eq_comm]
/-- Eigenvalue characterization for `(ColorGraph.cayley G α).adjMatrix.toLin'`. -/
theorem hasEigenvalue_adjMatrix_cayley_of_isSplitExtWeight_iff [Fintype G] [DecidableEq G] [Finite
    H] [Fintype (ConjClasses H)] [Finite ιH] [Finite ιK] (hHK : Subgroup.IsComplement (H : Set G)
    (K : Set G)) {hrep : ConjClasses H → H} (hhrep : ∀ c : ConjClasses H, ConjClasses.mk (hrep c) =
    c) {α : G → ℂ} (hα : IsSplitExtWeight K H α) (μ : ℂ) : Module.End.HasEigenvalue
    (ColorGraph.cayley G α).adjMatrix.toLin' μ ↔ ∃ (u : ιH) (v : ιK), splitExtEigenvalue K H ρH ρK
    hrep α u v = μ := by
  rw [ColorGraph.hasEigenvalue_toLin'_adjMatrix_iff_mem_spectrum,
      spectrum_adjMatrix_cayley_of_isSplitExtWeight ρH ρK hindH hcardH hunitH hindK hcardK hunitK
      hHK hhrep hα, Set.mem_ofPred_eq]
end UnitaryKronecker
end SplitExtSpectrum

/-! ### 3. External Semidirect Product Specialization (`K ⋊[φ] H`) -/
section SemidirectProductSpectrum
variable {K H : Type*} [Group K] [Group H] (φ : H →* MulAut K)
/-- `SemidirectProduct.inr.range` is a left complement to `SemidirectProduct.inl.range`. -/
theorem isComplement_range_inr_range_inl : Subgroup.IsComplement ((SemidirectProduct.inr (φ :=
    φ)).range : Set (K ⋊[φ] H)) ((SemidirectProduct.inl (φ := φ)).range : Set (K ⋊[φ] H)) := by
  rw [Subgroup.isComplement_iff_existsUnique]; intro g
  refine ⟨(⟨SemidirectProduct.inr g.right, g.right, rfl⟩, ⟨SemidirectProduct.inl ((φ g.right)⁻¹
      g.left), (φ g.right)⁻¹ g.left, rfl⟩),
    by ext <;> simp, ?_⟩
  rintro ⟨⟨_, h, rfl⟩, ⟨_, k, rfl⟩⟩ hmul; dsimp only at hmul
  have hr : h = g.right := by simpa using congrArg SemidirectProduct.right hmul
  subst hr; have hk : k = (φ g.right)⁻¹ g.left := (MulEquiv.eq_symm_apply (φ g.right)).mpr
    (by simpa [SemidirectProduct.mul_left] using congrArg SemidirectProduct.left hmul)
  subst hk; rfl
/-- Explicit coordinates of `complementProdEquiv` on `K ⋊[φ] H`. -/
theorem complementProdEquiv_range_inr_range_inl (g : K ⋊[φ] H) : complementProdEquiv
    (isComplement_range_inr_range_inl φ) g = (⟨SemidirectProduct.inr g.right, g.right, rfl⟩,
    ⟨SemidirectProduct.inl ((φ g.right)⁻¹ g.left), (φ g.right)⁻¹ g.left, rfl⟩) := by
  have hmul : ((⟨SemidirectProduct.inr g.right, g.right, rfl⟩ : (SemidirectProduct.inr (φ :=
      φ)).range) : K ⋊[φ] H) *
      ((⟨SemidirectProduct.inl ((φ g.right)⁻¹ g.left), _, rfl⟩ :
        (SemidirectProduct.inl (φ := φ)).range) : K ⋊[φ] H) = g := by ext <;> simp
  simpa only [hmul] using complementProdEquiv_mul (isComplement_range_inr_range_inl φ)
    ⟨SemidirectProduct.inr g.right, g.right, rfl⟩
    ⟨SemidirectProduct.inl ((φ g.right)⁻¹ g.left), (φ g.right)⁻¹ g.left, rfl⟩
/-- Explicit characterization of `IsSplitExtWeight` on `K ⋊[φ] H`. -/
theorem isSplitExtWeight_semidirectProduct_iff (α : K ⋊[φ] H → ℂ) : IsSplitExtWeight
    SemidirectProduct.inl.range SemidirectProduct.inr.range α ↔ (∀ (h : H) (k k₀ : K), α
    (SemidirectProduct.inr h * SemidirectProduct.inl (k₀ * k * k₀⁻¹)) = α (SemidirectProduct.inr h
    * SemidirectProduct.inl k)) ∧ (∀ (h h₀ : H) (k : K), α (SemidirectProduct.inr h *
    SemidirectProduct.inl (φ h₀ k)) = α (SemidirectProduct.inr h * SemidirectProduct.inl k)) ∧ (∀
    (h h' : H) (k : K), α (SemidirectProduct.inr (h' * h * h'⁻¹) * SemidirectProduct.inl k) = α
    (SemidirectProduct.inr h * SemidirectProduct.inl k)) := by
  rw [isSplitExtWeight_iff]; refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun h k k₀ ↦ ?_, fun h h₀ k ↦ ?_,
    fun h h' k ↦ ?_⟩, fun ⟨hKconj, hφ, hHconj⟩ ↦ ⟨?_, ?_⟩⟩
  · simpa [← map_inv, ← map_mul] using h1 (SemidirectProduct.inl k₀) ⟨_, k, rfl⟩ ⟨_, h, rfl⟩
  · simpa [SemidirectProduct.inl_aut] using h1 (SemidirectProduct.inr h₀) ⟨_, k, rfl⟩ ⟨_, h, rfl⟩
  · simpa [map_mul, map_inv] using h2 ⟨_, k, rfl⟩ ⟨_, h, rfl⟩ ⟨_, h', rfl⟩
  · rintro g ⟨_, k, rfl⟩ ⟨_, h, rfl⟩; dsimp only
    rw [show g * (SemidirectProduct.inl k : K ⋊[φ] H) * g⁻¹ = SemidirectProduct.inl (g.left * φ
        g.right k * g.left⁻¹) by ext <;> simp [SemidirectProduct.mul_left,
        SemidirectProduct.inv_left, mul_assoc], hKconj, hφ]
  · rintro ⟨_, k, rfl⟩ ⟨_, h, rfl⟩ ⟨_, h', rfl⟩; simpa [map_mul, map_inv] using hHconj h h' k
section ExternalMain
variable [Fintype (K ⋊[φ] H)] [DecidableEq (K ⋊[φ] H)] [Fintype (SemidirectProduct.inl (φ :=
    φ)).range] [Fintype (ConjClasses (SemidirectProduct.inr (φ := φ)).range)] {ιH : Type*} {VH : ιH
    → Type*} [∀ u, NormedAddCommGroup (VH u)] [∀ u, InnerProductSpace ℂ (VH u)] (ρH : ∀ u,
    Representation ℂ (SemidirectProduct.inr (φ := φ)).range (VH u)) {ιK : Type*} {VK : ιK → Type*}
    [∀ v, NormedAddCommGroup (VK v)] [∀ v, InnerProductSpace ℂ (VK v)] (ρK : ∀ v, Representation ℂ
    (SemidirectProduct.inl (φ := φ)).range (VK v)) [∀ u, FiniteDimensional ℂ (VH u)] [∀ u, (ρH
    u).IsIrreducible] [∀ v, FiniteDimensional ℂ (VK v)] [∀ v, (ρK v).IsIrreducible] (hindH :
    Pairwise fun u₁ u₂ ↦ IsEmpty ((ρH u₁).Equiv (ρH u₂))) (hcardH : Nat.card ιH = Nat.card
    (ConjClasses (SemidirectProduct.inr (φ := φ)).range)) (hunitH : ∀ u h (x y : VH u), ⟪ρH u h x,
    ρH u h y⟫_ℂ = ⟪x, y⟫_ℂ) (hindK : Pairwise fun v₁ v₂ ↦ IsEmpty ((ρK v₁).Equiv (ρK v₂))) (hcardK
    : Nat.card ιK = Nat.card (ConjClasses (SemidirectProduct.inl (φ := φ)).range)) (hunitK : ∀ v k
    (x y : VK v), ⟪ρK v k x, ρK v k y⟫_ℂ = ⟪x, y⟫_ℂ)
include hindH hcardH hunitH hindK hcardK hunitK
/-- **External semidirect-product Cayley spectrum** on `K ⋊[φ] H` (`\label{thm31}`). -/
theorem spectrum_adjMatrix_cayley_semidirectProduct [Finite (SemidirectProduct.inr (φ := φ)).range]
    [Finite ιH] [Finite ιK] {hrep : ConjClasses (SemidirectProduct.inr (φ := φ)).range →
    (SemidirectProduct.inr (φ := φ)).range} (hhrep : ∀ c, ConjClasses.mk (hrep c) = c) {α : K ⋊[φ]
    H → ℂ} (hα : IsSplitExtWeight SemidirectProduct.inl.range SemidirectProduct.inr.range α) :
    spectrum ℂ (ColorGraph.cayley (K ⋊[φ] H) α).adjMatrix = { μ : ℂ | ∃ (u : ιH) (v : ιK),
    splitExtEigenvalue SemidirectProduct.inl.range SemidirectProduct.inr.range ρH ρK hrep α u v = μ
    } := spectrum_adjMatrix_cayley_of_isSplitExtWeight ρH ρK hindH hcardH hunitH hindK hcardK
    hunitK (isComplement_range_inr_range_inl φ) hhrep hα
/-- **External semidirect-product Cayley eigenspaces** on `K ⋊[φ] H` (`\label{thm31}`). -/
theorem eigenspace_adjMatrix_cayley_semidirectProduct [Fintype (SemidirectProduct.inr (φ :=
    φ)).range] [Finite ιH] [Finite ιK] {κH : ιH → Type*} [∀ u, Fintype (κH u)] [∀ u, DecidableEq
    (κH u)] (bH : ∀ u, OrthonormalBasis (κH u) ℂ (VH u)) {κK : ιK → Type*} [∀ v, Fintype (κK v)] [∀
    v, DecidableEq (κK v)] (bK : ∀ v, OrthonormalBasis (κK v) ℂ (VK v)) {hrep : ConjClasses
    (SemidirectProduct.inr (φ := φ)).range → (SemidirectProduct.inr (φ := φ)).range} (hhrep : ∀ c,
    ConjClasses.mk (hrep c) = c) {α : K ⋊[φ] H → ℂ} (hα : IsSplitExtWeight
    SemidirectProduct.inl.range SemidirectProduct.inr.range α) (μ : ℂ) : Module.End.eigenspace
    (ColorGraph.cayley (K ⋊[φ] H) α).adjMatrix.toLin' μ = Submodule.span ℂ { w : K ⋊[φ] H → ℂ | ∃
    (u : ιH) (v : ιK) (i j : κH u) (i' j' : κK v), splitExtEigenvalue SemidirectProduct.inl.range
    SemidirectProduct.inr.range ρH ρK hrep α u v = μ ∧ w = splitExtEigenvector ρH ρK bH bK
    (isComplement_range_inr_range_inl φ) u i j v i' j' } :=
    eigenspace_adjMatrix_cayley_of_isSplitExtWeight ρH ρK hindH hcardH hunitH hindK hcardK hunitK
    bH bK (isComplement_range_inr_range_inl φ) hhrep hα μ
end ExternalMain
end SemidirectProductSpectrum

/-! ### 4. Remark 3.2 and Non-Abelian Non-Normal Split-Extension Witness -/
section Remark32AndWitnesses
/-- Abelian complementary subgroups imply class functions satisfy `IsSplitExtWeight` (`rem32`). -/
theorem isSplitExtWeight_of_mem_classFunction_of_comm {G : Type*} [Group G] {K H : Subgroup G} (hHK
    : Subgroup.IsComplement (H : Set G) (K : Set G)) (hKcomm : ∀ x y : K, x * y = y * x) (hHcomm :
    ∀ x y : H, x * y = y * x) {α : G → ℂ} (hα : α ∈ TauCeti.ClassFunction ℂ G) : IsSplitExtWeight K
    H α := by
  rw [isSplitExtWeight_iff]; refine ⟨fun g k h ↦ ?_, fun k h h' ↦ ?_⟩
  · let h₁ : H := (complementProdEquiv hHK g).1; let k₁ : K := (complementProdEquiv hHK g).2
    have hg : (h₁ : G) * (k₁ : G) = g := hHK.equiv_fst_mul_equiv_snd g
    have hk_eq : (k₁ : G) * (k : G) * (k₁ : G)⁻¹ = (k : G) := by
      simpa using congrArg (Subtype.val : K → G)
        (by rw [hKcomm k₁ k, mul_inv_cancel_right] : k₁ * k * k₁⁻¹ = k)
    have hh_eq : (h : G) * (h₁ : G) = (h₁ : G) * (h : G) := congrArg Subtype.val (hHcomm h h₁)
    have hrew : (h : G) * (g * (k : G) * g⁻¹) = (h₁ : G) * ((h : G) * (k : G)) * (h₁ : G)⁻¹ := by
      calc (h : G) * (g * (k : G) * g⁻¹)
          = (h : G) * ((h₁ : G) * ((k₁ : G) * (k : G) * (k₁ : G)⁻¹) * (h₁ : G)⁻¹) := by
              rw [← hg]; group
        _ = ((h : G) * (h₁ : G)) * (k : G) * (h₁ : G)⁻¹ := by rw [hk_eq]; group
        _ = (h₁ : G) * ((h : G) * (k : G)) * (h₁ : G)⁻¹ := by rw [hh_eq]; group
    rw [hrew]; exact TauCeti.ClassFunction.mem_iff.mp hα ((h : G) * (k : G)) (h₁ : G)
  · have hh' : (h' : G) * (h : G) * (h' : G)⁻¹ = (h : G) := by
      simpa using congrArg (Subtype.val : H → G)
        (by rw [hHcomm h' h, mul_inv_cancel_right] : h' * h * h'⁻¹ = h)
    rw [hh']
/-- `Equiv.Perm (Fin (n + 2))` is the split extension of `zpowers (swap 0 1)` by `A_{n+2}`. -/
theorem isComplement_zpowers_swap01_alternatingGroup (n : ℕ) : Subgroup.IsComplement
    ((Subgroup.zpowers (Equiv.swap (0 : Fin (n + 2)) 1) : Subgroup (Equiv.Perm (Fin (n + 2)))) :
    Set (Equiv.Perm (Fin (n + 2)))) ((alternatingGroup (Fin (n + 2)) : Subgroup (Equiv.Perm (Fin (n
    + 2)))) : Set (Equiv.Perm (Fin (n + 2)))) := by
  let σ : Equiv.Perm (Fin (n + 2)) := Equiv.swap 0 1; have h01 : (0 : Fin (n + 2)) ≠ 1 :=
    Fin.zero_ne_one
  have hH_mem {x} (hx : x ∈ Subgroup.zpowers σ) : x = 1 ∨ x = σ := by
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have hsq : σ ^ (2 : ℤ) = 1 := by change σ ^ (2 : ℕ) = 1; rw [sq, Equiv.swap_mul_self]
    rcases Int.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · left; rw [← two_mul, zpow_mul, hsq, one_zpow]
    · right; rw [zpow_add, zpow_mul, hsq, one_zpow, one_mul, zpow_one]
  rw [Subgroup.isComplement_iff_existsUnique]; intro g
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with hsg | hsg
  · refine ⟨(1, ⟨g, Equiv.Perm.mem_alternatingGroup.mpr hsg⟩), one_mul g, ?_⟩
    rintro ⟨⟨h, hh⟩, ⟨k, hk⟩⟩ hmul; dsimp only at hmul; rcases hH_mem hh with rfl | rfl
    · rw [one_mul] at hmul; subst hmul; rfl
    · have hs := congrArg Equiv.Perm.sign hmul
      rw [map_mul, Equiv.Perm.sign_swap h01, Equiv.Perm.mem_alternatingGroup.mp hk, hsg] at hs
      exact absurd hs (by decide)
  · have hσg : σ * g ∈ alternatingGroup (Fin (n + 2)) := Equiv.Perm.mem_alternatingGroup.mpr
      (by rw [map_mul, Equiv.Perm.sign_swap h01, hsg]; decide)
    refine ⟨(⟨σ, Subgroup.mem_zpowers σ⟩, ⟨σ * g, hσg⟩),
      by dsimp only; rw [← mul_assoc, Equiv.swap_mul_self, one_mul], ?_⟩
    rintro ⟨⟨h, hh⟩, ⟨k, hk⟩⟩ hmul; dsimp only at hmul; rcases hH_mem hh with rfl | rfl
    · have hs := congrArg Equiv.Perm.sign hmul
      rw [one_mul, Equiv.Perm.mem_alternatingGroup.mp hk, hsg] at hs; exact absurd hs (by decide)
    · have hk' : k = σ * g := by rw [← hmul, ← mul_assoc, Equiv.swap_mul_self, one_mul]
      subst hk'; rfl
/-- Explicit $S_4 = A_4 \rtimes \langle (0\;1) \rangle$ non-conjugacy (`\label{rem32}`). -/
theorem perm_fin_four_rem32_not_isConj :
    let h : Subgroup.zpowers (Equiv.swap (0 : Fin 4) 1) :=
      ⟨Equiv.swap 0 1, Subgroup.mem_zpowers _⟩;
    let g : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 3 2 * Equiv.swap 2 1;
    let k : alternatingGroup (Fin 4) :=
      ⟨Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩;
    (h : Equiv.Perm (Fin 4)) * (g * (k : Equiv.Perm (Fin 4)) * g⁻¹) = Equiv.swap 1 2 ∧
      ¬ IsConj (Equiv.swap (1 : Fin 4) 2)
        ((h : Equiv.Perm (Fin 4)) * (k : Equiv.Perm (Fin 4))) := by
  intro h g k; refine ⟨by decide, fun hconj ↦ ?_⟩; obtain ⟨x, hx⟩ := isConj_iff.mp hconj
  have hsq1 : (x * Equiv.swap (1 : Fin 4) 2 * x⁻¹) ^ 2 = 1 := by
    rw [sq]; calc _ = x * (Equiv.swap (1 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 2) * x⁻¹ := by group
      _ = 1 := by rw [Equiv.swap_mul_self]; group
  rw [hx] at hsq1; exact absurd (congrArg (fun p ↦ p 0) hsq1) (by decide)
/-- Conjugacy-separating functions on $S_4$ fail `IsSplitExtWeight` (`\label{rem32}`). -/
theorem not_isSplitExtWeight_perm_fin_four_of_inj_conjClasses {α : Equiv.Perm (Fin 4) → ℂ} (hinj :
    ∀ x y : Equiv.Perm (Fin 4), α x = α y → IsConj x y) : ¬ IsSplitExtWeight (alternatingGroup (Fin
    4)) (Subgroup.zpowers (Equiv.swap (0 : Fin 4) 1)) α := fun hα ↦ by
  have hpair := perm_fin_four_rem32_not_isConj; dsimp only at hpair
  have hval := hα.1 (Equiv.swap 0 3 * Equiv.swap 3 2 * Equiv.swap 2 1)
    ⟨Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
    ⟨Equiv.swap 0 1, Subgroup.mem_zpowers _⟩
  rw [hpair.1] at hval; exact hpair.2 (hinj _ _ hval)
/-- Class function on $S_4 = A_4 \rtimes \langle (0\;1) \rangle$ failing `IsSplitExtWeight`. -/
theorem exists_classFunction_perm_fin_four_not_isSplitExtWeight : Subgroup.IsComplement
    ((Subgroup.zpowers (Equiv.swap (0 : Fin 4) 1) : Subgroup (Equiv.Perm (Fin 4))) : Set
    (Equiv.Perm (Fin 4))) ((alternatingGroup (Fin 4) : Subgroup (Equiv.Perm (Fin 4))) : Set
    (Equiv.Perm (Fin 4))) ∧ ∃ α : Equiv.Perm (Fin 4) → ℂ, α ∈ TauCeti.ClassFunction ℂ (Equiv.Perm
    (Fin 4)) ∧ (∀ x y : Equiv.Perm (Fin 4), α x = α y ↔ IsConj x y) ∧ ¬ IsSplitExtWeight
    (alternatingGroup (Fin 4)) (Subgroup.zpowers (Equiv.swap (0 : Fin 4) 1)) α := by
  classical
  refine ⟨isComplement_zpowers_swap01_alternatingGroup 2, ?_⟩
  let e := Fintype.equivFin (ConjClasses (Equiv.Perm (Fin 4)))
  let α : Equiv.Perm (Fin 4) → ℂ := fun σ ↦ ((e (ConjClasses.mk σ) : ℕ) : ℂ)
  have hcf : α ∈ TauCeti.ClassFunction ℂ (Equiv.Perm (Fin 4)) := by
    rw [TauCeti.ClassFunction.mem_iff]; intro s t
    simp only [α, ConjClasses.mk_eq_mk_iff_isConj.mpr (IsConj.symm (isConj_iff.mpr ⟨t, rfl⟩))]
  have hsep (x y) : α x = α y ↔ IsConj x y := by
    simp only [α, Nat.cast_inj, Fin.val_eq_val, e.injective.eq_iff, ConjClasses.mk_eq_mk_iff_isConj]
  exact ⟨α, hcf, hsep,
    not_isSplitExtWeight_perm_fin_four_of_inj_conjClasses fun x y h ↦ (hsep x y).mp h⟩
private def unitsPairSwapAut : ℤˣ →* MulAut (ℤˣ × ℤˣ) where
  toFun h := if h = 1 then MulEquiv.refl (ℤˣ × ℤˣ) else MulEquiv.prodComm
  map_one' := rfl
  map_mul' h₁ h₂ := by
    rcases Int.units_eq_one_or h₁ with rfl | rfl <;>
      rcases Int.units_eq_one_or h₂ with rfl | rfl <;> ext x <;> simp
private noncomputable def signCharRep {M : Type*} [Group M] (χ : M →* ℤˣ) : Representation ℂ M
    (EuclideanSpace ℂ (Fin 1)) where
  toFun m := ((χ m : ℤ) : ℂ) • LinearMap.id
  map_one' := by ext x i; simp
  map_mul' m₁ m₂ := by ext x i; simp; ring
private lemma signCharRep_unitary {M : Type*} [Group M] (χ : M →* ℤˣ) (m : M) (x y : EuclideanSpace
    ℂ (Fin 1)) : ⟪signCharRep χ m x, signCharRep χ m y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rcases Int.units_eq_one_or (χ m) with h | h <;> simp [signCharRep, h]
private lemma signCharRep_character {M : Type*} [Group M] (χ : M →* ℤˣ) (m : M) : (signCharRep
    χ).character m = ((χ m : ℤ) : ℂ) := by simp [signCharRep, Representation.character]
private lemma signCharRep_pairwise {M ι : Type*} [Group M] {χ : ι → M →* ℤˣ} (hinj :
    Function.Injective χ) : Pairwise fun u₁ u₂ ↦ IsEmpty ((signCharRep (χ u₁)).Equiv (signCharRep
    (χ u₂))) := fun _ _ hu ↦ ⟨fun e ↦ hu (hinj (MonoidHom.ext fun m ↦ Units.ext (Int.cast_injective
    (by simpa only [signCharRep_character] using congrFun (Representation.char_iso e) m))))⟩
private def unitSignHom (u : Bool) : ℤˣ →* ℤˣ := if u then MonoidHom.id ℤˣ else 1
private def pairSignHom (v : Bool × Bool) : ℤˣ × ℤˣ →* ℤˣ where
  toFun k := (if v.1 then k.1 else 1) * (if v.2 then k.2 else 1)
  map_one' := by simp
  map_mul' x y := by cases v.1 <;> cases v.2 <;> simp [mul_left_comm, mul_assoc]
private noncomputable def commConjClassesEquiv {M : Type*} [CommGroup M] : M ≃ ConjClasses M :=
    Equiv.ofBijective ConjClasses.mk ⟨fun x y hxy ↦ by
    obtain ⟨z, rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hxy)
    rw [mul_comm z x, mul_inv_cancel_right], ConjClasses.mk_surjective⟩
@[simp] private lemma commConjClassesEquiv_apply {M : Type*} [CommGroup M] (x : M) :
    commConjClassesEquiv x = ConjClasses.mk x := rfl
/-- Non-abelian non-normal split-extension witness on $D_4$ with spectrum `{3, 1, -1, -3}`. -/
theorem dihedralFour_semidirect_cayley_witness : ∃ (φ : ℤˣ →* MulAut (ℤˣ × ℤˣ)),
    let G := (ℤˣ × ℤˣ) ⋊[φ] ℤˣ;
    let _ : Fintype G := Fintype.ofEquiv ((ℤˣ × ℤˣ) × ℤˣ) SemidirectProduct.equivProd.symm;
    let S : Set G := {SemidirectProduct.inl (-1, 1), SemidirectProduct.inl (1, -1),
      SemidirectProduct.inr (-1)};
    let α : G → ℂ := S.indicator 1;
    (∃ x y : G, x * y ≠ y * x) ∧ S⁻¹ = S ∧ (1 : G) ∉ S ∧ α ∉ TauCeti.ClassFunction ℂ G ∧
      IsSplitExtWeight SemidirectProduct.inl.range SemidirectProduct.inr.range α ∧
      spectrum ℂ (ColorGraph.cayley G α).adjMatrix = {3, 1, -1, -3} := by
  refine ⟨unitsPairSwapAut, ?_⟩; dsimp only
  let G := (ℤˣ × ℤˣ) ⋊[unitsPairSwapAut] ℤˣ
  let _ : Fintype G := Fintype.ofEquiv ((ℤˣ × ℤˣ) × ℤˣ) SemidirectProduct.equivProd.symm
  let S : Set G :=
    {SemidirectProduct.inl (-1, 1), SemidirectProduct.inl (1, -1), SemidirectProduct.inr (-1)}
  let α : G → ℂ := S.indicator 1
  have hSinv : S⁻¹ = S := by
    ext ⟨⟨a, b⟩, c⟩; simp only [Set.mem_inv, S, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
      rcases Int.units_eq_one_or c with rfl | rfl <;> decide
  have h1S : (1 : G) ∉ S := by rintro (h | h | h) <;> exact absurd h (by decide)
  have hnotCF : α ∉ TauCeti.ClassFunction ℂ G := by
    rw [ColorGraph.indicator_one_mem_classFunction_iff]; push Not
    refine ⟨SemidirectProduct.inl (-1, 1), SemidirectProduct.inr (-1), Or.inr (Or.inr rfl), ?_⟩
    rintro (h | h | h) <;> exact absurd h (by decide)
  have hSplit : IsSplitExtWeight SemidirectProduct.inl.range SemidirectProduct.inr.range α := by
    rw [isSplitExtWeight_semidirectProduct_iff]
    refine ⟨fun h k k₀ ↦ by rw [mul_comm k₀ k, mul_inv_cancel_right], fun h h₀ ⟨a, b⟩ ↦ ?_,
      fun h h' k ↦ by rw [mul_comm h' h, mul_inv_cancel_right]⟩
    simp only [α, Set.indicator_apply, Pi.one_apply]; congr 1; apply propext
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases Int.units_eq_one_or h with rfl | rfl <;> rcases Int.units_eq_one_or h₀ with rfl | rfl <;>
      rcases Int.units_eq_one_or a with rfl | rfl <;>
      rcases Int.units_eq_one_or b with rfl | rfl <;> decide
  refine ⟨⟨SemidirectProduct.inr (-1), SemidirectProduct.inl (-1, 1), by decide⟩,
    hSinv, h1S, hnotCF, hSplit, ?_⟩
  classical
  let eH : ℤˣ ≃* (SemidirectProduct.inr (φ := unitsPairSwapAut)).range :=
    MonoidHom.ofInjective SemidirectProduct.inr_injective
  let eK : ℤˣ × ℤˣ ≃* (SemidirectProduct.inl (φ := unitsPairSwapAut)).range :=
    MonoidHom.ofInjective SemidirectProduct.inl_injective
  let χH (u : Bool) := (unitSignHom u).comp eH.symm.toMonoidHom
  let χK (v : Bool × Bool) := (pairSignHom v).comp eK.symm.toMonoidHom
  let ρH := fun u : Bool ↦ signCharRep (χH u); let ρK := fun v : Bool × Bool ↦ signCharRep (χK v)
  have _ : ∀ u, (ρH u).IsIrreducible := fun _ ↦
    Representation.isIrreducible_of_finrank_eq_one _ finrank_euclideanSpace_fin
  have _ : ∀ v, (ρK v).IsIrreducible := fun _ ↦
    Representation.isIrreducible_of_finrank_eq_one _ finrank_euclideanSpace_fin
  have hindH := signCharRep_pairwise (χ := χH) fun a b h ↦ by
    have hv := DFunLike.congr_fun h (eH (-1)); simp only [χH, MonoidHom.comp_apply,
        MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at hv
    cases a <;> cases b <;> first | rfl | exact absurd hv (by decide)
  have hindK := signCharRep_pairwise (χ := χK) fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
    have hv1 := DFunLike.congr_fun h (eK (-1, 1)); have hv2 := DFunLike.congr_fun h (eK (1, -1))
    simp only [χK, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
      at hv1 hv2
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
      first | rfl | exact absurd hv1 (by decide) | exact absurd hv2 (by decide)
  have hunivU : (Finset.univ : Finset ℤˣ) = {1, -1} := by ext z; simp [Int.units_eq_one_or z]
  have hcardU : Fintype.card ℤˣ = 2 := by rw [Fintype.card, hunivU]; decide
  let eCH : ℤˣ ≃ ConjClasses (SemidirectProduct.inr (φ := unitsPairSwapAut)).range :=
    commConjClassesEquiv.trans eH.conjClassesEquiv
  have hmk (z : ℤˣ) : eCH z = ConjClasses.mk (eH z) := by
    simp only [eCH, Equiv.trans_apply, commConjClassesEquiv_apply, MulEquiv.conjClassesEquiv_mk]
  have hhrep (c) : ConjClasses.mk (eH (eCH.symm c)) = c :=
    (hmk _).symm.trans (eCH.apply_symm_apply c)
  have hcardH : Nat.card Bool =
      Nat.card (ConjClasses (SemidirectProduct.inr (φ := unitsPairSwapAut)).range) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_bool, ← Nat.card_congr eCH,
        Nat.card_eq_fintype_card, hcardU]
  have hcardK : Nat.card (Bool × Bool) =
      Nat.card (ConjClasses (SemidirectProduct.inl (φ := unitsPairSwapAut)).range) := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_bool, ← Nat.card_congr
        (commConjClassesEquiv.trans eK.conjClassesEquiv), Nat.card_eq_fintype_card,
        Fintype.card_prod, hcardU]
  rw [spectrum_adjMatrix_cayley_semidirectProduct unitsPairSwapAut ρH ρK hindH hcardH (fun u ↦
      signCharRep_unitary (χH u)) hindK hcardK (fun v ↦ signCharRep_unitary (χK v)) hhrep hSplit]
  have hα_ite (h a b : ℤˣ) : α (SemidirectProduct.inr h * SemidirectProduct.inl (a, b)) =
      if (h = 1 ∧ (a = -1 ∧ b = 1 ∨ a = 1 ∧ b = -1)) ∨ (h = -1 ∧ a = 1 ∧ b = 1)
        then 1 else 0 := by
    simp only [α, S, Set.indicator_apply, Set.mem_insert_iff, Set.mem_singleton_iff, Pi.one_apply]
    congr 1; rcases Int.units_eq_one_or h with rfl | rfl <;>
      rcases Int.units_eq_one_or a with rfl | rfl <;>
      rcases Int.units_eq_one_or b with rfl | rfl <;> decide
  have heval (u : Bool) (v : Bool × Bool) :
      splitExtEigenvalue SemidirectProduct.inl.range SemidirectProduct.inr.range ρH ρK
          (fun c ↦ eH (eCH.symm c)) α u v =
        (if v.1 then -1 else 1) + (if v.2 then -1 else 1) + (if u then -1 else 1) := by
    rcases v with ⟨v₁, v₂⟩; rw [splitExtEigenvalue_def, ← eCH.sum_comp]
    have hcard1 (h : ℤˣ) : Nat.card {h' : (SemidirectProduct.inr (φ := unitsPairSwapAut)).range //
        ConjClasses.mk h' = eCH h} = 1 := by
      have : Unique {h' : (SemidirectProduct.inr (φ := unitsPairSwapAut)).range // ConjClasses.mk
          h' = eCH h} := ⟨⟨eH h, (hmk h).symm⟩, fun ⟨h', hh'⟩ ↦ Subtype.ext
        (eH.symm.injective (commConjClassesEquiv.injective (by
          simpa only [MulEquiv.conjClassesEquiv_mk, commConjClassesEquiv_apply] using
            congrArg eH.symm.conjClassesEquiv (hh'.trans (hmk h)))))⟩
      exact Nat.card_unique
    have hsumK (h : ℤˣ) : (∑ k : (SemidirectProduct.inl (φ := unitsPairSwapAut)).range, α ((eH h :
        G) * (k : G)) * (ρK (v₁, v₂)).character k) =
        ∑ x : ℤˣ × ℤˣ, α (SemidirectProduct.inr h * SemidirectProduct.inl x) *
          ((pairSignHom (v₁, v₂) x : ℤ) : ℂ) :=
      (eK.toEquiv.sum_comp _).symm.trans (Finset.sum_congr rfl fun x _ ↦ by
        change α (SemidirectProduct.inr h * SemidirectProduct.inl x) * _ = _
        simp [ρK, χK, signCharRep_character])
    simp_rw [eCH.symm_apply_apply, hcard1, Nat.cast_one, one_mul, hsumK, Fintype.sum_prod_type,
        hα_ite, ρH, ρK, χH, χK, signCharRep_character, map_one, Units.val_one, Int.cast_one,
        MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply, unitSignHom,
        pairSignHom, hunivU, Finset.sum_pair (show (1 : ℤˣ) ≠ -1 by decide)]
    cases u <;> cases v₁ <;> cases v₂ <;> simp
  ext μ; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨u, ⟨v₁, v₂⟩, hμ⟩ ↦ ?_, ?_⟩
  · subst hμ; rw [heval]; cases u <;> cases v₁ <;> cases v₂ <;> norm_num
  · rintro (rfl | rfl | rfl | rfl)
    exacts [⟨false, (false, false), by rw [heval]; norm_num⟩,
      ⟨true, (false, false), by rw [heval]; norm_num⟩,
      ⟨false, (true, true), by rw [heval]; norm_num⟩,
      ⟨true, (true, true), by rw [heval]; norm_num⟩]
end Remark32AndWitnesses
end Papers.arxiv_2504_04134
end
