module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Li, Cunguang Cheng, Shiyuan Liu,
   Rencai Lü, Kaiming Zhao, Yueqiang Zhao, "Simple smooth modules over the Lie algebras of
   polynomial vector fields", arXiv:2506.18262, https://arxiv.org/abs/2506.18262, DOI:
   https://doi.org/10.1112/jlms.70543. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18262.Defs

import Mathlib.Algebra.Field.Basic

/-!
# Filtration, Smoothness, and Leading-Term Lemmas on Induced Smooth Modules

This module formalizes the induced-module filtration, height, leading component, length,
smoothness (`instIsSmoothWittModuleInduced`), and Lemmas 4.1–4.3 of Section 4.1 of
`arXiv:2506.18262` (`smooth-module-over-Witt-algebra-1-23.tex`)
under standard Lean axioms:

* Coordinates, grading `F_m`, filtration `F_{≤ m}`, `wittInducedSupport`, `wittInducedHt`,
  `wittInducedTop`, `wittInducedLth`, and smoothness `instIsSmoothWittModuleInduced`.
* **Lemma 4.1**: `lie_mem_wittInducedFilt_of_mem_wittGe` and its
  annihilation corollary `lie_eq_zero_of_mem_wittGe_of_mem_wittInducedFilt`.
* **Lemma 4.2**: `lie_eq_zero_of_minimal_ht`.
* **Lemma 4.3**: `sum_succ_lie_pderiv_eq_zero`, proved for all
  homogeneous smooth `E` with `1 ≤ wittGeZeroHeight K σ E` (`[CharZero K]`).
-/

public section
noncomputable section
namespace Papers.arxiv_2506_18262

open MvPolynomial

private abbrev WittDer (K σ : Type*) [Field K] :=
  Derivation K (MvPolynomial σ K) (MvPolynomial σ K)

private abbrev WittInd (K σ E : Type*) [Field K] [AddCommGroup E] [Module K E]
    [LieRingModule (wittGe K σ 0) E] :=
  LieModule.Induced K (wittGe K σ 0) E

private abbrev wittMon0 {K σ : Type*} [Field K] (γ : σ →₀ ℕ) (j : σ) (h : 1 ≤ γ.degree) :
    wittGe K σ 0 :=
  ⟨derivationMonomial K γ j, derivationMonomial_mem_wittGe K σ (by simp; omega) j⟩

private abbrev wittBrPderivGe0 {K σ : Type*} [Field K] {x : WittDer K σ} {l : ℕ} (hl : 1 ≤ l)
    (hx : x ∈ wittGe K σ (l : ℤ)) (i : σ) : wittGe K σ 0 :=
  ⟨⁅x, pderiv i⁆, wittGe_antitone K σ (by omega : (0 : ℤ) ≤ (l : ℤ) + (-1))
    (lie_mem_wittGe K σ hx (wittPiece_le_wittGe K σ le_rfl (pderiv_mem_wittPiece_neg_one K σ i)))⟩

private abbrev wittBrPderiv0 {K σ : Type*} [Field K] {x : WittDer K σ} {l : ℕ} (hl : 1 ≤ l)
    (hx : x ∈ wittPiece K σ (l : ℤ)) (i : σ) : wittGe K σ 0 :=
  wittBrPderivGe0 hl (wittPiece_le_wittGe K σ le_rfl hx) i

private lemma wittInd_smul_lie {K σ E : Type*} [Field K] [AddCommGroup E] [Module K E]
    [LieRingModule (wittGe K σ 0) E]
    (c : K) (x : WittDer K σ) (w : WittInd K σ E) : ⁅c • x, w⁆ = c • ⁅x, w⁆ :=
  LieModule.smul_lie (R := K) (L := WittDer K σ) (M := WittInd K σ E) c x w

section CoordinatesAndSmoothness

private lemma finsupp_sum_apply_ind {ι α M : Type*} [AddCommMonoid M] (s : Finset ι)
    (g : ι → α →₀ M) (x : α) : (∑ i ∈ s, g i) x = ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private lemma degree_sub_single_one_of_ne_zero {σ : Type*} {β : σ →₀ ℕ} {j : σ} (hj : β j ≠ 0) :
    (β - Finsupp.single j 1).degree + 1 = β.degree := by
  simpa only [← Finsupp.degree_eq_weight_one] using
    Finsupp.weight_sub_single_add (w := fun _ : σ ↦ (1 : ℕ)) hj

private lemma degree_add_single_one {σ : Type*} (γ : σ →₀ ℕ) (i : σ) :
    (γ + Finsupp.single i 1).degree = γ.degree + 1 := by
  classical
  have h := degree_sub_single_one_of_ne_zero (β := γ + Finsupp.single i 1) (j := i) (by simp)
  rw [add_tsub_cancel_right] at h; exact h.symm

private lemma exists_sub_single_one_of_ne_zero {σ : Type*} {α : σ →₀ ℕ} (hα : α ≠ 0) :
    ∃ (i : σ) (_ : α i ≠ 0) (γ : σ →₀ ℕ),
      γ + Finsupp.single i 1 = α ∧ γ.degree + 1 = α.degree := by
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hα
  have hi0 := Finsupp.mem_support_iff.mp hi
  exact ⟨i, hi0, α - Finsupp.single i 1, Finsupp.sub_add_single_one_cancel hi0,
    degree_sub_single_one_of_ne_zero hi0⟩

private lemma sub_single_add_single_eq {σ : Type*} {γ α : σ →₀ ℕ} {z c : σ}
    (hγα : γ + Finsupp.single c 1 = α) (hγz : γ z ≠ 0) :
    (γ - Finsupp.single z 1) + Finsupp.single c 1 = α - Finsupp.single z 1 := by
  classical
  subst hγα; ext j; simp only [Finsupp.add_apply, Finsupp.tsub_apply]
  by_cases hjz : j = z
  · rw [hjz, Finsupp.single_eq_same]; by_cases hzc : z = c
    · rw [hzc] at hγz ⊢; rw [Finsupp.single_eq_same]; omega
    · rw [Finsupp.single_eq_of_ne hzc]; omega
  · rw [Finsupp.single_eq_of_ne hjz]; omega

section Defs

variable (K : Type*) (σ : Type*) (E : Type*) [Field K] [Fintype σ] [AddCommGroup E] [Module K E]
  [LieRingModule (wittGe K σ 0) E] [LieModule K (wittGe K σ 0) E]

/-- Coordinate equivalence `((σ →₀ ℕ) →₀ E) ≃ₗ[K] LieModule.Induced K (wittGe K σ 0) E`. -/
def wittInducedEquiv : ((σ →₀ ℕ) →₀ E) ≃ₗ[K] LieModule.Induced K (wittGe K σ 0) E :=
  LieModule.Induced.finsuppEquiv (wittNegOne K σ) (isCompl_wittNegOne_wittGe_zero K σ)
    (wittNegOneBasis K σ)

theorem wittInducedEquiv_def : wittInducedEquiv K σ E =
    LieModule.Induced.finsuppEquiv (wittNegOne K σ) (isCompl_wittNegOne_wittGe_zero K σ)
      (wittNegOneBasis K σ) := by rfl

/-- Inverse coordinate map `LieModule.Induced K (wittGe K σ 0) E ≃ₗ[K] ((σ →₀ ℕ) →₀ E)`. -/
def wittInducedCoord : LieModule.Induced K (wittGe K σ 0) E ≃ₗ[K] ((σ →₀ ℕ) →₀ E) :=
  (wittInducedEquiv K σ E).symm

theorem wittInducedCoord_def : wittInducedCoord K σ E = (wittInducedEquiv K σ E).symm := by rfl

/-- Degree-`m` graded piece `F_m` of `LieModule.Induced K (wittGe K σ 0) E` (`⊥` for `m < 0`). -/
def wittInducedGrade (m : ℤ) : Submodule K (LieModule.Induced K (wittGe K σ 0) E) :=
  LieModule.Induced.abelianGrade (wittNegOne K σ) (isCompl_wittNegOne_wittGe_zero K σ)
    (wittNegOneBasis K σ) m

theorem wittInducedGrade_def (m : ℤ) : wittInducedGrade K σ E m =
    LieModule.Induced.abelianGrade (wittNegOne K σ) (isCompl_wittNegOne_wittGe_zero K σ)
      (wittNegOneBasis K σ) m := by rfl

/-- Degree-`≤ m` filtration step `F_{≤ m}` (`⊥` for `m < 0`). -/
def wittInducedFilt (m : ℤ) : Submodule K (LieModule.Induced K (wittGe K σ 0) E) :=
  LieModule.Induced.abelianFiltration (wittNegOne K σ) (isCompl_wittNegOne_wittGe_zero K σ)
    (wittNegOneBasis K σ) m

theorem wittInducedFilt_def (m : ℤ) : wittInducedFilt K σ E m =
    LieModule.Induced.abelianFiltration (wittNegOne K σ) (isCompl_wittNegOne_wittGe_zero K σ)
      (wittNegOneBasis K σ) m := by rfl

/-- Support `Supp(w) ⊆ (σ →₀ ℕ)` in `wittInducedCoord` coordinates. -/
def wittInducedSupport (w : LieModule.Induced K (wittGe K σ 0) E) : Finset (σ →₀ ℕ) :=
  (wittInducedCoord K σ E w).support

theorem wittInducedSupport_def (w : LieModule.Induced K (wittGe K σ 0) E) :
    wittInducedSupport K σ E w = (wittInducedCoord K σ E w).support := by rfl

/-- Degree height `ht(w) = max {|α| | w_α ≠ 0}` (`0` if `w = 0`). -/
def wittInducedHt (w : LieModule.Induced K (wittGe K σ 0) E) : ℕ :=
  (wittInducedSupport K σ E w).sup Finsupp.degree

theorem wittInducedHt_def (w : LieModule.Induced K (wittGe K σ 0) E) :
    wittInducedHt K σ E w = (wittInducedSupport K σ E w).sup Finsupp.degree := by rfl

/-- Leading homogeneous component `top(w) = ∑_{|α| = ht(w)} ∂^α w_α`. -/
def wittInducedTop (w : LieModule.Induced K (wittGe K σ 0) E) :
    LieModule.Induced K (wittGe K σ 0) E :=
  ∑ α ∈ (wittInducedSupport K σ E w).filter (fun α ↦ α.degree = wittInducedHt K σ E w),
    wittInducedEquiv K σ E (Finsupp.single α (wittInducedCoord K σ E w α))

theorem wittInducedTop_def (w : LieModule.Induced K (wittGe K σ 0) E) :
    wittInducedTop K σ E w =
      ∑ α ∈ (wittInducedSupport K σ E w).filter (fun α ↦ α.degree = wittInducedHt K σ E w),
        wittInducedEquiv K σ E (Finsupp.single α (wittInducedCoord K σ E w α)) := by rfl

/-- Number `lth(w)` of `α ∈ Supp(w)` attaining `ht(w)`. -/
def wittInducedLth (w : LieModule.Induced K (wittGe K σ 0) E) : ℕ :=
  ((wittInducedSupport K σ E w).filter (fun α ↦ α.degree = wittInducedHt K σ E w)).card

theorem wittInducedLth_def (w : LieModule.Induced K (wittGe K σ 0) E) :
    wittInducedLth K σ E w =
      ((wittInducedSupport K σ E w).filter (fun α ↦ α.degree = wittInducedHt K σ E w)).card := by
  rfl

end Defs

section BasicAPI

variable {K : Type*} {σ : Type*} {E : Type*} [Field K] [Fintype σ] [AddCommGroup E] [Module K E]
  [LieRingModule (wittGe K σ 0) E] [LieModule K (wittGe K σ 0) E]

@[simp] theorem wittInducedCoord_equiv (c : (σ →₀ ℕ) →₀ E) :
    wittInducedCoord K σ E (wittInducedEquiv K σ E c) = c :=
  (wittInducedEquiv K σ E).symm_apply_apply c

@[simp] theorem wittInducedEquiv_coord (w : LieModule.Induced K (wittGe K σ 0) E) :
    wittInducedEquiv K σ E (wittInducedCoord K σ E w) = w :=
  (wittInducedEquiv K σ E).apply_symm_apply w

@[simp] theorem wittInducedEquiv_single_zero (v : E) :
    wittInducedEquiv K σ E (Finsupp.single 0 v) = LieModule.Induced.of K (wittGe K σ 0) E v :=
  LieModule.Induced.finsuppEquiv_single_zero _ _ _ v

@[simp] theorem wittInducedCoord_of (v : E) :
    wittInducedCoord K σ E (LieModule.Induced.of K (wittGe K σ 0) E v) = Finsupp.single 0 v :=
  LieModule.Induced.finsuppEquiv_symm_of _ _ _ v

@[simp] theorem lie_pderiv_wittInducedEquiv_single (i : σ) (α : σ →₀ ℕ) (v : E) :
    ⁅(pderiv i : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)),
        wittInducedEquiv K σ E (Finsupp.single α v)⁆ =
      wittInducedEquiv K σ E (Finsupp.single (α + Finsupp.single i 1) v) := by
  rw [wittInducedEquiv_def, ← LieModule.Induced.lie_finsuppEquiv_single, wittNegOneBasis_apply]

theorem mem_wittInducedGrade_iff {m : ℤ} {w : LieModule.Induced K (wittGe K σ 0) E} :
    w ∈ wittInducedGrade K σ E m ↔
      ∀ α : σ →₀ ℕ, (α.degree : ℤ) ≠ m → wittInducedCoord K σ E w α = 0 := by
  rw [wittInducedGrade_def, wittInducedCoord_def]
  exact LieModule.Induced.mem_abelianGrade_iff _ _ _

theorem mem_wittInducedFilt_iff {m : ℤ} {w : LieModule.Induced K (wittGe K σ 0) E} :
    w ∈ wittInducedFilt K σ E m ↔
      ∀ α : σ →₀ ℕ, m < (α.degree : ℤ) → wittInducedCoord K σ E w α = 0 := by
  rw [wittInducedFilt_def, wittInducedCoord_def]
  exact LieModule.Induced.mem_abelianFiltration_iff _ _ _

theorem wittInducedFilt_of_neg {m : ℤ} (hm : m < 0) : wittInducedFilt K σ E m = ⊥ :=
  LieModule.Induced.abelianFiltration_of_neg _ _ _ hm

theorem wittInducedFilt_mono : Monotone (wittInducedFilt K σ E) :=
  LieModule.Induced.abelianFiltration_mono _ _ _

theorem wittInducedFilt_zero_eq_range_of :
    wittInducedFilt K σ E 0 =
      LinearMap.range (LieModule.Induced.of K (wittGe K σ 0) E).toLinearMap :=
  LieModule.Induced.abelianFiltration_zero_eq_range_of _ _ _

theorem lie_pderiv_mem_wittInducedFilt_add_one (i : σ) (m : ℤ)
    {w : LieModule.Induced K (wittGe K σ 0) E} (hw : w ∈ wittInducedFilt K σ E m) :
    ⁅(pderiv i : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)), w⁆ ∈
      wittInducedFilt K σ E (m + 1) := by
  rw [wittInducedFilt_def] at hw ⊢
  simpa [wittNegOneBasis_apply] using
    LieModule.Induced.lie_basis_mem_abelianFiltration_add_one _ _ _ i m hw

theorem wittInducedEquiv_single_mem_wittInducedFilt {α : σ →₀ ℕ} {m : ℤ}
    (hα : (α.degree : ℤ) ≤ m) (v : E) :
    wittInducedEquiv K σ E (Finsupp.single α v) ∈ wittInducedFilt K σ E m := by
  classical
  rw [mem_wittInducedFilt_iff]; intro β hβ; rw [wittInducedCoord_equiv, Finsupp.single_apply]
  split_ifs with h
  · exact absurd (h ▸ hα) (not_le.mpr hβ)
  · rfl

@[simp] theorem wittInducedHt_zero : wittInducedHt K σ E 0 = 0 := by
  simp [wittInducedHt_def, wittInducedSupport_def]

theorem mem_wittInducedFilt_wittInducedHt (w : LieModule.Induced K (wittGe K σ 0) E) :
    w ∈ wittInducedFilt K σ E (wittInducedHt K σ E w : ℤ) := by
  rw [mem_wittInducedFilt_iff, wittInducedHt_def, wittInducedSupport_def]; intro α hα
  by_contra hne
  have := Finset.le_sup (f := Finsupp.degree) (Finsupp.mem_support_iff.mpr hne); omega

theorem wittInducedTop_mem_wittInducedGrade (w : LieModule.Induced K (wittGe K σ 0) E) :
    wittInducedTop K σ E w ∈ wittInducedGrade K σ E (wittInducedHt K σ E w : ℤ) := by
  classical
  refine Submodule.sum_mem _ fun α hα ↦ ?_; rw [Finset.mem_filter] at hα
  rw [mem_wittInducedGrade_iff]; intro β hβ; rw [wittInducedCoord_equiv, Finsupp.single_apply]
  split_ifs with h
  · exact absurd (h ▸ congrArg Int.ofNat hα.2) hβ
  · rfl

theorem sub_wittInducedTop_mem_wittInducedFilt (w : LieModule.Induced K (wittGe K σ 0) E) :
    w - wittInducedTop K σ E w ∈ wittInducedFilt K σ E ((wittInducedHt K σ E w : ℤ) - 1) := by
  classical
  rw [mem_wittInducedFilt_iff]; intro α hα; rw [map_sub, Finsupp.sub_apply]
  have hcoord : wittInducedCoord K σ E (wittInducedTop K σ E w) α =
      if α ∈ wittInducedSupport K σ E w ∧ α.degree = wittInducedHt K σ E w then
        wittInducedCoord K σ E w α else 0 := by
    rw [wittInducedTop_def, map_sum, finsupp_sum_apply_ind]
    simp only [wittInducedCoord_equiv, Finsupp.single_apply, Finset.sum_ite_eq',
      Finset.mem_filter, wittInducedSupport_def]
  by_cases hmem : α ∈ wittInducedSupport K σ E w
  · have hle : α.degree ≤ wittInducedHt K σ E w := Finset.le_sup (f := Finsupp.degree) hmem
    rw [hcoord, ite_eq_left ⟨hmem, by omega⟩, sub_self]
  · rw [hcoord, ite_eq_right (fun h ↦ hmem h.1), Finsupp.notMem_support_iff.mp hmem, sub_zero]

theorem wittInducedSupport_nonempty {w : LieModule.Induced K (wittGe K σ 0) E} (hw : w ≠ 0) :
    (wittInducedSupport K σ E w).Nonempty := by
  rw [wittInducedSupport_def, Finsupp.support_nonempty_iff]
  exact fun hz ↦ hw ((wittInducedCoord K σ E).injective (by simpa using hz))

theorem wittInducedHt_eq_zero_iff {w : LieModule.Induced K (wittGe K σ 0) E} :
    wittInducedHt K σ E w = 0 ↔
      w ∈ LinearMap.range (LieModule.Induced.of K (wittGe K σ 0) E).toLinearMap := by
  rw [← wittInducedFilt_zero_eq_range_of, mem_wittInducedFilt_iff, wittInducedHt_def,
    wittInducedSupport_def]; refine ⟨fun h α hα ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    have := Finset.le_sup (f := Finsupp.degree) (Finsupp.mem_support_iff.mpr hne); omega
  · rw [Finset.sup_eq_zero]; intro α hα; by_contra hpos
    exact Finsupp.mem_support_iff.mp hα (h α (by omega))

theorem wittInducedLth_pos_of_ne_zero {w : LieModule.Induced K (wittGe K σ 0) E} (hw : w ≠ 0) :
    0 < wittInducedLth K σ E w := by
  obtain ⟨α, hα, hmax⟩ := (wittInducedSupport K σ E w).exists_mem_eq_sup
    (wittInducedSupport_nonempty hw) Finsupp.degree
  rw [wittInducedLth_def, Finset.card_pos]; exact ⟨α, Finset.mem_filter.mpr ⟨hα, hmax.symm⟩⟩

theorem wittInduced_eq_sum_support (w : LieModule.Induced K (wittGe K σ 0) E) :
    w = ∑ α ∈ wittInducedSupport K σ E w,
      wittInducedEquiv K σ E (Finsupp.single α (wittInducedCoord K σ E w α)) := by
  classical
  conv_lhs => rw [← wittInducedEquiv_coord w, ← (wittInducedCoord K σ E w).sum_single,
    Finsupp.sum, map_sum]
  rfl

theorem wittInduced_eq_top_add_sum (w : LieModule.Induced K (wittGe K σ 0) E) :
    w = wittInducedTop K σ E w +
      ∑ α ∈ (wittInducedSupport K σ E w).filter (fun α ↦ α.degree ≠ wittInducedHt K σ E w),
        wittInducedEquiv K σ E (Finsupp.single α (wittInducedCoord K σ E w α)) := by
  classical
  conv_lhs => rw [wittInduced_eq_sum_support w]
  rw [wittInducedTop_def, ← Finset.sum_filter_add_sum_filter_not
    (wittInducedSupport K σ E w) (fun α ↦ α.degree = wittInducedHt K σ E w)]

private lemma sum_ne_ht_mem_wittInducedFilt (w : WittInd K σ E) :
    ∑ β ∈ (wittInducedSupport K σ E w).filter (fun β ↦ β.degree ≠ wittInducedHt K σ E w),
      wittInducedEquiv K σ E (Finsupp.single β (wittInducedCoord K σ E w β)) ∈
      wittInducedFilt K σ E ((wittInducedHt K σ E w - 1 : ℕ) : ℤ) := by
  refine Submodule.sum_mem _ fun β hβ ↦ ?_; rw [Finset.mem_filter] at hβ
  have hle : β.degree ≤ wittInducedHt K σ E w := Finset.le_sup (f := Finsupp.degree) hβ.1
  exact wittInducedEquiv_single_mem_wittInducedFilt (by omega) _

end BasicAPI

section Smoothness

private lemma wittInduced_single_smooth {K σ E : Type*} [Field K] [Fintype σ]
    [AddCommGroup E] [Module K E] [LieRingModule (wittGe K σ 0) E] [LieModule K (wittGe K σ 0) E]
    [IsSmoothWittGeZeroModule K σ E] (d : ℕ) :
    ∀ (α : σ →₀ ℕ), α.degree = d → ∀ v : E, ∃ N : ℕ, ∀ x ∈ wittGe K σ (N : ℤ),
      ⁅x, wittInducedEquiv K σ E (Finsupp.single α v)⁆ = 0 := by
  classical
  induction d with
  | zero =>
    intro α hα v; rw [(Finsupp.degree_eq_zero_iff α).mp hα]
    obtain ⟨N, hN⟩ := IsSmoothWittGeZeroModule.exists_wittGeIdeal_lie_eq_zero (R := K) (σ := σ) v
    refine ⟨N, fun x hx ↦ ?_⟩; rw [wittInducedEquiv_single_zero]
    let xB : wittGe K σ 0 := ⟨x, wittGe_antitone K σ (Int.natCast_nonneg N) hx⟩
    change ⁅(xB : WittDer K σ), LieModule.Induced.of K (wittGe K σ 0) E v⁆ = 0
    rw [LieModule.Induced.lie_of, hN xB hx, map_zero]
  | succ d ih =>
    intro α hα v; obtain ⟨i, _, γ, hγα, hγdeg⟩ :=
      exists_sub_single_one_of_ne_zero (fun h : α = 0 ↦ by subst h; simp at hα)
    obtain ⟨N₀, hN₀⟩ := ih γ (by omega) v; refine ⟨N₀ + 1, fun x hx ↦ ?_⟩
    rw [← hγα, ← lie_pderiv_wittInducedEquiv_single, leibniz_lie]
    have hbr : ⁅x, (pderiv i : WittDer K σ)⁆ ∈ wittGe K σ (N₀ : ℤ) := by
      have h := lie_mem_wittGe K σ hx
        (wittPiece_le_wittGe K σ le_rfl (pderiv_mem_wittPiece_neg_one K σ i))
      rwa [show ((N₀ + 1 : ℕ) : ℤ) + (-1) = (N₀ : ℤ) by omega] at h
    rw [hN₀ x (wittGe_antitone K σ (by omega) hx), lie_zero, hN₀ _ hbr, zero_add]

/-- For finite `σ`, the induced `W_σ(K)`-module from any smooth `𝔤_{≥ 0}`-module `E` is smooth. -/
instance instIsSmoothWittModuleInduced {K : Type*} {σ : Type*} {E : Type*} [Field K] [Finite σ]
    [AddCommGroup E] [Module K E] [LieRingModule (wittGe K σ 0) E] [LieModule K (wittGe K σ 0) E]
    [IsSmoothWittGeZeroModule K σ E] :
    IsSmoothWittModule K σ (LieModule.Induced K (wittGe K σ 0) E) := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  rw [isSmoothWittModule_iff_wittGe]; intro w
  let s := wittInducedSupport K σ E w
  choose Nfam hNfam using fun (α : {β // β ∈ s}) ↦
    wittInduced_single_smooth (K := K) (E := E) α.1.degree α.1 rfl (wittInducedCoord K σ E w α.1)
  refine ⟨s.attach.sup Nfam, fun x hx ↦ ?_⟩; rw [wittInduced_eq_sum_support w, lie_sum]
  refine Finset.sum_eq_zero fun α hα ↦ hNfam ⟨α, hα⟩ x (wittGe_antitone K σ ?_ hx)
  exact_mod_cast Finset.le_sup (f := Nfam) (Finset.mem_attach s ⟨α, hα⟩)

end Smoothness

end CoordinatesAndSmoothness

section FiltrationAction

variable {K : Type*} {σ : Type*} {E : Type*} [Field K] [Fintype σ] [AddCommGroup E] [Module K E]
  [LieRingModule (wittGe K σ 0) E] [LieModule K (wittGe K σ 0) E]

private lemma lie_wittNegOne_mem_wittInducedFilt_add_one {a : WittDer K σ} (ha : a ∈ wittNegOne K σ)
    {m : ℤ} {w : WittInd K σ E} (hw : w ∈ wittInducedFilt K σ E m) :
    ⁅a, w⁆ ∈ wittInducedFilt K σ E (m + 1) := by
  have ha_eq : (a : WittDer K σ) =
      ∑ j : σ, ((wittNegOneBasis K σ).repr ⟨a, ha⟩ j) • (pderiv j : WittDer K σ) := by
    simpa [wittNegOneBasis_apply] using
      congrArg (wittNegOne K σ).subtype ((wittNegOneBasis K σ).sum_repr ⟨a, ha⟩).symm
  rw [ha_eq, sum_lie]; refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [wittInd_smul_lie]
  exact Submodule.smul_mem _ _ (lie_pderiv_mem_wittInducedFilt_add_one j m hw)

omit [Fintype σ] in
/-- Action of `wittGe K σ j` (`ℓ_E ≤ j`) vanishes on `Induced.of` when `E` is homogeneous smooth. -/
theorem lie_of_eq_zero_of_ge_wittGeZeroHeight [IsSmoothWittGeZeroModule K σ E] [Nontrivial E]
    (hhom : IsHomogeneousSmoothModule K σ E) {j : ℕ} (hj : wittGeZeroHeight K σ E ≤ j)
    {x : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} (hx : x ∈ wittGe K σ (j : ℤ))
    (v : E) :
    ⁅x, LieModule.Induced.of K (wittGe K σ 0) E v⁆ = 0 := by
  have hx0 : x ∈ wittGe K σ 0 := wittGe_antitone K σ (Int.natCast_nonneg j) hx
  have hv : v ∈ wittGeZeroAnnSubmodule K σ E (wittGeZeroHeight K σ E) := by
    rw [(isHomogeneousSmoothModule_iff K σ E).mp hhom]; trivial
  change ⁅((⟨x, hx0⟩ : wittGe K σ 0) : WittDer K σ), LieModule.Induced.of K (wittGe K σ 0) E v⁆ = 0
  rw [LieModule.Induced.lie_of,
    (mem_wittGeZeroAnnSubmodule_iff K σ E).mp hv ⟨x, hx0⟩ (wittGe_antitone K σ (by omega) hx),
    map_zero]

private lemma lie_mem_wittInducedFilt_of_mem_wittGe_zero :
    ∀ (r : ℕ) (x : WittDer K σ), x ∈ wittGe K σ 0 →
      ∀ w ∈ wittInducedFilt K σ E (r : ℤ), ⁅x, w⁆ ∈ wittInducedFilt K σ E (r : ℤ) := by
  classical
  intro r; induction r with
  | zero =>
    intro x hx w hw; rw [Nat.cast_zero, wittInducedFilt_zero_eq_range_of] at hw ⊢
    obtain ⟨v, rfl⟩ := hw
    exact ⟨⁅(⟨x, hx⟩ : wittGe K σ 0), v⁆, (LieModule.Induced.lie_of _ _ _ ⟨x, hx⟩ v).symm⟩
  | succ r ih =>
    intro x hx w hw; rw [wittInducedFilt_def, LieModule.Induced.abelianFiltration_eq_span] at hw
    induction hw using Submodule.span_induction generalizing x with
    | mem _ hgen =>
      obtain ⟨α, v, hdeg, rfl⟩ := hgen
      change ⁅x, wittInducedEquiv K σ E (Finsupp.single α v)⁆ ∈ wittInducedFilt K σ E (r + 1 : ℤ)
      by_cases hα0 : α = 0
      · subst hα0; rw [wittInducedEquiv_single_zero]
        refine wittInducedFilt_mono (by omega)
          (ih x hx _ (wittInducedFilt_mono (Int.natCast_nonneg r) ?_))
        rw [wittInducedFilt_zero_eq_range_of]; exact ⟨v, rfl⟩
      · obtain ⟨i, _, γ, hγα, hγdeg⟩ := exists_sub_single_one_of_ne_zero hα0
        have hγmem := wittInducedEquiv_single_mem_wittInducedFilt (K := K) (E := E)
          (α := γ) (m := r) (by omega) v
        rw [← hγα, ← lie_pderiv_wittInducedEquiv_single, leibniz_lie]
        have h1 := lie_pderiv_mem_wittInducedFilt_add_one i (r : ℤ) (ih x hx _ hγmem)
        have hsplit : ⁅x, (pderiv i : WittDer K σ)⁆ ∈
            (wittNegOne K σ : Submodule K _) ⊔ (wittGe K σ 0 : Submodule K _) := by
          rw [(isCompl_wittNegOne_wittGe_zero K σ).codisjoint.eq_top]; trivial
        obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hsplit
        have h2 : ⁅⁅x, (pderiv i : WittDer K σ)⁆, wittInducedEquiv K σ E (Finsupp.single γ v)⁆ ∈
            wittInducedFilt K σ E ((r : ℤ) + 1) := by
          rw [← hab, add_lie]
          exact add_mem (lie_wittNegOne_mem_wittInducedFilt_add_one ha hγmem)
            (wittInducedFilt_mono (by omega) (ih b hb _ hγmem))
        simpa [Nat.cast_add, Nat.cast_one] using add_mem h2 h1
    | zero => rw [lie_zero]; exact zero_mem _
    | add _ _ _ _ h₁ h₂ => rw [lie_add]; exact add_mem (h₁ x hx) (h₂ x hx)
    | smul c _ _ h₁ => rw [lie_smul]; exact Submodule.smul_mem _ c (h₁ x hx)

/-- **Lemma 4.1**: for a homogeneous smooth `𝔤_{≥ 0}`-module `E` with
`ℓ_E ≥ 1` and `k ≥ ℓ_E - 1`, `wittGe K σ k` maps `F_{≤ r}` into `F_{≤ r - k + ℓ_E - 1}`. -/
theorem lie_mem_wittInducedFilt_of_mem_wittGe [IsSmoothWittGeZeroModule K σ E] [Nontrivial E]
    (hhom : IsHomogeneousSmoothModule K σ E) (hl : 1 ≤ wittGeZeroHeight K σ E)
    (r k : ℕ) (hk : wittGeZeroHeight K σ E - 1 ≤ k) :
    ∀ x ∈ wittGe K σ (k : ℤ), ∀ w ∈ wittInducedFilt K σ E (r : ℤ),
      ⁅x, w⁆ ∈ wittInducedFilt K σ E ((r : ℤ) - k + wittGeZeroHeight K σ E - 1) := by
  classical
  induction r generalizing k with
  | zero =>
    intro x hx w hw
    rw [Nat.cast_zero, wittInducedFilt_zero_eq_range_of] at hw; obtain ⟨v, rfl⟩ := hw
    by_cases hkl : k = wittGeZeroHeight K σ E - 1
    · have h0 := lie_mem_wittInducedFilt_of_mem_wittGe_zero 0 x
        (wittGe_antitone K σ (Int.natCast_nonneg k) hx) (LieModule.Induced.of K (wittGe K σ 0) E v)
        (by rw [Nat.cast_zero, wittInducedFilt_zero_eq_range_of]; exact ⟨v, rfl⟩)
      rwa [Nat.cast_zero, show (0 : ℤ) - k + wittGeZeroHeight K σ E - 1 = 0 by omega]
    · change ⁅x, LieModule.Induced.of K (wittGe K σ 0) E v⁆ ∈ _
      rw [lie_of_eq_zero_of_ge_wittGeZeroHeight hhom (j := k) (by omega) hx v]; exact zero_mem _
  | succ r ihr =>
    intro x hx w hw
    by_cases hkl : k = wittGeZeroHeight K σ E - 1
    · have h0 := lie_mem_wittInducedFilt_of_mem_wittGe_zero (r + 1) x
        (wittGe_antitone K σ (Int.natCast_nonneg k) hx) w hw
      rwa [show ((r + 1 : ℕ) : ℤ) - k + wittGeZeroHeight K σ E - 1 = (r + 1 : ℕ) by omega]
    · rw [wittInducedFilt_def, LieModule.Induced.abelianFiltration_eq_span] at hw
      induction hw using Submodule.span_induction with
      | mem _ hgen =>
        obtain ⟨α, v, hdeg, rfl⟩ := hgen
        change ⁅x, wittInducedEquiv K σ E (Finsupp.single α v)⁆ ∈ _
        by_cases hα0 : α = 0
        · subst hα0; rw [wittInducedEquiv_single_zero,
            lie_of_eq_zero_of_ge_wittGeZeroHeight hhom (j := k) (by omega) hx v]; exact zero_mem _
        · obtain ⟨i, _, γ, hγα, hγdeg⟩ := exists_sub_single_one_of_ne_zero hα0
          have hγmem := wittInducedEquiv_single_mem_wittInducedFilt (K := K) (E := E)
            (α := γ) (m := r) (by omega) v
          rw [← hγα, ← lie_pderiv_wittInducedEquiv_single, leibniz_lie]
          have h1 := lie_pderiv_mem_wittInducedFilt_add_one i _ (ihr k hk x hx _ hγmem)
          rw [show ((r : ℤ) - k + wittGeZeroHeight K σ E - 1) + 1 =
            ((r + 1 : ℕ) : ℤ) - k + wittGeZeroHeight K σ E - 1 by omega] at h1
          have hbr_mem : ⁅x, (pderiv i : WittDer K σ)⁆ ∈ wittGe K σ ((k - 1 : ℕ) : ℤ) := by
            have h := lie_mem_wittGe K σ hx
              (wittPiece_le_wittGe K σ le_rfl (pderiv_mem_wittPiece_neg_one K σ i))
            rwa [show (k : ℤ) + (-1) = ((k - 1 : ℕ) : ℤ) by omega] at h
          have h2 := ihr (k - 1) (by omega) _ hbr_mem _ hγmem
          rw [show (r : ℤ) - ((k - 1 : ℕ) : ℤ) + wittGeZeroHeight K σ E - 1 =
            ((r + 1 : ℕ) : ℤ) - k + wittGeZeroHeight K σ E - 1 by omega] at h2
          exact add_mem h2 h1
      | zero => rw [lie_zero]; exact zero_mem _
      | add _ _ _ _ h₁ h₂ => rw [lie_add]; exact add_mem h₁ h₂
      | smul c _ _ h₁ => rw [lie_smul]; exact Submodule.smul_mem _ c h₁

/-- Annihilation corollary of Lemma 4.1: when `r + ℓ_E - 1 < k`, `wittGe K σ k` kills `F_{≤ r}`. -/
theorem lie_eq_zero_of_mem_wittGe_of_mem_wittInducedFilt [IsSmoothWittGeZeroModule K σ E]
    [Nontrivial E] (hhom : IsHomogeneousSmoothModule K σ E) (hl : 1 ≤ wittGeZeroHeight K σ E)
    {r k : ℕ} (hrk : r + wittGeZeroHeight K σ E - 1 < k)
    {x : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} (hx : x ∈ wittGe K σ (k : ℤ))
    {w : LieModule.Induced K (wittGe K σ 0) E} (hw : w ∈ wittInducedFilt K σ E (r : ℤ)) :
    ⁅x, w⁆ = 0 := by
  have hmem := lie_mem_wittInducedFilt_of_mem_wittGe hhom hl r k (by omega) x hx w hw
  rwa [wittInducedFilt_of_neg (by omega), Submodule.mem_bot] at hmem

end FiltrationAction

section CommutatorExpansions

variable {K : Type*} {σ : Type*} {E : Type*} [Field K] [Fintype σ] [AddCommGroup E] [Module K E]
  [LieRingModule (wittGe K σ 0) E] [LieModule K (wittGe K σ 0) E]

/-- Commutator modulo `F_{≤ m - 1}` for `y ∈ wittGe K σ 1` on a degree-`m` basis vector. -/
theorem lie_wittInducedEquiv_single_sub_mem_of_mem_wittGe_one
    {y : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} (hy : y ∈ wittGe K σ 1) :
    ∀ (m : ℕ) (α : σ →₀ ℕ), α.degree = m → ∀ v : E,
      ⁅y, wittInducedEquiv K σ E (Finsupp.single α v)⁆ -
          wittInducedEquiv K σ E
            (Finsupp.single α ⁅(⟨y, wittGe_antitone K σ zero_le_one hy⟩ : wittGe K σ 0), v⁆) ∈
        wittInducedFilt K σ E ((m : ℤ) - 1) := by
  classical
  let yB : wittGe K σ 0 := ⟨y, wittGe_antitone K σ zero_le_one hy⟩
  intro m; induction m with
  | zero =>
    intro α hα v; rw [(Finsupp.degree_eq_zero_iff α).mp hα,
      wittInducedEquiv_single_zero, wittInducedEquiv_single_zero]
    change ⁅(yB : WittDer K σ), LieModule.Induced.of K (wittGe K σ 0) E v⁆ -
      LieModule.Induced.of K (wittGe K σ 0) E ⁅yB, v⁆ ∈ _
    rw [LieModule.Induced.lie_of, sub_self]; exact zero_mem _
  | succ m ih =>
    intro α hα v; obtain ⟨i, _, γ, hγα, hγdeg⟩ :=
      exists_sub_single_one_of_ne_zero (fun h : α = 0 ↦ by subst h; simp at hα)
    have h1 := lie_pderiv_mem_wittInducedFilt_add_one i ((m : ℤ) - 1) (ih γ (by omega) v)
    rw [lie_sub, show ((m : ℤ) - 1) + 1 = ((m + 1 : ℕ) : ℤ) - 1 by omega] at h1
    have hbr_mem : ⁅y, (pderiv i : WittDer K σ)⁆ ∈ wittGe K σ 0 := by
      simpa only [add_neg_cancel] using lie_mem_wittGe K σ hy
        (wittPiece_le_wittGe K σ le_rfl (pderiv_mem_wittPiece_neg_one K σ i))
    have h2 := lie_mem_wittInducedFilt_of_mem_wittGe_zero m _ hbr_mem _
      (wittInducedEquiv_single_mem_wittInducedFilt (by omega : (γ.degree : ℤ) ≤ m) v)
    rw [show (m : ℤ) = ((m + 1 : ℕ) : ℤ) - 1 by omega] at h2
    rw [show ⁅y, wittInducedEquiv K σ E (Finsupp.single α v)⁆ -
        wittInducedEquiv K σ E (Finsupp.single α ⁅yB, v⁆) =
        (⁅(pderiv i : WittDer K σ), ⁅y, wittInducedEquiv K σ E (Finsupp.single γ v)⁆⁆ -
          ⁅(pderiv i : WittDer K σ), wittInducedEquiv K σ E (Finsupp.single γ ⁅yB, v⁆)⁆) +
        ⁅⁅y, (pderiv i : WittDer K σ)⁆, wittInducedEquiv K σ E (Finsupp.single γ v)⁆ by
      rw [← hγα, ← lie_pderiv_wittInducedEquiv_single, ← lie_pderiv_wittInducedEquiv_single,
        leibniz_lie]; abel]
    exact add_mem h1 h2

private lemma lie_wittInducedEquiv_single_sub_sum_mem_of_two_le
    [IsSmoothWittGeZeroModule K σ E] [Nontrivial E]
    (hhom : IsHomogeneousSmoothModule K σ E) (hl2 : 2 ≤ wittGeZeroHeight K σ E)
    {x : WittDer K σ} (hx : x ∈ wittGe K σ (wittGeZeroHeight K σ E : ℤ)) :
    ∀ (m : ℕ) (α : σ →₀ ℕ), α.degree = m → ∀ v : E,
      ⁅x, wittInducedEquiv K σ E (Finsupp.single α v)⁆ -
          ∑ i : σ, (α i : K) • wittInducedEquiv K σ E
            (Finsupp.single (α - Finsupp.single i 1)
              ⁅wittBrPderivGe0 (le_trans (by decide) hl2) hx i, v⁆) ∈
        wittInducedFilt K σ E ((m : ℤ) - 2) := by
  classical
  let br : σ → wittGe K σ 0 := wittBrPderivGe0 (le_trans (by decide) hl2) hx
  have hbr1 : ∀ i : σ, (br i : WittDer K σ) ∈ wittGe K σ 1 :=
    fun i ↦ wittGe_antitone K σ (by omega : (1 : ℤ) ≤ (wittGeZeroHeight K σ E : ℤ) + (-1))
      (lie_mem_wittGe K σ hx (wittPiece_le_wittGe K σ le_rfl (pderiv_mem_wittPiece_neg_one K σ i)))
  intro m; induction m with
  | zero =>
    intro α hα v; rw [(Finsupp.degree_eq_zero_iff α).mp hα,
      wittInducedEquiv_single_zero, lie_of_eq_zero_of_ge_wittGeZeroHeight hhom le_rfl hx v]; simp
  | succ m ih =>
    intro α hα v; obtain ⟨j, _, γ, hγα, hγdeg⟩ :=
      exists_sub_single_one_of_ne_zero (fun h : α = 0 ↦ by subst h; simp at hα)
    have hih := lie_pderiv_mem_wittInducedFilt_add_one j ((m : ℤ) - 2) (ih γ (by omega) v)
    rw [lie_sub, lie_sum, show ((m : ℤ) - 2) + 1 = ((m + 1 : ℕ) : ℤ) - 2 by omega] at hih
    have hpart1 : ∑ i : σ, ⁅(pderiv j : WittDer K σ),
          (γ i : K) • wittInducedEquiv K σ E (Finsupp.single (γ - Finsupp.single i 1) ⁅br i, v⁆)⁆ =
        ∑ i : σ, (γ i : K) • wittInducedEquiv K σ E
          (Finsupp.single (α - Finsupp.single i 1) ⁅br i, v⁆) :=
      Finset.sum_congr rfl fun i _ ↦ by
        by_cases hγi : γ i = 0
        · simp [hγi]
        · rw [lie_smul, lie_pderiv_wittInducedEquiv_single, sub_single_add_single_eq hγα hγi]
    rw [hpart1] at hih
    have hpart2 : ⁅(br j : WittDer K σ), wittInducedEquiv K σ E (Finsupp.single γ v)⁆ -
        wittInducedEquiv K σ E (Finsupp.single (α - Finsupp.single j 1) ⁅br j, v⁆) ∈
        wittInducedFilt K σ E (((m + 1 : ℕ) : ℤ) - 2) := by
      have h := lie_wittInducedEquiv_single_sub_mem_of_mem_wittGe_one (hbr1 j) m γ (by omega) v
      have heq : (⟨(br j : WittDer K σ), wittGe_antitone K σ zero_le_one (hbr1 j)⟩ :
        wittGe K σ 0) = br j := Subtype.ext rfl
      rw [heq, show (m : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) - 2 by omega] at h
      rwa [← show γ = α - Finsupp.single j 1 by rw [← hγα, add_tsub_cancel_right]]
    have hsum_eq :
        (∑ i : σ, (γ i : K) • wittInducedEquiv K σ E
            (Finsupp.single (α - Finsupp.single i 1) ⁅br i, v⁆)) +
          wittInducedEquiv K σ E (Finsupp.single (α - Finsupp.single j 1) ⁅br j, v⁆) =
        ∑ i : σ, (α i : K) • wittInducedEquiv K σ E
          (Finsupp.single (α - Finsupp.single i 1) ⁅br i, v⁆) := by
      have hsplit : ∀ i : σ, (α i : K) = (γ i : K) + if j = i then (1 : K) else 0 := fun i ↦ by
        rw [← hγα, Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> simp
      simp_rw [hsplit, add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hadd := add_mem hih hpart2
    have hcomb : ∀ (a s₁ b y s₂ : WittInd K σ E), s₁ + y = s₂ → (a - s₁) + (b - y) = b + a - s₂ :=
      fun _ _ _ _ _ hs ↦ by rw [← hs]; abel
    rw [hcomb _ _ _ _ _ hsum_eq, ← show ⁅x, wittInducedEquiv K σ E (Finsupp.single α v)⁆ =
        ⁅(br j : WittDer K σ), wittInducedEquiv K σ E (Finsupp.single γ v)⁆ +
        ⁅(pderiv j : WittDer K σ), ⁅x, wittInducedEquiv K σ E (Finsupp.single γ v)⁆⁆ by
      rw [← hγα, ← lie_pderiv_wittInducedEquiv_single, leibniz_lie]] at hadd
    exact hadd

end CommutatorExpansions

section HeightOneAnalysis

variable {K : Type*} {σ : Type*} {E : Type*} [Field K] [Fintype σ] [AddCommGroup E] [Module K E]
  [LieRingModule (wittGe K σ 0) E] [LieModule K (wittGe K σ 0) E]

omit [Fintype σ] in
private lemma lie_of_eq_zero_of_wittGeZeroHeight_eq_one [IsSmoothWittGeZeroModule K σ E]
    [Nontrivial E] (hhom : IsHomogeneousSmoothModule K σ E) (hl : wittGeZeroHeight K σ E = 1)
    {y : WittDer K σ} (hy : y ∈ wittGe K σ 1) (u : E) :
    ⁅y, LieModule.Induced.of K (wittGe K σ 0) E u⁆ = 0 :=
  lie_of_eq_zero_of_ge_wittGeZeroHeight hhom (by rw [hl]) hy u

private lemma lie_derivationMonomial_single_apply_eq_zero [IsSmoothWittGeZeroModule K σ E]
    [Nontrivial E] (hhom : IsHomogeneousSmoothModule K σ E) (hl : wittGeZeroHeight K σ E = 1)
    (a : σ) {n : ℕ} (hn : 2 ≤ n) :
    ∀ (d : ℕ) (β : σ →₀ ℕ), β.degree = d → β a = 0 → ∀ u : E,
      ⁅derivationMonomial K (Finsupp.single a n) a,
        wittInducedEquiv K σ E (Finsupp.single β u)⁆ = 0 := by
  classical
  let x := derivationMonomial K (Finsupp.single a n) a
  intro d; induction d with
  | zero =>
    intro β hβ _ u; rw [(Finsupp.degree_eq_zero_iff β).mp hβ, wittInducedEquiv_single_zero]
    exact lie_of_eq_zero_of_wittGeZeroHeight_eq_one hhom hl
      (derivationMonomial_mem_wittGe K σ (by simp; omega) a) u
  | succ d ih =>
    intro β hβ hβa u; obtain ⟨b, hb0, γ, hγβ, hγdeg⟩ :=
      exists_sub_single_one_of_ne_zero (fun h : β = 0 ↦ by subst h; simp at hβ)
    have hba : b ≠ a := fun h ↦ by subst h; exact hb0 hβa
    have hbr_b : ⁅x, (pderiv b : WittDer K σ)⁆ = 0 := by
      rw [← derivationMonomial_zero_eq_pderiv, derivationMonomial_lie]; simp [hba.symm]
    have hγa : γ a = 0 := by
      have := congrArg (fun f : σ →₀ ℕ ↦ f a) hγβ
      rwa [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right hba, add_zero, hβa] at this
    rw [← hγβ, ← lie_pderiv_wittInducedEquiv_single, leibniz_lie,
      ih γ (by omega) hγa u, hbr_b, lie_zero, zero_lie, add_zero]

private lemma lie_derivationMonomial_single_single (a b : σ) :
    ∀ (d : ℕ) (β : σ →₀ ℕ), β.degree = d → ∀ u : E,
      ⁅derivationMonomial K (Finsupp.single a 1) b,
          wittInducedEquiv K σ E (Finsupp.single β u)⁆ =
        wittInducedEquiv K σ E (Finsupp.single β
          ⁅wittMon0 (K := K) (Finsupp.single a 1) b (by simp), u⁆) -
          (β a : K) • wittInducedEquiv K σ E
            (Finsupp.single (β - Finsupp.single a 1 + Finsupp.single b 1) u) := by
  classical
  let habB := wittMon0 (K := K) (Finsupp.single a 1) b (by simp)
  intro d; induction d with
  | zero =>
    intro β hβ u; rw [(Finsupp.degree_eq_zero_iff β).mp hβ]
    simp only [wittInducedEquiv_single_zero, Finsupp.zero_apply, Nat.cast_zero, zero_smul, sub_zero]
    exact LieModule.Induced.lie_of K (wittGe K σ 0) E habB u
  | succ d ih =>
    intro β hβ u; obtain ⟨c, _, δ, hδβ, hδdeg⟩ :=
      exists_sub_single_one_of_ne_zero (fun h : β = 0 ↦ by subst h; simp at hβ)
    rw [← hδβ, ← lie_pderiv_wittInducedEquiv_single, leibniz_lie, ih δ (by omega) u, lie_sub,
      lie_smul, lie_pderiv_wittInducedEquiv_single, lie_pderiv_wittInducedEquiv_single, hδβ]
    have hbr_c : ⁅(habB : WittDer K σ), (pderiv c : WittDer K σ)⁆ =
        if c = a then -(pderiv b : WittDer K σ) else 0 := by
      dsimp only [habB, wittMon0]; rw [← derivationMonomial_zero_eq_pderiv, derivationMonomial_lie]
      by_cases hca : c = a
      · subst hca; simp [derivationMonomial_zero_eq_pderiv]
      · simp [hca]
    rw [hbr_c]; by_cases hca : c = a
    · subst hca
      have hβa : (β c : K) = (δ c : K) + 1 := by
        rw [← hδβ, Finsupp.add_apply, Finsupp.single_eq_same]; push_cast; ring
      rw [ite_eq_left rfl, neg_lie, lie_pderiv_wittInducedEquiv_single]
      have hsub2 : δ + Finsupp.single b 1 = β - Finsupp.single c 1 + Finsupp.single b 1 := by
        rw [← hδβ, add_tsub_cancel_right]
      by_cases hδc : δ c = 0
      · simp only [hδc, Nat.cast_zero, zero_smul, sub_zero, hsub2, hβa, zero_add, one_smul]; abel
      · have hsub1 : (δ - Finsupp.single c 1 + Finsupp.single b 1) + Finsupp.single c 1 =
            β - Finsupp.single c 1 + Finsupp.single b 1 := by
          rw [add_right_comm, Finsupp.sub_add_single_one_cancel hδc, hsub2]
        rw [hsub1, hsub2, hβa, add_smul, one_smul]; abel
    · rw [ite_eq_right hca, zero_lie, zero_add]
      have hδa : δ a = β a := by
        have := congrArg (fun f : σ →₀ ℕ ↦ f a) hδβ
        rwa [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right hca, add_zero] at this
      by_cases hδa0 : δ a = 0
      · simp [hδa0, hδa.symm.trans hδa0]
      · rw [hδa, add_right_comm, sub_single_add_single_eq hδβ hδa0]

private lemma lie_derivationMonomial_sq_self_single [IsSmoothWittGeZeroModule K σ E] [Nontrivial E]
    (hhom : IsHomogeneousSmoothModule K σ E) (hl : wittGeZeroHeight K σ E = 1) (a : σ) :
    ∀ (k : ℕ) (α : σ →₀ ℕ), α a = k → ∀ v : E,
      ⁅derivationMonomial K (Finsupp.single a 2) a,
          wittInducedEquiv K σ E (Finsupp.single α v)⁆ =
        (α a : K) • wittInducedEquiv K σ E (Finsupp.single (α - Finsupp.single a 1)
          (((α a - 1 : ℤ) : K) • v -
            (2 : K) • ⁅wittMon0 (K := K) (Finsupp.single a 1) a (by simp), v⁆)) := by
  classical
  let haa := wittMon0 (K := K) (Finsupp.single a 1) a (by simp)
  let x := derivationMonomial K (Finsupp.single a 2) a
  have hbr_a : ⁅x, (pderiv a : WittDer K σ)⁆ = (-2 : K) • (haa : WittDer K σ) := by
    rw [← derivationMonomial_zero_eq_pderiv, derivationMonomial_lie,
      neg_smul (2 : K) (haa : WittDer K σ)]
    have hsub : Finsupp.single a 2 - Finsupp.single a 1 = Finsupp.single a 1 := by
      ext j; by_cases hj : j = a <;> simp [hj]
    simp [hsub, haa]
  intro k; induction k with
  | zero =>
    intro α hα v; rw [hα, Nat.cast_zero, zero_smul]
    exact lie_derivationMonomial_single_apply_eq_zero hhom hl a le_rfl α.degree α rfl hα v
  | succ k ih =>
    intro α hα v; let γ : σ →₀ ℕ := α - Finsupp.single a 1
    have hγα : γ + Finsupp.single a 1 = α := Finsupp.sub_add_single_one_cancel (by omega)
    have hγa : γ a = k := by have h := congrArg (fun f : σ →₀ ℕ ↦ f a) hγα; simp at h; omega
    rcases k with _ | k
    · rw [← hγα, ← lie_pderiv_wittInducedEquiv_single, leibniz_lie, hbr_a, wittInd_smul_lie,
        lie_derivationMonomial_single_single a a γ.degree γ rfl v, ih γ hγa v]
      simp [hγa, ← map_smul, Finsupp.smul_single]
    · have hsub_cancel : γ - Finsupp.single a 1 + Finsupp.single a 1 = γ :=
        Finsupp.sub_add_single_one_cancel (by omega)
      rw [← hγα, ← lie_pderiv_wittInducedEquiv_single, leibniz_lie, hbr_a, wittInd_smul_lie,
        lie_derivationMonomial_single_single a a γ.degree γ rfl v, hγa, hsub_cancel]
      have h1 : ⁅(pderiv a : WittDer K σ), ⁅x, wittInducedEquiv K σ E (Finsupp.single γ v)⁆⁆ =
          (((k + 1 : ℕ) : K)) • wittInducedEquiv K σ E (Finsupp.single γ
            ((((k + 1 : ℕ) - 1 : ℤ) : K) • v - (2 : K) • ⁅haa, v⁆)) := by
        rw [ih γ hγa v, lie_smul, lie_pderiv_wittInducedEquiv_single, hsub_cancel, hγa]
      rw [h1, ← map_smul, Finsupp.smul_single, ← map_sub, ← Finsupp.single_sub,
        ← map_smul, ← map_smul, Finsupp.smul_single, Finsupp.smul_single,
        ← map_add, ← Finsupp.single_add, add_tsub_cancel_right, ← map_smul, Finsupp.smul_single,
        hγα]
      congr 2; rw [hα]; dsimp only [haa]; push_cast; module

private lemma lie_derivationMonomial_cube_self_single [IsSmoothWittGeZeroModule K σ E]
    [Nontrivial E] (hhom : IsHomogeneousSmoothModule K σ E) (hl : wittGeZeroHeight K σ E = 1)
    (a : σ) :
    ∀ (k : ℕ) (α : σ →₀ ℕ), α a = k → ∀ v : E,
      ⁅derivationMonomial K (Finsupp.single a 3) a,
          wittInducedEquiv K σ E (Finsupp.single α v)⁆ =
        ((α a * (α a - 1) : ℕ) : K) • wittInducedEquiv K σ E
          (Finsupp.single (α - Finsupp.single a 2)
            ((3 : K) • ⁅wittMon0 (K := K) (Finsupp.single a 1) a (by simp), v⁆ -
              ((α a - 2 : ℤ) : K) • v)) := by
  classical
  let haa := wittMon0 (K := K) (Finsupp.single a 1) a (by simp)
  let x := derivationMonomial K (Finsupp.single a 3) a
  have hbr_a : ⁅x, (pderiv a : WittDer K σ)⁆ =
      (-3 : K) • derivationMonomial K (Finsupp.single a 2) a := by
    rw [← derivationMonomial_zero_eq_pderiv, derivationMonomial_lie,
      neg_smul (3 : K) (derivationMonomial K (Finsupp.single a 2) a)]
    have hsub : Finsupp.single a 3 - Finsupp.single a 1 = Finsupp.single a 2 := by
      ext j; by_cases hj : j = a <;> simp [hj]
    simp [hsub]
  intro k; induction k with
  | zero =>
    intro α hα v; rw [hα, Nat.zero_mul, Nat.cast_zero, zero_smul]
    exact lie_derivationMonomial_single_apply_eq_zero hhom hl a (by decide) α.degree α rfl hα v
  | succ k ih =>
    intro α hα v; let γ : σ →₀ ℕ := α - Finsupp.single a 1
    have hγα : γ + Finsupp.single a 1 = α := Finsupp.sub_add_single_one_cancel (by omega)
    have hγa : γ a = k := by have h := congrArg (fun f : σ →₀ ℕ ↦ f a) hγα; simp at h; omega
    have hsub2 : γ - Finsupp.single a 1 = α - Finsupp.single a 2 := by
      ext j; by_cases hj : j = a <;> simp [γ, hj]; omega
    rw [← hγα, ← lie_pderiv_wittInducedEquiv_single, leibniz_lie, hbr_a, wittInd_smul_lie,
      lie_derivationMonomial_sq_self_single hhom hl a k γ hγa v, hγa, hsub2]
    rcases k with _ | k
    · rw [lie_derivationMonomial_single_apply_eq_zero hhom hl a (by decide) γ.degree γ rfl hγa v]
      simp [hγa]
    · rcases k with _ | k
      · have h1 : ⁅x, wittInducedEquiv K σ E (Finsupp.single γ v)⁆ = 0 := by
          rw [ih γ hγa v, hγa]; simp
        rw [h1, lie_zero, add_zero, hγα, ← map_smul, ← map_smul, Finsupp.smul_single,
          Finsupp.smul_single, ← map_smul, Finsupp.smul_single, hα]
        congr 2; push_cast; module
      · have hγsub_add :
            (γ - Finsupp.single a 2) + Finsupp.single a 1 = α - Finsupp.single a 2 := by
          ext j; by_cases hj : j = a
          · rw [hj]; simpa [γ, Finsupp.add_apply, Finsupp.tsub_apply] using
              (by rw [hα]; omega : α a - (1 : ℕ) - 2 + 1 = α a - 2)
          · simp [γ, hj]
        have h1 : ⁅(pderiv a : WittDer K σ), ⁅x, wittInducedEquiv K σ E (Finsupp.single γ v)⁆⁆ =
            (((k + 2) * (k + 1) : ℕ) : K) • wittInducedEquiv K σ E
              (Finsupp.single (α - Finsupp.single a 2)
                ((3 : K) • ⁅haa, v⁆ - ((k : ℤ) : K) • v)) := by
          rw [ih γ hγa v, lie_smul, lie_pderiv_wittInducedEquiv_single, hγsub_add, hγa]
          rw [show k + 1 + 1 = k + 2 from rfl, show k + 2 - 1 = k + 1 by omega,
            show (((k + 2 : ℕ) : ℤ) - 2 : ℤ) = (k : ℤ) by omega]
        rw [h1, ← map_smul, ← map_smul, ← map_smul, ← map_add, Finsupp.smul_single,
          Finsupp.smul_single, Finsupp.smul_single, ← Finsupp.single_add, ← map_smul,
          Finsupp.smul_single, hγα]
        congr 2
        rw [show ((α a * (α a - 1) : ℕ) : K) = (((k + 3) * (k + 2) : ℕ) : K) by
              rw [hα]; push_cast; ring,
          show ((α a - 2 : ℤ) : K) = ((k + 1 : ℕ) : K) by rw [hα]; push_cast; ring]
        dsimp only [haa]; push_cast; module

private lemma lie_derivationMonomial_prod_single [IsSmoothWittGeZeroModule K σ E] [Nontrivial E]
    (hhom : IsHomogeneousSmoothModule K σ E) (hl : wittGeZeroHeight K σ E = 1)
    {a b : σ} (hab : a ≠ b) :
    ∀ (d : ℕ) (α : σ →₀ ℕ), α.degree = d → ∀ v : E,
      ⁅derivationMonomial K (Finsupp.single a 1 + Finsupp.single b 1) b,
          wittInducedEquiv K σ E (Finsupp.single α v)⁆ =
        -((α a : K) • wittInducedEquiv K σ E (Finsupp.single (α - Finsupp.single a 1)
            ⁅wittMon0 (K := K) (Finsupp.single b 1) b (by simp), v⁆)) -
          ((α b : K) • wittInducedEquiv K σ E (Finsupp.single (α - Finsupp.single b 1)
            ⁅wittMon0 (K := K) (Finsupp.single a 1) b (by simp), v⁆)) +
          (((α a * α b : ℕ) : K) • wittInducedEquiv K σ E
            (Finsupp.single (α - Finsupp.single a 1) v)) := by
  classical
  let hbb := wittMon0 (K := K) (Finsupp.single b 1) b (by simp)
  let habB := wittMon0 (K := K) (Finsupp.single a 1) b (by simp)
  let x := derivationMonomial K (Finsupp.single a 1 + Finsupp.single b 1) b
  have hbr : ∀ i : σ, ⁅x, (pderiv i : WittDer K σ)⁆ =
      -(if i = a then (hbb : WittDer K σ) else 0) -
        if i = b then (habB : WittDer K σ) else 0 := fun i ↦ by
    rw [← derivationMonomial_zero_eq_pderiv, derivationMonomial_lie]
    by_cases hia : i = a <;> by_cases hib : i = b
    · exact absurd (hia.symm.trans hib) hab
    · subst hia; simp [hab, add_tsub_cancel_left, hbb]
    · subst hib; simp [hab.symm, add_tsub_cancel_right, habB]
    · simp [hia, hib]
  intro d; induction d with
  | zero =>
    intro α hα v; rw [(Finsupp.degree_eq_zero_iff α).mp hα]
    simp only [wittInducedEquiv_single_zero, Finsupp.zero_apply, Nat.cast_zero, zero_smul,
      sub_zero, mul_zero, add_zero]
    have hdeg_ab : (Finsupp.single a 1 + Finsupp.single b 1).degree = 2 := by
      rw [degree_add_single_one, Finsupp.degree_single]
    rw [lie_of_eq_zero_of_wittGeZeroHeight_eq_one hhom hl
      (derivationMonomial_mem_wittGe K σ (by simp [hdeg_ab]) b) v, neg_zero]
  | succ d ih =>
    intro α hα v; obtain ⟨c, _, γ, hγα, hγdeg⟩ :=
      exists_sub_single_one_of_ne_zero (fun h : α = 0 ↦ by subst h; simp at hα)
    have hshift : ∀ (z : σ) (r : K) (u : E), (γ z = 0 → r = 0) →
        r • ⁅(pderiv c : WittDer K σ),
            wittInducedEquiv K σ E (Finsupp.single (γ - Finsupp.single z 1) u)⁆ =
        r • wittInducedEquiv K σ E (Finsupp.single (α - Finsupp.single z 1) u) := fun z r u hr ↦ by
      by_cases hγz : γ z = 0
      · simp [hr hγz]
      · rw [lie_pderiv_wittInducedEquiv_single, sub_single_add_single_eq hγα hγz]
    conv_lhs => rw [← hγα, ← lie_pderiv_wittInducedEquiv_single, leibniz_lie]
    rw [ih γ (by omega) v, lie_add, lie_sub, lie_neg, lie_smul, lie_smul, lie_smul, hbr c,
      hshift a _ _ (fun h ↦ by simp [h]), hshift b _ _ (fun h ↦ by simp [h]),
      hshift a _ _ (fun h ↦ by simp [h])]
    by_cases hca : c = a <;> by_cases hcb : c = b
    · exact absurd (hca.symm.trans hcb) hab
    · subst hca
      have hαa : (α c : K) = (γ c : K) + 1 := by rw [← hγα]; simp
      have hαb : (α b : K) = (γ b : K) := by
        rw [← hγα, Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hab), add_zero]
      simp only [ite_true, ite_eq_right hcb, sub_zero, neg_lie,
        show α - Finsupp.single c 1 = γ by rw [← hγα, add_tsub_cancel_right], hαa, hαb]
      rw [lie_derivationMonomial_single_single b b γ.degree γ rfl v]
      push_cast; rw [hαa, hαb]
      by_cases hγb : γ b = 0
      · simp [hγb, add_smul, one_smul]
      · rw [Finsupp.sub_add_single_one_cancel hγb, add_smul, one_smul, add_mul, one_mul,
          add_smul]; abel
    · subst hcb
      have hαa : (α a : K) = (γ a : K) := by
        rw [← hγα, Finsupp.add_apply, Finsupp.single_eq_of_ne hab, add_zero]
      have hαb : (α c : K) = (γ c : K) + 1 := by rw [← hγα]; simp
      simp only [ite_eq_right hca, ite_true, neg_zero, zero_sub, neg_lie,
        show α - Finsupp.single c 1 = γ by rw [← hγα, add_tsub_cancel_right], hαa, hαb]
      rw [lie_derivationMonomial_single_single a c γ.degree γ rfl v]
      by_cases hγa : γ a = 0
      · have hαa0 : α a = 0 := by
          have := congrArg (fun f : σ →₀ ℕ ↦ f a) hγα; simp [hab, hγa] at this; exact this.symm
        simp [hγa, hαa0, add_smul, one_smul]
      · push_cast; rw [hαa, hαb, sub_single_add_single_eq hγα hγa, mul_add, mul_one,
          add_smul, add_smul, one_smul]; abel
    · have hαa : (α a : K) = (γ a : K) := by
        rw [← hγα, Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hca), add_zero]
      have hαb : (α b : K) = (γ b : K) := by
        rw [← hγα, Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hcb), add_zero]
      simp [ite_eq_right hca, ite_eq_right hcb, hαa, hαb, hbb, habB]

private lemma top_sum_coord_eq_zero_of_kill [IsSmoothWittGeZeroModule K σ E] [Nontrivial E]
    (hhom : IsHomogeneousSmoothModule K σ E) (hl : wittGeZeroHeight K σ E = 1)
    (ω : WittInd K σ E) (hm_pos : 1 ≤ wittInducedHt K σ E ω)
    {k : ℕ} (hk : 1 ≤ k) {x : WittDer K σ} (hx : x ∈ wittGe K σ (k : ℤ)) (hkill : ⁅x, ω⁆ = 0)
    {δ : σ →₀ ℕ} (hδ : (wittInducedHt K σ E ω : ℤ) - k - 1 < (δ.degree : ℤ)) :
    ∑ α ∈ (wittInducedSupport K σ E ω).filter (fun α ↦ α.degree = wittInducedHt K σ E ω),
      wittInducedCoord K σ E
        ⁅x, wittInducedEquiv K σ E (Finsupp.single α (wittInducedCoord K σ E ω α))⁆ δ = 0 := by
  have hflt := lie_mem_wittInducedFilt_of_mem_wittGe hhom (by omega) (wittInducedHt K σ E ω - 1) k
    (by omega) x hx _ (sum_ne_ht_mem_wittInducedFilt ω)
  rw [hl] at hflt
  have h0 := congrArg (fun u ↦ wittInducedCoord K σ E u δ) hkill
  rwa [map_zero, Finsupp.zero_apply, wittInduced_eq_top_add_sum ω, lie_add, map_add,
    Finsupp.add_apply, (mem_wittInducedFilt_iff.mp hflt) δ (by omega), add_zero, wittInducedTop_def,
    lie_sum, map_sum, finsupp_sum_apply_ind] at h0

private lemma minimal_ht_eq_one_of_wittGeZeroHeight_eq_one [CharZero K]
    [IsSmoothWittGeZeroModule K σ E] [Nontrivial E]
    (hhom : IsHomogeneousSmoothModule K σ E) (hl : wittGeZeroHeight K σ E = 1)
    {W : LieSubmodule K (WittDer K σ) (WittInd K σ E)} {ω : WittInd K σ E} (hωW : ω ∈ W)
    (hω0 : ω ≠ 0) (hmin_ht : ∀ w ∈ W, w ≠ 0 → wittInducedHt K σ E ω ≤ wittInducedHt K σ E w)
    (hm_pos : 1 ≤ wittInducedHt K σ E ω) : wittInducedHt K σ E ω = 1 := by
  classical
  set m := wittInducedHt K σ E ω; by_contra hm1; have hm2 : 2 ≤ m := by omega
  have hkill_ge :
      ∀ (k : ℕ) (x : WittDer K σ), 1 ≤ k → k ≤ 2 → x ∈ wittGe K σ (k : ℤ) → ⁅x, ω⁆ = 0 :=
    fun k x hk1 hk2 hx ↦ by
      have hflt := lie_mem_wittInducedFilt_of_mem_wittGe hhom (by omega) m k (by omega) x hx ω
        (mem_wittInducedFilt_wittInducedHt ω)
      rw [hl, show (m : ℤ) - k + (1 : ℕ) - 1 = (m : ℤ) - k by omega] at hflt; by_contra hne
      have hle := hmin_ht ⁅x, ω⁆ (W.lie_mem hωW) hne; rw [wittInducedHt_def] at hle
      obtain ⟨β, hβ, hβdeg⟩ := (wittInducedSupport K σ E ⁅x, ω⁆).exists_mem_eq_sup
        (wittInducedSupport_nonempty hne) Finsupp.degree
      exact Finsupp.mem_support_iff.mp hβ ((mem_wittInducedFilt_iff.mp hflt) β (by omega))
  have hkill_sq : ∀ (a : σ) {α : σ →₀ ℕ}, α.degree = m → α a ≠ 0 →
      (α a : K) • (((α a - 1 : ℤ) : K) • wittInducedCoord K σ E ω α -
        (2 : K) • ⁅wittMon0 (K := K) (Finsupp.single a 1) a (by simp),
          wittInducedCoord K σ E ω α⁆) = 0 := fun a {α} hα hαa ↦ by
    have hdeg1 := degree_sub_single_one_of_ne_zero (β := α) (j := a) hαa; rw [hα] at hdeg1
    have hx_mem : derivationMonomial K (Finsupp.single a 2) a ∈ wittGe K σ (1 : ℕ) :=
      derivationMonomial_mem_wittGe K σ (by simp) a
    have h0 := top_sum_coord_eq_zero_of_kill hhom hl ω hm_pos le_rfl hx_mem
      (hkill_ge 1 _ le_rfl (by decide) hx_mem) (δ := α - Finsupp.single a 1)
      (by dsimp only [m] at hdeg1; omega)
    rw [Finset.sum_eq_single α] at h0
    · simpa [lie_derivationMonomial_sq_self_single hhom hl a (α a) α rfl] using h0
    · intro β _ hβα
      rw [lie_derivationMonomial_sq_self_single hhom hl a (β a) β rfl _,
        map_smul, wittInducedCoord_equiv, Finsupp.smul_apply, Finsupp.single_apply]
      by_cases hsub : β - Finsupp.single a 1 = α - Finsupp.single a 1
      · by_cases hβa : β a = 0
        · simp [hβa]
        · exact absurd (by rw [← Finsupp.sub_add_single_one_cancel hβa, hsub,
            Finsupp.sub_add_single_one_cancel hαa]) hβα
      · rw [ite_eq_right hsub, smul_zero]
    · intro hnot
      simp [Finsupp.notMem_support_iff.mp fun hs ↦ hnot (Finset.mem_filter.mpr ⟨hs, hα⟩)]
  have hcoord_le_one : ∀ α : σ →₀ ℕ, α.degree = m → ∀ a : σ,
      2 ≤ α a → wittInducedCoord K σ E ω α = 0 := fun α hα a hαa ↦ by
    let haa := wittMon0 (K := K) (Finsupp.single a 1) a (by simp)
    let v := wittInducedCoord K σ E ω α
    have hsub_a2 : ∀ β : σ →₀ ℕ, 2 ≤ β a → β - Finsupp.single a 2 + Finsupp.single a 2 = β :=
      fun β hβ ↦ by ext j; by_cases hj : j = a <;> simp [hj]; omega
    have hdeg2 : (α - Finsupp.single a 2).degree + 2 = m := by
      have h2 : Finsupp.single a 2 = Finsupp.single a 1 + Finsupp.single a 1 := by
        ext j; by_cases hj : j = a <;> simp [hj]
      have hdeg_eq :
          ((α - Finsupp.single a 2) + (Finsupp.single a 1 + Finsupp.single a 1)).degree = m := by
        rw [← h2, hsub_a2 α hαa, hα]
      rw [← add_assoc, degree_add_single_one, degree_add_single_one] at hdeg_eq; omega
    have heq2 : (((α a * (α a - 1) : ℕ) : K) • ((3 : K) • ⁅haa, v⁆ - ((α a - 2 : ℤ) : K) • v)) =
        0 := by
      have hx3_mem : derivationMonomial K (Finsupp.single a 3) a ∈ wittGe K σ (2 : ℕ) :=
        derivationMonomial_mem_wittGe K σ (by simp) a
      have h0 := top_sum_coord_eq_zero_of_kill hhom hl ω hm_pos (by decide) hx3_mem
        (hkill_ge 2 _ (by decide) le_rfl hx3_mem) (δ := α - Finsupp.single a 2)
        (by dsimp only [m] at hdeg2; omega)
      rw [Finset.sum_eq_single α] at h0
      · simpa [lie_derivationMonomial_cube_self_single hhom hl a (α a) α rfl] using h0
      · intro β _ hβα
        rw [lie_derivationMonomial_cube_self_single hhom hl a (β a) β rfl _,
          map_smul, wittInducedCoord_equiv, Finsupp.smul_apply, Finsupp.single_apply]
        by_cases hsub : β - Finsupp.single a 2 = α - Finsupp.single a 2
        · simp only [hsub, ite_true]; by_cases hβ2 : 2 ≤ β a
          · exact absurd (by rw [← hsub_a2 β hβ2, hsub, hsub_a2 α hαa]) hβα
          · rw [show β a * (β a - 1) = 0 by
              rcases (by omega : β a = 0 ∨ β a = 1) with h0' | h1' <;> simp [*],
              Nat.cast_zero, zero_smul]
        · rw [ite_eq_right hsub, smul_zero]
      · intro hnot; simp [Finsupp.notMem_support_iff.mp fun hs ↦
          hnot (Finset.mem_filter.mpr ⟨hs, hα⟩)]
    have hrel1 := (smul_eq_zero.mp (hkill_sq a hα (by omega))).resolve_left
      (Nat.cast_ne_zero.mpr (by omega))
    have hrel2 := (smul_eq_zero.mp heq2).resolve_left
      (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)))
    have hadd := congrArg₂ (· + ·) (congrArg (fun z ↦ (3 : K) • z) hrel1)
      (congrArg (fun z ↦ (2 : K) • z) hrel2)
    simp only [smul_zero, add_zero, smul_sub, smul_smul] at hadd
    rw [show (((3 : K) * ((α a - 1 : ℤ) : K)) • v - ((3 : K) * 2) • ⁅haa, v⁆) +
        (((2 : K) * 3) • ⁅haa, v⁆ - ((2 : K) * ((α a - 2 : ℤ) : K)) • v) =
        ((α a + 1 : ℕ) : K) • v by push_cast; module] at hadd
    exact (smul_eq_zero.mp hadd).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  obtain ⟨α, hαsupp, hαdeg⟩ := (wittInducedSupport K σ E ω).exists_mem_eq_sup
    (wittInducedSupport_nonempty hω0) Finsupp.degree
  have hαm : α.degree = m := hαdeg.symm
  have hα0 : wittInducedCoord K σ E ω α ≠ 0 := Finsupp.mem_support_iff.mp hαsupp
  have hsupp_card : 2 ≤ α.support.card := by
    have hle_sum : ∑ c ∈ α.support, α c ≤ ∑ _c ∈ α.support, 1 := Finset.sum_le_sum fun c _ ↦ by
      by_contra hgt; exact hα0 (hcoord_le_one α hαm c (by omega))
    rw [Finset.sum_const, smul_eq_mul, mul_one] at hle_sum
    change α.degree ≤ α.support.card at hle_sum; omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hsupp_card
  have hαa1 : α a = 1 := by
    have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha)
    have : ¬ 2 ≤ α a := fun hgt ↦ hα0 (hcoord_le_one α hαm a hgt); omega
  have hαb1 : α b = 1 := by
    have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hb)
    have : ¬ 2 ≤ α b := fun hgt ↦ hα0 (hcoord_le_one α hαm b hgt); omega
  let v := wittInducedCoord K σ E ω α
  have h_hbb_v : ⁅wittMon0 (K := K) (Finsupp.single b 1) b (by simp), v⁆ = 0 := by
    have h := hkill_sq b hαm (by omega); simp only [hαb1] at h; simpa using h
  have hv_zero : v = 0 := by
    have hdega := degree_sub_single_one_of_ne_zero (β := α) (j := a) (by omega); rw [hαm] at hdega
    have hxp_mem : derivationMonomial K (Finsupp.single a 1 + Finsupp.single b 1) b ∈
        wittGe K σ (1 : ℕ) := derivationMonomial_mem_wittGe K σ (by simp) b
    have h0 := top_sum_coord_eq_zero_of_kill hhom hl ω hm_pos le_rfl hxp_mem
      (hkill_ge 1 _ le_rfl (by decide) hxp_mem) (δ := α - Finsupp.single a 1)
      (by dsimp only [m] at hdega; omega)
    rw [Finset.sum_eq_single α] at h0
    · rw [lie_derivationMonomial_prod_single hhom hl hab m α hαm v, hαa1, hαb1, h_hbb_v] at h0
      have hsub_ne : α - Finsupp.single b 1 ≠ α - Finsupp.single a 1 := fun hsub ↦ by
        have := congrArg (fun f : σ →₀ ℕ ↦ f a) hsub; simp [hab, hαa1] at this
      simpa [hsub_ne] using h0
    · intro β hβ hβα; rw [Finset.mem_filter] at hβ
      rw [lie_derivationMonomial_prod_single hhom hl hab m β hβ.2 _, map_add, map_sub, map_smul]
      simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, wittInducedCoord_equiv,
        Finsupp.single_apply]
      have h1a : β - Finsupp.single a 1 = α - Finsupp.single a 1 → β a = 0 := fun hsub ↦ by
        by_contra hβa; apply hβα
        rw [← Finsupp.sub_add_single_one_cancel hβa, hsub,
          Finsupp.sub_add_single_one_cancel (by omega)]
      have h1b : β - Finsupp.single b 1 = α - Finsupp.single a 1 →
          wittInducedCoord K σ E ω β = 0 := fun hsub ↦ by
        by_cases hβb : β b = 0
        · exfalso; have h := congrArg (fun f : σ →₀ ℕ ↦ f b) hsub; simp [hab.symm, hαb1, hβb] at h
        · have hβeq : β = α - Finsupp.single a 1 + Finsupp.single b 1 := by
            rw [← hsub]; exact (Finsupp.sub_add_single_one_cancel hβb).symm
          exact hcoord_le_one β hβ.2 b (by rw [hβeq]; simp [hab.symm, hαb1])
      by_cases ha_eq : β - Finsupp.single a 1 = α - Finsupp.single a 1 <;>
        by_cases hb_eq : β - Finsupp.single b 1 = α - Finsupp.single a 1 <;>
        simp_all
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hαsupp, hαm⟩) hnot
  exact hα0 hv_zero

end HeightOneAnalysis

section MinimalHeightLemmas

variable {K : Type*} {σ : Type*} {E : Type*} [Field K] [Fintype σ] [AddCommGroup E] [Module K E]
  [LieRingModule (wittGe K σ 0) E] [LieModule K (wittGe K σ 0) E]

/-- **Lemma 4.2**: for a homogeneous smooth `𝔤_{≥ 0}`-module
`E` with `1 ≤ ℓ_E`, any nonzero vector `ω` of minimal positive height in a `W_σ(K)`-submodule `W`
is annihilated by `wittPiece K σ ℓ_E`. -/
theorem lie_eq_zero_of_minimal_ht [IsSmoothWittGeZeroModule K σ E] [Nontrivial E]
    (hhom : IsHomogeneousSmoothModule K σ E) (hl : 1 ≤ wittGeZeroHeight K σ E)
    {W : LieSubmodule K (Derivation K (MvPolynomial σ K) (MvPolynomial σ K))
      (LieModule.Induced K (wittGe K σ 0) E)}
    {ω : LieModule.Induced K (wittGe K σ 0) E} (hωW : ω ∈ W)
    (hmin_ht : ∀ w ∈ W, w ≠ 0 → wittInducedHt K σ E ω ≤ wittInducedHt K σ E w)
    (hm_pos : 1 ≤ wittInducedHt K σ E ω)
    {x : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)}
    (hx : x ∈ wittPiece K σ (wittGeZeroHeight K σ E : ℤ)) :
    ⁅x, ω⁆ = 0 := by
  have hmem := lie_mem_wittInducedFilt_of_mem_wittGe hhom hl (wittInducedHt K σ E ω)
    (wittGeZeroHeight K σ E) (by omega) x (wittPiece_le_wittGe K σ le_rfl hx) ω
    (mem_wittInducedFilt_wittInducedHt ω)
  by_contra hne
  have hle := hmin_ht ⁅x, ω⁆ (W.lie_mem hωW) hne; rw [wittInducedHt_def (w := ⁅x, ω⁆)] at hle
  obtain ⟨β, hβ, hβdeg⟩ := (wittInducedSupport K σ E ⁅x, ω⁆).exists_mem_eq_sup
    (wittInducedSupport_nonempty hne) Finsupp.degree
  exact Finsupp.mem_support_iff.mp hβ
    ((mem_wittInducedFilt_iff.mp hmem) β (by have := hm_pos; omega))

/-- Leading-degree linear relation from `⁅x, ω⁆ = 0` when `2 ≤ ℓ_E` (used in Lemma 4.3 and
Theorem 4.7). -/
theorem sum_succ_lie_pderiv_eq_zero_of_two_le [IsSmoothWittGeZeroModule K σ E] [Nontrivial E]
    (hhom : IsHomogeneousSmoothModule K σ E) (hl2 : 2 ≤ wittGeZeroHeight K σ E)
    {ω : LieModule.Induced K (wittGe K σ 0) E} (hm_pos : 1 ≤ wittInducedHt K σ E ω)
    {x : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)}
    (hx : x ∈ wittPiece K σ (wittGeZeroHeight K σ E : ℤ)) (hkill : ⁅x, ω⁆ = 0)
    {η : σ →₀ ℕ} (hη : η.degree = wittInducedHt K σ E ω - 1) :
    ∑ i : σ, ((η i + 1 : ℕ) : K) •
      ⁅(⟨⁅x, pderiv i⁆,
        wittGe_antitone K σ (by omega : (0 : ℤ) ≤ (wittGeZeroHeight K σ E : ℤ) + (-1))
          (lie_mem_wittGe K σ (wittPiece_le_wittGe K σ le_rfl hx)
            (wittPiece_le_wittGe K σ le_rfl (pderiv_mem_wittPiece_neg_one K σ i)))⟩ :
        wittGe K σ 0), wittInducedCoord K σ E ω (η + Finsupp.single i 1)⁆ = 0 := by
  classical
  set m := wittInducedHt K σ E ω
  let br : σ → wittGe K σ 0 := wittBrPderiv0 (le_trans (by decide) hl2) hx
  have hflt := lie_mem_wittInducedFilt_of_mem_wittGe hhom (le_trans (by decide) hl2) (m - 1)
    (wittGeZeroHeight K σ E) (by omega) x (wittPiece_le_wittGe K σ le_rfl hx) _
    (sum_ne_ht_mem_wittInducedFilt ω)
  have hkill_coord := congrArg (fun u ↦ wittInducedCoord K σ E u η) hkill
  rw [map_zero, Finsupp.zero_apply, wittInduced_eq_top_add_sum ω, lie_add, map_add,
    Finsupp.add_apply, (mem_wittInducedFilt_iff.mp hflt) _ (by dsimp only [m] at hm_pos hη; omega),
    add_zero, wittInducedTop_def] at hkill_coord
  have hdiff_mem : ⁅x, ∑ α ∈ (wittInducedSupport K σ E ω).filter (fun α ↦ α.degree = m),
      wittInducedEquiv K σ E (Finsupp.single α (wittInducedCoord K σ E ω α))⁆ -
      ∑ α ∈ (wittInducedSupport K σ E ω).filter (fun α ↦ α.degree = m),
        ∑ i : σ, (α i : K) • wittInducedEquiv K σ E
          (Finsupp.single (α - Finsupp.single i 1) ⁅br i, wittInducedCoord K σ E ω α⁆) ∈
      wittInducedFilt K σ E ((m : ℤ) - 2) := by
    rw [lie_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun α hα ↦ ?_; rw [Finset.mem_filter] at hα
    exact lie_wittInducedEquiv_single_sub_sum_mem_of_two_le hhom hl2
      (wittPiece_le_wittGe K σ le_rfl hx) m α hα.2 (wittInducedCoord K σ E ω α)
  have hdiff_coord := (mem_wittInducedFilt_iff.mp hdiff_mem) η
    (by dsimp only [m] at hm_pos hη ⊢; omega)
  rw [map_sub, Finsupp.sub_apply, hkill_coord, zero_sub, neg_eq_zero, map_sum,
    finsupp_sum_apply_ind] at hdiff_coord
  simp_rw [map_sum, finsupp_sum_apply_ind, map_smul, wittInducedCoord_equiv,
    Finsupp.smul_apply, Finsupp.single_apply] at hdiff_coord
  rw [Finset.sum_comm] at hdiff_coord; rw [← hdiff_coord]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (η + Finsupp.single i 1)]
  · simp only [add_tsub_cancel_right, ite_true]; rw [Finsupp.add_apply, Finsupp.single_eq_same]
  · intro α _ hne; by_cases hsub : α - Finsupp.single i 1 = η
    · by_cases hαi : α i = 0
      · simp [hαi]
      · exact absurd (by rw [← hsub]; exact (Finsupp.sub_add_single_one_cancel hαi).symm) hne
    · simp [ite_eq_right hsub]
  · intro hnot
    rw [Classical.not_not.mp fun hnz ↦ hnot (Finset.mem_filter.mpr
      ⟨Finsupp.mem_support_iff.mpr hnz, by
        dsimp only [m] at hm_pos hη ⊢; rw [degree_add_single_one]; omega⟩),
      lie_zero, ite_self, smul_zero]

/-- **Lemma 4.3**: under `[CharZero K]` and `1 ≤ ℓ_E`, for a nonzero
`ω ∈ W` of minimal height `m ≥ 1`, any `x ∈ 𝔤_{ℓ_E}`, and any `η` with `|η| = m - 1`,
`∑ i, (η i + 1) • ([x, ∂_i] · ω_{η + ε_i}) = 0`. -/
theorem sum_succ_lie_pderiv_eq_zero [CharZero K] [IsSmoothWittGeZeroModule K σ E] [Nontrivial E]
    (hhom : IsHomogeneousSmoothModule K σ E) (hl : 1 ≤ wittGeZeroHeight K σ E)
    {W : LieSubmodule K (Derivation K (MvPolynomial σ K) (MvPolynomial σ K))
      (LieModule.Induced K (wittGe K σ 0) E)}
    {ω : LieModule.Induced K (wittGe K σ 0) E} (hωW : ω ∈ W) (hω0 : ω ≠ 0)
    (hmin_ht : ∀ w ∈ W, w ≠ 0 → wittInducedHt K σ E ω ≤ wittInducedHt K σ E w)
    (hm_pos : 1 ≤ wittInducedHt K σ E ω)
    {x : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)}
    (hx : x ∈ wittPiece K σ (wittGeZeroHeight K σ E : ℤ))
    {η : σ →₀ ℕ} (hη : η.degree = wittInducedHt K σ E ω - 1) :
    ∑ i : σ, ((η i + 1 : ℕ) : K) •
      ⁅(⟨⁅x, pderiv i⁆,
        wittGe_antitone K σ (by omega : (0 : ℤ) ≤ (wittGeZeroHeight K σ E : ℤ) + (-1))
          (lie_mem_wittGe K σ (wittPiece_le_wittGe K σ le_rfl hx)
            (wittPiece_le_wittGe K σ le_rfl (pderiv_mem_wittPiece_neg_one K σ i)))⟩ :
        wittGe K σ 0), wittInducedCoord K σ E ω (η + Finsupp.single i 1)⁆ = 0 := by
  classical
  have hkill := lie_eq_zero_of_minimal_ht hhom hl hωW hmin_ht hm_pos hx
  rcases Nat.lt_or_ge (wittGeZeroHeight K σ E) 2 with hl_lt | hl2
  · have hl1 : wittGeZeroHeight K σ E = 1 := by omega
    have hm1 := minimal_ht_eq_one_of_wittGeZeroHeight_eq_one hhom hl1 hωW hω0 hmin_ht hm_pos
    rw [hm1] at hη; rw [(Finsupp.degree_eq_zero_iff η).mp (by omega)]
    have hx1 : x ∈ wittGe K σ 1 := by have h := wittPiece_le_wittGe K σ le_rfl hx; rwa [hl1] at h
    have h0 := top_sum_coord_eq_zero_of_kill hhom hl1 ω hm_pos le_rfl hx1 hkill (δ := 0)
      (by rw [hm1]; simp)
    let br : σ → wittGe K σ 0 := wittBrPderiv0 hl hx
    have hterm : ∀ i : σ, wittInducedCoord K σ E
        ⁅x, wittInducedEquiv K σ E (Finsupp.single (Finsupp.single i 1)
          (wittInducedCoord K σ E ω (Finsupp.single i 1)))⁆ 0 =
        ⁅br i, wittInducedCoord K σ E ω (Finsupp.single i 1)⁆ := fun i ↦ by
      rw [show wittInducedEquiv K σ E (Finsupp.single (Finsupp.single i 1)
          (wittInducedCoord K σ E ω (Finsupp.single i 1))) =
          ⁅(pderiv i : WittDer K σ), LieModule.Induced.of K (wittGe K σ 0) E
            (wittInducedCoord K σ E ω (Finsupp.single i 1))⁆ by
        rw [← wittInducedEquiv_single_zero, lie_pderiv_wittInducedEquiv_single, zero_add],
        leibniz_lie, lie_of_eq_zero_of_wittGeZeroHeight_eq_one hhom hl1 hx1 _, lie_zero, add_zero]
      change wittInducedCoord K σ E ⁅(br i : WittDer K σ),
        LieModule.Induced.of K (wittGe K σ 0) E
          (wittInducedCoord K σ E ω (Finsupp.single i 1))⁆ 0 = _
      rw [LieModule.Induced.lie_of, wittInducedCoord_of, Finsupp.single_eq_same]
    have htop_coord :
        ∑ α ∈ (wittInducedSupport K σ E ω).filter (fun α ↦ α.degree = wittInducedHt K σ E ω),
          wittInducedCoord K σ E ⁅x, wittInducedEquiv K σ E
            (Finsupp.single α (wittInducedCoord K σ E ω α))⁆ 0 =
        ∑ i : σ, ⁅br i, wittInducedCoord K σ E ω (Finsupp.single i 1)⁆ := by
      let S := (wittInducedSupport K σ E ω).filter (fun α ↦ α.degree = wittInducedHt K σ E ω)
      calc ∑ α ∈ S, wittInducedCoord K σ E ⁅x, wittInducedEquiv K σ E
              (Finsupp.single α (wittInducedCoord K σ E ω α))⁆ 0
          = ∑ α ∈ (Finset.univ.image fun i : σ ↦ Finsupp.single i 1),
              if α ∈ S then wittInducedCoord K σ E ⁅x, wittInducedEquiv K σ E
                (Finsupp.single α (wittInducedCoord K σ E ω α))⁆ 0 else 0 := by
            rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr]; intro α hα
            rw [Finset.mem_filter] at hα
            obtain ⟨i, hi⟩ := Set.mem_range.mp
              (by rw [Finsupp.range_single_one]; show α.degree = 1; omega)
            rw [← hi]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
        _ = ∑ i : σ, if Finsupp.single i 1 ∈ S then wittInducedCoord K σ E
              ⁅x, wittInducedEquiv K σ E (Finsupp.single (Finsupp.single i 1)
                (wittInducedCoord K σ E ω (Finsupp.single i 1)))⁆ 0 else 0 := by
            rw [Finset.sum_image]; intro a _ b _ hab
            have h := congrArg (fun f : σ →₀ ℕ ↦ f a) hab; simp [Finsupp.single_apply] at h
            exact h.symm
        _ = ∑ i : σ, ⁅br i, wittInducedCoord K σ E ω (Finsupp.single i 1)⁆ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs with hi
            · exact hterm i
            · simp only [S, Finset.mem_filter, wittInducedSupport_def, Finsupp.mem_support_iff,
                Finsupp.degree_single, hm1, and_true, not_not] at hi
              rw [hi, lie_zero]
    rw [htop_coord] at h0; simpa using h0
  · exact sum_succ_lie_pderiv_eq_zero_of_two_le hhom hl2 hm_pos hx hkill hη

end MinimalHeightLemmas

end Papers.arxiv_2506_18262
