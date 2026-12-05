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

public import Papers.arxiv_2506_18262.InducedFiltration
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Simple Smooth Modules of Height `≥ 2` (and Rank `1` Height `1`)

This module completes Section 4 of `arXiv:2506.18262`
(`smooth-module-over-Witt-algebra-1-23.tex`) under standard Lean
axioms, building on `Papers.arxiv_2506_18262.InducedFiltration`:

* **Lemma 4.4**: `lie_coord_eq_zero_of_minimal_ht_lth`.
* **Corollary 4.5**: `lie_single_eq_zero_of_minimal`.
* **Proposition 4.6**: `comap_induced_of_ne_bot` (including the reverse
  induction Claim on `γ_1`).
* **Theorem 4.7**:
  `isIrreducible_induced_of_two_le_wittGeZeroHeight`.
* **Theorem 4.8**: `inducedWittAnnEquiv`,
  `isIrreducible_wittAnnSubmodule_and_induced_equiv`, and
  `isIrreducible_of_isIrreducible_induced`.
* **Lemma 4.9**: `finrank_wittAnnSubmodule_eq_one_and_induced_equiv`.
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

private abbrev wittBrPderiv0 {K σ : Type*} [Field K] {x : WittDer K σ} {l : ℕ} (hl : 1 ≤ l)
    (hx : x ∈ wittPiece K σ (l : ℤ)) (i : σ) : wittGe K σ 0 :=
  ⟨⁅x, pderiv i⁆, wittGe_antitone K σ (by omega : (0 : ℤ) ≤ (l : ℤ) + (-1))
    (lie_mem_wittGe K σ (wittPiece_le_wittGe K σ le_rfl hx)
      (wittPiece_le_wittGe K σ le_rfl (pderiv_mem_wittPiece_neg_one K σ i)))⟩

private lemma wittInd_smul_lie {K σ E : Type*} [Field K] [AddCommGroup E] [Module K E]
    [LieRingModule (wittGe K σ 0) E]
    (c : K) (x : WittDer K σ) (w : WittInd K σ E) : ⁅c • x, w⁆ = c • ⁅x, w⁆ :=
  LieModule.smul_lie (R := K) (L := WittDer K σ) (M := WittInd K σ E) c x w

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

section MainSectionFour

section FintypeSection

variable {K : Type*} {σ : Type*} {E : Type*} [Field K] [Fintype σ] [AddCommGroup E] [Module K E]
  [LieRingModule (wittGe K σ 0) E] [LieModule K (wittGe K σ 0) E]

private lemma sum_ne_ht_mem_wittInducedFilt (w : WittInd K σ E) :
    ∑ β ∈ (wittInducedSupport K σ E w).filter (fun β ↦ β.degree ≠ wittInducedHt K σ E w),
      wittInducedEquiv K σ E (Finsupp.single β (wittInducedCoord K σ E w β)) ∈
      wittInducedFilt K σ E ((wittInducedHt K σ E w - 1 : ℕ) : ℤ) := by
  refine Submodule.sum_mem _ fun β hβ ↦ ?_; rw [Finset.mem_filter] at hβ
  have hle : β.degree ≤ wittInducedHt K σ E w := by
    rw [wittInducedHt_def]; exact Finset.le_sup (f := Finsupp.degree) hβ.1
  exact wittInducedEquiv_single_mem_wittInducedFilt (by omega) _

private lemma lie_coord_eq_zero_of_minimal_lth_of_inv [IsSmoothWittGeZeroModule K σ E]
    [Nontrivial E] (hhom : IsHomogeneousSmoothModule K σ E) (hl2 : 2 ≤ wittGeZeroHeight K σ E)
    {P : Submodule K (WittInd K σ E)} (hP_inv : ∀ x ∈ wittGe K σ 0, ∀ w ∈ P, ⁅x, w⁆ ∈ P)
    {ω : WittInd K σ E} (hωP : ω ∈ P)
    (hmin_ht : ∀ w ∈ P, 1 ≤ wittInducedHt K σ E w → wittInducedHt K σ E ω ≤ wittInducedHt K σ E w)
    (hmin_lth : ∀ w ∈ P, 1 ≤ wittInducedHt K σ E w →
      wittInducedHt K σ E w = wittInducedHt K σ E ω →
      wittInducedLth K σ E ω ≤ wittInducedLth K σ E w)
    (hm_pos : 1 ≤ wittInducedHt K σ E ω) {y : WittDer K σ}
    (hy : y ∈ wittPiece K σ ((wittGeZeroHeight K σ E : ℤ) - 1))
    {α : σ →₀ ℕ} (hα : α.degree = wittInducedHt K σ E ω) (hα_ne : wittInducedCoord K σ E ω α ≠ 0)
    (hyα : ⁅(⟨y, wittPiece_le_wittGe K σ (by omega) hy⟩ : wittGe K σ 0),
      wittInducedCoord K σ E ω α⁆ = 0)
    {γ : σ →₀ ℕ} (hγ : γ.degree = wittInducedHt K σ E ω) :
    ⁅(⟨y, wittPiece_le_wittGe K σ (by omega) hy⟩ : wittGe K σ 0),
      wittInducedCoord K σ E ω γ⁆ = 0 := by
  classical
  set m := wittInducedHt K σ E ω
  let yB : wittGe K σ 0 := ⟨y, wittPiece_le_wittGe K σ (by omega) hy⟩
  have hy1 : y ∈ wittGe K σ 1 := wittPiece_le_wittGe K σ (by omega) hy
  have hmem_filt : ⁅y, ω⁆ - ∑ β ∈ (wittInducedSupport K σ E ω).filter (fun β ↦ β.degree = m),
      wittInducedEquiv K σ E (Finsupp.single β ⁅yB, wittInducedCoord K σ E ω β⁆) ∈
      wittInducedFilt K σ E ((m : ℤ) - 1) := by
    have hrem_mem : ⁅y, ∑ β ∈ (wittInducedSupport K σ E ω).filter (fun β ↦ β.degree ≠ m),
        wittInducedEquiv K σ E (Finsupp.single β (wittInducedCoord K σ E ω β))⁆ ∈
        wittInducedFilt K σ E ((m : ℤ) - 1) := by
      have hflt := lie_mem_wittInducedFilt_of_mem_wittGe hhom (by omega) (m - 1)
        (wittGeZeroHeight K σ E - 1) le_rfl y (wittPiece_le_wittGe K σ (by omega) hy) _
        (sum_ne_ht_mem_wittInducedFilt ω)
      rwa [show ((m - 1 : ℕ) : ℤ) - ((wittGeZeroHeight K σ E - 1 : ℕ) : ℤ) +
        (wittGeZeroHeight K σ E : ℤ) - 1 = (m : ℤ) - 1 by omega] at hflt
    have htop_mem : ⁅y, wittInducedTop K σ E ω⁆ -
        ∑ β ∈ (wittInducedSupport K σ E ω).filter (fun β ↦ β.degree = m),
          wittInducedEquiv K σ E (Finsupp.single β ⁅yB, wittInducedCoord K σ E ω β⁆) ∈
        wittInducedFilt K σ E ((m : ℤ) - 1) := by
      rw [wittInducedTop_def, lie_sum, ← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun β hβ ↦ ?_; rw [Finset.mem_filter] at hβ
      exact lie_wittInducedEquiv_single_sub_mem_of_mem_wittGe_one hy1 m β hβ.2 _
    rw [show ⁅y, ω⁆ - ∑ β ∈ (wittInducedSupport K σ E ω).filter (fun β ↦ β.degree = m),
        wittInducedEquiv K σ E (Finsupp.single β ⁅yB, wittInducedCoord K σ E ω β⁆) =
        (⁅y, wittInducedTop K σ E ω⁆ -
          ∑ β ∈ (wittInducedSupport K σ E ω).filter (fun β ↦ β.degree = m),
            wittInducedEquiv K σ E (Finsupp.single β ⁅yB, wittInducedCoord K σ E ω β⁆)) +
        ⁅y, ∑ β ∈ (wittInducedSupport K σ E ω).filter (fun β ↦ β.degree ≠ m),
          wittInducedEquiv K σ E (Finsupp.single β (wittInducedCoord K σ E ω β))⁆ by
      conv_lhs => arg 1; rw [wittInduced_eq_top_add_sum ω, lie_add]
      abel]
    exact add_mem htop_mem hrem_mem
  have hcoord_ge_m : ∀ β : σ →₀ ℕ, m ≤ β.degree →
      wittInducedCoord K σ E ⁅y, ω⁆ β =
        if β.degree = m then ⁅yB, wittInducedCoord K σ E ω β⁆ else 0 := fun β hβ ↦ by
    have hdiff0 := (mem_wittInducedFilt_iff.mp hmem_filt) β (by omega)
    simp only [map_sub, Finsupp.sub_apply, sub_eq_zero] at hdiff0
    rw [hdiff0, map_sum, finsupp_sum_apply_ind]
    simp only [wittInducedCoord_equiv, Finsupp.single_apply, Finset.sum_ite_eq',
      Finset.mem_filter, wittInducedSupport_def, Finsupp.mem_support_iff]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.2 h2
    · by_cases hzero : wittInducedCoord K σ E ω β = 0
      · rw [hzero, lie_zero]
      · exact absurd ⟨hzero, h2⟩ h1
    · rfl
  by_contra hγ_ne
  have hω_pos : 1 ≤ wittInducedHt K σ E ⁅y, ω⁆ := by
    have hγmem : γ ∈ wittInducedSupport K σ E ⁅y, ω⁆ := by
      rw [wittInducedSupport_def, Finsupp.mem_support_iff, hcoord_ge_m γ (le_of_eq hγ.symm),
        ite_eq_left hγ]; exact hγ_ne
    have hle : γ.degree ≤ wittInducedHt K σ E ⁅y, ω⁆ := by
      rw [wittInducedHt_def]; exact Finset.le_sup (f := Finsupp.degree) hγmem
    omega
  have hht_le : wittInducedHt K σ E ⁅y, ω⁆ ≤ m := by
    rw [wittInducedHt_def, Finset.sup_le_iff]; intro β hβ; by_contra hgt
    have hz := hcoord_ge_m β (by omega)
    rw [ite_eq_right (by omega : β.degree ≠ m)] at hz
    rw [wittInducedSupport_def] at hβ; exact Finsupp.mem_support_iff.mp hβ hz
  have hht_eq : wittInducedHt K σ E ⁅y, ω⁆ = m :=
    le_antisymm hht_le
      (hmin_ht ⁅y, ω⁆ (hP_inv y (wittGe_antitone K σ zero_le_one hy1) ω hωP) hω_pos)
  have hssub : (wittInducedSupport K σ E ⁅y, ω⁆).filter
      (fun β ↦ β.degree = wittInducedHt K σ E ⁅y, ω⁆) ⊂
      (wittInducedSupport K σ E ω).filter (fun β ↦ β.degree = m) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨α, Finset.mem_filter.mpr
        ⟨by rw [wittInducedSupport_def]; exact Finsupp.mem_support_iff.mpr hα_ne, hα⟩, ?_⟩
      simp only [Finset.mem_filter, wittInducedSupport_def, Finsupp.mem_support_iff, hht_eq]
      intro hmem; have heq := hcoord_ge_m α (le_of_eq hα.symm)
      rw [ite_eq_left hα, hyα] at heq; exact hmem.1 heq
    · intro β hβ
      simp only [Finset.mem_filter, hht_eq, wittInducedSupport_def,
        Finsupp.mem_support_iff] at hβ ⊢
      refine ⟨fun hzero ↦ hβ.1 ?_, hβ.2⟩
      have heq := hcoord_ge_m β (le_of_eq hβ.2.symm)
      rw [ite_eq_left hβ.2, hzero, lie_zero] at heq; exact heq
  have hlth_lt := Finset.card_lt_card hssub
  have hlth_le :=
    hmin_lth ⁅y, ω⁆ (hP_inv y (wittGe_antitone K σ zero_le_one hy1) ω hωP) hω_pos hht_eq
  rw [← wittInducedLth_def, ← wittInducedLth_def] at hlth_lt; omega

/-- **Lemma 4.4**: when `2 ≤ ℓ_E`, for nonzero `ω ∈ W` minimal
first in `ht(ω) = m ≥ 1` and second in `lth(ω)`, if `y ∈ 𝔤_{ℓ_E - 1}` kills one leading vector
`ω_α` (`|α| = m`, `ω_α ≠ 0`), then `y` kills every `ω_γ` with `|γ| = m`. -/
theorem lie_coord_eq_zero_of_minimal_ht_lth [IsSmoothWittGeZeroModule K σ E] [Nontrivial E]
    (hhom : IsHomogeneousSmoothModule K σ E) (hl2 : 2 ≤ wittGeZeroHeight K σ E)
    {W : LieSubmodule K (Derivation K (MvPolynomial σ K) (MvPolynomial σ K))
      (LieModule.Induced K (wittGe K σ 0) E)}
    {ω : LieModule.Induced K (wittGe K σ 0) E} (hωW : ω ∈ W)
    (hmin_ht : ∀ w ∈ W, w ≠ 0 → wittInducedHt K σ E ω ≤ wittInducedHt K σ E w)
    (hmin_lth : ∀ w ∈ W, w ≠ 0 → wittInducedHt K σ E w = wittInducedHt K σ E ω →
      wittInducedLth K σ E ω ≤ wittInducedLth K σ E w)
    (hm_pos : 1 ≤ wittInducedHt K σ E ω)
    {y : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)}
    (hy : y ∈ wittPiece K σ ((wittGeZeroHeight K σ E : ℤ) - 1))
    {α : σ →₀ ℕ} (hα : α.degree = wittInducedHt K σ E ω)
    (hα_ne : wittInducedCoord K σ E ω α ≠ 0)
    (hyα : ⁅(⟨y, wittPiece_le_wittGe K σ (by omega) hy⟩ : wittGe K σ 0),
      wittInducedCoord K σ E ω α⁆ = 0)
    {γ : σ →₀ ℕ} (hγ : γ.degree = wittInducedHt K σ E ω) :
    ⁅(⟨y, wittPiece_le_wittGe K σ (by omega) hy⟩ : wittGe K σ 0),
      wittInducedCoord K σ E ω γ⁆ = 0 :=
  lie_coord_eq_zero_of_minimal_lth_of_inv hhom hl2 (P := W.toSubmodule)
    (fun _ _ _ hw ↦ W.lie_mem hw) hωW
    (fun w hw hpos ↦ hmin_ht w hw (fun h0 ↦ by subst h0; rw [wittInducedHt_zero] at hpos; omega))
    (fun w hw hpos hht ↦
      hmin_lth w hw (fun h0 ↦ by subst h0; rw [wittInducedHt_zero] at hpos; omega) hht)
    hm_pos hy hα hα_ne hyα hγ

private lemma lie_single_eq_zero_of_eq_zero [CharZero K] [IsSmoothWittGeZeroModule K σ E]
    [Nontrivial E] (hhom : IsHomogeneousSmoothModule K σ E) (hl2 : 2 ≤ wittGeZeroHeight K σ E)
    {P : Submodule K (WittInd K σ E)} (hP_inv : ∀ x ∈ wittGe K σ 0, ∀ w ∈ P, ⁅x, w⁆ ∈ P)
    {ω : WittInd K σ E} (hωP : ω ∈ P)
    (hmin_ht : ∀ w ∈ P, 1 ≤ wittInducedHt K σ E w → wittInducedHt K σ E ω ≤ wittInducedHt K σ E w)
    (hmin_lth : ∀ w ∈ P, 1 ≤ wittInducedHt K σ E w →
      wittInducedHt K σ E w = wittInducedHt K σ E ω →
      wittInducedLth K σ E ω ≤ wittInducedLth K σ E w)
    (hm_pos : 1 ≤ wittInducedHt K σ E ω)
    (hsum_eq : ∀ {x : WittDer K σ} (hx : x ∈ wittPiece K σ (wittGeZeroHeight K σ E : ℤ))
      {η : σ →₀ ℕ}, η.degree = wittInducedHt K σ E ω - 1 →
      ∑ i : σ, ((η i + 1 : ℕ) : K) • ⁅wittBrPderiv0 (le_trans (by decide) hl2) hx i,
        wittInducedCoord K σ E ω (η + Finsupp.single i 1)⁆ = 0)
    {i₀ : σ} {η : σ →₀ ℕ} (hη : η.degree = wittInducedHt K σ E ω - 1)
    (hη_ne : wittInducedCoord K σ E ω (η + Finsupp.single i₀ 1) ≠ 0)
    (j : σ) {α : σ →₀ ℕ} (hα : α.degree = wittInducedHt K σ E ω) :
    ⁅wittMon0 (K := K) (Finsupp.single i₀ (wittGeZeroHeight K σ E)) j (by simp; omega),
      wittInducedCoord K σ E ω α⁆ = 0 := by
  classical
  let x := derivationMonomial K (Finsupp.single i₀ (wittGeZeroHeight K σ E + 1)) j
  have hx : x ∈ wittPiece K σ (wittGeZeroHeight K σ E : ℤ) :=
    derivationMonomial_mem_wittPiece K σ (by simp) j
  have hsum := hsum_eq hx hη
  have hbr : ∀ i : σ, ⁅x, (pderiv i : WittDer K σ)⁆ =
      if i = i₀ then -(((wittGeZeroHeight K σ E + 1 : ℕ) : K)) •
        derivationMonomial K (Finsupp.single i₀ (wittGeZeroHeight K σ E)) j else 0 := fun i ↦ by
    dsimp only [x]; rw [← derivationMonomial_zero_eq_pderiv, derivationMonomial_lie]
    by_cases hi : i = i₀
    · subst i; rw [show Finsupp.single i₀ (wittGeZeroHeight K σ E + 1) - Finsupp.single i₀ 1 =
        Finsupp.single i₀ (wittGeZeroHeight K σ E) by ext k; by_cases hk : k = i₀ <;> simp [hk]]
      simp; module
    · simp [hi]
  have hterm : ∀ i : σ, wittBrPderiv0 (le_trans (by decide) hl2) hx i =
      if i = i₀ then -(((wittGeZeroHeight K σ E + 1 : ℕ) : K)) •
        wittMon0 (K := K) (Finsupp.single i₀ (wittGeZeroHeight K σ E)) j (by simp; omega)
      else 0 := fun i ↦ Subtype.ext (by
    by_cases hi : i = i₀
    · simp only [hi, ite_true]; change ⁅x, (pderiv i₀ : WittDer K σ)⁆ = _; rw [hbr i₀]; simp
    · simp only [hi, ite_false]; change ⁅x, (pderiv i : WittDer K σ)⁆ = _; rw [hbr i]; simp [hi])
  simp_rw [hterm] at hsum; rw [Finset.sum_eq_single i₀] at hsum
  · simp only [ite_true, neg_smul, neg_lie, smul_lie, smul_neg, neg_eq_zero] at hsum
    have hkill0 := (smul_eq_zero.mp ((smul_eq_zero.mp hsum).resolve_left
      (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)))).resolve_left
      (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
    exact lie_coord_eq_zero_of_minimal_lth_of_inv hhom hl2 hP_inv hωP hmin_ht hmin_lth hm_pos
      (derivationMonomial_mem_wittPiece K σ (by simp) j)
      (by rw [degree_add_single_one]; omega) hη_ne hkill0 hα
  · intro i _ hi; simp [ite_eq_right hi]
  · intro hnot; exact absurd (Finset.mem_univ i₀) hnot

/-- **Corollary 4.5**: under `[CharZero K]`, `2 ≤ ℓ_E`, minimal
`(ht(ω), lth(ω))` nonzero `ω ∈ W`, if `ω_{η + ε_{i₀}} ≠ 0` for `|η| = m - 1`, then
`(t_{i₀}^{ℓ_E} ∂_j) · ω_α = 0` for all `j : σ` and all `|α| = m`. -/
theorem lie_single_eq_zero_of_minimal [CharZero K] [IsSmoothWittGeZeroModule K σ E] [Nontrivial E]
    (hhom : IsHomogeneousSmoothModule K σ E) (hl2 : 2 ≤ wittGeZeroHeight K σ E)
    {W : LieSubmodule K (Derivation K (MvPolynomial σ K) (MvPolynomial σ K))
      (LieModule.Induced K (wittGe K σ 0) E)}
    {ω : LieModule.Induced K (wittGe K σ 0) E} (hωW : ω ∈ W) (hω0 : ω ≠ 0)
    (hmin_ht : ∀ w ∈ W, w ≠ 0 → wittInducedHt K σ E ω ≤ wittInducedHt K σ E w)
    (hmin_lth : ∀ w ∈ W, w ≠ 0 → wittInducedHt K σ E w = wittInducedHt K σ E ω →
      wittInducedLth K σ E ω ≤ wittInducedLth K σ E w)
    (hm_pos : 1 ≤ wittInducedHt K σ E ω)
    {i₀ : σ} {η : σ →₀ ℕ} (hη : η.degree = wittInducedHt K σ E ω - 1)
    (hη_ne : wittInducedCoord K σ E ω (η + Finsupp.single i₀ 1) ≠ 0)
    (j : σ) {α : σ →₀ ℕ} (hα : α.degree = wittInducedHt K σ E ω) :
    ⁅(⟨derivationMonomial K (Finsupp.single i₀ (wittGeZeroHeight K σ E)) j,
        derivationMonomial_mem_wittGe K σ (by simp; omega) j⟩ : wittGe K σ 0),
      wittInducedCoord K σ E ω α⁆ = 0 :=
  lie_single_eq_zero_of_eq_zero hhom hl2 (P := W.toSubmodule)
    (fun _ _ _ hw ↦ W.lie_mem hw) hωW
    (fun w hw hpos ↦ hmin_ht w hw (fun h0 ↦ by subst h0; rw [wittInducedHt_zero] at hpos; omega))
    (fun w hw hpos hht ↦
      hmin_lth w hw (fun h0 ↦ by subst h0; rw [wittInducedHt_zero] at hpos; omega) hht) hm_pos
    (fun {x} hx {η'} hη' ↦ sum_succ_lie_pderiv_eq_zero hhom (le_trans (by decide) hl2)
      hωW hω0 hmin_ht hm_pos hx hη')
    hη hη_ne j hα

omit [Fintype σ] in
private lemma lie_mem_submodule_of_forall_derivationMonomial [Finite σ] {r : ℕ}
    (M : Submodule K E) (u : E)
    (hmon : ∀ (k : ℕ) (γ : σ →₀ ℕ) (j : σ) (_hk : r ≤ k) (hγ : γ.degree = k + 1),
      ⁅wittMon0 (K := K) γ j (by omega), u⁆ ∈ M)
    (x : WittDer K σ) (hx : x ∈ wittGe K σ (r : ℤ)) :
    ⁅(⟨x, wittGe_antitone K σ (Int.natCast_nonneg r) hx⟩ : wittGe K σ 0), u⁆ ∈ M := by
  have hsplit : x ∈ ⨆ (k : ℤ) (_ : (r : ℤ) ≤ k), wittPiece K σ k := by
    rwa [← wittGe_eq_iSup_wittPiece K σ _]
  refine (Submodule.iSup_induction (p := fun k : ℤ ↦ ⨆ (_ : (r : ℤ) ≤ k), wittPiece K σ k)
    (motive := fun Q ↦ ∃ h0 : Q ∈ wittGe K σ 0, ⁅(⟨Q, h0⟩ : wittGe K σ 0), u⁆ ∈ M)
    hsplit (fun k Q hQ ↦ ?_)
    ⟨(wittGe K σ 0).zero_mem,
      by change ⁅(0 : wittGe K σ 0), u⁆ ∈ M; rw [zero_lie]; exact M.zero_mem⟩
    (fun Q₁ Q₂ ⟨h₁, m₁⟩ ⟨h₂, m₂⟩ ↦ ⟨(wittGe K σ 0).add_mem h₁ h₂, by
      change ⁅((⟨Q₁, h₁⟩ + ⟨Q₂, h₂⟩ : wittGe K σ 0)), u⁆ ∈ M
      rw [add_lie]; exact M.add_mem m₁ m₂⟩)).2
  refine Submodule.iSup_induction (p := fun (_ : (r : ℤ) ≤ k) ↦ wittPiece K σ k)
    (motive := fun Q ↦ ∃ h0 : Q ∈ wittGe K σ 0, ⁅(⟨Q, h0⟩ : wittGe K σ 0), u⁆ ∈ M)
    hQ (fun hk Q hQk ↦ ⟨wittPiece_le_wittGe K σ (by omega) hQk, ?_⟩)
    ⟨(wittGe K σ 0).zero_mem,
      by change ⁅(0 : wittGe K σ 0), u⁆ ∈ M; rw [zero_lie]; exact M.zero_mem⟩
    (fun Q₁ Q₂ ⟨h₁, m₁⟩ ⟨h₂, m₂⟩ ↦ ⟨(wittGe K σ 0).add_mem h₁ h₂, by
      change ⁅((⟨Q₁, h₁⟩ + ⟨Q₂, h₂⟩ : wittGe K σ 0)), u⁆ ∈ M
      rw [add_lie]; exact M.add_mem m₁ m₂⟩)
  have hspan : Q ∈ Submodule.span K {R | ∃ (γ : σ →₀ ℕ) (j : σ),
      (γ.degree : ℤ) = k + 1 ∧ R = derivationMonomial K γ j} := by
    rwa [← wittPiece_eq_span_derivationMonomial K σ k]
  induction hspan using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨γ, j, hγdeg, rfl⟩ := hx; lift k to ℕ using (by omega)
    exact hmon k γ j (by omega) (by omega)
  | zero => change ⁅(0 : wittGe K σ 0), u⁆ ∈ M; rw [zero_lie]; exact M.zero_mem
  | add Q₁ Q₂ hQ₁ hQ₂ ih₁ ih₂ =>
    have h₁k := (wittPiece_eq_span_derivationMonomial K σ k).ge hQ₁
    have h₂k := (wittPiece_eq_span_derivationMonomial K σ k).ge hQ₂
    change ⁅((⟨Q₁, wittPiece_le_wittGe K σ (by omega) h₁k⟩ +
      ⟨Q₂, wittPiece_le_wittGe K σ (by omega) h₂k⟩ : wittGe K σ 0)), u⁆ ∈ M
    rw [add_lie]; exact M.add_mem (ih₁ h₁k) (ih₂ h₂k)
  | smul c Q₁ hQ₁ ih₁ =>
    have h₁k := (wittPiece_eq_span_derivationMonomial K σ k).ge hQ₁
    change ⁅(c • (⟨Q₁, wittPiece_le_wittGe K σ (by omega) h₁k⟩ : wittGe K σ 0)), u⁆ ∈ M
    rw [smul_lie]; exact M.smul_mem c (ih₁ h₁k)

omit [Fintype σ] in
private lemma mem_wittGeZeroAnnSubmodule_of_forall_derivationMonomial [Finite σ]
    [IsSmoothWittGeZeroModule K σ E] [Nontrivial E]
    (hhom : IsHomogeneousSmoothModule K σ E) {r : ℕ} (hr : wittGeZeroHeight K σ E ≤ r + 1) (v : E)
    (hmon : ∀ (γ : σ →₀ ℕ) (j : σ) (hγ : γ.degree = r + 1),
      ⁅wittMon0 (K := K) γ j (by omega), v⁆ = 0) :
    v ∈ wittGeZeroAnnSubmodule K σ E r := by
  rw [mem_wittGeZeroAnnSubmodule_iff]; intro D hD
  have hmem := lie_mem_submodule_of_forall_derivationMonomial (⊥ : Submodule K E) v
    (fun k γ j hk hγdeg ↦ by
      rw [Submodule.mem_bot]; by_cases hkr : k = r
      · subst hkr; exact hmon γ j hγdeg
      · have hv_ann : v ∈ wittGeZeroAnnSubmodule K σ E (wittGeZeroHeight K σ E) := by
          rw [(isHomogeneousSmoothModule_iff K σ E).mp hhom]; trivial
        exact (mem_wittGeZeroAnnSubmodule_iff K σ E).mp hv_ann _
          (derivationMonomial_mem_wittGe K σ (by simp [hγdeg]; omega) j)) D.1 hD
  rwa [Submodule.mem_bot] at hmem

private lemma wittInducedHt_eq_zero_of_wittGe_zero_inv [CharZero K]
    [IsSmoothWittGeZeroModule K σ E] [Nontrivial E]
    (hhom : IsHomogeneousSmoothModule K σ E) (hl2 : 2 ≤ wittGeZeroHeight K σ E)
    (P : Submodule K (WittInd K σ E)) (hP_inv : ∀ x ∈ wittGe K σ 0, ∀ w ∈ P, ⁅x, w⁆ ∈ P)
    (hP_sum : ∀ {ω : WittInd K σ E}, ω ∈ P → 1 ≤ wittInducedHt K σ E ω →
      (∀ w ∈ P, 1 ≤ wittInducedHt K σ E w → wittInducedHt K σ E ω ≤ wittInducedHt K σ E w) →
      ∀ {x : WittDer K σ} (hx : x ∈ wittPiece K σ (wittGeZeroHeight K σ E : ℤ))
        {η : σ →₀ ℕ}, η.degree = wittInducedHt K σ E ω - 1 →
        ∑ i : σ, ((η i + 1 : ℕ) : K) • ⁅wittBrPderiv0 (le_trans (by decide) hl2) hx i,
          wittInducedCoord K σ E ω (η + Finsupp.single i 1)⁆ = 0) :
    ∀ w ∈ P, wittInducedHt K σ E w = 0 := by
  classical
  intro w₀ hw₀; by_contra hpos0
  let S_ht : Set ℕ := {k | ∃ w ∈ P, 1 ≤ wittInducedHt K σ E w ∧ wittInducedHt K σ E w = k}
  have hS_ht : S_ht.Nonempty := ⟨wittInducedHt K σ E w₀, w₀, hw₀, Nat.pos_of_ne_zero hpos0, rfl⟩
  let m : ℕ := Nat.find hS_ht
  let S_lth : Set ℕ := {l | ∃ w ∈ P, 1 ≤ wittInducedHt K σ E w ∧
    wittInducedHt K σ E w = m ∧ wittInducedLth K σ E w = l}
  have hS_lth : S_lth.Nonempty := by
    obtain ⟨w, hwP, hpos, hht⟩ := Nat.find_spec hS_ht
    exact ⟨wittInducedLth K σ E w, w, hwP, hpos, hht, rfl⟩
  obtain ⟨ω, hωP, hm_pos, hω_ht, hω_lth⟩ := Nat.find_spec hS_lth
  have hmin_ht : ∀ w ∈ P, 1 ≤ wittInducedHt K σ E w →
      wittInducedHt K σ E ω ≤ wittInducedHt K σ E w := by
    rw [hω_ht]; exact fun w hwP hpos ↦ Nat.find_min' hS_ht ⟨w, hwP, hpos, rfl⟩
  have hmin_lth : ∀ w ∈ P, 1 ≤ wittInducedHt K σ E w →
      wittInducedHt K σ E w = wittInducedHt K σ E ω →
      wittInducedLth K σ E ω ≤ wittInducedLth K σ E w := fun w hwP hpos hht ↦ by
    rw [hω_lth]; exact Nat.find_min' hS_lth ⟨w, hwP, hpos, hht.trans hω_ht, rfl⟩
  have hω0 : ω ≠ 0 := fun h0 ↦ by subst h0; rw [wittInducedHt_zero] at hm_pos; omega
  obtain ⟨β, hβsupp, hβdeg⟩ := (wittInducedSupport K σ E ω).exists_mem_eq_sup
    (wittInducedSupport_nonempty hω0) Finsupp.degree
  have hβm : β.degree = wittInducedHt K σ E ω := by rw [wittInducedHt_def]; exact hβdeg.symm
  have hβ_ne : wittInducedCoord K σ E ω β ≠ 0 := by
    rw [wittInducedSupport_def] at hβsupp; exact Finsupp.mem_support_iff.mp hβsupp
  obtain ⟨i₀, _, η, hηβ, hηdeg0⟩ := exists_sub_single_one_of_ne_zero
    (fun h0 : β = 0 ↦ by subst h0; simp at hβm; omega)
  have hηdeg : η.degree = wittInducedHt K σ E ω - 1 := by rw [← hβm]; omega
  let lE := wittGeZeroHeight K σ E
  have hlE2 : 2 ≤ lE := hl2
  have hclaim : ∀ (d : ℕ) (γ : σ →₀ ℕ) (hγdeg : γ.degree = lE), lE - γ i₀ = d →
      ∀ (j : σ) (α : σ →₀ ℕ), α.degree = wittInducedHt K σ E ω →
        ⁅wittMon0 (K := K) γ j (by rw [hγdeg]; omega), wittInducedCoord K σ E ω α⁆ = 0 := by
    intro d; induction d with
    | zero =>
      intro γ hγdeg hγd j α hα; dsimp only [lE] at hγdeg hγd hlE2 ⊢
      have hγi₀_pos : 1 ≤ γ i₀ := by omega
      have hγeq : γ = Finsupp.single i₀ (wittGeZeroHeight K σ E) := by
        ext c; by_cases hc : c = i₀
        · have := Finset.single_le_sum (f := fun z ↦ γ z) (fun _ _ ↦ Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hγi₀_pos))
          change γ i₀ ≤ γ.degree at this; rw [hc, Finsupp.single_eq_same]; omega
        · rw [Finsupp.single_eq_of_ne hc]; by_contra hnz
          have hmem : ({i₀, c} : Finset σ) ⊆ γ.support := fun z hz ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl
            · exact Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hγi₀_pos)
            · exact Finsupp.mem_support_iff.mpr hnz
          have hsum_ge := Finset.sum_le_sum_of_subset (f := fun z ↦ γ z) hmem
          rw [Finset.sum_pair (Ne.symm hc)] at hsum_ge
          have := Nat.pos_of_ne_zero hnz; change γ i₀ + γ c ≤ γ.degree at hsum_ge; omega
      subst hγeq
      exact lie_single_eq_zero_of_eq_zero hhom hl2 hP_inv hωP hmin_ht hmin_lth hm_pos
        (hP_sum hωP hm_pos hmin_ht) hηdeg (by rwa [hηβ]) j hα
    | succ d ih =>
      intro γ hγdeg hγd j α hα
      let x := derivationMonomial K (γ + Finsupp.single i₀ 1) j
      have hx : x ∈ wittPiece K σ (wittGeZeroHeight K σ E : ℤ) :=
        derivationMonomial_mem_wittPiece K σ (by simp [hγdeg, lE]) j
      have hsum := hP_sum hωP hm_pos hmin_ht hx hηdeg
      have hbr : ∀ i : σ, ⁅x, (pderiv i : WittDer K σ)⁆ =
          -(((γ + Finsupp.single i₀ 1 : σ →₀ ℕ) i : K)) •
            derivationMonomial K (γ + Finsupp.single i₀ 1 - Finsupp.single i 1) j := fun i ↦ by
        dsimp only [x]; rw [← derivationMonomial_zero_eq_pderiv, derivationMonomial_lie]
        simp; module
      have hterm_other : ∀ i : σ, i ≠ i₀ →
          ⁅wittBrPderiv0 (le_trans (by decide) hl2) hx i,
            wittInducedCoord K σ E ω (η + Finsupp.single i 1)⁆ = 0 := fun i hi ↦ by
        by_cases hγi : γ i = 0
        · rw [show wittBrPderiv0 (le_trans (by decide) hl2) hx i = 0 from Subtype.ext (by
            change ⁅x, (pderiv i : WittDer K σ)⁆ = 0
            rw [hbr i, Finsupp.add_apply, Finsupp.single_eq_of_ne hi, hγi]; simp), zero_lie]
        · let γ' : σ →₀ ℕ := γ + Finsupp.single i₀ 1 - Finsupp.single i 1
          have hadd_pos : (γ + Finsupp.single i₀ 1 : σ →₀ ℕ) i ≠ 0 := by
            rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hi, add_zero]; exact hγi
          have h1 := degree_sub_single_one_of_ne_zero hadd_pos
          have h2 := degree_add_single_one γ i₀
          have hγ'deg : γ'.degree = lE := by dsimp only [γ'] at h1 ⊢; omega
          have hγ'i₀ : γ' i₀ = γ i₀ + 1 := by dsimp only [γ']; simp [hi.symm]
          have hkill_γ' := ih γ' hγ'deg (by omega) j (η + Finsupp.single i 1)
            (by rw [degree_add_single_one]; omega)
          rw [show wittBrPderiv0 (le_trans (by decide) hl2) hx i =
              -(((γ + Finsupp.single i₀ 1 : σ →₀ ℕ) i : K)) •
                wittMon0 (K := K) γ' j (by rw [hγ'deg]; omega) from Subtype.ext (hbr i),
            smul_lie, hkill_γ', smul_zero]
      rw [Finset.sum_eq_single i₀] at hsum
      · rw [show wittBrPderiv0 (le_trans (by decide) hl2) hx i₀ =
            -(((γ i₀ + 1 : ℕ) : K)) • wittMon0 (K := K) γ j (by rw [hγdeg]; omega) from
          Subtype.ext (by
            change ⁅x, (pderiv i₀ : WittDer K σ)⁆ = _
            rw [hbr i₀, Finsupp.add_apply, Finsupp.single_eq_same, add_tsub_cancel_right]; rfl),
          neg_smul, neg_lie, smul_lie, smul_neg, neg_eq_zero, hηβ] at hsum
        have hkillβ := (smul_eq_zero.mp ((smul_eq_zero.mp hsum).resolve_left
          (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)))).resolve_left
          (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
        exact lie_coord_eq_zero_of_minimal_lth_of_inv hhom hl2 hP_inv hωP hmin_ht hmin_lth hm_pos
          (derivationMonomial_mem_wittPiece K σ (by simp [hγdeg, lE]) j) hβm hβ_ne hkillβ hα
      · intro i _ hi; rw [hterm_other i hi, smul_zero]
      · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
  have hmem_prev := mem_wittGeZeroAnnSubmodule_of_forall_derivationMonomial hhom
    (by change lE ≤ lE - 1 + 1; omega) (wittInducedCoord K σ E ω β)
    (fun γ j hγdeg ↦ hclaim (lE - γ i₀) γ (by omega) rfl j β hβm)
  rw [wittGeZeroAnnSubmodule_eq_bot_of_lt_wittGeZeroHeight K σ E (by omega : lE - 1 < lE),
    LieSubmodule.mem_bot] at hmem_prev
  exact hβ_ne hmem_prev

end FintypeSection

section FiniteSection

variable {K : Type*} {σ : Type*} {E : Type*} [Field K] [Finite σ] [AddCommGroup E] [Module K E]
  [LieRingModule (wittGe K σ 0) E] [LieModule K (wittGe K σ 0) E]

omit [Finite σ] in
private lemma isIrreducible_of_equiv {L M₁ M₂ : Type*} [LieRing L]
    [AddCommGroup M₁] [Module K M₁] [LieRingModule L M₁] [Nontrivial M₁]
    [AddCommGroup M₂] [Module K M₂] [LieRingModule L M₂]
    [LieModule.IsIrreducible K L M₂] (ψ : M₁ ≃ₗ⁅K,L⁆ M₂) :
    LieModule.IsIrreducible K L M₁ := by
  refine LieModule.IsIrreducible.mk fun W hW ↦ ?_
  have hmap_ne : W.map (ψ : M₁ →ₗ⁅K,L⁆ M₂) ≠ ⊥ := by
    obtain ⟨w, hwW, hw0⟩ : ∃ w ∈ W, w ≠ 0 := by
      by_contra h; push Not at h; exact hW ((LieSubmodule.eq_bot_iff _).mpr h)
    intro hbot
    have hmem : ψ w ∈ W.map (ψ : M₁ →ₗ⁅K,L⁆ M₂) := (LieSubmodule.mem_map _).mpr ⟨w, hwW, rfl⟩
    rw [hbot, LieSubmodule.mem_bot] at hmem; exact hw0 (ψ.injective (hmem.trans (map_zero ψ).symm))
  have hmap_top : W.map (ψ : M₁ →ₗ⁅K,L⁆ M₂) = ⊤ :=
    (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left hmap_ne
  rw [eq_top_iff]; intro x _
  obtain ⟨w, hwW, hwx⟩ := (LieSubmodule.mem_map _).mp (by rw [hmap_top]; trivial : ψ x ∈ _)
  rwa [← ψ.injective hwx]

/-- **Proposition 4.6**: over `[Field K] [CharZero K]`, for any
homogeneous smooth `𝔤_{≥ 0}`-module `E` with `2 ≤ ℓ_E`, every nonzero `W_σ(K)`-submodule `W` of
`LieModule.Induced K (wittGe K σ 0) E` intersects `E = range (Induced.of)` nontrivially. -/
theorem comap_induced_of_ne_bot [CharZero K] [IsSmoothWittGeZeroModule K σ E] [Nontrivial E]
    (hhom : IsHomogeneousSmoothModule K σ E) (hl2 : 2 ≤ wittGeZeroHeight K σ E)
    (W : LieSubmodule K (Derivation K (MvPolynomial σ K) (MvPolynomial σ K))
      (LieModule.Induced K (wittGe K σ 0) E))
    (hW : W ≠ ⊥) :
    ∃ e : E, e ≠ 0 ∧ LieModule.Induced.of K (wittGe K σ 0) E e ∈ W := by
  let _ : Fintype σ := Fintype.ofFinite σ
  by_contra hnone; push Not at hnone
  have hht0 := wittInducedHt_eq_zero_of_wittGe_zero_inv hhom hl2 W.toSubmodule
    (fun _ _ _ hw ↦ W.lie_mem hw)
    (fun {ω} hωW hm_pos hmin_ht {x} hx {η} hη ↦
      sum_succ_lie_pderiv_eq_zero hhom (le_trans (by decide) hl2) hωW
        (fun h0 ↦ by subst h0; rw [wittInducedHt_zero] at hm_pos; omega)
        (fun w hwW hw0 ↦ hmin_ht w hwW (Nat.pos_of_ne_zero fun hz ↦ by
          obtain ⟨e, he⟩ := wittInducedHt_eq_zero_iff.mp hz
          by_cases he0 : e = 0
          · exact hw0 (by rw [← he, he0, map_zero])
          · exact hnone e he0 (he ▸ hwW))) hm_pos hx hη)
  obtain ⟨w, hwW, hw0⟩ : ∃ w ∈ W, w ≠ 0 := by
    by_contra h; push Not at h; exact hW ((LieSubmodule.eq_bot_iff _).mpr h)
  obtain ⟨e, he⟩ := wittInducedHt_eq_zero_iff.mp (hht0 w hwW)
  by_cases he0 : e = 0
  · exact hw0 (by rw [← he, he0, map_zero])
  · exact hnone e he0 (he ▸ hwW)

/-- **Theorem 4.7**: over `[Field K] [CharZero K]` with
finite `σ`, if `E` is a simple smooth `𝔤_{≥ 0}`-module with `2 ≤ ℓ_E`, then the induced
`W_σ(K)`-module `LieModule.Induced K (wittGe K σ 0) E` is a simple smooth `W_σ(K)`-module of
height `ℓ_E` whose `ℓ_E`-annihilator submodule equals `range (Induced.of)`. -/
theorem isIrreducible_induced_of_two_le_wittGeZeroHeight [CharZero K]
    [IsSmoothWittGeZeroModule K σ E] [Nontrivial E] [LieModule.IsIrreducible K (wittGe K σ 0) E]
    (hl2 : 2 ≤ wittGeZeroHeight K σ E) :
    LieModule.IsIrreducible K (Derivation K (MvPolynomial σ K) (MvPolynomial σ K))
        (LieModule.Induced K (wittGe K σ 0) E) ∧
      IsSmoothWittModule K σ (LieModule.Induced K (wittGe K σ 0) E) ∧
      (wittAnnSubmodule K σ (LieModule.Induced K (wittGe K σ 0) E)
          (wittGeZeroHeight K σ E)).toSubmodule =
        LinearMap.range (LieModule.Induced.of K (wittGe K σ 0) E).toLinearMap ∧
      ∀ (_ : Nontrivial (LieModule.Induced K (wittGe K σ 0) E)),
        wittHeight K σ (LieModule.Induced K (wittGe K σ 0) E) = wittGeZeroHeight K σ E := by
  let _ : Fintype σ := Fintype.ofFinite σ
  have hhom := isHomogeneousSmoothModule_of_isIrreducible K σ E
  have hof_inj := LieModule.Induced.of_injective_of_isCompl (E := E) (wittNegOne K σ)
    (isCompl_wittNegOne_wittGe_zero K σ)
  have hirr : LieModule.IsIrreducible K (WittDer K σ) (WittInd K σ E) := by
    have : Nontrivial (WittInd K σ E) := Function.Injective.nontrivial hof_inj
    refine LieModule.IsIrreducible.mk fun W hW ↦ ?_
    obtain ⟨e₀, he₀, he₀W⟩ := comap_induced_of_ne_bot hhom hl2 W hW
    let N : LieSubmodule K (wittGe K σ 0) E :=
      { carrier := { e | LieModule.Induced.of K (wittGe K σ 0) E e ∈ W }
        add_mem' := fun {a b} ha hb ↦ by
          change LieModule.Induced.of K (wittGe K σ 0) E (a + b) ∈ W
          rw [map_add]; exact W.add_mem ha hb
        zero_mem' := by simp
        smul_mem' := fun c {a} ha ↦ by
          change LieModule.Induced.of K (wittGe K σ 0) E (c • a) ∈ W
          rw [map_smul]; exact W.smul_mem c ha
        lie_mem := fun {x a} ha ↦ by
          change LieModule.Induced.of K (wittGe K σ 0) E ⁅x, a⁆ ∈ W
          rw [← LieModule.Induced.lie_of]; exact W.lie_mem ha }
    have hN_ne : N ≠ ⊥ := fun hbot ↦ he₀ (by
      have hm : e₀ ∈ N := he₀W; rwa [hbot, LieSubmodule.mem_bot] at hm)
    have hN_top : N = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top N).resolve_left hN_ne
    rw [eq_top_iff, ← LieModule.Induced.lieSpan_range_of_eq_top K (wittGe K σ 0) E,
      LieSubmodule.lieSpan_le]
    rintro _ ⟨e, rfl⟩; change e ∈ N; rw [hN_top]; trivial
  have hann_eq : (wittAnnSubmodule K σ (WittInd K σ E) (wittGeZeroHeight K σ E)).toSubmodule =
      LinearMap.range (LieModule.Induced.of K (wittGe K σ 0) E).toLinearMap := by
    let lE := wittGeZeroHeight K σ E; apply le_antisymm
    · intro w hw; rw [← wittInducedHt_eq_zero_iff]
      exact wittInducedHt_eq_zero_of_wittGe_zero_inv hhom hl2
        (wittAnnSubmodule K σ (WittInd K σ E) lE).toSubmodule
        (fun x hx _ hw' ↦ (wittAnnSubmodule K σ (WittInd K σ E) lE).lie_mem (x := ⟨x, hx⟩) hw')
        (fun {ω} hω hm_pos _ {x} hx {η} hη ↦ sum_succ_lie_pderiv_eq_zero_of_two_le hhom hl2 hm_pos
          hx ((mem_wittAnnSubmodule_iff K σ _).mp hω x (wittPiece_le_wittGe K σ le_rfl hx)) hη) w hw
    · rintro _ ⟨e, rfl⟩; rw [LieSubmodule.mem_toSubmodule, mem_wittAnnSubmodule_iff]
      exact fun x hx ↦ lie_of_eq_zero_of_ge_wittGeZeroHeight hhom le_rfl hx e
  refine ⟨hirr, inferInstance, hann_eq, fun _ ↦ ?_⟩
  rw [wittHeight_eq_iff]; refine ⟨?_, fun k hk ↦ ?_⟩
  · intro hbot; obtain ⟨e, he⟩ := exists_ne (0 : E)
    have hmem : LieModule.Induced.of K (wittGe K σ 0) E e ∈
        wittAnnSubmodule K σ (WittInd K σ E) (wittGeZeroHeight K σ E) := by
      rw [← LieSubmodule.mem_toSubmodule, hann_eq]; exact ⟨e, rfl⟩
    rw [hbot, LieSubmodule.mem_bot] at hmem; exact he (hof_inj (hmem.trans (map_zero _).symm))
  · by_contra hne
    obtain ⟨w, hw_mem, hw0⟩ : ∃ w ∈ wittAnnSubmodule K σ (WittInd K σ E) k, w ≠ 0 := by
      by_contra h; push Not at h; exact hne ((LieSubmodule.eq_bot_iff _).mpr h)
    have hw_top : w ∈ (wittAnnSubmodule K σ (WittInd K σ E) (wittGeZeroHeight K σ E)).toSubmodule :=
      wittAnnSubmodule_mono K σ _ (le_of_lt hk) hw_mem
    rw [hann_eq] at hw_top; obtain ⟨e, rfl⟩ := hw_top
    have he_ann : e ∈ wittGeZeroAnnSubmodule K σ E k := by
      rw [mem_wittGeZeroAnnSubmodule_iff]; intro x hx; apply hof_inj
      rw [← LieModule.Induced.lie_of, map_zero]
      exact (mem_wittAnnSubmodule_iff K σ _).mp hw_mem x.1 hx
    rw [wittGeZeroAnnSubmodule_eq_bot_of_lt_wittGeZeroHeight K σ E hk,
      LieSubmodule.mem_bot] at he_ann
    exact hw0 (by rw [he_ann, map_zero])

/-- Simplicity of the induced `W_σ(K)`-module `LieModule.Induced K (wittGe K σ 0) E` implies
simplicity of `E` as a `𝔤_{≥ 0}`-module. -/
theorem isIrreducible_of_isIrreducible_induced
    (hirr_ind : LieModule.IsIrreducible K (Derivation K (MvPolynomial σ K) (MvPolynomial σ K))
      (LieModule.Induced K (wittGe K σ 0) E)) :
    LieModule.IsIrreducible K (wittGe K σ 0) E := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  have : Nontrivial E := by
    have := LieModule.nontrivial_of_isIrreducible K (WittDer K σ) (WittInd K σ E)
    obtain ⟨w₁, w₂, hne⟩ := exists_pair_ne (WittInd K σ E)
    obtain ⟨α, hα⟩ : ∃ α, wittInducedCoord K σ E w₁ α ≠ wittInducedCoord K σ E w₂ α := by
      by_contra hall; push Not at hall
      exact hne ((wittInducedCoord K σ E).injective (Finsupp.ext hall))
    exact ⟨⟨wittInducedCoord K σ E w₁ α, wittInducedCoord K σ E w₂ α, hα⟩⟩
  refine LieModule.IsIrreducible.mk fun N hN ↦ ?_
  have hpderiv_mem : ∀ (i : σ) (w : WittInd K σ E), (∀ α, wittInducedCoord K σ E w α ∈ N) →
      ∀ α, wittInducedCoord K σ E ⁅(pderiv i : WittDer K σ), w⁆ α ∈ N := fun i w hw α ↦ by
    rw [show ⁅(pderiv i : WittDer K σ), w⁆ = ∑ β ∈ wittInducedSupport K σ E w,
        wittInducedEquiv K σ E (Finsupp.single (β + Finsupp.single i 1)
          (wittInducedCoord K σ E w β)) by
      conv_lhs => arg 2; rw [wittInduced_eq_sum_support w]
      rw [lie_sum]; simp_rw [lie_pderiv_wittInducedEquiv_single], map_sum, finsupp_sum_apply_ind]
    refine Submodule.sum_mem _ fun β _ ↦ ?_
    rw [wittInducedCoord_equiv, Finsupp.single_apply]
    split_ifs
    · exact hw β
    · exact N.zero_mem
  have hneg_mem : ∀ (a : WittDer K σ) (ha : a ∈ wittNegOne K σ) (w : WittInd K σ E),
      (∀ α, wittInducedCoord K σ E w α ∈ N) → ∀ α, wittInducedCoord K σ E ⁅a, w⁆ α ∈ N :=
    fun a ha w hw α ↦ by
      rw [show a = ∑ j : σ, ((wittNegOneBasis K σ).repr ⟨a, ha⟩ j) • (pderiv j : WittDer K σ) by
        simpa [wittNegOneBasis_apply] using
          congrArg (wittNegOne K σ).subtype ((wittNegOneBasis K σ).sum_repr ⟨a, ha⟩).symm,
        sum_lie, map_sum, finsupp_sum_apply_ind]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      rw [wittInd_smul_lie, map_smul, Finsupp.smul_apply]; exact N.smul_mem _ (hpderiv_mem j w hw α)
  have hge_single : ∀ (d : ℕ) (β : σ →₀ ℕ), β.degree = d → ∀ u ∈ N, ∀ y ∈ wittGe K σ 0,
      ∀ α, wittInducedCoord K σ E ⁅y, wittInducedEquiv K σ E (Finsupp.single β u)⁆ α ∈ N := by
    intro d; induction d with
    | zero =>
      intro β hβ u hu y hy α; rw [(Finsupp.degree_eq_zero_iff β).mp hβ]
      rw [wittInducedEquiv_single_zero]
      change wittInducedCoord K σ E
        ⁅((⟨y, hy⟩ : wittGe K σ 0) : WittDer K σ), LieModule.Induced.of K (wittGe K σ 0) E u⁆ α ∈ N
      rw [LieModule.Induced.lie_of, wittInducedCoord_of, Finsupp.single_apply]
      split_ifs
      · exact N.lie_mem hu
      · exact N.zero_mem
    | succ d ih =>
      intro β hβ u hu y hy α
      obtain ⟨i, _, γ, hγα, hγdeg⟩ :=
        exists_sub_single_one_of_ne_zero (fun h : β = 0 ↦ by subst h; simp at hβ)
      rw [← hγα, ← lie_pderiv_wittInducedEquiv_single, leibniz_lie, map_add, Finsupp.add_apply]
      have hsplit : ⁅y, (pderiv i : WittDer K σ)⁆ ∈
          (wittNegOne K σ : Submodule K _) ⊔ (wittGe K σ 0 : Submodule K _) := by
        rw [(isCompl_wittNegOne_wittGe_zero K σ).codisjoint.eq_top]; trivial
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hsplit
      refine N.add_mem ?_ (hpderiv_mem i _ (ih γ (by omega) u hu y hy) α)
      rw [← hab, add_lie, map_add, Finsupp.add_apply]
      refine N.add_mem (hneg_mem a ha _ (fun δ ↦ ?_) α) (ih γ (by omega) u hu b hb α)
      rw [wittInducedCoord_equiv, Finsupp.single_apply]
      split_ifs
      · exact hu
      · exact N.zero_mem
  let W : LieSubmodule K (WittDer K σ) (WittInd K σ E) :=
    { carrier := { w | ∀ α : σ →₀ ℕ, wittInducedCoord K σ E w α ∈ N }
      add_mem' := fun {w₁ w₂} h₁ h₂ α ↦ by
        rw [map_add, Finsupp.add_apply]; exact N.add_mem (h₁ α) (h₂ α)
      zero_mem' := fun α ↦ by simp
      smul_mem' := fun c {w} hw α ↦ by
        rw [map_smul, Finsupp.smul_apply]; exact N.smul_mem c (hw α)
      lie_mem := fun {x w} hw α ↦ by
        have hsplit : x ∈ (wittNegOne K σ : Submodule K _) ⊔ (wittGe K σ 0 : Submodule K _) := by
          rw [(isCompl_wittNegOne_wittGe_zero K σ).codisjoint.eq_top]; trivial
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hsplit
        rw [add_lie, map_add, Finsupp.add_apply]
        refine N.add_mem (hneg_mem a ha w hw α) ?_
        rw [show ⁅b, w⁆ = ∑ β ∈ wittInducedSupport K σ E w,
            ⁅b, wittInducedEquiv K σ E (Finsupp.single β (wittInducedCoord K σ E w β))⁆ by
          conv_lhs => arg 2; rw [wittInduced_eq_sum_support w]
          rw [lie_sum], map_sum, finsupp_sum_apply_ind]
        exact Submodule.sum_mem _ fun β _ ↦ hge_single β.degree β rfl _ (hw β) b hb α }
  have hW_ne : W ≠ ⊥ := by
    obtain ⟨u, huN, hu0⟩ : ∃ u ∈ N, u ≠ 0 := by
      by_contra h; push Not at h; exact hN ((LieSubmodule.eq_bot_iff _).mpr h)
    intro hbot; have hmem : LieModule.Induced.of K (wittGe K σ 0) E u ∈ W := fun α ↦ by
      rw [wittInducedCoord_of, Finsupp.single_apply]
      split_ifs
      · exact huN
      · exact N.zero_mem
    rw [hbot, LieSubmodule.mem_bot] at hmem
    exact hu0 (LieModule.Induced.of_injective_of_isCompl (wittNegOne K σ)
      (isCompl_wittNegOne_wittGe_zero K σ) (hmem.trans (map_zero _).symm))
  have hW_top : W = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top W).resolve_left hW_ne
  rw [eq_top_iff]; intro e _
  have hmem : LieModule.Induced.of K (wittGe K σ 0) E e ∈ W := by rw [hW_top]; trivial
  have h0 := hmem 0; rwa [wittInducedCoord_of, Finsupp.single_eq_same] at h0

omit [Finite σ] in
private def inducedLiftEquivOfComapNeBot {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (WittDer K σ) V] [LieModule K (WittDer K σ) V]
    [LieModule.IsIrreducible K (WittDer K σ) V] (E₀ : LieSubmodule K (wittGe K σ 0) V)
    [Nontrivial E₀]
    (hcomap : ∀ (W : LieSubmodule K (WittDer K σ) (WittInd K σ E₀)),
      W ≠ ⊥ → ∃ e : E₀, e ≠ 0 ∧ LieModule.Induced.of K (wittGe K σ 0) E₀ e ∈ W) :
    WittInd K σ E₀ ≃ₗ⁅K, WittDer K σ⁆ V :=
  let π : WittInd K σ E₀ →ₗ⁅K, WittDer K σ⁆ V := LieModule.Induced.lift E₀.incl
  have hincl_ne : E₀.incl ≠ 0 := by
    obtain ⟨v, hv⟩ := exists_ne (0 : E₀)
    exact fun hz ↦ hv (Subtype.ext (congrArg (fun f : E₀ →ₗ⁅K, wittGe K σ 0⁆ V ↦ f v) hz))
  have hinj : Function.Injective π := by
    rw [injective_iff_map_eq_zero]; intro w hw; by_contra hw0
    obtain ⟨e, he0, he_mem⟩ := hcomap π.ker (fun hbot ↦ hw0 (by
      have hm : w ∈ π.ker := hw; rwa [hbot, LieSubmodule.mem_bot] at hm))
    rw [LieModuleHom.mem_ker] at he_mem
    change LieModule.Induced.lift E₀.incl (LieModule.Induced.of K (wittGe K σ 0) E₀ e) = 0 at he_mem
    rw [LieModule.Induced.lift_of] at he_mem; exact he0 (Subtype.ext he_mem)
  { LinearEquiv.ofBijective π.toLinearMap
      ⟨hinj, LieModule.Induced.surjective_lift_of_isIrreducible E₀.incl hincl_ne⟩ with
    map_lie' := @π.map_lie }

section MainResults

variable {V : Type*} [AddCommGroup V] [Module K V]
  [LieRingModule (Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) V]
  [LieModule K (Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) V]

/-- **Theorem 4.8, canonical isomorphism**: for a simple smooth
`W_σ(K)`-module `V` with `2 ≤ ℓ_V`, the canonical induction map
`LieModule.Induced.lift (wittAnnSubmodule K σ V (wittHeight K σ V)).incl` is a `W_σ(K)`-module
isomorphism `LieModule.Induced K (wittGe K σ 0) V^{(ℓ_V)} ≃ₗ⁅K, W_σ(K)⁆ V`. -/
def inducedWittAnnEquiv [CharZero K]
    [LieModule.IsIrreducible K (Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) V]
    [IsSmoothWittModule K σ V] [Nontrivial V] (hl2 : 2 ≤ wittHeight K σ V) :
    LieModule.Induced K (wittGe K σ 0) (wittAnnSubmodule K σ V (wittHeight K σ V)) ≃ₗ⁅K,
      Derivation K (MvPolynomial σ K) (MvPolynomial σ K)⁆ V :=
  inducedLiftEquivOfComapNeBot (wittAnnSubmodule K σ V (wittHeight K σ V))
    (comap_induced_of_ne_bot (isHomogeneousSmoothModule_wittAnnSubmodule_wittHeight K σ V)
      (by rwa [wittGeZeroHeight_wittAnnSubmodule_wittHeight]))

/-- **Theorem 4.8**: for a simple smooth `W_σ(K)`-module `V` with
`2 ≤ ℓ_V`, the `𝔤_{≥ 0}`-module `V^{(ℓ_V)}` is simple and
`V ≅ LieModule.Induced K (wittGe K σ 0) V^{(ℓ_V)}` as `W_σ(K)`-modules. -/
theorem isIrreducible_wittAnnSubmodule_and_induced_equiv [CharZero K]
    [LieModule.IsIrreducible K (Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) V]
    [IsSmoothWittModule K σ V] [Nontrivial V] (hl2 : 2 ≤ wittHeight K σ V) :
    LieModule.IsIrreducible K (wittGe K σ 0) (wittAnnSubmodule K σ V (wittHeight K σ V)) ∧
      Nonempty (LieModule.Induced K (wittGe K σ 0) (wittAnnSubmodule K σ V (wittHeight K σ V)) ≃ₗ⁅K,
        Derivation K (MvPolynomial σ K) (MvPolynomial σ K)⁆ V) := by
  let ψ := inducedWittAnnEquiv hl2
  have : Nontrivial (WittInd K σ (wittAnnSubmodule K σ V (wittHeight K σ V))) :=
    ψ.symm.injective.nontrivial
  have hirr : LieModule.IsIrreducible K (WittDer K σ)
      (WittInd K σ (wittAnnSubmodule K σ V (wittHeight K σ V))) := isIrreducible_of_equiv ψ
  exact ⟨isIrreducible_of_isIrreducible_induced hirr, ⟨ψ⟩⟩

end MainResults

end FiniteSection

private lemma finsupp_fin1_eq_single (γ : Fin 1 →₀ ℕ) :
    γ = Finsupp.single (0 : Fin 1) γ.degree := by
  have hdeg : γ.degree = γ 0 := by
    have hsum : ∑ i ∈ γ.support, γ i = ∑ i : Fin 1, γ i :=
      Finset.sum_subset (Finset.subset_univ _) fun _ _ hj ↦ Finsupp.notMem_support_iff.mp hj
    change ∑ i ∈ γ.support, γ i = γ 0; rw [hsum, Finset.univ_unique, Finset.sum_singleton]; rfl
  refine Finsupp.ext fun i ↦ ?_; obtain rfl := Subsingleton.elim i 0
  rw [hdeg, Finsupp.single_eq_same]

private lemma lie_h0_eq_zero_fin1 {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    [LieRingModule (wittGe K (Fin 1) 0) E] [LieModule K (wittGe K (Fin 1) 0) E]
    [IsSmoothWittGeZeroModule K (Fin 1) E] [Nontrivial E]
    (hhom : IsHomogeneousSmoothModule K (Fin 1) E) (hl1 : wittGeZeroHeight K (Fin 1) E = 1)
    {v : E} (hv : ⁅wittMon0 (K := K) (Finsupp.single (0 : Fin 1) 1) 0 (by simp), v⁆ = 0) :
    v = 0 := by
  have hm := mem_wittGeZeroAnnSubmodule_of_forall_derivationMonomial hhom (by omega) v
    (fun γ j hγdeg ↦ by
      fin_cases j
      have hγeq : γ = Finsupp.single (0 : Fin 1) 1 := by rw [finsupp_fin1_eq_single γ]; congr 1
      subst hγeq; exact hv)
  rwa [wittGeZeroAnnSubmodule_eq_bot_of_lt_wittGeZeroHeight K (Fin 1) E (by omega),
    LieSubmodule.mem_bot] at hm

private lemma comap_induced_of_ne_bot_fin1 {K E : Type*} [Field K] [CharZero K]
    [AddCommGroup E] [Module K E]
    [LieRingModule (wittGe K (Fin 1) 0) E] [LieModule K (wittGe K (Fin 1) 0) E]
    [IsSmoothWittGeZeroModule K (Fin 1) E] [Nontrivial E]
    (hhom : IsHomogeneousSmoothModule K (Fin 1) E) (hl1 : wittGeZeroHeight K (Fin 1) E = 1)
    (W : LieSubmodule K (WittDer K (Fin 1)) (WittInd K (Fin 1) E)) (hW : W ≠ ⊥) :
    ∃ e : E, e ≠ 0 ∧ LieModule.Induced.of K (wittGe K (Fin 1) 0) E e ∈ W := by
  classical
  let h₀ := wittMon0 (K := K) (Finsupp.single (0 : Fin 1) 1) 0 (by simp)
  have hbr_iter : ∀ (d : ℕ) (v : E),
      ⁅derivationMonomial K (Finsupp.single (0 : Fin 1) (d + 1)) 0,
          wittInducedEquiv K (Fin 1) E (Finsupp.single (Finsupp.single (0 : Fin 1) d) v)⁆ =
        ((-1 : K) ^ d * ((d + 1).factorial : K)) •
          LieModule.Induced.of K (wittGe K (Fin 1) 0) E ⁅h₀, v⁆ := by
    intro d; induction d with
    | zero =>
      intro v; simp only [Finsupp.single_zero, wittInducedEquiv_single_zero, pow_zero, one_mul,
        zero_add, Nat.factorial_one, Nat.cast_one, one_smul]
      exact LieModule.Induced.lie_of K (wittGe K (Fin 1) 0) E h₀ v
    | succ d ih =>
      intro v
      rw [show wittInducedEquiv K (Fin 1) E
            (Finsupp.single (Finsupp.single (0 : Fin 1) (d + 1)) v) =
          ⁅(pderiv (0 : Fin 1) : WittDer K (Fin 1)),
            wittInducedEquiv K (Fin 1) E (Finsupp.single (Finsupp.single (0 : Fin 1) d) v)⁆ by
        rw [lie_pderiv_wittInducedEquiv_single, ← Finsupp.single_add], leibniz_lie,
        lie_eq_zero_of_mem_wittGe_of_mem_wittInducedFilt hhom (by omega)
          (r := d) (k := d + 1) (by omega) (derivationMonomial_mem_wittGe K (Fin 1) (by simp) 0)
          (wittInducedEquiv_single_mem_wittInducedFilt (by simp) v), lie_zero, add_zero]
      have hbr_pderiv :
          ⁅derivationMonomial K (Finsupp.single (0 : Fin 1) (d + 1 + 1)) 0,
              (pderiv (0 : Fin 1) : WittDer K (Fin 1))⁆ =
          (-((d + 2 : ℕ) : K)) • derivationMonomial K (Finsupp.single (0 : Fin 1) (d + 1)) 0 := by
        rw [← derivationMonomial_zero_eq_pderiv, derivationMonomial_lie]
        rw [show Finsupp.single (0 : Fin 1) (d + 1 + 1) - Finsupp.single (0 : Fin 1) 1 =
            Finsupp.single (0 : Fin 1) (d + 1) from Finsupp.ext fun i ↦ by fin_cases i; simp]
        simp; module
      rw [hbr_pderiv, wittInd_smul_lie, ih v, smul_smul]; congr 1
      rw [pow_succ, show (((d + 1 + 1).factorial : ℕ) : K) =
        ((d + 2 : ℕ) : K) * ((d + 1).factorial : K) by rw [Nat.factorial_succ]; push_cast; ring]
      ring
  obtain ⟨w, hwW, hw0⟩ : ∃ w ∈ W, w ≠ 0 := by
    by_contra h; push Not at h; exact hW ((LieSubmodule.eq_bot_iff W).mpr h)
  set m := wittInducedHt K (Fin 1) E w
  by_cases hm0 : m = 0
  · obtain ⟨e, he⟩ := wittInducedHt_eq_zero_iff.mp hm0
    exact ⟨e, fun he0 ↦ hw0 (by rw [← he, he0, map_zero]), he ▸ hwW⟩
  · obtain ⟨β, hβsupp, hβdeg⟩ := (wittInducedSupport K (Fin 1) E w).exists_mem_eq_sup
      (wittInducedSupport_nonempty hw0) Finsupp.degree
    have hβeq : β = Finsupp.single (0 : Fin 1) m := by
      rw [finsupp_fin1_eq_single β, ← hβdeg, ← wittInducedHt_def]
    let topSingle := wittInducedEquiv K (Fin 1) E
      (Finsupp.single (Finsupp.single (0 : Fin 1) m)
        (wittInducedCoord K (Fin 1) E w (Finsupp.single (0 : Fin 1) m)))
    have hsub_mem : w - topSingle ∈ wittInducedFilt K (Fin 1) E ((m - 1 : ℕ) : ℤ) := by
      rw [mem_wittInducedFilt_iff]; intro α hαgt
      rw [map_sub, Finsupp.sub_apply, wittInducedCoord_equiv, Finsupp.single_apply]
      by_cases hαm : α = Finsupp.single (0 : Fin 1) m
      · subst hαm; simp
      · rw [ite_eq_right (Ne.symm hαm), sub_zero]; by_contra hnz
        have hle : α.degree ≤ m := by
          rw [show m = wittInducedHt K (Fin 1) E w from rfl, wittInducedHt_def,
            wittInducedSupport_def]
          exact Finset.le_sup (f := Finsupp.degree) (Finsupp.mem_support_iff.mpr hnz)
        exact hαm ((finsupp_fin1_eq_single α).trans (by congr 1; omega))
    let x := derivationMonomial K (Finsupp.single (0 : Fin 1) (m + 1)) 0
    have hx_mem : x ∈ wittGe K (Fin 1) (m : ℤ) :=
      derivationMonomial_mem_wittGe K (Fin 1) (by rw [Finsupp.degree_single]; omega) 0
    have hrem0 := lie_eq_zero_of_mem_wittGe_of_mem_wittInducedFilt hhom (by omega)
      (r := m - 1) (k := m) (by omega) hx_mem hsub_mem
    have hw_act : ⁅x, w⁆ = ((-1 : K) ^ m * ((m + 1).factorial : K)) •
        LieModule.Induced.of K (wittGe K (Fin 1) 0) E
          ⁅h₀, wittInducedCoord K (Fin 1) E w (Finsupp.single (0 : Fin 1) m)⁆ := by
      rw [sub_eq_zero.mp ((lie_sub x w topSingle).symm.trans hrem0)]; exact hbr_iter m _
    have hcoeff_ne : ((-1 : K) ^ m * ((m + 1).factorial : K)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero m (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have hofW := W.smul_mem (((-1 : K) ^ m * ((m + 1).factorial : K))⁻¹) (hw_act ▸ W.lie_mem hwW)
    rw [smul_smul, inv_mul_cancel₀ hcoeff_ne, one_smul] at hofW
    refine ⟨⁅h₀, wittInducedCoord K (Fin 1) E w (Finsupp.single (0 : Fin 1) m)⁆, fun hz ↦ ?_, hofW⟩
    have hvm0 := lie_h0_eq_zero_fin1 hhom hl1 hz
    rw [← hβeq] at hvm0; rw [wittInducedSupport_def] at hβsupp
    exact Finsupp.mem_support_iff.mp hβsupp hvm0

private lemma finrank_eq_one_of_isIrreducible_wittGe_fin1 {K E : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup E] [Module K E]
    [LieRingModule (wittGe K (Fin 1) 0) E] [LieModule K (wittGe K (Fin 1) 0) E]
    [IsSmoothWittGeZeroModule K (Fin 1) E] [Nontrivial E]
    [LieModule.IsIrreducible K (wittGe K (Fin 1) 0) E]
    (hhom : IsHomogeneousSmoothModule K (Fin 1) E) (hl1 : wittGeZeroHeight K (Fin 1) E = 1) :
    Module.finrank K E = 1 ∧ ¬ LieModule.IsTrivial (wittGe K (Fin 1) 0) E := by
  classical
  let h₀ := wittMon0 (K := K) (Finsupp.single (0 : Fin 1) 1) 0 (by simp)
  have h₀_inj : ∀ v : E, ⁅h₀, v⁆ = 0 → v = 0 := fun _ ↦ lie_h0_eq_zero_fin1 hhom hl1
  have hntE : ¬ LieModule.IsTrivial (wittGe K (Fin 1) 0) E := fun htriv ↦ by
    obtain ⟨e, he⟩ := exists_ne (0 : E); exact he (h₀_inj e (trivial_lie_zero _ E h₀ e))
  let T : Module.End K E := LieModule.toEnd K (wittGe K (Fin 1) 0) E h₀
  have hT_pow_succ : ∀ (k : ℕ) (v : E), (T ^ (k + 1)) v = T ((T ^ k) v) := fun k _ ↦ by
    rw [pow_succ']; rfl
  have hT_inv_top : ∀ M : Submodule K E, M ≠ ⊥ → (∀ u ∈ M, T u ∈ M) → M = ⊤ := fun M hM_ne hMT ↦ by
    let N : LieSubmodule K (wittGe K (Fin 1) 0) E :=
      { carrier := M, add_mem' := M.add_mem', zero_mem' := M.zero_mem', smul_mem' := M.smul_mem',
        lie_mem := fun {x u} hu ↦
          lie_mem_submodule_of_forall_derivationMonomial M u (fun k γ j _ hγdeg ↦ by
            fin_cases j; by_cases hk0 : k = 0
            · subst hk0
              obtain rfl : γ = Finsupp.single (0 : Fin 1) 1 := by
                rw [finsupp_fin1_eq_single γ, hγdeg]
              exact hMT u hu
            · have hu_ann :
                  u ∈ wittGeZeroAnnSubmodule K (Fin 1) E (wittGeZeroHeight K (Fin 1) E) := by
                rw [(isHomogeneousSmoothModule_iff K (Fin 1) E).mp hhom]; trivial
              rw [(mem_wittGeZeroAnnSubmodule_iff K (Fin 1) E).mp hu_ann _
                (derivationMonomial_mem_wittGe K (Fin 1) (by simp [hγdeg, hl1]; omega) 0)]
              exact M.zero_mem) x.1 x.2 }
    have hN_ne : N ≠ ⊥ := fun hbot ↦ hM_ne (Submodule.eq_bot_iff _ |>.mpr fun u hu ↦ by
      have hm : u ∈ N := hu; rwa [hbot, LieSubmodule.mem_bot] at hm)
    have hN_top : N = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top N).resolve_left hN_ne
    rw [eq_top_iff]; intro u _; change u ∈ N; rw [hN_top]; trivial
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : E)
  have hrange_top : LinearMap.range T = ⊤ :=
    hT_inv_top (LinearMap.range T) (fun hbot ↦ he₀ (h₀_inj e₀ (by
      have hm : T e₀ ∈ LinearMap.range T := ⟨e₀, rfl⟩; rwa [hbot, Submodule.mem_bot] at hm)))
      (fun _ ⟨u, hu⟩ ↦ ⟨T u, hu ▸ rfl⟩)
  obtain ⟨e₁, he₁⟩ : ∃ e₁ : E, T e₁ = e₀ := by
    change e₀ ∈ LinearMap.range T; rw [hrange_top]; trivial
  let cyc : Submodule K E := Submodule.span K (Set.range fun k : ℕ ↦ (T ^ k) e₀)
  have hcyc_top : cyc = ⊤ :=
    hT_inv_top cyc (fun hbot ↦ he₀ (by
      have hm : e₀ ∈ cyc := Submodule.subset_span ⟨0, rfl⟩; rwa [hbot, Submodule.mem_bot] at hm))
      (fun u hu ↦ by
        induction hu using Submodule.span_induction with
        | mem _ hx => obtain ⟨k, rfl⟩ := hx; exact Submodule.subset_span ⟨k + 1, hT_pow_succ k e₀⟩
        | zero => simp
        | add _ _ _ _ h₁ h₂ => rw [map_add]; exact cyc.add_mem h₁ h₂
        | smul c _ _ h₁ => rw [map_smul]; exact cyc.smul_mem c h₁)
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (by rw [hcyc_top]; trivial : e₁ ∈ cyc)
  let p : Polynomial K := (∑ k ∈ c.support, Polynomial.monomial (k + 1) (c k)) - 1
  have hp_eval : Polynomial.aeval T p e₀ = 0 := by
    have hterm : ∀ k ∈ c.support,
        (Polynomial.aeval T (Polynomial.monomial (k + 1) (c k))) e₀ = T (c k • (T ^ k) e₀) :=
      fun k _ ↦ by
        rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
          LinearMap.smul_apply, hT_pow_succ, map_smul]
    have hsum : (Polynomial.aeval T (∑ k ∈ c.support, Polynomial.monomial (k + 1) (c k))) e₀ =
        e₀ := by
      rw [map_sum, LinearMap.sum_apply, Finset.sum_congr rfl hterm, ← map_sum]
      exact (congrArg T hc).trans he₁
    rw [map_sub, map_one, LinearMap.sub_apply, hsum, one_apply_eq_self, sub_self]
  have hp_ne : p ≠ 0 := fun hz ↦ by
    have h0 := congrArg (fun f : Polynomial K ↦ f.coeff 0) hz
    simp [p, Polynomial.coeff_monomial] at h0
  let S_deg : Set ℕ :=
    {d | ∃ r : Polynomial K, r ≠ 0 ∧ r.natDegree = d ∧ Polynomial.aeval T r e₀ = 0}
  have hS_deg : S_deg.Nonempty := ⟨p.natDegree, p, hp_ne, rfl, hp_eval⟩
  obtain ⟨q, hq_ne, hq_deg, hq_eval⟩ := Nat.find_spec hS_deg
  have hq_pos : 1 ≤ q.natDegree := by
    by_contra h0; have hdeg0 : q.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hq_eval hq_ne
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      one_apply_eq_self, smul_eq_zero] at hq_eval
    rcases hq_eval with hc0 | he0'
    · exact hq_ne (by simp [hc0])
    · exact he₀ he0'
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root q (by
    rw [Polynomial.degree_eq_natDegree hq_ne]; exact Nat.cast_ne_zero.mpr (by omega))
  obtain ⟨r, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hμ
  have hr_ne : r ≠ 0 := right_ne_zero_of_mul hq_ne
  have hr_lt : r.natDegree < ((Polynomial.X - Polynomial.C μ) * r).natDegree := by
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero μ) hr_ne, Polynomial.natDegree_X_sub_C]
    omega
  let u : E := Polynomial.aeval T r e₀
  have hu_ne : u ≠ 0 := fun hu0 ↦ Nat.find_min hS_deg (hq_deg ▸ hr_lt) ⟨r, hr_ne, rfl, hu0⟩
  have hu_eig : T u = μ • u := by
    rw [map_mul, mul_apply_eq_comp, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self, sub_eq_zero] at hq_eval
    exact hq_eval
  have hspan_u : Submodule.span K ({u} : Set E) = ⊤ :=
    hT_inv_top (Submodule.span K ({u} : Set E)) (fun hbot ↦ hu_ne (by
      have hm : u ∈ Submodule.span K ({u} : Set E) := Submodule.subset_span rfl
      rwa [hbot, Submodule.mem_bot] at hm))
      (fun v hv ↦ by
        rw [Submodule.mem_span_singleton] at hv ⊢; obtain ⟨a, rfl⟩ := hv
        exact ⟨a * μ, by rw [map_smul, hu_eig, smul_smul]⟩)
  exact ⟨(finrank_eq_one_iff_of_ne_zero u hu_ne).mpr hspan_u, hntE⟩

/-- **Lemma 4.9**: for `σ = Fin 1` over an algebraically closed field `K` of
characteristic zero, if `V` is a simple smooth `W_1(K)`-module with `ℓ_V = 1`, then `V^{(1)}` is a
nontrivial `1`-dimensional `𝔤_{≥ 0}`-module and
`V ≅ LieModule.Induced K (wittGe K (Fin 1) 0) V^{(1)}` as `W_1(K)`-modules. -/
theorem finrank_wittAnnSubmodule_eq_one_and_induced_equiv {K : Type*} [Field K]
    [IsAlgClosed K] [CharZero K]
    {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (Derivation K (MvPolynomial (Fin 1) K) (MvPolynomial (Fin 1) K)) V]
    [LieModule K (Derivation K (MvPolynomial (Fin 1) K) (MvPolynomial (Fin 1) K)) V]
    [LieModule.IsIrreducible K (Derivation K (MvPolynomial (Fin 1) K) (MvPolynomial (Fin 1) K)) V]
    [IsSmoothWittModule K (Fin 1) V] [Nontrivial V]
    (hl1 : wittHeight K (Fin 1) V = 1) :
    Module.finrank K (wittAnnSubmodule K (Fin 1) V 1) = 1 ∧
      ¬ LieModule.IsTrivial (wittGe K (Fin 1) 0) (wittAnnSubmodule K (Fin 1) V 1) ∧
      Nonempty (LieModule.Induced K (wittGe K (Fin 1) 0) (wittAnnSubmodule K (Fin 1) V 1) ≃ₗ⁅K,
        Derivation K (MvPolynomial (Fin 1) K) (MvPolynomial (Fin 1) K)⁆ V) := by
  let E₀ := wittAnnSubmodule K (Fin 1) V (wittHeight K (Fin 1) V)
  have hlE : wittGeZeroHeight K (Fin 1) E₀ = 1 :=
    (wittGeZeroHeight_wittAnnSubmodule_wittHeight K (Fin 1) V).trans hl1
  have hhomE := isHomogeneousSmoothModule_wittAnnSubmodule_wittHeight K (Fin 1) V
  let ψ := inducedLiftEquivOfComapNeBot E₀ (comap_induced_of_ne_bot_fin1 hhomE hlE)
  have : Nontrivial (WittInd K (Fin 1) E₀) := ψ.symm.injective.nontrivial
  have hirr : LieModule.IsIrreducible K (WittDer K (Fin 1)) (WittInd K (Fin 1) E₀) :=
    isIrreducible_of_equiv ψ
  have : LieModule.IsIrreducible K (wittGe K (Fin 1) 0) E₀ :=
    isIrreducible_of_isIrreducible_induced hirr
  obtain ⟨hfinrank, hntE⟩ := finrank_eq_one_of_isIrreducible_wittGe_fin1 hhomE hlE
  have hres : Module.finrank K (wittAnnSubmodule K (Fin 1) V (wittHeight K (Fin 1) V)) = 1 ∧
      ¬ LieModule.IsTrivial (wittGe K (Fin 1) 0)
        (wittAnnSubmodule K (Fin 1) V (wittHeight K (Fin 1) V)) ∧
      Nonempty (LieModule.Induced K (wittGe K (Fin 1) 0)
        (wittAnnSubmodule K (Fin 1) V (wittHeight K (Fin 1) V)) ≃ₗ⁅K,
          Derivation K (MvPolynomial (Fin 1) K) (MvPolynomial (Fin 1) K)⁆ V) :=
    ⟨hfinrank, hntE, ⟨ψ⟩⟩
  rwa [hl1] at hres

end MainSectionFour

end Papers.arxiv_2506_18262
